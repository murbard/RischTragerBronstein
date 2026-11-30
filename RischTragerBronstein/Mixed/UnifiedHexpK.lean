import RischTragerBronstein.Mixed.UnifiedHexpR
import RischTragerBronstein.Computable.ExpIndLam
import RischTragerBronstein.Computable.Tree2All

/-!
# An algebraic constant and the exponential of its multiple by a rational function

An expression whose nodes are a root of a rational number, `κ = root n (cst c)`, and one
exponential `τ = exp(κ R(x))`, `R ∈ ℚ(x)` a rational function, is a rational expression in
`x`, `κ`, `τ`. With `f` an irreducible factor of `kⁿ − c` and `ℚ(κ) = ℚ[k]/(f)`, `τ` is a
hyperexponential over `ℚ(κ)(x)`: `τ′ = κ R′ τ`, `R′ = Gn/Gd` (in lowest terms over `ℚ`, checked
by cross multiplication). The decision is `Tower.decide2` of the shape `hyperexp` over the
number field (`Tower.decideHexp_spec`); `κ` is a root of one of the factors of a given
factorisation of `kⁿ − c`, and `runHexpK` answers when the answers for the factors agree.

This is the class of `sin(sin x)` read in `u = sin x` (`ttRun`) and then in
`v = √(1 − u²)/(1 + u)` (`uDecideCon`): `sin u/√(1 − u²)` becomes an expression in
`exp(i (1 − v²)/(1 + v²))` and `i`.

* `hexpKFor_spec`, `runHexpK_spec`: the runs;
* `hexpKDecide`, `hexpKDecide_spec`: the decision as a function of the expression alone.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `arg = κ · R` with `R` rational: the numerator and the denominator of `R`. -/
def kapRat (rκ arg : UE) : Option (CPoly ℚ × CPoly ℚ) :=
  match arg with
  | .mul k R => if k = rκ then ratOf R else none
  | _ => none

lemma kapRat_spec {rκ arg : UE} {ND : CPoly ℚ × CPoly ℚ} (h : kapRat rκ arg = some ND) :
    ∃ R, arg = .mul rκ R ∧ ratOf R = some ND := by
  unfold kapRat at h
  split at h
  · rename_i k R
    split_ifs at h with hk
    exact ⟨R, by rw [hk], h⟩
  · cases h

/-- `R′ = Gn/Gd` in lowest terms over `ℚ`. -/
def hexpKData (N D : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let num := trim (ratDerN N D)
  let den := trim (CPoly.mul D D)
  let g := gcdM num den
  (trim (divMod num g).1, trim (divMod den g).1)

/-- The decision in `ℚ(κ)(x)(τ)` for `κ` a root of the factor `f`, `τ = exp(κ R)`. -/
def hexpKFor (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    (kapRat (.root n (.cst c)) arg).bind fun ND ↦
      let G := hexpKData ND.1 ND.2
      if !isZero G.2 && isZero (CPoly.sub (CPoly.mul G.1 (CPoly.mul ND.2 ND.2))
          (CPoly.mul (ratDerN ND.1 ND.2) G.2)) then
        let Gn : CPoly (NFC.NF f) := G.1.map fun q ↦ ((q : ℚ) : NFC.NF f) * NFC.mk f [0, 1]
        let Gd : CPoly (NFC.NF f) := G.2.map fun q ↦ ((q : ℚ) : NFC.NF f) * 1
        let μ := CPoly.findMu (CPoly.simplePart Gd) (CPoly.residuePolyW Gn Gd)
        if (Tower.Tower2Spec.hyperexp Gn Gd μ).certs then
          (toMEk (.root n (.cst c)) (.exp arg) e).map fun t ↦
            Tower.decide2 (.hyperexp Gn Gd μ) (fun _ ↦ NFC.mk f [0, 1]) t
        else none
      else none
  else none

/-- **An algebraic constant `κ = ⁿ√c` and the exponential `exp(κ R)`**: the decision for each
factor of the factorisation `kⁿ − c = s ∏ fs`, when the answers agree. -/
def runHexpK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if nodesIn e [.root n (.cst c), .exp arg] && decide (0 < n) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (hexpKFor f₀ n c arg e).bind fun b ↦
        if fs'.all (fun f ↦ hexpKFor f n c arg e == some b) then some b else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The value at `x` of a list of rationals times a constant of the number field. -/
lemma eval_map_mul {R : Type*} [Field R] [CharZero R] (ι : R →+* E) (k : R) (x : E)
    (p : CPoly ℚ) :
    eval₂ ι x (toPoly (p.map fun q ↦ ((q : ℚ) : R) * k)) = ι k * P x p := by
  rw [Tower.toPoly_map_ratCast_mul, eval₂_mul, eval₂_C, eval₂_map]
  congr 1
  unfold P
  rw [aeval_def]
  congr 1
  exact Subsingleton.elim _ _

set_option maxHeartbeats 1600000 in
-- the number field as a field of constants
/-- The decision for the factor of which `κ` is a root. -/
theorem hexpKFor_spec (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) (ans : Bool)
    (h : hexpKFor f n c arg e = some ans) (hsub : ∀ s ∈ e.nodes, s ∈ [.root n (.cst c), .exp arg])
    (hmem : UE.exp arg ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (.root n (.cst c)))′ = 0)
    (hroot : aeval (ρ (.root n (.cst c))) (toPoly f) = 0) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold hexpKFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hchk hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨hG2, hcross⟩ := hchk
  set G := hexpKData ND.1 ND.2
  obtain ⟨R, rfl, hRND⟩ := kapRat_spec hND
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ (.root n (.cst c))) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk f [0, 1]) = ρ (.root n (.cst c)) := by
    rw [hιdef]; exact nfHom_gen f _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
  have hτ := hR.2.1 _ hmem
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  have hRv : val x ρ R = P x ND.1 / P x ND.2 := ratOf_val x ρ hP R ND hRND
  have hD0 : P x ND.2 ≠ 0 := hP _ (ratOf_den R ND hRND)
  have hG20 : P x G.2 ≠ 0 := hP _ hG2
  have hdP : ∀ p : CPoly ℚ, (P x p)′ = P x (CPoly.deriv p) := fun p ↦ by
    unfold P
    rw [toPoly_deriv]
    exact Differential.deriv_aeval_rat x hx _
  have hcr : P x G.1 * (P x ND.2 * P x ND.2) =
      (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) * P x G.2 := by
    have h0 := (isZero_iff _).mp hcross
    have hP0 : P x (CPoly.sub (CPoly.mul G.1 (CPoly.mul ND.2 ND.2))
        (CPoly.mul (ratDerN ND.1 ND.2) G.2)) = 0 := by
      unfold P
      rw [h0, map_zero]
    simp only [ratDerN, P_sub, P_mul] at hP0
    exact sub_eq_zero.mp hP0
  have hGn : eval₂ ι x (toPoly (G.1.map fun q ↦ ((q : ℚ) : NFC.NF f) * NFC.mk f [0, 1])) =
      ρ (.root n (.cst c)) * P x G.1 := by
    rw [eval_map_mul, hιg]
  have hGd : eval₂ ι x (toPoly (G.2.map fun q ↦ ((q : ℚ) : NFC.NF f) * 1)) = P x G.2 := by
    rw [eval_map_mul, map_one, one_mul]
  have hda : (val x ρ (.mul (.root n (.cst c)) R))′ =
      ρ (.root n (.cst c)) * P x G.1 / P x G.2 := by
    show (ρ (.root n (.cst c)) * val x ρ R)′ = _
    rw [hRv, Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul, Derivation.leibniz_div,
      hdP, hdP]
    simp only [smul_eq_mul]
    field_simp
    linear_combination (-(ρ (.root n (.cst c)))) * hcr
  have htd : (ρ (.exp (.mul (.root n (.cst c)) R)))′ =
      eval₂ ι x (toPoly (G.1.map fun q ↦ ((q : ℚ) : NFC.NF f) * NFC.mk f [0, 1])) /
        eval₂ ι x (toPoly (G.2.map fun q ↦ ((q : ℚ) : NFC.NF f) * 1)) *
          ρ (.exp (.mul (.root n (.cst c)) R)) := by
    rw [hτ.1, hda, hGn, hGd]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp (.mul (.root n (.cst c)) R))} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases List.mem_pair.mp (hsub s hs) with rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inl (Or.inr rfl))
  letI : Differential (NFC.NF f) := ⟨0⟩
  have key := Tower.decideHexp_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) _ _ _ hcert ι x
    (ρ (.exp (.mul (.root n (.cst c)) R))) hιc hx htd hτ.2 gen (fun _ ↦ NFC.mk f [0, 1]) t
  have hv : t.ev (Tower.envE ι x (ρ (.exp (.mul (.root n (.cst c)) R)))
      fun _ ↦ NFC.mk f [0, 1]) = val x ρ e :=
    toMEk_val x ρ (.root n (.cst c)) (.exp (.mul (.root n (.cst c)) R)) _ rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

/-- **`runHexpK` is correct.** -/
theorem runHexpK_spec (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE)
    (ans : Bool) (h : runHexpK fs s n c arg e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runHexpK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκn : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (by simp))
  have hκ' : (ρ (.root n (.cst c)))′ = 0 := kappa_deriv n hn c _ hκn
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s n hn c hprod _ hκn
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : hexpKFor f n c arg e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact hexpKFor_spec f n c arg e b hfb hsub (hmem _ (by simp)) hC x ρ hx hR hG hκ' hf0

end Spec

/-- **The decision for an expression in `κ = ⁿ√c` and `exp(κ R)`**, a function of the expression
alone (the factorisation of `kⁿ − c` by `autoK`). -/
def hexpKDecide (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n (.cst c), .exp arg] => runHexpK (autoK n c).1 (autoK n c).2 n c arg e
  | [.exp arg, .root n (.cst c)] => runHexpK (autoK n c).1 (autoK n c).2 n c arg e
  | _ => none

/-- **`hexpKDecide` is correct.** -/
theorem hexpKDecide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : hexpKDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold hexpKDecide at h
  split at h
  · exact runHexpK_spec _ _ _ _ _ e ans h hC x ρ hx hR hG
  · exact runHexpK_spec _ _ _ _ _ e ans h hC x ρ hx hR hG
  · cases h

end Uni
