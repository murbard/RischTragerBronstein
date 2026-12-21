import RischTragerBronstein.Mixed.LaurentLogDecide
import RischTragerBronstein.Mixed.TrigExp2SumC
import RischTragerBronstein.Mixed.CFracFast

/-!
# Residue criterion at a constant point of `θ = exp(i s)` over `ℚ(i)(x, v₁, v₂, T)` (a188)

For `cos(x) tan(exp(exp x))`: with `v₁ = exp(a₁(x))`, `v₂ = exp(a₂(x, v₁))` (the two-level real
exponential base of `Mixed/TrigExp2Sum.lean`), `T = exp(i s_T)` and `θ = exp(i s_θ)`
(`s_T, s_θ ∈ ℚ[x, v₁, v₂]`), the integrand is `g(x, v₁, v₂, T) · r(i, θ)`.

* The tower `F = ℚ(i)(x)(v₁)(v₂)(T)` has computable codes (`GFrac` nested four times), with the
  model `M₂.monomialInF` twice above `XE2BaseModel` (a195: the operations with the fast path for
  polynomial codes, `Mixed/CFracFast.lean`; the residue test in the fraction-free form
  `lauResCodeChkF`).
* `T` is transcendental over `C(x, v₁, v₂)` (`hom_exp2Base`: no exponential of `i s`, `s ≠ 0`),
  and `θ` is transcendental over `C(x, v₁, v₂, T)` (`Differential.XB.hom_zero_b`: `n s_θ′` is not
  an integer multiple of `s_T′`; the decider tests that their degrees in `v₂` differ, or (a195)
  that the cross product `s_θ c_T − s_T c_θ` with the coefficients at the top index of `s_T` is
  not `0`: `lxCross_ne`, `cos(exp(eˣ) + x) tan(exp(eˣ))`).
* `Differential.no_liouville_exp_point` (general `η`) at a constant pole `θ = α` of order `≤ 2`:
  a non-constant residue excludes an elementary integral (`lauCheckWithη_sound`).

`Uni.lx2Decide` (`lx2Decide_ok : UOK lx2Decide`); it only answers `some false`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-! ### Generic compilation with a list of nodes, residue check with a code of `η` -/

section GenericL

variable {R Code : Type*} [Field R]

/-- Compile an expression in `{x, κ}` and the listed nodes into `Code`. -/
def lauCompL (O : COps Code) (cC : R → Code) (rκ : UE) (κVal : R)
    (xC : Code) (nodes : List (UE × Code)) : UE → Option Code
  | .x => some xC
  | .cst q => some (cC (q : R))
  | .add a b => (lauCompL O cC rκ κVal xC nodes a).bind fun u ↦
      (lauCompL O cC rκ κVal xC nodes b).bind fun v ↦ some (O.add u v)
  | .mul a b => (lauCompL O cC rκ κVal xC nodes a).bind fun u ↦
      (lauCompL O cC rκ κVal xC nodes b).bind fun v ↦ some (O.mul u v)
  | .neg a => (lauCompL O cC rκ κVal xC nodes a).map O.neg
  | .inv a => (lauCompL O cC rκ κVal xC nodes a).map O.inv
  | .root n a => if UE.root n a = rκ then some (cC κVal) else none
  | .exp a => (nodes.find? fun p ↦ decide (p.1 = UE.exp a)).map Prod.snd
  | .log _ => none
  | .atan _ => none

lemma lauCompL_sem {F L : Type*} [Field F] [Differential F] [Field L] [CharZero L]
    {O : COps Code} (M : CField Code F O) (φ : F →+* L) (ι : R →+* L)
    (cC : R → Code) (hcC : ∀ r, φ (M.sem (cC r)) = ι r)
    (x : L) (ρ : UE → L) (rκ : UE) (κVal : R) (hκ : ι κVal = ρ rκ)
    (xC : Code) (hxC : φ (M.sem xC) = x)
    (nodes : List (UE × Code)) (hnodes : ∀ p ∈ nodes, φ (M.sem p.2) = ρ p.1) :
    ∀ (g : UE) (q : Code), lauCompL O cC rκ κVal xC nodes g = some q →
      φ (M.sem q) = UE.val x ρ g
  | .x, _, h => by obtain rfl := Option.some.inj h; exact hxC
  | .cst c, _, h => by
    obtain rfl := Option.some.inj h
    rw [hcC, map_ratCast, UE.val]
  | .add a b, _, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [M.sem_add, map_add, UE.val,
      lauCompL_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC nodes hnodes a u hu,
      lauCompL_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC nodes hnodes b v hv]
  | .mul a b, _, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [M.sem_mul, map_mul, UE.val,
      lauCompL_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC nodes hnodes a u hu,
      lauCompL_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC nodes hnodes b v hv]
  | .neg a, _, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [M.sem_neg, map_neg, UE.val,
      lauCompL_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC nodes hnodes a u hu]
  | .inv a, _, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [M.sem_inv, map_inv₀, UE.val,
      lauCompL_sem M φ ι cC hcC x ρ rκ κVal hκ xC hxC nodes hnodes a u hu]
  | .root n a, _, h => by
    unfold lauCompL at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    rw [hcC, hκ, ← hr, UE.val]
  | .exp a, _, h => by
    unfold lauCompL at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := List.find?_some hp
    have h2 := List.mem_of_find?_eq_some hp
    rw [hnodes p h2, of_decide_eq_true h1, UE.val]
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

/-- (a195) **Fraction-free form of `lauResCodeChk`.** With `g = P / Q` (`gC`, `pC`, `qC`; the
equality `g Q = P` and `Q ≠ 0` are tested here, so `pC`, `qC` may come from anywhere) and
`R = Q η`, the residue `r = (a₁ g + (a₂/α) ((g/η)′ − g)) / (η α)` is `V / (α R² η)` with
`V = (a₁ − a₂/α) P R η + (a₂/α) (P′ R − P R′)`, and `r′ ≠ 0` iff
`V′ R η − V (2 R′ η + R η′) ≠ 0`: no inverse and one derivative of a product, where
`lauResCodeChk` differentiates a quotient twice (in codes without normalization the denominators
are squared each time: 3.4 s on `cos(x) tan(exp(exp x))`). -/
def lauResCodeChkF (O : COps Code) (cC : R → Code) (gC pC qC ηC : Code) (α a₁ a₂ : R) : Bool :=
  let r := O.mul qC ηC
  let rη := O.mul r ηC
  let dr := O.deriv r
  let V := O.add (O.mul (cC (a₁ - a₂ / α)) (O.mul pC rη))
    (O.mul (cC (a₂ / α)) (O.add (O.mul (O.deriv pC) r) (O.neg (O.mul pC dr))))
  let N := O.add (O.mul (O.deriv V) rη)
    (O.neg (O.mul V (O.add (O.mul (O.natCast 2) (O.mul dr ηC)) (O.mul r (O.deriv ηC)))))
  !O.isZero qC && O.isZero (O.add (O.mul gC qC) (O.neg pC)) && !O.isZero N

lemma lauResCodeChkF_sound {F : Type*} [Field F] [Differential F] {O : COps Code}
    (M : CField Code F O) (ιF : R →+* F) (hι0 : ∀ r, (ιF r)′ = 0)
    (cC : R → Code) (hcC : ∀ r, M.sem (cC r) = ιF r)
    (gC pC qC ηC : Code) (α a₁ a₂ : R) (hα : α ≠ 0) (hη : M.sem ηC ≠ 0)
    (h : lauResCodeChkF O cC gC pC qC ηC α a₁ a₂ = true) :
    ((ιF a₁ * M.sem gC + (ιF a₂ / ιF α) * ((M.sem gC / M.sem ηC)′ - M.sem gC)) /
      (M.sem ηC * ιF α))′ ≠ 0 := by
  unfold lauResCodeChkF at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hq, hg⟩, hN⟩ := h
  have hQ : M.sem qC ≠ 0 := fun h0 ↦ by
    rw [(M.isZero_iff _).mpr h0] at hq; exact Bool.noConfusion hq
  have hgPQ : M.sem gC = M.sem pC / M.sem qC := by
    have h1 := (M.isZero_iff _).mp hg
    rw [M.sem_add, M.sem_mul, M.sem_neg] at h1
    rw [eq_div_iff hQ]; linear_combination h1
  have hA : ιF α ≠ 0 := (map_ne_zero ιF).mpr hα
  intro h0
  apply Bool.noConfusion (Eq.trans hN.symm ((M.isZero_iff _).mpr ?_))
  simp only [M.sem_deriv, M.sem_mul, M.sem_add, M.sem_neg, M.sem_natCast, hcC, map_div₀, map_sub]
  set P := M.sem pC
  set Q := M.sem qC
  set η := M.sem ηC
  set a := ιF a₁
  set c := ιF a₂ / ιF α
  set A := ιF α
  have hA' : A′ = 0 := hι0 α
  obtain ⟨R, hRdef⟩ : ∃ R : F, R = Q * η := ⟨_, rfl⟩
  have hR : R ≠ 0 := by rw [hRdef]; exact mul_ne_zero hQ hη
  rw [← hRdef]
  obtain ⟨V, hV⟩ : ∃ V : F, V = (a - c) * (P * (R * η)) + c * (P′ * R + -(P * R′)) := ⟨_, rfl⟩
  rw [← hV]
  have hgη : M.sem gC / η = P / R := by rw [hgPQ, hRdef, div_div]
  have hr : (a * M.sem gC + c * ((M.sem gC / η)′ - M.sem gC)) / (η * A) =
      V / (A * R ^ 2 * η) := by
    rw [hgη, Derivation.leibniz_div, hV]
    simp only [smul_eq_mul]
    have hg2 : M.sem gC = P * η / R := by rw [hgPQ, hRdef]; field_simp
    rw [hg2]
    field_simp
    ring
  rw [hr, Derivation.leibniz_div] at h0
  have hD : A * R ^ 2 * η ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hR)) hη
  rw [smul_eq_mul] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (inv_ne_zero hD))
  have hD' : (A * R ^ 2 * η)′ = A * (2 * R * R′ * η + R ^ 2 * η′) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, hA', nsmul_eq_mul]
    push_cast
    ring
  rw [hD'] at h1
  simp only [smul_eq_mul] at h1
  have h2 : A * R * (V′ * (R * η) + -(V * (2 * (R′ * η) + R * η′))) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hA hR)

/-- Numerator and denominator of an expression, as expressions (an untrusted proposal for
`lauResCodeChkF`, which tests `g Q = P`). -/
def ueND : UE → UE × UE
  | .add a b => (.add (.mul (ueND a).1 (ueND b).2) (.mul (ueND b).1 (ueND a).2),
      .mul (ueND a).2 (ueND b).2)
  | .mul a b => (.mul (ueND a).1 (ueND b).1, .mul (ueND a).2 (ueND b).2)
  | .neg a => (.neg (ueND a).1, (ueND a).2)
  | .inv a => ((ueND a).2, (ueND a).1)
  | e => (e, .cst 1)

/-- The pair `(P, Q)` given to `lauResCodeChkF`: the proposal when both codes exist, `(g, 1)`
otherwise. -/
def lauPQ (O : COps Code) (gC : Code) : Option Code → Option Code → Code × Code
  | some p, some q => (p, q)
  | _, _ => (gC, O.one)

/-- Run the constant-point residue check at `(α, two)` with the code `ηC` of `θ′/θ`. -/
def lauAtPointη (O : COps Code) (cC : R → Code) [DecidableEq R]
    (ηC gC : Code) (pq : Code × Code) (ND : CPoly R × CPoly R) (α : R) (two : Bool) :
    Option Bool :=
  let d := resPoleData ND.1 ND.2 α two
  if resPoleChk ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 &&
      (lauResCodeChkF O cC gC pq.1 pq.2 ηC α d.1 d.2.1 ||
        lauResCodeChkF O cC gC gC O.one ηC α d.1 d.2.1) then
    some false
  else none

end GenericL

section SplitL

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

def lauLeafL {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code) (xC : Code)
    (nodes : List (UE × Code)) (rθ : UE) (e : UE) : Option (UE × UE) :=
  if (UE.resToFr f UT.kap rθ e).isSome then some (.cst 1, e)
  else if (lauCompL O cC UT.kap (NFC.mk f [0, 1]) xC nodes e).isSome then
    some (e, .cst 1)
  else none

def lauSplitL {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code) (xC : Code)
    (nodes : List (UE × Code)) (rθ : UE) : UE → Option (UE × UE)
  | .mul a b => (lauLeafL f O cC xC nodes rθ (.mul a b)).orElse fun _ ↦
      (lauSplitL O cC xC nodes rθ a).bind fun u ↦
        (lauSplitL O cC xC nodes rθ b).bind fun v ↦
          some (.mul u.1 v.1, .mul u.2 v.2)
  | .inv a => (lauLeafL f O cC xC nodes rθ (.inv a)).orElse fun _ ↦
      (lauSplitL O cC xC nodes rθ a).map fun u ↦ (.inv u.1, .inv u.2)
  | .neg a => (lauLeafL f O cC xC nodes rθ (.neg a)).orElse fun _ ↦
      (lauSplitL O cC xC nodes rθ a).map fun u ↦ (.neg u.1, u.2)
  | e => lauLeafL f O cC xC nodes rθ e

lemma lauLeafL_val {E Code : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps Code)
    (cC : NFC.NF f → Code) (xC : Code) (nodes : List (UE × Code))
    (rθ e : UE) (w : UE × UE) (h : lauLeafL f O cC xC nodes rθ e = some w) :
    UE.val x ρ e = UE.val x ρ w.1 * UE.val x ρ w.2 := by
  unfold lauLeafL at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h; simp [UE.val]
  · obtain rfl := Option.some.inj h; simp [UE.val]

lemma lauSplitL_val {E Code : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps Code)
    (cC : NFC.NF f → Code) (xC : Code) (nodes : List (UE × Code)) (rθ : UE) :
    ∀ (e : UE) (w : UE × UE), lauSplitL f O cC xC nodes rθ e = some w →
      UE.val x ρ e = UE.val x ρ w.1 * UE.val x ρ w.2
  | .mul a b, w, h => by
    unfold lauSplitL at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauLeafL_val f x ρ O cC xC nodes rθ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val, lauSplitL_val x ρ O cC xC nodes rθ a u hu,
        lauSplitL_val x ρ O cC xC nodes rθ b v hv]
      ring
  | .inv a, w, h => by
    unfold lauSplitL at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauLeafL_val f x ρ O cC xC nodes rθ _ w h1
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h2
      simp only [UE.val, lauSplitL_val x ρ O cC xC nodes rθ a u hu, mul_inv]
  | .neg a, w, h => by
    unfold lauSplitL at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact lauLeafL_val f x ρ O cC xC nodes rθ _ w h1
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h2
      simp only [UE.val, lauSplitL_val x ρ O cC xC nodes rθ a u hu, neg_mul]
  | .x, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h
  | .cst _, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h
  | .add _ _, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h
  | .root _ _, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h
  | .exp _, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h
  | .log _, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h
  | .atan _, w, h => lauLeafL_val f x ρ O cC xC nodes rθ _ w h

/-- Split `e = g · r(θ)`, compile `g`, and test the candidate poles of `r` of order 2 or 1. -/
def lauCheckWithη {Code : Type*} (O : COps Code) (cC : NFC.NF f → Code) (xC : Code)
    (nodes : List (UE × Code)) (rθ : UE) (ηC : Code) (e : UE) : Option Bool :=
  (lauSplitL f O cC xC nodes rθ e).bind fun gr ↦
    (lauCompL O cC UT.kap (NFC.mk f [0, 1]) xC nodes gr.1).bind fun gC ↦
      (UE.resToFr f UT.kap rθ gr.2).bind fun ND ↦
        let pq := lauPQ O gC
          (lauCompL O cC UT.kap (NFC.mk f [0, 1]) xC nodes (ueND gr.1).1)
          (lauCompL O cC UT.kap (NFC.mk f [0, 1]) xC nodes (ueND gr.1).2)
        (lauCandPoles f ND.2).findSome? fun α ↦
          (lauAtPointη O cC ηC gC pq ND α true).orElse fun _ ↦
            lauAtPointη O cC ηC gC pq ND α false

end SplitL

section SoundnessL

lemma lauCheckWithη_ans {Code : Type*} (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (O : COps Code) (cC : NFC.NF f → Code) (xC : Code) (nodes : List (UE × Code))
    (rθ : UE) (ηC : Code) (e : UE) (ans : Bool)
    (h : lauCheckWithη f O cC xC nodes rθ ηC e = some ans) : ans = false := by
  unfold lauCheckWithη at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, hp | hp⟩ := findSome_orElse_point _ _ _ _ h <;>
    (unfold lauAtPointη at hp; dsimp only at hp; split_ifs at hp;
     exact (Option.some.inj hp).symm)

set_option maxHeartbeats 3200000 in
-- connects abstract CField codes on F to Differential.no_liouville_exp_point in K'
lemma lauCheckWithη_sound {Code K' F : Type}
    [Field K'] [CharZero K'] [Differential K']
    [Field F] [CharZero F] [Differential F] [Algebra F K'] [DifferentialAlgebra F K']
    (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (O : COps Code) (M : CField Code F O)
    (hFc : ∀ z : K', z′ = 0 → ∃ c : F, algebraMap F K' c = z)
    (ιF : NFC.NF f →+* F) (hιF0 : ∀ r, (ιF r)′ = 0)
    (cC : NFC.NF f → Code) (hcC : ∀ r, M.sem (cC r) = ιF r)
    (xK : K') (ρK : UE → K')
    (hκ : algebraMap F K' (ιF (NFC.mk f [0, 1])) = ρK UT.kap)
    (xC : Code) (hxC : algebraMap F K' (M.sem xC) = xK)
    (nodes : List (UE × Code))
    (hnodes : ∀ p ∈ nodes, algebraMap F K' (M.sem p.2) = ρK p.1)
    (rθ : UE) (htrθ : Transcendental F (ρK rθ))
    (ηC : Code) (hη0 : M.sem ηC ≠ 0)
    (hθd : (ρK rθ)′ = algebraMap F K' (M.sem ηC) * ρK rθ)
    (e : UE) (ans : Bool)
    (h : lauCheckWithη f O cC xC nodes rθ ηC e = some ans)
    {ι : Type} (s : Finset ι) (cc : ι → K') (u : ι → K') (v : K')
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ F⟮ρK rθ⟯ ∧ u i ≠ 0) (hv : v ∈ F⟮ρK rθ⟯) :
    UE.val xK ρK e ≠ ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
  unfold lauCheckWithη at h
  obtain ⟨gr, hgr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gC, hgC, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨α, -, hpt⟩ := findSome_orElse_point _ _ _ _ h
  have runPt : ∀ two : Bool,
      lauAtPointη O cC ηC gC (lauPQ O gC
          (lauCompL O cC UT.kap (NFC.mk f [0, 1]) xC nodes (ueND gr.1).1)
          (lauCompL O cC UT.kap (NFC.mk f [0, 1]) xC nodes (ueND gr.1).2)) ND α two = some ans →
      UE.val xK ρK e ≠ ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
    intro two hp
    unfold lauAtPointη at hp
    dsimp only at hp
    split_ifs at hp with hboth
    rw [Bool.and_eq_true] at hboth
    obtain ⟨hpole, hcode⟩ := hboth
    set d := resPoleData ND.1 ND.2 α two
    set φ := algebraMap F K'
    set ιK : NFC.NF f →+* K' := φ.comp ιF
    have hinjθ : ∀ W : (NFC.NF f)[X], eval₂ ιK (ρK rθ) W = 0 → W = 0 := by
      intro W hW
      have h1 : aeval (ρK rθ) (W.map ιF) = 0 := by
        rw [aeval_def, eval₂_map]; exact hW
      have h2 : W.map ιF = 0 :=
        (transcendental_iff_injective.mp htrθ) (by rw [h1, map_zero])
      exact Polynomial.map_injective ιF ιF.injective (by rw [h2, Polynomial.map_zero])
    obtain ⟨hND2, hrval⟩ := UE.resToFr_val f xK ρK UT.kap rθ ιK hκ hinjθ gr.2 ND hND
    obtain ⟨hα0, hQα, hfrac⟩ :=
      resPoleChk_eval ιK (ρK rθ) ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 hpole hinjθ hND2
    have hgval : φ (M.sem gC) = UE.val xK ρK gr.1 :=
      lauCompL_sem M φ ιK cC (fun r ↦ by rw [hcC]; rfl) xK ρK UT.kap (NFC.mk f [0, 1]) hκ
        xC hxC nodes hnodes gr.1 gC hgC
    have hw0 : ((ιF d.1 * M.sem gC + (ιF d.2.1 / ιF α) * ((M.sem gC / M.sem ηC)′ - M.sem gC)) /
        (M.sem ηC * ιF α))′ ≠ 0 := by
      rcases Bool.or_eq_true_iff.mp hcode with hc | hc
      · exact lauResCodeChkF_sound M ιF hιF0 cC hcC gC _ _ ηC α d.1 d.2.1 hα0 hη0 hc
      · exact lauResCodeChkF_sound M ιF hιF0 cC hcC gC _ _ ηC α d.1 d.2.1 hα0 hη0 hc
    have hsplit := lauSplitL_val f xK ρK O cC xC nodes rθ e gr hgr
    rw [hsplit, ← hgval, hrval, hfrac]
    have hevP : ∀ R : (NFC.NF f)[X], eval₂ ιK (ρK rθ) R = aeval (ρK rθ) (R.map ιF) :=
      fun R ↦ by rw [aeval_def, eval₂_map]
    rw [hevP (toPoly d.2.2.1), hevP (toPoly d.2.2.2)]
    exact Differential.no_liouville_exp_point hFc (ρK rθ) htrθ
      (M.sem ηC) hη0 hθd
      (ιF α) (ιF d.1) (ιF d.2.1) (hιF0 α) (hιF0 d.1) (hιF0 d.2.1)
      ((map_ne_zero ιF).mpr hα0) (M.sem gC)
      ((toPoly d.2.2.1).map ιF) ((toPoly d.2.2.2).map ιF)
      (by rw [eval_map, eval₂_at_apply]; exact (map_ne_zero ιF).mpr hQα)
      hw0 s cc u v hd hv
  rcases hpt with hp | hp
  · exact runPt true hp
  · exact runPt false hp

set_option maxHeartbeats 1600000 in
-- core step above an already-constructed monomial extension (F, MF) of (KB, MB)
lemma lauStepη_core {CodeB E K' KB : Type}
    [Field E] [CharZero E] [Differential E]
    [Field K'] [CharZero K'] [Differential K'] [Algebra E K'] [DifferentialAlgebra E K']
    [Field KB] [CharZero KB] [Differential KB] [Algebra KB K'] [DifferentialAlgebra KB K']
    [Fact (Irreducible (toPoly fIae))]
    (OB : COps CodeB) (MB : CField CodeB KB OB)
    (hKBc : ∀ z : K', z′ = 0 → ∃ c : KB, algebraMap KB K' c = z)
    (x : E) (ρ : UE → E) (hκ' : (ρ UT.kap)′ = 0)
    (ι : NFC.NF fIae →+* E) (hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap)
    (hιc : ∀ r, (ι r)′ = 0)
    (ιKB : NFC.NF fIae →+* KB)
    (hιKB : ∀ r, algebraMap KB K' (ιKB r) = algebraMap E K' (ι r))
    (cCB : NFC.NF fIae → CodeB) (hcCB : ∀ r, MB.sem (cCB r) = ιKB r)
    (xCB : CodeB) (hxCB : algebraMap KB K' (MB.sem xCB) = algebraMap E K' x)
    (nodesB : List (UE × CodeB))
    (hnodesB : ∀ p ∈ nodesB, algebraMap KB K' (MB.sem p.2) = algebraMap E K' (ρ p.1))
    (rT : UE) (ηTC : CodeB)
    (rθ : UE) (ηθC : CodeB) (OF : COps (GFrac CodeB))
    (hθd : (algebraMap E K' (ρ rθ))′ =
      algebraMap KB K' (MB.sem ηθC) * algebraMap E K' (ρ rθ))
    (hθ0 : algebraMap E K' (ρ rθ) ≠ 0) (hηθ0 : MB.sem ηθC ≠ 0)
    (S : Subfield K')
    (hShom : ∀ n : ℕ, n ≠ 0 → ∀ b ∈ S,
      b′ = (n : K') * algebraMap KB K' (MB.sem ηθC) * b → b = 0)
    (e : UE) (ans : Bool)
    (h : lauCheckWithη fIae OF (fun r ↦ liftC OB (cCB r))
      (liftC OB xCB) ((rT, tC OB) :: nodesB.map fun p ↦ (p.1, liftC OB p.2))
      rθ (liftC OB ηθC) e = some ans)
    (hconst_sub : ∀ S : Subfield K', (∀ z : K', z′ = 0 → z ∈ S) →
      algebraMap E K' x ∈ S → (∀ n ∈ e.nodes, algebraMap E K' (ρ n) ∈ S) →
      ∀ z ∈ constField E K', z ∈ S)
    (hnodes_KB : ∀ n ∈ e.nodes, n = UT.kap ∨ n = rT ∨ n = rθ ∨
      ∃ b : KB, algebraMap KB K' b = algebraMap E K' (ρ n))
    (F : Type) [Field F] [CharZero F] [Differential F] [Algebra KB F] [Algebra F K']
    [IsScalarTower KB F K'] [DifferentialAlgebra F K']
    [Differential KB[X]] [Algebra KB[X] F] [IsFractionRing KB[X] F] [DifferentialAlgebra KB[X] F]
    (MF : CField (GFrac CodeB) F OF)
    (hsem_lift : ∀ c : CodeB, MF.sem (liftC OB c) = algebraMap KB[X] F (C (MB.sem c)))
    (hsem_t : MF.sem (tC OB) = algebraMap KB[X] F X)
    (hcoeF : ∀ P : KB[X],
      algebraMap F K' (algebraMap KB[X] F P) = aeval (algebraMap E K' (ρ rT)) P)
    (hSF : ∀ b : F, algebraMap F K' b ∈ S)
    {ι_s : Type} (s : Finset ι_s) (cc : ι_s → K') (u : ι_s → K') (v : K')
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ constField E K' ∧ u i ≠ 0)
    (hv : v ∈ constField E K')
    (heq : algebraMap E K' (UE.val x ρ e) = ∑ i ∈ s, cc i * logDeriv (u i) + v′) : False := by
  classical
  have hψd : ∀ z : E, (algebraMap E K' z)′ = algebraMap E K' z′ := fun z ↦ deriv_algebraMap z
  obtain ⟨ιF, hιF_def⟩ : ∃ ιF : NFC.NF fIae →+* F, ιF = (algebraMap KB F).comp ιKB := ⟨_, rfl⟩
  have hKBF : ∀ b : KB, algebraMap F K' (algebraMap KB F b) = algebraMap KB K' b :=
    fun b ↦ (IsScalarTower.algebraMap_apply KB F K' b).symm
  have hιFK : ∀ r, algebraMap F K' (ιF r) = algebraMap KB K' (ιKB r) := fun r ↦ by
    rw [hιF_def]; exact hKBF (ιKB r)
  have hιF0 : ∀ r, (ιF r)′ = 0 := fun r ↦ by
    apply (algebraMap F K').injective
    rw [← deriv_algebraMap, hιFK, hιKB, hψd, hιc, map_zero, map_zero]
  have hliftK : ∀ c : CodeB, algebraMap F K' (MF.sem (liftC OB c)) =
      algebraMap KB K' (MB.sem c) := fun c ↦ by
    rw [hsem_lift, hcoeF, aeval_C]
  have hcCF : ∀ r, MF.sem (liftC OB (cCB r)) = ιF r := fun r ↦ by
    apply (algebraMap F K').injective
    rw [hliftK, hcCB, hιFK]
  have hxCF : algebraMap F K' (MF.sem (liftC OB xCB)) = algebraMap E K' x := by
    rw [hliftK, hxCB]
  have htCF : algebraMap F K' (MF.sem (tC OB)) = algebraMap E K' (ρ rT) := by
    rw [hsem_t, hcoeF, aeval_X]
  have hnodesF : ∀ p ∈ (rT, tC OB) :: nodesB.map fun p ↦ (p.1, liftC OB p.2),
      algebraMap F K' (MF.sem p.2) = algebraMap E K' (ρ p.1) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact htCF
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      change algebraMap F K' (MF.sem (liftC OB q.2)) = algebraMap E K' (ρ q.1)
      rw [hliftK, hnodesB q hq]
  have hθKd : (algebraMap E K' (ρ rθ))′ =
      algebraMap F K' (MF.sem (liftC OB ηθC)) * algebraMap E K' (ρ rθ) := by
    rw [hliftK, hθd]
  have hη0 : MF.sem (liftC OB ηθC) ≠ 0 := by
    intro h0
    apply hηθ0
    apply (algebraMap KB K').injective
    rw [← hliftK, h0, map_zero, map_zero]
  have htrθ : Transcendental F (algebraMap E K' (ρ rθ)) := by
    refine transcendental_exponential (MF.sem (liftC OB ηθC)) hθ0 hθKd fun n hn b hb ↦ ?_
    apply (algebraMap F K').injective
    rw [map_zero]
    refine hShom n hn _ (hSF b) ?_
    have h1 := congrArg (algebraMap F K') hb
    rw [← deriv_algebraMap, map_mul, map_mul, map_natCast, hliftK] at h1
    exact h1
  have hFc : ∀ z : K', z′ = 0 → ∃ c : F, algebraMap F K' c = z := fun z hz ↦ by
    obtain ⟨c, hc⟩ := hKBc z hz
    exact ⟨algebraMap KB F c, (hKBF c).trans hc⟩
  have hBc : ∀ z : K', z′ = 0 → z ∈ F⟮algebraMap E K' (ρ rθ)⟯ := fun z hz ↦ by
    obtain ⟨c, rfl⟩ := hFc z hz
    exact (F⟮algebraMap E K' (ρ rθ)⟯).algebraMap_mem c
  have hcf : ∀ z ∈ constField E K', z ∈ F⟮algebraMap E K' (ρ rθ)⟯ :=
    hconst_sub (F⟮algebraMap E K' (ρ rθ)⟯).toSubfield hBc
      (by
        rw [← hxCB, ← hKBF]
        exact (F⟮algebraMap E K' (ρ rθ)⟯).algebraMap_mem (algebraMap KB F (MB.sem xCB)))
      (fun n hn ↦ by
        rcases hnodes_KB n hn with rfl | rfl | rfl | ⟨b, hb⟩
        · exact hBc _ (by rw [hψd, hκ', map_zero])
        · rw [← htCF]; exact (F⟮algebraMap E K' (ρ rθ)⟯).algebraMap_mem (MF.sem (tC OB))
        · exact mem_adjoin_simple_self F _
        · rw [← hb, ← hKBF]
          exact (F⟮algebraMap E K' (ρ rθ)⟯).algebraMap_mem (algebraMap KB F b))
  have hκF : algebraMap F K' (ιF (NFC.mk fIae [0, 1])) = algebraMap E K' (ρ UT.kap) := by
    rw [hιFK (NFC.mk fIae [0, 1]), hιKB (NFC.mk fIae [0, 1]), hιg]
  have hval_eq : UE.val (algebraMap E K' x) (fun n ↦ algebraMap E K' (ρ n)) e =
      ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
    rw [← val_map_hom (algebraMap E K') x ρ e, heq]
  exact lauCheckWithη_sound fIae OF MF hFc ιF hιF0
    (fun r ↦ liftC OB (cCB r)) hcCF (algebraMap E K' x) (fun n ↦ algebraMap E K' (ρ n)) hκF
    (liftC OB xCB) hxCF ((rT, tC OB) :: nodesB.map fun p ↦ (p.1, liftC OB p.2)) hnodesF
    rθ htrθ (liftC OB ηθC) hη0 hθKd e ans h s cc u v
    (fun i hi ↦ ⟨(hd i hi).1, hcf (u i) (hd i hi).2.1, (hd i hi).2.2⟩) (hcf v hv) hval_eq

-- single monomial step F = KB⟮T⟯ above an abstract base CField MB on KB
lemma lauStepη_sound {CodeB E K' KB : Type}
    [Field E] [CharZero E] [Differential E]
    [Field K'] [CharZero K'] [Differential K'] [Algebra E K'] [DifferentialAlgebra E K']
    [Field KB] [CharZero KB] [Differential KB] [Algebra KB K'] [DifferentialAlgebra KB K']
    [Fact (Irreducible (toPoly fIae))] [DecidableEq CodeB]
    (OB : COps CodeB) (MB : CField CodeB KB OB)
    (hKBc : ∀ z : K', z′ = 0 → ∃ c : KB, algebraMap KB K' c = z)
    (x : E) (ρ : UE → E) (hκ' : (ρ UT.kap)′ = 0)
    (ι : NFC.NF fIae →+* E) (hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap)
    (hιc : ∀ r, (ι r)′ = 0)
    (ιKB : NFC.NF fIae →+* KB)
    (hιKB : ∀ r, algebraMap KB K' (ιKB r) = algebraMap E K' (ι r))
    (cCB : NFC.NF fIae → CodeB) (hcCB : ∀ r, MB.sem (cCB r) = ιKB r)
    (xCB : CodeB) (hxCB : algebraMap KB K' (MB.sem xCB) = algebraMap E K' x)
    (nodesB : List (UE × CodeB))
    (hnodesB : ∀ p ∈ nodesB, algebraMap KB K' (MB.sem p.2) = algebraMap E K' (ρ p.1))
    (rT : UE) (ηTC : CodeB)
    (hTd : (algebraMap E K' (ρ rT))′ =
      algebraMap KB K' (MB.sem ηTC) * algebraMap E K' (ρ rT))
    (htrT : Transcendental KB (algebraMap E K' (ρ rT)))
    (rθ : UE) (ηθC : CodeB)
    (hθd : (algebraMap E K' (ρ rθ))′ =
      algebraMap KB K' (MB.sem ηθC) * algebraMap E K' (ρ rθ))
    (hθ0 : algebraMap E K' (ρ rθ) ≠ 0) (hηθ0 : MB.sem ηθC ≠ 0)
    (S : Subfield K') (hSB : ∀ b : KB, algebraMap KB K' b ∈ S)
    (hST : algebraMap E K' (ρ rT) ∈ S)
    (hShom : ∀ n : ℕ, n ≠ 0 → ∀ b ∈ S,
      b′ = (n : K') * algebraMap KB K' (MB.sem ηθC) * b → b = 0)
    (e : UE) (ans : Bool)
    (h : lauCheckWithη fIae (OB.monomialF [OB.zero, ηTC]) (fun r ↦ liftC OB (cCB r))
      (liftC OB xCB) ((rT, tC OB) :: nodesB.map fun p ↦ (p.1, liftC OB p.2))
      rθ (liftC OB ηθC) e = some ans)
    (hconst_sub : ∀ S : Subfield K', (∀ z : K', z′ = 0 → z ∈ S) →
      algebraMap E K' x ∈ S → (∀ n ∈ e.nodes, algebraMap E K' (ρ n) ∈ S) →
      ∀ z ∈ constField E K', z ∈ S)
    (hnodes_KB : ∀ n ∈ e.nodes, n = UT.kap ∨ n = rT ∨ n = rθ ∨
      ∃ b : KB, algebraMap KB K' b = algebraMap E K' (ρ n))
    {ι_s : Type} (s : Finset ι_s) (cc : ι_s → K') (u : ι_s → K') (v : K')
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ constField E K' ∧ u i ≠ 0)
    (hv : v ∈ constField E K')
    (heq : algebraMap E K' (UE.val x ρ e) = ∑ i ∈ s, cc i * logDeriv (u i) + v′) : False := by
  have hwT : (algebraMap E K' (ρ rT))′ =
      aeval (algebraMap E K' (ρ rT)) (C (MB.sem ηTC) * X : KB[X]) := by
    rw [map_mul, aeval_C, aeval_X, hTd]
  let _ := algebraAdjoinSimple (F := KB) (algebraMap E K' (ρ rT))
  let _ : Differential KB[X] := polynomialOfDeriv (C (MB.sem ηTC) * X)
  let _ : Differential (KB⟮algebraMap E K' (ρ rT)⟯) :=
    differentialOfDerivClosed
      (derivClosed_adjoin_simple (algebraMap E K' (ρ rT)) (C (MB.sem ηTC) * X) hwT)
  have _ : IsFractionRing KB[X] (KB⟮algebraMap E K' (ρ rT)⟯) :=
    isFractionRing_adjoin_simple (algebraMap E K' (ρ rT)) htrT
  have _ : DifferentialAlgebra KB[X] (KB⟮algebraMap E K' (ρ rT)⟯) :=
    differentialAlgebra_adjoin_simple (algebraMap E K' (ρ rT)) (C (MB.sem ηTC) * X) hwT
  have _ : DifferentialAlgebra (KB⟮algebraMap E K' (ρ rT)⟯) K' :=
    differentialAlgebra_of_derivClosed
      (derivClosed_adjoin_simple (algebraMap E K' (ρ rT)) (C (MB.sem ηTC) * X) hwT)
  have _ : CharZero (KB⟮algebraMap E K' (ρ rT)⟯) :=
    charZero_of_injective_algebraMap (algebraMap KB (KB⟮algebraMap E K' (ρ rT)⟯)).injective
  have hWT : GPoly.toPoly MB [OB.zero, ηTC] = C (MB.sem ηTC) * X := by
    rw [GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, MB.sem_zero]
    simp
  have hDT : ∀ P : KB[X], P′ = implicitDeriv (GPoly.toPoly MB [OB.zero, ηTC]) P := fun P ↦ by
    rw [hWT]; rfl
  have hSF : ∀ b : KB⟮algebraMap E K' (ρ rT)⟯,
      algebraMap (KB⟮algebraMap E K' (ρ rT)⟯) K' b ∈ S := by
    let N : IntermediateField KB K' := { S with algebraMap_mem' := hSB }
    have hle : KB⟮algebraMap E K' (ρ rT)⟯ ≤ N := adjoin_simple_le_iff.mpr hST
    exact fun b ↦ hle b.2
  exact lauStepη_core OB MB hKBc x ρ hκ' ι hιg hιc ιKB hιKB cCB hcCB xCB hxCB nodesB hnodesB
    rT ηTC rθ ηθC (OB.monomialF [OB.zero, ηTC]) hθd hθ0 hηθ0 S hShom e ans h hconst_sub hnodes_KB
    (KB⟮algebraMap E K' (ρ rT)⟯)
    (MB.monomialInF [OB.zero, ηTC] (KB⟮algebraMap E K' (ρ rT)⟯) hDT)
    (fun c ↦ sem_liftC_monomialIn MB _ hDT c)
    (sem_tC_monomialIn MB _ hDT)
    (fun P ↦ algebraMap_adjoinSimple (algebraMap E K' (ρ rT)) P)
    hSF s cc u v hd hv heq

end SoundnessL

/-! ### The decider over the height-two exponential base -/

/-- Equality of the codes of `ℚ(i)(x)(v₁)` is decidable (for the fast path of
`COps.monomialF`); stated in two steps, the instance search does not find the second alone. -/
instance instDecEqXE2C2 (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] :
    DecidableEq (XE2C2 f) := fun a b ↦ instDecidableEqProd a b

instance instDecEqGFracXE2C2 (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] :
    DecidableEq (GFrac (XE2C2 f)) := fun a b ↦ instDecidableEqProd a b

/-- (a195) The cross product `s_θ c_T − s_T c_θ`, `c_T`, `c_θ` the coefficients of `s_T`, `s_θ`
at the top index of `s_T`. When it is not `0`, `s_θ` is not a rational multiple of `s_T`
(`lxCross_ne`), also when their degrees in `v₂` are equal. -/
def lxCross {α : Type*} (O : COps α) (PT Pθ : GPoly α) : GPoly α :=
  let j := (GPoly.trim O PT).length - 1
  GPoly.sub O (GPoly.mul O Pθ [PT.getD j O.zero]) (GPoly.mul O PT [Pθ.getD j O.zero])

lemma gpoly_coeff_sem {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) :
    ∀ (p : GPoly α) (j : ℕ), (GPoly.toPoly M p).coeff j = M.sem (p.getD j O.zero)
  | [], j => by simp [GPoly.toPoly_nil, M.sem_zero]
  | a :: p, 0 => by simp [GPoly.toPoly_cons]
  | a :: p, j + 1 => by
    simp only [GPoly.toPoly_cons, coeff_add, coeff_C_succ, coeff_X_mul, zero_add,
      List.getD_cons_succ]
    exact gpoly_coeff_sem M p j

lemma lxCross_ne {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α}
    (M : CField α K O) (PT Pθ : GPoly α) (h : GPoly.isZero O (lxCross O PT Pθ) = false)
    (n : ℕ) (hn : n ≠ 0) (k : ℤ)
    (heq : C (n : K) * GPoly.toPoly M Pθ = C (k : K) * GPoly.toPoly M PT) : False := by
  set j := (GPoly.trim O PT).length - 1
  have hc := congrArg (fun P : K[X] ↦ P.coeff j) heq
  simp only [coeff_C_mul, gpoly_coeff_sem M] at hc
  have hz : GPoly.toPoly M (lxCross O PT Pθ) = 0 := by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : C (n : K) * GPoly.toPoly M (lxCross O PT Pθ) = 0 := by
      simp only [lxCross, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_cons,
        GPoly.toPoly_nil, mul_zero, add_zero]
      have e1 : C (n : K) * (GPoly.toPoly M Pθ * C (M.sem (PT.getD j O.zero)) -
          GPoly.toPoly M PT * C (M.sem (Pθ.getD j O.zero))) =
          (C (n : K) * GPoly.toPoly M Pθ) * C (M.sem (PT.getD j O.zero)) -
          GPoly.toPoly M PT * C ((n : K) * M.sem (Pθ.getD j O.zero)) := by
        rw [C_mul]; ring
      rw [e1, heq, hc, C_mul]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (C_eq_zero.mp h2) hnK
    · exact h2
  rw [(GPoly.isZero_iff M _).mpr hz] at h
  exact Bool.noConfusion h

/-- Try `v₁ = exp a₁`, `v₂ = exp a₂`, `T = exp aT`, `θ = exp aθ`. -/
def lx2Try (a₁ a₂ aT aθ e : UE) : Option Bool :=
  let rv₁ := UE.exp a₁
  let rv₂ := UE.exp a₂
  let rT := UE.exp aT
  let rθ := UE.exp aθ
  if hf : Kron.irredQ fIae = true then
    let _ : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if kfreeP .x a₁ && kfreeP rv₁ a₂ && nodesIn e [UT.kap, rv₁, rv₂, rT, rθ] then
      (polyK fIae UT.kap a₁).bind fun p₁ ↦
        if CPoly.isZero (CPoly.deriv p₁) then none
        else
          (poly1Of fIae rv₁ a₂).bind fun a₂P ↦
            let η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
            if 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length then
              let O₂ := xe2O2 fIae p₁
              let w₃ : XE2P2 fIae := [O₂.zero, (η₂P, [(xe2O1 fIae).one])]
              (topNodeInfoC fIae p₁ w₃ rv₁ rv₂ rT).bind fun iT ↦
                (topNodeInfoC fIae p₁ w₃ rv₁ rv₂ rθ).bind fun iθ ↦
                  if GPoly.isZero O₂ iT.2.2.1 && GPoly.isZero O₂ iθ.2.2.1 &&
                      !GPoly.isZero O₂ iT.2.2.2 && !GPoly.isZero O₂ iθ.2.2.2 &&
                      (decide ((GPoly.trim O₂ iT.2.2.2).length ≠
                        (GPoly.trim O₂ iθ.2.2.2).length) ||
                        !GPoly.isZero O₂ (lxCross O₂ iT.2.2.2 iθ.2.2.2)) then
                    lauCheckWithη fIae
                      ((O₂.monomialF w₃).monomialF [(O₂.monomialF w₃).zero,
                        (GPoly.mul O₂ [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iT.2.2.2, [O₂.one])])
                      (fun r ↦ liftC (O₂.monomialF w₃) (liftC O₂ (xe2Cst2 fIae r)))
                      (liftC (O₂.monomialF w₃) (liftC O₂ (xe2X2 fIae)))
                      ((rT, tC (O₂.monomialF w₃)) ::
                        [(rv₁, liftC O₂ (xe2V1 fIae)), (rv₂, tC O₂)].map
                          fun p ↦ (p.1, liftC (O₂.monomialF w₃) p.2))
                      rθ
                      (liftC (O₂.monomialF w₃)
                        (GPoly.mul O₂ [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2, [O₂.one]))
                      e
                  else none
            else none
    else none
  else none

/-- Core decider: exactly four exponential nodes, in every order. -/
def lx2Decide0 (e : UE) : Option Bool :=
  let exps := (expNodes e).filterMap fun s ↦ match s with | .exp a => some a | _ => none
  if exps.length = 4 then
    exps.findSome? fun a₁ ↦
      exps.findSome? fun a₂ ↦
        exps.findSome? fun aT ↦
          exps.findSome? fun aθ ↦ lx2Try a₁ a₂ aT aθ e
  else none

/-- **Residue decider for a rational function of `θ = exp(i s)` over `ℚ(i)(x, v₁, v₂, T)`**
(`cos(x) tan(exp(exp x))`), with `i` padded via `padKRun` when absent. -/
def lx2Decide (e : UE) : Option Bool :=
  padKRun lx2Decide0 (-1) e

section SoundnessX

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the base model, K₃ = K₂⟮v₂⟯ with its code model, the two transcendence proofs
theorem lx2Try_spec (a₁ a₂ aT aθ e : UE) (ans : Bool)
    (h : lx2Try a₁ a₂ aT aθ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold lx2Try at h
  dsimp only at h
  set rv₁ := UE.exp a₁
  set rv₂ := UE.exp a₂
  set rT := UE.exp aT
  set rθ := UE.exp aθ
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hgate, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true] at hgate
  obtain ⟨⟨hkf₁, hkf₂⟩, hN⟩ := hgate
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκm : UT.kap ∈ e.nodes := hmem _ (by simp)
  have hrv₁m : rv₁ ∈ e.nodes := hmem _ (by simp)
  have hrv₂m : rv₂ ∈ e.nodes := hmem _ (by simp)
  have hTm : rT ∈ e.nodes := hmem _ (by simp)
  have hθm : rθ ∈ e.nodes := hmem _ (by simp)
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hdp₁, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨a₂P, ha₂P, h⟩ := Option.bind_eq_some_iff.mp h
  set η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
  obtain ⟨hη₂_deg, h⟩ := Option.ite_none_right_eq_some.mp h
  set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
  obtain ⟨iT, hiT, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨iθ, hiθ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hchk, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨hTre, hθre⟩, hTim⟩, hθim⟩, hlen⟩ := hchk
  have hans : ans = false := lauCheckWithη_ans fIae _ _ _ _ _ _ _ _ h
  rw [hans]
  simp only [Bool.false_eq_true, false_iff]
  intro hEl
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by push_cast at hκn; exact hκn
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; linear_combination hκ2
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  obtain ⟨hv₁dE, hv₁0E⟩ := hR.2.1 a₁ hrv₁m
  obtain ⟨hv₂dE, hv₂0E⟩ := hR.2.1 a₂ hrv₂m
  have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
    polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
  set lv₁E := eval₂ ι x (derivative (toPoly p₁))
  have ha₁d : (UE.val x ρ a₁)′ = lv₁E := by
    rw [ha₁v, deriv_eval₂_const ι hιc x hx]
  have hv₁E : (ρ rv₁)′ = lv₁E * ρ rv₁ := by rw [hv₁dE, ha₁d]
  have hl₁0E : lv₁E ≠ 0 := by
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    exact hdp₁ ((CPoly.isZero_iff _).mpr h1)
  obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
    (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
  set ψ := algebraMap E K'
  have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
  have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
  set xK := ψ x
  set ρK : UE → K' := fun n ↦ ψ (ρ n)
  set ιK : NFC.NF fIae →+* K' := ψ.comp ι
  have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
  have hιKc : ∀ r, (ιK r)′ = 0 := fun r ↦ by change (ψ (ι r))′ = 0; rw [hψd, hιc, map_zero]
  have hιKg : ιK (NFC.mk fIae [0, 1]) = ρK UT.kap := congrArg ψ hιg
  have hκK2 : ιK (NFC.mk fIae [0, 1]) ^ 2 = -1 := by
    change (ψ (ι (NFC.mk fIae [0, 1]))) ^ 2 = -1
    rw [hιg, ← map_pow, hκ2, map_neg, map_one]
  have hκK2' : ρK UT.kap ^ 2 = -1 := by rw [← hιKg]; exact hκK2
  have hκK' : (ρK UT.kap)′ = 0 := by change (ψ (ρ UT.kap))′ = 0; rw [hψd, hκ', map_zero]
  have hκK0 : ρK UT.kap ≠ 0 := fun h0 ↦ by rw [h0] at hκK2'; norm_num at hκK2'
  set v₁K := ρK rv₁
  set v₂K := ρK rv₂
  set lv₁K := ψ lv₁E
  have hv₁0K : v₁K ≠ 0 := (map_ne_zero ψ).mpr hv₁0E
  have hv₂0K : v₂K ≠ 0 := (map_ne_zero ψ).mpr hv₂0E
  have hv₁K : v₁K′ = lv₁K * v₁K := by
    change (ψ (ρ rv₁))′ = _; rw [hψd, hv₁E, map_mul]
  have hlv₁K_eq : lv₁K = eval₂ ιK xK (derivative (toPoly p₁)) := by
    change ψ (eval₂ ι x (derivative (toPoly p₁))) = _
    rw [hom_eval₂]
  have hl₁K : lv₁K ∈ Differential.XP.PX xK := by
    rw [hlv₁K_eq]; exact eval₂_mem_PX ιK hιKc xK _
  have hl₁0K : lv₁K ≠ 0 := (map_ne_zero ψ).mpr hl₁0E
  have hlp₁K : ∃ q ∈ Differential.XP.PX xK, q′ = lv₁K :=
    ⟨eval₂ ιK xK (toPoly p₁), eval₂_mem_PX ιK hιKc xK _,
      by rw [deriv_eval₂_const ιK hιKc xK hxK, hlv₁K_eq]⟩
  have BM : XE2BaseModel p₁ K' ιK xK v₁K :=
    mkXE2BaseModel p₁ K' ιK hιKc xK v₁K lv₁K hxK hv₁0K hv₁K hlv₁K_eq hl₁K hl₁0K
  have ha₂_evK : ev1 BM a₂P = UE.val xK ρK a₂ := poly1Of_val BM ρK rv₁ rfl a₂ a₂P ha₂P
  set lv₂K := ev1 BM η₂P
  have hlv₂_eq : lv₂K = (UE.val xK ρK a₂)′ := by
    change ev1 BM (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
    rw [← deriv_ev1 BM a₂P, ha₂_evK]
  have hv₂K : v₂K′ = lv₂K * v₂K := by
    change (ψ (ρ rv₂))′ = _
    rw [hψd, hv₂dE, map_mul, hlv₂_eq, ← xe2_val_map_hom ψ x ρ a₂, hψd]
  have ha₁dK : (UE.val xK ρK a₁)′ = lv₁K := by
    rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
  have hSQ2dK : ∀ z ∈ SQ ({xK, v₁K} : Set K'), z′ ∈ SQ ({xK, v₁K} : Set K') :=
    xe2_SQ2_deriv xK ρK hxK a₁ hkf₁ v₁K (by rw [ha₁dK]; exact hv₁K)
  have hlv₁S : lv₁K ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    have h1 : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
      kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
    have h2 := SQ_deriv ({xK} : Set K')
      (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) h1
    rw [ha₁dK] at h2
    exact SQ_mono (by intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact Or.inl rfl) h2
  have hlv₂S2 : lv₂K ∈ SQ ({xK, v₁K} : Set K') := by
    have h1 : UE.val xK ρK a₂ ∈ SQ ({xK, v₁K} : Set K') :=
      kfreeP_mem xK ρK rv₁ ({xK, v₁K} : Set K') (Or.inl rfl)
        (fun a ha ↦ by rw [ha]; exact Subring.subset_closure (Or.inl (Or.inr rfl))) a₂ hkf₂
    have h2 := hSQ2dK _ h1
    rwa [← hlv₂_eq] at h2
  have hsub23 : ({xK, v₁K} : Set K') ⊆ ({xK, v₁K, v₂K} : Set K') := by
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
  have hlv₂S : lv₂K ∈ SQ ({xK, v₁K, v₂K} : Set K') := SQ_mono hsub23 hlv₂S2
  have hl₂K : lv₂K ∈ Differential.XB.PXV xK v₁K :=
    Differential.XB.SQ2_le_PXV xK v₁K hlv₂S2
  have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by
    rw [h0] at hη₂_deg; cases hη₂_deg
  have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
  have hlv₂_out : lv₂K ∉ (Differential.Fl xK [] : Set K') := by
    intro hmem'
    obtain ⟨c₁, hc₁⟩ := BM.mem_Fl₀ lv₂K hmem'
    have heqP : GPoly.toPoly BM.M₁ η₂P = C c₁ := by
      apply IsFractionRing.injective BM.K₁[X] BM.K₂
      apply (algebraMap BM.K₂ K').injective
      rw [BM.hcoe₁, BM.hcoe₁, eval₂_C, hc₁]
      rfl
    rw [heqP, natDegree_C] at hdeg_η₂
    omega
  obtain ⟨η₂_K₂, hη₂_def⟩ : ∃ η : BM.K₂,
      η = algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P) := ⟨_, rfl⟩
  have hη₂_L : algebraMap BM.K₂ K' η₂_K₂ = lv₂K := by rw [hη₂_def]; exact BM.hcoe₁ _
  have htr_v₂ : Transcendental BM.K₂ v₂K :=
    Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0K
      (by rw [← hη₂_def, hη₂_L, hv₂K])
  have hinj_v₂ : Function.Injective (aeval v₂K : BM.K₂[X] →ₐ[BM.K₂] K') :=
    transcendental_iff_injective.mp htr_v₂
  have hSQ3_Fl2 : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z ∈ Differential.Fl xK [v₂K, v₁K] := by
    have hle : SQ ({xK, v₁K, v₂K} : Set K') ≤ (Differential.Fl xK [v₂K, v₁K]).toSubring := by
      rw [SQ, Subring.closure_le]
      intro w hw
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
      rcases hw with (rfl | rfl | rfl) | ⟨q, rfl⟩
      · exact Differential.x_mem_Fl xK [v₂K, v₁K]
      · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
      · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
      · exact SubfieldClass.ratCast_mem (Differential.Fl xK [v₂K, v₁K]) q
    exact fun z hz ↦ hle hz
  have hSQ3_deriv : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z′ ∈ SQ ({xK, v₁K, v₂K} : Set K') :=
    fun z hz ↦ SQ_deriv _ (fun t ht ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · rw [hxK]; exact one_mem _
      · rw [hv₁K]; exact mul_mem hlv₁S (Subring.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
      · rw [hv₂K]
        exact mul_mem hlv₂S
          (Subring.subset_closure (Or.inl (Or.inr (Or.inr (Set.mem_singleton_iff.mpr rfl)))))) hz
  -- `BaseOK` on `Fl xK [v₂K, v₁K]` with `A = κ · SQ {xK, v₁K, v₂K}`
  let A : AddSubgroup K' :=
    { carrier := {μ | ∃ s₃ ∈ SQ ({xK, v₁K, v₂K} : Set K'), μ = ρK UT.kap * s₃}
      add_mem' := by
        rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
        exact ⟨s₁ + s₂, add_mem hs₁ hs₂, by ring⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := by
        rintro _ ⟨s₁, hs₁, rfl⟩
        exact ⟨-s₁, neg_mem hs₁, by ring⟩ }
  have hB : Differential.XB.BaseOK xK [v₂K, v₁K] A :=
    { closed := by
        have hgen₁ : Differential.XP.GenP xK [(v₁K, lv₁K)] := fun g hg ↦ by
          rw [List.mem_singleton.mp hg]
          exact ⟨hv₁0K, hv₁K, hl₁K, hlp₁K⟩
        have hcl₁ : DerivClosed (Differential.Fl xK [v₁K]) :=
          Differential.XP.derivClosed_Fl' xK [(v₁K, lv₁K)] hgen₁ hxK
        change DerivClosed (Differential.Fl xK [v₁K] ⊔ (constants K')⟮v₂K⟯)
        refine hcl₁.adjoin v₂K ?_
        rw [hv₂K]
        exact mul_mem
          ((le_sup_left : Differential.Fl xK [v₁K] ≤ _)
            (Differential.XB.PXV_le_Fl xK v₁K hl₂K))
          ((le_sup_right : _ ≤ Differential.Fl xK [v₁K] ⊔ _)
            (mem_adjoin_simple_self _ v₂K))
      sub := by
        rintro _ ⟨s₃, hs₃, rfl⟩
        exact mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 s₃ hs₃)
      hom := by
        rintro _ ⟨s₃, hs₃, rfl⟩ hμ0 e' he' hde'
        exact Differential.XB.hom_exp2Base xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
          v₂K lv₂K hv₂0K hv₂K hlv₁S hl₂K hlv₂_out hlv₂S (ρK UT.kap)
          hκK2' hκK' s₃ hs₃ hμ0 e' he' hde' }
  -- the two top nodes
  have hNdK : ∀ N ∈ e.nodes, ∀ a, N = .exp a →
      (ρK N)′ = (UE.val xK ρK a)′ * ρK N ∧ ρK N ≠ 0 := by
    intro N hN' a ha
    have hm0 : UE.exp a ∈ e.nodes := ha ▸ hN'
    obtain ⟨hdE, h0E⟩ := hR.2.1 a hm0
    refine ⟨?_, (map_ne_zero ψ).mpr (by rw [ha]; exact h0E)⟩
    rw [ha]
    change (ψ (ρ (.exp a)))′ = _
    rw [hψd, hdE, map_mul, ← xe2_val_map_hom ψ x ρ a, hψd]
  obtain ⟨hT0, hTd, hTl, hTRe1, hTIm1, -, hTIm2, -, -⟩ :=
    topNodeInfoC_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK2' hκK' hSQ2dK rT
      (hNdK rT hTm) iT hiT
  obtain ⟨hθ0, hθd, hθl, hθRe1, hθIm1, -, hθIm2, -, -⟩ :=
    topNodeInfoC_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK2' hκK' hSQ2dK rθ
      (hNdK rθ hθm) iθ hiθ
  have hTre0 : (UE.val xK ρK iT.1)′ = 0 := by
    rw [← hTRe1]
    change aeval v₂K (GPoly.toPoly BM.M₂ iT.2.2.1) = 0
    rw [(GPoly.isZero_iff BM.M₂ _).mp hTre, map_zero]
  have hθre0 : (UE.val xK ρK iθ.1)′ = 0 := by
    rw [← hθRe1]
    change aeval v₂K (GPoly.toPoly BM.M₂ iθ.2.2.1) = 0
    rw [(GPoly.isZero_iff BM.M₂ _).mp hθre, map_zero]
  set sT : K' := xe2Ev2 BM v₂K iT.2.2.2
  set sθ : K' := xe2Ev2 BM v₂K iθ.2.2.2
  have hPT0 : GPoly.toPoly BM.M₂ iT.2.2.2 ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff BM.M₂ _).mpr h0] at hTim; cases hTim
  have hPθ0 : GPoly.toPoly BM.M₂ iθ.2.2.2 ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff BM.M₂ _).mpr h0] at hθim; cases hθim
  have hsT0 : sT ≠ 0 := fun h0 ↦ hPT0 (hinj_v₂ (by rw [map_zero]; exact h0))
  have hsθ0 : sθ ≠ 0 := fun h0 ↦ hPθ0 (hinj_v₂ (by rw [map_zero]; exact h0))
  have hsTS : sT ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    rw [hTIm1]; exact hSQ3_deriv _ hTIm2
  have hsθS : sθ ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    rw [hθIm1]; exact hSQ3_deriv _ hθIm2
  have hTd' : (ρK rT)′ = (ρK UT.kap * sT) * ρK rT := by
    rw [hTd, hTl, hTre0, zero_add, ← hTIm1]
  have hθd' : (ρK rθ)′ = (ρK UT.kap * sθ) * ρK rθ := by
    rw [hθd, hθl, hθre0, zero_add, ← hθIm1]
  have hout : ∀ (n : ℕ), n ≠ 0 → ∀ k : ℤ, (n : K') * sθ ≠ (k : K') * sT := by
    intro n hn k hk
    have h1 : aeval v₂K (C (n : BM.K₂) * GPoly.toPoly BM.M₂ iθ.2.2.2) =
        aeval v₂K (C (k : BM.K₂) * GPoly.toPoly BM.M₂ iT.2.2.2) := by
      rw [map_mul, map_mul, aeval_C, aeval_C, map_natCast, map_intCast]
      exact hk
    have h2 := hinj_v₂ h1
    rcases hlen with hlen | hcross
    swap
    · exact lxCross_ne BM.M₂ _ _ hcross n hn k h2
    -- the degrees of `s_T` and `s_θ` in `v₂` differ
    have hnatT : (GPoly.toPoly BM.M₂ iT.2.2.2).natDegree =
        (GPoly.trim (xe2O2 fIae p₁) iT.2.2.2).length - 1 := by
      have htr : GPoly.trim (xe2O2 fIae p₁) iT.2.2.2 ≠ [] := fun h0 ↦ by
        apply hPT0
        rw [← GPoly.toPoly_trim BM.M₂, h0, GPoly.toPoly_nil]
      exact (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr).1
    have htrθne : GPoly.trim (xe2O2 fIae p₁) iθ.2.2.2 ≠ [] := fun h0 ↦ by
      apply hPθ0
      rw [← GPoly.toPoly_trim BM.M₂, h0, GPoly.toPoly_nil]
    have htrTne : GPoly.trim (xe2O2 fIae p₁) iT.2.2.2 ≠ [] := fun h0 ↦ by
      apply hPT0
      rw [← GPoly.toPoly_trim BM.M₂, h0, GPoly.toPoly_nil]
    have hnatθ : (GPoly.toPoly BM.M₂ iθ.2.2.2).natDegree =
        (GPoly.trim (xe2O2 fIae p₁) iθ.2.2.2).length - 1 :=
      (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htrθne).1
    have hdegne : (GPoly.toPoly BM.M₂ iT.2.2.2).natDegree ≠
        (GPoly.toPoly BM.M₂ iθ.2.2.2).natDegree := by
      have h1 := List.length_pos_of_ne_nil htrTne
      have h2 := List.length_pos_of_ne_nil htrθne
      omega
    have hnK : (n : BM.K₂) ≠ 0 := Nat.cast_ne_zero.mpr hn
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, C_0, zero_mul] at h2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact hnK (C_eq_zero.mp h3)
      · exact hPθ0 h3
    · have hkK : (k : BM.K₂) ≠ 0 := Int.cast_ne_zero.mpr hk0
      have h3 := congrArg natDegree h2
      rw [natDegree_C_mul hnK, natDegree_C_mul hkK] at h3
      exact hdegne h3.symm
  -- `K₃ = K₂⟮v₂⟯` with its code model
  have hwv₂ : v₂K′ = aeval v₂K (C η₂_K₂ * X : BM.K₂[X]) := by
    rw [map_mul, aeval_C, aeval_X, hη₂_L, hv₂K]
  let _ := algebraAdjoinSimple (F := BM.K₂) v₂K
  let _ : Differential BM.K₂[X] := polynomialOfDeriv (C η₂_K₂ * X)
  let _ : Differential ((BM.K₂)⟮v₂K⟯) :=
    differentialOfDerivClosed (derivClosed_adjoin_simple v₂K (C η₂_K₂ * X) hwv₂)
  have _ : IsFractionRing BM.K₂[X] ((BM.K₂)⟮v₂K⟯) := isFractionRing_adjoin_simple v₂K htr_v₂
  have _ : DifferentialAlgebra BM.K₂[X] ((BM.K₂)⟮v₂K⟯) :=
    differentialAlgebra_adjoin_simple v₂K (C η₂_K₂ * X) hwv₂
  have _ : DifferentialAlgebra ((BM.K₂)⟮v₂K⟯) K' :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple v₂K (C η₂_K₂ * X) hwv₂)
  have _ : CharZero ((BM.K₂)⟮v₂K⟯) :=
    charZero_of_injective_algebraMap (algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯)).injective
  have hsem_η₂ : BM.M₂.sem (η₂P, [(xe2O1 fIae).one]) = η₂_K₂ := by
    rw [hη₂_def, BM.sem_M₂_eq, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      BM.M₁.sem_one, map_one, map_one, div_one]
  have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
  have hw₃_eq : GPoly.toPoly BM.M₂ w₃ = C η₂_K₂ * X := by
    simp [w₃, hO₂0, hsem_η₂]
  have hDW₃ : ∀ P : BM.K₂[X], P′ = implicitDeriv (GPoly.toPoly BM.M₂ w₃) P := fun P ↦ by
    rw [hw₃_eq]; rfl
  have hcoe₃ : ∀ P : BM.K₂[X],
      algebraMap ((BM.K₂)⟮v₂K⟯) K' (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂K⟯) P) = aeval v₂K P :=
    fun P ↦ algebraMap_adjoinSimple v₂K P
  obtain ⟨M₃, hM₃⟩ : ∃ M₃ : CField (GFrac (XE2C2 fIae)) ((BM.K₂)⟮v₂K⟯)
      ((xe2O2 fIae p₁).monomialF w₃), M₃ = BM.M₂.monomialInF w₃ ((BM.K₂)⟮v₂K⟯) hDW₃ := ⟨_, rfl⟩
  have hM₃lift : ∀ c : XE2C2 fIae, algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (liftC (xe2O2 fIae p₁) c)) = sem2 BM c := fun c ↦ by
    rw [hM₃, CField.sem_monomialInF, sem_liftC_monomialIn, hcoe₃, aeval_C]
    rfl
  have hM₃t : algebraMap ((BM.K₂)⟮v₂K⟯) K' (M₃.sem (tC (xe2O2 fIae p₁))) = v₂K := by
    rw [hM₃, CField.sem_monomialInF, sem_tC_monomialIn, hcoe₃, aeval_X]
  have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
  have hM₃frac : ∀ P : XE2P2 fIae, algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (P, [(xe2O2 fIae p₁).one])) = xe2Ev2 BM v₂K P := fun P ↦ by
    rw [hM₃]
    change algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂K⟯) (GPoly.toPoly BM.M₂ P) /
        algebraMap BM.K₂[X] ((BM.K₂)⟮v₂K⟯) (GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one])) = _
    rw [hone, map_one, div_one, hcoe₃]
    rfl
  have hκmul : ∀ P : XE2P2 fIae, xe2Ev2 BM v₂K
      (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] P) =
      ρK UT.kap * xe2Ev2 BM v₂K P := fun P ↦ by
    simp only [xe2Ev2, GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero,
      add_zero, map_mul, aeval_C]
    rw [← hιKg, ← BM.sem₂_cst (NFC.mk fIae [0, 1])]
  -- every element of `K₃` lies in `Fl xK [v₂K, v₁K]`
  have hK₃Fl : ∀ b : (BM.K₂)⟮v₂K⟯,
      algebraMap ((BM.K₂)⟮v₂K⟯) K' b ∈ Differential.Fl xK [v₂K, v₁K] := by
    let N : IntermediateField BM.K₂ K' :=
      { (Differential.Fl xK [v₂K, v₁K]).toSubfield with
        algebraMap_mem' := fun b ↦
          (le_sup_left : Differential.Fl xK [v₁K] ≤ Differential.Fl xK [v₁K] ⊔ _)
            (BM.to_Fl₁ b) }
    have hle : (BM.K₂)⟮v₂K⟯ ≤ N :=
      adjoin_simple_le_iff.mpr (Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp))
    exact fun b ↦ hle b.2
  -- `T` is transcendental over `K₃`
  have hTdK₃ : (ρK rT)′ = algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iT.2.2.2,
        [(xe2O2 fIae p₁).one])) * ρK rT := by
    rw [hM₃frac, hκmul]; exact hTd'
  have hθdK₃ : (ρK rθ)′ = algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
        [(xe2O2 fIae p₁).one])) * ρK rθ := by
    rw [hM₃frac, hκmul]; exact hθd'
  have htrT : Transcendental ((BM.K₂)⟮v₂K⟯) (ρK rT) := by
    refine transcendental_exponential _ hT0 hTdK₃ fun n hn b hb ↦ ?_
    apply (algebraMap ((BM.K₂)⟮v₂K⟯) K').injective
    rw [map_zero]
    have h1 := congrArg (algebraMap ((BM.K₂)⟮v₂K⟯) K') hb
    rw [← deriv_algebraMap, map_mul, map_mul, map_natCast, hM₃frac, hκmul] at h1
    refine hB.hom (ρK UT.kap * ((n : K') * sT)) ⟨(n : K') * sT,
      mul_mem (natCast_mem _ n) hsTS, rfl⟩
      (mul_ne_zero hκK0 (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hsT0)) _ (hK₃Fl b) ?_
    rw [h1]; ring
  -- the homogeneous equation of `θ` in `Fl xK [T, v₂K, v₁K]`
  have hgsB : Differential.XB.GenB xK [v₂K, v₁K] A [(ρK rT, ρK UT.kap * sT)] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    refine ⟨hT0, hTd', ⟨sT, hsTS, rfl⟩, ρK UT.kap * UE.val xK ρK iT.2.1,
      mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 _ hTIm2), ?_⟩
    rw [Derivation.leibniz, hκK', smul_zero, add_zero, smul_eq_mul, ← hTIm1]
  have hInd : Differential.Ind [(ρK rT, ρK UT.kap * sT)] := by
    intro w hw hlin k hk
    match w, hw with
    | [k'], _ =>
      rw [List.mem_singleton.mp hk]
      rw [Differential.lin_cons, Differential.lin_nil, add_zero] at hlin
      rcases mul_eq_zero.mp hlin with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 (mul_ne_zero hκK0 hsT0)
  have hShom : ∀ n : ℕ, n ≠ 0 → ∀ b ∈ (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield,
      b′ = (n : K') * algebraMap ((BM.K₂)⟮v₂K⟯) K'
        (M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
          [(xe2O2 fIae p₁).one])) * b → b = 0 := by
    intro n hn b hb hbd
    rw [hM₃frac, hκmul] at hbd
    refine Differential.XB.hom_zero_b hB [(ρK rT, ρK UT.kap * sT)] hgsB hInd
      (ρK UT.kap * ((n : K') * sθ)) ⟨(n : K') * sθ, mul_mem (natCast_mem _ n) hsθS, rfl⟩
      ?_ b hb (by rw [hbd]; ring)
    intro w hw heq'
    match w, hw with
    | [k], _ =>
      rw [Differential.lin_cons, Differential.lin_nil, add_zero] at heq'
      refine hout n hn k (mul_left_cancel₀ hκK0 ?_)
      linear_combination heq'
  -- the constants and the codes of the base
  have hιK₃mem : ∀ r, ιK r ∈ (BM.K₂)⟮v₂K⟯ := fun r ↦ by
    rw [← BM.sem₂_cst r]
    exact ((BM.K₂)⟮v₂K⟯).algebraMap_mem _
  let ιKB : NFC.NF fIae →+* (BM.K₂)⟮v₂K⟯ := ιK.codRestrict ((BM.K₂)⟮v₂K⟯) hιK₃mem
  have hηθ0 : M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])]
      iθ.2.2.2, [(xe2O2 fIae p₁).one]) ≠ 0 := by
    intro h0
    have h1 := hM₃frac (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2)
    rw [h0, map_zero, hκmul] at h1
    exact mul_ne_zero hκK0 hsθ0 h1.symm
  have hK₂K₃ : ∀ b : BM.K₂, algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯) b) = algebraMap BM.K₂ K' b := fun b ↦
    (IsScalarTower.algebraMap_apply BM.K₂ ((BM.K₂)⟮v₂K⟯) K' b).symm
  have hKBc : ∀ z : K', z′ = 0 → ∃ c : (BM.K₂)⟮v₂K⟯,
      algebraMap ((BM.K₂)⟮v₂K⟯) K' c = z := fun z hz ↦ by
    obtain ⟨b, hb⟩ := BM.mem_Fl₁ z (Differential.const_mem_Fl xK [v₁K] hz)
    exact ⟨algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯) b, (hK₂K₃ b).trans hb⟩
  have hιKB : ∀ r, algebraMap ((BM.K₂)⟮v₂K⟯) K' (ιKB r) = algebraMap E K' (ι r) :=
    fun _ ↦ rfl
  have hcCB : ∀ r, M₃.sem (liftC (xe2O2 fIae p₁) (xe2Cst2 fIae r)) = ιKB r := fun r ↦ by
    apply (algebraMap ((BM.K₂)⟮v₂K⟯) K').injective
    rw [hM₃lift, hιKB]
    exact BM.sem₂_cst r
  have hxCB : algebraMap ((BM.K₂)⟮v₂K⟯) K' (M₃.sem (liftC (xe2O2 fIae p₁) (xe2X2 fIae))) =
      algebraMap E K' x := by
    rw [hM₃lift]; exact BM.sem₂_x
  have hnodesB : ∀ p ∈ [(rv₁, liftC (xe2O2 fIae p₁) (xe2V1 fIae)), (rv₂, tC (xe2O2 fIae p₁))],
      algebraMap ((BM.K₂)⟮v₂K⟯) K' (M₃.sem p.2) = algebraMap E K' (ρ p.1) := fun p hp ↦ by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hM₃lift]; exact BM.sem₂_v₁
    · exact hM₃t
  have hSB : ∀ b : (BM.K₂)⟮v₂K⟯, algebraMap ((BM.K₂)⟮v₂K⟯) K' b ∈
      (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield := fun b ↦
    (le_sup_left : Differential.Fl xK [v₂K, v₁K] ≤
      Differential.Fl xK [v₂K, v₁K] ⊔ (constants K')⟮ρK rT⟯) (hK₃Fl b)
  have hST : algebraMap E K' (ρ rT) ∈ (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield :=
    Differential.mem_Fl_of_mem xK [ρK rT, v₂K, v₁K] List.mem_cons_self
  have hnodes_KB : ∀ n ∈ e.nodes, n = UT.kap ∨ n = rT ∨ n = rθ ∨
      ∃ b : (BM.K₂)⟮v₂K⟯, algebraMap ((BM.K₂)⟮v₂K⟯) K' b = algebraMap E K' (ρ n) := fun n hn ↦ by
    have h1 := hsub n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr
        ⟨algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯) (BM.M₂.sem (xe2V1 fIae)),
          (hK₂K₃ _).trans BM.sem₂_v₁⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨v₂K, mem_adjoin_simple_self BM.K₂ v₂K⟩, rfl⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h' : lauCheckWithη fIae
      (((xe2O2 fIae p₁).monomialF w₃).monomialF [((xe2O2 fIae p₁).monomialF w₃).zero,
        (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iT.2.2.2,
          [(xe2O2 fIae p₁).one])])
      (fun r ↦ liftC ((xe2O2 fIae p₁).monomialF w₃) (liftC (xe2O2 fIae p₁) (xe2Cst2 fIae r)))
      (liftC ((xe2O2 fIae p₁).monomialF w₃) (liftC (xe2O2 fIae p₁) (xe2X2 fIae)))
      ((rT, tC ((xe2O2 fIae p₁).monomialF w₃)) ::
        [(rv₁, liftC (xe2O2 fIae p₁) (xe2V1 fIae)), (rv₂, tC (xe2O2 fIae p₁))].map
          fun p ↦ (p.1, liftC ((xe2O2 fIae p₁).monomialF w₃) p.2))
      rθ
      (liftC ((xe2O2 fIae p₁).monomialF w₃)
        (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
          [(xe2O2 fIae p₁).one]))
      e = some ans := h
  exact lauStepη_sound (KB := (BM.K₂)⟮v₂K⟯) ((xe2O2 fIae p₁).monomialF w₃) M₃ hKBc
    x ρ hκ' ι hιg hιc ιKB hιKB
    (fun r ↦ liftC (xe2O2 fIae p₁) (xe2Cst2 fIae r)) hcCB
    (liftC (xe2O2 fIae p₁) (xe2X2 fIae)) hxCB
    [(rv₁, liftC (xe2O2 fIae p₁) (xe2V1 fIae)), (rv₂, tC (xe2O2 fIae p₁))] hnodesB
    rT (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iT.2.2.2,
      [(xe2O2 fIae p₁).one]) hTdK₃ htrT
    rθ (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
      [(xe2O2 fIae p₁).one]) hθdK₃ hθ0 hηθ0
    (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield hSB hST hShom e ans h'
    (constField_mem_of_nodes hC x ρ e hG) hnodes_KB s cc u v hd hv heq

theorem lx2Decide0_spec (e : UE) (ans : Bool) (h : lx2Decide0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold lx2Decide0 at h
  dsimp only at h
  split_ifs at h
  obtain ⟨a₁, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a₂, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨aT, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨aθ, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact lx2Try_spec a₁ a₂ aT aθ e ans h hC hconst x ρ hx hR hG

theorem lx2Decide0_ok : UOK lx2Decide0 := fun e ans h _ _ ↦ lx2Decide0_spec e ans h

/-- **`lx2Decide` is a correct decider** (`UOK`). -/
theorem lx2Decide_ok : UOK lx2Decide := padKRun_ok lx2Decide0 lx2Decide0_ok (-1)

theorem lx2Decide_spec (e : UE) (ans : Bool) (h : lx2Decide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  lx2Decide_ok e ans h Kc E hC hconst x ρ hx hR hG

end SoundnessX

end Uni
