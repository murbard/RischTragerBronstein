import RischTragerBronstein.Mixed.ConstPieceProp

/-!
# Constant curves with irrational poles: one residue component at a time (a96)

`superLogDecide` answers only when the torsion oracle decides every residue component; a
*not elementary* needs one component of infinite order (`abel_component`). Here:

* `TorsNegSpec`: the half of `TorsSpecN` used for a negative answer;
* `superLogN`, **`superLogN_sound`**: the first branch of `superLogDecide_spec`, on a list of
  components tried in turn (the first certified non-torsion one ends the search);
* `superFrontN`, **`superFrontN_sound`**, `superFrontPtsN`, **`superFrontPtsN_sound`**: the
  front ends of `superFront`/`superFrontPts` with it;
* `torsSubN`, **`torsSubN_spec`**: a torsion oracle over the field of the poles `ℚ[θ]/(M)` that
  reads the points of positive multiplicity of a component over a *subfield* `ℚ[δ]/(M₁)`
  (proposed, `PF.subField`; checked: `M₁(δ) = 0` and the images of the proposed coordinates),
  and certifies non-torsion there by `torsOracleH` (two primes of good reduction of `M₁`);
  sound by descent (`principalMulN_descend` along `emb`): a component whose points lie over a
  field of degree 4 is tested over that field, not over the field of degree 8 of all the poles;
* `supPtsN`, **`supPtsN_sound`**: over `ℚ[θ]/(M)` with the roots and ordinates proposed
  (`PF.buildField`), in the coordinates of a basis adapted to the residues;
* `kumSupPtsN`, **`kumSupPtsN_spec`**, `certRNP`, **`rawSoundN_certP`**, `Uni.uDecideSHN`,
  **`uDecideSHN_spec`**, `Uni.uDecideQ4N`, **`uDecideQ4N_spec`** (the cubic model of a83),
  `Uni.uDecideCN`, **`uDecideCN_spec`** (`g(exp x)` as `g(v)/v`): answers only *not elementary*.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

section LogN

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

open EllQuad.QCoords Differential.SuperData

/-- The half of `TorsSpecN` used for a negative answer. -/
def TorsNegSpec (f : CPoly F) (n : ℕ) (tors : List (F × F × ℕ) → Option (Option ℕ)) : Prop :=
  ∀ (r : ℕ) (α β : Fin r → F) (mq : Fin r → ℕ), (∀ q, β q ≠ 0 ∧ β q ^ n = (toPoly f).eval (α q)) →
    Function.Injective (fun q ↦ (α q, β q)) → tors (gammaL α β mq 1) = some none →
      ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly f) n (f.length - 1) α β mq N

/-- **Some component of the list `js` is certified of infinite order.** -/
def superLogN {m : ℕ} (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (a b : Fin m → F) (G : Fin m → BPoly F) (js : List ℕ) : Bool :=
  js.any fun j ↦ if hj : j < dim F then torsJ n ζ a b G tors ⟨j, hj⟩ == some none else false

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4000000 in
-- the first branch of `superLogDecide_spec`
/-- **A component of infinite order: not elementary.** -/
theorem superLogN_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsNegSpec f n tors)
    (B B₁ : BPoly F) (hBn : B.length ≤ n) (hB₁n : B₁.length ≤ n)
    {m : ℕ} (a b : Fin m → F) (G : Fin m → BPoly F) (hGn : ∀ i, (G i).length ≤ n)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (js : List ℕ) (h : superLogN n ζ tors a b G js = true) :
    ¬ HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  have hpd' : 0 < (toPoly f).natDegree := hdeg ▸ hpd
  have hsqK : Squarefree ((toPoly f).map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hpK : 0 < ((toPoly f).map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective]; exact hpd'
  have hvalidF : ∀ q, ptB n ζ b q ≠ 0 ∧ ptB n ζ b q ^ n = (toPoly f).eval (ptA n a q) :=
    fun q ↦ ⟨pt_ne_zero hn hζ b hb q, pt_valid _ hζ a b hbf q⟩
  have hinjF := pt_injective hζ a b ha hb
  intro hel
  obtain ⟨j0, -, hj⟩ := List.any_eq_true.mp h
  split_ifs at hj with hj0
  set j : Fin (dim F) := ⟨j0, hj0⟩
  have hj' : torsJ n ζ a b G tors j = some none := by simpa using hj
  refine super_lift hC x y hx n hn ((toPoly f).map ι) hsqK hpK hy hgen _ hel ?_
  intro Cc L _ _ _ _ _ _ _ _ φ jE SL hCc hxL hconst hSx hSy hSn hSp hjd hjc hEs v hv ιI sI d w
    hd hw heqL
  set ψ : F →+* Cc := φ.comp ι with hψ
  have hSp' : SL.p = (toPoly f).map ψ := by rw [hSp, Polynomial.map_map]
  classical
  set c : ιI → Cc := fun i ↦ if hi : (d i)′ = 0 then Classical.choose (hconst _ hi) else 0
    with hc_def
  have hc : ∀ i ∈ sI, algebraMap Cc L (c i) = d i := by
    intro i hi
    simp only [hc_def, dif_pos (hd i hi)]
    exact Classical.choose_spec (hconst _ (hd i hi))
  set u' : ιI → L := fun i ↦ if i ∈ sI then w i else 1 with hu'_def
  have hu : ∀ i, u' i ∈ Cc⟮SL.x⟯⟮SL.y⟯ := by
    intro i; simp only [hu'_def]; split_ifs with hi
    · exact (hw i hi).2
    · exact one_mem _
  have hu0 : ∀ i, u' i ≠ 0 := by
    intro i; simp only [hu'_def]; split_ifs with hi
    · exact (hw i hi).1
    · exact one_ne_zero
  have heqA : ((SL.hInt (mapB ψ B) (mapB ψ B₁) (fun i ↦ ψ (a i)) fun i ↦ mapB ψ (G i) :
      Cc⟮SL.x⟯⟮SL.y⟯) : L) = v′ + ∑ i ∈ sI, algebraMap Cc L (c i) * ((u' i)′ / u' i) := by
    rw [hInt_coe SL ψ f hSn hSp' a B B₁ G hBn hB₁n hGn, hSx, hSy, ← integrandE_hom ι φ jE hjc,
      heqL]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hu'_def, if_pos hi, hc i hi]
    rfl
  obtain ⟨N, hN1, hP⟩ := abel_component SL hCc hxL ψ f hSn hSp' hdeg hcop hζ a b ha hb hbf B
    B₁ G hGn sI c u' hu hu0 v hv heqA j
  exact htors _ _ _ _ hvalidF hinjF hj' N hN1 hP

end LogN

section FrontN

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

/-- `superFront` with `superLogN`. -/
def superFrontN (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (A : List (CPoly F)) (D : CPoly F) {m : ℕ} (a b : Fin m → F) (js : List ℕ) : Bool :=
  if (List.range (n - 1)).all fun k ↦
      (compData f D (nbPartK f D) n (k + 1) (A.getD (k + 1) []) a).isSome then
    let G : Fin m → BPoly F := fun i ↦
      [] :: (List.range (n - 1)).map fun k ↦ [(frontDat f n A D a k).2.1.getD i 0]
    superLogN n ζ tors a b G js
  else false

/-- `superFrontN` with the data of the components computed once (as `superFrontF`). -/
def superFrontNF (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (A : List (CPoly F)) (D : CPoly F) {m : ℕ} (a b : Fin m → F) (js : List ℕ) : Bool :=
  let cd := (List.range (n - 1)).map fun k ↦
    compData f D (nbPartK f D) n (k + 1) (A.getD (k + 1) []) a
  if cd.all Option.isSome then
    let dat := cd.map fun o ↦ o.getD ([], [], [], [])
    let G : Fin m → BPoly F := fun i ↦ [] :: dat.map fun d ↦ [d.2.1.getD i 0]
    superLogN n ζ tors a b G js
  else false

theorem superFrontNF_eq (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (A : List (CPoly F)) (D : CPoly F) {m : ℕ}
    (a b : Fin m → F) (js : List ℕ) :
    superFrontNF f n ζ tors A D a b js = superFrontN f n ζ tors A D a b js := by
  unfold superFrontNF superFrontN frontDat
  simp only [List.all_map, List.map_map, Function.comp_def]

/-- `superFrontPts` with `superFrontN`. -/
def superFrontPtsN (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (rootsF : CPoly F → List F) (nthF : F → F) (A : List (CPoly F)) (D : CPoly F)
    (js : List ℕ) : Bool :=
  let as := (rootsF (nbPartK f D)).dedup
  let a : Fin as.length → F := fun i ↦ as.get i
  let bs := as.map fun α ↦ nthF (evalC f α)
  let b : Fin as.length → F := fun i ↦ bs.getD i 0
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime n (f.length - 1)) && !isZero D &&
      (List.finRange as.length).all (fun i ↦ decide (b i ≠ 0 ∧ b i ^ n = evalC f (a i))) then
    superFrontNF f n ζ tors A D a b js
  else false

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4000000 in
-- the proof of `superFront_spec`
/-- **`superFrontN` is sound**: `true` means not elementary. -/
theorem superFrontN_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsNegSpec f n tors)
    (A : List (CPoly F)) (D : CPoly F) (hD : toPoly D ≠ 0) {m : ℕ} (a b : Fin m → F)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (js : List ℕ) (h : superFrontN f n ζ tors A D a b js = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) := by
  unfold superFrontN at h
  split_ifs at h with hall
  set dat := frontDat f n A D a with hdat
  set S := nbPartK f D with hS
  set B : BPoly F := [] :: (List.range (n - 1)).map fun k ↦ (dat k).2.2.1 with hB
  set B₁ : BPoly F := [] :: (List.range (n - 1)).map fun k ↦ (dat k).2.2.2 with hB₁
  set G : Fin m → BPoly F := fun i ↦
    [] :: (List.range (n - 1)).map fun k ↦ [(dat k).2.1.getD i 0] with hG
  have hlenB : B.length = n := by simp [hB]; omega
  have hlenB₁ : B₁.length = n := by simp [hB₁]; omega
  have hlenG : ∀ i, (G i).length = n := fun i ↦ by simp [hG]; omega
  have hlog := superLogN_sound hC x y hx ι f hn hsq hdeg hpd hcop hy hgen hζ tors htors B B₁
    hlenB.le hlenB₁.le a b G (fun i ↦ (hlenG i).le) ha hb hbf js h
  -- the components
  have hcomp : ∀ k, k < n - 1 →
      compData f D S n (k + 1) (A.getD (k + 1) []) a = some (dat k) := by
    intro k hk
    have := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp this
    simp only [hdat, frontDat, ← hS, hd, Option.getD_some]
  -- transcendence facts
  have htr : Transcendental Kc x := transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hev0 : ∀ P : F[X], P ≠ 0 → aeval x (P.map ι) ≠ 0 := fun P hP h0 ↦
    htr ⟨_, (Polynomial.map_ne_zero_iff ι.injective).mpr hP, h0⟩
  have hDx := hev0 _ hD
  have hSx := hev0 _ (nbPartK_ne_zero f D hD)
  have hfx := hev0 _ hsq.ne_zero
  have hy0 : y ≠ 0 := by
    intro h0; apply hfx; rw [← hy, h0, zero_pow hn.ne']
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  -- each component
  have hk : ∀ k ∈ Finset.range (n - 1),
      aeval x ((toPoly (A.getD (k + 1) [])).map ι) / aeval x ((toPoly D).map ι) * y ^ (k + 1) =
        (aeval x ((toPoly (dat k).1).map ι) / aeval x ((toPoly D).map ι) * y ^ (k + 1))′ +
          (aeval x ((toPoly (dat k).2.2.1).map ι) + aeval x ((toPoly (dat k).2.2.2).map ι) /
            aeval x ((toPoly f).map ι) + ∑ i : Fin m, algebraMap Kc E (ι ((dat k).2.1.getD i 0)) /
              (x - algebraMap Kc E (ι (a i)))) * y ^ (k + 1) := by
    intro k hkr
    obtain ⟨T, h1, Si, h2, h3⟩ := compData_spec f D S n (k + 1) _ a (hcomp k (Finset.mem_range.mp hkr))
    rw [toPoly_mul] at h1
    exact component_identity hC x y hx ι (toPoly f) hn hy0 hy (k + 1) _ _ _ _ _ _ _ a
      (fun i ↦ (dat k).2.1.getD i 0) Si hDx hSx hfx hxa h1 h2 h3
  have hget : ∀ {β : Type _} (g : ℕ → β) (d : β) (k : ℕ), k < n - 1 →
      ((List.range (n - 1)).map g).getD k d = g k := fun g d k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hsum1 : ∀ (g : ℕ → CPoly F), evalE ι x y (toB ([] :: (List.range (n - 1)).map g)) =
      ∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (g k)).map ι) * y ^ (k + 1) := by
    intro g
    rw [evalE_toB_sum, List.length_cons, List.length_map, List.length_range,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [show toPoly ([] : CPoly F) = 0 from rfl, Polynomial.map_zero, map_zero, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hget g [] k (Finset.mem_range.mp hk)]
  have hEG : ∀ i : Fin m, evalE ι x y (toB (G i)) =
      ∑ k ∈ Finset.range (n - 1), algebraMap Kc E (ι ((dat k).2.1.getD i 0)) * y ^ (k + 1) := by
    intro i
    rw [hG, hsum1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [CPoly.toPoly]
  set v : E := ∑ k ∈ Finset.range (n - 1),
    aeval x ((toPoly (dat k).1).map ι) / aeval x ((toPoly D).map ι) * y ^ (k + 1) with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map ι) / aeval x ((toPoly D).map ι) with hr
  have hdecomp : (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) =
      integrandE ι x y f B B₁ a G + (v′ + r) := by
    have e0 : (∑ j ∈ Finset.range n,
        aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) =
        (∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (A.getD (k + 1) [])).map ι) /
          aeval x ((toPoly D).map ι) * y ^ (k + 1)) + r := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_sub_cancel]
    rw [e0, Finset.sum_congr rfl hk, integrandE, hB, hB₁, hsum1, hsum1]
    simp only [hEG, hv, map_sum, Finset.sum_add_distrib]
    have e1 : (∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (dat k).2.2.2).map ι) * y ^ (k + 1)) /
        exC ι x f = ∑ k ∈ Finset.range (n - 1), aeval x ((toPoly (dat k).2.2.2).map ι) /
          aeval x ((toPoly f).map ι) * y ^ (k + 1) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [exC]; ring
    have e2 : (∑ i : Fin m, (∑ k ∈ Finset.range (n - 1),
        algebraMap Kc E (ι ((dat k).2.1.getD i 0)) * y ^ (k + 1)) /
          (x - algebraMap Kc E (ι (a i)))) = ∑ k ∈ Finset.range (n - 1),
        (∑ i : Fin m, algebraMap Kc E (ι ((dat k).2.1.getD i 0)) /
          (x - algebraMap Kc E (ι (a i)))) * y ^ (k + 1) := by
      simp only [Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff ι.injective).mpr hD) v
  rw [hdecomp]
  intro hh
  have := hh.sub_in hin
  rw [add_sub_cancel_right] at this
  exact hlog this

/-- **`superFrontPtsN` is sound.** -/
theorem superFrontPtsN_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (htors : TorsNegSpec f n tors)
    (rootsF : CPoly F → List F) (nthF : F → F) (A : List (CPoly F)) (D : CPoly F)
    (js : List ℕ) (h : superFrontPtsN f n ζ tors rootsF nthF A D js = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range n,
      aeval x ((toPoly (A.getD j [])).map ι) / aeval x ((toPoly D).map ι) * y ^ j) := by
  unfold superFrontPtsN at h
  simp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hab⟩ := hchk
  rw [superFrontNF_eq] at h
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  set as := (rootsF (nbPartK f D)).dedup
  have hinj : Function.Injective fun i : Fin as.length ↦ as.get i :=
    fun i j hij ↦ (List.Nodup.get_inj_iff (List.nodup_dedup _)).mp hij
  exact superFrontN_sound hC x y hx ι f hn (squarefreeCheck_sound hsqc) (natDegree_of_last hlc) hpd
    hcop hy hgen hζ tors htors A D hD (fun i ↦ as.get i)
    (fun i ↦ (as.map fun α ↦ nthF (evalC f α)).getD i 0) hinj
    (fun i ↦ (hab i).1) (fun i ↦ by rw [← evalC_eq]; exact (hab i).2) js h

end FrontN

/-! ### Principality of a list of points, filtered and descended -/

section Lists

/-- Principality of `s Γ − (s deg Γ)∞` for `Γ` given as a list. -/
def PLm {K : Type*} [CommRing K] (f : K[X]) (n d : ℕ) (L : List (K × K × ℕ)) (s : ℕ) : Prop :=
  ∃ W : K[X][X], W ≠ 0 ∧
    (∀ j a, (W.coeff j).coeff a ≠ 0 → j < n ∧ n * a + d * j ≤ s * (L.map fun t ↦ t.2.2).sum) ∧
    ∀ t ∈ L, VanishAtN f n W t.1 t.2.1 (s * t.2.2)

lemma plm_of_principal {K : Type*} [CommRing K] {f : K[X]} {n d r : ℕ} {α β : Fin r → K}
    {mq : Fin r → ℕ} {s : ℕ} (h : PrincipalMulN f n d α β mq s) :
    PLm f n d (gammaL α β mq 1) s := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  have hsum : ((gammaL α β mq 1).map fun t ↦ t.2.2).sum = ∑ q, mq q := by
    simp [gammaL, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  refine ⟨W, hW0, fun j a ha ↦ by rw [hsum]; exact hWs j a ha, fun t ht ↦ ?_⟩
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
  simpa using hWv q

lemma sum_filter_mult {K : Type*} (L : List (K × K × ℕ)) :
    ((L.filter fun t ↦ t.2.2 ≠ 0).map fun t ↦ t.2.2).sum = (L.map fun t ↦ t.2.2).sum := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [List.filter_cons]
    by_cases ht : t.2.2 = 0
    · rw [if_neg (by simp [ht]), List.map_cons, List.sum_cons, ht, zero_add, ih]
    · rw [if_pos (by simp [ht]), List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]

lemma plm_filter {K : Type*} [CommRing K] {f : K[X]} {n d : ℕ} {L : List (K × K × ℕ)} {s : ℕ}
    (h : PLm f n d L s) : PLm f n d (L.filter fun t ↦ t.2.2 ≠ 0) s := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  refine ⟨W, hW0, fun j a ha ↦ by rw [sum_filter_mult]; exact hWs j a ha, fun t ht ↦ ?_⟩
  exact hWv t (List.mem_of_mem_filter ht)

lemma plm_iff_get {K : Type*} [CommRing K] (f : K[X]) (n d : ℕ) (L : List (K × K × ℕ))
    (s : ℕ) : PLm f n d L s ↔ PrincipalMulN f n d (fun i : Fin L.length ↦ (L.get i).1)
      (fun i ↦ (L.get i).2.1) (fun i ↦ (L.get i).2.2) s := by
  have hsum : (L.map fun t ↦ t.2.2).sum = ∑ i : Fin L.length, (L.get i).2.2 := by
    conv_lhs => rw [← List.ofFn_get L]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  unfold PLm PrincipalMulN
  rw [hsum]
  constructor
  · rintro ⟨W, h0, hs, hv⟩
    exact ⟨W, h0, hs, fun i ↦ hv _ (List.get_mem L i)⟩
  · rintro ⟨W, h0, hs, hv⟩
    refine ⟨W, h0, hs, fun t ht ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem ht
    exact hv i

lemma gammaL_get {K : Type*} (L : List (K × K × ℕ)) :
    gammaL (fun i : Fin L.length ↦ (L.get i).1) (fun i ↦ (L.get i).2.1) (fun i ↦ (L.get i).2.2)
      1 = L := by
  conv_rhs => rw [← List.ofFn_get L]
  simp [gammaL]

/-- **Descent of a list** along a field embedding. -/
lemma plm_descend {K S : Type*} [Field K] [DecidableEq K] [Field S] (φ : K →+* S) (f : K[X])
    {n : ℕ} (hn : 0 < n) (d : ℕ) (L : List (K × K × ℕ))
    (hΓ : ∀ t ∈ L, (n : K) * t.2.1 ^ (n - 1) ≠ 0 ∧ t.2.1 ^ n = f.eval t.1) (s : ℕ)
    (h : PLm (f.map φ) n d (L.map fun t ↦ (φ t.1, φ t.2.1, t.2.2)) s) : PLm f n d L s := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  have hsum : ((L.map fun t ↦ (φ t.1, φ t.2.1, t.2.2)).map fun t ↦ t.2.2).sum =
      (L.map fun t ↦ t.2.2).sum := by
    rw [List.map_map]; rfl
  have hP : PrincipalMulN (f.map φ) n d (fun i : Fin L.length ↦ φ (L.get i).1)
      (fun i ↦ φ (L.get i).2.1) (fun i ↦ (L.get i).2.2) s := by
    have := (plm_iff_get f n d L s).mp
    refine ⟨W, hW0, fun j a ha ↦ ?_, fun i ↦ ?_⟩
    · have h1 := hWs j a ha
      rw [hsum] at h1
      refine ⟨h1.1, h1.2.trans_eq ?_⟩
      congr 1
      conv_lhs => rw [← List.ofFn_get L]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    · exact hWv _ (List.mem_map.mpr ⟨L.get i, List.get_mem L i, rfl⟩)
  exact (plm_iff_get f n d L s).mpr
    (principalMulN_descend φ f hn d _ _ _ (fun i ↦ hΓ _ (List.get_mem L i)) s hP)

end Lists

/-! ### The torsion oracle over a subfield -/

section Sub

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- **The torsion oracle over a subfield** (negative answers only): the points of positive
multiplicity of the divisor read over `ℚ[δ]/(M₁)` (proposed by `PF.subField`; checked: `δ` is a
root of `M₁` in `ℚ[θ]/(M)`, the images of the proposed points are the points, in order, and they
are distinct), then `torsOracleH` there with the primes proposed by `PF.hintT`. -/
def torsSubN (f : CPoly ℚ) (n B np maxOrd : ℕ) (l : List (NF M × NF M × ℕ)) :
    Option (Option ℕ) :=
  let lf := l.filter fun q ↦ q.2.2 ≠ 0
  if lf.isEmpty then none else
  match PF.subField M (PF.coordsOfL l) with
  | none => none
  | some (M1, δ, co) =>
    if hM1 : Kron.irredQ M1 = true then
      haveI : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM1⟩
      let l1 : List (NF M1 × NF M1 × ℕ) := (List.range lf.length).map fun i ↦
        (NFC.mk M1 (co.getD (2 * i) []), NFC.mk M1 (co.getD (2 * i + 1) []),
          (lf.getD i (0, 0, 0)).2.2)
      let f1 := liftK (K := NF M1) f
      if evalQK M1 δ = 0 ∧ lf = l1.map (fun q ↦ (evalQK q.1.1 δ, evalQK q.2.1.1 δ, q.2.2)) ∧
          (l1.map fun q ↦ (q.1, q.2.1)).Nodup ∧ squarefreeCheck f1 = true ∧
          Nat.Coprime n (f1.length - 1) then
        match torsOracleH (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n)
            (PF.hintT (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n) (primesBelow B)
              np maxOrd f1 n) f1 n l1 with
        | some none => some none
        | _ => none
      else none
    else none

set_option maxHeartbeats 1600000 in
/-- **The oracle over a subfield is correct** (its negative answers). -/
theorem torsSubN_spec (f : CPoly ℚ) (n B np maxOrd : ℕ) (hn : 0 < n) :
    TorsNegSpec (liftK (K := NF M) f) n (torsSubN M f n B np maxOrd) := by
  intro r α β mq hv hinj h N hN hP
  unfold torsSubN at h
  simp only at h
  split_ifs at h with hemp
  split at h
  · cases h
  rename_i M1 δ co _
  split_ifs at h with hM1 hc
  have : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM1⟩
  obtain ⟨hδ, hleq, hnd, hsq1, hcop1⟩ := hc
  split at h
  swap
  · cases h
  rename_i hin
  set lf := (gammaL α β mq 1).filter fun q ↦ q.2.2 ≠ 0 with hlf
  set l1 : List (NF M1 × NF M1 × ℕ) := (List.range lf.length).map fun i ↦
    (NFC.mk M1 (co.getD (2 * i) []), NFC.mk M1 (co.getD (2 * i + 1) []),
      (lf.getD i (0, 0, 0)).2.2) with hl1
  set f1 := liftK (K := NF M1) f with hf1
  have hθ' : aeval δ (toPoly M1) = 0 := by rw [← evalQK_eq]; exact hδ
  set e := emb M1 M hθ' with he
  have he_app : ∀ c : NF M1, e c = evalQK c.1 δ := fun c ↦ by
    rw [he, emb_apply]; rfl
  have hmap : lf = l1.map fun t ↦ (e t.1, e t.2.1, t.2.2) := by
    rw [hleq]
    congr 1
    funext t
    rw [he_app, he_app]
  have hfe : (toPoly f1).map e = toPoly (liftK (K := NF M) f) := emb_liftK M1 M hθ' f
  have hlen : (liftK (K := NF M) f).length = f1.length := by simp [hf1, liftK]
  -- the principal multiple, filtered and read over the subfield
  have P1 := plm_filter (plm_of_principal hP)
  rw [← hlf, hmap, ← hfe] at P1
  have hmem : ∀ t ∈ l1, ∃ q, e t.1 = α q ∧ e t.2.1 = β q := by
    intro t ht
    have h1 : (e t.1, e t.2.1, t.2.2) ∈ lf := by
      rw [hmap]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    have h2 := List.mem_of_mem_filter h1
    obtain ⟨q, hq⟩ := List.mem_ofFn.mp h2
    simp only [Prod.mk.injEq] at hq
    exact ⟨q, hq.1.symm, hq.2.1.symm⟩
  have hΓ0 : ∀ t ∈ l1, t.2.1 ≠ 0 ∧ t.2.1 ^ n = (toPoly f1).eval t.1 := by
    intro t ht
    obtain ⟨q, h1, h2⟩ := hmem t ht
    refine ⟨fun h0 ↦ (hv q).1 (by rw [← h2, h0, map_zero]), e.injective ?_⟩
    rw [map_pow, h2, (hv q).2, ← h1, ← hfe, eval_map, eval₂_hom]
  have hΓ : ∀ t ∈ l1, (n : NF M1) * t.2.1 ^ (n - 1) ≠ 0 ∧ t.2.1 ^ n = (toPoly f1).eval t.1 :=
    fun t ht ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (hΓ0 t ht).1),
      (hΓ0 t ht).2⟩
  rw [hlen] at P1
  have P2 := plm_descend e (toPoly f1) hn _ l1 hΓ N P1
  rw [plm_iff_get] at P2
  -- the oracle over the subfield
  have hmZ : toPoly M1 = (toPoly (M1.map Rat.num)).map (Int.castRingHom ℚ) :=
    (Kron.polyZ_map M1 (int_of_irredQ hM1)).symm
  have hT := torsOracleH_spec (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n)
    (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
    (PF.hintT (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 n) (primesBelow B) np maxOrd
      f1 n) (squarefreeCheck_sound hsq1) hcop1
  have hv1 : ∀ i : Fin l1.length, (l1.get i).2.1 ≠ 0 ∧
      (l1.get i).2.1 ^ n = (toPoly f1).eval (l1.get i).1 := fun i ↦
    hΓ0 _ (List.get_mem l1 i)
  have hinj1 : Function.Injective fun i : Fin l1.length ↦ ((l1.get i).1, (l1.get i).2.1) := by
    intro i j hij
    have := (List.Nodup.get_inj_iff hnd (i := Fin.cast (by simp) i)
      (j := Fin.cast (by simp) j)).mp (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have h2 := (hT _ _ _ (fun i ↦ (l1.get i).2.2) hv1 hinj1).2
  rw [gammaL_get] at h2
  exact h2 hin N hN P2

end Sub

/-! ### Over the field of the poles -/

section Front

/-- **The front end over the field of the poles**, `y² = f(x)`: the field `ℚ[θ]/(M)`, the roots
`rts` of the part of `D` prime to `f` and the ordinates `ods` proposed; the components of the
residues in a basis adapted to them, tried in turn with `torsSubN`. `true`: not elementary. -/
def supPtsN (M f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (rts ods : List (CPoly ℚ))
    (B np maxOrd : ℕ) : Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    superFrontPtsN (liftK (K := NF M) f) 2 (-1) (torsSubN M f 2 B np maxOrd)
      (fun _ ↦ rts.map (NFC.mk M)) (PF.nthL M ods) (A.map (liftK (K := NF M)))
      (liftK (K := NF M) D) (List.range (Kron.degC M))
  else false

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`supPtsN` is sound.** -/
theorem supPtsN_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (M f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (rts ods : List (CPoly ℚ)) (B np maxOrd : ℕ)
    (ι0 : ∀ [Fact (Irreducible (toPoly M))], NF M →+* Kc)
    (h : supPtsN M f A D rts ods B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  unfold supPtsN at h
  split_ifs at h with hM
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  simp only at h
  letI : QCoords (NF M) := coordsOf M
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).1
    ((adaptBasis (Kron.degC M) (PF.residuesR M f A D rts ods)).getD ([], [])).2
  let ι : NF M →+* Kc := ι0
  have hyK : y ^ 2 = aeval x ((toPoly (liftK (K := NF M) f)).map ι) := by
    rw [map_liftK_comp]; exact hy
  have hspec := superFrontPtsN_sound hC x y hx ι (liftK (K := NF M) f) (by norm_num) hyK hgen
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) _ (torsSubN_spec M f 2 B np maxOrd (by norm_num))
    _ _ _ _ _ h
  have hA : ∀ j, (toPoly ((A.map (liftK (K := NF M))).getD j [])).map ι =
      (toPoly (A.getD j [])).map (algebraMap ℚ Kc) := fun j ↦ by
    rw [show ([] : CPoly (NF M)) = liftK (K := NF M) [] from rfl, List.getD_map, map_liftK_comp]
  simpa only [hA, map_liftK_comp] using hspec

end Front

end Sup

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- **On the curve `y² = p`**: the field of the poles built by `PF.buildField` (degree at most
`cap`), then `supPtsN`; answers only *not elementary*. -/
def kumSupPtsN (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) : Option Bool :=
  (kumData 2 p e).bind fun AD ↦
    match PF.buildField cap p AD.2 with
    | some (M, rts, ods) => if supPtsN M p AD.1 AD.2 rts ods B np maxOrd then some false else none
    | none => none

theorem kumSupPtsN_spec {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
    [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (p : CPoly ℚ) (e : EE) (cap B np maxOrd : ℕ) (ans : Bool)
    (h : kumSupPtsN p e cap B np maxOrd = some ans)
    (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC 2 p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only at hf
  split at hf
  swap
  · cases hf
  rename_i M rts ods _
  split_ifs at hf with hs
  cases hf
  have hM : Irreducible (toPoly M) := by
    unfold supPtsN at hs
    split_ifs at hs with hM
    exact Kron.irredQ_sound M hM
  exact kum_transfer 2 p e A D hd M hM false
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      iff_of_false (by simp) (supPtsN_sound hC x y hx M p hy hg A D rts ods B np maxOrd
        (@ι0) hs)) T hn hgen

/-- **The raw run** on a square root of odd degree with constant coefficients. -/
def certRNP (cap B np maxOrd : ℕ) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (n = 2) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf &&
      decide ((trim p).length % 2 = 0) then
    kumSupPtsN p t cap B np maxOrd
  else none

theorem rawSoundN_certP (cap B np maxOrd : ℕ) : RawSoundN.{u} (certRNP cap B np maxOrd) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNP at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩, -⟩ := hok
  subst hn
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree 2 (by norm_num) p hsq hdeg t hnf d
    (fun T hn' hg' ↦ kumSupPtsN_spec p t cap B np maxOrd d h T hn' hg') hC hconst x y hx hy hgen

end Curves.MT.Front

namespace Uni

open UE CPoly Curves.MT.Front

/-- **One square root of odd degree with constant coefficients, poles over a number field**
(the field of the poles of degree at most 8, the primes below 400 of good reduction of the
subfield of a component, the first 12 with a reduced order at most 400). -/
def uDecideSHN (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run (certRNP 8 400 12 400) e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideSHN` is correct.** -/
theorem uDecideSHN_spec (e : UE) (ans : Bool) (h : uDecideSHN e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSHN at h
  split at h
  · exact Prep.run_spec _ (rawSoundN_certP 8 400 12 400) _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- **A quartic with constant coefficients and irrational poles**: the cubic model of a83
(`quartProp`, `biratRun`), then `uDecideSHN`. -/
def uDecideQ4N (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 2 a] =>
    (polyOf a).bind fun q ↦
      (Q4.quartProp (CPoly.trim q) (.root 2 a)).bind fun d ↦
        biratRun uDecideSHN (.root 2 a) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 e
  | _ => none

/-- **`uDecideQ4N` is correct.** -/
theorem uDecideQ4N_spec (e : UE) (ans : Bool) (h : uDecideQ4N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideQ4N at h
  split at h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact biratRun_spec uDecideSHN
      (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        uDecideSHN_spec e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
      _ _ _ _ _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

/-- The quartic route, else the route of odd degree. -/
def uDecideCN0 (e : UE) : Option Bool := (uDecideQ4N e).orElse fun _ ↦ uDecideSHN e

/-- **`g(exp x)` on a constant curve with irrational poles** (`g(v)/v`, `uDecideE0G`). -/
def uDecideCN (e : UE) : Option Bool := uDecideE0G uDecideCN0 e

/-- **`uDecideCN` is correct** (the shape of `uDecideS_spec`; it answers only *not
elementary*). -/
theorem uDecideCN_spec (e : UE) (ans : Bool) (h : uDecideCN e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideE0G_spec uDecideCN0
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ by
      rcases orElse_some_T h' with h1 | h1
      · exact uDecideQ4N_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG'
      · exact uDecideSHN_spec e₀ ans' h1 hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
