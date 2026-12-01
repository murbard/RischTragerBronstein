import RischTragerBronstein.Mixed.KumFast
import RischTragerBronstein.Mixed.KumGen
import RischTragerBronstein.Algebraic.SuperGcdDecide

/-!
# The residue-free class on `yⁿ = p(x)` for any `gcd(n, deg p)`

`superFront` and `kumFast` (`Algebraic/SuperFront.lean`, `Mixed/KumFast.lean`) decide
`A/D + ∑ B_c y^{j_c}/p^{k_c}` on `yⁿ = p(x)` when `gcd(n, deg p) = 1`. With
`super_decides_pow_gen` the condition is, term by term, `n ∤ j_c deg p` (the residues at the
places at infinity then vanish): `superFrontG`, `kumFastG`, with the same statements
(`superFrontG_spec`, `kumFastG_spec`), and the raw form on a radical curve
(`certRNG`, `rawSoundN_certG`) that the readings of unified expressions take
(`Prep.run_spec`).

Examples: `∫ (x⁴ + 2)^{−1/6} dx`, `∫ (x² + 1)^{1/4} dx`, `∫ (x⁶ − 1)^{−1/4} dx` are not
elementary; `∫ x³ (x⁴ + 2)^{−1/6}`-type terms with a vanishing remainder are.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace CPoly

/-- The test of `super_decides_pow_gen` for one term (the same as `superTest`). -/
def superTestG (n : ℕ) (p : CPoly ℚ) (c : STerm) : Bool :=
  isZero (supRed ((c.1 : ℚ) / n) p (supHerm c.1 n p c.2.2 c.2.1)).2

/-- The side conditions: `p` squarefree of positive degree, `D ≠ 0`, and `0 < j < n`, `1 ≤ k`,
`n ∤ j deg p` for every term. -/
def superOKG (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Bool :=
  squarefreeCheck p && decide (2 ≤ (trim p).length) && !isZero D &&
    cs.all fun c ↦ decide (0 < c.1) && decide (c.1 < n) && decide (1 ≤ c.2.1) &&
      !decide ((n : ℤ) ∣ (((trim p).length - 1 : ℕ) : ℤ) * c.1)

/-- **The decision** for `A/D + ∑_c B_c y^{j_c}/p^{k_c}` on `yⁿ = p`, any `gcd(n, deg p)`. -/
def superFrontG (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Option Bool :=
  if superOKG n p D cs then
    match (cs.filter fun c ↦ !superTestG n p c).length with
    | 0 => some true
    | 1 => some false
    | _ => none
  else none

section Spec

open Differential IntermediateField

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Correctness of `superFront`**: on `yⁿ = p(x)`, with `E = Kc(x, y)` and `Kc` the constants. -/
theorem superFrontG_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (n : ℕ) (p A D : CPoly ℚ) (cs : List STerm)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc))) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (b : Bool) (h : superFrontG n p D cs = some b) :
    HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D) +
      (cs.map (stermVal (Kc := Kc) x y p)).sum) ↔ b = true := by
  unfold superFrontG at h
  split_ifs at h with hok
  simp only [superOKG, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
    at hok
  obtain ⟨⟨⟨hsqc, hlen⟩, hDz⟩, hcs⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : (toPoly p).natDegree = (trim p).length - 1 := by
    have hL := length_trim htr
    omega
  have hpd : 0 < (toPoly p).natDegree := by omega
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hrat : HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D)) :=
    (Jac.hasElementaryIntegralIn_ratQ x hx _ _ hD).hasElementaryIntegral
  rw [add_comm, hasElementaryIntegral_add_iff_left hrat]
  have hterm : ∀ c ∈ cs, HasElementaryIntegral (stermVal (Kc := Kc) x y p c) ↔
      superTestG n p c = true := by
    intro c hc
    obtain ⟨⟨⟨hj0, hjn⟩, hk⟩, hnd⟩ := hcs c hc
    exact Differential.super_decides_pow_gen hC hCall x y hx (algebraMap ℚ Kc) n p hsq hpd hy hgen
      c.1 hj0 hjn (by rw [hdeg]; exact_mod_cast of_decide_eq_false hnd) c.2.1 hk c.2.2
  obtain ⟨h0, h1⟩ := sum_terms_aux (stermVal (Kc := Kc) x y p) (superTestG n p) cs hterm
  split at h
  · rename_i hl
    cases h
    simpa using h0 hl
  · rename_i hl
    cases h
    simpa using h1 hl
  · cases h

end Spec

end CPoly

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- **The fast decision** of `e` on `yⁿ = p(x)`, any `gcd(n, deg p)`. -/
def kumFastG (n : ℕ) (p : CPoly ℚ) (e : EE) : Option Bool :=
  if 0 < n then
    (comp (kumC n p) e.nodesOf (ksOf (kumC n p) e) 0 e).bind fun c ↦
      match codeW (cvNorm (kumC n p) c) with
      | [] => none
      | _ :: Wt =>
        (termsFrom p (codeQ (cvNorm (kumC n p) c)) 1 Wt).bind fun cs ↦
          superFrontG n p (codeQ (cvNorm (kumC n p) c)) cs
  else none

lemma superFrontG_some_ne {n : ℕ} {p D : CPoly ℚ} {cs : List STerm} {b : Bool}
    (h : superFrontG n p D cs = some b) : toPoly p ≠ 0 := by
  unfold superFrontG at h
  split_ifs at h with hok
  simp only [superOKG, Bool.and_eq_true] at hok
  exact (squarefreeCheck_sound hok.1.1.1).ne_zero

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `kumFastG` is correct**, in every realization of the curve generating its
field. -/
theorem kumFastG_spec (n : ℕ) (p : CPoly ℚ) (e : EE) (b : Bool) (h : kumFastG n p e = some b)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hgen : ∀ z : L, z ∈ T.F 0) :
    HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) ↔ b = true := by
  unfold kumFastG at h
  split_ifs at h with hn
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp h
  set a := cvNorm (kumC n p) c with ha
  rcases hW : codeW a with _ | ⟨W0, Wt⟩
  · rw [hW] at h1; cases h1
  rw [hW] at h1
  obtain ⟨cs, hcs, hsf⟩ := Option.bind_eq_some_iff.mp h1
  have hp0 : toPoly p ≠ 0 := superFrontG_some_ne hsf
  have hpv : aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) ≠ 0 :=
    aeval_x_ne_zero' T.S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hp0)
  have hQv := aeval_codeQ_ne_zero T.S a
  -- the value of `e`
  have hval : evE (kumC n p) T e.nodesOf e = (cM T.hC T.S T.hx (kumC n p) T.hSF).sem a := by
    rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, ev_zero_code, ha]
    exact (sem_cvNorm T.hC T.S T.hx (kumC n p) T.hSF c).symm
  have hcw := eval_codeW T.hC T.S T.hx (kumC n p) T.hSF a
  rw [← evRH_toB, hW] at hcw
  have hev : evRH T.S (toB (W0 :: Wt)) =
      aeval T.S.x ((toPoly W0).map (algebraMap ℚ Cc)) + T.S.y * evRH T.S (toB Wt) := by
    rw [toB_cons, map_add, map_mul, evRH_C]
    congr 2
    simp [evRH]
  have hsum := termsFrom_sum T.S p (codeQ a) hpv Wt 1 cs hcs
  rw [pow_one] at hsum
  have hfin : evE (kumC n p) T e.nodesOf e =
      aeval T.S.x (toPoly W0) / aeval T.S.x (toPoly (codeQ a)) +
        (cs.map (stermVal (Kc := Cc) T.S.x T.S.y p)).sum := by
    rw [hval, ← aeval_map_algebraMap Cc T.S.x (toPoly W0),
      ← aeval_map_algebraMap Cc T.S.x (toPoly (codeQ a))]
    rw [hev, ← hsum] at hcw
    field_simp
    linear_combination -hcw
  -- the curve equation
  have hy : T.S.y ^ n = aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) := by
    have hroot := T.S.root
    rw [T.hSF, toB_kumC n hn] at hroot
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_mapRingHom] at hroot
    exact sub_eq_zero.mp hroot
  rw [hfin]
  exact superFrontG_spec T.hC T.hconst T.S.x T.S.y T.hx n p W0 (codeQ a) cs hy
    (fun z ↦ hgen z) b hsf

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT Curves.MT.Front CPoly

universe w

/-- **The run of `kumFastG` on a radical curve** (raw form). -/
def certRNG (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    kumFastG n p t
  else none

theorem rawSoundN_certG : RawSoundN.{w} certRNG := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNG at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  exact raw_of_tree n hn p hsq hdeg t hnf d
    (fun T _ hg' ↦ (kumFastG_spec n p t d h T hg').symm) hC hconst x y hx hy hgen

end Uni
