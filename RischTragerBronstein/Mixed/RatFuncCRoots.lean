import RischTragerBronstein.Computable.RatFuncC
import RischTragerBronstein.Computable.RatRoots
import RischTragerBronstein.Computable.RDENonCancelExpBound

/-!
# Natural-number test and rational roots over `K(λ)` (`RFC.RatFuncC K`)

The tree deciders of `Tower.decide3` (a primitive and an exponential, two primitives, ...) need
a test `x = n` for natural numbers and candidate rational roots of polynomials over their field
of constants. Over the computable field of rational functions `K(λ)`:

* `HasNatTest`: `x = n` iff `x` is the constant of its canonical numerator and that constant is
  `n` (`canon_cst_getD`);
* `HasRatRoots`: a rational root `q` of `P = ∑ cᵢ Yⁱ` (`cᵢ ∈ K(λ)`) is a root of every coefficient
  in `λ` of `B · P` (`B` the product of the denominators, `clearD`, `clearD_spec`); one of them is
  a nonzero polynomial over `K` when `P ≠ 0` (`clearD_ne`), and its rational roots are candidates.
-/

open Polynomial CPoly

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace RFC

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- The canonical numerator of a constant. -/
lemma canon_cst_getD (c : K) : (canon (cst c)).1.getD 0 0 = c := by
  obtain ⟨h0, hm, hcop, hval⟩ := canon_spec (cst c)
  have hc : toRF (cst c) = algebraMap K[X] (RatFunc K) (C c) := by
    unfold cst
    rw [toRF_const, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  rw [hc, eq_div_iff (algebraMap_ne_zero h0), ← map_mul] at hval
  have he : C c * toPoly (canon (cst c)).2 = toPoly (canon (cst c)).1 :=
    IsFractionRing.injective K[X] (RatFunc K) hval
  obtain ⟨e1, -⟩ := canon_unique hcop hm isCoprime_one_right monic_one
    (by rw [mul_one]; exact he.symm)
  rw [← coeff_toPoly, e1, coeff_C_zero]

/-- **Natural numbers in `K(λ)`.** -/
instance instHasNatTest [HasNatTest K] : HasNatTest (RatFuncC K) where
  natTest x := if x = cst ((canon x).1.getD 0 0) then HasNatTest.natTest ((canon x).1.getD 0 0)
    else none
  natTest_spec x n := by
    constructor
    · intro h
      split_ifs at h with hx
      have hc := (HasNatTest.natTest_spec _ n).mp h
      rw [hx, hc]
      rfl
    · intro h
      have hx : x = cst (n : K) := h
      have hg : (canon x).1.getD 0 0 = (n : K) := by rw [hx, canon_cst_getD]
      rw [if_pos (by rw [hg]; exact hx), hg]
      exact (HasNatTest.natTest_spec _ n).mpr rfl

/-! ### Clearing the denominators -/

/-- `P = ∑ cᵢ Yⁱ` over `K(λ)` as `(N, B)`: `B · P = ∑ Nᵢ Yⁱ` with `Nᵢ`, `B` polynomials in `λ`. -/
def clearD : CPoly (RatFuncC K) → List (CPoly K) × CPoly K
  | [] => ([], [1])
  | c :: P =>
    let r := clearD P
    let ab := canon c
    (CPoly.mul ab.1 r.2 :: r.1.map (fun p ↦ CPoly.mul p ab.2), CPoly.mul ab.2 r.2)

/-- `∑ Nᵢ qⁱ`, a polynomial in `λ`. -/
def hornerY (q : K) : List (CPoly K) → CPoly K
  | [] => []
  | p :: N => CPoly.add p (CPoly.smul q (hornerY q N))

lemma hornerY_map_mul (q : K) (b : CPoly K) : ∀ N : List (CPoly K),
    toPoly (hornerY q (N.map fun p ↦ CPoly.mul p b)) = toPoly (hornerY q N) * toPoly b
  | [] => by simp [hornerY]
  | p :: N => by
    simp only [List.map_cons, hornerY, toPoly_add, toPoly_smul, toPoly_mul,
      hornerY_map_mul q b N]
    ring

lemma coeff_hornerY (q : K) (k : ℕ) : ∀ N : List (CPoly K),
    (toPoly (hornerY q N)).coeff k = (toPoly (N.map fun p ↦ p.getD k 0)).eval q
  | [] => by simp [hornerY]
  | p :: N => by
    simp only [hornerY, toPoly_add, toPoly_smul, coeff_add, coeff_C_mul, coeff_hornerY q k N,
      List.map_cons, toPoly_cons, eval_add, eval_C, eval_mul, eval_X, coeff_toPoly]

lemma alg_ne_zero {p : K[X]} (hp : p ≠ 0) : algebraMap K[X] (RatFunc K) p ≠ 0 :=
  algebraMap_ne_zero hp

/-- **Clearing the denominators**: `B ≠ 0` and `toRF (P(q)) · B = ∑ Nᵢ qⁱ`. -/
lemma clearD_spec (q : K) : ∀ P : CPoly (RatFuncC K),
    toPoly (clearD P).2 ≠ 0 ∧
      toRF ((toPoly P).eval (cst q)) * algebraMap K[X] (RatFunc K) (toPoly (clearD P).2) =
        algebraMap K[X] (RatFunc K) (toPoly (hornerY q (clearD P).1))
  | [] => by
    refine ⟨by simp [clearD], ?_⟩
    simp [clearD, hornerY, toRF_zero]
  | c :: P => by
    obtain ⟨hB, ih⟩ := clearD_spec q P
    obtain ⟨hb0, -, -, hcv⟩ := canon_spec c
    refine ⟨by simp only [clearD, toPoly_mul]; exact mul_ne_zero hb0 hB, ?_⟩
    have hz : toRF (cst q) = algebraMap K[X] (RatFunc K) (C q) := by
      unfold cst
      rw [toRF_const, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
    simp only [clearD, hornerY, toPoly_cons, eval_add, eval_C, eval_mul, eval_X, toPoly_add,
      toPoly_smul, toPoly_mul, hornerY_map_mul]
    rw [toRF_add, toRF_mul, hcv, hz]
    simp only [map_add, map_mul]
    rw [← ih]
    have hb := alg_ne_zero hb0
    field_simp

/-- A nonzero polynomial gives a nonzero entry of `N`. -/
lemma clearD_ne : ∀ P : CPoly (RatFuncC K), toPoly P ≠ 0 →
    ∃ p ∈ (clearD P).1, toPoly p ≠ 0
  | [] => fun h ↦ absurd rfl h
  | c :: P => fun h ↦ by
    obtain ⟨hB, -⟩ := clearD_spec (0 : K) P
    obtain ⟨hb0, -, -, hcv⟩ := canon_spec c
    by_cases hc : c = 0
    · have hP : toPoly P ≠ 0 := fun h0 ↦ h (by rw [toPoly_cons, hc, h0]; simp)
      obtain ⟨p, hp, hp0⟩ := clearD_ne P hP
      refine ⟨CPoly.mul p (canon c).2, ?_, ?_⟩
      · simp only [clearD]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      · rw [toPoly_mul]; exact mul_ne_zero hp0 hb0
    · refine ⟨CPoly.mul (canon c).1 (clearD P).2, by simp [clearD], ?_⟩
      rw [toPoly_mul]
      refine mul_ne_zero (fun ha ↦ hc (toRF_injective ?_)) hB
      rw [hcv, ha, map_zero, zero_div, toRF_zero]

/-- **Rational roots over `K(λ)`.** -/
instance instHasRatRoots [HasRatRoots K] : HasRatRoots (RatFuncC K) where
  ratRoots P :=
    let N := (clearD P).1
    (List.range (N.map List.length).sum).flatMap fun k ↦
      HasRatRoots.ratRoots (N.map fun p ↦ p.getD k 0)
  ratRoots_spec P q hP hq := by
    simp only
    obtain ⟨hB, hcl⟩ := clearD_spec (q : K) P
    have hq' : (toPoly P).eval (cst (q : K)) = 0 := hq
    rw [hq', toRF_zero, zero_mul] at hcl
    have hH : toPoly (hornerY (q : K) (clearD P).1) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp hcl.symm
    obtain ⟨p, hp, hp0⟩ := clearD_ne P hP
    obtain ⟨k, hk⟩ : ∃ k, p.getD k 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp0 (Polynomial.ext fun k ↦ by rw [coeff_toPoly, hall k, coeff_zero])
    have hklt : k < p.length := by
      by_contra hge
      exact hk (List.getD_eq_default _ _ (by omega))
    have hle : p.length ≤ ((clearD P).1.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [List.mem_flatMap]
    refine ⟨k, List.mem_range.mpr (by omega), HasRatRoots.ratRoots_spec _ q ?_ ?_⟩
    · intro h0
      have hz := (isZero_iff _).mpr h0
      simp only [isZero, List.all_eq_true, decide_eq_true_eq, List.mem_map] at hz
      exact hk (hz _ ⟨p, hp, rfl⟩)
    · rw [← coeff_hornerY, hH, coeff_zero]

end RFC
