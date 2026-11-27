import RischTragerBronstein.Mixed.KumGenus0
import RischTragerBronstein.Algebraic.HypDecide
import RischTragerBronstein.Elementary.LiouvilleForm

/-!
# Certified antiderivatives on a radical curve

"Elementary, and here it is": an antiderivative candidate on `yⁿ = p(x)` is a pair
`(v, [(cᵢ, uᵢ)])` of expressions in `x`, `y` and rational numbers, standing for
`v + ∑ cᵢ log uᵢ`. `antiCheck` differentiates it symbolically (`dE`: `y′ = y p′/(n p)`) and tests
`v′ + ∑ cᵢ uᵢ′/uᵢ − e = 0` in the function field, by the normal form of the compiled expression
(`zeroE`); `uᵢ ≠ 0` is the test `uᵢ · uᵢ⁻¹ − 1 = 0`.

`antiCheck_spec`: if the check passes then, in every realization of the curve,
`⟦e⟧ = ⟦v⟧′ + ∑ cᵢ ⟦uᵢ⟧′/⟦uᵢ⟧` with `⟦uᵢ⟧ ≠ 0`; `antiCheck_elementary`: hence `∫ e` is
elementary. The candidate may come from anywhere (the displays of the tool): the theorem is about
the check.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- A polynomial in `x` as an expression (Horner). -/
def polyE : CPoly ℚ → EE
  | [] => EE.cst 0
  | c :: cs => EE.add (EE.cst c) (EE.mul EE.x (polyE cs))

/-- No `exp`, no `log`. -/
def EE.nf : EE → Bool
  | EE.x => true
  | EE.y => true
  | EE.cst _ => true
  | EE.add a b => a.nf && b.nf
  | EE.mul a b => a.nf && b.nf
  | EE.neg a => a.nf
  | EE.inv a => a.nf
  | EE.exp _ => false
  | EE.log _ => false

/-- **The derivative** of an expression in `x`, `y` on `yⁿ = p`: `y′ = y · p′/(n p)`. -/
def dE (n : ℕ) (p : CPoly ℚ) : EE → EE
  | EE.x => EE.cst 1
  | EE.y => EE.mul EE.y (EE.mul (EE.cst (1 / n)) (EE.mul (polyE (CPoly.deriv p)) (EE.inv (polyE p))))
  | EE.cst _ => EE.cst 0
  | EE.add a b => EE.add (dE n p a) (dE n p b)
  | EE.mul a b => EE.add (EE.mul (dE n p a) b) (EE.mul a (dE n p b))
  | EE.neg a => EE.neg (dE n p a)
  | EE.inv a => EE.neg (EE.mul (dE n p a) (EE.inv (EE.mul a a)))
  | EE.exp _ => EE.cst 0
  | EE.log _ => EE.cst 0

/-- An antiderivative candidate `v + ∑ cᵢ log uᵢ`. -/
structure KAnti where
  v : EE
  logs : List (ℚ × EE)

/-- `v′ + ∑ cᵢ uᵢ′/uᵢ`, as an expression. -/
def antiD (n : ℕ) (p : CPoly ℚ) (A : KAnti) : EE :=
  A.logs.foldr (fun cu acc ↦
    EE.add (EE.mul (EE.cst cu.1) (EE.mul (dE n p cu.2) (EE.inv cu.2))) acc) (dE n p A.v)

/-- The test `e = 0` in the function field of `yⁿ = p`. -/
def zeroE (n : ℕ) (p : CPoly ℚ) (ks : (m : ℕ) → KindC m) (e : EE) : Bool :=
  match comp0 (MO (kumC n p) ks 0) e with
  | some c => (codeW (cvNorm (kumC n p) c)).all isZero
  | none => false

/-- **The check of an antiderivative candidate.** -/
def antiCheck (n : ℕ) (p : CPoly ℚ) (ks : (m : ℕ) → KindC m) (A : KAnti) (e : EE) : Bool :=
  decide (0 < n) && !isZero p && A.v.nf &&
    (A.logs.all fun cu ↦ cu.2.nf &&
      zeroE n p ks (EE.sub (EE.mul cu.2 (EE.inv cu.2)) (EE.cst 1))) &&
    zeroE n p ks (EE.sub (antiD n p A) e)

universe u

variable {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma evRH_toB_zero (S : CurveData Cc L) : ∀ W : BPoly ℚ, W.all isZero = true →
    evRH S (toB W) = 0
  | [], _ => by simp
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [toB_cons, map_add, map_mul, evRH_toB_zero S ws h.2, (isZero_iff w).mp h.1, map_zero,
      map_zero, mul_zero, add_zero]

/-- The zero test is correct. -/
lemma zeroE_spec (n : ℕ) (p : CPoly ℚ) (e : EE) (h : zeroE n p ks e = true)
    (T : MTower (kumC n p) ks Cc L) (nodes : List EE) : evE (kumC n p) T nodes e = 0 := by
  unfold zeroE at h
  rcases hc : comp0 (MO (kumC n p) ks 0) e with _ | c
  · rw [hc] at h; cases h
  rw [hc] at h
  simp only at h
  rw [← comp0_spec (kumC n p) T nodes T.mixHyp_zero.tr e c hc, ev_zero_code,
    ← sem_cvNorm T.hC T.S T.hx (kumC n p) T.hSF c]
  have hcw := eval_codeW T.hC T.S T.hx (kumC n p) T.hSF (cvNorm (kumC n p) c)
  rw [← evRH_toB, evRH_toB_zero T.S _ h] at hcw
  exact (mul_eq_zero.mp hcw.symm).resolve_left (aeval_codeQ_ne_zero T.S _)

lemma evE_polyE (T : MTower (kumC n p) ks Cc L) (nodes : List EE) : ∀ q : CPoly ℚ,
    evE (kumC n p) T nodes (polyE q) = aeval T.S.x (toPoly q)
  | [] => by simp [polyE, evE]
  | c :: cs => by
    simp only [polyE, evE, evE_polyE T nodes cs, toPoly_cons, map_add, map_mul, aeval_C, aeval_X,
      eq_ratCast]

lemma deriv_ratCast' (T : MTower (kumC n p) ks Cc L) (q : ℚ) : ((q : L))′ = 0 := by
  have : (q : L) = algebraMap Cc L (q : Cc) := by simp
  rw [this, deriv_algebraMap, T.hC, map_zero]

/-- `y′ = y · p′/(n p)` on `yⁿ = p`. -/
lemma kum_deriv_y (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) (hp : toPoly p ≠ 0)
    (T : MTower (kumC n p) ks Cc L) :
    (T.S.y)′ = T.S.y * ((((1 / n : ℚ) : ℚ) : L) *
      (aeval T.S.x (toPoly (CPoly.deriv p)) * (aeval T.S.x (toPoly p))⁻¹)) := by
  have hy : T.S.y ^ n = aeval T.S.x (toPoly p) := by
    rw [kumC_hy n hn p T, aeval_map_algebraMap]
  have hP0 : aeval T.S.x (toPoly p) ≠ 0 := by
    rw [← aeval_map_algebraMap Cc]
    exact aeval_x_ne_zero' T.S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hp)
  have hy0 : T.S.y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0, zero_pow hn.ne'])
  have hd : (T.S.y ^ n)′ = (aeval T.S.x (toPoly p))′ := by rw [hy]
  rw [Differential.deriv_aeval_rat T.S.x T.hx, Derivation.leibniz_pow] at hd
  rw [toPoly_deriv, ← hd, ← hy]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn0 : ((m + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The symbolic derivative is the derivative.** -/
theorem evE_dE (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) (hp : toPoly p ≠ 0)
    (T : MTower (kumC n p) ks Cc L) (nodes : List EE) : ∀ e : EE, e.nf = true →
    evE (kumC n p) T nodes (dE n p e) = (evE (kumC n p) T nodes e)′
  | EE.x, _ => by simp [dE, evE, T.hx]
  | EE.y, _ => by
    simp only [dE, evE, evE_polyE]
    exact (kum_deriv_y n hn p hp T).symm
  | EE.cst c, _ => by
    simp only [dE, evE, Rat.cast_zero]
    exact (deriv_ratCast' T c).symm
  | EE.add a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp only [dE, evE, evE_dE n hn p hp T nodes a h.1, evE_dE n hn p hp T nodes b h.2, map_add]
  | EE.mul a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp only [dE, evE, evE_dE n hn p hp T nodes a h.1, evE_dE n hn p hp T nodes b h.2,
      Derivation.leibniz, smul_eq_mul]
    ring
  | EE.neg a, h => by
    simp only [EE.nf] at h
    simp only [dE, evE, evE_dE n hn p hp T nodes a h, map_neg]
  | EE.inv a, h => by
    simp only [EE.nf] at h
    simp only [dE, evE, evE_dE n hn p hp T nodes a h, Derivation.leibniz_inv, smul_eq_mul]
    ring
  | EE.exp _, h => by simp [EE.nf] at h
  | EE.log _, h => by simp [EE.nf] at h

/-- **A candidate that passes the check is an antiderivative**: in every realization,
`⟦e⟧ = ⟦v⟧′ + ∑ cᵢ ⟦uᵢ⟧′/⟦uᵢ⟧` and the `⟦uᵢ⟧` are non-zero. -/
theorem antiCheck_spec (n : ℕ) (p : CPoly ℚ) (A : KAnti) (e : EE)
    (h : antiCheck n p ks A e = true) (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    evE (kumC n p) T nodes e = (evE (kumC n p) T nodes A.v)′ +
        (A.logs.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum ∧
      ∀ cu ∈ A.logs, evE (kumC n p) T nodes cu.2 ≠ 0 := by
  simp only [antiCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
    at h
  obtain ⟨⟨⟨⟨hn, hpz⟩, hv⟩, hlogs⟩, hz⟩ := h
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  have hne : ∀ cu ∈ A.logs, evE (kumC n p) T nodes cu.2 ≠ 0 := by
    intro cu hcu h0
    have := zeroE_spec n p _ (hlogs cu hcu).2 T nodes
    simp only [EE.sub, evE, h0, zero_mul, Rat.cast_one, zero_add] at this
    exact one_ne_zero (neg_eq_zero.mp this)
  refine ⟨?_, hne⟩
  have hzero := zeroE_spec n p _ hz T nodes
  simp only [EE.sub, evE] at hzero
  rw [← sub_eq_add_neg, sub_eq_zero] at hzero
  rw [← hzero]
  -- the value of `antiD`
  have hfold : ∀ l : List (ℚ × EE), (∀ cu ∈ l, cu.2.nf = true) →
      evE (kumC n p) T nodes (l.foldr (fun cu acc ↦
        EE.add (EE.mul (EE.cst cu.1) (EE.mul (dE n p cu.2) (EE.inv cu.2))) acc) (dE n p A.v)) =
      (evE (kumC n p) T nodes A.v)′ +
        (l.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum := by
    intro l
    induction l with
    | nil => intro _; simp [evE_dE n hn p hp T nodes A.v hv]
    | cons cu l ih =>
      intro hl
      simp only [List.foldr_cons, evE, List.map_cons, List.sum_cons]
      rw [ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc),
        evE_dE n hn p hp T nodes cu.2 (hl cu List.mem_cons_self), logDeriv, div_eq_mul_inv]
      ring
  exact hfold A.logs fun cu hcu ↦ (hlogs cu hcu).1

/-- **A checked candidate proves that the integral is elementary.** -/
theorem antiCheck_elementary (n : ℕ) (p : CPoly ℚ) (A : KAnti) (e : EE)
    (h : antiCheck n p ks A e = true) (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    HasElementaryIntegral (evE (kumC n p) T nodes e) := by
  obtain ⟨hval, hne⟩ := antiCheck_spec n p A e h T nodes
  have := hasElementaryIntegral_of_liouville_form (evE (kumC n p) T nodes A.v)
    (A.logs.map fun cu ↦ (((cu.1 : ℚ) : L), evE (kumC n p) T nodes cu.2)) (by
      intro q hq
      obtain ⟨cu, hcu, rfl⟩ := List.mem_map.mp hq
      exact ⟨deriv_ratCast' T cu.1, hne cu hcu⟩)
  rw [hval]
  rw [List.map_map] at this
  exact this

end Curves.MT.Front
