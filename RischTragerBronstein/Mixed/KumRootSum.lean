import RischTragerBronstein.Mixed.KumAnti
import RischTragerBronstein.Elementary.RootSum

/-!
# Certified antiderivatives with sums over roots

`KumAnti.lean` checks candidates `v + ∑ cᵢ log uᵢ` with rational `cᵢ`. Integrals of rational
functions also produce terms `∑_{s(a)=0} r(a)/s′(a) · log(U − a)` (`s ∈ ℚ[X]` squarefree,
`deg r < deg s`, `U` an expression in `x`, `y`), whose constants are algebraic. Such a term has
derivative `U′ · r(U)/s(U)`, an expression over `ℚ`, so the check stays over `ℚ`:
`antiCheckR` tests `v′ + ∑ cᵢ uᵢ′/uᵢ + ∑ Uₖ′ rₖ(Uₖ)/sₖ(Uₖ) − e = 0` and `sₖ(Uₖ) ≠ 0`.

`antiCheckR_elementary`: if the check passes, `∫ e` is elementary in every realization of the
curve (`hasElementaryIntegral_rootSum`: over the splitting field of `sₖ`, a finite extension, the
term is the derivative of the sum of logarithms).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- A polynomial at an expression (Horner). -/
def polyAt (U : EE) : CPoly ℚ → EE
  | [] => EE.cst 0
  | c :: cs => EE.add (EE.cst c) (EE.mul U (polyAt U cs))

/-- A candidate `v + ∑ cᵢ log uᵢ + ∑ₖ ∑_{sₖ(a)=0} rₖ(a)/sₖ′(a) · log(Uₖ − a)`. -/
structure KAntiR where
  v : EE
  logs : List (ℚ × EE)
  rs : List (CPoly ℚ × CPoly ℚ × EE)

/-- The derivative of the candidate, as an expression. -/
def antiDR (n : ℕ) (p : CPoly ℚ) (A : KAntiR) : EE :=
  A.rs.foldr (fun t acc ↦
    EE.add (EE.mul (dE n p t.2.2) (EE.mul (polyAt t.2.2 t.1) (EE.inv (polyAt t.2.2 t.2.1)))) acc)
    (antiD n p ⟨A.v, A.logs⟩)

/-- **The check of a candidate with sums over roots.** -/
def antiCheckR (n : ℕ) (p : CPoly ℚ) (ks : (m : ℕ) → KindC m) (A : KAntiR) (e : EE) : Bool :=
  decide (0 < n) && !isZero p && A.v.nf &&
    (A.logs.all fun cu ↦ cu.2.nf &&
      zeroE n p ks (EE.sub (EE.mul cu.2 (EE.inv cu.2)) (EE.cst 1))) &&
    (A.rs.all fun t ↦ t.2.2.nf && squarefreeCheck t.2.1 &&
      decide ((trim t.1).length < (trim t.2.1).length) &&
      zeroE n p ks (EE.sub (EE.mul (polyAt t.2.2 t.2.1) (EE.inv (polyAt t.2.2 t.2.1)))
        (EE.cst 1))) &&
    zeroE n p ks (EE.sub (antiDR n p A) e)

universe u

variable {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma evE_polyAt {n : ℕ} {p : CPoly ℚ} (T : MTower (kumC n p) ks Cc L) (nodes : List EE)
    (U : EE) : ∀ q : CPoly ℚ,
    evE (kumC n p) T nodes (polyAt U q) = aeval (evE (kumC n p) T nodes U) (toPoly q)
  | [] => by simp [polyAt, evE]
  | c :: cs => by
    simp only [polyAt, evE, evE_polyAt T nodes U cs, toPoly_cons, map_add, map_mul, aeval_C,
      aeval_X, eq_ratCast]

/-- The value of `antiD`. -/
lemma evE_antiD (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) (hp : toPoly p ≠ 0)
    (T : MTower (kumC n p) ks Cc L) (nodes : List EE) (v : EE) (hv : v.nf = true) :
    ∀ l : List (ℚ × EE), (∀ cu ∈ l, cu.2.nf = true) →
      evE (kumC n p) T nodes (antiD n p ⟨v, l⟩) = (evE (kumC n p) T nodes v)′ +
        (l.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum := by
  intro l
  induction l with
  | nil => intro _; simp [antiD, evE_dE n hn p hp T nodes v hv]
  | cons cu l ih =>
    intro hl
    have ih' := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
    simp only [antiD, List.foldr_cons, evE, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', evE_dE n hn p hp T nodes cu.2 (hl cu List.mem_cons_self), logDeriv, div_eq_mul_inv]
    ring

lemma degree_lt_of_trim {r s : CPoly ℚ} (h : (trim r).length < (trim s).length) :
    (toPoly r).degree < (toPoly s).degree := by
  have hs : trim s ≠ [] := fun h0 ↦ by rw [h0] at h; simp at h
  have hs0 : toPoly s ≠ 0 := fun h0 ↦ hs ((trim_eq_nil_iff s).mpr h0)
  by_cases hr : trim r = []
  · have : toPoly r = 0 := by rw [← toPoly_trim, hr, toPoly_nil]
    rw [this, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hs0)
  · have h1 := length_trim hr
    have h2 := length_trim hs
    exact degree_lt_degree (by omega)

/-- **A checked candidate with sums over roots proves that the integral is elementary**, in
every realization of the curve. -/
theorem antiCheckR_elementary (n : ℕ) (p : CPoly ℚ) (A : KAntiR) (e : EE)
    (h : antiCheckR n p ks A e = true) (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    HasElementaryIntegral (evE (kumC n p) T nodes e) := by
  simp only [antiCheckR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hpz⟩, hv⟩, hlogs⟩, hrs⟩, hz⟩ := h
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  have hne : ∀ cu ∈ A.logs, evE (kumC n p) T nodes cu.2 ≠ 0 := by
    intro cu hcu h0
    have := zeroE_spec n p _ (hlogs cu hcu).2 T nodes
    simp only [EE.sub, evE, h0, zero_mul, Rat.cast_one, zero_add] at this
    exact one_ne_zero (neg_eq_zero.mp this)
  have hzero := zeroE_spec n p _ hz T nodes
  simp only [EE.sub, evE] at hzero
  rw [← sub_eq_add_neg, sub_eq_zero] at hzero
  rw [← hzero]
  -- the Liouville part
  have hbase : HasElementaryIntegral (evE (kumC n p) T nodes (antiD n p ⟨A.v, A.logs⟩)) := by
    rw [evE_antiD n hn p hp T nodes A.v hv A.logs fun cu hcu ↦ (hlogs cu hcu).1]
    have := hasElementaryIntegral_of_liouville_form (evE (kumC n p) T nodes A.v)
      (A.logs.map fun cu ↦ (((cu.1 : ℚ) : L), evE (kumC n p) T nodes cu.2)) (by
        intro q hq
        obtain ⟨cu, hcu, rfl⟩ := List.mem_map.mp hq
        exact ⟨deriv_ratCast' T cu.1, hne cu hcu⟩)
    rw [List.map_map] at this
    exact this
  -- the sums over roots, one by one
  have hfold : ∀ l : List (CPoly ℚ × CPoly ℚ × EE),
      (∀ t ∈ l, ((t.2.2.nf = true ∧ squarefreeCheck t.2.1 = true) ∧
        (trim t.1).length < (trim t.2.1).length) ∧
        zeroE n p ks (EE.sub (EE.mul (polyAt t.2.2 t.2.1) (EE.inv (polyAt t.2.2 t.2.1)))
          (EE.cst 1)) = true) →
      HasElementaryIntegral (evE (kumC n p) T nodes (l.foldr (fun t acc ↦
        EE.add (EE.mul (dE n p t.2.2) (EE.mul (polyAt t.2.2 t.1) (EE.inv (polyAt t.2.2 t.2.1))))
          acc) (antiD n p ⟨A.v, A.logs⟩))) := by
    intro l
    induction l with
    | nil => intro _; exact hbase
    | cons t l ih =>
      intro hl
      obtain ⟨⟨⟨hU, hsq⟩, hdeg⟩, hs1⟩ := hl t List.mem_cons_self
      have hrest := ih fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht')
      simp only [List.foldr_cons, evE]
      refine HasElementaryIntegral.add ?_ hrest
      rw [evE_dE n hn p hp T nodes t.2.2 hU, evE_polyAt, evE_polyAt, ← div_eq_mul_inv]
      have hs0 : aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1) ≠ 0 := by
        intro h0
        have := zeroE_spec n p _ hs1 T nodes
        simp only [EE.sub, evE, evE_polyAt, h0, zero_mul, Rat.cast_one, zero_add] at this
        exact one_ne_zero (neg_eq_zero.mp this)
      exact hasElementaryIntegral_rootSum (toPoly t.1) (toPoly t.2.1) (squarefreeCheck_sound hsq)
        (degree_lt_of_trim hdeg) _ hs0
  exact hfold A.rs hrs

end Curves.MT.Front
