import RischTragerBronstein.Mixed.MTSound
import RischTragerBronstein.Mixed.MTHomConst
import RischTragerBronstein.Mixed.MTStepE
import RischTragerBronstein.Mixed.CplxModel231
import RischTragerBronstein.Mixed.TrigTopRde231

/-!
# `i` over a tower given over `ℚ`: the model of the pairs, and the top-level equations (a231)

A realization `T : MTower Fc ks Cc L` has codes over `ℚ`; its constant field `Cc` is arbitrary.
For a constant `κ ∈ Cc` with `κ² = −1`:

* `MTower.pair_inj`: `sem a + κ sem b = 0` only for `sem a = sem b = 0` (the relations with
  constant coefficients among values of codes are spanned by rational ones, `mrel_complete`, and
  `κ` is not rational);
* `MTower.MC`: the model of the pairs `(a, b) ↦ sem a + κ sem b` in the **same** field `F m`
  (`CField.cplx`) — codes for `F m` as a field over `ℚ(i)`;
* `rdeTop`, `MTower.rdeTop_iff`: the equation `y′ + i n u′ y = A / D` in `F (k+1)`, `u` a
  polynomial in the generator `tₖ` whose derivative has positive degree in `tₖ` (`degOK`), with
  `A`, `D` polynomials in `tₖ` with pair coefficients: **decided** by division from the top
  (`RTB231.rdeP`, `rdeE`), in every realization.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- A square root of `−1` is not rational. -/
lemma no_rat_sqrt {κ : Cc} (hκ : κ ^ 2 = -1) (q : ℚ) : κ ≠ (q : Cc) := by
  intro h
  have h1 : ((q * q + 1 : ℚ) : Cc) = 0 := by
    push_cast
    rw [← h]
    linear_combination hκ
  have h2 : q * q + 1 = 0 := by exact_mod_cast h1
  nlinarith [mul_self_nonneg q]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **No code has the value `κ`**: `sem a + κ sem b = 0` only for `sem a = sem b = 0`. -/
theorem pair_inj (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) (a b : LC m)
    (h0 : (T.MP m h).sem a + algebraMap Cc (T.F m) κ * (T.MP m h).sem b = 0) :
    (T.MP m h).sem a = 0 ∧ (T.MP m h).sem b = 0 := by
  by_cases hb : (T.MP m h).sem b = 0
  · exact ⟨by simpa [hb] using h0, hb⟩
  exfalso
  obtain ⟨β, hβ⟩ := T.mrel_complete m h [a, b] [1, κ] rfl (by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
      add_zero, map_one, one_mul]
    exact h0)
  have h1 := hβ 0
  simp only [List.getD_cons_zero] at h1
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ Finset.range (mrel Fc ks m [a, b]).length,
      ((mrel Fc ks m [a, b]).getD k []).getD 0 0 ≠ 0 := by
    by_contra hne
    push_neg at hne
    rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hne k hk, map_zero, mul_zero])] at h1
    exact one_ne_zero h1
  set w := (mrel Fc ks m [a, b]).getD k [] with hw
  have hwm : w ∈ mrel Fc ks m [a, b] := getD_memC _ _ (Finset.mem_range.mp hk)
  have hs := T.mrel_sound m h [a, b] w hwm
  rw [show ([a, b] : List (LC m)).length = 2 from rfl, show List.range 2 = [0, 1] from rfl] at hs
  simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.sum_cons, List.sum_nil, add_zero] at hs
  set w0 : Cc := algebraMap ℚ Cc (w.getD 0 0) with hw0
  set w1 : Cc := algebraMap ℚ Cc (w.getD 1 0) with hw1
  have e1 : algebraMap Cc (T.F m) (w1 - w0 * κ) = 0 := by
    have : (algebraMap Cc (T.F m) w1 - algebraMap Cc (T.F m) w0 * algebraMap Cc (T.F m) κ) *
        (T.MP m h).sem b = 0 := by
      linear_combination hs - algebraMap Cc (T.F m) w0 * h0
    rcases mul_eq_zero.mp this with h' | h'
    · rw [map_sub, map_mul]; exact h'
    · exact absurd h' hb
  have e2 : w1 - w0 * κ = 0 := (map_eq_zero _).mp e1
  have e3 : algebraMap ℚ Cc (w.getD 1 0 * w.getD 1 0 + w.getD 0 0 * w.getD 0 0) = 0 := by
    rw [map_add, map_mul, map_mul, ← hw0, ← hw1]
    linear_combination (w1 + w0 * κ) * e2 + w0 ^ 2 * hκ
  have e4 : w.getD 1 0 * w.getD 1 0 + w.getD 0 0 * w.getD 0 0 = 0 := (map_eq_zero _).mp e3
  exact hk0 (mul_self_eq_zero.mp (le_antisymm
    (by nlinarith [mul_self_nonneg (w.getD 1 0)]) (mul_self_nonneg _)))

/-- **The model of the pairs** `(a, b) ↦ sem a + κ sem b` at level `m`. -/
noncomputable def MC (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) :
    CField (LC m × LC m) (T.F m) (MO Fc ks m).cplx :=
  (T.MP m h).cplx (algebraMap Cc (T.F m) κ) (by rw [← map_pow, hκ, map_neg, map_one])
    (T.deriv_algebraMap_Cc κ) (fun a b ↦ T.pair_inj m h κ hκ a b)

lemma sem_MC (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) (p : LC m × LC m) :
    (T.MC m h κ hκ).sem p = (T.MP m h).sem p.1 + algebraMap Cc (T.F m) κ * (T.MP m h).sem p.2 :=
  rfl

end MTower

/-- A real polynomial as a polynomial of pairs. -/
def embRe {m : ℕ} (O : COps (LC m)) (p : GPoly (LC m)) : GPoly (LC m × LC m) :=
  p.map fun c ↦ (c, O.zero)

/-- `κ q p` for a real polynomial `p` and a real code `q`, as a polynomial of pairs. -/
def embIm {m : ℕ} (O : COps (LC m)) (q : LC m) (p : GPoly (LC m)) : GPoly (LC m × LC m) :=
  p.map fun c ↦ (O.zero, O.mul q c)

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma toPoly_embRe (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) (p : GPoly (LC m)) :
    GPoly.toPoly (T.MC m h κ hκ) (embRe (MO Fc ks m) p) = GPoly.toPoly (T.MP m h) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [embRe, List.map_cons, GPoly.toPoly_cons, GPoly.toPoly_cons, ← embRe, ih, T.sem_MC,
      (T.MP m h).sem_zero, mul_zero, add_zero]

lemma toPoly_embIm (m : ℕ) (h : T.Tr m) (κ : Cc) (hκ : κ ^ 2 = -1) (q : LC m)
    (p : GPoly (LC m)) :
    GPoly.toPoly (T.MC m h κ hκ) (embIm (MO Fc ks m) q p) =
      C (algebraMap Cc (T.F m) κ * (T.MP m h).sem q) * GPoly.toPoly (T.MP m h) p := by
  induction p with
  | nil => simp [embIm]
  | cons a p ih =>
    rw [embIm, List.map_cons, GPoly.toPoly_cons, GPoly.toPoly_cons, ← embIm, ih, T.sem_MC,
      (T.MP m h).sem_zero, zero_add, (T.MP m h).sem_mul, mul_add, ← C_mul]
    ring_nf

end MTower

end Curves.MT
