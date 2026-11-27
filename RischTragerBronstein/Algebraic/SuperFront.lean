import RischTragerBronstein.Algebraic.SuperHerm
import RischTragerBronstein.Jacobian.HypDecideAll
import RischTragerBronstein.Elementary.CommonExt

/-!
# A front end for the residue-free class on `yⁿ = p(x)`

On a superelliptic curve `yⁿ = p(x)` (`p ∈ ℚ[x]` squarefree, `gcd(n, deg p) = 1`) the integrand

  `A/D + ∑_c B_c y^{j_c} / p^{k_c}`   (`0 < j_c < n`, `1 ≤ k_c`)

is decided without leaving `ℚ`: the rational part always has an elementary integral, and each
radical term is decided by `super_decides_pow` (Hermite steps `supHerm`, then the reduction
`supRed`). `superFront` answers `true` when every term passes, `false` when exactly one term fails
(a sum of an elementary and a non-elementary integrand is not elementary,
`hasElementaryIntegral_add_iff_left`), and gives no answer when several terms fail.

`superFront_spec`: every answer is correct. No number field, no splitting field and no search
bound are involved, so this is the fast route for integrands such as `x/√(x³+x+1)`,
`(3x²+1)/√(x³+x+1)`, `1/∛(x²+1)`.
-/

open Polynomial

namespace CPoly

/-- A term `B yʲ / pᵏ`, coded as `(j, k, B)`. -/
abbrev STerm := ℕ × ℕ × CPoly ℚ

/-- The test of `super_decides_pow` for one term. -/
def superTest (n : ℕ) (p : CPoly ℚ) (c : STerm) : Bool :=
  isZero (supRed ((c.1 : ℚ) / n) p (supHerm c.1 n p c.2.2 c.2.1)).2

/-- The side conditions: `p` squarefree of positive degree prime to `n`, `D ≠ 0`, and
`0 < j < n`, `1 ≤ k` for every term. -/
def superOK (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Bool :=
  squarefreeCheck p && decide (2 ≤ (trim p).length) && decide (Nat.Coprime n ((trim p).length - 1))
    && !isZero D && cs.all fun c ↦ decide (0 < c.1) && decide (c.1 < n) && decide (1 ≤ c.2.1)

/-- **The decision** for `A/D + ∑_c B_c y^{j_c}/p^{k_c}` on `yⁿ = p`. -/
def superFront (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Option Bool :=
  if superOK n p D cs then
    match (cs.filter fun c ↦ !superTest n p c).length with
    | 0 => some true
    | 1 => some false
    | _ => none
  else none

section Spec

open Differential IntermediateField

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The value of a term. -/
noncomputable def stermVal (x y : E) (p : CPoly ℚ) (c : STerm) : E :=
  aeval x ((toPoly c.2.2).map (algebraMap ℚ Kc)) * y ^ c.1 /
    aeval x ((toPoly p).map (algebraMap ℚ Kc)) ^ c.2.1

omit [Differential Kc] [DifferentialAlgebra Kc E] [CharZero Kc] in
/-- Sums of terms: no failing term gives an elementary integral, exactly one failing term a
non-elementary one. -/
lemma sum_terms_aux (t : STerm → E) (test : STerm → Bool) : ∀ cs : List STerm,
    (∀ c ∈ cs, HasElementaryIntegral (t c) ↔ test c = true) →
    ((cs.filter fun c ↦ !test c).length = 0 → HasElementaryIntegral (cs.map t).sum) ∧
    ((cs.filter fun c ↦ !test c).length = 1 → ¬HasElementaryIntegral (cs.map t).sum)
  | [], _ => by
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    simpa using hasElementaryIntegral_of_deriv (0 : E)
  | c :: cs, h => by
    have ih := sum_terms_aux t test cs fun d hd ↦ h d (List.mem_cons_of_mem _ hd)
    have hc := h c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rcases hb : test c with _ | _
    · have hnc : ¬HasElementaryIntegral (t c) := fun hh ↦ by
        rw [hc.mp hh] at hb; cases hb
      simp only [List.filter_cons, hb, Bool.not_false, ite_true, List.length_cons]
      refine ⟨fun h0 ↦ by omega, fun h1 ↦ ?_⟩
      have hrest := ih.1 (by omega)
      rw [hasElementaryIntegral_add_iff_left hrest]
      exact hnc
    · have hyes : HasElementaryIntegral (t c) := hc.mpr hb
      simp only [List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [add_comm, hasElementaryIntegral_add_iff_left hyes]
      exact ih

/-- **Correctness of `superFront`**: on `yⁿ = p(x)`, with `E = Kc(x, y)` and `Kc` the constants. -/
theorem superFront_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (n : ℕ) (p A D : CPoly ℚ) (cs : List STerm)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc))) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (b : Bool) (h : superFront n p D cs = some b) :
    HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D) +
      (cs.map (stermVal (Kc := Kc) x y p)).sum) ↔ b = true := by
  unfold superFront at h
  split_ifs at h with hok
  simp only [superOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
    at hok
  obtain ⟨⟨⟨⟨hsqc, hlen⟩, hcop⟩, hDz⟩, hcs⟩ := hok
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
      superTest n p c = true := by
    intro c hc
    obtain ⟨⟨hj0, hjn⟩, hk⟩ := hcs c hc
    exact Differential.super_decides_pow hC hCall x y hx (algebraMap ℚ Kc) n p hsq hpd
      (by rw [hdeg]; exact hcop) hy hgen c.1 hj0 hjn c.2.1 hk c.2.2
  obtain ⟨h0, h1⟩ := sum_terms_aux (stermVal (Kc := Kc) x y p) (superTest n p) cs hterm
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
