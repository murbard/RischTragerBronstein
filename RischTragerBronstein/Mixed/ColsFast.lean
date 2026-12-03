import RischTragerBronstein.Algebraic.SuperPrincipal
import RischTragerBronstein.Computable.Kronecker

/-!
# The columns of the principality test, each in linear time (a101)

The column of the monomial `xᵃ yⁱ` in the linear system of "`m Γ` is principal" is, at each point
`(α, β)` of multiplicity `ℓ`, the jet of `(α + X)ᵃ Vⁱ` modulo `X^ℓ` (`V` the branch of `y`).
`colsNF` (the compiled code of `colsN`) precomputes the truncated powers of `α + X` and of `V`,
then multiplies them for each column: `O(ℓ²)` per column. On the moved divisor of
`√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)` (`6 (0, √2) + 2 (1, √2) + 2 (−1, √2)`, order `49` modulo `47`) the test
has 490 columns and `ℓ = 294` at the first point: 6 s in the products.

Here the jets of `Vⁱ (α + X)ᵃ` are computed for `a = 0, 1, …` by one multiplication by the linear
`α + X` each (`truncPowsAux` started at the truncated `Vⁱ`): `O(ℓ)` per column.

The branch jets themselves: `branchCN` (Newton's iteration, the powers recomputed at each step)
is `O(ℓ³)`, 2 s at `ℓ = 294`; for a square root, `sqrtJet` computes the jet coefficient by
coefficient (`O(ℓ²)`), checked (its square is the Taylor expansion of `f` modulo `X^ℓ`), and
agrees with `branchCN` modulo `X^ℓ` by the uniqueness of branch jets (`branchN_unique`).

* `sqrtJet`, `fastBranch`, **`agreeL_fastBranch`**;
* `colNG`, `colTab`, `colsNG`; **`colsNG_eq`**: `colsNG f n d Γ M = colsN f n d Γ M`.
-/

open Polynomial CPoly

namespace Sup

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### Square-root jets in quadratic time -/

/-- The jet of `√F₀` modulo `X^ℓ` with constant term `β`: `vₜ = (F₀ₜ − ∑_{0<i<t} vᵢ vₜ₋ᵢ)/(2β)`
(`O(ℓ²)`; `branchCN`, Newton's iteration with the powers recomputed at each step, is `O(ℓ³)`). -/
def sqrtJet (F₀ : CPoly F) (β : F) (ℓ : ℕ) : CPoly F := Id.run do
  let mut v : Array F := #[β]
  for t in [1:ℓ] do
    let mut s : F := 0
    for i in [1:t] do
      s := s + v.getD i 0 * v.getD (t - i) 0
    v := v.push ((F₀.getD t 0 - s) / (2 * β))
  return v.toList

/-- **The branch jet used by the columns**: `sqrtJet` when `n = 2`, checked (constant term `β`,
square equal to the Taylor expansion of `f` modulo `X^ℓ`, `2β ≠ 0`), else `branchCN`. -/
def fastBranch (f : CPoly F) (n : ℕ) (α β : F) (ℓ : ℕ) : CPoly F :=
  let F₀ := Jac.taylorC α f
  let W := sqrtJet F₀ β ℓ
  if n = 2 ∧ (n : F) * β ^ (n - 1) ≠ 0 ∧ β ^ n = Kron.evalC f α ∧ W.getD 0 0 = β ∧
      Jac.truncC ℓ ((truncPows ℓ W (n + 1)).getD n []) = Jac.truncC ℓ F₀ then W
  else branchCN f n α β ℓ

lemma agreeL_of_truncC_eq {ℓ : ℕ} {p q : CPoly F} (h : Jac.truncC ℓ p = Jac.truncC ℓ q) :
    AgreeL ℓ (toPoly p) (toPoly q) := by
  intro t ht
  have := congrArg (fun r ↦ (toPoly r).coeff t) h
  simp only [Jac.coeff_truncC, if_pos ht] at this
  exact this

lemma AgreeL.symm' {ℓ : ℕ} {P Q : F[X]} (h : AgreeL ℓ P Q) : AgreeL ℓ Q P :=
  fun t ht ↦ (h t ht).symm

lemma AgreeL.pow' {ℓ : ℕ} {P Q : F[X]} (h : AgreeL ℓ P Q) : ∀ i : ℕ, AgreeL ℓ (P ^ i) (Q ^ i)
  | 0 => AgreeL.refl _ _
  | i + 1 => by rw [pow_succ, pow_succ]; exact (AgreeL.pow' h i).mul h

lemma agreeL_of_dvd {ℓ : ℕ} {P Q : F[X]} (h : X ^ ℓ ∣ P - Q) : AgreeL ℓ P Q := by
  intro t ht
  have := (Polynomial.X_pow_dvd_iff.mp h) t ht
  rw [coeff_sub, sub_eq_zero] at this
  exact this

/-- **`fastBranch` agrees with `branchCN` modulo `X^ℓ`.** -/
lemma agreeL_fastBranch (f : CPoly F) (n : ℕ) (α β : F) (ℓ : ℕ) :
    AgreeL ℓ (toPoly (fastBranch f n α β ℓ)) (toPoly (branchCN f n α β ℓ)) := by
  unfold fastBranch
  simp only []
  split_ifs with hc
  · obtain ⟨hn, hu, hf, h0, ht⟩ := hc
    have hn0 : 0 < n := by omega
    have hW : IsBranchN (toPoly f) n α β ℓ
        (toPoly (sqrtJet (Jac.taylorC α f) β ℓ)) := by
      refine ⟨by rw [coeff_toPoly]; exact h0, ?_⟩
      refine Polynomial.X_pow_dvd_iff.mpr fun t htl ↦ ?_
      have h1 := agreeL_truncPows ℓ (sqrtJet (Jac.taylorC α f) β ℓ) (n + 1) n (by omega)
      have h2 := agreeL_of_truncC_eq ht
      rw [Jac.toPoly_taylorC] at h2
      rw [coeff_sub, ← (h1 t htl), h2 t htl, sub_self]
    have hB := (branchCN_spec f n hn0 α β hu (by rw [← Kron.evalC_eq]; exact hf) ℓ).mono
      (Nat.le_succ ℓ)
    exact agreeL_of_dvd (branchN_unique hn0 (IsUnit.mk0 _ hu) hW hB)
  · exact AgreeL.refl _ _

/-- The column of `xᵃ yⁱ` read in the tables `Ts` (one per point: for each `i`, the truncated
jets of `Vⁱ (α + X)ᵃ`, `a = 0, 1, …`). -/
def colNG (Γ : List (F × F × ℕ)) (Ts : List (List (List (CPoly F)))) (ai : ℕ × ℕ) : CPoly F :=
  (List.zipWith (fun q T ↦ Jac.truncC q.2.2 ((T.getD ai.2 []).getD ai.1 [])) Γ Ts).flatten

/-- The tables of a point. -/
def colTab (n M : ℕ) (q : F × F × ℕ) (V : CPoly F) : List (List (CPoly F)) :=
  let VP := truncPows q.2.2 V n
  (List.range n).map fun i ↦ truncPowsAux q.2.2 [q.1, 1] (M + 1) (VP.getD i [])

/-- **The columns, each in linear time.** -/
def colsNG (f : CPoly F) (n d : ℕ) (Γ : List (F × F × ℕ)) (M : ℕ) : List (CPoly F) :=
  let Ts := List.zipWith (colTab n M) Γ (Γ.map fun q ↦ fastBranch f n q.1 q.2.1 q.2.2)
  (basisN n d M).map (colNG Γ Ts)

lemma colN_eq_colNG (f : CPoly F) (n M : ℕ) (ai : ℕ × ℕ) (ha : ai.1 < M + 1) (hi : ai.2 < n) :
    ∀ (Γ : List (F × F × ℕ)),
    colN Γ (Γ.map fun q ↦ branchCN f n q.1 q.2.1 q.2.2) ai =
      colNG Γ (List.zipWith (colTab n M) Γ (Γ.map fun q ↦ fastBranch f n q.1 q.2.1 q.2.2)) ai
  | [] => by simp [colN, colNG]
  | q :: Γ => by
    classical
    have ih := colN_eq_colNG f n M ai ha hi Γ
    simp only [colN, colNG, List.map_cons, List.zipWith_cons_cons, List.flatten_cons] at ih ⊢
    rw [ih]
    congr 1
    apply truncC_eq_of_agreeL
    set V := branchCN f n q.1 q.2.1 q.2.2
    set W := fastBranch f n q.1 q.2.1 q.2.2
    have hT : ((colTab n M q W).getD ai.2 []) =
        truncPowsAux q.2.2 [q.1, 1] (M + 1) ((truncPows q.2.2 W n).getD ai.2 []) := by
      unfold colTab
      simp only []
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    rw [hT, toPoly_mul, Jac.toPoly_taylorC, toPoly_monomial, map_one, one_mul, X_pow_comp,
      toPoly_powC]
    have hl : toPoly ([q.1, 1] : CPoly F) = X + C q.1 := by simp; ring
    have h1 := agreeL_truncPowsAux q.2.2 ([q.1, 1] : CPoly F) (M + 1)
      ((truncPows q.2.2 W n).getD ai.2 []) ai.1 ha
    have hWV : AgreeL q.2.2 (toPoly W ^ ai.2) (toPoly V ^ ai.2) :=
      (agreeL_fastBranch f n q.1 q.2.1 q.2.2).pow' ai.2
    have h2 : AgreeL q.2.2 (toPoly ((truncPows q.2.2 W n).getD ai.2 []) * toPoly [q.1, 1] ^ ai.1)
        (toPoly V ^ ai.2 * (X + C q.1) ^ ai.1) := by
      rw [hl]
      exact ((agreeL_truncPows q.2.2 W n ai.2 hi).trans hWV).mul (AgreeL.refl _ _)
    have h3 := h1.trans h2
    intro t ht
    rw [mul_comm, (h3 t ht).symm]

/-- **`colsNG` is `colsN`.** -/
theorem colsNG_eq (f : CPoly F) (n d : ℕ) (Γ : List (F × F × ℕ)) (M : ℕ) :
    colsNG f n d Γ M = colsN f n d Γ M := by
  unfold colsN colsNG
  simp only []
  refine (List.map_congr_left fun ai hai ↦ ?_)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [basisN] at hai
    · exact h
  obtain ⟨hi, hle⟩ := (mem_basisN n d M ai.1 ai.2 hn).mp hai
  have ha : ai.1 < M + 1 := by
    have : ai.1 ≤ n * ai.1 := Nat.le_mul_of_pos_left _ hn
    omega
  exact (colN_eq_colNG f n M ai ha hi Γ).symm

end Sup
