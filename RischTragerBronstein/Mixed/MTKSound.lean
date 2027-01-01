import RischTragerBronstein.Mixed.MTKFinal

/-!
# `MTK.elM` answers at every bound, and every answer is correct

Over the line the decision `MTK.elM` never uses its search bound (level `0` answers `some true`,
the levels above pass the bound down): `elM_bound`. It always answers: `elM_isSome`. With
`elM_decides_any`: **the answer of `elM`, at any bound, is correct** in every realization of a
tower certified by `certC` (`elM_sound`). (a288, range B.)
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace MTK

open CPoly Sup

variable {Rk : Type} [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk]
  [HasNatTest Rk] {ks : (m : ℕ) → KindC Rk m} {lv : (m : ℕ) → LC Rk m}

/-- **The bound is not used.** -/
lemma elM_bound : ∀ (m : ℕ) (q : LC Rk m) (N N' : ℕ),
    elM Rk ks lv m q N = elM Rk ks lv m q N'
  | 0, _, _, _ => rfl
  | m + 1, q, N, N' => by
    rcases hk : ks m with η | a
    · simp only [elM, hk]
      split_ifs with h1 h2
      · rfl
      · rfl
      · rcases hmc : mchain Rk ks lv m η _ _ _ with _ | Q1
        · rfl
        · exact elM_bound m _ N N'
    · simp only [elM, hk]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact elM_bound m _ N N'

/-- **`elM` always answers.** -/
lemma elM_isSome : ∀ (m : ℕ) (q : LC Rk m) (N : ℕ), (elM Rk ks lv m q N).isSome = true
  | 0, _, _ => rfl
  | m + 1, q, N => by
    rcases hk : ks m with η | a
    · simp only [elM, hk]
      split_ifs with h1 h2
      · rfl
      · rfl
      · rcases hmc : mchain Rk ks lv m η _ _ _ with _ | Q1
        · rfl
        · exact elM_isSome m _ N
    · simp only [elM, hk]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact elM_isSome m _ N

universe u

/-- **`elM` is correct at every bound**: for a realization of height `k` generating `L` whose
tower is certified by `certC`, the answer `some b` is the truth. -/
theorem elM_sound {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L]
    [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    [Algebra Rk Cc]
    (T : MTower Rk ks Cc L) (k : ℕ) (hn : T.n = k) (hc : certC Rk ks lv k = true)
    (hgen : ∀ z : L, z ∈ T.F k) (q : LC Rk k) (N : ℕ) (b : Bool)
    (h : elM Rk ks lv k q N = some b) :
    (HasElementaryIntegral (T.ev k q) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (T.ev k q)) := by
  obtain ⟨N₀, hN⟩ := elM_decides_any T k hn hc hgen q
  obtain ⟨b', hb', hiff, hin⟩ := hN N₀ le_rfl
  rw [elM_bound k q N₀ N, h] at hb'
  obtain rfl := Option.some.inj hb'
  exact ⟨hiff, hin⟩

end MTK
