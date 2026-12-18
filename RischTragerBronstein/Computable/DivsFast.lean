import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Order.Basic

/-!
# The divisors of a natural number from its prime factors

`divsS n` lists the divisors of `n > 0` in increasing order: `divsPF` builds them from the
smallest prime factor `Nat.minFac n` and the divisors of `n / Nat.minFac n`, then they are sorted.
`divsS_eq` proves that this is the list `(List.range (n + 1)).filter (· ∣ n)`, which the
rational root candidates (`CPoly.divsN`) and the Kronecker search (`CPoly.Kron.divsZ`) compute in
`n` steps; the `@[csimp]` lemmas at their definitions make `divsS` the compiled code (a156: the
constant coefficient `5¹³` of `(7x + 5)¹³` or `3⁴¹` of `(3 − 2x)⁴¹` took minutes or more; now the
cost is that of `Nat.minFac`, at most `√n` trial divisions for each prime factor found).
-/

namespace CPoly

/-- The divisors of `n ≥ 1` (unsorted, without repetitions): those of `n / p` and their products
with `p`, for `p = Nat.minFac n`. -/
def divsPF (n : ℕ) : List ℕ :=
  if h : n ≤ 1 then [1] else
    have : n / n.minFac < n :=
      Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
    let ds := divsPF (n / n.minFac)
    (ds ++ ds.map (· * n.minFac)).dedup

lemma mem_divsPF (n : ℕ) (hn : n ≠ 0) (d : ℕ) : d ∈ divsPF n ↔ d ∣ n := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
  rw [divsPF]
  by_cases h1 : n ≤ 1
  · have : n = 1 := by omega
    subst this
    simp
  · simp only [h1, dite_false, List.mem_dedup, List.mem_append, List.mem_map]
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    set p := n.minFac
    have hpn : p * (n / p) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hm0 : n / p ≠ 0 := fun h ↦ hn (by rw [← hpn, h, Nat.mul_zero])
    have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
    have ihm := fun e ↦ ih (n / p) hlt hm0 e
    simp only [ihm]
    constructor
    · rintro (h | ⟨e, he, rfl⟩)
      · exact h.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      · rw [← hpn, Nat.mul_comm p]
        exact Nat.mul_dvd_mul_right he p
    · intro hd
      rw [← hpn] at hd
      obtain ⟨k₁, k₂, h1', h2', rfl⟩ := Nat.dvd_mul.mp hd
      rcases hp.eq_one_or_self_of_dvd k₁ h1' with rfl | rfl
      · left; rwa [Nat.one_mul]
      · right; exact ⟨k₂, h2', Nat.mul_comm _ _⟩

lemma nodup_divsPF (n : ℕ) : (divsPF n).Nodup := by
  rw [divsPF]
  split
  · simp
  · exact List.nodup_dedup _

/-- The divisors of `n` in increasing order (`[0]` for `n = 0`). -/
def divsS (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (divsPF n).mergeSort fun a b ↦ decide (a ≤ b)

lemma divsS_sorted (n : ℕ) (hn : n ≠ 0) : (divsS n).Pairwise (· < ·) := by
  unfold divsS
  simp only [hn, ite_false]
  have h1 := List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (divsPF n)
  have h2 : ((divsPF n).mergeSort fun a b ↦ decide (a ≤ b)).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_divsPF n)
  refine (h1.and h2).imp ?_
  rintro a b ⟨hab, hne⟩
  simp only [decide_eq_true_eq] at hab
  omega

/-- **`divsS` is the list of the divisors** of `n` up to `n`, in increasing order. -/
theorem divsS_eq (n : ℕ) : divsS n = (List.range (n + 1)).filter (· ∣ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  have hn' : n ≠ 0 := hn.ne'
  refine (divsS_sorted n hn').eq_of_mem_iff (List.pairwise_lt_range.filter _) fun d ↦ ?_
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  unfold divsS
  simp only [hn', ite_false, List.mem_mergeSort, mem_divsPF n hn' d]
  exact ⟨fun h ↦ ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h), h⟩, fun h ↦ h.2⟩

end CPoly

