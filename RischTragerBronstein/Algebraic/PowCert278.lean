import RischTragerBronstein.Computable.CPoly
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# (a278) Checked certificates: `p/q ∈ ℚ(x)` is not a `k`-th power; `Xⁿ − a` is irreducible

The reading of a `where` curve `yⁿ = a` as the one radical `root(a, n)` (`CLI/Where256.lean`)
answers for every root of the curve only when `yⁿ − a` is irreducible. Before, the tool looked
for a reason of reducibility with a test that could miss one (a specialization that had no
value, a bound on the size of the numbers) and accepted when it found none. Here the other
direction is certified:

* `not_pow_of_eval`: in the fraction field `K` of a unique factorization domain `R`, `P/Q` is not
  a `k`-th power as soon as, for one ring homomorphism `φ : R → ℚ` with `φ Q ≠ 0`, the rational
  number `φ P / φ Q` is not a `k`-th power (a `k`-th root `u/v` in lowest terms has `vᵏ ∣ Q`, so
  that `φ v ≠ 0` and `φ u / φ v` is a `k`-th root of the value);
* `qNotPow_spec`: a rational number is not a `k`-th power when it is negative and `k` is even,
  or its numerator or its denominator lies strictly between two consecutive `k`-th powers;
* `rfNotPow_spec`: the two together for `R = ℚ[x]`, `φ` the value at a rational point;
* `X_pow_sub_C_irreducible_two_mul_odd`: `X^(2m) − a`, `m` odd, is irreducible over a field when
  `a` is not a square nor a `p`-th power for a prime `p ∣ m` (Mathlib has the odd case,
  `X_pow_sub_C_irreducible_of_odd`; the case `4 ∣ n` of Capelli's criterion is not formalized);
* `irrChk_spec`: for `4 ∤ n`, `Xⁿ − P/Q` is irreducible over `ℚ(x)` when `irrChk n P Q cs` holds:
  for each prime `p ∣ n` the list `cs` has a point and two witnesses accepted by `rfNotPow`.

All of it is exact arithmetic on integers; the certificates (points, witnesses) are proposals.
-/

namespace RTB.PowCert

open Polynomial

/-! ### Rational numbers that are not `k`-th powers -/

/-- `m` lies strictly between `rᵏ` and `(r + 1)ᵏ`. -/
def natNotPow (k m r : ℕ) : Bool := decide (r ^ k < m) && decide (m < (r + 1) ^ k)

theorem natNotPow_spec {k m r : ℕ} (h : natNotPow k m r = true) (b : ℕ) : b ^ k ≠ m := by
  simp only [natNotPow, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hb
  rw [← hb] at h
  have h1 : r < b := lt_of_pow_lt_pow_left₀ k (Nat.zero_le b) h.1
  have h2 : b < r + 1 := lt_of_pow_lt_pow_left₀ k (Nat.zero_le (r + 1)) h.2
  omega

/-- The certificate that `q` is not a `k`-th power in `ℚ`: `q < 0` with `k` even, or the
numerator (witness `r`) or the denominator (witness `s`) is not a `k`-th power. -/
def qNotPow (k : ℕ) (q : ℚ) (r s : ℕ) : Bool :=
  (decide (q < 0) && decide (k % 2 = 0)) || natNotPow k q.num.natAbs r || natNotPow k q.den s

theorem qNotPow_spec {k : ℕ} {q : ℚ} {r s : ℕ} (h : qNotPow k q r s = true) (b : ℚ) :
    b ^ k ≠ q := by
  intro hb
  simp only [qNotPow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨h1, h2⟩ | h) | h
  · have : Even k := Nat.even_iff.2 h2
    have h0 : 0 ≤ b ^ k := this.pow_nonneg b
    rw [hb] at h0
    exact absurd h1 (not_lt.2 h0)
  · apply natNotPow_spec h b.num.natAbs
    rw [← hb, Rat.num_pow, Int.natAbs_pow]
  · apply natNotPow_spec h b.den
    rw [← hb, Rat.den_pow]

/-! ### Specialization -/

/-- **A value that is not a `k`-th power**: in the fraction field `K` of a unique factorization
domain `R`, `P/Q` is not a `k`-th power when its value under a ring homomorphism `φ : R → ℚ`
with `φ Q ≠ 0` is not one. -/
theorem not_pow_of_eval {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* ℚ) (P Q : R) (k : ℕ)
    (hQ : φ Q ≠ 0) (hq : ∀ c : ℚ, c ^ k ≠ φ P / φ Q) (b : K) :
    b ^ k ≠ algebraMap R K P / algebraMap R K Q := by
  intro hb
  obtain ⟨u, v, huv, rfl⟩ := IsFractionRing.exists_reduced_fraction (A := R) (K := K) b
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hQ0 : Q ≠ 0 := fun h ↦ hQ (by rw [h, map_zero])
  have hQK : algebraMap R K Q ≠ 0 := fun h ↦ hQ0 (hinj (by rw [h, map_zero]))
  have hv0 : (v : R) ≠ 0 := nonZeroDivisors.coe_ne_zero v
  have hvK : algebraMap R K (v : R) ≠ 0 := fun h ↦ hv0 (hinj (by rw [h, map_zero]))
  -- `uᵏ Q = P vᵏ` in `R`
  have hR : u ^ k * Q = P * (v : R) ^ k := by
    apply hinj
    rw [IsFractionRing.mk'_eq_div, div_pow, div_eq_div_iff (pow_ne_zero k hvK) hQK] at hb
    simpa only [map_mul, map_pow] using hb
  -- `vᵏ ∣ Q`
  have hdvd : (v : R) ^ k ∣ Q :=
    (huv.pow (m := k) (n := k)).symm.dvd_of_dvd_mul_left (Dvd.intro_left P hR.symm)
  have hφv : φ (v : R) ≠ 0 := by
    intro h
    obtain ⟨w, hw⟩ := hdvd
    apply hQ
    rcases Nat.eq_zero_or_pos k with hk | hk
    · -- `k = 0`: then `Q = P`, and `c⁰ = 1 = φ P / φ Q` contradicts `hq`
      subst hk
      simp only [pow_zero, one_mul, mul_one] at hR
      have h1 := hq 1
      rw [pow_zero, ← hR, div_self hQ] at h1
      exact (h1 rfl).elim
    · rw [hw, map_mul, map_pow, h, zero_pow hk.ne', zero_mul]
  apply hq (φ u / φ (v : R))
  rw [div_pow, div_eq_div_iff (pow_ne_zero k hφv) hQ]
  simpa only [map_mul, map_pow] using congrArg φ hR

/-! ### Rational functions over `ℚ` given by coefficient lists -/

/-- The value of a coefficient list (constant coefficient first) at a rational point. -/
def evQ (f : CPoly ℚ) (t : ℚ) : ℚ := f.foldr (fun a acc ↦ a + t * acc) 0

lemma evQ_eq_eval (f : CPoly ℚ) (t : ℚ) : evQ f t = (CPoly.toPoly f).eval t := by
  induction f with
  | nil => simp [evQ]
  | cons a f ih =>
    have : evQ (a :: f) t = a + t * evQ f t := rfl
    rw [this, ih]
    simp

/-- The certificate that `P/Q` is not a `k`-th power in `ℚ(x)`: at the point `x₀`, `Q(x₀) ≠ 0`
and `P(x₀)/Q(x₀)` is not a `k`-th power in `ℚ` (`qNotPow`, witnesses `r`, `s`). -/
def rfNotPow (k : ℕ) (P Q : CPoly ℚ) (x₀ : ℚ) (r s : ℕ) : Bool :=
  decide (evQ Q x₀ ≠ 0) && qNotPow k (evQ P x₀ / evQ Q x₀) r s

theorem rfNotPow_spec {k : ℕ} {P Q : CPoly ℚ} {x₀ : ℚ} {r s : ℕ}
    (h : rfNotPow k P Q x₀ r s = true) (b : RatFunc ℚ) :
    b ^ k ≠ algebraMap ℚ[X] (RatFunc ℚ) (CPoly.toPoly P) /
      algebraMap ℚ[X] (RatFunc ℚ) (CPoly.toPoly Q) := by
  simp only [rfNotPow, Bool.and_eq_true, decide_eq_true_eq] at h
  apply not_pow_of_eval (Polynomial.evalRingHom x₀) (CPoly.toPoly P) (CPoly.toPoly Q) k
  · rw [Polynomial.coe_evalRingHom, ← evQ_eq_eval]
    exact h.1
  · intro c
    rw [Polynomial.coe_evalRingHom, ← evQ_eq_eval, ← evQ_eq_eval]
    exact qNotPow_spec h.2 c

/-! ### Irreducibility of `Xⁿ − a` -/

/-- **`X^(2m) − a`, `m` odd, is irreducible** when `a` is not a square nor a `p`-th power for a
prime `p ∣ m` (Mathlib's `X_pow_sub_C_irreducible_of_odd` over the quadratic extension, the
norm of a `p`-th root of `√a` giving a `p`-th root of `a`). -/
theorem X_pow_sub_C_irreducible_two_mul_odd {K : Type*} [Field K] {m : ℕ} (hm : Odd m) {a : K}
    (h2 : ∀ b : K, b ^ 2 ≠ a) (ha : ∀ p : ℕ, p.Prime → p ∣ m → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ (m * 2) - C a) := by
  apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_two h2)
  intro E _ _ x hx
  have hint : IsIntegral K x := not_not.mp fun h ↦ by
    simpa only [degree_zero, degree_X_pow_sub_C (by norm_num : 0 < 2),
      WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dite_eq_right h))
  apply X_pow_sub_C_irreducible_of_odd hm
  intro q hq hqm b hb
  have hqodd : Odd q := Odd.of_dvd_nat hm hqm
  have hN : (Algebra.norm K b) ^ q = -a := by
    rw [← map_pow, hb, ← IntermediateField.adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [IntermediateField.minpoly_gen, hx]
  exact ha q hq hqm (-(Algebra.norm K b)) (by rw [hqodd.neg_pow, hN, neg_neg])

/-- The certificate of irreducibility of `Xⁿ − P/Q` over `ℚ(x)`, `4 ∤ n`: for every prime
`p ∣ n` an entry `(p, x₀, r, s)` of `cs` accepted by `rfNotPow`. -/
def irrChk (n : ℕ) (P Q : CPoly ℚ) (cs : List (ℕ × ℚ × ℕ × ℕ)) : Bool :=
  decide (n ≠ 0) && decide (n % 4 ≠ 0) &&
    n.primeFactorsList.all fun p ↦
      cs.any fun c ↦ c.1 == p && rfNotPow p P Q c.2.1 c.2.2.1 c.2.2.2

/-- **`irrChk` is sound**: `Xⁿ − P/Q` is irreducible over `ℚ(x)`. -/
theorem irrChk_spec {n : ℕ} {P Q : CPoly ℚ} {cs : List (ℕ × ℚ × ℕ × ℕ)}
    (h : irrChk n P Q cs = true) :
    Irreducible (X ^ n - C (algebraMap ℚ[X] (RatFunc ℚ) (CPoly.toPoly P) /
      algebraMap ℚ[X] (RatFunc ℚ) (CPoly.toPoly Q))) := by
  simp only [irrChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hn0, hn4⟩, hall⟩ := h
  have hp : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : RatFunc ℚ,
      b ^ p ≠ algebraMap ℚ[X] (RatFunc ℚ) (CPoly.toPoly P) /
        algebraMap ℚ[X] (RatFunc ℚ) (CPoly.toPoly Q) := by
    intro p hp hpn b
    obtain ⟨c, _, hc1, hc2⟩ := hall p ((Nat.mem_primeFactorsList hn0).2 ⟨hp, hpn⟩)
    exact rfNotPow_spec hc2 b
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := he
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | h
      · exact absurd (by omega : (j + j + (j + j)) % 4 = 0) hn4
      · exact h
    have : m + m = m * 2 := by ring
    rw [this]
    exact X_pow_sub_C_irreducible_two_mul_odd hmodd
      (hp 2 Nat.prime_two ⟨m, by ring⟩)
      (fun p hpp hpm ↦ hp p hpp (Dvd.dvd.mul_right hpm 2 |>.trans (by rw [this])))
  · exact X_pow_sub_C_irreducible_of_odd ho hp

/-! ### The search for the certificates (unverified: `rfNotPow` checks what it finds) -/

/-- Bisection for the integer part of the `k`-th root of `m`: `lo^k ≤ m < hi^k`. -/
def rootGo (k m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid ^ k ≤ m then rootGo k m f mid hi else rootGo k m f lo mid

/-- The integer part of the `k`-th root of `m` (`k ≥ 1`), for numbers of any size. -/
def natRoot (k m : ℕ) : ℕ :=
  if k = 0 then 0 else rootGo k m (Nat.log2 m + 3) 0 (2 ^ (Nat.log2 m / k + 1))

/-- Is `q` a `k`-th power in `ℚ`? Exact (not used by the theorems). -/
def qIsPow (k : ℕ) (q : ℚ) : Bool :=
  if q = 0 then true
  else if q < 0 && k % 2 == 0 then false
  else (natRoot k q.num.natAbs) ^ k == q.num.natAbs && (natRoot k q.den) ^ k == q.den

/-- The points tried. -/
def certPts : List ℚ :=
  [2, 3, 5, 7, 1 / 2, 3 / 2, -2, -3, 4, 6, 10, 11, 13, 5 / 3, 7 / 5, -1 / 2, 17, 19, -7, 9 / 4]

/-- A certificate `(x₀, r, s)` accepted by `rfNotPow k P Q`, if one of the points gives one. -/
def findCert (k : ℕ) (P Q : CPoly ℚ) : Option (ℚ × ℕ × ℕ) :=
  certPts.findSome? fun (x₀ : ℚ) ↦
    let d := evQ Q x₀
    if d = 0 then none
    else
      let q := evQ P x₀ / d
      let r := natRoot k q.num.natAbs
      let s := natRoot k q.den
      if rfNotPow k P Q x₀ r s then some (x₀, r, s) else none

end RTB.PowCert

