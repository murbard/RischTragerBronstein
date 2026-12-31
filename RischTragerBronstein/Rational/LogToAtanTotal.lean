import RischTragerBronstein.Rational.LogToAtan
import RischTragerBronstein.Computable.Rational

/-!
# LogToAtan terminates with an answer

`logToAtan?_isSome`: for `A`, `B` not both zero, `logToAtan? A B` is `some _`: the fuel
`2 (len A + len B) + 4` is enough and every check of the recursion passes.

The measure: with `dl p` the length of the trimmed list (degree + 1, or 0 for the zero
polynomial), `μ(A, B) = 2 (dl A + dl B) + [dl A < dl B]`.  The exchange `(A, B) ↦ (−B, A)`
lowers the bracket; the Euclidean step `(A, B) ↦ (D, C)` (`B D − A C = γ`, `D` reduced modulo
`A`) has `dl D < dl A` and `dl C ≤ dl B`.  Coprimality is preserved (`B D − A C = γ` is a unit),
which is what makes Euclid's gcd a constant at each step.

`logToAtan_ratFunc`: over `ℚ` the statement of LogToAtan as an identity of rational functions,
with no hypothesis but `(A, B) ≠ (0, 0)`:
`∑_w 2 w′/(1 + w²) = 2 (A′B − AB′)/(A² + B²)` in `ℚ(x)`, `′` the derivative of polynomials.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace CPoly

namespace LTA

variable {K : Type*} [Field K] [DecidableEq K]

/-- The length of the trimmed list: `degree + 1`, or `0`. -/
def dl (p : CPoly K) : ℕ := (trim p).length

lemma dl_zero {p : CPoly K} (h : toPoly p = 0) : dl p = 0 := by
  rw [dl, (trim_eq_nil_iff p).mpr h]
  rfl

lemma dl_ne {p : CPoly K} (h : toPoly p ≠ 0) : dl p = (toPoly p).natDegree + 1 :=
  length_trim fun h0 ↦ h ((trim_eq_nil_iff p).mp h0)

lemma dl_neg (p : CPoly K) : dl (neg p) = dl p := by
  by_cases h : toPoly p = 0
  · rw [dl_zero h, dl_zero (by rw [toPoly_neg, h, neg_zero])]
  · rw [dl_ne h, dl_ne (by rw [toPoly_neg]; exact neg_ne_zero.mpr h), toPoly_neg, natDegree_neg]

lemma dl_le (p : CPoly K) : dl p ≤ p.length := length_trim_le p

lemma rem_zero_of_dvd (p d : CPoly K) (hd : toPoly d ≠ 0) (h : toPoly d ∣ toPoly p) :
    toPoly (divMod p d).2 = 0 := by
  have hs := divMod_spec p d
  have hlt := divMod_degree_lt p d hd
  have hdvd : toPoly d ∣ toPoly (divMod p d).2 := by
    have e : toPoly (divMod p d).2 = toPoly p - toPoly (divMod p d).1 * toPoly d := by
      linear_combination -hs
    rw [e]
    exact dvd_sub h (Dvd.intro_left _ rfl)
  exact eq_zero_of_dvd_of_degree_lt hdvd hlt

/-- The measure of the recursion. -/
def mu (A B : CPoly K) : ℕ := 2 * (dl A + dl B) + (if dl A < dl B then 1 else 0)

/-- **The recursion answers** on coprime polynomials when the fuel exceeds the measure. -/
theorem logToAtanAux_isSome : ∀ (n : ℕ) (A B : CPoly K),
    IsCoprime (toPoly A) (toPoly B) → mu A B < n → (logToAtanAux n A B).isSome = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, A, B, hcop, hmu => by
    rw [logToAtanAux]
    split_ifs with hB hdiv hlt
    · rfl
    · rfl
    · have hlt' : dl A < dl B := hlt
      apply logToAtanAux_isSome n
      · rw [toPoly_neg]
        exact hcop.symm.neg_left
      · simp only [mu, dl_neg, if_pos hlt'] at hmu ⊢
        rw [if_neg (by omega)]
        omega
    · have hge : dl B ≤ dl A := Nat.le_of_not_lt hlt
      have hB0 : toPoly B ≠ 0 := fun h0 ↦ hB ((isZero_iff B).mpr h0)
      have hA0 : toPoly A ≠ 0 := by
        intro h0
        have h1 := dl_ne hB0
        have h2 := dl_zero h0
        omega
      dsimp only
      obtain ⟨hg1, hg2⟩ := egcd_dvd B (neg A)
      have hbez := egcd_spec B (neg A)
      set e := egcd B (neg A) with he
      have hunit : IsUnit (toPoly e.1) := by
        obtain ⟨u, v, huv⟩ := hcop
        rw [toPoly_neg] at hg2
        exact isUnit_of_dvd_one (huv ▸ dvd_add (Dvd.dvd.mul_left ((dvd_neg).mp hg2) u)
          (Dvd.dvd.mul_left hg1 v))
      have hne : trim e.1 ≠ [] := fun h ↦ hunit.ne_zero ((trim_eq_nil_iff _).mp h)
      have hlen : (trim e.1).length = 1 := by
        rw [length_trim hne, natDegree_eq_zero_of_isUnit hunit]
      obtain ⟨γ, hγ⟩ := List.length_eq_one_iff.mp hlen
      obtain ⟨hγ0, hg⟩ := trim_singleton hγ
      have hlead : lead (trim e.1) = γ := by rw [hγ]; rfl
      rw [hlead]
      rw [toPoly_neg, hg] at hbez
      have hsD := divMod_spec e.2.1 A
      have hdegD := divMod_degree_lt e.2.1 A hA0
      set D := trim (divMod e.2.1 A).2 with hD
      have hDv : toPoly D = toPoly (divMod e.2.1 A).2 := toPoly_trim _
      rw [← hDv] at hsD hdegD
      have hnum : toPoly (sub (mul B D) [γ]) = toPoly B * toPoly D - Polynomial.C γ := by
        simp [toPoly]
      have hdvd : toPoly A ∣ toPoly (sub (mul B D) [γ]) := by
        rw [hnum]
        exact ⟨toPoly e.2.2 - toPoly B * toPoly (divMod e.2.1 A).1, by
          linear_combination hbez - toPoly B * hsD⟩
      have hsC := divMod_spec (sub (mul B D) [γ]) A
      rw [rem_zero_of_dvd _ _ hA0 hdvd, add_zero, hnum] at hsC
      set Cc := trim (divMod (sub (mul B D) [γ]) A).1 with hC
      have hCv : toPoly Cc = toPoly (divMod (sub (mul B D) [γ]) A).1 := toPoly_trim _
      rw [← hCv] at hsC
      have hchk : isZero (sub (sub (mul B D) (mul A Cc)) [γ]) = true := by
        rw [isZero_iff]
        simp only [toPoly_sub, toPoly_mul, toPoly_cons, toPoly_nil, mul_zero, add_zero]
        linear_combination hsC
      rw [if_pos ⟨hγ0, hchk⟩, Option.isSome_map]
      apply logToAtanAux_isSome n
      · have hinv : Polynomial.C γ⁻¹ * Polynomial.C γ = (1 : K[X]) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hγ0, Polynomial.C_1]
        exact ⟨Polynomial.C γ⁻¹ * toPoly B, -(Polynomial.C γ⁻¹ * toPoly A), by
          linear_combination Polynomial.C γ⁻¹ * hsC + hinv⟩
      · have hdA := dl_ne hA0
        have hdB := dl_ne hB0
        have hnd : (toPoly D).natDegree ≤ (toPoly A).natDegree :=
          natDegree_le_natDegree hdegD.le
        have h1 : dl D < dl A := by
          by_cases hd0 : toPoly D = 0
          · rw [dl_zero hd0]; omega
          · rw [dl_ne hd0, hdA]
            have := natDegree_lt_natDegree hd0 hdegD
            omega
        have h2 : dl Cc ≤ dl B := by
          by_cases hc0 : toPoly Cc = 0
          · rw [dl_zero hc0]; omega
          · rw [dl_ne hc0, hdB]
            have e1 : (toPoly Cc * toPoly A).natDegree =
                (toPoly Cc).natDegree + (toPoly A).natDegree := natDegree_mul hc0 hA0
            have e2 : (toPoly B * toPoly D - Polynomial.C γ).natDegree ≤
                (toPoly B).natDegree + (toPoly D).natDegree := by
              refine (natDegree_sub_le _ _).trans ?_
              rw [natDegree_C, max_eq_left (Nat.zero_le _)]
              exact natDegree_mul_le
            rw [hsC, e1] at e2
            omega
        have hmu' : 2 * (dl A + dl B) < n + 1 := by
          simp only [mu] at hmu
          omega
        simp only [mu]
        split_ifs <;> omega

/-- **LogToAtan answers** when `A`, `B` are not both zero. -/
theorem logToAtan?_isSome (A B : CPoly K) (h : toPoly A ≠ 0 ∨ toPoly B ≠ 0) :
    (logToAtan? A B).isSome = true := by
  unfold logToAtan?
  dsimp only
  obtain ⟨hg1, hg2⟩ := egcd_dvd A B
  have hbez := egcd_spec A B
  set g := trim (egcd A B).1 with hg
  have hgv : toPoly g = toPoly (egcd A B).1 := toPoly_trim _
  rw [← hgv] at hg1 hg2 hbez
  have hg0 : toPoly g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hg1 hg2
    rcases h with h | h
    · exact h hg1
    · exact h hg2
  have hra := rem_zero_of_dvd A g hg0 hg1
  have hrb := rem_zero_of_dvd B g hg0 hg2
  have hgz : isZero g = false := by
    rw [Bool.eq_false_iff, ne_eq, isZero_iff]
    exact hg0
  rw [if_pos ⟨hgz, (isZero_iff _).mpr hra, (isZero_iff _).mpr hrb⟩]
  have hA := divMod_spec A g
  have hB := divMod_spec B g
  rw [hra, add_zero] at hA
  rw [hrb, add_zero] at hB
  apply logToAtanAux_isSome
  · rw [toPoly_trim, toPoly_trim]
    refine ⟨toPoly (egcd A B).2.1, toPoly (egcd A B).2.2, ?_⟩
    apply mul_right_cancel₀ hg0
    rw [hA, hB] at hbez
    linear_combination hbez
  · have h1 := dl_le (trim (divMod A g).1)
    have h2 := dl_le (trim (divMod B g).1)
    simp only [mu, fuel]
    split_ifs <;> omega

/-- `logToAtan` is the answer of `logToAtan?`. -/
theorem logToAtan?_eq (A B : CPoly K) (h : toPoly A ≠ 0 ∨ toPoly B ≠ 0) :
    logToAtan? A B = some (logToAtan A B) := by
  obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.mp (logToAtan?_isSome A B h)
  rw [logToAtan, hws]
  rfl

section Rat

lemma sq_add_sq_ne_zero {a b : ℚ[X]} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have hz : ∀ t : ℚ, eval t a = 0 ∧ eval t b = 0 := fun t ↦ by
    have := congrArg (eval t) h0
    simp only [eval_add, eval_pow, eval_zero] at this
    constructor
    · nlinarith [sq_nonneg (eval t a), sq_nonneg (eval t b)]
    · nlinarith [sq_nonneg (eval t a), sq_nonneg (eval t b)]
  rcases h with h | h
  · exact h (Polynomial.funext fun t ↦ by rw [(hz t).1, eval_zero])
  · exact h (Polynomial.funext fun t ↦ by rw [(hz t).2, eval_zero])

lemma one_add_sq_ne_zero (w : ℚ[X]) : 1 + w ^ 2 ≠ 0 := by
  intro h0
  have := congrArg (eval 0) h0
  simp only [eval_add, eval_pow, eval_one, eval_zero] at this
  nlinarith [sq_nonneg (eval 0 w)]

open Differential in
/-- **LogToAtan over `ℚ`, as an identity of rational functions**: for `A`, `B` not both zero,
`∑_{w ∈ logToAtan A B} 2 w′/(1 + w²) = 2 (A′B − AB′)/(A² + B²)` in `ℚ(x)`. -/
theorem logToAtan_ratFunc (A B : CPoly ℚ) (h : toPoly A ≠ 0 ∨ toPoly B ≠ 0) :
    ((logToAtan A B).map fun w ↦
        2 * algebraMap ℚ[X] (RatFunc ℚ) (derivative (toPoly w)) /
          (1 + algebraMap ℚ[X] (RatFunc ℚ) (toPoly w) ^ 2)).sum =
      2 * (algebraMap ℚ[X] (RatFunc ℚ) (derivative (toPoly A)) *
            algebraMap ℚ[X] (RatFunc ℚ) (toPoly B) -
          algebraMap ℚ[X] (RatFunc ℚ) (toPoly A) *
            algebraMap ℚ[X] (RatFunc ℚ) (derivative (toPoly B))) /
        (algebraMap ℚ[X] (RatFunc ℚ) (toPoly A) ^ 2 +
          algebraMap ℚ[X] (RatFunc ℚ) (toPoly B) ^ 2) := by
  let _ : Differential ℚ := ⟨0⟩
  let _ := polynomialOfDeriv (1 : ℚ[X])
  let _ := ratFuncOfDeriv (1 : ℚ[X])
  have hDAP : DifferentialAlgebra ℚ[X] (RatFunc ℚ) := differentialAlgebra_ofFractionRing _ _
  set φ := algebraMap ℚ[X] (RatFunc ℚ) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hd : ∀ p : ℚ[X], (φ p)′ = φ (derivative p) := fun p ↦ by
    rw [hφ, deriv_algebraMap (A := ℚ[X]) (B := RatFunc ℚ)]
    change φ (implicitDeriv 1 p) = _
    rw [implicitDeriv_one_of_trivial (fun _ ↦ rfl)]
  have hAB : ev φ A ^ 2 + ev φ B ^ 2 ≠ 0 := by
    simp only [ev]
    rw [← map_pow, ← map_pow, ← map_add]
    exact (map_ne_zero_iff φ hinj).mpr (sq_add_sq_ne_zero h)
  have hw : ∀ w ∈ logToAtan A B, 1 + ev φ w ^ 2 ≠ 0 := fun w _ ↦ by
    simp only [ev]
    rw [← map_pow, ← map_one φ, ← map_add]
    exact (map_ne_zero_iff φ hinj).mpr (one_add_sq_ne_zero _)
  have hs := logToAtan?_spec φ A B _ (logToAtan?_eq A B h) hAB hw
  simp only [atanDeriv, ev, hd] at hs
  exact hs

end Rat

end LTA

end CPoly
