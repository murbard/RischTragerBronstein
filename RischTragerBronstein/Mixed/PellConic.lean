import Mathlib

/-!
# The Pell equation on a conic: `p² − A q² = κ X^{2n}`, `deg A = 2`

`A = a X² + b X + c` over a field `C` of characteristic `≠ 2`, with `a = s²`, `c = β²`
(`s, β ∈ C`, non-zero) and `b² ≠ 4ac`. On the conic `y² = A(x)` the functions

  `V∞ = y + s x + b/(2s)`   (norm `−κ∞`, `κ∞ = b²/(4a) − c`: a Pell unit),
  `V₀ = y − β − (b/(2β)) x`   (norm `−κ₀ x²`, `κ₀ = b²/(4c) − a`)

and `x` generate, with the constants, every `p(x) + q(x) y` whose norm is a constant times an
even power of `x` (**`good_of_pell`**): if the norm is divisible by `x`, either `x` divides
`p` and `q`, or multiplying by `y ± ℓ` (`ℓ = β + (b/(2β)) x`) makes both components divisible
by `x²`; a Pell unit (`good_of_unit`) is reduced by `s x + b/(2s) ∓ y`, which lowers `deg p`.
-/

open Polynomial

namespace PellConic

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-- The elements `γ xⁱ V₀ʲ V∞ᵏ`, `γ ∈ C` non-zero. -/
def Good (x V0 Vi : L) (u : L) : Prop :=
  ∃ (γ : C) (i j k : ℤ), γ ≠ 0 ∧ u = algebraMap C L γ * x ^ i * V0 ^ j * Vi ^ k

section Group

variable {x V0 Vi : L} (hx : x ≠ 0) (hV0 : V0 ≠ 0) (hVi : Vi ≠ 0)
include hx hV0 hVi

lemma Good.mul {u v : L} (hu : Good (C := C) x V0 Vi u) (hv : Good (C := C) x V0 Vi v) :
    Good (C := C) x V0 Vi (u * v) := by
  obtain ⟨γ, i, j, k, hγ, rfl⟩ := hu
  obtain ⟨γ', i', j', k', hγ', rfl⟩ := hv
  refine ⟨γ * γ', i + i', j + j', k + k', mul_ne_zero hγ hγ', ?_⟩
  rw [zpow_add₀ hx, zpow_add₀ hV0, zpow_add₀ hVi, map_mul]
  ring

lemma Good.inv {u : L} (hu : Good (C := C) x V0 Vi u) : Good (C := C) x V0 Vi u⁻¹ := by
  obtain ⟨γ, i, j, k, hγ, rfl⟩ := hu
  refine ⟨γ⁻¹, -i, -j, -k, inv_ne_zero hγ, ?_⟩
  rw [zpow_neg, zpow_neg, zpow_neg, map_inv₀, mul_inv, mul_inv, mul_inv]

omit hx hV0 hVi in
lemma good_const (γ : C) (hγ : γ ≠ 0) : Good (C := C) x V0 Vi (algebraMap C L γ) :=
  ⟨γ, 0, 0, 0, hγ, by simp⟩

omit hx hV0 hVi in
lemma good_x : Good (C := C) x V0 Vi x := ⟨1, 1, 0, 0, one_ne_zero, by simp⟩

omit hx hV0 hVi in
lemma good_V0 : Good (C := C) x V0 Vi V0 := ⟨1, 0, 1, 0, one_ne_zero, by simp⟩

omit hx hV0 hVi in
lemma good_Vi : Good (C := C) x V0 Vi Vi := ⟨1, 0, 0, 1, one_ne_zero, by simp⟩

end Group

section Pell

variable (a b c s β : C) (hs : s * s = a) (hβ : β * β = c) (hs0 : s ≠ 0) (hβ0 : β ≠ 0)
  (h2 : (2 : C) ≠ 0)

/-- `A = a X² + b X + c`. -/
noncomputable def polA : C[X] := Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c

/-- `p₀ = s X + b/(2s)`. -/
noncomputable def polP (b s : C) : C[X] := Polynomial.C s * X + Polynomial.C (b / (2 * s))

/-- `ℓ = β + (b/(2β)) X`. -/
noncomputable def polL (b β : C) : C[X] := Polynomial.C β + Polynomial.C (b / (2 * β)) * X

include hs hs0 h2 in
lemma polP_sq : polP b s * polP b s - polA a b c =
    Polynomial.C (b ^ 2 / (4 * a) - c) := by
  have h4 : (4 : C) ≠ 0 := by
    have : (4 : C) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have e1 : s * (b / (2 * s)) + b / (2 * s) * s = b := by field_simp; ring
  have e2 : b / (2 * s) * (b / (2 * s)) - c = b ^ 2 / (4 * a) - c := by
    rw [← hs]; field_simp; ring
  rw [polP, polA, ← e2, ← hs]
  conv_lhs => rw [show Polynomial.C b = Polynomial.C (s * (b / (2 * s)) + b / (2 * s) * s) by rw [e1]]
  simp only [map_mul, map_add, map_sub]
  ring

include hβ hβ0 h2 in
lemma polL_sq : polL b β * polL b β - polA a b c =
    Polynomial.C (b ^ 2 / (4 * c) - a) * X ^ 2 := by
  have h4 : (4 : C) ≠ 0 := by
    have : (4 : C) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have e1 : β * (b / (2 * β)) + b / (2 * β) * β = b := by field_simp; ring
  have e2 : b / (2 * β) * (b / (2 * β)) - a = b ^ 2 / (4 * c) - a := by
    rw [← hβ]; field_simp; ring
  rw [polL, polA, ← e2, ← hβ]
  conv_lhs => rw [show Polynomial.C b = Polynomial.C (β * (b / (2 * β)) + b / (2 * β) * β) by rw [e1]]
  simp only [map_mul, map_add, map_sub]
  ring

include hs0 in
lemma natDegree_polP : (polP b s).natDegree = 1 := by
  rw [polP]; exact natDegree_linear hs0

include hs0 in
lemma leadingCoeff_polP : (polP b s).leadingCoeff = s := by
  rw [polP]; exact leadingCoeff_linear hs0

include hs hs0 in
lemma natDegree_polA : (polA a b c).natDegree = 2 := by
  rw [polA]; exact natDegree_quadratic (by rw [← hs]; exact mul_ne_zero hs0 hs0)

include hs hs0 in
lemma leadingCoeff_polA : (polA a b c).leadingCoeff = a := by
  rw [polA]; exact leadingCoeff_quadratic (by rw [← hs]; exact mul_ne_zero hs0 hs0)

variable (x y : L) (hy : y ^ 2 = aeval x (polA a b c)) (hx : x ≠ 0)
  (hκi : b ^ 2 / (4 * a) - c ≠ 0) (hκ0 : b ^ 2 / (4 * c) - a ≠ 0)

include hs hs0 h2 hy hκi in
lemma Vi_mul : (y + aeval x (polP b s)) * (aeval x (polP b s) - y) =
    algebraMap C L (b ^ 2 / (4 * a) - c) := by
  have h := congrArg (aeval x) (polP_sq a b c s hs hs0 h2)
  rw [map_sub, map_mul, aeval_C] at h
  linear_combination h - hy

include hs hs0 h2 hy hκi in
lemma Vi_ne : y + aeval x (polP b s) ≠ 0 := fun h0 ↦ by
  have h := Vi_mul a b c s hs hs0 h2 x y hy hκi
  rw [h0, zero_mul] at h
  exact hκi ((map_eq_zero _).mp h.symm)

include hβ hβ0 h2 hy in
lemma V0_mul : (y - aeval x (polL b β)) * (y + aeval x (polL b β)) =
    -(algebraMap C L (b ^ 2 / (4 * c) - a) * x ^ 2) := by
  have h := congrArg (aeval x) (polL_sq a b c β hβ hβ0 h2)
  rw [map_sub, map_mul, map_mul, aeval_C, map_pow, aeval_X] at h
  linear_combination -h + hy

include hβ hβ0 h2 hy hx hκ0 in
lemma V0_ne : y - aeval x (polL b β) ≠ 0 := fun h0 ↦ by
  have h := V0_mul a b c β hβ hβ0 h2 x y hy
  rw [h0, zero_mul] at h
  have h1 : algebraMap C L (b ^ 2 / (4 * c) - a) * x ^ 2 = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h3 | h3
  · exact hκ0 ((map_eq_zero _).mp h3)
  · exact hx (pow_eq_zero_iff two_ne_zero |>.mp h3)

/-- The group of the conic. -/
abbrev G (b s β : C) (x y : L) (u : L) : Prop :=
  Good (C := C) x (y - aeval x (polL b β)) (y + aeval x (polP b s)) u

include hs hs0 h2 hy hx hκi in
/-- `s x + b/(2s) − τ y` is in the group, `τ = ±1` (any `V₀ ≠ 0`). -/
lemma good_P_sub (V0 : L) (hV0 : V0 ≠ 0) (τ : C) (hτ : τ = 1 ∨ τ = -1) :
    Good (C := C) x V0 (y + aeval x (polP b s)) (aeval x (polP b s) - algebraMap C L τ * y) := by
  have hVi := Vi_ne a b c s hs hs0 h2 x y hy hκi
  rcases hτ with rfl | rfl
  · have h := Vi_mul a b c s hs hs0 h2 x y hy hκi
    have e : aeval x (polP b s) - algebraMap C L 1 * y =
        algebraMap C L (b ^ 2 / (4 * a) - c) * (y + aeval x (polP b s))⁻¹ := by
      rw [map_one, one_mul, ← h]; field_simp
    rw [e]
    exact (good_const _ hκi).mul hx hV0 hVi (good_Vi.inv hx hV0 hVi)
  · have e : aeval x (polP b s) - algebraMap C L (-1) * y = y + aeval x (polP b s) := by
      rw [map_neg, map_one]; ring
    rw [e]; exact good_Vi

include hβ hβ0 h2 hy hx hκ0 in
/-- `y + τ ℓ` is in the group, `τ = ±1` (any `V∞ ≠ 0`). -/
lemma good_y_add (Vi : L) (hVi : Vi ≠ 0) (τ : C) (hτ : τ = 1 ∨ τ = -1) :
    Good (C := C) x (y - aeval x (polL b β)) Vi (y + algebraMap C L τ * aeval x (polL b β)) := by
  have hV0 := V0_ne a b c β hβ hβ0 h2 x y hy hx hκ0
  rcases hτ with rfl | rfl
  · have h := V0_mul a b c β hβ hβ0 h2 x y hy
    have e : y + algebraMap C L 1 * aeval x (polL b β) =
        algebraMap C L (-(b ^ 2 / (4 * c) - a)) * (x * x) * (y - aeval x (polL b β))⁻¹ := by
      rw [map_one, one_mul, map_neg, eq_mul_inv_iff_mul_eq₀ hV0]
      linear_combination h
    rw [e]
    exact ((good_const _ (neg_ne_zero.mpr hκ0)).mul hx hV0 hVi
      (good_x.mul hx hV0 hVi good_x)).mul hx hV0 hVi (good_V0.inv hx hV0 hVi)
  · have e : y + algebraMap C L (-1) * aeval x (polL b β) = y - aeval x (polL b β) := by
      rw [map_neg, map_one]; ring
    rw [e]; exact good_V0

include hs hs0 h2 hy hx hκi in
/-- **A Pell unit is in the group** of `x`, `V∞` (and any `V₀ ≠ 0`): `p² − A q² = κ ≠ 0`. -/
theorem good_of_unit (V0 : L) (hV0 : V0 ≠ 0) : ∀ (d : ℕ) (p q : C[X]) (κ : C),
    p.natDegree ≤ d → κ ≠ 0 → p * p - polA a b c * (q * q) = Polynomial.C κ →
    Good (C := C) x V0 (y + aeval x (polP b s)) (aeval x p + aeval x q * y) := by
  have hVi := Vi_ne a b c s hs hs0 h2 x y hy hκi
  have ha0 : a ≠ 0 := by rw [← hs]; exact mul_ne_zero hs0 hs0
  have hA2 := natDegree_polA a b c s hs hs0
  have hAl := leadingCoeff_polA a b c s hs hs0
  have hP1 := natDegree_polP b s hs0
  have hPl := leadingCoeff_polP b s hs0
  have hA0 : polA a b c ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hA2; omega
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p q κ hd hκ hpell
  by_cases hq : q = 0
  · subst hq
    rw [mul_zero, mul_zero, sub_zero] at hpell
    have hdeg : p.natDegree = 0 := by
      have := congrArg natDegree hpell
      rw [natDegree_C] at this
      by_cases hp : p = 0
      · rw [hp]; rfl
      · rw [natDegree_mul hp hp] at this; omega
    obtain ⟨γ, rfl⟩ := natDegree_eq_zero.mp hdeg
    have hγ : γ ≠ 0 := fun h0 ↦ hκ (by
      rw [h0, map_zero, zero_mul] at hpell
      exact (Polynomial.C_eq_zero.mp hpell.symm))
    rw [map_zero, zero_mul, add_zero, aeval_C]
    exact good_const γ hγ
  · have hqq : q * q ≠ 0 := mul_ne_zero hq hq
    have hAqq : (polA a b c * (q * q)).natDegree = 2 + (q.natDegree + q.natDegree) := by
      rw [natDegree_mul hA0 hqq, natDegree_mul hq hq, hA2]
    have hpp : p * p = polA a b c * (q * q) + Polynomial.C κ := by linear_combination hpell
    have hp0 : p ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hpp
      have := congrArg natDegree hpp
      rw [natDegree_zero, natDegree_add_C, hAqq] at this
      omega
    have hdp : p.natDegree = q.natDegree + 1 := by
      have := congrArg natDegree hpp
      rw [natDegree_mul hp0 hp0, natDegree_add_C, hAqq] at this
      omega
    have hlc : p.leadingCoeff * p.leadingCoeff = a * (q.leadingCoeff * q.leadingCoeff) := by
      have h1 := congrArg (fun f ↦ f.coeff (p.natDegree + p.natDegree)) hpp
      simp only [coeff_add] at h1
      rw [coeff_mul_degree_add_degree, coeff_C, if_neg (by omega), add_zero,
        show p.natDegree + p.natDegree = (polA a b c).natDegree + (q * q).natDegree by
          rw [natDegree_mul hq hq, hA2]; omega,
        coeff_mul_degree_add_degree, hAl, leadingCoeff_mul] at h1
      exact h1
    have hfac : (p.leadingCoeff - s * q.leadingCoeff) * (p.leadingCoeff + s * q.leadingCoeff) = 0 := by
      rw [← hs] at hlc; linear_combination hlc
    have hplc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    -- the step with the sign `τ`
    have step : ∀ τ : C, (τ = 1 ∨ τ = -1) → p.leadingCoeff = τ * s * q.leadingCoeff →
        Good (C := C) x V0 (y + aeval x (polP b s)) (aeval x p + aeval x q * y) := by
      intro τ hτ hl
      have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> ring
      set p1 := p * polP b s - Polynomial.C τ * (q * polA a b c) with hp1
      set q1 := q * polP b s - Polynomial.C τ * p with hq1
      set p2 := p * polP b s + Polynomial.C τ * (q * polA a b c) with hp2
      have hCτ : (Polynomial.C τ : C[X]) * Polynomial.C τ = 1 := by
        rw [← map_mul, hττ, map_one]
      have hnorm : p1 * p1 - polA a b c * (q1 * q1) =
          Polynomial.C (κ * (b ^ 2 / (4 * a) - c)) := by
        have hP := polP_sq a b c s hs hs0 h2
        rw [map_mul, ← hpell, ← hP, hp1, hq1]
        linear_combination (q ^ 2 * polA a b c ^ 2 - polA a b c * p ^ 2) * hCτ
      have hprod : p1 * p2 = Polynomial.C κ * (polP b s * polP b s) +
          Polynomial.C (b ^ 2 / (4 * a) - c) * (polA a b c * (q * q)) := by
        have hP := polP_sq a b c s hs hs0 h2
        rw [← hP, ← hpell, hp1, hp2]
        linear_combination (-(q ^ 2 * polA a b c ^ 2)) * hCτ
      have hdprod : (p1 * p2).natDegree ≤ p.natDegree + p.natDegree := by
        rw [hprod]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
          rw [hP1]; omega
        · refine (natDegree_C_mul_le _ _).trans ?_
          rw [hAqq]; omega
      have hc2 : p2.coeff (p.natDegree + 1) = 2 * s * p.leadingCoeff := by
        rw [hp2, coeff_add, coeff_C_mul]
        conv_lhs => rw [show p.natDegree + 1 = p.natDegree + (polP b s).natDegree by rw [hP1]]
        rw [coeff_mul_degree_add_degree, hPl]
        rw [show p.natDegree + (polP b s).natDegree = q.natDegree + (polA a b c).natDegree by
          rw [hP1, hA2, hdp]]
        rw [coeff_mul_degree_add_degree, hAl, ← hs]
        have : τ * (q.leadingCoeff * (s * s)) = τ * τ * (τ * s * q.leadingCoeff) * s := by
          rw [hττ]; ring
        rw [this, ← hl]; linear_combination (p.leadingCoeff * s) * hττ
      have hc2ne : p2.coeff (p.natDegree + 1) ≠ 0 := by
        rw [hc2]
        exact mul_ne_zero (mul_ne_zero h2 hs0) hplc
      have hp2d : p.natDegree + 1 ≤ p2.natDegree := le_natDegree_of_ne_zero hc2ne
      have hp2ne : p2 ≠ 0 := fun h0 ↦ hc2ne (by rw [h0, coeff_zero])
      have hp1d : p1.natDegree < p.natDegree := by
        by_cases hp10 : p1 = 0
        · rw [hp10, natDegree_zero, hdp]; omega
        · have := natDegree_mul hp10 hp2ne
          omega
      have hgood := ih p1.natDegree (by omega) p1 q1 _ le_rfl
        (mul_ne_zero hκ hκi) hnorm
      have hfact : aeval x p1 + aeval x q1 * y =
          (aeval x p + aeval x q * y) * (aeval x (polP b s) - algebraMap C L τ * y) := by
        rw [hp1, hq1]
        simp only [map_sub, map_mul, aeval_C]
        linear_combination (algebraMap C L τ * aeval x q) * hy
      have hPτ := good_P_sub a b c s hs hs0 h2 x y hy hx hκi V0 hV0 τ hτ
      have hne : aeval x (polP b s) - algebraMap C L τ * y ≠ 0 := by
        obtain ⟨γ, i, j, k, hγ, he⟩ := hPτ
        rw [he]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ) (zpow_ne_zero _ hx))
          (zpow_ne_zero _ hV0)) (zpow_ne_zero _ hVi)
      have : aeval x p + aeval x q * y =
          (aeval x p1 + aeval x q1 * y) * (aeval x (polP b s) - algebraMap C L τ * y)⁻¹ := by
        rw [hfact, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [this]
      exact hgood.mul hx hV0 hVi (hPτ.inv hx hV0 hVi)
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact step 1 (Or.inl rfl) (by linear_combination h1)
    · exact step (-1) (Or.inr rfl) (by linear_combination h1)

include hβ hβ0 h2 hy hx hκ0 in
/-- **Pell data with norm `κ X^{2n}` are in the group** of `x`, `V₀` and any `V∞ ≠ 0` whose
group contains the Pell units. -/
theorem good_of_pell_gen (Vi : L) (hVi : Vi ≠ 0)
    (hunit : ∀ (p q : C[X]) (κ : C), κ ≠ 0 →
      p * p - polA a b c * (q * q) = Polynomial.C κ →
      Good (C := C) x (y - aeval x (polL b β)) Vi (aeval x p + aeval x q * y)) :
    ∀ (n : ℕ) (p q : C[X]) (κ : C), κ ≠ 0 →
    p * p - polA a b c * (q * q) = Polynomial.C κ * X ^ (2 * n) →
    Good (C := C) x (y - aeval x (polL b β)) Vi (aeval x p + aeval x q * y) := by
  have hV0 := V0_ne a b c β hβ hβ0 h2 x y hy hx hκ0
  intro n
  induction n with
  | zero =>
    intro p q κ hκ hpell
    rw [mul_zero, pow_zero, mul_one] at hpell
    exact hunit p q κ hκ hpell
  | succ n ih =>
    intro p q κ hκ hpell
    have hX2 : (X : C[X]) ^ (2 * (n + 1)) = X ^ 2 * X ^ (2 * n) := by rw [← pow_add]; congr 1; ring
    by_cases hXq : (X : C[X]) ∣ q
    · obtain ⟨q', rfl⟩ := hXq
      have hXp : (X : C[X]) ∣ p := by
        have : (X : C[X]) ∣ p * p := by
          rw [show p * p = polA a b c * (X * q' * (X * q')) + Polynomial.C κ * X ^ (2 * (n + 1)) by
            linear_combination hpell, hX2]
          exact ⟨polA a b c * (q' * (X * q')) + Polynomial.C κ * (X * X ^ (2 * n)), by ring⟩
        rcases (Polynomial.prime_X).dvd_or_dvd this with h | h <;> exact h
      obtain ⟨p', rfl⟩ := hXp
      have hred : p' * p' - polA a b c * (q' * q') = Polynomial.C κ * X ^ (2 * n) := by
        have hX0 : (X : C[X]) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
        apply mul_left_cancel₀ hX0
        rw [hX2] at hpell
        linear_combination hpell
      have := ih p' q' κ hκ hred
      have e : aeval x (X * p') + aeval x (X * q') * y = x * (aeval x p' + aeval x q' * y) := by
        simp only [map_mul, aeval_X]; ring
      rw [e]
      exact good_x.mul hx hV0 hVi this
    · have hq0 : q.eval 0 ≠ 0 := fun h0 ↦ hXq (by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0)
      have hev := congrArg (Polynomial.eval 0) hpell
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, polA, eval_add] at hev
      rw [zero_pow (by omega), zero_pow (by omega)] at hev
      simp only [mul_zero, zero_add] at hev
      have hfac : (p.eval 0 - β * q.eval 0) * (p.eval 0 + β * q.eval 0) = 0 := by
        rw [← hβ] at hev; linear_combination hev
      have step : ∀ τ : C, (τ = 1 ∨ τ = -1) → p.eval 0 = -(τ * β * q.eval 0) →
          Good (C := C) x (y - aeval x (polL b β)) Vi (aeval x p + aeval x q * y) := by
        intro τ hτ hl
        have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> ring
        have hCτ : (Polynomial.C τ : C[X]) * Polynomial.C τ = 1 := by
          rw [← map_mul, hττ, map_one]
        set lt := Polynomial.C τ * polL b β with hlt
        have hL := polL_sq a b c β hβ hβ0 h2
        have hlt2 : lt * lt - polA a b c = Polynomial.C (b ^ 2 / (4 * c) - a) * X ^ 2 := by
          rw [← hL, hlt]; linear_combination (polL b β * polL b β) * hCτ
        have hdv : (X : C[X]) ^ 2 ∣ (p - q * lt) * (p + q * lt) := by
          refine ⟨Polynomial.C κ * X ^ (2 * n) - q * q * Polynomial.C (b ^ 2 / (4 * c) - a), ?_⟩
          rw [hX2] at hpell
          linear_combination hpell - (q * q) * hlt2
        have hnd : ¬ (X : C[X]) ∣ p - q * lt := by
          rw [X_dvd_iff, coeff_zero_eq_eval_zero]
          simp only [hlt, polL, eval_sub, eval_mul, eval_C, eval_add, eval_X, mul_zero, add_zero]
          rw [hl]
          intro h0
          have : (2 : C) * (τ * (β * q.eval 0)) = 0 := by linear_combination -h0
          rcases mul_eq_zero.mp this with h | h
          · exact h2 h
          · rcases mul_eq_zero.mp h with h | h
            · rw [h, zero_mul] at hττ; exact zero_ne_one hττ
            · exact (mul_ne_zero hβ0 hq0) h
        obtain ⟨q1, hq1⟩ := (Polynomial.prime_X).pow_dvd_of_dvd_mul_left 2 hnd hdv
        set p1 := lt * q1 - Polynomial.C (b ^ 2 / (4 * c) - a) * q with hp1
        have hp1e : p * lt + q * polA a b c = X ^ 2 * p1 := by
          rw [hp1]; linear_combination lt * hq1 - q * hlt2
        have hnorm : p1 * p1 - polA a b c * (q1 * q1) =
            Polynomial.C (κ * (b ^ 2 / (4 * c) - a)) * X ^ (2 * n) := by
          have hX0 : (X : C[X]) ^ 2 * X ^ 2 ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 X_ne_zero) (pow_ne_zero 2 X_ne_zero)
          apply mul_left_cancel₀ hX0
          rw [hX2] at hpell
          rw [map_mul]
          linear_combination (-(p * lt + q * polA a b c + X ^ 2 * p1)) * hp1e +
            polA a b c * (p + q * lt + X ^ 2 * q1) * hq1 + (lt * lt - polA a b c) * hpell +
            (Polynomial.C κ * (X ^ 2 * X ^ (2 * n))) * hlt2
        have hgood := ih p1 q1 _ (mul_ne_zero hκ hκ0) hnorm
        have hfact : (aeval x p + aeval x q * y) * (y + algebraMap C L τ * aeval x (polL b β)) =
            x * x * (aeval x p1 + aeval x q1 * y) := by
          have e1 := congrArg (aeval x) hp1e
          have e2 := congrArg (aeval x) hq1
          simp only [hlt, map_add, map_mul, map_pow, aeval_X, aeval_C] at e1 e2
          linear_combination e1 + y * e2 + (aeval x q) * hy
        have hYτ := good_y_add a b c β hβ hβ0 h2 x y hy hx hκ0 Vi hVi τ hτ
        have hne : y + algebraMap C L τ * aeval x (polL b β) ≠ 0 := by
          obtain ⟨γ, i, j, k, hγ, he⟩ := hYτ
          rw [he]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ)
            (zpow_ne_zero _ hx)) (zpow_ne_zero _ hV0)) (zpow_ne_zero _ hVi)
        have : aeval x p + aeval x q * y = x * x * (aeval x p1 + aeval x q1 * y) *
            (y + algebraMap C L τ * aeval x (polL b β))⁻¹ := by
          rw [← hfact, mul_assoc, mul_inv_cancel₀ hne, mul_one]
        rw [this]
        exact ((good_x.mul hx hV0 hVi good_x).mul hx hV0 hVi hgood).mul hx hV0 hVi
          (hYτ.inv hx hV0 hVi)
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact step (-1) (Or.inr rfl) (by linear_combination h1)
      · exact step 1 (Or.inl rfl) (by linear_combination h1)

include hs hβ hs0 hβ0 h2 hy hx hκi hκ0 in
/-- **Pell data with norm `κ X^{2n}` are in the group of `x`, `V₀`, `V∞`.** -/
theorem good_of_pell (n : ℕ) (p q : C[X]) (κ : C) (hκ : κ ≠ 0)
    (hpell : p * p - polA a b c * (q * q) = Polynomial.C κ * X ^ (2 * n)) :
    G b s β x y (aeval x p + aeval x q * y) :=
  good_of_pell_gen a b c β hβ hβ0 h2 x y hy hx hκ0 _ (Vi_ne a b c s hs hs0 h2 x y hy hκi)
    (fun p q κ hκ h ↦ good_of_unit a b c s hs hs0 h2 x y hy hx hκi _
      (V0_ne a b c β hβ hβ0 h2 x y hy hx hκ0) _ p q κ le_rfl hκ h) n p q κ hκ hpell

end Pell

/-- **No Pell unit when the leading coefficient is not a square**: `p² − A q² = κ` forces
`q = 0`. -/
theorem unit_trivial (a b c : C) (ha : a ≠ 0) (hns : ∀ s : C, s * s ≠ a) (p q : C[X]) (κ : C)
    (hpell : p * p - polA a b c * (q * q) = Polynomial.C κ) : q = 0 := by
  by_contra hq
  have hA2 : (polA a b c).natDegree = 2 := by rw [polA]; exact natDegree_quadratic ha
  have hAl : (polA a b c).leadingCoeff = a := by rw [polA]; exact leadingCoeff_quadratic ha
  have hA0 : polA a b c ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hA2; omega
  have hqq : q * q ≠ 0 := mul_ne_zero hq hq
  have hAqq : (polA a b c * (q * q)).natDegree = 2 + (q.natDegree + q.natDegree) := by
    rw [natDegree_mul hA0 hqq, natDegree_mul hq hq, hA2]
  have hpp : p * p = polA a b c * (q * q) + Polynomial.C κ := by linear_combination hpell
  have hp0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hpp
    have := congrArg natDegree hpp
    rw [natDegree_zero, natDegree_add_C, hAqq] at this
    omega
  have hdp : p.natDegree = q.natDegree + 1 := by
    have := congrArg natDegree hpp
    rw [natDegree_mul hp0 hp0, natDegree_add_C, hAqq] at this
    omega
  have hlc : p.leadingCoeff * p.leadingCoeff = a * (q.leadingCoeff * q.leadingCoeff) := by
    have h1 := congrArg (fun f ↦ f.coeff (p.natDegree + p.natDegree)) hpp
    simp only [coeff_add] at h1
    rw [coeff_mul_degree_add_degree, coeff_C, if_neg (by omega), add_zero,
      show p.natDegree + p.natDegree = (polA a b c).natDegree + (q * q).natDegree by
        rw [natDegree_mul hq hq, hA2]; omega,
      coeff_mul_degree_add_degree, hAl, leadingCoeff_mul] at h1
    exact h1
  have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  apply hns (p.leadingCoeff / q.leadingCoeff)
  field_simp
  linear_combination hlc

end PellConic
