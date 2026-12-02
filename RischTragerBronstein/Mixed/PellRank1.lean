import Mathlib

/-!
# The Pell units of `y² = A(x)` have rank at most one

`A ∈ C[X]` of positive degree over a field of characteristic `≠ 2`. A *unit* is a pair
`(p, q)` of polynomials with `p² − A q² = κ`, `κ ∈ C` non-zero: the function `p(x) + q(x) y` on
`y² = A(x)`. The units form a group under `pmul` (the product in `C[X][√A]`) up to the
constants.

For a unit with `q ≠ 0`: `2 deg p = deg A + 2 deg q` and `lc p² = lc A · lc q²` (`unit_deg`), so
`lc p = ± s₀ lc q` for a fixed square root `s₀` of `lc A`: the *signed degree* `± deg p`
(`SD`), minus the order of the function at one of the two places at infinity. It is additive
(`sd_mul`), by polynomial arithmetic only: for two units of the same sign the leading terms of
`p₁ p₂ + A q₁ q₂` add (`same_sign`); for opposite signs, `z = u v` satisfies `z v̄ = κᵥ u` and
`z̄ u = κᵤ v̄`, products of units of the same sign, whichever the sign of `z` (`opp_sign`). A unit
of signed degree `0` is a constant (`sd_zero`).

**`unit_rank_one`**: given a unit `U` with `q ≠ 0`, every unit `V` satisfies
`Vⁿ = c Uᵏ` with `n > 0`, `c ∈ C` non-zero: `n = deg p_U`, `k` the signed degree of `V`.
-/

open Polynomial

namespace PellRank

variable {C : Type*} [Field C]

/-- The product in `C[X][√A]`. -/
noncomputable def pmul (A : C[X]) (u v : C[X] × C[X]) : C[X] × C[X] :=
  (u.1 * v.1 + A * (u.2 * v.2), u.1 * v.2 + v.1 * u.2)

/-- The conjugate. -/
noncomputable def conj (u : C[X] × C[X]) : C[X] × C[X] := (u.1, -u.2)

/-- The norm `p² − A q²`. -/
noncomputable def nrm (A : C[X]) (u : C[X] × C[X]) : C[X] := u.1 * u.1 - A * (u.2 * u.2)

variable {A : C[X]} {u v : C[X] × C[X]}

lemma nrm_pmul : nrm A (pmul A u v) = nrm A u * nrm A v := by
  simp only [nrm, pmul]; ring

lemma nrm_conj : nrm A (conj u) = nrm A u := by
  simp only [nrm, conj]; ring

lemma pmul_comm : pmul A u v = pmul A v u := by
  simp only [pmul]
  exact Prod.ext (by ring) (by ring)

/-- A unit: the norm is a non-zero constant. -/
def IsU (A : C[X]) (u : C[X] × C[X]) : Prop := ∃ κ : C, κ ≠ 0 ∧ nrm A u = Polynomial.C κ

lemma IsU.mul (hu : IsU A u) (hv : IsU A v) : IsU A (pmul A u v) := by
  obtain ⟨κ, hκ, h1⟩ := hu
  obtain ⟨κ', hκ', h2⟩ := hv
  exact ⟨κ * κ', mul_ne_zero hκ hκ', by rw [nrm_pmul, h1, h2, map_mul]⟩

lemma IsU.conj (hu : IsU A u) : IsU A (conj u) := by
  obtain ⟨κ, hκ, h⟩ := hu
  exact ⟨κ, hκ, by rw [nrm_conj, h]⟩

/-- A unit with `q = 0` is a non-zero constant. -/
lemma const_of_unit (hu : IsU A u) (hq : u.2 = 0) : ∃ c : C, c ≠ 0 ∧ u.1 = Polynomial.C c := by
  obtain ⟨κ, hκ, h⟩ := hu
  simp only [nrm, hq, mul_zero, sub_zero] at h
  have hdeg : u.1.natDegree = 0 := by
    have := congrArg natDegree h
    rw [natDegree_C] at this
    by_cases hp : u.1 = 0
    · rw [hp]; rfl
    · rw [natDegree_mul hp hp] at this; omega
  obtain ⟨γ, hγ⟩ := natDegree_eq_zero.mp hdeg
  refine ⟨γ, fun h0 ↦ hκ ?_, hγ.symm⟩
  rw [← hγ, h0, map_zero, zero_mul] at h
  exact (Polynomial.C_eq_zero.mp h.symm)

/-- **The degree and the leading coefficient of a unit** with `q ≠ 0`. -/
lemma unit_deg (hA : 0 < A.natDegree) (hu : IsU A u) (hq : u.2 ≠ 0) :
    u.1 ≠ 0 ∧ u.1.natDegree + u.1.natDegree = A.natDegree + (u.2.natDegree + u.2.natDegree) ∧
      u.1.leadingCoeff * u.1.leadingCoeff =
        A.leadingCoeff * (u.2.leadingCoeff * u.2.leadingCoeff) := by
  obtain ⟨κ, hκ, h⟩ := hu
  have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hA; exact lt_irrefl 0 hA
  have hqq : u.2 * u.2 ≠ 0 := mul_ne_zero hq hq
  have hAqq : (A * (u.2 * u.2)).natDegree = A.natDegree + (u.2.natDegree + u.2.natDegree) := by
    rw [natDegree_mul hA0 hqq, natDegree_mul hq hq]
  have hpp : u.1 * u.1 = A * (u.2 * u.2) + Polynomial.C κ := by
    simp only [nrm] at h; linear_combination h
  have hp0 : u.1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hpp
    have := congrArg natDegree hpp
    rw [natDegree_zero, natDegree_add_C, hAqq] at this
    omega
  have hd : u.1.natDegree + u.1.natDegree = A.natDegree + (u.2.natDegree + u.2.natDegree) := by
    have := congrArg natDegree hpp
    rw [natDegree_mul hp0 hp0, natDegree_add_C, hAqq] at this
    exact this
  refine ⟨hp0, hd, ?_⟩
  have hc := congrArg (fun f ↦ f.coeff (u.1.natDegree + u.1.natDegree)) hpp
  simp only [coeff_add] at hc
  rw [coeff_mul_degree_add_degree, hd, ← hAqq, coeff_natDegree, leadingCoeff_mul,
    leadingCoeff_mul, coeff_C, if_neg (by rw [hAqq]; omega), add_zero] at hc
  exact hc

/-- **Two units of the same sign**: the degrees add and the sign is kept. -/
lemma same_sign (hA : 0 < A.natDegree) (h2 : (2 : C) ≠ 0) (s : C)
    (hs : s * s = A.leadingCoeff) (hu : IsU A u) (hv : IsU A v) (hqu : u.2 ≠ 0)
    (hqv : v.2 ≠ 0) (hsu : u.1.leadingCoeff = s * u.2.leadingCoeff)
    (hsv : v.1.leadingCoeff = s * v.2.leadingCoeff) :
    (pmul A u v).2 ≠ 0 ∧ (pmul A u v).1.leadingCoeff = s * (pmul A u v).2.leadingCoeff ∧
      (pmul A u v).1.natDegree = u.1.natDegree + v.1.natDegree := by
  obtain ⟨hpu, hdu, -⟩ := unit_deg hA hu hqu
  obtain ⟨hpv, hdv, -⟩ := unit_deg hA hv hqv
  have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hA; exact lt_irrefl 0 hA
  have hs0 : s ≠ 0 := fun h0 ↦ (leadingCoeff_ne_zero.mpr hA0) (by rw [← hs, h0, mul_zero])
  have hlu : u.2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqu
  have hlv : v.2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqv
  have hquv : (u.2 * v.2).natDegree = u.2.natDegree + v.2.natDegree := natDegree_mul hqu hqv
  -- the first component
  have h1le : (pmul A u v).1.natDegree ≤ u.1.natDegree + v.1.natDegree := by
    simp only [pmul]
    refine (natDegree_add_le _ _).trans (max_le natDegree_mul_le ?_)
    refine natDegree_mul_le.trans ?_
    rw [hquv]; omega
  have h1c : (pmul A u v).1.coeff (u.1.natDegree + v.1.natDegree) =
      2 * s * s * (u.2.leadingCoeff * v.2.leadingCoeff) := by
    simp only [pmul, coeff_add]
    rw [coeff_mul_degree_add_degree]
    have e : u.1.natDegree + v.1.natDegree = A.natDegree + (u.2 * v.2).natDegree := by
      rw [hquv]; omega
    rw [e, coeff_mul_degree_add_degree, leadingCoeff_mul, hsu, hsv, ← hs]
    ring
  have h1ne : (pmul A u v).1.coeff (u.1.natDegree + v.1.natDegree) ≠ 0 := by
    rw [h1c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hs0) hs0) (mul_ne_zero hlu hlv)
  have h1d := natDegree_eq_of_le_of_coeff_ne_zero h1le h1ne
  -- the second component
  have h2le : (pmul A u v).2.natDegree ≤ u.1.natDegree + v.2.natDegree := by
    simp only [pmul]
    refine (natDegree_add_le _ _).trans (max_le natDegree_mul_le ?_)
    refine natDegree_mul_le.trans ?_
    omega
  have h2c : (pmul A u v).2.coeff (u.1.natDegree + v.2.natDegree) =
      2 * s * (u.2.leadingCoeff * v.2.leadingCoeff) := by
    simp only [pmul, coeff_add]
    rw [coeff_mul_degree_add_degree]
    have e : u.1.natDegree + v.2.natDegree = v.1.natDegree + u.2.natDegree := by omega
    rw [e, coeff_mul_degree_add_degree, hsu, hsv]
    ring
  have h2ne : (pmul A u v).2.coeff (u.1.natDegree + v.2.natDegree) ≠ 0 := by
    rw [h2c]
    exact mul_ne_zero (mul_ne_zero h2 hs0) (mul_ne_zero hlu hlv)
  have h2d := natDegree_eq_of_le_of_coeff_ne_zero h2le h2ne
  refine ⟨fun h0 ↦ h2ne (by rw [h0, coeff_zero]), ?_, h1d⟩
  have e1 : (pmul A u v).1.leadingCoeff =
      (pmul A u v).1.coeff (u.1.natDegree + v.1.natDegree) := by rw [← h1d]; rfl
  have e2 : (pmul A u v).2.leadingCoeff =
      (pmul A u v).2.coeff (u.1.natDegree + v.2.natDegree) := by rw [← h2d]; rfl
  rw [e1, e2, h1c, h2c]
  ring

/-- **Two units of opposite signs**: the product is a constant and the degrees are equal, or
the degree of the product is the difference, with the sign of the greater. -/
lemma opp_sign (hA : 0 < A.natDegree) (h2 : (2 : C) ≠ 0) (s : C)
    (hs : s * s = A.leadingCoeff) (hu : IsU A u) (hv : IsU A v) (hqu : u.2 ≠ 0)
    (hqv : v.2 ≠ 0) (hsu : u.1.leadingCoeff = s * u.2.leadingCoeff)
    (hsv : v.1.leadingCoeff = -s * v.2.leadingCoeff) :
    ((pmul A u v).2 = 0 ∧ u.1.natDegree = v.1.natDegree) ∨
    ((pmul A u v).2 ≠ 0 ∧ (pmul A u v).1.leadingCoeff = s * (pmul A u v).2.leadingCoeff ∧
      (pmul A u v).1.natDegree + v.1.natDegree = u.1.natDegree) ∨
    ((pmul A u v).2 ≠ 0 ∧ (pmul A u v).1.leadingCoeff = -s * (pmul A u v).2.leadingCoeff ∧
      (pmul A u v).1.natDegree + u.1.natDegree = v.1.natDegree) := by
  have hz : IsU A (pmul A u v) := hu.mul hv
  obtain ⟨κu, hκu, hnu⟩ := hu
  obtain ⟨κv, hκv, hnv⟩ := hv
  have hu' : IsU A u := ⟨κu, hκu, hnu⟩
  have hv' : IsU A v := ⟨κv, hκv, hnv⟩
  simp only [nrm] at hnu hnv
  have id1 : pmul A (pmul A u v) (conj v) = (Polynomial.C κv * u.1, Polynomial.C κv * u.2) := by
    simp only [pmul, conj]
    exact Prod.ext (by linear_combination u.1 * hnv) (by linear_combination u.2 * hnv)
  have id2 : pmul A (conj (pmul A u v)) u =
      (Polynomial.C κu * v.1, -(Polynomial.C κu * v.2)) := by
    simp only [pmul, conj]
    exact Prod.ext (by linear_combination v.1 * hnu) (by linear_combination (-v.2) * hnu)
  have hcv2 : (conj v).2 ≠ 0 := by simp only [conj]; exact neg_ne_zero.mpr hqv
  have hcvs : (conj v).1.leadingCoeff = s * (conj v).2.leadingCoeff := by
    simp only [conj, leadingCoeff_neg]; rw [hsv]; ring
  by_cases hz2 : (pmul A u v).2 = 0
  · left
    refine ⟨hz2, ?_⟩
    obtain ⟨c, hc, hz1⟩ := const_of_unit hz hz2
    have h1 := congrArg Prod.fst id1
    simp only [pmul] at h1 hz1 hz2
    simp only [pmul, conj] at h1
    rw [hz1, hz2] at h1
    have h1' : Polynomial.C c * v.1 = Polynomial.C κv * u.1 := by
      linear_combination h1
    have := congrArg natDegree h1'
    rw [natDegree_C_mul hc, natDegree_C_mul hκv] at this
    exact this.symm
  · right
    obtain ⟨-, -, hlz⟩ := unit_deg hA hz hz2
    rw [← hs] at hlz
    have hlz' : (pmul A u v).1.leadingCoeff * (pmul A u v).1.leadingCoeff =
        (s * (pmul A u v).2.leadingCoeff) * (s * (pmul A u v).2.leadingCoeff) := by
      rw [hlz]; ring
    rcases mul_self_eq_mul_self_iff.mp hlz' with hp | hm
    · left
      refine ⟨hz2, hp, ?_⟩
      obtain ⟨-, -, hd⟩ := same_sign hA h2 s hs hz hv'.conj hz2 hcv2 hp hcvs
      rw [id1] at hd
      simp only [conj] at hd
      rw [natDegree_C_mul hκv] at hd
      exact hd.symm
    · right
      refine ⟨hz2, by rw [hm]; ring, ?_⟩
      have hcz2 : (conj (pmul A u v)).2 ≠ 0 := by simp only [conj]; exact neg_ne_zero.mpr hz2
      have hczs : (conj (pmul A u v)).1.leadingCoeff =
          s * (conj (pmul A u v)).2.leadingCoeff := by
        simp only [conj, leadingCoeff_neg]; rw [hm]; ring
      obtain ⟨-, -, hd⟩ := same_sign hA h2 s hs hz.conj hu' hcz2 hqu hczs hsu
      rw [id2] at hd
      simp only [conj] at hd
      rw [natDegree_C_mul hκu] at hd
      exact hd.symm

/-- **The signed degree** of a unit, for the square root `s₀` of the leading coefficient of
`A`: `0` for a constant, `ε deg p` when `lc p = ε s₀ lc q`. -/
def SD (A : C[X]) (s₀ : C) (u : C[X] × C[X]) (d : ℤ) : Prop :=
  IsU A u ∧ ((u.2 = 0 ∧ d = 0) ∨
    (u.2 ≠ 0 ∧ u.1.leadingCoeff = s₀ * u.2.leadingCoeff ∧ d = (u.1.natDegree : ℤ)) ∨
    (u.2 ≠ 0 ∧ u.1.leadingCoeff = -s₀ * u.2.leadingCoeff ∧ d = -(u.1.natDegree : ℤ)))

section Signed

variable (hA : 0 < A.natDegree) (h2 : (2 : C) ≠ 0) (s₀ : C) (hs : s₀ * s₀ = A.leadingCoeff)
include hA h2 hs

omit h2 in
lemma sd_exists (hu : IsU A u) : ∃ d, SD A s₀ u d := by
  by_cases hq : u.2 = 0
  · exact ⟨0, hu, Or.inl ⟨hq, rfl⟩⟩
  · obtain ⟨-, -, hl⟩ := unit_deg hA hu hq
    rw [← hs] at hl
    have hl' : u.1.leadingCoeff * u.1.leadingCoeff =
        (s₀ * u.2.leadingCoeff) * (s₀ * u.2.leadingCoeff) := by rw [hl]; ring
    rcases mul_self_eq_mul_self_iff.mp hl' with hp | hm
    · exact ⟨_, hu, Or.inr (Or.inl ⟨hq, hp, rfl⟩)⟩
    · exact ⟨_, hu, Or.inr (Or.inr ⟨hq, by rw [hm]; ring, rfl⟩)⟩

omit hA h2 hs in
/-- A constant multiple has the same signed degree. -/
lemma sd_smul {d : ℤ} (h : SD A s₀ u d) (c : C) (hc : c ≠ 0) :
    SD A s₀ (Polynomial.C c * u.1, Polynomial.C c * u.2) d := by
  obtain ⟨⟨κ, hκ, hn⟩, hcases⟩ := h
  refine ⟨⟨c * c * κ, mul_ne_zero (mul_ne_zero hc hc) hκ, ?_⟩, ?_⟩
  · simp only [nrm] at hn ⊢
    rw [map_mul, map_mul, ← hn]; ring
  · have hCc : (Polynomial.C c : C[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hc
    rcases hcases with ⟨hq, hd⟩ | ⟨hq, hl, hd⟩ | ⟨hq, hl, hd⟩
    · exact Or.inl ⟨by rw [hq, mul_zero], hd⟩
    · refine Or.inr (Or.inl ⟨mul_ne_zero hCc hq, ?_, ?_⟩)
      · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hl]; ring
      · rw [natDegree_C_mul hc]; exact hd
    · refine Or.inr (Or.inr ⟨mul_ne_zero hCc hq, ?_, ?_⟩)
      · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hl]; ring
      · rw [natDegree_C_mul hc]; exact hd

omit hA h2 hs in
lemma pmul_const (c : C) : pmul A (Polynomial.C c, 0) v =
    (Polynomial.C c * v.1, Polynomial.C c * v.2) := by
  simp only [pmul]
  exact Prod.ext (by ring) (by ring)

omit h2 in
/-- A unit of signed degree `0` is a constant. -/
lemma sd_zero (h : SD A s₀ u 0) : ∃ c : C, c ≠ 0 ∧ u = (Polynomial.C c, 0) := by
  obtain ⟨hu, hcases⟩ := h
  have key : u.2 = 0 := by
    by_contra hq
    obtain ⟨-, hd, -⟩ := unit_deg hA hu hq
    rcases hcases with ⟨hq', -⟩ | ⟨-, -, hd0⟩ | ⟨-, -, hd0⟩
    · exact hq hq'
    · have : u.1.natDegree = 0 := by exact_mod_cast hd0.symm
      omega
    · have : u.1.natDegree = 0 := by
        have h' : (u.1.natDegree : ℤ) = 0 := by linarith
        exact_mod_cast h'
      omega
  obtain ⟨c, hc, h1⟩ := const_of_unit hu key
  exact ⟨c, hc, Prod.ext h1 key⟩

/-- **The signed degree is additive.** -/
lemma sd_mul {d e : ℤ} (hu : SD A s₀ u d) (hv : SD A s₀ v e) : SD A s₀ (pmul A u v) (d + e) := by
  have hsn : (-s₀) * (-s₀) = A.leadingCoeff := by rw [← hs]; ring
  obtain ⟨hU, hcu⟩ := hu
  obtain ⟨hV, hcv⟩ := hv
  have hZ : IsU A (pmul A u v) := hU.mul hV
  by_cases hqu : u.2 = 0
  · obtain ⟨c, hc, h1⟩ := const_of_unit hU hqu
    have hd0 : d = 0 := by
      rcases hcu with ⟨-, hd⟩ | ⟨hq, -⟩ | ⟨hq, -⟩
      · exact hd
      · exact absurd hqu hq
      · exact absurd hqu hq
    have hu' : u = (Polynomial.C c, 0) := Prod.ext h1 hqu
    rw [hu', pmul_const, hd0, zero_add]
    exact sd_smul s₀ ⟨hV, hcv⟩ c hc
  by_cases hqv : v.2 = 0
  · obtain ⟨c, hc, h1⟩ := const_of_unit hV hqv
    have he0 : e = 0 := by
      rcases hcv with ⟨-, hd⟩ | ⟨hq, -⟩ | ⟨hq, -⟩
      · exact hd
      · exact absurd hqv hq
      · exact absurd hqv hq
    have hv' : v = (Polynomial.C c, 0) := Prod.ext h1 hqv
    rw [pmul_comm, hv', pmul_const, he0, add_zero]
    exact sd_smul s₀ ⟨hU, hcu⟩ c hc
  rcases hcu with ⟨hq, -⟩ | ⟨-, hlu, hdu⟩ | ⟨-, hlu, hdu⟩
  · exact absurd hq hqu
  · rcases hcv with ⟨hq, -⟩ | ⟨-, hlv, hdv⟩ | ⟨-, hlv, hdv⟩
    · exact absurd hq hqv
    · -- (+, +)
      obtain ⟨hz2, hzl, hzd⟩ := same_sign hA h2 s₀ hs hU hV hqu hqv hlu hlv
      exact ⟨hZ, Or.inr (Or.inl ⟨hz2, hzl, by rw [hzd, hdu, hdv]; push_cast; ring⟩)⟩
    · -- (+, −)
      rcases opp_sign hA h2 s₀ hs hU hV hqu hqv hlu hlv with ⟨hz2, hn⟩ | ⟨hz2, hzl, hn⟩ |
          ⟨hz2, hzl, hn⟩
      · exact ⟨hZ, Or.inl ⟨hz2, by rw [hdu, hdv, hn]; ring⟩⟩
      · refine ⟨hZ, Or.inr (Or.inl ⟨hz2, hzl, ?_⟩)⟩
        rw [hdu, hdv, ← hn]; push_cast; ring
      · refine ⟨hZ, Or.inr (Or.inr ⟨hz2, hzl, ?_⟩)⟩
        rw [hdu, hdv, ← hn]; push_cast; ring
  · rcases hcv with ⟨hq, -⟩ | ⟨-, hlv, hdv⟩ | ⟨-, hlv, hdv⟩
    · exact absurd hq hqv
    · -- (−, +)
      rcases opp_sign hA h2 (-s₀) hsn hU hV hqu hqv hlu (by rw [hlv]; ring) with
        ⟨hz2, hn⟩ | ⟨hz2, hzl, hn⟩ | ⟨hz2, hzl, hn⟩
      · exact ⟨hZ, Or.inl ⟨hz2, by rw [hdu, hdv, hn]; ring⟩⟩
      · refine ⟨hZ, Or.inr (Or.inr ⟨hz2, hzl, ?_⟩)⟩
        rw [hdu, hdv, ← hn]; push_cast; ring
      · refine ⟨hZ, Or.inr (Or.inl ⟨hz2, by rw [hzl]; ring, ?_⟩)⟩
        rw [hdu, hdv, ← hn]; push_cast; ring
    · -- (−, −)
      obtain ⟨hz2, hzl, hzd⟩ := same_sign hA h2 (-s₀) hsn hU hV hqu hqv hlu hlv
      exact ⟨hZ, Or.inr (Or.inr ⟨hz2, hzl, by rw [hzd, hdu, hdv]; push_cast; ring⟩)⟩

omit hA hs h2 in
lemma sd_conj {d : ℤ} (h : SD A s₀ u d) : SD A s₀ (conj u) (-d) := by
  obtain ⟨hU, hcases⟩ := h
  refine ⟨hU.conj, ?_⟩
  rcases hcases with ⟨hq, hd⟩ | ⟨hq, hl, hd⟩ | ⟨hq, hl, hd⟩
  · exact Or.inl ⟨by simp only [conj]; rw [hq, neg_zero], by rw [hd, neg_zero]⟩
  · refine Or.inr (Or.inr ⟨by simp only [conj]; exact neg_ne_zero.mpr hq, ?_, ?_⟩)
    · simp only [conj, leadingCoeff_neg]; rw [hl]; ring
    · simp only [conj]; rw [hd]
  · refine Or.inr (Or.inl ⟨by simp only [conj]; exact neg_ne_zero.mpr hq, ?_, ?_⟩)
    · simp only [conj, leadingCoeff_neg]; rw [hl]; ring
    · simp only [conj]; rw [hd, neg_neg]

/-- The powers. -/
noncomputable def ppow (A : C[X]) (u : C[X] × C[X]) : ℕ → C[X] × C[X]
  | 0 => (1, 0)
  | n + 1 => pmul A (ppow A u n) u

lemma sd_ppow {d : ℤ} (h : SD A s₀ u d) (n : ℕ) : SD A s₀ (ppow A u n) (n * d) := by
  induction n with
  | zero =>
    refine ⟨⟨1, one_ne_zero, by simp [nrm, ppow]⟩, Or.inl ⟨rfl, by simp⟩⟩
  | succ n ih =>
    have := sd_mul hA h2 s₀ hs ih h
    rw [show ((n + 1 : ℕ) : ℤ) * d = n * d + d by push_cast; ring]
    exact this

end Signed

section Eval

variable {L : Type*} [Field L] [Algebra C L]

/-- The function `p(x) + q(x) y`. -/
noncomputable def ev (x y : L) (u : C[X] × C[X]) : L := aeval x u.1 + aeval x u.2 * y

variable {x y : L}

lemma ev_pmul (hy : y * y = aeval x A) : ev x y (pmul A u v) = ev x y u * ev x y v := by
  simp only [ev, pmul, map_add, map_mul, ← hy]; ring

lemma ev_ppow (hy : y * y = aeval x A) (n : ℕ) : ev x y (ppow A u n) = ev x y u ^ n := by
  induction n with
  | zero => simp [ev, ppow]
  | succ n ih => rw [ppow, ev_pmul hy, ih, pow_succ]

lemma ev_conj_mul (hy : y * y = aeval x A) : ev x y u * ev x y (conj u) = aeval x (nrm A u) := by
  simp only [ev, conj, nrm, map_sub, map_mul, map_neg, ← hy]; ring

lemma ev_const (c : C) : ev x y (Polynomial.C c, 0) = algebraMap C L c := by
  simp [ev]

/-- **The units have rank at most one**: for a unit `U` with `q ≠ 0`, every unit `V` has
`Vⁿ = c Uᵏ`, `n > 0`. -/
theorem unit_rank_one (h2 : (2 : C) ≠ 0) (hA : 0 < A.natDegree) (hy : y * y = aeval x A)
    (U V : C[X] × C[X]) (hU : IsU A U) (hUq : U.2 ≠ 0) (hV : IsU A V) :
    ∃ (n : ℕ) (k : ℤ) (c : C), 0 < n ∧ c ≠ 0 ∧ ev x y U ≠ 0 ∧
      ev x y V ^ n = algebraMap C L c * ev x y U ^ k := by
  obtain ⟨hp0, hd, hl⟩ := unit_deg hA hU hUq
  have hlq : U.2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hUq
  set s₀ := U.1.leadingCoeff / U.2.leadingCoeff with hs₀
  have hs : s₀ * s₀ = A.leadingCoeff := by
    rw [hs₀, div_mul_div_comm, hl]; field_simp
  have hSDU : SD A s₀ U (U.1.natDegree : ℤ) :=
    ⟨hU, Or.inr (Or.inl ⟨hUq, by rw [hs₀, div_mul_cancel₀ _ hlq], rfl⟩)⟩
  have hn0 : 0 < U.1.natDegree := by omega
  obtain ⟨κ₀, hκ₀, hnU⟩ := hU
  have hU' : IsU A U := ⟨κ₀, hκ₀, hnU⟩
  have hUUc : ev x y U * ev x y (conj U) = algebraMap C L κ₀ := by
    rw [ev_conj_mul hy, hnU, aeval_C]
  have hκL : algebraMap C L κ₀ ≠ 0 := (_root_.map_ne_zero _).mpr hκ₀
  have hU0 : ev x y U ≠ 0 := fun h0 ↦ hκL (by rw [← hUUc, h0, zero_mul])
  obtain ⟨d, hSDV⟩ := sd_exists hA s₀ hs hV
  by_cases hd0 : 0 ≤ d
  · have hW := sd_mul hA h2 s₀ hs (sd_ppow hA h2 s₀ hs hSDV U.1.natDegree)
      (sd_ppow hA h2 s₀ hs (sd_conj s₀ hSDU) d.toNat)
    rw [show (U.1.natDegree : ℤ) * d + (d.toNat : ℤ) * -(U.1.natDegree : ℤ) = 0 by
      rw [Int.toNat_of_nonneg hd0]; ring] at hW
    obtain ⟨c, hc, hWe⟩ := sd_zero hA s₀ hs hW
    have h := congrArg (ev x y) hWe
    rw [ev_pmul hy, ev_ppow hy, ev_ppow hy, ev_const] at h
    have e : ev x y V ^ U.1.natDegree * algebraMap C L κ₀ ^ d.toNat =
        algebraMap C L c * ev x y U ^ d.toNat := by
      rw [← h, mul_assoc, ← mul_pow, mul_comm (ev x y (conj U)), hUUc]
    refine ⟨U.1.natDegree, d, c / κ₀ ^ d.toNat, hn0, div_ne_zero hc (pow_ne_zero _ hκ₀), hU0, ?_⟩
    rw [map_div₀, map_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hκL)]
    conv_rhs => rw [← Int.toNat_of_nonneg hd0, zpow_natCast]
    exact e
  · have hW := sd_mul hA h2 s₀ hs (sd_ppow hA h2 s₀ hs hSDV U.1.natDegree)
      (sd_ppow hA h2 s₀ hs hSDU (-d).toNat)
    rw [show (U.1.natDegree : ℤ) * d + ((-d).toNat : ℤ) * (U.1.natDegree : ℤ) = 0 by
      rw [Int.toNat_of_nonneg (by omega)]; ring] at hW
    obtain ⟨c, hc, hWe⟩ := sd_zero hA s₀ hs hW
    have h := congrArg (ev x y) hWe
    rw [ev_pmul hy, ev_ppow hy, ev_ppow hy, ev_const] at h
    refine ⟨U.1.natDegree, d, c, hn0, hc, hU0, ?_⟩
    rw [show d = -(((-d).toNat : ℕ) : ℤ) by rw [Int.toNat_of_nonneg (by omega)]; ring, zpow_neg,
      zpow_natCast, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hU0)]
    exact h

end Eval

end PellRank
