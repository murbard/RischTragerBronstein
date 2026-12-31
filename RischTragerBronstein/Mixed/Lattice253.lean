import Mathlib

/-!
# (a253) Weighted lattices at a totally ramified place, and the residue of a derivation

Abstract setting (no valuation theory): a field `L` of characteristic zero, a subring `R`
("the functions regular at the place"), an element `π ∈ R`, `π ≠ 0` ("the uniformizer of the
base"), a derivation `δ` with `δ π = s π` (`s` an integer) and `δ R ⊆ π R`, and `θ ∈ L` with

  `θⁿ + ∑_{i<n} aᵢ θⁱ = 0`, `a₀ = g πᵉ` (`g` a unit of `R`), `aᵢ = rᵢ π^{mᵢ}`,
  `n mᵢ + e i ≥ n e + 1` for `0 < i < n`

(the Newton polygon of the equation is the one segment of slope `e/n`). The monomial `πᵃ θʲ`
has the weight `n a + e j`; `Lam k` is the `R`-module spanned by the monomials `πᵃ θʲ`, `j < n`,
of weight `≥ k`.

* `Lam_mul`: `Lam k · Lam l ⊆ Lam (k + l)`; `Lam_shift`, `Lam_mono`, `Lam_theta`.
* **`resid_theta`**: if `δ θ` lies in some `Lam k₀`, then `δ θ − (s e/n) θ ∈ Lam (e + 1)`.
* **`resid_mono`**: `δ(πᵃ θʲ) − (s (n a + e j)/n) πᵃ θʲ ∈ Lam (n a + e j + 1)`.
* **`resid_basis`**: for the basis `wⱼ = π^{−⌊e j/n⌋} θʲ` (`bw`), of weights
  `ρⱼ = (e j) mod n` (`rho`): `δ wᵢ = ∑ⱼ cⱼ wⱼ` with `cⱼ ∈ R`, `cⱼ ∈ π R` for `j ≠ i`,
  `ρⱼ ≤ ρᵢ`, and `cᵢ − s ρᵢ/n ∈ π R`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace RTB.Lat253

variable {L : Type*} [Field L] [CharZero L]

/-- The least exponent `a` with `n a + e j ≥ k`: `⌈(k − e j)/n⌉`. -/
def al (n : ℕ) (e : ℤ) (j : ℕ) (k : ℤ) : ℤ := -((e * j - k) / (n : ℤ))

lemma al_spec {n : ℕ} (hn : 0 < n) (e : ℤ) (j : ℕ) (k : ℤ) :
    k ≤ n * al n e j k + e * j ∧ n * (al n e j k - 1) + e * j < k := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (n : ℤ) * ((e * j - k) / n) + (e * j - k) % n = e * j - k := by
    exact Int.mul_ediv_add_emod _ _
  have h2 := Int.emod_nonneg (e * j - k) (ne_of_gt hn')
  have h3 := Int.emod_lt_of_pos (e * j - k) hn'
  unfold al
  constructor <;> nlinarith

lemma al_le {n : ℕ} (hn : 0 < n) (e : ℤ) (j : ℕ) (k a : ℤ) (h : k ≤ n * a + e * j) :
    al n e j k ≤ a := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have := (al_spec hn e j k).2
  by_contra hc
  rw [not_le] at hc
  have : (n : ℤ) * a ≤ n * (al n e j k - 1) := by
    apply mul_le_mul_of_nonneg_left _ hn'.le
    omega
  linarith

lemma lt_al {n : ℕ} (hn : 0 < n) (e : ℤ) (j : ℕ) (k a : ℤ) (h : n * a + e * j < k) :
    a < al n e j k := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have := (al_spec hn e j k).1
  by_contra hc
  rw [not_lt] at hc
  have : (n : ℤ) * al n e j k ≤ n * a := mul_le_mul_of_nonneg_left hc hn'.le
  linarith

variable (R : Subring L) (π θ : L) (n : ℕ) (e : ℤ)

/-- The `R`-module spanned by the monomials `πᵃ θʲ`, `j < n`, of weight `n a + e j ≥ k`. -/
def Lam (k : ℤ) : Submodule R L :=
  Submodule.span R (Set.range fun j : Fin n ↦ π ^ al n e j k * θ ^ (j : ℕ))

variable {R π θ n e}

lemma Lam_rmul {k : ℤ} {x r : L} (hr : r ∈ R) (hx : x ∈ Lam R π θ n e k) :
    r * x ∈ Lam R π θ n e k :=
  (Lam R π θ n e k).smul_mem (⟨r, hr⟩ : R) hx

lemma Lam_gen (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R) {j : ℕ} (hj : j < n) {k a : ℤ}
    (h : k ≤ n * a + e * j) : π ^ a * θ ^ j ∈ Lam R π θ n e k := by
  have hle := al_le hn e j k a h
  have hsplit : π ^ a * θ ^ j = π ^ (a - al n e j k).toNat * (π ^ al n e j k * θ ^ j) := by
    rw [← mul_assoc, ← zpow_natCast π, ← zpow_add₀ hπ]
    congr 2
    omega
  rw [hsplit]
  exact Lam_rmul (R.pow_mem hπR _) (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)

lemma Lam_mono (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R) {k k' : ℤ} (h : k ≤ k') :
    Lam R π θ n e k' ≤ Lam R π θ n e k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact Lam_gen hn hπ hπR j.2 (le_trans h (al_spec hn e j k').1)

lemma Lam_shift (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R) {k : ℤ} (a : ℤ) {x : L}
    (hx : x ∈ Lam R π θ n e k) : π ^ a * x ∈ Lam R π θ n e (k + n * a) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [← mul_assoc, ← zpow_add₀ hπ]
    apply Lam_gen hn hπ hπR j.2
    have := (al_spec hn e j k).1
    linarith
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

lemma Lam_theta (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (hθn : θ ^ n ∈ Lam R π θ n e (n * e)) {k : ℤ} {x : L}
    (hx : x ∈ Lam R π θ n e k) : θ * x ∈ Lam R π θ n e (k + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have hsp := (al_spec hn e j k).1
    have hmv : θ * (π ^ al n e j k * θ ^ (j : ℕ)) = π ^ al n e j k * θ ^ ((j : ℕ) + 1) := by
      rw [pow_succ]; ring
    rw [hmv]
    by_cases hj : (j : ℕ) + 1 < n
    · apply Lam_gen hn hπ hπR hj
      push_cast
      linarith
    · have hjn : (j : ℕ) + 1 = n := by have := j.2; omega
      rw [hjn]
      refine Lam_mono hn hπ hπR ?_ (Lam_shift hn hπ hπR (al n e j k) hθn)
      have hjZ : ((j : ℕ) : ℤ) = n - 1 := by omega
      rw [hjZ] at hsp
      linarith
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

lemma Lam_theta_pow (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (hθn : θ ^ n ∈ Lam R π θ n e (n * e)) {k : ℤ} {x : L}
    (hx : x ∈ Lam R π θ n e k) (i : ℕ) : θ ^ i * x ∈ Lam R π θ n e (k + e * i) := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    have := Lam_theta hn hπ hπR hθn ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

lemma Lam_mul (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (hθn : θ ^ n ∈ Lam R π θ n e (n * e)) {k l : ℤ} {x y : L}
    (hx : x ∈ Lam R π θ n e k) (hy : y ∈ Lam R π θ n e l) :
    x * y ∈ Lam R π θ n e (k + l) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have hsp := (al_spec hn e j k).1
    rw [mul_assoc]
    refine Lam_mono hn hπ hπR ?_
      (Lam_shift hn hπ hπR (al n e j k) (Lam_theta_pow hn hπ hπR hθn hy j))
    linarith
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

lemma Lam_one (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R) : (1 : L) ∈ Lam R π θ n e 0 := by
  have := Lam_gen (θ := θ) (e := e) hn hπ hπR hn (k := 0) (a := 0) (by simp)
  simpa using this

lemma Lam_of_R (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R) {r : L} (hr : r ∈ R) :
    r ∈ Lam R π θ n e 0 := by
  simpa using Lam_rmul hr (Lam_one (θ := θ) (e := e) hn hπ hπR)

lemma Lam_pow (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (hθn : θ ^ n ∈ Lam R π θ n e (n * e)) {k : ℤ} {x : L}
    (hx : x ∈ Lam R π θ n e k) (N : ℕ) : x ^ N ∈ Lam R π θ n e (N * k) := by
  induction N with
  | zero => simpa using Lam_one (θ := θ) (e := e) hn hπ hπR
  | succ N ih =>
    rw [pow_succ]
    convert Lam_mul hn hπ hπR hθn ih hx using 2
    push_cast
    ring

/-- The coefficients of an element of `Lam k`. -/
lemma Lam_coeffs {k : ℤ} {x : L} (hx : x ∈ Lam R π θ n e k) :
    ∃ c : ℕ → L, (∀ j, c j ∈ R) ∧
      x = ∑ j ∈ Finset.range n, c j * (π ^ al n e j k * θ ^ j) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  refine ⟨fun j ↦ if h : j < n then (c ⟨j, h⟩ : L) else 0, fun j ↦ ?_, ?_⟩
  · by_cases h : j < n
    · simp only [h, dite_true]; exact (c ⟨j, h⟩).2
    · simp only [h, dite_false]; exact R.zero_mem
  · rw [← hc, ← Fin.sum_univ_eq_sum_range (fun j ↦ (if h : j < n then (c ⟨j, h⟩ : L) else 0) *
      (π ^ al n e j k * θ ^ j)) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [j.2, dite_true, Fin.eta]
    rfl

/-- `θⁿ ∈ Lam (n e)` from the equation and the shape of its coefficients. -/
lemma theta_pow_n_mem (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (a : ℕ → L) (heq : θ ^ n + ∑ i ∈ Finset.range n, a i * θ ^ i = 0)
    (ha : ∀ i, i < n → ∃ (m : ℤ) (r : L), r ∈ R ∧ a i = r * π ^ m ∧ n * e ≤ n * m + e * i) :
    θ ^ n ∈ Lam R π θ n e (n * e) := by
  have h : θ ^ n = -∑ i ∈ Finset.range n, a i * θ ^ i := eq_neg_of_add_eq_zero_left heq
  rw [h]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  obtain ⟨m, r, hr, hai, hw⟩ := ha i (Finset.mem_range.mp hi)
  rw [hai, mul_assoc]
  exact Lam_rmul hr (Lam_gen hn hπ hπR (Finset.mem_range.mp hi) hw)

section Deriv

variable (δ : Derivation ℤ L L) (s : ℤ)

lemma deriv_zpow_pi (hπ : π ≠ 0) (hδπ : δ π = s * π) (a : ℤ) : δ (π ^ a) = a * s * π ^ a := by
  rw [Derivation.leibniz_zpow, hδπ, smul_eq_mul, zsmul_eq_mul]
  have : π ^ (a - 1) * (s * π) = s * π ^ a := by
    rw [zpow_sub_one₀ hπ]; field_simp
  rw [this]; ring

lemma theta_deriv_pow (i : ℕ) : θ * δ (θ ^ i) = i * θ ^ i * δ θ := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  cases i with
  | zero => simp
  | succ i => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

set_option maxHeartbeats 1600000 in
-- one long computation
/-- **The residue of `δ` at `θ`**: `δ θ − (s e/n) θ ∈ Lam (e + 1)`. -/
theorem resid_theta (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R) (hninv : (n : L)⁻¹ ∈ R)
    (hδπ : δ π = s * π) (hδR : ∀ r ∈ R, ∃ r' ∈ R, δ r = π * r')
    (a : ℕ → L) (heq : θ ^ n + ∑ i ∈ Finset.range n, a i * θ ^ i = 0)
    (g : L) (hg : g ∈ R) (hgi : g⁻¹ ∈ R) (hg0 : g ≠ 0) (ha0 : a 0 = g * π ^ e)
    (ha : ∀ i, 0 < i → i < n → ∃ (m : ℤ) (r : L), r ∈ R ∧ a i = r * π ^ m ∧
      n * e + 1 ≤ n * m + e * i)
    (hQ : ∃ k0, δ θ ∈ Lam R π θ n e k0) :
    δ θ - (s * e / n : L) * θ ∈ Lam R π θ n e (e + 1) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnL : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
  have hπe : π ^ e ≠ 0 := zpow_ne_zero _ hπ
  have hmono := @Lam_mono L _ _ R π θ n e hn hπ hπR
  -- the equation gives `θⁿ ∈ Lam (n e)`
  have hθn : θ ^ n ∈ Lam R π θ n e (n * e) := by
    refine theta_pow_n_mem hn hπ hπR a heq fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact ⟨e, g, hg, ha0, by simp⟩
    · obtain ⟨m, r, hr, hai, hw⟩ := ha i h0 hi
      exact ⟨m, r, hr, hai, by linarith⟩
  have hmul := @Lam_mul L _ _ R π θ n e hn hπ hπR hθn
  -- the terms of positive index, and their derivatives
  have hterm : ∀ i ∈ (Finset.range n).erase 0, ∀ q : L, q ∈ R →
      q * a i * θ ^ i ∈ Lam R π θ n e (n * e + 1) := by
    intro i hi q hq
    obtain ⟨hi0, hin⟩ := Finset.mem_erase.mp hi
    obtain ⟨m, r, hr, hai, hw⟩ := ha i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hin)
    rw [hai, show q * (r * π ^ m) * θ ^ i = (q * r) * (π ^ m * θ ^ i) by ring]
    exact Lam_rmul (R.mul_mem hq hr) (Lam_gen hn hπ hπR (Finset.mem_range.mp hin) hw)
  have hdterm : ∀ i ∈ (Finset.range n).erase 0,
      δ (a i) * θ ^ i ∈ Lam R π θ n e (n * e + 1) := by
    intro i hi
    obtain ⟨hi0, hin⟩ := Finset.mem_erase.mp hi
    obtain ⟨m, r, hr, hai, hw⟩ := ha i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hin)
    obtain ⟨r', hr', hδr⟩ := hδR r hr
    rw [hai, Derivation.leibniz, deriv_zpow_pi δ s hπ hδπ, hδr, smul_eq_mul, smul_eq_mul,
      show (r * (m * s * π ^ m) + π ^ m * (π * r')) * θ ^ i =
        (r * (m * s) + π * r') * (π ^ m * θ ^ i) by ring]
    exact Lam_rmul (R.add_mem (R.mul_mem hr (R.mul_mem (intCast_mem R m) (intCast_mem R s)))
      (R.mul_mem hπR hr')) (Lam_gen hn hπ hπR (Finset.mem_range.mp hin) hw)
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  -- `u = n θⁿ + ∑ i aᵢ θⁱ`, `v = ∑ δ(aᵢ) θⁱ`, `u δθ + θ v = 0`
  set u : L := n * θ ^ n + ∑ i ∈ Finset.range n, (i : L) * a i * θ ^ i with hu
  set v : L := ∑ i ∈ Finset.range n, δ (a i) * θ ^ i with hv
  have hrel : u * δ θ + θ * v = 0 := by
    have hd : δ (θ ^ n + ∑ i ∈ Finset.range n, a i * θ ^ i) = 0 := by rw [heq, map_zero]
    rw [map_add, map_sum] at hd
    have hd2 : θ * (δ (θ ^ n) + ∑ i ∈ Finset.range n, δ (a i * θ ^ i)) = 0 := by
      rw [hd, mul_zero]
    rw [mul_add, theta_deriv_pow, Finset.mul_sum] at hd2
    rw [hu, hv, add_mul, Finset.sum_mul, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    rw [← hd2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm θ (a i),
      theta_deriv_pow]
    ring
  -- `u = -n a₀ + u₁`
  set u1 : L := ∑ i ∈ (Finset.range n).erase 0, ((i : L) - n) * a i * θ ^ i with hu1
  have hu1m : u1 ∈ Lam R π θ n e (n * e + 1) :=
    Submodule.sum_mem _ fun i hi ↦ hterm i hi _ (R.sub_mem (natCast_mem R i) (natCast_mem R n))
  have hueq : u = -(n * a 0) + u1 := by
    have h1 : (n : L) * θ ^ n = ∑ i ∈ Finset.range n, (-(n : L)) * a i * θ ^ i := by
      rw [eq_neg_of_add_eq_zero_left heq, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hu, h1, ← Finset.sum_add_distrib, hu1, ← Finset.add_sum_erase _ _ h0mem]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- `v = e s a₀ + v₂`
  obtain ⟨g', hg', hδg⟩ := hδR g hg
  set v2 : L := g' * (π ^ (e + 1) * θ ^ 0) + ∑ i ∈ (Finset.range n).erase 0, δ (a i) * θ ^ i
    with hv2
  have hv2m : v2 ∈ Lam R π θ n e (n * e + 1) := by
    refine Submodule.add_mem _ (Lam_rmul hg' (Lam_gen hn hπ hπR hn ?_))
      (Submodule.sum_mem _ hdterm)
    push_cast
    nlinarith
  have hveq : v = e * s * a 0 + v2 := by
    rw [hv, ← Finset.add_sum_erase _ _ h0mem, hv2, ha0, Derivation.leibniz,
      deriv_zpow_pi δ s hπ hδπ, hδg, smul_eq_mul, smul_eq_mul, zpow_add_one₀ hπ]
    ring
  -- `u z = -θ y₀`
  set z : L := δ θ - (s * e / n : L) * θ with hz
  set y0 : L := v2 + (s * e / n : L) * u1 with hy0
  have hseR : (s * e / n : L) ∈ R := by
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.mul_mem (intCast_mem R s) (intCast_mem R e)) hninv
  have hy0m : y0 ∈ Lam R π θ n e (n * e + 1) := Submodule.add_mem _ hv2m (Lam_rmul hseR hu1m)
  have huz : u * z = -(θ * y0) := by
    have h1 : u * δ θ = -(θ * v) := eq_neg_of_add_eq_zero_left hrel
    rw [hz, mul_sub, h1, hveq, hy0]
    rw [hueq]
    field_simp
    ring
  -- `u = -n g πᵉ (1 - ε)`
  set ε : L := (n : L)⁻¹ * (g⁻¹ * (π ^ (-e) * u1)) with hε
  have hεm : ε ∈ Lam R π θ n e 1 := by
    have := Lam_shift hn hπ hπR (-e) hu1m
    rw [show (n : ℤ) * e + 1 + n * -e = 1 by ring] at this
    exact Lam_rmul hninv (Lam_rmul hgi this)
  set y : L := (n : L)⁻¹ * (g⁻¹ * (π ^ (-e) * (θ * y0))) with hy
  have hθ1 : θ ∈ Lam R π θ n e e := by
    have := Lam_theta hn hπ hπR hθn (Lam_one (θ := θ) (e := e) hn hπ hπR)
    simpa using this
  have hym : y ∈ Lam R π θ n e (e + 1) := by
    have h1 : θ * y0 ∈ Lam R π θ n e (e + (n * e + 1)) := hmul hθ1 hy0m
    have := Lam_shift hn hπ hπR (-e) h1
    rw [show e + ((n : ℤ) * e + 1) + n * -e = e + 1 by ring] at this
    exact Lam_rmul hninv (Lam_rmul hgi this)
  have hzy : z = y + ε * z := by
    have hu' : u = -(n * (g * π ^ e)) * (1 - ε) := by
      rw [hueq, ha0, hε, zpow_neg]
      field_simp
      ring
    have h2 : -(n * (g * π ^ e)) * ((1 - ε) * z) = -(n * (g * π ^ e)) * y := by
      rw [← mul_assoc, ← hu', huz, hy, zpow_neg]
      field_simp
    have hne : -((n : L) * (g * π ^ e)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hnL (mul_ne_zero hg0 hπe))
    have h3 := mul_left_cancel₀ hne h2
    linear_combination h3
  have hiter : ∀ N : ℕ, z = (∑ i ∈ Finset.range N, ε ^ i * y) + ε ^ N * z := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nth_rewrite 1 [ih]
      nth_rewrite 1 [hzy]
      ring
  -- `z` lies in some `Lam k₁`
  obtain ⟨k0, hk0⟩ := hQ
  have hzk : z ∈ Lam R π θ n e (min k0 e) :=
    Submodule.sub_mem _ (hmono (min_le_left _ _) hk0)
      (Lam_rmul hseR (hmono (min_le_right _ _) hθ1))
  set N : ℕ := (e + 1 - min k0 e).toNat with hN
  rw [hiter N]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
  · have := hmul (Lam_pow hn hπ hπR hθn hεm i) hym
    refine hmono ?_ this
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    linarith
  · have := hmul (Lam_pow hn hπ hπR hθn hεm N) hzk
    refine hmono ?_ this
    have : e + 1 - min k0 e ≤ (N : ℤ) := Int.self_le_toNat _
    linarith

/-- **The residue of `δ` at a monomial**:
`δ(πᵃ θʲ) − (s (n a + e j)/n) πᵃ θʲ ∈ Lam (n a + e j + 1)`. -/
theorem resid_mono (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (hδπ : δ π = s * π)
    (hθn : θ ^ n ∈ Lam R π θ n e (n * e))
    (hres : δ θ - (s * e / n : L) * θ ∈ Lam R π θ n e (e + 1)) (a : ℤ) (j : ℕ) :
    δ (π ^ a * θ ^ j) - (s * (n * a + e * j) / n : L) * (π ^ a * θ ^ j) ∈
      Lam R π θ n e (n * a + e * j + 1) := by
  have hnL : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Derivation.leibniz, deriv_zpow_pi δ s hπ hδπ, smul_eq_mul, smul_eq_mul,
    Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  cases j with
  | zero =>
    have : π ^ a * ((0 : ℕ) * (θ ^ (0 - 1) * δ θ)) + θ ^ 0 * (a * s * π ^ a) -
        (s * (n * a + e * (0 : ℕ)) / n : L) * (π ^ a * θ ^ 0) = 0 := by
      field_simp
      ring
    rw [this]
    exact Submodule.zero_mem _
  | succ j =>
    have : π ^ a * (((j + 1 : ℕ) : L) * (θ ^ (j + 1 - 1) * δ θ)) + θ ^ (j + 1) * (a * s * π ^ a) -
        (s * (n * a + e * ((j + 1 : ℕ) : L)) / n : L) * (π ^ a * θ ^ (j + 1)) =
        π ^ a * (((j + 1 : ℕ) : L) * (θ ^ j * (δ θ - (s * e / n : L) * θ))) := by
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    rw [this]
    have h1 := Lam_theta_pow hn hπ hπR hθn hres j
    have h2 := Lam_shift hn hπ hπR a (Lam_rmul (natCast_mem R (j + 1)) h1)
    convert h2 using 2
    push_cast
    ring

end Deriv

/-- The basis `wⱼ = π^{−⌊e j/n⌋} θʲ`. -/
noncomputable def bw (π θ : L) (n : ℕ) (e : ℤ) (j : ℕ) : L := π ^ al n e j 0 * θ ^ j

/-- The weight `ρⱼ = (e j) mod n` of `wⱼ`. -/
def rho (n : ℕ) (e : ℤ) (j : ℕ) : ℤ := n * al n e j 0 + e * j

lemma rho_nonneg {n : ℕ} (hn : 0 < n) (e : ℤ) (j : ℕ) : 0 ≤ rho n e j := (al_spec hn e j 0).1

lemma rho_lt {n : ℕ} (hn : 0 < n) (e : ℤ) (j : ℕ) : rho n e j < n := by
  have := (al_spec hn e j 0).2
  unfold rho
  linarith

/-- **The matrix of `δ` in the basis `w`**: `δ wᵢ = ∑ⱼ cⱼ wⱼ`, `cⱼ ∈ R`; `cⱼ ∈ π R` for
`j ≠ i` with `ρⱼ ≤ ρᵢ`; `cᵢ − s ρᵢ/n ∈ π R`. -/
theorem resid_basis (δ : Derivation ℤ L L) (s : ℤ) (hn : 0 < n) (hπ : π ≠ 0) (hπR : π ∈ R)
    (hninv : (n : L)⁻¹ ∈ R) (hδπ : δ π = s * π)
    (hθn : θ ^ n ∈ Lam R π θ n e (n * e))
    (hres : δ θ - (s * e / n : L) * θ ∈ Lam R π θ n e (e + 1)) (i : ℕ) (hi : i < n) :
    ∃ c : ℕ → L, (∀ j, c j ∈ R) ∧
      δ (bw π θ n e i) = ∑ j ∈ Finset.range n, c j * bw π θ n e j ∧
      (∀ j, j < n → j ≠ i → rho n e j ≤ rho n e i → ∃ r ∈ R, c j = π * r) ∧
      (∃ r ∈ R, c i = (s * rho n e i / n : L) + π * r) := by
  have hm := resid_mono δ s hn hπ hπR hδπ hθn hres (al n e i 0) i
  obtain ⟨c', hc', hsum⟩ := Lam_coeffs hm
  set k : ℤ := n * al n e i 0 + e * i + 1 with hk
  have hρi : rho n e i = n * al n e i 0 + e * i := rfl
  -- the exponent gaps
  set Δ : ℕ → ℕ := fun j ↦ (al n e j k - al n e j 0).toNat with hΔ
  have hΔge : ∀ j, al n e j 0 ≤ al n e j k := fun j ↦ by
    have h1 := (al_spec hn e j k).1
    have h2 := (al_spec hn e j 0).2
    have h3 := rho_nonneg hn e i
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    by_contra hc
    rw [not_le] at hc
    have : (n : ℤ) * al n e j k ≤ n * (al n e j 0 - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hn'.le
    rw [hρi] at h3
    linarith
  have hΔpos : ∀ j, rho n e j ≤ rho n e i → 1 ≤ Δ j := fun j hj ↦ by
    have h1 : al n e j 0 < al n e j k := lt_al hn e j k _ (by
      have : rho n e j = n * al n e j 0 + e * j := rfl
      rw [hk]; linarith)
    simp only [hΔ]
    omega
  have hpow : ∀ j, π ^ al n e j k * θ ^ j = π ^ Δ j * bw π θ n e j := fun j ↦ by
    unfold bw
    rw [← mul_assoc, ← zpow_natCast π, ← zpow_add₀ hπ]
    congr 2
    simp only [hΔ]
    have := hΔge j
    omega
  have hsρ : (s * rho n e i / n : L) ∈ R := by
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.mul_mem (intCast_mem R s) (intCast_mem R _)) hninv
  refine ⟨fun j ↦ c' j * π ^ Δ j + if j = i then (s * rho n e i / n : L) else 0, fun j ↦ ?_,
    ?_, fun j _ hji hρ ↦ ?_, ?_⟩
  · refine R.add_mem (R.mul_mem (hc' j) (R.pow_mem hπR _)) ?_
    split_ifs
    · exact hsρ
    · exact R.zero_mem
  · have hbw : δ (bw π θ n e i) = (s * rho n e i / n : L) * bw π θ n e i +
        ∑ j ∈ Finset.range n, c' j * (π ^ al n e j k * θ ^ j) := by
      rw [← hsum]
      unfold bw
      rw [hρi]
      push_cast
      ring
    rw [hbw]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hpow j]; ring
    · rw [Finset.sum_ite_eq' (Finset.range n) i]
      simp [hi]
  · have h1 := hΔpos j hρ
    refine ⟨c' j * π ^ (Δ j - 1), R.mul_mem (hc' j) (R.pow_mem hπR _), ?_⟩
    simp only [hji, ite_false, add_zero]
    rw [show π * (c' j * π ^ (Δ j - 1)) = c' j * (π ^ (Δ j - 1) * π) by ring, ← pow_succ]
    congr 2
    omega
  · have h1 := hΔpos i le_rfl
    refine ⟨c' i * π ^ (Δ i - 1), R.mul_mem (hc' i) (R.pow_mem hπR _), ?_⟩
    simp only [ite_true]
    rw [add_comm, show π * (c' i * π ^ (Δ i - 1)) = c' i * (π ^ (Δ i - 1) * π) by ring,
      ← pow_succ]
    congr 3
    omega

end RTB.Lat253
