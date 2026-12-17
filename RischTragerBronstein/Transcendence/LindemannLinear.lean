import RischTragerBronstein.Transcendence.SchanuelLog
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The theorem of Lindemann–Weierstrass, linear form, from Schanuel's theorem (a150)

**`lindemannWeierstrass_linear`**: for distinct algebraic numbers `β₁, …, βₙ` and algebraic
`a₁, …, aₙ`, `∑ aⱼ e^{βⱼ} = 0` forces every `aⱼ = 0`: the numbers `e^{βⱼ}` are linearly
independent over the field `ℚ̄` of algebraic numbers.

Proof: a `ℚ`-basis of the span of the `βⱼ`, divided by a common denominator, is a family
`γ₁, …, γₘ` of algebraic numbers, linearly independent over `ℚ`, with `βⱼ = ∑ₗ kⱼₗ γₗ`,
`kⱼₗ ∈ ℤ`. By Schanuel's theorem (`lindemannWeierstrass` of `SchanuelLog.lean`) the `uₗ = e^{γₗ}`
are algebraically independent over `ℚ`, hence over `ℚ̄` (`AlgebraicIndependent.algebraicClosure`).
`e^{βⱼ} = ∏ uₗ^{kⱼₗ}`: after multiplication by `∏ uₗ^N`, `∑ aⱼ e^{βⱼ}` is the value at `u` of a
polynomial with coefficients `aⱼ ∈ ℚ̄` on the monomials `X^{kⱼ + N}`, pairwise distinct because the
`βⱼ` are; it vanishes, so every coefficient does.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel`.
-/

open Cardinal Set

namespace RTB.Schanuel

/-- The common denominator gives integer coordinates. -/
lemma int_coord (c : ℚ) (D : ℕ) (hD : c.den ∣ D) :
    ((c.num * ((D / c.den : ℕ) : ℤ) : ℤ) : ℚ) = D * c := by
  obtain ⟨k, rfl⟩ := hD
  have hd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  rw [Nat.mul_div_cancel_left _ c.pos]
  push_cast
  rw [← Rat.mul_den_eq_num c]
  ring

/-- **Lindemann–Weierstrass** (linear form): for pairwise distinct algebraic `βⱼ`, the numbers
`exp βⱼ` are linearly independent over the algebraic numbers. -/
theorem lindemannWeierstrass_linear {n : ℕ} (β : Fin n → ℂ) (hβ : Function.Injective β)
    (hb : ∀ j, IsAlgebraic ℚ (β j)) (a : Fin n → ℂ) (ha : ∀ j, IsAlgebraic ℚ (a j))
    (h : ∑ j, a j * Complex.exp (β j) = 0) : ∀ j, a j = 0 := by
  classical
  set A := algebraicClosure ℚ ℂ
  set V := Submodule.span ℚ (Set.range β)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range β)
  set m := Module.finrank ℚ V
  set b : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  -- coordinates
  set c : Fin n → Fin m → ℚ := fun j l ↦ b.repr ⟨β j, Submodule.subset_span ⟨j, rfl⟩⟩ l
  have hβc : ∀ j, β j = ∑ l, (c j l : ℂ) * (b l : ℂ) := by
    intro j
    have h1 := b.sum_repr ⟨β j, Submodule.subset_span ⟨j, rfl⟩⟩
    have h2 := congrArg (fun v : V ↦ (v : ℂ)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Rat.smul_def]
  -- a common denominator
  set D : ℕ := ∏ j, ∏ l, (c j l).den
  have hD0 : 0 < D := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l _ ↦ (c j l).pos
  have hDd : ∀ j l, (c j l).den ∣ D := fun j l ↦
    (Finset.dvd_prod_of_mem (fun l ↦ (c j l).den) (Finset.mem_univ l)).trans
      (Finset.dvd_prod_of_mem (fun j ↦ ∏ l, (c j l).den) (Finset.mem_univ j))
  set k : Fin n → Fin m → ℤ := fun j l ↦ (c j l).num * ((D / (c j l).den : ℕ) : ℤ)
  have hk : ∀ j l, ((k j l : ℚ)) = D * c j l := fun j l ↦ int_coord _ _ (hDd j l)
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  set γ : Fin m → ℂ := fun l ↦ (b l : ℂ) / D
  have hβγ : ∀ j, β j = ∑ l, (k j l : ℂ) * γ l := by
    intro j
    rw [hβc j]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have : ((k j l : ℂ)) = (D : ℂ) * (c j l : ℂ) := by exact_mod_cast hk j l
    rw [this, show γ l = (b l : ℂ) / D from rfl]
    field_simp
  -- `γ` is linearly independent over `ℚ`
  have hγ : LinearIndependent ℚ γ := by
    have h1 : LinearIndependent ℚ (fun l ↦ (b l : ℂ)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have h2 := h1.units_smul (fun _ ↦ Units.mk0 ((D : ℚ)⁻¹) (by positivity))
    convert h2 using 1
    funext l
    change (b l : ℂ) / D = ((Units.mk0 ((D : ℚ)⁻¹) (by positivity) : ℚˣ) : ℚ) • (b l : ℂ)
    rw [Units.val_mk0, Rat.smul_def]
    push_cast
    ring
  -- `γ` is algebraic
  have hVA : ∀ v ∈ V, IsAlgebraic ℚ v := by
    have hle : V ≤ A.toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact mem_algebraicClosure_iff.mpr (hb j)
    exact fun v hv ↦ mem_algebraicClosure_iff.mp (hle hv)
  have hγa : ∀ l, IsAlgebraic ℚ (γ l) := by
    intro l
    have h1 : (b l : ℂ) ∈ A := mem_algebraicClosure_iff.mpr (hVA _ (b l).2)
    have h2 : (D : ℂ) ∈ A := by
      have := A.algebraMap_mem (D : ℚ); simpa using this
    exact mem_algebraicClosure_iff.mp (A.div_mem h1 h2)
  -- `u = exp γ` is algebraically independent over `ℚ̄`
  set u : Fin m → ℂ := Complex.exp ∘ γ
  have hu : AlgebraicIndependent A u := (lindemannWeierstrass γ hγ hγa).algebraicClosure
  have hu0 : ∀ l, u l ≠ 0 := fun l ↦ Complex.exp_ne_zero _
  have hexp : ∀ j, Complex.exp (β j) = ∏ l, u l ^ (k j l) := by
    intro j
    rw [hβγ j, Complex.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Complex.exp_int_mul]; rfl
  -- shift the exponents to natural numbers
  set N : ℕ := ∑ j, ∑ l, (k j l).natAbs
  have hN : ∀ j l, 0 ≤ k j l + N := by
    intro j l
    have h1 : (k j l).natAbs ≤ N :=
      (Finset.single_le_sum (f := fun l ↦ (k j l).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun j ↦ ∑ l, (k j l).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))
    have h2 : -(k j l) ≤ ((k j l).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs _
    omega
  set K : Fin n → Fin m → ℕ := fun j l ↦ (k j l + N).toNat
  have hK : ∀ j l, ((K j l : ℕ) : ℤ) = k j l + N := fun j l ↦ Int.toNat_of_nonneg (hN j l)
  set Pm : ℂ := ∏ l, u l ^ N
  have hPm : Pm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (hu0 l)
  have hmono : ∀ j, Complex.exp (β j) * Pm = ∏ l, u l ^ (K j l) := by
    intro j
    rw [hexp j, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← zpow_natCast (u l) (K j l), hK, zpow_add₀ (hu0 l), zpow_natCast]
  -- the polynomial
  set s : Fin n → (Fin m →₀ ℕ) := fun j ↦ Finsupp.equivFunOnFinite.symm (K j)
  have hs : Function.Injective s := by
    intro j j' hjj
    apply hβ
    have hKK : K j = K j' := by
      have := congrArg Finsupp.equivFunOnFinite hjj
      simpa [s] using this
    rw [hβγ j, hβγ j']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 := hK j l
    have h2 := hK j' l
    rw [congrFun hKK l] at h1
    have : k j l = k j' l := by omega
    rw [this]
  set a' : Fin n → A := fun j ↦ ⟨a j, mem_algebraicClosure_iff.mpr (ha j)⟩
  set P : MvPolynomial (Fin m) A := ∑ j, MvPolynomial.monomial (s j) (a' j)
  have hP : MvPolynomial.aeval u P = 0 := by
    have h1 : ∀ j, MvPolynomial.aeval u (MvPolynomial.monomial (s j) (a' j)) =
        a j * ∏ l, u l ^ (K j l) := by
      intro j
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ by simp)]
      rfl
    simp only [P, map_sum, h1]
    have h2 : ∑ j, a j * ∏ l, u l ^ (K j l) = (∑ j, a j * Complex.exp (β j)) * Pm := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, hmono j]
    rw [h2, h, zero_mul]
  have hP0 : P = 0 := by
    have := hu.algebraMap_injective
    exact hu (by rw [hP, map_zero])
  intro j
  have hc := congrArg (fun p : MvPolynomial (Fin m) A ↦ p.coeff (s j)) hP0
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ if_neg fun h ↦ hj' (hs h))
    (fun h ↦ absurd (Finset.mem_univ j) h), if_pos rfl] at hc
  have hc0 : (0 : MvPolynomial (Fin m) A).coeff (s j) = 0 := by simp
  rw [hc0] at hc
  exact congrArg Subtype.val hc

/-- **Lindemann–Weierstrass, the form of the certificate lines**: a combination
`∑ aⱼ e^{βⱼ}` of the exponentials of pairwise distinct algebraic numbers with algebraic
coefficients, not all zero, is not zero. -/
theorem lindemannWeierstrass_ne_zero {n : ℕ} (β : Fin n → ℂ) (hβ : Function.Injective β)
    (hb : ∀ j, IsAlgebraic ℚ (β j)) (a : Fin n → ℂ) (ha : ∀ j, IsAlgebraic ℚ (a j))
    (h0 : ∃ j, a j ≠ 0) : ∑ j, a j * Complex.exp (β j) ≠ 0 := by
  obtain ⟨j, hj⟩ := h0
  exact fun h ↦ hj (lindemannWeierstrass_linear β hβ hb a ha h j)

end RTB.Schanuel
