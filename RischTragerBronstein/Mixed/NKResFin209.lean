import RischTragerBronstein.Mixed.NKLocal
import RischTragerBronstein.Mixed.KWClass

/-!
# (a209) The Rothstein–Trager residue criterion at a finite place of a curve



Setting: a plane curve `S : CurveData C L`, `F(x, y) = 0` over a differential field `C`, with
`x′ = ω(x)` (for a logarithm `x = t = log …`, `ω = η` a constant polynomial), and a *finite good
place* `x = a + Tᴺ` (`a` in a differential extension `K` of `C`, `a′ ≠ ω(a)`; for a logarithm
every place is good, `η` having no antiderivative among the algebraic elements), `y = Y(T)` a
root of `F(a + Tᴺ, ·)` in `K⸨T⸩`.

**The criterion** (`residue_fin`): if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `C(x, y)` with constants `cᵢ ∈ C`
and the expansion of `f` along the branch has no coefficient below `T^{−N}` (a simple pole in
the sense of the local derivation), then

  `N · f₋ₙ = ρ · (ω(a) − a′)`,  `ρ = ∑ cᵢ ord(uᵢ)` a constant of `C`.

So the *residue* `N f₋ₙ / (ω(a) − a′)` is a constant. For `x = log z` at a constant place
`a` (`a′ = 0`, `ω = η = 1/z`): `N z f₋ₙ` must be a constant. This is the residue criterion of
Rothstein–Trager (Bronstein, *Symbolic Integration I*, §5.6, for the transcendental case; Trager's
thesis for the algebraic one) read on the curve: a non-constant residue at a finite place
proves that `f` has no Liouville form, hence (strong Liouville theorem, after adjoining the
constants) no elementary integral.

`quot_coeff`: the coefficient `f₋ₙ` of a quotient `f = A/B` from the coefficients of `A` and
`B` along the branch (no division of series needed: `B` has order `k`, `A` no coefficient below
`k − N`).

`not_const_of_bezout`: when the place is defined over a number field `ℚ(α)` (`α′ = 0`) and the
coefficients are `A(α)`, `D(α)` with `A, D ∈ C[X]`, the residue `A(α)/(η D(α))` is not a constant
as soon as `G = A^δ η D − A (η′ D + η D^δ)` (`^δ`: derivative of the coefficients) is prime to
the defining polynomial `μ` of `α`: a Bezout identity `U G + V μ = 1`, checked exactly in
`C[X]`, is the certificate. No irreducibility of `μ` over `C` is needed (the constants of `C`
are arbitrary), and `α` is any root of `μ`.

`deriv_root_eq_zero`: a root of `μ` with constant coefficients (`μ^δ = 0`) and `μ′` prime to
`μ` (Bezout) is a constant.

`CurveData.residue_quot_log`: the criterion for a quotient `A(x, y)/B(x, y)` over a logarithm.
-/

open Polynomial IntermediateField HahnSeries LaurentSeries Differential

set_option linter.unusedSectionVars false

namespace Differential

section Const

variable {F Kb : Type*} [Field F] [Field Kb] [Differential F] [Differential Kb] [Algebra F Kb]
  [DifferentialAlgebra F Kb]

/-- **A root of a squarefree polynomial with constant coefficients is a constant.** -/
lemma deriv_root_eq_zero (μ : F[X]) (hμc : mapCoeffs μ = 0) (U V : F[X])
    (hUV : U * derivative μ + V * μ = 1) (α : Kb) (hα : aeval α μ = 0) : α′ = 0 := by
  have h := deriv_aeval_eq α μ
  rw [hα, Derivation.map_zero, hμc, map_zero, zero_add] at h
  have h1 : aeval α (U * derivative μ + V * μ) = 1 := by rw [hUV, map_one]
  rw [map_add, map_mul, map_mul, hα, mul_zero, add_zero] at h1
  have hne : aeval α (derivative μ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact (mul_eq_zero.mp h.symm).resolve_left hne

/-- A polynomial with constant coefficients at a constant is a constant. -/
lemma deriv_aeval_constCoeffs (P : F[X]) (hP : mapCoeffs P = 0) (α : Kb) (hα : α′ = 0) :
    (aeval α P)′ = 0 := by
  rw [deriv_aeval_eq, hP, map_zero, hα, mul_zero, add_zero]

/-- **The residue is not a constant** (the Bezout certificate): if `α′ = 0`, `μ(α) = 0` and
`U G + V μ = 1` for `G = A^δ η D − A (η′ D + η D^δ)`, then `A(α) ≠ ρ η D(α)` for every constant
`ρ` of `F`. -/
theorem not_const_of_bezout (μ A D U V : F[X]) (η : F)
    (hUV : U * (mapCoeffs A * Polynomial.C η * D -
      A * (Polynomial.C η′ * D + Polynomial.C η * mapCoeffs D)) + V * μ = 1)
    (α : Kb) (hα : α′ = 0) (hμ : aeval α μ = 0) (ρ : F) (hρ : ρ′ = 0) :
    aeval α A ≠ algebraMap F Kb ρ * algebraMap F Kb η * aeval α D := by
  intro heq
  -- differentiate `A(α) = ρ η D(α)`
  have hA := deriv_aeval_eq α A
  have hD := deriv_aeval_eq α D
  rw [hα, mul_zero, add_zero] at hA hD
  have hd := congrArg (fun z : Kb ↦ z′) heq
  simp only [Derivation.leibniz, smul_eq_mul, deriv_algebraMap, hρ, map_zero, mul_zero,
    add_zero] at hd
  -- `G(α) = 0`
  have hG : aeval α (mapCoeffs A * Polynomial.C η * D -
      A * (Polynomial.C η′ * D + Polynomial.C η * mapCoeffs D)) = 0 := by
    simp only [map_sub, map_mul, map_add, aeval_C]
    rw [← hA, ← hD, hd, heq]
    ring
  have h1 := congrArg (aeval α) hUV
  rw [map_add, map_mul, map_mul, hG, hμ, mul_zero, mul_zero, add_zero, map_one] at h1
  exact zero_ne_one h1

end Const

end Differential

namespace LaurentSeries

variable {K : Type*} [Field K]

/-- **The leading part of a quotient**: if `f B = A`, `B` has order `k` and `A` no coefficient
below `k − N`, then `f` has no coefficient below `−N` and `f₋ₙ B_k = A_{k−N}`. -/
theorem quot_coeff (f A B : K⸨X⸩) (hfB : f * B = A) (k : ℤ) (N : ℤ) (hB : B ≠ 0)
    (hk : B.order = k) (hA : ∀ j < k - N, A.coeff j = 0) :
    (∀ j < -N, f.coeff j = 0) ∧ f.coeff (-N) * B.coeff k = A.coeff (k - N) := by
  by_cases hf : f = 0
  · subst hf
    rw [zero_mul] at hfB
    subst hfB
    exact ⟨fun _ _ ↦ rfl, by simp⟩
  have hA0 : A ≠ 0 := by rw [← hfB]; exact mul_ne_zero hf hB
  have hordA : A.order = f.order + B.order := by rw [← hfB, HahnSeries.order_mul hf hB]
  have hAk : k - N ≤ A.order := by
    by_contra hlt
    push Not at hlt
    exact (not_congr HahnSeries.coeff_order_eq_zero).mpr hA0 (hA _ hlt)
  have hfo : -N ≤ f.order := by omega
  refine ⟨fun j hj ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega), ?_⟩
  rcases hfo.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_mul]
    exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
  · have h := HahnSeries.coeff_mul_order_add_order f B
    rw [hfB, ← heq, hk] at h
    rw [show k - N = -N + k by ring, h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq,
      ← heq, hk]

end LaurentSeries

namespace Curves

namespace CurveData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K]
variable (S : CurveData C L)

section Fin

variable (ω : C[X]) (hx : S.x′ = aeval S.x ω)
  (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)

include hx hK

/-- **The residue criterion at a finite good place.** Along a branch `x = a + Tᴺ`, `y = Y`, if
`f = v′ + ∑ cᵢ uᵢ′/uᵢ` (constants `cᵢ` of `C`) has no coefficient below `T^{−N}`, then
`N f₋ₙ = ρ (ω(a) − a′)` for a constant `ρ` of `C` (`ρ = ∑ cᵢ ord uᵢ`). -/
theorem residue_fin (a : K) (hgood : a′ ≠ (ω.map (algebraMap C K)).eval a) (N : ℕ) (hN : 0 < N)
    (Y : LaurentSeries K) (hY : (S.F.map (branchSub N a)).eval Y = 0)
    {ι : Type*} (I : Finset ι) (c : ι → C) (hc : ∀ i ∈ I, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v f : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (heq : f = v′ + ∑ i ∈ I, algebraMap C L (c i) * ((u i)′ / u i))
    (hF : ∀ k < -(N : ℤ),
      (S.embG (branchSub N a) (branchSub_injective N hN a) Y hY ⟨f, hf⟩).coeff k = 0) :
    ∃ ρ : C, ρ′ = 0 ∧
      (S.embG (branchSub N a) (branchSub_injective N hN a) Y hY ⟨f, hf⟩).coeff (-(N : ℤ)) * N =
        algebraMap C K ρ * ((ω.map (algebraMap C K)).eval a - a′) := by
  classical
  obtain ⟨hs0, hso⟩ := sBranch_order ω a N hN (Ne.symm hgood)
  have hσ : (sBranch ω a N).order ≤ 0 := by rw [hso]; omega
  have hXh := dS_branchW ω a N hN
  rw [SuperData.branchSub_eq_subst] at hXh
  have hres := S.sumOrd_eq_resW' ω hx hK (sBranch ω a N) _ hXh (branchSub N a)
    (branchSub_injective N hN a) (fun P ↦ by rw [SuperData.branchSub_eq_subst]) hs0 hσ Y hY I c u
    hu hu0 v f hv hf heq (fun k hk ↦ hF k (by rw [hso] at hk; omega))
  rw [hso, show (1 : ℤ) - N - 1 = -(N : ℤ) by ring, sBranch_coeff _ _ _ hN] at hres
  refine ⟨∑ i ∈ I, c i *
    ((S.embG (branchSub N a) (branchSub_injective N hN a) Y hY ⟨u i, hu i⟩).order : C), ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Derivation.leibniz, hc i hi, Derivation.map_intCast]; simp
  · rw [← hres, map_sum]
    simp only [map_mul, map_intCast]
    have hN0 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp

end Fin

/-- **The residue criterion for a quotient** `f = A(x, y)/B(x, y)` along an unramified branch
`x = a + T` at a place where `a′ = 0` and `x′ = η` (a logarithm): if `B` has order `k` along the
branch with leading coefficient `d`, and `A` no coefficient below `k − 1`, its coefficient there
being `r`, then any Liouville form of `f` with constants of `C` forces `r = ρ η d` for a constant
`ρ` of `C`. -/
theorem residue_quot_log (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (η : C) (hxη : S.x′ = algebraMap C L η)
    (a : K) (ha : a′ = 0) (hη0 : algebraMap C K η ≠ 0)
    (Y : LaurentSeries K) (hY : (S.F.map (branchSub 1 a)).eval Y = 0)
    (Af Bf : C[X][X]) (f : L) (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (hB0 : S.evXY Bf ≠ 0)
    (hfAB : f * S.evXY Bf = S.evXY Af) (k : ℤ)
    (hBk : ((Bf.map (branchSub 1 a)).eval Y).order = k)
    (hAk : ∀ j < k - 1, ((Af.map (branchSub 1 a)).eval Y).coeff j = 0)
    {ι : Type*} (I : Finset ι) (c : ι → C) (hc : ∀ i ∈ I, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : f = v′ + ∑ i ∈ I, algebraMap C L (c i) * ((u i)′ / u i)) :
    ∃ ρ : C, ρ′ = 0 ∧ ((Af.map (branchSub 1 a)).eval Y).coeff (k - 1) =
      algebraMap C K ρ * algebraMap C K η * ((Bf.map (branchSub 1 a)).eval Y).coeff k := by
  classical
  have hω : S.x′ = aeval S.x (Polynomial.C η) := by rw [aeval_C]; exact hxη
  have hgood : a′ ≠ ((Polynomial.C η).map (algebraMap C K)).eval a := by
    rw [Polynomial.map_C, eval_C, ha]; exact Ne.symm hη0
  set φ := S.embG (branchSub 1 a) (branchSub_injective 1 one_pos a) Y hY with hφ
  have hBm : S.evXY Bf ∈ C⟮S.x⟯⟮S.y⟯ := S.evXY_mem Bf
  have hAm : S.evXY Af ∈ C⟮S.x⟯⟮S.y⟯ := S.evXY_mem Af
  have hφB : φ ⟨S.evXY Bf, hBm⟩ = (Bf.map (branchSub 1 a)).eval Y := by
    rw [← S.embG_evT (branchSub 1 a) (branchSub_injective 1 one_pos a) Y hY Bf]
    congr 1
    exact Subtype.ext (S.coe_evT Bf).symm
  have hφA : φ ⟨S.evXY Af, hAm⟩ = (Af.map (branchSub 1 a)).eval Y := by
    rw [← S.embG_evT (branchSub 1 a) (branchSub_injective 1 one_pos a) Y hY Af]
    congr 1
    exact Subtype.ext (S.coe_evT Af).symm
  have hBne : (Bf.map (branchSub 1 a)).eval Y ≠ 0 := by
    rw [← hφB]
    exact (map_ne_zero_iff φ φ.injective).mpr (fun h ↦ hB0 (congrArg Subtype.val h))
  have hmul : φ ⟨f, hf⟩ * (Bf.map (branchSub 1 a)).eval Y = (Af.map (branchSub 1 a)).eval Y := by
    rw [← hφB, ← hφA, ← map_mul]
    congr 1
    exact Subtype.ext hfAB
  obtain ⟨hlow, hlead⟩ := LaurentSeries.quot_coeff (φ ⟨f, hf⟩) _ _ hmul k 1 hBne hBk hAk
  obtain ⟨ρ, hρ, hres⟩ := S.residue_fin (Polynomial.C η) hω hK a hgood 1 one_pos Y hY I c hc u hu
    hu0 v f hv hf heq (fun j hj ↦ hlow j (by exact_mod_cast hj))
  refine ⟨ρ, hρ, ?_⟩
  rw [← hlead]
  simp only [Polynomial.map_C, eval_C, ha, sub_zero, Nat.cast_one, mul_one] at hres
  rw [hφ, hres]

end CurveData

end Curves
