import RischTragerBronstein.Computable.ExpExpTree
import RischTragerBronstein.Computable.PrimTree
import RischTragerBronstein.Elementary.Rescale

/-!
# Tree decisions after a change of variable

`decideExp_spec_subst`, `decideExpExp_spec_subst`: the tree decisions for a tower over `R(u)`
when the derivation of the field is not `d/du` but `d/dx` with `dx/du = c`: the hypotheses are
`c · u′ = 1`, `c · t′ = a′(u) t`, and the integrand is multiplied by the tree of `c`
(`hasElementaryIntegral_rescale_iff`, `Elementary/Rescale.lean`). With `u = x^(1/k)`, `c = k u^(k−1)` this decides
`√x sin x` and `sin √x` in the field `C(√x, exp(i x))`, resp. `C(√x, exp(i √x))`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Tower

open Differential CPoly GenAnti

universe u v

variable {R : Type u} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable {L : Type v} [Field L] [dL : Differential L]

/-- **One exponential, after a change of variable** `dx = c du`. -/
theorem decideExp_spec_subst (h0 : ∀ r : R, r′ = 0) (a : CPoly R) (ha : trim (deriv a) ≠ [])
    (ι : R →+* L) (u t c : L) (hc : c ≠ 0) (hι : ∀ r, (ι r)′ = 0) (hu : c * u′ = 1)
    (ht : c * t′ = eval₂ ι u (derivative (toPoly a)) * t) (h₁ : t ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({u, t} : Set L) ∪ {z : L | z′ = 0}))
    (cs : ℕ → R) (e ec : ME) (hec : ec.ev (envE ι u t cs) = c) :
    HasElementaryIntegral (e.ev (envE ι u t cs)) ↔ decideExp a cs (.mul ec e) = true := by
  let d' : Differential L := rescale dL c
  have hd : ∀ z : L, d'.deriv z = c * dL.deriv z := fun z ↦ rfl
  have hset : {z : L | d'.deriv z = 0} = {z : L | dL.deriv z = 0} := by
    ext z
    change d'.deriv z = 0 ↔ dL.deriv z = 0
    rw [hd, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc, Or.inr⟩
  rw [← hasElementaryIntegral_rescale_iff dL c _ hc]
  have key := @decideExp_spec R _ _ _ _ L _ d' h0 a ha ι u t
    (fun r ↦ by
      change d'.deriv (ι r) = 0
      rw [hd]
      exact mul_eq_zero_of_right _ (hι r))
    hu ht h₁ (by rw [hset]; exact gen) cs (.mul ec e)
  simpa only [ME.ev, hec] using key

/-- **Two exponentials, after a change of variable** `dx = c du`. -/
theorem decideExpExp_spec_subst (h0 : ∀ r : R, r′ = 0) (a₁ a : CPoly R)
    (ha₁ : trim (deriv a₁) ≠ []) (ha : trim (deriv a) ≠ []) (hind : ExpIndZ a₁ a)
    (ι : R →+* L) (u t₁ t₂ c : L) (hc : c ≠ 0) (hι : ∀ r, (ι r)′ = 0) (hu : c * u′ = 1)
    (ht₁ : c * t₁′ = eval₂ ι u (derivative (toPoly a₁)) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : c * t₂′ = eval₂ ι u (derivative (toPoly a)) * t₂) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({u, t₁, t₂} : Set L) ∪ {z : L | z′ = 0}))
    (cs : ℕ → R) (e ec : ME) (hec : ec.ev (envEE ι u t₁ t₂ cs) = c) :
    HasElementaryIntegral (e.ev (envEE ι u t₁ t₂ cs)) ↔
      decideExpExp a₁ a cs (.mul ec e) = true := by
  let d' : Differential L := rescale dL c
  have hd : ∀ z : L, d'.deriv z = c * dL.deriv z := fun z ↦ rfl
  have hset : {z : L | d'.deriv z = 0} = {z : L | dL.deriv z = 0} := by
    ext z
    change d'.deriv z = 0 ↔ dL.deriv z = 0
    rw [hd, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc, Or.inr⟩
  rw [← hasElementaryIntegral_rescale_iff dL c _ hc]
  have key := @decideExpExp_spec R _ _ _ _ L _ d' h0 a₁ a ha₁ ha hind ι u t₁ t₂
    (fun r ↦ by
      change d'.deriv (ι r) = 0
      rw [hd]
      exact mul_eq_zero_of_right _ (hι r))
    hu ht₁ h₁ ht₂ h₂ (by rw [hset]; exact gen) cs (.mul ec e)
  simpa only [ME.ev, hec] using key

/-- **One primitive, after a change of variable** `dx = c du`: `c · t′ = En(u)/Ed(u)`. With the
conic `y² = 1 − x²` parametrised by `u = y/(1 + x)` and `t = asin x` (`c · t′ = −2/(1 + u²)`)
this decides `asin(x)/x`. -/
theorem decidePrim_spec_subst (h0 : ∀ r : R, r′ = 0) (En Ed : CPoly R)
    (Iη : CPoly.RationalIntegral R) (hcη : CPoly.rationalCheck En Ed Iη = true)
    (hη0 : CPoly.isZero Iη.r = false) (ι : R →+* L) (u t c : L) (hc : c ≠ 0)
    (hι : ∀ r, (ι r)′ = 0) (hu : c * u′ = 1)
    (ht : c * t′ = eval₂ ι u (toPoly En) / eval₂ ι u (toPoly Ed))
    (gen : ∀ z : L, z ∈ Subfield.closure (({u, t} : Set L) ∪ {z : L | z′ = 0}))
    (cs : ℕ → R) (e ec : ME) (hec : ec.ev (envE ι u t cs) = c) :
    HasElementaryIntegral (e.ev (envE ι u t cs)) ↔
      decidePrim En Ed Iη cs (.mul ec e) = true := by
  let d' : Differential L := rescale dL c
  have hd : ∀ z : L, d'.deriv z = c * dL.deriv z := fun z ↦ rfl
  have hset : {z : L | d'.deriv z = 0} = {z : L | dL.deriv z = 0} := by
    ext z
    change d'.deriv z = 0 ↔ dL.deriv z = 0
    rw [hd, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc, Or.inr⟩
  rw [← hasElementaryIntegral_rescale_iff dL c _ hc]
  have key := @decidePrim_spec R _ _ _ _ L _ d' h0 En Ed Iη hcη hη0 ι u t
    (fun r ↦ by
      change d'.deriv (ι r) = 0
      rw [hd]
      exact mul_eq_zero_of_right _ (hι r))
    hu ht (by rw [hset]; exact gen) cs (.mul ec e)
  simpa only [ME.ev, hec] using key

end Tower
