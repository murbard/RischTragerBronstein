import RischTragerBronstein.Computable.Tree2All
import RischTragerBronstein.Elementary.Rescale

/-!
# One hyperexponential, after a change of variable

`decideHexp_spec_subst`: the tree decision for `R(u)(t)`, `t` hyperexponential over `R(u)`, when
the derivation of the field is `d/dx` with `dx/du = c`: `c · u′ = 1`, `c · t′ = (Gn/Gd)(u) · t`,
and the integrand is multiplied by the tree of `c` (`hasElementaryIntegral_rescale_iff`).

With `u = tan(x/2)`, `c = 2/(1 + u²)` and `t = exp(sin x) = exp(2u/(1 + u²))` this decides
`exp(sin x)`, `cos x · exp(1/sin x)` in the field `C(tan(x/2), exp(sin x))`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Tower

open Differential CPoly GenAnti

universe u

variable {R : Type u} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type u} [Field L] [dL : Differential L]

/-- **One hyperexponential, after a change of variable** `dx = c du`. -/
theorem decideHexp_spec_subst (h0 : ∀ r : R, r′ = 0) (Gn Gd μ : CPoly R)
    (hcert : (Tower2Spec.hyperexp Gn Gd μ).certs = true)
    (ι : R →+* L) (u t c : L) (hc : c ≠ 0) (hι : ∀ r, (ι r)′ = 0) (hu : c * u′ = 1)
    (ht : c * t′ = eval₂ ι u (toPoly Gn) / eval₂ ι u (toPoly Gd) * t) (h₁ : t ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({u, t} : Set L) ∪ {z : L | z′ = 0}))
    (cs : ℕ → R) (e ec : ME) (hec : ec.ev (envE ι u t cs) = c) :
    HasElementaryIntegral (e.ev (envE ι u t cs)) ↔
      decide2 (.hyperexp Gn Gd μ) cs (.mul ec e) = true := by
  let d' : Differential L := rescale dL c
  have hd : ∀ z : L, d'.deriv z = c * dL.deriv z := fun z ↦ rfl
  have hset : {z : L | d'.deriv z = 0} = {z : L | dL.deriv z = 0} := by
    ext z
    change d'.deriv z = 0 ↔ dL.deriv z = 0
    rw [hd, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc, Or.inr⟩
  rw [← hasElementaryIntegral_rescale_iff dL c _ hc]
  have key := @decideHexp_spec R _ _ _ _ _ _ L _ d' h0 Gn Gd μ hcert ι u t
    (fun r ↦ by
      change d'.deriv (ι r) = 0
      rw [hd]
      exact mul_eq_zero_of_right _ (hι r))
    hu ht h₁ (by rw [hset]; exact gen) cs (.mul ec e)
  simpa only [ME.ev, hec] using key

end Tower
