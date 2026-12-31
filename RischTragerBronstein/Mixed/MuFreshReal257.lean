/-
(a257) **The decision on a reading with a placeholder constant is the decision for the input.**

`Mixed/MuFresh257.lean` proves, without any axiom, that an input `u0` and its reading `ue` with
the placeholder node `μ = US.mu η` (checked by `Uni.MF257.muChkG`: `μ` fresh in `u0`, `u0`
equal by `Uni.HR.feq` to `ue` with `μ` replaced by an expression of its value, both good at a
rational point `t`) have an elementary integral together. Here the real-model theorems of
`Mixed/MuTransc.lean` are transferred to the input:

* **`uoks_expRat_input`** — `μ = exp(h₀)`, `h₀ ≠ 0` rational (`Uni.RM.uoks_real_expRat`);
* **`uoks_sqrt_input`** — `μ = exp(i (a + b √m))` (`Uni.RM.uoks_real_sqrt`);
* **`uoks2_sqrt_input`** — two placeholders `μⱼ = exp(i cⱼ √aⱼ)` (`Uni.RM.uoks2_real_sqrt`,
  the check `Uni.MF257.muChk2`; library only, not yet called by the tool).

In both, the answer of a decider proved `UOKS η` on the reading is the decision for the input
as a function near `t`, and the function of the input under the override is its function in
the canonical model.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel`
(Hermite–Lindemann: a real-model module, listed in `schanuelModules`; no decider here).
-/
import RischTragerBronstein.Mixed.MuTransc
import RischTragerBronstein.Mixed.MuFresh2_257
import RischTragerBronstein.Mixed.RealModelTrig

open Filter Topology Differential

namespace Uni.MF257

open Uni.RM Uni.GE Uni.HR Uni.CR179

/-- **The decision on a reading with `μ = exp(h₀)` is the decision for the input**: `D` proved
`UOKS η`, `h₀ ≠ 0` rational (Hermite–Lindemann), the reading checked by `muChk`. The function
of the input under the override is its function in the canonical model (second part). -/
theorem uoks_expRat_input {η : ℚ} {D : UE → Option Bool} (hD : UOKS η D) {ue u0 : UE}
    {ans : Bool} (h : D ue = some ans) {t h₀ : ℚ} (hm : US.mu η ∈ ue.nodes) (h0 : h₀ ≠ 0)
    (hchk : muChk η h₀ t u0 ue = true) :
    (ans = true ↔
        HasElementaryIntegral (gR (t : ℂ) (ov1 (US.mu η) (Complex.exp (h₀ : ℂ))) u0)) ∧
      fv (ov1 (US.mu η) (Complex.exp (h₀ : ℂ))) u0 = fv ov0 u0 := by
  obtain ⟨h1, hg, h2⟩ := input_of_muChkG (Complex.exp_ne_zero _) (fv_nuExp h₀) hchk
  exact ⟨(uoks_real_expRat hD h (t : ℂ) _ hg hm h0 (ov1_self _ _)).trans h1.symm, h2⟩

/-- **The decision on a reading with `μ = exp(i (a + b √m))` is the decision for the input**
(`Uni.RM.uoks_real_sqrt`; the reading checked by `muChkG` with `ν = nuSqrt a b m`). -/
theorem uoks_sqrt_input {η : ℚ} {D : UE → Option Bool} (hD : UOKS η D) {ue u0 : UE}
    {ans : Bool} (h : D ue = some ans) {t a b m : ℚ} (hm : US.mu η ∈ ue.nodes) (hm0 : 0 ≤ m)
    (hsq : Nat.sqrt m.num.natAbs * Nat.sqrt m.num.natAbs ≠ m.num.natAbs ∨
      Nat.sqrt m.den * Nat.sqrt m.den ≠ m.den) (hab : a ≠ 0 ∨ b ≠ 0)
    (hchk : muChkG η (nuSqrt a b m) t u0 ue = true) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) (ov1 (US.mu η)
        (Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ) * (Real.sqrt m : ℂ))))) u0)) ∧
      fv (ov1 (US.mu η)
        (Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ) * (Real.sqrt m : ℂ))))) u0 = fv ov0 u0 := by
  obtain ⟨h1, hg, h2⟩ := input_of_muChkG (Complex.exp_ne_zero _) (fv_nuSqrt a b hm0) hchk
  exact ⟨(uoks_real_sqrt hD h (t : ℂ) _ hg hm hm0 hsq hab (ov1_self _ _)).trans h1.symm, h2⟩

/-- **The decision on a reading with two placeholders `μⱼ = exp(i cⱼ √aⱼ)` is the decision for
the input** (`Uni.RM.uoks2_real_sqrt`; the reading checked by `muChk2` with `νⱼ = nuI cⱼ aⱼ`). -/
theorem uoks2_sqrt_input {η₁ η₂ : ℚ} {D : UE → Option Bool} (hD : UOKS2 η₁ η₂ D) {ue u0 : UE}
    {ans : Bool} (h : D ue = some ans) {t : ℚ} (hη : η₁ ≠ η₂) (hm₁ : US.mu η₁ ∈ ue.nodes)
    (hm₂ : US.mu η₂ ∈ ue.nodes) (a b : ℕ) (c₁ c₂ : ℚ) (hab : ¬ IsSquare (a * b))
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hchk : muChk2 η₁ η₂ (nuI c₁ a) (nuI c₂ b) t u0 ue = true) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) (ov2 (US.mu η₁)
        (Complex.exp (Complex.I * ((c₁ : ℂ) * (Real.sqrt a : ℂ)))) (US.mu η₂)
        (Complex.exp (Complex.I * ((c₂ : ℂ) * (Real.sqrt b : ℂ))))) u0)) ∧
      fv (ov2 (US.mu η₁) (Complex.exp (Complex.I * ((c₁ : ℂ) * (Real.sqrt a : ℂ)))) (US.mu η₂)
        (Complex.exp (Complex.I * ((c₂ : ℂ) * (Real.sqrt b : ℂ))))) u0 = fv ov0 u0 := by
  obtain ⟨h1, hg, h2⟩ := input_of_muChk2 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (fv_nuI c₁ a) (fv_nuI c₂ b) hchk
  have hne : US.mu η₂ ≠ US.mu η₁ := by
    intro he
    apply hη
    simpa [US.mu] using he.symm
  refine ⟨(uoks2_real_sqrt hD h (t : ℂ) _ hg hm₁ hm₂ a b c₁ c₂ hab hc₁ hc₂ ?_ ?_).trans h1.symm, h2⟩
  · simp [ov2]
  · simp [ov2, hne]

end Uni.MF257
