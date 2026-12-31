import RischTragerBronstein.Mixed.FunSemRel277
import RischTragerBronstein.Mixed.RealModel

/-!
# `fsDecide` decides the functions (a277)

`fsDecide_spec` (`Mixed/FunSem.lean`) holds in every differential field realizing the nodes
under `ExpLogRel`, `LogHomRel`, `LogExpRel`. In the field `RF z₀ ov0 e` of the functions the
three relations are theorems (`Uni.FR.expLogRel_R`, `logHomRel_R`, `logExpRel_R`,
`Mixed/FunSemRel277.lean`, no axiom) at a point `z₀` good for `e` where the arguments of the
logarithm nodes of `e` have positive real values (`LogPos`) and the `g` of the nodes
`log(exp g)` real values (`ExpReal`). Hence:

* `fsRun_real`, **`fsDecide_real`**: the answer is the truth about the elementary integrability
  of the function of `e` near such a point;
* `fsDecide_posAt`: at a real point `t` good for `e` with `Uni.RM.PosAt t e`;
* `fsDecide_pt`: at the rational point found by `Uni.FR.fsPt` (checked by `Uni.RM.goodChk` and
  `Uni.FR.fsPosChk`, rational enclosures).

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel` — the last
only through the transcendence clause of `Realizes` in the field of the functions
(`Uni.RM.realizes_R`), as for every `_real` theorem. The module is listed in `schanuelModules`
of `scripts/audit/Axioms.lean`; no decider depends on it.
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.style.longLine false

noncomputable section

namespace Uni.FR

open Uni.RM Uni.GE UE

variable {z₀ : ℂ}

/-- **`fsRun` decides the functions**, for every correct `D` and every plan. -/
theorem fsRun_real {D : UE → Option Bool} (hD : UOK D) {Pl : FSPlan} {e : UE} {ans : Bool}
    (h : fsRun D Pl e = some ans) (hg : Good z₀ ov0 e) (hp : LogPos z₀ e)
    (hr : ExpReal z₀ e) : ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact fsRun_spec D hD Pl e ans h (K' := ℂ) (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e)
    (ρR _ ov0 e) (xR_deriv e) (realizes_R e hg) (expLogRel_R e hg) (logHomRel_R e hg hp)
    (logExpRel_R e hg hr) (gen_R e hg)

/-- **`fsDecide` decides the functions** (`ExpLogRel`, `LogHomRel`, `LogExpRel` proved): at a
point `z₀` good for `e` where the arguments of the logarithm nodes of `e` have positive real
values and the `g` of its nodes `log(exp g)` real values, the answer is the truth about the
elementary integrability of the function of `e` (its germ at `z₀`), in the differential field
generated over `ℂ` by the germs of `z` and of the node functions. -/
theorem fsDecide_real (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) {e : UE} {ans : Bool}
    (h : fsDecide search cert e = some ans) (hg : Good z₀ ov0 e) (hp : LogPos z₀ e)
    (hr : ExpReal z₀ e) : ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact fsDecide_spec search cert e ans h (K' := ℂ) (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e)
    (ρR _ ov0 e) (xR_deriv e) (realizes_R e hg) (expLogRel_R e hg) (logHomRel_R e hg hp)
    (logExpRel_R e hg hr) (gen_R e hg)

/-- **`fsDecide` at a real point** good for `e` where the arguments of the logarithms and of the
roots are positive (`Uni.RM.PosAt`). -/
theorem fsDecide_posAt (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) {e : UE} {ans : Bool} {t : ℝ}
    (h : fsDecide search cert e = some ans) (hg : Good (t : ℂ) ov0 e) (hp : PosAt t e) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  fsDecide_real search cert h hg (logPos_of_posAt hp) (expReal_of_posAt hp)

/-- **`fsDecide` at the point found by `fsPt`** (the checks `Uni.RM.goodChk` and `fsPosChk`
passed there). -/
theorem fsDecide_pt (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) {e : UE} {ans : Bool} {t : ℚ}
    (h : fsDecide search cert e = some ans) (ht : fsPt e = some t) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) := by
  obtain ⟨hg, hp, hr⟩ := fsPt_spec ht
  exact fsDecide_real search cert h hg hp hr

end Uni.FR
