import RischTragerBronstein.Mixed.DepBuild274
import RischTragerBronstein.Mixed.RealModel

/-!
# A decision on the rewritten dependent nodes is the decision for the input function (a274)

`Uni.DR.depRead e = some r` rewrites the dependent exponentials and logarithms of `e`
(`Mixed/DepBuild274.lean`), the rewriting an identity of the functions near the rational point
`r.t` (`Uni.DR.depRead_hei`, no axiom). Here the decision of a decider proved correct in every
realization (`Uni.RM.UOK`) on the reading `r.out` is transferred to the function typed:

* `dep_real`: `D r.out = some ans` gives `ans = true ↔ HasElementaryIntegral (gR r.t ov0 e)`.
* `dep_real_as`: the same for the printed reading parsed back (same canonical form).
* `depDecide D e`, `depDecide_real`: the same as one decider.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel` (through
the transcendence clause of `Realizes` in the field of the functions, `Uni.RM.realizes_R`, as
every `_real` theorem). The module is listed in `schanuelModules` of
`scripts/audit/Axioms.lean`; no decider depends on it.
-/

open Differential

namespace Uni.DR

open Uni.RM

/-- **A decision on the reading is the decision for the input function.** -/
theorem dep_real {D : UE → Option Bool} (hD : UOK D) {e : UE} {r : DepOut} {ans : Bool}
    (hr : depRead e = some r) (h : D r.out = some ans) :
    Good (r.t : ℂ) ov0 e ∧ (ans = true ↔ HasElementaryIntegral (gR (r.t : ℂ) ov0 e)) := by
  obtain ⟨hg, hg', hiff⟩ := depRead_hei hr
  exact ⟨hg, (uok_real hD h _ _ hg').trans hiff.symm⟩

/-- The decider `D` after the rewriting of the dependent nodes. -/
def depDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  (depRead e).bind fun r ↦ D r.out

/-- **`depDecide D` decides the function typed**, at a rational point where the expression is
good: `D` any decider proved correct in every realization. -/
theorem depDecide_real {D : UE → Option Bool} (hD : UOK D) {e : UE} {ans : Bool}
    (h : depDecide D e = some ans) :
    ∃ t : ℚ, Good (t : ℂ) ov0 e ∧
      (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e)) := by
  unfold depDecide at h
  obtain ⟨r, hr, hD'⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨r.t, dep_real hD hr hD'⟩

/-- **A decision on the printed reading parsed back** (`e₂`, with the canonical form of the
reading and good at the point) **is the decision for the input function.** -/
theorem dep_real_as {D : UE → Option Bool} (hD : UOK D) {e e₂ : UE} {r : DepOut} {ans : Bool}
    (hr : depRead e = some r) (hc : canon e₂ = canon r.out)
    (hg₂ : goodChk [] r.t e₂ = true) (h : D e₂ = some ans) :
    Good (r.t : ℂ) ov0 e ∧ (ans = true ↔ HasElementaryIntegral (gR (r.t : ℂ) ov0 e)) := by
  obtain ⟨hg, hg', hiff⟩ := depRead_hei_as hr hc hg₂
  exact ⟨hg, (uok_real hD h _ _ hg').trans hiff.symm⟩

end Uni.DR
