import RischTragerBronstein.Mixed.UnifiedIndepNZ

/-!
# (a217) The proposals of the ansatz `AP.propOf`, computed once for the checks that share them

`apRun`, `apRunC`, `apDepRun`, `apDepRunC` each run `AP.propOf` (linear algebra modulo a prime
at random points of the curve: the whole cost when no proposal passes) on every stage and hand
the proposal to their own check. The command line tries them one after the other on the same
expression (`a143Text`), so an input that none decides paid the proposals two to four times.
Here the proposals are a list of thunks (`apProps`, each evaluated at most once) and the four
searches take it as an argument; `apRunS_eq`, `apRunCS_eq`, `apDepRunS_eq`, `apDepRunCS_eq`:
they are the four functions, so every theorem about those applies to the values printed.
-/

namespace Uni

open UE

/-- **The proposals of the stages of the ansatz**, each computed at most once. -/
def apProps (e : UE) : List (Thunk (Option (UE × List (ℚ × UE)))) :=
  let St := AP.stagesOf e
  St.2.map fun ts ↦ Thunk.mk fun _ ↦ AP.propOf e St.1 ts

/-- `apRun` on given proposals. -/
def apRunS (P : List (Thunk (Option (UE × List (ℚ × UE))))) (e : UE) :
    Option (Bool × Option (ℚ × UE × List (ℚ × UE))) :=
  P.findSome? fun t ↦ t.get.bind fun FL ↦ apAntiOf FL e

/-- `apRunC` on given proposals. -/
def apRunCS (P : List (Thunk (Option (UE × List (ℚ × UE))))) (e : UE) :
    Option (ℚ × UE × List (ℚ × UE)) :=
  P.findSome? fun t ↦ t.get.bind fun FL ↦ (IND.rtQC e FL.1 FL.2).map fun q ↦ (q, FL.1, FL.2)

/-- **`apRunS` on the proposals of the expression is `apRun`.** -/
theorem apRunS_eq (e : UE) : apRunS (apProps e) e = apRun e := by
  unfold apRunS apProps apRun
  rw [List.findSome?_map]
  rfl

/-- **`apRunCS` on the proposals of the expression is `apRunC`.** -/
theorem apRunCS_eq (e : UE) : apRunCS (apProps e) e = apRunC e := by
  unfold apRunCS apProps apRunC
  rw [List.findSome?_map]
  rfl

/-- `apDepRun` on given proposals (of the normal form). -/
def apDepRunS (P : List (Thunk (Option (UE × List (ℚ × UE))))) (e : UE) : Option Bool :=
  if depOK e then (apRunS P (normDep e)).map (·.1) else none

/-- `apDepRunC` on given proposals (of the normal form). -/
def apDepRunCS (P : List (Thunk (Option (UE × List (ℚ × UE))))) (e : UE) : Option Bool :=
  if depOK e then (apRunCS P (normDep e)).map fun _ ↦ true else none

/-- **`apDepRunS` on the proposals of the normal form is `apDepRun`.** -/
theorem apDepRunS_eq (e : UE) : apDepRunS (apProps (normDep e)) e = apDepRun e := by
  unfold apDepRunS apDepRun normDepRun
  rw [apRunS_eq]

/-- **`apDepRunCS` on the proposals of the normal form is `apDepRunC`.** -/
theorem apDepRunCS_eq (e : UE) : apDepRunCS (apProps (normDep e)) e = apDepRunC e := by
  unfold apDepRunCS apDepRunC normDepRun apRunCD
  rw [apRunCS_eq]

end Uni
