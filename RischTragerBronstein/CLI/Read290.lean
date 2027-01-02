import RischTragerBronstein.Mixed.ReadReal290
import RischTragerBronstein.Mixed.UnifiedConst
import RischTragerBronstein.Mixed.UnifiedExactNZ
import RischTragerBronstein.CLI.Read296

/-!
# (a290, round 15) The reading through Euler's formulas as a proved reading: the part of the tool

The routes of `CLI/Parse.lean` that read the sines and cosines of the input as exponentials
(`PE.trigNestUE`, `PE.toUEtrig`) and run a decider proved `Uni.UOK` on the result call
`a290Point` after the decider has answered: the input as the typed expression `a : Uni.RM.UET`
(`PE.toUET`, the tree of the parser constructor by constructor), the reading `b`. A value `t` is a
rational point at which the checkers of `Uni.R290.read_real` pass; `a290Point_spec` is the
statement the tag cites. Nothing here decides: only the tag depends on it.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open Uni Uni.RM Uni.GE Uni.HR

/-- Does the expression contain the node `i = root(-1, 2)`? (Then its value has no real
enclosure in `Uni.RM.gk`; the gate below, no part of a theorem.) -/
def a290HasI : UE → Bool
  | .x => false
  | .cst _ => false
  | .add a b => a290HasI a || a290HasI b
  | .mul a b => a290HasI a || a290HasI b
  | .neg a => a290HasI a
  | .inv a => a290HasI a
  | .log a => a290HasI a
  | .atan a => a290HasI a
  | .exp a => a290HasI a
  | .root n a => decide (UE.root n a = UT.kap) || a290HasI a

/-- The depth of nested exponentials of arguments with a real enclosure (the gate of the point
checks: the rational enclosures of `exp(exp(…))` are astronomically large; the tool's cost, no
part of a theorem). -/
def a290Depth : UE → ℕ
  | .x => 0
  | .cst _ => 0
  | .add a b => max (a290Depth a) (a290Depth b)
  | .mul a b => max (a290Depth a) (a290Depth b)
  | .neg a => a290Depth a
  | .inv a => a290Depth a
  | .root _ a => a290Depth a
  | .log a => a290Depth a
  | .atan a => a290Depth a
  | .exp a => a290Depth a + (if a290HasI a then 0 else 1)

/-- The number of constructors (the gate on the size; no part of a theorem). -/
def a290Size : UE → ℕ
  | .x => 1
  | .cst _ => 1
  | .add a b => a290Size a + a290Size b + 1
  | .mul a b => a290Size a + a290Size b + 1
  | .neg a => a290Size a + 1
  | .inv a => a290Size a + 1
  | .root _ a => a290Size a + 1
  | .log a => a290Size a + 1
  | .atan a => a290Size a + 1
  | .exp a => a290Size a + 1

/-- The candidate points. -/
def a290Pts : List ℚ :=
  [1 / 2, 1 / 3, 2, 3 / 2, 1 / 5, 3, 1 / 10, 5, -1 / 2, -2, 9 / 10, 1 / 100]

/-- (a292) The candidate points for nested exponentials of depth 2 and 3: small arguments, where
the rational enclosures of `exp(exp(…))` stay small (the tool's cost, no part of a theorem). -/
def a292PtsDeep : List ℚ :=
  [-1 / 2, 1 / 10, -2, 1 / 100, 1 / 5, 1 / 3, 1 / 2]

/-- The candidate points for the typed expression `a` and the reading `b`: by the depth of the
nested exponentials (above depth 3: none). -/
def a290Cands (a : UET) (b : UE) : List ℚ :=
  if a290Depth a.toUE ≤ 1 ∧ a290Depth b ≤ 1 then a290Pts
  else if a290Depth a.toUE ≤ 3 ∧ a290Depth b ≤ 3 then a292PtsDeep
  else []

/-- **The search for a point** at which the reading `b` is proved to be the function of the typed
expression `a`: the reading has no logarithm of a constant, `Uni.R290.rd` passes between the
input read through Euler's formulas and `b`, both are good (`Uni.HR.goodW`). (a292) Nested
exponentials of depth 2 and 3 are tried at the points `a292PtsDeep`. -/
def a290Point (a : UET) (b : UE) : Option ℚ :=
  if R290.noCLog b && decide (a290Size b ≤ 4000) then
    (a290Cands a b).find? fun t ↦ R290.rd t a.toUE b && goodW t a.toUE && goodW t b
  else none

/-- **What a value of `a290Point` proves** (`Uni.R290.read_real`): for a decider `D` proved
`UOK` that answers `ans` on the reading `b`, `ans = true` iff the germ at `t` of the function
typed has an elementary integral over the differential field generated over `ℂ` by the germs of
`x` and of the nodes of the input read through Euler's formulas; and the function typed
(`UET.fv a`) is the function of `b` on a neighbourhood of `t`. -/
theorem a290Point_spec {D : UE → Option Bool} (hD : UOK D) {a : UET} {b : UE} {ans : Bool}
    {t : ℚ} (h : D b = some ans) (hp : a290Point a b = some t) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 b := by
  unfold a290Point at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  exact R290.read_real hD h h'.1.1 (goodW_spec _ h'.1.2) (goodW_spec _ h'.2) hc.1

/-- **`Uni.uRun0 c` is a decider proved `UOK`** (`Uni.uRun0_spec`), for every certificate. -/
theorem a290_uRun0_ok (c : UCert0) : UOK (uRun0 c) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uRun0_spec c e ans h hC hconst x ρ hx hR hG

/-- The route of `Uni.exAntiFindN` as a decider: `some true` when an antiderivative is found. -/
def a290ExD (e : UE) : Option Bool := (exAntiFindN e).map fun _ ↦ true

/-- **`a290ExD` is a decider proved `UOK`**: an antiderivative found by `Uni.exAntiFindN` has the
expression as its derivative in every differential field realizing the nodes
(`Uni.exAntiFindN_deriv`), so the value of the expression has an elementary integral
(`hasElementaryIntegral_of_deriv`). -/
theorem a290_exAnti_ok : UOK a290ExD :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦ by
    unfold a290ExD at h
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := exAntiFindN_deriv x ρ e F hR hx hF
    exact ⟨fun _ ↦ hd ▸ hasElementaryIntegral_of_deriv _, fun _ ↦ rfl⟩

/-- A rational number as text. -/
def a290Q (q : ℚ) : String :=
  if q.den = 1 then toString q.num else toString q.num ++ "/" ++ toString q.den

/-- **The end of a tag whose reading is proved** (`a290Point` gave the point `t`); `thm`: the
theorem `UOK` of the decider of the tag. -/
def a290Tag (t : ℚ) (thm : String) : String :=
  "; for the functions near z0 = " ++ a290Q t ++ ": the read expression is, on a " ++
    "neighbourhood of z0, the function of the integrand printed above, with the complex exp, " ++
    "sin, cos and the principal branches of log, atan and the roots (Uni.RM.UET.fv of its " ++
    "tree, constructor by constructor; Uni.R290.rd, rd_spec: a structural check, sin a = " ++
    "(t - 1/t)/(2i), cos a = " ++
    "(t + 1/t)/2 with t = exp(i a) by Uni.RM.UET.fv_toUE, exp(k b) against a power of exp(b) " ++
    "by a polynomial identity of the arguments, exp(-b) against 1/exp(b)); that integrand read " ++
    "through Euler's formulas and the read expression pass Uni.HR.goodW at z0 (rational " ++
    "enclosures) and the read expression has no logarithm of a constant, so that no " ++
    "transcendence statement is used: by Uni.R290.read_real with " ++ thm ++ " " ++
    "(RTB.CLI.a290Point_spec) the verdict is the truth about the germ at z0 of that " ++
    "function, over the differential field generated over C by the germs at z0 of x and of " ++
    "the nodes of that integrand read through Euler's formulas"

/-- The tag end for the typed expression `a` and the reading `b` (empty when no point is
found: the tag then keeps its wording "on the read expression"). (a296) When no rational
point passes the real checkers, `a296ReadS`: the checkers of `Mixed/ReadCplx296.lean` at
points `p + q i` (`RTB.CLI.a296Point_spec`). -/
def a290ReadS (a : UET) (b : UE) (thm : String) : String :=
  match a290Point a b with
  | some t => a290Tag t thm
  | none => a296ReadS a.toUE b thm

end RTB.CLI
