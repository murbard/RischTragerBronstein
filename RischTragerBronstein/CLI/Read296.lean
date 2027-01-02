import RischTragerBronstein.Mixed.ReadCplx296

/-!
# (a296) A reading proved at a point `p + q i`: the part of the tool

`a290Point` (a290) searches a rational point at which `Uni.R290.read_real` applies, with real
enclosures. When it finds none (`CLI/Read290.lean`, `a290ReadS`), `a296Point` searches among
Gaussian-rational points (and a few more real ones) with the checkers of
`Mixed/ReadCplx296.lean`: the reading without a point `Uni.C296.rdZ`, and `Uni.C296.goodWC`
(enclosures in discs). `a296Point_spec` is the statement the tag cites. Nothing here decides:
only the tag depends on it.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open Uni Uni.RM Uni.GE Uni.HR Uni.C296

/-- The number of constructors (the gate on the size; no part of a theorem). -/
def a296Size : UE → ℕ
  | .x => 1
  | .cst _ => 1
  | .add a b => a296Size a + a296Size b + 1
  | .mul a b => a296Size a + a296Size b + 1
  | .neg a => a296Size a + 1
  | .inv a => a296Size a + 1
  | .root _ a => a296Size a + 1
  | .log a => a296Size a + 1
  | .atan a => a296Size a + 1
  | .exp a => a296Size a + 1

/-- The candidate points `p + q i`: first points off the real line (a square root of a radicand
negative on the whole real line is on its cut at every real point), then real points close to
`0` (a radicand positive on a short interval only). -/
def a296Pts : List (ℚ × ℚ) :=
  [(0, 1), (0, 1 / 2), (1 / 2, 1), (0, 2), (-1 / 2, 1), (1, 1), (0, -1), (1 / 3, 3 / 2),
    (-1, 1 / 2), (0, 3), (-1 / 10, 0), (1 / 20, 0), (-1 / 20, 0), (-1 / 5, 0), (1 / 4, 0),
    (-1 / 4, 0), (-1, 0), (7 / 10, 0)]

/-- **The search for a point** `p + q i` at which the reading `b` is proved to be the function
of the typed expression `a`: the reading has no logarithm of a constant, `Uni.C296.rdZ` passes
between the input read through Euler's formulas and `b`, both are good there
(`Uni.C296.goodWC`). -/
def a296Point (a : UE) (b : UE) : Option (ℚ × ℚ) :=
  if R290.noCLog b && decide (a296Size b ≤ 4000) && rdZ a b then
    a296Pts.find? fun pq ↦ goodWC pq.1 pq.2 a && goodWC pq.1 pq.2 b
  else none

/-- **What a value of `a296Point` proves** (`Uni.C296.read_cplx`): for a decider `D` proved
`UOK` that answers `ans` on the reading `b`, `ans = true` iff the germ at `z₀ = p + q i` of the
function typed has an elementary integral over the differential field generated over `ℂ` by the
germs of `x` and of the nodes of the input read through Euler's formulas; and the function
typed (`UET.fv a`) is the function of `b` on a neighbourhood of `z₀`. -/
theorem a296Point_spec {D : UE → Option Bool} (hD : UOK D) {a : UET} {b : UE} {ans : Bool}
    {pq : ℚ × ℚ} (h : D b = some ans) (hp : a296Point a.toUE b = some pq) :
    (ans = true ↔ HasElementaryIntegral (gR (toC pq.1 pq.2) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (toC pq.1 pq.2)] fv ov0 b := by
  unfold a296Point at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  exact read_cplx hD h hc.2 (goodWC_spec _ h'.1) (goodWC_spec _ h'.2) hc.1.1

/-- A rational number as text. -/
def a296Q (q : ℚ) : String :=
  if q.den = 1 then toString q.num else toString q.num ++ "/" ++ toString q.den

/-- The point `p + q i` as text. -/
def a296Z (pq : ℚ × ℚ) : String :=
  if pq.2 = 0 then a296Q pq.1
  else if pq.1 = 0 then (if pq.2 = 1 then "i" else if pq.2 = -1 then "-i" else
    a296Q pq.2 ++ "*i")
  else a296Q pq.1 ++ (if pq.2 < 0 then " - " else " + ") ++
    (if |pq.2| = 1 then "i" else a296Q |pq.2| ++ "*i")

/-- **The end of a tag whose reading is proved at `p + q i`** (`a296Point` gave the point);
`thm`: the theorem `UOK` of the decider of the tag. -/
def a296Tag (pq : ℚ × ℚ) (thm : String) : String :=
  "; for the functions near z0 = " ++ a296Z pq ++ (if pq.2 = 0 then "" else " (no real " ++
    "candidate point passes the checks: a point off the real line)") ++
    ": the read expression is, on a " ++
    "neighbourhood of z0, the function of the integrand printed above, with the complex exp, " ++
    "sin, cos and the principal branches of log, atan and the roots (Uni.RM.UET.fv of its " ++
    "tree, constructor by constructor; Uni.C296.rdZ, rdZ_spec: a structural check that holds " ++
    "at every point, sin a = (t - 1/t)/(2i), cos a = " ++
    "(t + 1/t)/2 with t = exp(i a) by Uni.RM.UET.fv_toUE, exp(k b) against a power of exp(b) " ++
    "by a polynomial identity of the arguments, exp(-b) against 1/exp(b)); that integrand read " ++
    "through Euler's formulas and the read expression pass Uni.C296.goodWC at z0 (enclosures " ++
    "of the values in discs with rational centres and radii, Uni.C296.gkC_good: every root " ++
    "and logarithm has its argument off the cut there) and the read expression has no " ++
    "logarithm of a constant, so that no " ++
    "transcendence statement is used: by Uni.C296.read_cplx with " ++ thm ++ " " ++
    "(RTB.CLI.a296Point_spec) the verdict is the truth about the germ at z0 of that " ++
    "function, over the differential field generated over C by the germs at z0 of x and of " ++
    "the nodes of that integrand read through Euler's formulas"

/-- The tag end for the input read through Euler's formulas `a` and the reading `b` (empty
when no point is found). -/
def a296ReadS (a : UE) (b : UE) (thm : String) : String :=
  match a296Point a b with
  | some pq => a296Tag pq thm
  | none => ""

/-- **`Good` at a rational point, by real intervals or by discs** (for the routes whose theorem
takes `Good` at a rational point: a logarithm or a root of an expression in `exp(i x)` that is
real at the point has no real enclosure in `Uni.RM.gk`). -/
def a296GW (t : ℚ) (e : UE) : Bool := goodW t e || goodWC t 0 e

theorem a296GW_spec {t : ℚ} {e : UE} (h : a296GW t e = true) : Good (t : ℂ) ov0 e := by
  unfold a296GW at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact goodW_spec _ h
  · exact goodWC_real h

end RTB.CLI
