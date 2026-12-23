import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.PowVar206

/-!
# (a206) A root of `x` as the variable, before every mode

`a206Pre` is applied by `Main.answer` after a196's readings, in every mode. An algebraic input
(only roots as nodes) with roots `x^{1/n}` of `x` alone beside other roots containing `x`
(survey194 o015: `x^{1/3}/(1 − 3x^{3/2})^{1/6}`, a tower of two radicals over `ℚ(x)`) is read in
`t = x^{1/L}`, `L` the least common multiple of the orders: `x = t^L`, `dx = L t^{L−1} dt`, each
`x^{1/n}` is `t^{L/n}` near a positive real point (`Uni.PW.powRead`), and the read integrand has
one radical fewer (`6 t⁷ (1 − 3t⁹)^{−1/6}`: one radical over `ℚ(t)`).

At a positive rational `t₀` where `Uni.RM.goodChk` passes on the substituted expression and on
the reading, `∫ f(x) dx` is elementary at `t₀^L` iff `∫ g(t) dt` is at `t₀`, each over the
differential field of the germs of its own node functions (`Uni.PW.hei_powRead`,
`Mixed/PowVar206.lean`: the germ map of `y ↦ y^L`, the root step `ρ₀ = (u/w)^{1/L} z`, the
derivation rescaled by `L y^{L−1}`). The read expression is printed, parsed back and checked
against the printed tree (`peGuard`) and against `L t^{L−1} f(t^L)` at positive sample points.
-/

namespace RTB.CLI

open Uni Uni.RM Uni.PW
open RTB.NumEval (CF agree)

/-- (a206) The orders `n ≥ 2` of the roots `root(x, n)` of `x` alone among the nodes. -/
def a206XOrds (e : UE) : List ℕ :=
  (e.nodes.filterMap fun (s : UE) ↦
    match s with
    | .root n .x => if 2 ≤ n then some n else none
    | _ => none).eraseDups

/-- (a206) The gate: only roots as nodes, at least one root of `x` alone and at least one other
root whose radicand contains a root of `x` (a tower of radicals that the reading flattens; with
the radicands only containing `x`, e.g. `(3x² + 1)/(x³ + x + 1)^{2/3} + 1/(2√x √(x + 1))`, the
reading only adds work); `L ≤ 24`. -/
def a206Gate (e : UE) : Option ℕ := do
  let ns := e.nodes.eraseDups
  if !ns.all (fun (s : UE) ↦ s matches .root _ _) then none
  let ords := a206XOrds e
  if ords.isEmpty then none
  let others := ns.filter fun (s : UE) ↦ match s with
    | .root _ .x => false
    | .root _ a => a.nodes.any (fun (s : UE) ↦ s matches .root _ .x)
    | _ => false
  if others.isEmpty then none
  let L := ords.foldl Nat.lcm 1
  if L < 2 || 24 < L then none
  pure L

/-- (a206) The candidate points `t₀ > 0` of the checks. -/
def a206Pts : List ℚ := [1 / 2, 1 / 3, 2 / 3, 1 / 5, 1, 3 / 2, 2, 3, 1 / 7, 5]

/-- (a206) **`x = t^L` before every mode**: the input read as `powRead L e` (in `t`, written
`x`) at a positive rational point `t₀` where the checks pass; the read expression printed and
parsed back (`peGuard`), and compared with `L t^{L−1} f(t^L)` at positive sample points. -/
def a206Pre (s : String) : Option (String × String) := do
  let p ← (parse s).toOption
  let e ← p.toUE
  let L ← a206Gate e
  let g := powRead L e
  if !(a206XOrds g).isEmpty then none
  let e₁ := substX (Uni.GE.mkNat .x L) e
  let t ← a206Pts.find? fun (t : ℚ) ↦ goodChk [] t e₁ && goodChk [] t (powSub L e)
  let q0 := a155ToPE g
  let s' := q0.str
  let q ← (parse s').toOption
  if !peGuard q0 q then none
  let Lf := L.toFloat
  if !agree
      (fun (y : Float) ↦ if y ≤ 0 then none else do
        let v ← p.evR (y ^ Lf)
        pure (CF.mul (CF.ofF (Lf * y ^ (Lf - 1))) v))
      (fun (y : Float) ↦ q.evR y) then none
  pure (s', s!"read in t = x^(1/{L}) (x = t^{L}, the roots of x as powers of t), written x: " ++
    s' ++ s!"; at the point t0 = {qStr t} (x0 = t0^{L}) Uni.RM.goodChk passed on the input " ++
    "with x replaced by t^" ++ toString L ++ " and on the reading (Uni.RM.goodChk_spec), so " ++
    "int f(x) dx at x0 and int g(t) dt at t0 have the same decision, each over the " ++
    "differential field of the germs of its own node functions (HasElementaryIntegral of the " ++
    "one iff of the other: Uni.PW.hei_powRead, Mixed/PowVar206.lean: " ++
    "the germ map of y -> y^L with the root step (u/w)^(1/L) z0 and the derivation rescaled by " ++
    "L y^(L-1), Uni.PW.hei_powX; root(t^L, n) = t^(L/n) near t0 > 0, Uni.PW.fv_powSub_pt, " ++
    "Uni.PW.ev_root_id); the printed reading parsed back agrees with it at sample points " ++
    "(peGuard); the decision below is the decision for the read expression")

end RTB.CLI
