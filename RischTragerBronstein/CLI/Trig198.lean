import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.TrigLogVar
import RischTragerBronstein.Mixed.LaurentExp2R

/-!
# (a198) Sines and cosines of polynomials in a logarithm; tangents beside stacked exponentials

* `a198LogTrigText` (in every mode, before the other routes): `tan(3 log(5x⁷) + 2)⁵/x`
  (survey194 r4005), `sin(log x)² cos(log x)/(x (2 + cos(log x)))`: every argument of a sine or a
  cosine is a polynomial in the one logarithm `L = log(c xᵏ)` of the expression, and the integrand
  is `x⁻¹` times an expression in `L` and the sines and cosines. `Uni.tDecideLX tDecide` on the
  parsed expression (`Uni.tDecideLXt_spec`): the variable `u = L/k` with the derivation `x d/dx`,
  `tDecide` in `Kc(u, S, C)`, `x` an exponential step over it. The readings over
  `ℚ(i)(x)(x^i)` that the chain tries first take more than 40 s on `tan(log x)³/x`.
* `a198LauExp2RText` (after the other routes, on an input that they leave undecided):
  `exp(exp(exp x)) tan x` (survey194 w277): a188's residue criterion at a constant pole of
  `θ = exp(i s_θ)` over `ℚ(i)(x, v₁, v₂, T)` with `T` an exponential with a real part
  (`Uni.lx2DecideR`, `Uni.lx2DecideR_ok`); "not elementary" only.
-/

namespace RTB.CLI

open Uni

/-- A tree of `UE` from a polynomial in `w` (Horner). -/
def a198PolyUE (w : UE) : CPoly ℚ → UE
  | [] => .cst 0
  | [c] => .cst c
  | c :: cs => .add (.cst c) (.mul w (a198PolyUE w cs))

/-- The logarithm `log m`, `m = c xᵏ` (`k ≥ 1`), among the nodes of the arguments: `(log m, k)`. -/
def a198LogNode (args : List UE) : Option (UE × ℕ) :=
  (args.flatMap UE.nodes).findSome? fun (n : UE) ↦
    match n with
    | .log m => (lxTr none m).bind fun (p : UE × ℤ) ↦
        if 0 < p.2 then some (.log m, p.2.toNat) else none
    | _ => none

/-- (a198) **Sines and cosines of polynomials in the one logarithm `log(c xᵏ)`, over `x`**:
`Uni.tDecideLX tDecide` with the base `b` of the arguments (`polyBase` of their readings in
`u = log(c xᵏ)/k`), the expression read by `PE.toUTrig` (`tDecideLXt_spec`). -/
def a198LogTrigText (s : String) : Option (List String) := do
  let p ← (parse s).toOption
  if p.trigArgs.isEmpty then none
  -- arguments that are polynomials in `x` are left to the chain
  if p.trigArgs.all fun (a : PE) ↦ (PE.polyArgC? a).isSome then none
  let argsU ← p.trigArgs.mapM PE.toUE
  let (l, k) ← a198LogNode argsU
  let L : Option (UE × ℚ) := some (l, (k : ℚ))
  let polyOfArg : PE → Option (CPoly ℚ) := fun (a : PE) ↦ do
    let aU ← a.toUE
    let (a', n) ← lxTr L aU
    if n ≠ 0 then none
    let q ← UE.polyOf a'
    if (CPoly.trim q).length < 2 then none
    pure (CPoly.trim q)
  let ps ← p.trigArgs.mapM polyOfArg
  let bT ← polyBase ps
  let kT : PE → Option ℚ := fun (a : PE) ↦ (polyOfArg a).bind (polyRatio bT)
  let bU : UE := a198PolyUE (.mul (.cst (1 / (k : ℚ))) l) bT
  let ut ← PE.toUTrig kT p
  let b ← Uni.tDecideLX Uni.tDecide bU ut
  pure ["integrand = " ++ p.str ++ ", an expression in the sines and the cosines of the " ++
      "multiples of b = " ++ (polyStr bT).replace "x" "u" ++ ", u = log(c x^" ++ toString k ++
      ")/" ++ toString k ++ " (the one logarithm of the expression), read with u as the " ++
      "variable (u' = 1/x, dx = x du)",
    if b then "elementary" else "not elementary",
    "[certified decision: the value of tDecideLX tDecide on the parsed expression: the one " ++
      "logarithm L = log(c x^k) of the expression read k u with u' = 1/x, the argument b(u) " ++
      "and the expression x^(-1) A(u, S, C) (lxTr_val, lxTrT_val); with the derivation " ++
      "x d/dx (hasElementaryIntegral_rescale_iff) A is decided by tDecide in Kc(u, S, C), " ++
      "x an exponential step over that field (lx_core, hei_iff_steps) (tDecideLX_spec, " ++
      "tDecideLXt_spec: in every differential field with S' = b'C, C' = -b'S, " ++
      "S^2 + C^2 = 1)" ++ a295Read1 p.toUET bU ut "RTB.CLI.A295.tDecideLXt" ++ "]"]

/-- (a198) **A rational function of `θ = exp(i s_θ)` over `ℚ(i)(x, v₁, v₂, T)`, `T` with a real
part** (`exp(exp(exp x)) tan x`): `Uni.lx2DecideR` on `p.trigNestUE` (`lx2DecideR_ok`). -/
def a198LauExp2RText (s : String) : Option (List String) := do
  let p ← (parse s).toOption
  if p.trigArgsAll.isEmpty then none
  if !((p.trigArgsAll ++ p.expArgsAll).all PE.a133NoDiv) then none
  let ue ← p.trigNestUE
  if (Uni.expNodes ue).length != 4 then none
  let b ← Uni.lx2DecideR ue
  pure ["integrand = " ++ p.str ++ ", read with sin a = (t - 1/t)/(2i), cos a = (t + 1/t)/2, " ++
      "t = exp(i*a) at every depth, i = root(-1, 2)",
    if b then "elementary" else "not elementary",
    "[certified decision: the value of lx2DecideR on the read expression: over F = " ++
      "Q(i)(x, v1, v2, T) (v1 = exp(a1(x)), v2 = exp(a2(x, v1)), T = exp(q_T + i s_T), " ++
      "q_T, s_T in Q[x, v1, v2], q_T of positive degree in v2; T transcendental over " ++
      "C(x, v1, v2) by hom_exp2Base_gen with the group Z q_T' + i Q[x, v1, v2]), " ++
      "theta = exp(i s_theta) is transcendental over F (k q_T' = 0 by kappa_zero_SQ3, " ++
      "hom_zero_b, transcendental_exponential); at a constant pole theta = alpha in Q(i)* " ++
      "(m = 1 or 2), Hermite reduction (hermite_exp_point_gen) leaves a simple-pole residue r " ++
      "in F with r' != 0, which no logarithmic derivative over the algebraic closure of F can " ++
      "cancel (no_liouville_exp_point, lauCheckWithη_sound, lx2TryR_spec, lx2DecideR_ok)]"]

end RTB.CLI
