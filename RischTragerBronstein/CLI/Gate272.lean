import RischTragerBronstein.CLI.Deg260
import RischTragerBronstein.CLI.Ival272

/-!
# (a272) The gate of the inputs without a value, failing closed

`a272DegText s` replaces `a260DegText` in `Main.answer`, and is run again on every string that
a reading hands to the routes (`a272ReadGate`: the branches of `radSignBoth`, the roots of a
quadratic `where` curve, the read inputs of `a217Read1`/`a217Read2`, the product of radicals
read as one radical).

1. The proved tests of a260 (`a260Why`: `Uni.Deg.logZero_no_model`, `invZero_spec`,
   `atanBad_no_model`).
2. The numerical test, in interval arithmetic (`CLI/Ival272.lean`, untrusted, used to refuse
   only). For every denominator `D`, every argument `D` of a logarithm and every `D = 1 + a²`
   of an arctangent, at eight rational sample points of both signs: `D` is evaluated with
   outward rounding at 64, 256 and 1024 bits, for **every determination of its radicals** (and
   the neighbouring determinations of its logarithms and arctangents), and for a `where` input at
   **every root `y` of the curve** at that point. The input is refused
   * when at some point, for some determination, `D` is not separated from zero at 1024 bits
     (`1/(exp(10000 x)² − exp(20000 x))`, `1/sin(π)`, `1/log(√2²/2)`, `1/(I² + 1)`; and
     `1/(√(x²) − x)`, `1/(√((x − 100)²) − x + 100)`, `1/(y² − x) where y² = x`: the readings of
     the tool choose determinations of the radicals, and the one that makes `D` vanish would be
     answered with the convention `0⁻¹ = 0`);
   * when fewer than three points give a value separated from zero for all determinations
     (overflow, a subterm without value): the tool cannot show that the expression has a value.
   An input with large constants that cancel (`1/(x + 10^20 − 10^20)`, `1/(1 − cos(x/10^7))`) is
   separated from zero at a higher precision and goes on to the routes.

`a272Log1`: `log(1)` evaluated to `0` before deciding (the fifth clause of `Uni.Realizes` puts
no condition on the node `log 1`, which the routes would take as a free constant).

`a272LogNote`: a260's note of the hypothesis on the logarithms of constants, printed unless a
line of the answer names that hypothesis itself (the test of a260 was the word
"transcendental", which other tags use for other objects).
-/

namespace RTB.CLI

open RTB.Ival (IE)

/-- The expression for the interval evaluator (`y` is `.root 0 .x`). -/
def PE.toIE : PE → IE
  | .x => .x
  | .num q => .num q
  | .add a b => .add a.toIE b.toIE
  | .mul a b => .mul a.toIE b.toIE
  | .neg a => .neg a.toIE
  | .inv a => .inv a.toIE
  | .exp a => .exp a.toIE
  | .log a => .log a.toIE
  | .root n a => if n = 0 then .y else .root n a.toIE
  | .sin a => .sin a.toIE
  | .cos a => .cos a.toIE
  | .atan a => .atan a.toIE

/-- Back, for the messages. -/
def a272Str : IE → String
  | .x => "x"
  | .y => "y"
  | .num q => qStr q
  | .add a b => "(" ++ a272Str a ++ " + " ++ a272Str b ++ ")"
  | .mul a b => a272Str a ++ "*" ++ a272Str b
  | .neg a => "-" ++ a272Str a
  | .inv a => "1/(" ++ a272Str a ++ ")"
  | .exp a => "exp(" ++ a272Str a ++ ")"
  | .log a => "log(" ++ a272Str a ++ ")"
  | .root n a => "root(" ++ a272Str a ++ s!", {n})"
  | .sin a => "sin(" ++ a272Str a ++ ")"
  | .cos a => "cos(" ++ a272Str a ++ ")"
  | .atan a => "atan(" ++ a272Str a ++ ")"

def a272SAdd (a b : PE) : PE := if a = .num 0 then b else if b = .num 0 then a else .add a b
def a272SMul (a b : PE) : PE :=
  if a = .num 0 ∨ b = .num 0 then .num 0
  else if a = .num 1 then b else if b = .num 1 then a else .mul a b

def a272PAdd : List PE → List PE → List PE
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => a272SAdd a b :: a272PAdd p q

def a272PMul : List PE → List PE → List PE
  | [], _ => []
  | a :: p, q => a272PAdd (q.map (a272SMul a ·)) (.num 0 :: a272PMul p q)

/-- The coefficients in `y` (lowest first) of an expression polynomial in `y`, degree below 40. -/
def PE.yPoly : PE → Option (List PE)
  | .x => some [.x]
  | .num q => some [.num q]
  | .root n a => if n = 0 then some [.num 0, .num 1]
      else if (PE.root n a).hasY then none else some [.root n a]
  | .add a b => do
    let r := a272PAdd (← a.yPoly) (← b.yPoly)
    if r.length > 40 then none else pure r
  | .mul a b => do
    let r := a272PMul (← a.yPoly) (← b.yPoly)
    if r.length > 40 then none else pure r
  | .neg a => do pure ((← a.yPoly).map PE.neg)
  | .inv a => if a.hasY then none else some [.inv a]
  | .exp a => if a.hasY then none else some [.exp a]
  | .log a => if a.hasY then none else some [.log a]
  | .sin a => if a.hasY then none else some [.sin a]
  | .cos a => if a.hasY then none else some [.cos a]
  | .atan a => if a.hasY then none else some [.atan a]

/-- A sample point as a decimal. -/
def a272Pt (t : ℚ) : String := toString (Float.ofInt t.num / Float.ofNat t.den)

/-- The refusal of the interval gate (`RTB.Ival.gate`) for the expressions `ps`, on the curve
`curve` (its two sides) for a `where` input. -/
def a272Num (ps : List PE) (curve : Option (PE × PE)) : Option String :=
  let cv : Option (List IE) := curve.bind fun c ↦
    ((PE.add c.1 (.neg c.2)).yPoly).map fun l ↦ l.map PE.toIE
  let es := ps ++ (match curve with | some c => [c.1, c.2] | none => [])
  match RTB.Ival.gate (es.map PE.toIE) cv with
  | none => none
  | some (k, a, r) =>
    let a' := a272Str a
    let what : String := match k with
      | .inv => "the denominator " ++ a'
      | .log => "the argument of log(" ++ a' ++ ")"
      | .atan => "1 + a^2 for atan(a), a = " ++ a'
    let onY := if a.hasY then
        (if cv.isSome then ", at a root y of the curve" else
          ", and the curve is not a polynomial in y whose roots the test can compute")
      else ""
    let tail := " (a numerical test in interval arithmetic, not a theorem: a refusal claims " ++
      "nothing)"
    match r with
    | .ok => none
    | .zero t true =>
      some ("at the sample point x = " ++ a272Pt t ++ onY ++ ", " ++ what ++
        " is not separated from zero at 1024 bits: the tool cannot show that the expression " ++
        "has a value there and refuses" ++ tail)
    | .zero t false =>
      some ("at the sample point x = " ++ a272Pt t ++ onY ++ ", " ++ what ++
        " is not separated from zero at 1024 bits for another determination of its radicals " ++
        "(or of its logarithms by 2 pi i, of its arctangents by pi): the readings of the tool " ++
        "choose determinations of the radicals, and for one of them the expression has no " ++
        "value; refused" ++ tail)
    | .unknown g =>
      some ("the tool cannot show that the expression has a value: " ++ what ++
        " was separated from zero, for all the determinations of its radicals, at " ++
        toString g ++ " of the sample points only (three are asked; overflow, or a subterm " ++
        "without value" ++ onY ++ "); refused" ++ tail)
    | .many =>
      some ("the tool cannot show that the expression has a value: " ++ what ++
        " has too many radicals for the test of all their determinations; refused" ++ tail)

/-- The pieces of an input: the integrand and, for a `where` input, the two sides of the curve
(`none` when a piece does not parse: the routes print the parse error). -/
def a272Pieces (s : String) : Option (List PE × Option (PE × PE)) :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => some ([pe], some (pl, pr))
      | _, _, _ => none
    | _ => none
  | [es] =>
    match parseXY es with
    | .ok pe => some ([pe], none)
    | .error _ => none
  | _ => none

/-- Why an input is refused, if it is: the proved tests of a260, then the interval gate. -/
def a272Why (s : String) : Option String :=
  match a272Pieces s with
  | none => none
  | some (ps, curve) =>
    let all := ps ++ (match curve with | some c => [c.1, c.2] | none => [])
    match all.findSome? a260Why with
    | some w => some w
    | none => a272Num ps curve

/-- **The refusal of an input without a value** (the typed input). -/
def a272DegText (s : String) : Option (List String) :=
  (a272Why s).map fun w ↦ ["unsupported: " ++ w]

/-- **The refusal of a reading without a value**: a string that a reading of the input hands to
the routes (a branch of a radical, a root of the curve, a change of variable). -/
def a272ReadGate (s : String) : Option (List String) :=
  (a272Why s).map fun w ↦
    ["unsupported: the reading " ++ s ++ " of the input has no value: " ++ w]

/-! ### `log(1) = 0` -/

/-- Is there a logarithm of a constant equal to `1`? -/
def PE.hasLog1 : PE → Bool
  | .x | .num _ => false
  | .add a b | .mul a b => a.hasLog1 || b.hasLog1
  | .neg a | .inv a | .exp a | .root _ a | .sin a | .cos a | .atan a => a.hasLog1
  | .log a => a.const? == some 1 || a.hasLog1

/-- `log(1)` replaced by `0`, and the zeros that this makes folded (`0 · a = 0`, `0 + a = a`,
`exp 0 = 1`, `cos 0 = 1`, `sin 0 = atan 0 = root(0, n) = 0`). -/
def PE.fold272 : PE → PE
  | .x => .x
  | .num q => .num q
  | .add a b => a272SAdd a.fold272 b.fold272
  | .mul a b => a272SMul a.fold272 b.fold272
  | .neg a => let a' := a.fold272; if a' = .num 0 then .num 0 else .neg a'
  | .inv a => .inv a.fold272
  | .exp a => let a' := a.fold272; if a' = .num 0 then .num 1 else .exp a'
  | .log a => if a.const? == some 1 then .num 0 else .log a.fold272
  | .root n a => let a' := a.fold272; if a' = .num 0 then .num 0 else .root n a'
  | .sin a => let a' := a.fold272; if a' = .num 0 then .num 0 else .sin a'
  | .cos a => let a' := a.fold272; if a' = .num 0 then .num 1 else .cos a'
  | .atan a => let a' := a.fold272; if a' = .num 0 then .num 0 else .atan a'

/-- (a272) **`log(1)` evaluated before deciding**: `none` when the input has no `log(1)`;
`some (.inr (s', note))`: the input read with `log(1) = 0`; `some (.inl lines)`: a refusal (a
`where` input, or the printed reading does not parse back to it). -/
def a272Log1 (s : String) : Option (List String ⊕ (String × String)) :=
  let refusal : List String := ["unsupported: the input contains log(1), which is 0: the " ++
    "nodes log(1) are free constants for the theorems of the tool (Uni.Realizes asks nothing " ++
    "of them); write 0 for log(1)"]
  match s.splitOn " where " with
  | [es] =>
    match parse es with
    | .ok p =>
      if !p.hasLog1 then none
      else
        let q := p.fold272
        let s' := q.str
        match parse s' with
        | .ok q' =>
          if q' = q || peGuard q q' then
            some (.inr (s', "read as " ++ s' ++ " with log(1) = 0 (the value of the " ++
              "logarithm; the theorems of the tool take a node log(1) as a free constant), " ++
              "and 0*a = 0, 0 + a = a, exp(0) = 1: the decision below is the decision for " ++
              "the read expression"))
          else some (.inl refusal)
        | .error _ => some (.inl refusal)
    | .error _ => none
  | _ =>
    match a272Pieces s with
    | some (ps, curve) =>
      let all := ps ++ (match curve with | some c => [c.1, c.2] | none => [])
      if all.any PE.hasLog1 then some (.inl refusal) else none
    | none => none

/-! ### The note on the logarithms of constants -/

/-- The phrases by which an answer line names the hypothesis on the logarithms of constants
itself (the fifth clause of `Uni.Realizes`, or its discharge). -/
def a272LogNamed : List String :=
  ["transcendental_real_log", "transcendental_complex_log", "transcendence clause of Realizes",
    "transcendental over Q as Realizes asks", "fifth clause of Uni.Realizes",
    "transcendence of L = log", ") is transcendental over Q (", "Uni.RM.realizes_R",
    "log c transcendental"]

/-- (a272) a260's note (`a260LogNote`), printed unless a line of the answer names the
hypothesis on the logarithms of constants itself (`a272LogNamed`). -/
def a272LogNote (s : String) (lines : List String) : List String :=
  if !(lines.any fun l ↦ a260Has l "[certified") then lines
  else if lines.any fun l ↦ a272LogNamed.any fun w ↦ a260Has l w then lines
  else
    match (a260ConstLogs s).filter fun c ↦ c != 0 with
    | [] => lines
    | cs =>
      let names := ", ".intercalate (cs.map fun c ↦ "log(" ++ qStr c ++ ")")
      let pos := cs.filter fun c ↦ decide (0 < c)
      let neg := cs.filter fun c ↦ decide (c < 0)
      let by1 := if pos.isEmpty then [] else
        ["RTB.Schanuel.transcendental_real_log (c > 0, c != 1)"]
      let by2 := if neg.isEmpty then [] else
        ["RTB.Schanuel.transcendental_complex_log (c < 0, the principal logarithm)"]
      lines ++ ["[the constants " ++ names ++ ": the theorems cited speak of realizations " ++
        "in which each of them is transcendental over Q (the fifth clause of Uni.Realizes, " ++
        "the indeterminate L of the routes over Q(L)), a hypothesis of those theorems; for " ++
        "the numbers it holds by Schanuel's theorem: " ++ " and ".intercalate (by1 ++ by2) ++
        ", axiom RTB.Schanuel.schanuel, proved in openai/math]"]

end RTB.CLI
