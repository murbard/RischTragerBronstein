import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.Degenerate260

/-!
# (a260) Inputs without a value: refused before every route

`a260DegText s`: the refusal of an input (integrand, and the two sides of the curve of a
`where` input) that contains

* a logarithm of an expression that is identically zero (`log(0)`, `log(x - x)`, `0^x`, read
  by the parser as `exp(x log 0)`): no assignment of the nodes satisfies `Uni.Realizes`
  (`Uni.Deg.logZero_no_model`), so every theorem the tool could cite is vacuous there;
* a division by an expression that is identically zero (`1/(x - x)`): `Uni.UE.val` would read
  it with `0⁻¹ = 0` (`Uni.Deg.invZero_spec`), which is not the meaning of the input;
* an arctangent `atan a` with `1 + a² = 0` identically (`Uni.Deg.atanBad_no_model`).

The proved test (`Uni.Deg.zero`: zero as a polynomial in `x` and the subterms, or a rational
function with numerator zero) is run on the total reading `PE.toUEdeg`, which is `PE.toUE` on
the inputs without sine or cosine (`toUEdeg_of_toUE`) and takes `sin a`, `cos a` as atoms
otherwise. A second, numerical test (`a260NumZero`: at two sample points at least the argument
is a sum that cancels to `1e-11` of its largest term, or is exactly `0`) refuses the inputs the
proved test does not see (`log(exp(x) exp(-x) - 1)`, `1/(I^2 + 1)`, `1/log(1)`); it is not a
theorem and does not need to be: a refusal claims nothing. Both refusals say which test fired.

`a260LogNote`: the hypothesis on the logarithms of constants, stated once on every certified
answer whose input has a `log(c)`, `c ≠ 1` rational, when no line of the answer names it
already.
-/

namespace RTB.CLI

open RTB.NumEval (CF)

/-- The total reading in `Uni.UE` for the zero test: `PE.toUE`, with `sin a`, `cos a` as atoms
(`root 1 (exp a)`, `root 1 (atan a)`: the parser gives no root of index 1). -/
def PE.toUEdeg : PE → Uni.UE
  | .x => .x
  | .num q => .cst q
  | .add a b => .add a.toUEdeg b.toUEdeg
  | .mul a b => .mul a.toUEdeg b.toUEdeg
  | .neg a => .neg a.toUEdeg
  | .inv a => .inv a.toUEdeg
  | .exp a => .exp a.toUEdeg
  | .log a => .log a.toUEdeg
  | .root n a => .root n a.toUEdeg
  | .atan a => .atan a.toUEdeg
  | .sin a => .root 1 (.exp a.toUEdeg)
  | .cos a => .root 1 (.atan a.toUEdeg)

/-- On an input without sine or cosine the reading is the plain one. -/
theorem toUEdeg_of_toUE : ∀ (p : PE) (u : Uni.UE), p.toUE = some u → p.toUEdeg = u
  | .x, u, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .num q, u, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha, toUEdeg_of_toUE b b' hb]
  | .mul a b, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha, toUEdeg_of_toUE b b' hb]
  | .neg a, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha]
  | .inv a, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha]
  | .exp a, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha]
  | .log a, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha]
  | .root n a, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha]
  | .atan a, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [PE.toUEdeg, toUEdeg_of_toUE a a' ha]
  | .sin _, u, h => by cases h
  | .cos _, u, h => by cases h

/-- All subterms. -/
def PE.subs260 : PE → List PE
  | .x => [.x]
  | .num q => [.num q]
  | .add a b => .add a b :: (a.subs260 ++ b.subs260)
  | .mul a b => .mul a b :: (a.subs260 ++ b.subs260)
  | .neg a => .neg a :: a.subs260
  | .inv a => .inv a :: a.subs260
  | .exp a => .exp a :: a.subs260
  | .log a => .log a :: a.subs260
  | .root n a => .root n a :: a.subs260
  | .sin a => .sin a :: a.subs260
  | .cos a => .cos a :: a.subs260
  | .atan a => .atan a :: a.subs260

/-- A complex value of the expression at `x` (principal roots and logarithms); `none` where a
subterm has no finite value. For the refusal test only. -/
def PE.evC260 (x : CF) : PE → Option CF
  | .x => some x
  | .num q => some (CF.ofQ q)
  | .add a b => do pure (CF.add (← a.evC260 x) (← b.evC260 x))
  | .mul a b => do pure (CF.mul (← a.evC260 x) (← b.evC260 x))
  | .neg a => do pure (CF.neg (← a.evC260 x))
  | .inv a => do
    let v ← a.evC260 x
    if v.abs < 1e-9 then none else pure (CF.inv v)
  | .exp a => do
    let r := CF.exp (← a.evC260 x)
    if r.isFin ∧ r.abs < 1e100 then pure r else none
  | .log a => do
    let v ← a.evC260 x
    if v.abs < 1e-12 then none else pure (CF.log v)
  | .root n a => do
    let v ← a.evC260 x
    if n = 0 then none else
    let r := CF.root n v
    if r.isFin then pure r else none
  | .sin a => do
    let r := CF.sin (← a.evC260 x)
    if r.isFin then pure r else none
  | .cos a => do
    let r := CF.cos (← a.evC260 x)
    if r.isFin then pure r else none
  | .atan a => do
    let r := CF.atan (← a.evC260 x)
    if r.isFin then pure r else none

/-- The terms of a sum (through the signs). -/
def PE.terms260 : PE → List PE
  | .add a b => a.terms260 ++ b.terms260
  | .neg a => a.terms260
  | a => [a]

/-- The numerical zero test (no theorem; used to refuse only), free of scale: a product with a
factor that passes it, or an expression whose value, at every sample point where it and its
terms evaluate (two at least), is below `1e-11` times the largest of its terms in absolute
value (a sum that cancels; for one term, the exact value `0`: `log(1)`). -/
def a260NumZero : PE → Bool
  | .mul b c => a260NumZero b || a260NumZero c
  | .inv b => a260NumZero b
  | a =>
    let ts := a.terms260
    let rs : List Bool := ([0.37, 1.13, 2.71, -0.83, 5.9, 0.051] : List Float).filterMap fun t ↦ do
      let v ← a.evC260 (CF.ofF t)
      let ms ← ts.mapM fun u ↦ (u.evC260 (CF.ofF t)).map CF.abs
      let mx := ms.foldl (fun (m w : Float) ↦ if m < w then w else m) 0
      pure (decide (v.abs ≤ 1e-11 * mx))
    decide (2 ≤ rs.length) && rs.all id

/-- Why an expression is refused, if it is. -/
def a260Why (p : PE) : Option String :=
  let u := p.toUEdeg
  let thm (nm : String) : String :=
    if p.toUE.isSome then nm
    else nm ++ " on the reading with sin, cos taken as atoms"
  if Uni.Deg.logZero u then
    some ("the logarithm of an expression that is identically zero (a power c^u with a " ++
      "non-constant exponent is read as exp(u log c)): the expression has no value, and no " ++
      "assignment of its nodes satisfies Uni.Realizes, the hypothesis of every theorem the " ++
      "tool cites [" ++ thm "Uni.Deg.logZero_no_model" ++ "]")
  else if Uni.Deg.invZero u then
    some ("a division by an expression that is identically zero: the expression has no " ++
      "value (the theorems of the tool would read it with the convention 0^-1 = 0 of a " ++
      "field) [" ++ thm "Uni.Deg.invZero_spec" ++ "]")
  else if Uni.Deg.atanBad u then
    some ("an arctangent atan(a) with 1 + a^2 identically zero: no assignment of its nodes " ++
      "satisfies Uni.Realizes [" ++ thm "Uni.Deg.atanBad_no_model" ++ "]")
  else
    p.subs260.findSome? fun s ↦
      match s with
      | .log a =>
        if a260NumZero a then
          some ("the argument of log(" ++ a.str ++ ") is zero at every sample point where " ++
            "it evaluates (a numerical test of cancellation, not a theorem): the tool " ++
            "cannot show that the logarithm has a value and refuses")
        else none
      | .inv a =>
        if a260NumZero a then
          some ("the denominator " ++ a.str ++ " is zero at every sample point where it " ++
            "evaluates (a numerical test of cancellation, not a theorem): the tool " ++
            "cannot show that the quotient has a value and refuses")
        else none
      | .atan a =>
        if a260NumZero (.add (.num 1) (.mul a a)) then
          some ("the argument of atan(" ++ a.str ++ ") has 1 + a^2 zero at every sample " ++
            "point where it evaluates (a numerical test of cancellation, not a theorem): " ++
            "the tool cannot show that the arctangent has a value and refuses")
        else none
      | _ => none

/-- **The refusal of an input without a value**: the integrand and, for a `where` input, the
two sides of its curve. `none`: the input goes on to the routes (also when it does not parse:
the routes print the parse error). -/
def a260DegText (s : String) : Option (List String) :=
  let pieces : List String :=
    match s.splitOn " where " with
    | [es, cs] => es :: cs.splitOn "="
    | _ => [s]
  pieces.findSome? fun t ↦
    match parseXY t with
    | .ok p => (a260Why p).map fun w ↦ ["unsupported: " ++ w]
    | .error _ => none

/-- The rational constants `c ≠ 1` with `log(c)` in the input (integrand and curve). -/
def a260ConstLogs (s : String) : List ℚ :=
  let pieces : List String :=
    match s.splitOn " where " with
    | [es, cs] => es :: cs.splitOn "="
    | _ => [s]
  (pieces.flatMap fun t ↦
    match parseXY t with
    | .ok p => p.constLogs
    | .error _ => []).eraseDups

/-- Does `needle` occur in `hay`? -/
def a260Has (hay needle : String) : Bool := (hay.splitOn needle).length != 1

/-- **The hypothesis on the logarithms of constants, stated on the answer.** A certified answer
on an input with `log(c)`, `c ≠ 1` rational, cites theorems that take the constant `log(c)` as
transcendental over `ℚ` (the fifth clause of `Uni.Realizes`; the indeterminate `L` of the
`ℚ(L)` routes). When no line of the answer names that (the routes that do print
"transcendental"), one line says it, with the theorem that gives it for the numbers:
`RTB.Schanuel.transcendental_real_log` for `c > 0`, `RTB.Schanuel.transcendental_complex_log`
for `c < 0` (the principal logarithm `log|c| + iπ`), both through the axiom
`RTB.Schanuel.schanuel`. -/
def a260LogNote (s : String) (lines : List String) : List String :=
  if !(lines.any fun l ↦ a260Has l "[certified") then lines
  else if lines.any fun l ↦ a260Has l "transcendental" then lines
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
