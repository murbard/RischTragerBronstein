import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.Degenerate260
import RischTragerBronstein.Mixed.DegRoot272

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

(a272) The same three with zero meaning zero by the relations `rⁿ = a` of the radicals
`r = root(a, n)` of the input (`Uni.Deg.zeroIn`, `Mixed/DegRoot272.lean`: `1/(I² + 1)`,
`1/(√2·√2 − 2)`, `log(√x·√x − x)`, `atan(I)`).

The proved test (`Uni.Deg.zero`: zero as a polynomial in `x` and the subterms, or a rational
function with numerator zero) is run on the total reading `PE.toUEdeg`, which is `PE.toUE` on
the inputs without sine or cosine (`toUEdeg_of_toUE`) and takes `sin a`, `cos a` as atoms
otherwise (`a260Why`). The refusal says which theorem fired.

(a272) The numerical test of a260 (floating point, two sample points, a relative threshold) is
replaced by the interval gate of `CLI/Gate272.lean` (`a272DegText`), which fails closed; the
refusal of the input and the note on the logarithms of constants are there (`a272DegText`,
`a272LogNote`).
-/

namespace RTB.CLI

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

/-- Why an expression is refused by the proved tests, if it is. -/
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
  else if Uni.Deg.logZeroR u then
    some ("the logarithm of an expression that is zero by the relations r^n = a of its " ++
      "radicals r = root(a, n): the expression has no value, and no assignment of its nodes " ++
      "satisfies Uni.Realizes [" ++ thm "Uni.Deg.logZeroR_no_model" ++ "]")
  else if Uni.Deg.invZeroR u then
    some ("a division by an expression that is zero by the relations r^n = a of its " ++
      "radicals r = root(a, n): the expression has no value (in every realization the " ++
      "theorems of the tool would read it with the convention 0^-1 = 0 of a field) [" ++
      thm "Uni.Deg.invZeroR_spec" ++ "]")
  else if Uni.Deg.atanBadR u then
    some ("an arctangent atan(a) with 1 + a^2 zero by the relations r^n = a of the radicals: " ++
      "no assignment of its nodes satisfies Uni.Realizes [" ++
      thm "Uni.Deg.atanBadR_no_model" ++ "]")
  else none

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

end RTB.CLI
