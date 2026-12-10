import RischTragerBronstein.Mixed.UnifiedQ4Gate
import RischTragerBronstein.Mixed.ZFBounded

/-!
# Gates for the constant curves (a122, untrusted)

`g(exp x)` with one square root of a polynomial with rational coefficients in `exp x` of degree
at least 3 (a constant curve of genus at least 1), with a pole at a finite `exp x ≠ 0`
(`g(v)/v` on the curve over `ℚ` has a pole off `v = 0` and the branch points). When the routes
of `PE.constPiece?` give no answer, the routes after them in the reference chain (`uDecideCQ4`,
a93's `uDecideCH`, the tower routes, `dep`, `pow`, the certificate searches) never answered such
an input on the surveys (a116's grid, a122's grid of 400, the 649 constant-curve vectors of the
benchmark) and some of them run without end (`√(−e³ˣ − e²ˣ − 3eˣ − 3) eˣ/(e⁴ˣ − 2)`: no answer in
60 s). `constTail` names these inputs; the tool answers *no answer* at once
(`PE.constEarly?`, `PE.constTail?`). `quartKapOnly` names the quartics where only the twist
answered. Nothing is proved and no decision depends on them.
-/

namespace Uni

open UE Curves.MT.Front

/-- A pole of `g(v)/v` on the curve `y² = q` off `v = 0` and off the branch points. -/
def poleOffZero (q : CPoly ℚ) (t : Curves.MT.Front.EE) : Bool :=
  match kumData 2 q t with
  | some AD =>
    let S := CPoly.trim (Jac.nbPartK q AD.2)
    -- the factor `v` taken out as often as it divides
    let S' := (List.range S.length).foldl (fun (s : CPoly ℚ) _ ↦
      if s.headD 1 = 0 then s.drop 1 else s) S
    decide (2 ≤ (CPoly.trim S').length)
  | none => false

/-- **The gate**: a constant curve of degree at least 3 with a pole off `v = 0`. -/
def constTail (e : UE) : Bool :=
  sqrtConstRad 3 e && onConstCurve poleOffZero e

/-- A positive rational square. -/
def isSqQ (c : ℚ) : Bool :=
  decide (0 < c) && decide (Nat.sqrt c.num.natAbs ^ 2 = c.num.natAbs) &&
    decide (Nat.sqrt c.den ^ 2 = c.den)

/-- A pole factor (off the branch points) of degree at least 4, and a leading coefficient that
is not a rational square. -/
def quartPoleNS (q : CPoly ℚ) (t : Curves.MT.Front.EE) : Bool :=
  !isSqQ ((CPoly.trim q).getLastD 0) &&
  match kumData 2 q t with
  | some AD =>
    match ZFB.factorZB (NFC.toZP (CPoly.trim (Jac.nbPartK q AD.2))) with
    | some facs => facs.any fun F ↦ 5 ≤ F.length
    | none => false
  | none => false

/-- **The gate of the twist alone** (a122): a constant quartic whose leading coefficient is not a
square and with a pole factor of degree at least 4. On the surveys every such input that a
route of `PE.constPiece?` answered was answered by the twist (`uDecideCK4`), and the other
routes spent 2 to 5 s each before giving no answer (`√(2e⁴ˣ − e³ˣ − e²ˣ − 3eˣ + 2)(e²ˣ − eˣ − 2)/
(e⁴ˣ + e²ˣ + 2)`: 19 s in all). -/
def quartKapOnly (e : UE) : Bool :=
  sqrtConstRad 4 e && !sqrtConstRad 5 e && onConstCurve quartPoleNS e

end Uni
