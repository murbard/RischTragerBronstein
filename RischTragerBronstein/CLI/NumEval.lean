import RischTragerBronstein.Mixed.GenAnti
import RischTragerBronstein.Mixed.FrontExpr
import RischTragerBronstein.Mixed.Unified

/-!
# Numeric round-trip checks of the translations of the command-line tool (untrusted)

Many routes of the default and strict modes of `rtb` translate the parsed integrand into
another representation (an expression `GenAnti.ME` over atoms, an `EE` over a curve, a
`Uni.UE`, …) and then run a verified checker or decider on the translation: the theorem
speaks of the translation, and nothing proves that the translation has the value of the
input. This file gives floating-point evaluators (complex numbers in `Float`) of those
representations, used by `CLI/Parse.lean` to evaluate the input and the translation at a few
real points, with the generators at their real values, and to refuse a route whose
translation differs from the input. The code is not trusted and only refuses: a refusal
removes an answer, it never makes one.

Branches: the logarithm is the principal one, a root of a positive number is the positive
root, a root of odd degree of a negative number the real root, and otherwise the principal
root `exp(log a / n)`. The callers choose points where the logarithms and the roots of the
input have positive real arguments.
-/

namespace RTB.NumEval

/-- Complex numbers in floating point. -/
structure CF where
  re : Float
  im : Float
  deriving Inhabited

namespace CF

def ofF (r : Float) : CF := ⟨r, 0⟩
def ofQ (q : ℚ) : CF := ⟨Float.ofInt q.num / Float.ofNat q.den, 0⟩
def I : CF := ⟨0, 1⟩
def add (a b : CF) : CF := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : CF) : CF := ⟨-a.re, -a.im⟩
def sub (a b : CF) : CF := add a (neg b)
def mul (a b : CF) : CF := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def abs (a : CF) : Float := Float.sqrt (a.re * a.re + a.im * a.im)
def inv (a : CF) : CF :=
  let d := a.re * a.re + a.im * a.im
  ⟨a.re / d, -a.im / d⟩
def exp (a : CF) : CF :=
  let r := Float.exp a.re
  ⟨r * Float.cos a.im, r * Float.sin a.im⟩
def log (a : CF) : CF := ⟨Float.log (abs a), Float.atan2 a.im a.re⟩
def sin (a : CF) : CF :=
  ⟨Float.sin a.re * Float.cosh a.im, Float.cos a.re * Float.sinh a.im⟩
def cos (a : CF) : CF :=
  ⟨Float.cos a.re * Float.cosh a.im, -(Float.sin a.re * Float.sinh a.im)⟩
/-- The arctangent: the real one on real numbers, `(i/2) (log(1 − i z) − log(1 + i z))`
otherwise. -/
def atan (a : CF) : CF :=
  if a.im == 0 then ofF (Float.atan a.re)
  else
    let iz := mul I a
    mul ⟨0, 0.5⟩ (sub (log (sub (ofF 1) iz)) (log (add (ofF 1) iz)))
/-- The `n`-th root (see the module docstring for the branch). -/
def root (n : ℕ) (a : CF) : CF :=
  if n = 0 then ⟨0.0 / 0.0, 0⟩
  else if a.im == 0 ∧ 0 ≤ a.re then ofF (Float.pow a.re (1 / Float.ofNat n))
  else if a.im == 0 ∧ n % 2 = 1 then ofF (-Float.pow (-a.re) (1 / Float.ofNat n))
  else exp (mul (log a) (ofF (1 / Float.ofNat n)))
def isFin (a : CF) : Bool := a.re.isFinite && a.im.isFinite
/-- Real (the imaginary part negligible). -/
def isReal (a : CF) : Bool := Float.abs a.im ≤ 1e-12 * (1 + Float.abs a.re)
/-- `|a − b| ≤ tol (1 + |a| + |b|)`. -/
def near (tol : Float) (a b : CF) : Bool :=
  isFin a && isFin b && abs (sub a b) ≤ tol * (1 + abs a + abs b)
def npow (a : CF) : ℕ → CF
  | 0 => ofF 1
  | k + 1 => mul (npow a k) a
def zpow (a : CF) (k : ℤ) : CF := if 0 ≤ k then npow a k.toNat else inv (npow a k.natAbs)

end CF

open CF

/-- The value of a polynomial with rational coefficients (`CPoly ℚ`, constant term first). -/
def evPoly (p : List ℚ) (x : CF) : CF := p.foldr (fun c acc ↦ add (ofQ c) (mul x acc)) (ofF 0)

/-- The value of an expression over atoms. -/
def evME (g : ℕ → CF) : GenAnti.ME → CF
  | .atom i => g i
  | .cst q => ofQ q
  | .add a b => add (evME g a) (evME g b)
  | .mul a b => mul (evME g a) (evME g b)
  | .neg a => neg (evME g a)
  | .inv a => inv (evME g a)

/-- The value of an expression over a curve, `y` given. -/
def evEE (x y : CF) : Curves.MT.Front.EE → CF
  | .x => x
  | .y => y
  | .cst q => ofQ q
  | .add a b => add (evEE x y a) (evEE x y b)
  | .mul a b => mul (evEE x y a) (evEE x y b)
  | .neg a => neg (evEE x y a)
  | .inv a => inv (evEE x y a)
  | .exp a => CF.exp (evEE x y a)
  | .log a => CF.log (evEE x y a)

/-- The value of a radical-free expression over the line at a real point `t`, with the
logarithms of positive real numbers only (`none` otherwise, or at a vanishing denominator, or
for `y`). -/
def evEER (t : Float) : Curves.MT.Front.EE → Option CF
  | .x => some (ofF t)
  | .y => none
  | .cst q => some (ofQ q)
  | .add a b => do pure (add (← evEER t a) (← evEER t b))
  | .mul a b => do pure (mul (← evEER t a) (← evEER t b))
  | .neg a => do pure (neg (← evEER t a))
  | .inv a => do
    let v ← evEER t a
    if v.abs < 1e-9 then none else pure (inv v)
  | .exp a => do
    let r := CF.exp (← evEER t a)
    if r.isFin ∧ r.abs < 1e100 then pure r else none
  | .log a => do
    let v ← evEER t a
    if v.isReal ∧ v.re > 1e-12 then pure (CF.log ⟨v.re, 0⟩) else none

/-- The value of a unified expression (principal branches). -/
def evUE (x : CF) : Uni.UE → CF
  | .x => x
  | .cst q => ofQ q
  | .add a b => add (evUE x a) (evUE x b)
  | .mul a b => mul (evUE x a) (evUE x b)
  | .neg a => neg (evUE x a)
  | .inv a => inv (evUE x a)
  | .root n a => CF.root n (evUE x a)
  | .exp a => CF.exp (evUE x a)
  | .log a => CF.log (evUE x a)
  | .atan a => CF.atan (evUE x a)

/-- The candidate points of the checks (irrational-looking, both signs, away from small
integers, their halves and the multiples of `π/2`, where `tan(x/2)` and the denominators of
trigonometric expressions blow up). (a272) Ten more at the end, larger in absolute value and
closer to `0` and `1`, for the inputs whose real domain is far from the origin or short
(`log(x - 7)`, `sqrt(-x - 5)`, `sqrt(x - 0.9)*sqrt(1 - x)`). -/
def candPts : List Float :=
  [0.6180339887, 1.3247179572, 0.4142135624, 2.2360679775, 1.7320508076, 0.3090169944,
    2.7182818285, 0.8090169944, 3.4641016151, 1.1892071150, -0.5772156649, -1.4142135624,
    -0.7071067812, -2.6457513111, 0.1234567891, 4.3588989435, 0.0577215665, 5.0990195136,
    -3.6055512755, 1.9318516526, 5.4772255751, -0.2679491924, 0.9238795325, 7.3890560989,
    8.3166247904, 11.7046999107, 19.8997487421, 47.3286382648, 101.4889156509,
    -9.3273790531, -20.8806130178, -103.9230484541, 0.0101234567, 0.9530612233]

/-- The check: `rhs` must have a value near that of `lhs` at the first `need` positive candidate
points where `lhs` has a value, and at the first `need` negative ones (the callers return `none`
at points with a branch issue or a non-finite value); `false` when fewer than `need` points in
all were compared.

(a259) A guard that cannot evaluate does not pass. (a272) It needed one point: it now needs
`need` of them (an input with a value at one candidate point only was accepted on that point),
and the negative points are compared whenever the input has a value there (the first `need`
usable points were positive for most inputs: a reading right on `x > 0` only was accepted for
an input defined on both sides). -/
def agree (lhs rhs : Float → Option CF) (need : ℕ := 3) (tol : Float := 1e-6) : Bool := Id.run do
  let mut nPos := 0
  let mut nNeg := 0
  for t in candPts do
    if nPos ≥ need && nNeg ≥ need then break
    if (if t > 0 then nPos else nNeg) ≥ need then continue
    match lhs t with
    | none => pure ()
    | some a =>
      if !a.isFin || a.abs > 1e12 then pure ()
      else
        if t > 0 then nPos := nPos + 1 else nNeg := nNeg + 1
        match rhs t with
        | some b => if !near tol a b then return false
        | none => return false
  return decide (nPos + nNeg ≥ need)

end RTB.NumEval
