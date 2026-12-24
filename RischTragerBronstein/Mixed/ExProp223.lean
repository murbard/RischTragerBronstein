import RischTragerBronstein.Mixed.FrontExpr
import RischTragerBronstein.Computable.LinSolve

/-!
# (a223) Proposals of an antiderivative on a `where` curve that is linear in its one node

Unverified code. For a curve `∑ cᵢ yⁱ = 0` whose coefficients are rational in `x` and of
degree at most one in a single node `t` (`t = exp(a)` or `t = log(a)`, `a ∈ ℚ(x)`), the field
`ℚ(x, t, y)` is `ℚ(x, y)`: `t = R(x, y) = −A₀(y)/A₁(y)` with the curve written `A₀ + t A₁`, and
the derivation is `x′ = 1`, `y′ = g(x, y) = −(∂ₓA₀ + t ∂ₓA₁ + t′ A₁)/(∂_yA₀ + t ∂_yA₁)`.
`propose` writes the integrand `f = fn/fd ∈ ℚ(x, y)` and looks for

  `f = (A/B)′ + ∑ₖ cₖ Uₖ′/Uₖ`,   `A ∈ ℚ[x, y]`, `cₖ ∈ ℚ`,

with `B = fd/rad(fd)` (times the factors of `fd` that divide the numerator or the denominator of
`R` when the node is an exponential: there a pole keeps its order under the derivation), the `Uₖ`
taken from the factors of the denominators as typed, from the numerator and the denominator of
`R` and from the squarefree part of `fd`; `A` has bounded degrees and the identity, multiplied by
the common denominator, is a linear system over `ℚ` (`CPoly.linSolve`).

The remainder sequences of `bGcd` are made primitive and monic at each step (without it the
rational coefficients grow without bound: `y² log x + y = x` with a double pole did not end).
The rational part alone is tried first (a small system), then with the logarithms.

Nothing is proved here: the proposal is checked by `Curves.MT.exLin` (`Mixed/ExactLin223.lean`)
through `Curves.MT.Front.frontEx` (`Mixed/ExactRead223.lean`), in the tower of the input.
-/

namespace Curves.MT.P223

open Curves.MT.Front

/-- Polynomials in `x` over `ℚ`. -/
abbrev QX := CPoly ℚ
/-- Polynomials in an outer variable (`y`, or the node) with coefficients in `ℚ[x]`. -/
abbrev BP := List (CPoly ℚ)

/-! ### `ℚ[x]` -/

def qT (p : QX) : QX := CPoly.trim p
def qZ (p : QX) : Bool := p.all (· = 0)
def qDeg (p : QX) : ℕ := (qT p).length - 1
def qMonic (p : QX) : QX :=
  let t := qT p
  match t.getLast? with
  | none => []
  | some c => t.map (· / c)
def qGcdAux : ℕ → QX → QX → QX
  | 0, a, _ => a
  | f + 1, a, b => if qZ b then a else qGcdAux f b (CPoly.divMod a b).2
def qGcd (a b : QX) : QX := qMonic (qGcdAux (a.length + b.length + 2) (qT a) (qT b))
def qDiv (a b : QX) : QX := qT (CPoly.divMod a b).1

/-! ### `ℚ[x][y]` -/

def bT (p : BP) : BP := ((p.map qT).reverse.dropWhile List.isEmpty).reverse
def bZ (p : BP) : Bool := p.all qZ
def bAdd : BP → BP → BP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => CPoly.add a b :: bAdd p q
def bScl (c : QX) (p : BP) : BP := p.map (CPoly.mul c)
def bNeg (p : BP) : BP := p.map CPoly.neg
def bSub (p q : BP) : BP := bAdd p (bNeg q)
def bMul : BP → BP → BP
  | [], _ => []
  | a :: p, q => bAdd (bScl a q) ([] :: bMul p q)
def bDegY (p : BP) : ℕ := (bT p).length - 1
def bDegX (p : BP) : ℕ := (p.map qDeg).foldl max 0
def bDx (p : BP) : BP := p.map CPoly.deriv
def bDy (p : BP) : BP := (p.zipIdx.drop 1).map fun (ci : QX × ℕ) ↦ CPoly.smul (ci.2 : ℚ) ci.1
def bCont (p : BP) : QX := p.foldl qGcd []
def bDivQ (p : BP) (c : QX) : BP := p.map fun a ↦ qDiv a c
def bPP (p : BP) : BP :=
  let c := bCont p
  if qZ c then [] else bDivQ (bT p) c

/-- The pseudo-remainder of `a` by `b` in `y`. -/
def bPremAux (b : BP) (lb : QX) (db : ℕ) : ℕ → BP → BP
  | 0, a => a
  | f + 1, a =>
    let a := bT a
    if a.length ≤ db then a
    else
      let la := a.getLastD []
      let k := a.length - 1 - db
      bPremAux b lb db f (bSub (bScl lb a) (List.replicate k [] ++ bScl la b))
def bPrem (a b : BP) : BP :=
  let b := bT b
  bPremAux b (b.getLastD []) (b.length - 1) (a.length + 1) a

/-- The leading rational coefficient made `1`. -/
def bMonic (p : BP) : BP :=
  let t := bT p
  match (t.getLastD []).getLast? with
  | none => t
  | some c => t.map fun a ↦ a.map (· / c)

def bGcdAux : ℕ → BP → BP → BP
  | 0, a, _ => a
  | f + 1, a, b => if bZ b then a else bGcdAux f b (bMonic (bPP (bPrem a b)))
/-- A greatest common divisor in `ℚ[x][y]` (primitive remainder sequence). -/
def bGcd (a b : BP) : BP :=
  let a := bT a
  let b := bT b
  if bZ a then b else if bZ b then a else
  bT (bScl (qGcd (bCont a) (bCont b))
    (bGcdAux (a.length + b.length + 2) (bMonic (bPP a)) (bMonic (bPP b))))

def bDivAux (b : BP) (lb : QX) (db : ℕ) : ℕ → BP → BP → Option BP
  | 0, _, _ => none
  | f + 1, a, q =>
    let a := bT a
    if a.isEmpty then some q
    else if a.length ≤ db then none
    else
      let dm := CPoly.divMod (a.getLastD []) lb
      if !(qZ dm.2) then none else
      let m : BP := List.replicate (a.length - 1 - db) [] ++ [qT dm.1]
      bDivAux b lb db f (bSub a (bMul m b)) (bAdd q m)
/-- The exact quotient, when `b` divides `a`. -/
def bDiv (a b : BP) : Option BP :=
  let b := bT b
  if b.isEmpty then none else bDivAux b (b.getLastD []) (b.length - 1) (a.length + 2) a []

/-! ### `ℚ(x, y)` -/

abbrev RF := BP × BP

def rNorm (r : RF) : RF :=
  let g := bGcd r.1 r.2
  match bDiv r.1 g, bDiv r.2 g with
  | some n, some d => (bT n, bT d)
  | _, _ => (bT r.1, bT r.2)
def rAdd (a b : RF) : RF := (bAdd (bMul a.1 b.2) (bMul b.1 a.2), bMul a.2 b.2)
def rMul (a b : RF) : RF := (bMul a.1 b.1, bMul a.2 b.2)
def rNeg (a : RF) : RF := (bNeg a.1, a.2)
def rInv (a : RF) : RF := (a.2, a.1)
def rQ (c : ℚ) : RF := ([[c]], [[1]])
def rX : RF := ([[0, 1]], [[1]])
/-- The outer variable. -/
def rY : RF := ([[], [1]], [[1]])
def rDx (a : RF) : RF := (bSub (bMul (bDx a.1) a.2) (bMul a.1 (bDx a.2)), bMul a.2 a.2)
def rDy (a : RF) : RF := (bSub (bMul (bDy a.1) a.2) (bMul a.1 (bDy a.2)), bMul a.2 a.2)

/-- A coefficient (rational in `x` and the node) with the node read as `nodeV`. -/
def evR (node : EE) (nodeV : RF) : EE → Option RF
  | .x => some rX
  | .y => none
  | .cst c => some (rQ c)
  | .add a b => do
    let u ← evR node nodeV a
    let v ← evR node nodeV b
    pure (rAdd u v)
  | .mul a b => do
    let u ← evR node nodeV a
    let v ← evR node nodeV b
    pure (rMul u v)
  | .neg a => (evR node nodeV a).map rNeg
  | .inv a => (evR node nodeV a).map rInv
  | e => if e = node then some nodeV else none

/-- `∑ cⱼ yʲ` for coefficients read by `evR`. -/
def evYR (node : EE) (nodeV : RF) (l : List EE) : Option RF :=
  l.foldr (fun e acc ↦ do
    let a ← acc
    let c ← evR node nodeV e
    pure (rNorm (rAdd (rNorm c) (rMul rY a)))) (some ([], [[1]]))

/-! ### The proposal -/

/-- A polynomial in `x` as an expression (Horner, from the leading coefficient). -/
def qEE (p : QX) : EE :=
  match (qT p).reverse with
  | [] => .cst 0
  | c :: r => r.foldl (fun acc a ↦ EE.add (EE.mul acc .x) (.cst a)) (.cst c)

/-- A polynomial in `y` over `ℚ[x]` as its list of coefficient expressions. -/
def bEE (p : BP) : List EE := (bT p).map qEE

/-- The flattened coefficient vector, `W` coefficients in `x` for each of `H` powers of `y`. -/
def enc (W H : ℕ) (p : BP) : CPoly ℚ :=
  (List.range H).flatMap fun j ↦
    let c := p.getD j []
    (List.range W).map fun i ↦ c.getD i 0

structure Prop223 where
  A : BP
  B : BP
  logs : List (ℚ × BP)

/-- One attempt with the degree bounds `dx`, `dy` of `A`. -/
def solve (fn fd gn gd B : BP) (U : List BP) (dx dy : ℕ) : Option Prop223 :=
  let Dg : BP → BP := fun P ↦ bAdd (bMul (bDx P) gd) (bMul (bDy P) gn)
  let PU := U.foldl bMul [[1]]
  let DB := Dg B
  let B2 := bMul B B
  let fdPU := bMul fd PU
  let monos : List (ℕ × ℕ) := (List.range (dy + 1)).flatMap fun j ↦
    (List.range (dx + 1)).map fun i ↦ (i, j)
  let colsA := monos.map fun (ij : ℕ × ℕ) ↦
    let m : BP := List.replicate ij.2 [] ++ [List.replicate ij.1 0 ++ [1]]
    bMul (bSub (bMul (Dg m) B) (bMul m DB)) fdPU
  let fdB2 := bMul fd B2
  let colsC := U.zipIdx.map fun (ui : BP × ℕ) ↦
    let rest := (U.zipIdx.filter fun (vj : BP × ℕ) ↦ vj.2 ≠ ui.2).foldl
      (fun acc (vj : BP × ℕ) ↦ bMul acc vj.1) [[1]]
    bMul (bMul (Dg ui.1) fdB2) rest
  let rhs := bMul (bMul fn gd) (bMul B2 PU)
  let all := rhs :: (colsA ++ colsC)
  let W := (all.map bDegX).foldl max 0 + 1
  let H := (all.map List.length).foldl max 0
  match CPoly.linSolve ((colsA ++ colsC).map (enc W H)) (enc W H rhs) with
  | none => none
  | some sol =>
    let A : BP := (List.range (dy + 1)).map fun j ↦
      (List.range (dx + 1)).map fun i ↦ sol.getD (j * (dx + 1) + i) 0
    let cs := sol.drop monos.length
    let r := rNorm (A, B)
    some ⟨r.1, r.2, (U.zipIdx.filterMap fun (ui : BP × ℕ) ↦
      let c := cs.getD ui.2 0
      if c = 0 then none else some (c, ui.1))⟩

/-- **The proposal** (unverified). `node`: the one node of the curve and the integrand, `isExp`
its kind, `arg` its argument (rational in `x`); `ps` the coefficients `c₀ … cₙ` of the
curve, `es`, `ds` those of the numerator and the denominator of the integrand as polynomials in
`y`; `facs` the factors of the denominators as typed, each a quotient of two polynomials in
`y`. -/
def propose (node : EE) (isExp : Bool) (arg : EE) (ps es ds : List EE)
    (facs : List (List EE × List EE)) : Option Prop223 := do
  -- the curve, linear in the node `s`: `A₀(y) + s A₁(y)`
  let sV : RF := rY
  let cf ← ps.mapM fun e ↦ (evR node sV e).map rNorm
  let lin ← cf.mapM fun (c : RF) ↦
    if c.2.length ≤ 1 ∧ c.1.length ≤ 2 then
      some ((c.1.getD 0 [], c.2.getD 0 [1]), (c.1.getD 1 [], c.2.getD 0 [1]))
    else none
  -- as rational functions of `x` (constant in `y`), then polynomials in `y`
  let cA0 : List RF := lin.map fun l ↦ ([l.1.1], [l.1.2])
  let cA1 : List RF := lin.map fun l ↦ ([l.2.1], [l.2.2])
  let sumY : List RF → RF := fun l ↦ l.foldr (fun c acc ↦ rNorm (rAdd c (rMul rY acc))) ([], [[1]])
  let A0 := sumY cA0
  let A1 := sumY cA1
  if bZ A1.1 then none
  let R := rNorm (rNeg (rMul A0 (rInv A1)))
  -- the derivative of the node
  let a ← evR node sV arg
  if a.1.length > 1 ∨ a.2.length > 1 then none
  let tp := if isExp then rNorm (rMul (rDx a) R) else rNorm (rMul (rDx a) (rInv a))
  -- `y′`
  let gN := rAdd (rDx A0) (rAdd (rMul R (rDx A1)) (rMul tp A1))
  let gD := rAdd (rDy A0) (rMul R (rDy A1))
  if bZ (rNorm gD).1 then none
  let g := rNorm (rNeg (rMul gN (rInv gD)))
  -- the integrand
  let Nu ← evYR node R es
  let De ← evYR node R ds
  if bZ De.1 then none
  let f := rNorm (rMul Nu (rInv De))
  let fn := f.1
  let fd := f.2
  let gn := g.1
  let gd := g.2
  -- the denominator of the rational part
  let c := bCont fd
  let fdp := bPP fd
  let B0 := bScl (qGcd c (CPoly.deriv c)) (bGcd fdp (bDy fdp))
  let Bs := if isExp then bGcd fd (bMul R.1 R.2) else [[1]]
  let B := bT (bMul B0 Bs)
  -- the candidates for the logarithms
  let parts : BP → List BP := fun p ↦ [bPP p, [bCont p]]
  let typed : List BP := facs.flatMap fun (nd : List EE × List EE) ↦
    match evYR node R nd.1, evYR node R nd.2 with
    | some u, some v =>
      let q := rNorm (rMul u (rInv v))
      parts q.1 ++ parts q.2
    | _, _ => []
  let sq : List BP := match bDiv fdp (bGcd fdp (bDy fdp)) with
    | some s => [s]
    | none => []
  let cq : List BP := [[qDiv c (qGcd c (CPoly.deriv c))]]
  let U0 := (typed ++ parts R.1 ++ parts R.2 ++ sq ++ cq).map bMonic
  let U1 := (U0.filter fun u ↦ bDegY u + bDegX u > 0).eraseDups
  -- at most 8 candidates, of total degree at most 14 in `y`
  let U := (U1.foldl (fun (acc : List BP × ℕ) u ↦
    if acc.1.length < 8 ∧ acc.2 + bDegY u ≤ 14 then (acc.1 ++ [u], acc.2 + bDegY u) else acc)
    ([], 0)).1
  let gam : ℤ := (bDegY gn : ℤ) - (bDegY gd : ℤ)
  let ey : ℕ := ((bDegY fn : ℤ) - (bDegY fd : ℤ) - gam + 1).toNat
  let ex : ℕ := ((bDegX fn : ℤ) - (bDegX fd : ℤ)).toNat
  -- the rational part alone first (a small system), then with the logarithms
  [(false, 1, 1), (true, 1, 1), (true, 3, 3)].findSome? fun (d : Bool × ℕ × ℕ) ↦
    solve fn fd gn gd B (if d.1 then U else []) (min 8 (bDegX B + ex + d.2.1))
      (min 12 (bDegY B + ey + d.2.2))

/-! ### Printing -/

def qStr (c : ℚ) : String :=
  if c.den = 1 then toString c.num else s!"{c.num}/{c.den}"

/-- A polynomial in `x`, `y` as a sum of monomials. -/
def bStr (p : BP) : String :=
  let ts : List String := (bT p).zipIdx.flatMap fun (cj : QX × ℕ) ↦
    cj.1.zipIdx.filterMap fun (ai : ℚ × ℕ) ↦
      if ai.1 = 0 then none else
      let mx := if ai.2 = 0 then "" else if ai.2 = 1 then "x" else s!"x^{ai.2}"
      let my := if cj.2 = 0 then "" else if cj.2 = 1 then "y" else s!"y^{cj.2}"
      let mm := if mx = "" then my else if my = "" then mx else mx ++ "*" ++ my
      let cs := if ai.1 < 0 then s!"({qStr ai.1})" else qStr ai.1
      some (if mm = "" then cs else if ai.1 = 1 then mm else cs ++ "*" ++ mm)
  if ts.isEmpty then "0" else " + ".intercalate ts.reverse

/-- The proposed antiderivative as text. -/
def Prop223.str (w : Prop223) : String :=
  let rat := if bZ w.A then [] else
    [if bT w.B = [[1]] then bStr w.A else s!"({bStr w.A})/({bStr w.B})"]
  let lg := w.logs.map fun (cU : ℚ × BP) ↦
    (if cU.1 = 1 then "" else s!"({qStr cU.1})*") ++ s!"log({bStr cU.2})"
  if rat.isEmpty ∧ lg.isEmpty then "0" else " + ".intercalate (rat ++ lg)

end Curves.MT.P223
