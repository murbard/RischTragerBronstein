import RischTragerBronstein.Mixed.KumGen
import RischTragerBronstein.Mixed.KumBiquad
import RischTragerBronstein.Mixed.FrontTotalCurve
import RischTragerBronstein.Mixed.FrontShapeFast
import RischTragerBronstein.Algebraic.SupMobFront
import RischTragerBronstein.Algebraic.NFSplit
import RischTragerBronstein.Algebraic.NFRootsZ
import RischTragerBronstein.Computable.QuickFactor

/-!
# The certificate search inside the total decision over `yⁿ = p(x)`

`kumDecideTotal cs n p hk e h` answers for every list of certificates `cs`
(`kumDecideTotal_spec`); without certificates it runs the total integrator `integrateKum`, whose
number-field loop can take minutes (`x/sqrt(x^4+1)`, `sqrt(x^4+x+2)`, `root(x^4+1, 4)`). The tool
finds certificates for these in milliseconds (`RTB.CLI.kumCertsAux`): changes of variables onto
quotient curves, then a residue-free class or a front end over a small number field.

Here that search is a **total** function of the library (`kumCertsT`, `kumCertsAll`: structural
recursion on its fuel, on a copy `KS.PE` of the tool's expression type; written as a plan
`kumPlanC` of the steps on one curve and a run `kumCertsM` of the plans that shares what the
curves have in common), and

* `kumDecideTotalS cs n p hk e h`: the certificates proposed by the search for `e` itself, run by
  `KumCert.run`, then `kumDecideTotal cs n p hk e h`;
* **`kumDecideTotalS_eq`**: `kumDecideTotalS = kumDecideTotal`. On a curve that passes `kumOK`
  a realization generating its field exists (`MTower.exists_of_base`, `hasBase_of_kumOK`), and in
  it both answers are the decision (`kumDecide_spec`, `kumDecideTotal_spec`);
* `@[csimp]` **`totalRN_eq_totalRNS`**, **`totalR_eq_totalRS`**,
  **`biquadTotal_eq_biquadTotalS`**: the compiled code of the total decisions on one curve
  (`totalRN`, used by `Uni.uDecide` through `Dec.total`; `totalR`, the square roots of `multiT`;
  `biquadTotal`, two square roots) runs the search first. The functions, their theorems and their
  answers are unchanged: only the time is.

The search is not verified and needs not be: nothing about its result is used but the soundness
of `KumCert.run`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

namespace KS

open Curves Curves.MT CPoly

/-- Parsed expressions. -/
inductive PE where
  | x
  | num (q : ℚ)
  | add (a b : PE)
  | mul (a b : PE)
  | neg (a : PE)
  | inv (a : PE)
  | exp (a : PE)
  | log (a : PE)
  | root (n : ℕ) (a : PE)
  | sin (a : PE)
  | cos (a : PE)
  | atan (a : PE)
  deriving Repr, Inhabited, DecidableEq

/-- `√a`. -/
abbrev PE.sqrt (a : PE) : PE := .root 2 a

/-- The value of a constant expression. -/
def PE.const? : PE → Option ℚ
  | .num q => some q
  | .add a b => do pure ((← a.const?) + (← b.const?))
  | .mul a b => do pure ((← a.const?) * (← b.const?))
  | .neg a => do pure (-(← a.const?))
  | .inv a => do let q ← a.const?; if q = 0 then none else pure q⁻¹
  | _ => none

/-- `aᵏ` by repeated multiplication. -/
def PE.npow (a : PE) : ℕ → PE
  | 0 => .num 1
  | 1 => a
  | k + 1 => .mul (PE.npow a k) a

/-- `a ^ q` for a constant `q`: a power of the `q.den`-th root. -/
def PE.qpow (a : PE) (q : ℚ) : PE :=
  let b : PE := if q.den = 1 then a else .root q.den a
  if 0 ≤ q.num then b.npow q.num.toNat else .inv (b.npow (-q.num).toNat)

/-- Radical-free expressions. -/
def PE.toEE : PE → Option EE
  | .x => some .x
  | .num q => some (.cst q)
  | .add a b => do pure (.add (← a.toEE) (← b.toEE))
  | .mul a b => do pure (.mul (← a.toEE) (← b.toEE))
  | .neg a => do pure (.neg (← a.toEE))
  | .inv a => do pure (.inv (← a.toEE))
  | .exp a => do pure (.exp (← a.toEE))
  | .log a => do pure (.log (← a.toEE))
  | .root _ _ | .sin _ | .cos _ | .atan _ => none

/-- Radicals replaced by `y` (for a base curve `yⁿ = s(x)`). -/
def PE.toEEy : PE → EE
  | .x => .x
  | .num q => .cst q
  | .add a b => .add a.toEEy b.toEEy
  | .mul a b => .mul a.toEEy b.toEEy
  | .neg a => .neg a.toEEy
  | .inv a => .inv a.toEEy
  | .exp a => .exp a.toEEy
  | .log a => .log a.toEEy
  | .root _ _ | .sin _ | .cos _ | .atan _ => .y

/-- The distinct radicals `(n, a)`, innermost first. -/
def PE.radicands : PE → List (ℕ × PE)
  | .x | .num _ => []
  | .add a b | .mul a b =>
    let l := a.radicands
    l ++ b.radicands.filter fun e ↦ !l.contains e
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .atan a => a.radicands
  | .root n a => let l := a.radicands; if l.contains (n, a) then l else l ++ [(n, a)]

/-! ### Radicands that are rational functions of `x`

`(p/q)^(1/n) = r s^(1/n) / q` with `p qⁿ⁻¹ = s rⁿ`, `s` free of `n`-th powers (Yun's algorithm).
This rewriting is part of the unverified reading of the input, like the parser. -/

section Rat

open Curves CPoly

/-- A polynomial as an expression (Horner). -/
def PE.ofPoly : List ℚ → PE
  | [] => .num 0
  | [c] => .num c
  | c :: p =>
    let t : PE := if p = [1] then .x else .mul .x (PE.ofPoly p)
    if c = 0 then t else .add (.num c) t

/-- A rational function of `x` as a quotient of polynomials. -/
def PE.rat? : PE → Option (CPoly ℚ × CPoly ℚ)
  | .x => some ([0, 1], [1])
  | .num q => some ([q], [1])
  | .add a b => do
    let (p, q) ← a.rat?
    let (p', q') ← b.rat?
    pure (trim (CPoly.add (CPoly.mul p q') (CPoly.mul p' q)), trim (CPoly.mul q q'))
  | .mul a b => do
    let (p, q) ← a.rat?
    let (p', q') ← b.rat?
    pure (trim (CPoly.mul p p'), trim (CPoly.mul q q'))
  | .neg a => do let (p, q) ← a.rat?; pure (CPoly.neg p, q)
  | .inv a => do let (p, q) ← a.rat?; if (trim p).isEmpty then none else pure (q, p)
  | _ => none

def qgcd (p q : CPoly ℚ) : CPoly ℚ :=
  let g := trim (egcd p q).1
  CPoly.smul (lead g)⁻¹ g

def qdiv (p q : CPoly ℚ) : CPoly ℚ := trim (divMod p q).1

def ppow (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => trim (CPoly.mul (ppow p k) p)

/-- Yun: the factors `a₁, a₂, …` with `f = c ∏ aᵢⁱ`. -/
def yunLoop : ℕ → CPoly ℚ → CPoly ℚ → List (CPoly ℚ)
  | 0, _, _ => []
  | fuel + 1, b, d =>
    if (trim b).length ≤ 1 then [] else
      let a := qgcd b d
      let b' := qdiv b a
      a :: yunLoop fuel b' (trim (CPoly.sub (qdiv d a) (deriv b')))

def yun (f : CPoly ℚ) : List (CPoly ℚ) :=
  let f' := deriv f
  let a0 := qgcd f f'
  let b := qdiv f a0
  yunLoop f.length b (trim (CPoly.sub (qdiv f' a0) (deriv b)))

/-- `f = s rⁿ` with `s` free of `n`-th powers. -/
def rootSplit (n : ℕ) (f : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let fs := (yun f).zipIdx
  let r := fs.foldl (fun acc (a, i) ↦ trim (CPoly.mul acc (ppow a ((i + 1) / n)))) [1]
  (qdiv f (ppow r n), r)

/-- A square root in `ℚ`, if there is one. -/
def qsqrt? (c : ℚ) : Option ℚ :=
  if 0 ≤ c.num ∧ c.num.toNat.sqrt ^ 2 = c.num.toNat ∧ c.den.sqrt ^ 2 = c.den then
    some ((c.num.toNat.sqrt : ℚ) / c.den.sqrt)
  else none

/-- An `n`-th root of a natural number, if there is one. -/
def nroot? (n m : ℕ) : Option ℕ := (List.range (m + 2)).find? fun r ↦ r ^ n = m

/-- An `n`-th root in `ℚ`, if there is one. -/
def qroot? (n : ℕ) (c : ℚ) : Option ℚ :=
  if n = 2 then qsqrt? c
  else if c.num.natAbs > 10 ^ 6 ∨ c.den > 10 ^ 6 then none
  else if c.num < 0 ∧ n % 2 = 0 then none
  else do
    let a ← nroot? n c.num.natAbs
    let b ← nroot? n c.den
    pure ((if c.num < 0 then -1 else 1) * (a : ℚ) / b)

/-- Rewrite the radicals with radicands rational in `x`. -/
def PE.simpRad : PE → PE
  | .x => .x
  | .num q => .num q
  | .add a b => .add a.simpRad b.simpRad
  | .mul a b => .mul a.simpRad b.simpRad
  | .neg a => .neg a.simpRad
  | .inv a => .inv a.simpRad
  | .exp a => .exp a.simpRad
  | .log a => .log a.simpRad
  | .sin a => .sin a.simpRad
  | .cos a => .cos a.simpRad
  | .atan a => .atan a.simpRad
  | .root n a =>
    let a' := a.simpRad
    match a'.rat? with
    | none => .root n a'
    | some (p, q) =>
      let (s, r) := rootSplit n (trim (CPoly.mul p (ppow q (n - 1))))
      let co : PE := if trim q = [1] then PE.ofPoly r else .mul (PE.ofPoly r) (.inv (PE.ofPoly q))
      let co' : PE := if co = .num 1 then .root n (PE.ofPoly s)
        else .mul co (.root n (PE.ofPoly s))
      -- `s = c Qᵉ` with `Q` squarefree: `s^(1/n) = ((c₂ Q)^(1/n′))^e′`, `n′ = n/gcd`, `e′ = e/gcd`
      let pure : Option PE :=
        match ((yun s).zipIdx.filter fun (ai : CPoly ℚ × ℕ) ↦ 2 ≤ (trim ai.1).length) with
        | [(Q, i)] =>
          let e := i + 1
          let g := Nat.gcd e n
          let n' := n / g
          let e' := e / g
          if e < 2 ∨ n' < 2 then none
          else do
            let c1 ← if g = 1 then some (lead (trim s)) else qroot? g (lead (trim s))
            let c2 ← if e' = 1 then some c1 else qroot? e' c1
            let th : PE := .root n' (PE.ofPoly (CPoly.smul c2 Q))
            pure (if co = .num 1 then th.npow e' else .mul co (th.npow e'))
        | _ => none
      match s with
      | [] => .num 0
      | [c] => match qroot? n c with
        | some d => .mul (.num d) co
        | none => co'
      | _ => pure.getD co'

/-! ### Rational functions and the canonical form `∑ⱼ Rⱼ(x) θʲ` -/

/-- A rational function: numerator and monic denominator, in lowest terms. -/
structure RF where
  num : CPoly ℚ
  den : CPoly ℚ
  deriving DecidableEq, Inhabited, Repr

namespace RF

def mk' (p q : CPoly ℚ) : RF :=
  let p := trim p
  let q := trim q
  if p.isEmpty || q.isEmpty then ⟨[], [1]⟩ else
    let g := qgcd p q
    let p' := qdiv p g
    let q' := qdiv q g
    let c := (lead q')⁻¹
    ⟨CPoly.smul c p', CPoly.smul c q'⟩

def zero : RF := ⟨[], [1]⟩
def ofPoly (p : CPoly ℚ) : RF := mk' p [1]
def isZ (a : RF) : Bool := a.num.isEmpty
def add (a b : RF) : RF :=
  mk' (CPoly.add (CPoly.mul a.num b.den) (CPoly.mul b.num a.den)) (CPoly.mul a.den b.den)
def neg (a : RF) : RF := ⟨CPoly.neg a.num, a.den⟩
def sub (a b : RF) : RF := add a (neg b)
def mul (a b : RF) : RF := mk' (CPoly.mul a.num b.num) (CPoly.mul a.den b.den)
def inv (a : RF) : RF := mk' a.den a.num

def toPE (a : RF) : PE :=
  if a.den = [1] then PE.ofPoly a.num else .mul (PE.ofPoly a.num) (.inv (PE.ofPoly a.den))

end RF

/-- A rational number as text. -/
def qStr (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- A polynomial as text. -/
def polyStr (p : CPoly ℚ) : String :=
  let ts := (p.zipIdx.filter fun ci ↦ ci.1 ≠ 0).map fun ci ↦
    let m := if ci.2 = 1 then "x" else s!"x^{ci.2}"
    if ci.2 = 0 then qStr ci.1 else if ci.1 = 1 then m else if ci.1 = -1 then "-" ++ m
    else qStr ci.1 ++ "*" ++ m
  if ts.isEmpty then "0" else (" + ".intercalate ts).replace "+ -" "- "

def rfStr (a : RF) : String :=
  if a.den = [1] then polyStr a.num else "(" ++ polyStr a.num ++ ")/(" ++ polyStr a.den ++ ")"

/-- Vectors `∑ⱼ vⱼ θʲ` (`j < n`), `θⁿ = s`. -/
abbrev RVec := List RF

def rvGet (v : RVec) (j : ℕ) : RF := v.getD j RF.zero

def rvMul (n : ℕ) (s : RF) (u v : RVec) : RVec :=
  (List.range n).map fun k ↦
    (List.range n).foldl (fun acc i ↦
      let lo := if i ≤ k then RF.mul (rvGet u i) (rvGet v (k - i)) else RF.zero
      let hi := if k + n - i < n then RF.mul s (RF.mul (rvGet u i) (rvGet v (k + n - i)))
        else RF.zero
      RF.add acc (RF.add lo hi)) RF.zero

/-- Gauss–Jordan elimination: `n` rows of `n` coefficients followed by the right side. -/
def rfSolve (n : ℕ) (rows : List (List RF)) : Option (List RF) := Id.run do
  let mut m := rows.toArray
  for c in [0:n] do
    let mut piv : Option ℕ := none
    for r in [c:n] do
      if piv.isNone && !(rvGet m[r]! c).isZ then piv := some r
    match piv with
    | none => return none
    | some r =>
      let rowR := m[r]!
      let rowC := m[c]!
      let pinv := (rvGet rowR c).inv
      let rowN := rowR.map (RF.mul pinv)
      m := (m.set! r rowC).set! c rowN
      for r2 in [0:n] do
        if r2 != c then
          let f := rvGet m[r2]! c
          if !f.isZ then
            m := m.set! r2 (List.zipWith (fun a b ↦ RF.sub a (RF.mul f b)) m[r2]! rowN)
  return some (m.toList.map fun row ↦ rvGet row n)

/-- The inverse in `ℚ(x)[θ]/(θⁿ − s)`. -/
def rvInv (n : ℕ) (s : RF) (v : RVec) : Option RVec :=
  let e (j : ℕ) : RVec := (List.range n).map fun i ↦ if i = j then RF.ofPoly [1] else RF.zero
  let cols := (List.range n).map fun j ↦ rvMul n s v (e j)
  let rows := (List.range n).map fun i ↦
    (cols.map fun c ↦ rvGet c i) ++ [if i = 0 then RF.ofPoly [1] else RF.zero]
  rfSolve n rows

/-- The canonical form of an expression rational in `x` and `θ = s^(1/n)`. -/
def PE.canon (n : ℕ) (s : CPoly ℚ) : PE → Option RVec
  | .x => some (RF.ofPoly [0, 1] :: List.replicate (n - 1) RF.zero)
  | .num q => some (RF.ofPoly [q] :: List.replicate (n - 1) RF.zero)
  | .add a b => do
    let u ← PE.canon n s a
    let v ← PE.canon n s b
    pure ((List.range n).map fun i ↦ RF.add (rvGet u i) (rvGet v i))
  | .mul a b => do pure (rvMul n (RF.ofPoly s) (← PE.canon n s a) (← PE.canon n s b))
  | .neg a => do pure ((← PE.canon n s a).map RF.neg)
  | .inv a => do rvInv n (RF.ofPoly s) (← PE.canon n s a)
  | .root m b =>
    if m = n ∧ b = PE.ofPoly s then
      some ((List.range n).map fun i ↦ if i = 1 then RF.ofPoly [1] else RF.zero)
    else none
  | _ => none

/-- The expression `∑ⱼ vⱼ θʲ`. -/
def rvToPE (n : ℕ) (s : CPoly ℚ) (v : RVec) : PE :=
  let th : PE := .root n (PE.ofPoly s)
  let ts := (v.zipIdx.filter fun ci ↦ !ci.1.isZ).map fun ci ↦
    if ci.2 = 0 then ci.1.toPE else .mul ci.1.toPE (th.npow ci.2)
  match ts with
  | [] => .num 0
  | t :: ts => ts.foldl .add t

/-- An expression in `x`, `y` with `y` read as the radical. -/
def eeToPE (n : ℕ) (sp : CPoly ℚ) : EE → PE
  | .x => .x
  | .y => .root n (PE.ofPoly sp)
  | .cst c => .num c
  | .add a b => .add (eeToPE n sp a) (eeToPE n sp b)
  | .mul a b => .mul (eeToPE n sp a) (eeToPE n sp b)
  | .neg a => .neg (eeToPE n sp a)
  | .inv a => .inv (eeToPE n sp a)
  | .exp a => .exp (eeToPE n sp a)
  | .log a => .log (eeToPE n sp a)

/-- `∑ⱼ vⱼ yʲ` as an expression. -/
def rvToEE (v : RVec) : EE :=
  (v.zipIdx.filter fun (ci : RF × ℕ) ↦ !ci.1.isZ).foldl (fun (acc : EE) (ci : RF × ℕ) ↦
    EE.add acc (EE.mul (EE.mul (polyE ci.1.num) (EE.inv (polyE ci.1.den))) (EE.pow EE.y ci.2)))
    (EE.cst 0)

/-- The canonical form `∑ⱼ Rⱼ(x) yʲ` of an expression in `x`, `y` (used to keep antiderivative
candidates small; a candidate is checked afterwards, so nothing is trusted here). -/
def canonEE (n : ℕ) (sp : CPoly ℚ) (e : EE) : EE :=
  match PE.canon n sp (eeToPE n sp e) with
  | some v => rvToEE v
  | none => e

/-! ### Substitutions

For `yⁿ = b x + c` and for conics `y² = s(x)` with a rational point (or a square leading
coefficient) the classical substitutions (`Genus0AutoPt`, `Genus0AutoSq`) turn the integrand into
a radical-free one. The substitution is applied to the parsed expression (unverified reading of
the input, as for the parser; the substituted integrand is echoed). -/

/-- A parametrisation: `x = X(u)`, `y = Y(u)`, `dx = D(u) du`, and the description of `u`. -/
structure Param where
  X : PE
  Y : PE
  D : PE
  desc : String → String
  /-- `u` as an expression in `x`, `y` -/
  U : EE

def pdiv (p q : List ℚ) : PE := .mul (PE.ofPoly p) (.inv (PE.ofPoly q))

/-- Candidates for the abscissa of a rational point. -/
def ptCands : List ℚ :=
  (List.range 21).flatMap fun n ↦ (List.range 6).flatMap fun d ↦
    [(n : ℚ) / (d + 1), -(n : ℚ) / (d + 1)]

/-- The parametrisation of `yⁿ = c + b x` or of `y² = c + b x + a x²`, if one is found. -/
def curveParam (n : ℕ) (s : List ℚ) : Option Param :=
  match s with
  | [c, b] =>
    -- `u = y`, `x = (uⁿ − c)/b`
    some ⟨PE.ofPoly ((-c / b) :: (List.replicate (n - 1) 0 ++ [1 / b])), .x,
      PE.ofPoly (List.replicate (n - 1) 0 ++ [(n : ℚ) / b]), fun u ↦ u ++ " = y", EE.y⟩
  | [c, b, a] =>
    if n ≠ 2 then none else
    let ev (x0 : ℚ) : ℚ := c + b * x0 + a * x0 * x0
    let roots : List ℚ := match qsqrt? (b * b - 4 * a * c) with
      | some r => [(-b + r) / (2 * a)]
      | none => []
    match (roots ++ ptCands).findSome? fun x0 ↦ (qsqrt? (ev x0)).map fun y0 ↦ (x0, y0) with
    | some (x0, y0) =>
      -- `u = (y − y₀)/(x − x₀)`: `x = x₀ + (d − 2y₀u)/(u² − a)`, `y = y₀ + u (x − x₀)`,
      -- `dx = −2y/(u² − a) du`
      let d := 2 * a * x0 + b
      let den : List ℚ := [-a, 0, 1]
      let X : List ℚ := [d - a * x0, -2 * y0, x0]
      let Y : List ℚ := [-a * y0, d, -y0]
      some ⟨pdiv X den, pdiv Y den, .mul (.num (-2)) (pdiv Y (trim (CPoly.mul den den))),
        fun u ↦ s!"{u} = (y - {y0})/(x - {x0})",
        EE.mul (EE.sub EE.y (EE.cst y0)) (EE.inv (EE.sub EE.x (EE.cst x0)))⟩
    | none =>
      match qsqrt? a with
      | some s0 =>
        -- `u = y − s₀x`: `x = (c − u²)/(2s₀u − b)`, `y = (s₀u² − bu + s₀c)/(2s₀u − b)`,
        -- `dx = −2(s₀u² − bu + s₀c)/(2s₀u − b)² du`
        let den : List ℚ := [-b, 2 * s0]
        let Y : List ℚ := [s0 * c, -b, s0]
        some ⟨pdiv [c, 0, -1] den, pdiv Y den,
          .mul (.num (-2)) (pdiv Y (trim (CPoly.mul den den))), fun u ↦ s!"{u} = y - {s0}*x",
          EE.sub EE.y (EE.mul (EE.cst s0) EE.x)⟩
      | none => none
  | _ => none

/-- Substitute `x ↦ X`, every radical `↦ Y`. -/
def PE.subst (X Y : PE) : PE → PE
  | .x => X
  | .num q => .num q
  | .add a b => .add (PE.subst X Y a) (PE.subst X Y b)
  | .mul a b => .mul (PE.subst X Y a) (PE.subst X Y b)
  | .neg a => .neg (PE.subst X Y a)
  | .inv a => .inv (PE.subst X Y a)
  | .exp a => .exp (PE.subst X Y a)
  | .log a => .log (PE.subst X Y a)
  | .sin a => .sin (PE.subst X Y a)
  | .cos a => .cos (PE.subst X Y a)
  | .atan a => .atan (PE.subst X Y a)
  | .root _ _ => Y

/-- Substitute `x ↦ X` and the radical `a^(1/n) ↦ Y` only. -/
def PE.substRoot (X Y : PE) (n : ℕ) (a : PE) : PE → PE
  | .x => X
  | .num q => .num q
  | .add u v => .add (PE.substRoot X Y n a u) (PE.substRoot X Y n a v)
  | .mul u v => .mul (PE.substRoot X Y n a u) (PE.substRoot X Y n a v)
  | .neg u => .neg (PE.substRoot X Y n a u)
  | .inv u => .inv (PE.substRoot X Y n a u)
  | .exp u => .exp (PE.substRoot X Y n a u)
  | .log u => .log (PE.substRoot X Y n a u)
  | .sin u => .sin (PE.substRoot X Y n a u)
  | .cos u => .cos (PE.substRoot X Y n a u)
  | .atan u => .atan (PE.substRoot X Y n a u)
  | .root m b => if m = n ∧ b = a then Y else .root m (PE.substRoot X Y n a b)

/-- `c` if the expression is `c x`. -/
def PE.linCoeff? (a : PE) : Option ℚ :=
  match a.rat? with
  | some (p, q) =>
    let r := RF.mk' p q
    match r.num, r.den with
    | [0, c], [1] => some c
    | _, _ => none
  | none => none

/-- A common measure of two rationals. -/
def qgcdRat (a b : ℚ) : ℚ :=
  (Nat.gcd (a.num.natAbs * b.den) (b.num.natAbs * a.den) : ℚ) / (a.den * b.den)

/-- The arguments of the outermost `exp`s. -/
def PE.expArgs : PE → List PE
  | .x | .num _ => []
  | .add a b | .mul a b =>
    let l := a.expArgs
    l ++ b.expArgs.filter fun e ↦ !l.contains e
  | .neg a | .inv a | .log a | .root _ a | .sin a | .cos a | .atan a => a.expArgs
  | .exp a => [a]

/-- Replace `exp(k q₀ x)` by `xᵏ`; `none` if `x` occurs elsewhere. -/
def PE.expSubst (q0 : ℚ) : PE → Option PE
  | .x => none
  | .num q => some (.num q)
  | .add a b => do pure (.add (← PE.expSubst q0 a) (← PE.expSubst q0 b))
  | .mul a b => do pure (.mul (← PE.expSubst q0 a) (← PE.expSubst q0 b))
  | .neg a => do pure (.neg (← PE.expSubst q0 a))
  | .inv a => do pure (.inv (← PE.expSubst q0 a))
  | .log a => do pure (.log (← PE.expSubst q0 a))
  | .root n a => do pure (.root n (← PE.expSubst q0 a))
  | .exp a => do
    let c ← a.linCoeff?
    let k := c / q0
    if k.den = 1 then pure (PE.qpow .x k) else none
  | .sin _ | .cos _ | .atan _ => none

/-- Write every `exp(c x)` as a power of the common generator `exp(q₀ x)`. -/
def PE.normExpWith (q0 : ℚ) : PE → PE
  | .x => .x
  | .num q => .num q
  | .add a b => .add (PE.normExpWith q0 a) (PE.normExpWith q0 b)
  | .mul a b => .mul (PE.normExpWith q0 a) (PE.normExpWith q0 b)
  | .neg a => .neg (PE.normExpWith q0 a)
  | .inv a => .inv (PE.normExpWith q0 a)
  | .log a => .log (PE.normExpWith q0 a)
  | .root n a => .root n (PE.normExpWith q0 a)
  | .sin a => .sin (PE.normExpWith q0 a)
  | .cos a => .cos (PE.normExpWith q0 a)
  | .atan a => .atan (PE.normExpWith q0 a)
  | .exp a =>
    match a.linCoeff? with
    | some c =>
      let k := c / q0
      if k.den = 1 ∧ k ≠ 1 then PE.qpow (.exp (PE.ofPoly [0, q0])) k else .exp a
    | none => .exp (PE.normExpWith q0 a)

/-- `PE.normExpWith` for the common measure of the exponents, when there are several. -/
def PE.normExp (p : PE) : PE :=
  match p.expArgs.filterMap PE.linCoeff? with
  | c :: d :: cs => PE.normExpWith ((d :: cs).foldl qgcdRat (if c < 0 then -c else c)) p
  | _ => p

/-- The substitution `u = exp(q₀ x)`: `q₀` and the integrand in `u` (with `dx = du/(q₀ u)`). -/
def PE.expSub? (p : PE) : Option (ℚ × PE) := do
  let cs ← p.expArgs.mapM PE.linCoeff?
  match cs with
  | [] => none
  | c :: cs =>
    let q0 := cs.foldl qgcdRat (if c < 0 then -c else c)
    let q ← PE.expSubst q0 p
    pure (q0, .mul q (.inv (.mul (.num q0) .x)))

/-- Replace the radical `a^(1/n)` by `R` and `x` by `X`. -/
def PE.substRootBy (X R : PE) (n : ℕ) (a : PE) : PE → PE
  | .x => X
  | .num q => .num q
  | .add u v => .add (PE.substRootBy X R n a u) (PE.substRootBy X R n a v)
  | .mul u v => .mul (PE.substRootBy X R n a u) (PE.substRootBy X R n a v)
  | .neg u => .neg (PE.substRootBy X R n a u)
  | .inv u => .inv (PE.substRootBy X R n a u)
  | .exp u => .exp (PE.substRootBy X R n a u)
  | .log u => .log (PE.substRootBy X R n a u)
  | .sin u => .sin (PE.substRootBy X R n a u)
  | .cos u => .cos (PE.substRootBy X R n a u)
  | .atan u => .atan (PE.substRootBy X R n a u)
  | .root m b => if m = n ∧ b = a then R else .root m (PE.substRootBy X R n a b)

/-- `s = c (x + b₁)^i (x + b₂)^j` with `n ∣ i + j`: the data `(c, b₁, i, b₂, j)`. -/
def twoLinear (n : ℕ) (s : CPoly ℚ) : Option (ℚ × ℚ × ℕ × ℚ × ℕ) :=
  match ((yun s).zipIdx.filter fun (ai : CPoly ℚ × ℕ) ↦ 2 ≤ (trim ai.1).length) with
  | [(L1, i), (L2, j)] =>
    match trim L1, trim L2 with
    | [b1, _], [b2, _] =>
      if (i + 1 + j + 1) % n = 0 then some (lead (trim s), b1, i + 1, b2, j + 1) else none
    | _, _ => none
  | _ => none

/-- The parametrisation of `yⁿ = c (x + b₁) (x + b₂)^j`, `n ∣ 1 + j` (one factor of multiplicity
one): `u = y/(x + b₂)^m`, `m = (1 + j)/n`, `uⁿ = c (x + b₁)/(x + b₂)`. -/
def twoParam (n : ℕ) (s : CPoly ℚ) : Option Param :=
  match twoLinear n s with
  | some (c, b1, i, b2, j) =>
    let go (b1 b2 : ℚ) (j : ℕ) : Option Param :=
      if n = 0 ∨ c = 0 ∨ b1 = b2 then none
      else
        let m := (1 + j) / n
        let den : List ℚ := c :: (List.replicate (n - 1) 0 ++ [-1])
        let numX : List ℚ := (-b1 * c) :: (List.replicate (n - 1) 0 ++ [b2])
        let k : ℚ := c * (b2 - b1)
        some ⟨pdiv numX den, .mul .x ((pdiv [k] den).npow m),
          pdiv (List.replicate (n - 1) 0 ++ [(n : ℚ) * k]) (trim (CPoly.mul den den)),
          fun u ↦ s!"{u} = y/({polyStr [b2, 1]})^{m}",
          EE.mul EE.y (EE.pow (EE.inv (EE.add EE.x (EE.cst b2))) m)⟩
    if i = 1 then go b1 b2 j else if j = 1 then go b2 b1 i else none
  | none => none

/-- `c x^m` (`m ∈ ℤ`) as `(c, m)`. -/
def RF.mono? (r : RF) : Option (ℚ × ℤ) :=
  let lowZ (p : CPoly ℚ) : ℕ := (p.takeWhile (· = 0)).length
  let n := trim r.num
  let d := trim r.den
  if n.isEmpty then none
  else if n.length = lowZ n + 1 ∧ d.length = lowZ d + 1 then
    some (lead n / lead d, (lowZ n : ℤ) - (lowZ d : ℤ))
  else none

/-- **The binomial substitution** (Chebyshev): on `yⁿ = a + b xⁿ`, for an integrand
`c x^m y^J` (one monomial, `J ∈ ℤ`), `t = y/x` gives `xⁿ = X(t) = a/(tⁿ − b)` and
`c x^m y^J dx = (c/n) t^J X′ X^(E)`, `E = (m + J + 1)/n − 1 = N + r/s`: a rational function of
`t` times the `s`-th root of `a^r (tⁿ − b)^(s−r)`. The substituted integrand in the variable
`t` (written `x`), and the fraction `r/s`. -/
def binomSub (n : ℕ) (sp : CPoly ℚ) (v : RVec) : Option (PE × ℕ × ℕ × PE) := do
  let sp := trim sp
  if n < 2 ∨ sp.length ≠ n + 1 then none
  let a := sp.headD 0
  let b := lead sp
  if a = 0 ∨ !(sp.drop 1).dropLast.all (· = 0) then none
  -- exactly one nonzero component, of index `j ≥ 1`
  let nz := (v.zipIdx.filter fun (ci : RF × ℕ) ↦ !ci.1.isZ)
  let (rj, j) ← match nz with
    | [ci] => some ci
    | _ => none
  if j = 0 then none
  -- `c x^m / sp^k`, `k = 0, 1, 2`
  let (cm, k) ← (List.range 3).findSome? fun (k : ℕ) ↦
    (RF.mul rj (RF.ofPoly ((List.range k).foldl
        (fun (acc : CPoly ℚ) _ ↦ CPoly.mul acc sp) [1]))).mono?.map
      fun (cm : ℚ × ℤ) ↦ (cm, k)
  let c := cm.1
  let m := cm.2
  let J : ℤ := (j : ℤ) - (k * n : ℕ)
  let A : ℤ := m + J + 1
  let N : ℤ := A / (n : ℤ) - 1
  let rem : ℕ := (A % (n : ℤ)).toNat
  let g := Nat.gcd rem n
  let r := rem / g
  let s := n / g
  let D : CPoly ℚ := (-b) :: (List.replicate (n - 1) 0 ++ [1])
  let X : PE := pdiv [a] D
  let zpow (e : PE) (ei : PE) (z : ℤ) : PE := if z ≥ 0 then e.npow z.toNat else ei.npow (-z).toNat
  let X' : PE := pdiv (List.replicate (n - 1) 0 ++ [-(a * n)]) (trim (CPoly.mul D D))
  let rad : PE :=
    if r = 0 then .num 1
    else .mul (.root s (PE.ofPoly (CPoly.smul (a ^ r)
      ((List.range (s - r)).foldl (fun (acc : CPoly ℚ) _ ↦ trim (CPoly.mul acc D)) [1]))))
      (.inv (PE.ofPoly D))
  -- the same with the radical `v = a x^{-n/s}`, `v^s = a^{s-1} (u^n - b)` (a squarefree
  -- radicand): `x^{rem} = a^{r+1-s} v^{s-r}/(u^n - b)`
  let rad' : PE :=
    if r = 0 then .num 1
    else .mul (.mul (.num (a ^ ((r : ℤ) + 1 - (s : ℤ))))
      ((PE.root s (PE.ofPoly (CPoly.smul (a ^ (s - 1)) D))).npow (s - r))) (.inv (PE.ofPoly D))
  let pre : PE := .mul (.mul (.mul (.num (c / n)) (zpow .x (.inv .x) J)) X')
    (zpow X (pdiv D [a]) N)
  pure (.mul pre rad, r, s, .mul pre rad')

/-- `Sup.extNth` with the irreducibility of the current field carried along: the same field,
without testing again the irreducibility that `NFC.extStep` has just proved. -/
def extNthP (n : ℕ) : List ℚ → (M : CPoly ℚ) → CPoly.Kron.irredQ M = true →
    Σ' M : CPoly ℚ, CPoly.Kron.irredQ M = true
  | [], M, hM => ⟨M, hM⟩
  | c :: cs, M, hM =>
    haveI : Fact (Irreducible (CPoly.toPoly M)) := ⟨CPoly.Kron.irredQ_sound M hM⟩
    if ((NFC.rootsInZ M (Sup.xnMinus n (c : NFC.NF M))).getD []).isEmpty then
      match NFC.extStep M (Sup.xnMinus n (c : NFC.NF M)) with
      | some ⟨M', hM'⟩ => extNthP n cs M' hM'
      | none => extNthP n cs M hM
    else extNthP n cs M hM

/-- `Sup.extField` with the irreducibility of the current field carried along. -/
def extFieldP (n : ℕ) (f D : CPoly ℚ) : ℕ → (M : CPoly ℚ) → CPoly.Kron.irredQ M = true → CPoly ℚ
  | 0, M, _ => M
  | fuel + 1, M, hM =>
    haveI : Fact (Irreducible (CPoly.toPoly M)) := ⟨CPoly.Kron.irredQ_sound M hM⟩
    if 8 < CPoly.Kron.degC M then M else
    let fK := EllQuad.liftK (K := NFC.NF M) f
    let S := CPoly.sqfreePart (trim (Jac.nbPartK fK (EllQuad.liftK (K := NFC.NF M) D)))
    let rs := (Sup.nfRoots M S).dedup
    if rs.length + 1 < (trim S).length then
      match NFC.extStep M (CPoly.divMod S (EllQuad.prodLin rs)).1 with
      | some ⟨M', hM'⟩ => extFieldP n f D fuel M' hM'
      | none => M
    else
      match rs.find? fun α ↦
          ((NFC.rootsInZ M (Sup.xnMinus n (CPoly.Kron.evalC fK α))).getD []).isEmpty with
      | some α =>
        match NFC.extStep M (Sup.xnMinus n (CPoly.Kron.evalC fK α)) with
        | some ⟨M', hM'⟩ => extFieldP n f D fuel M' hM'
        | none => M
      | none => M

/-- `Sup.extNth s vals M0`, each irreducibility tested once. -/
def cycNth (s : ℕ) (vals : List ℚ) (M0 : CPoly ℚ) : CPoly ℚ :=
  if hM0 : CPoly.Kron.irredQ M0 = true then (extNthP s vals M0 hM0).1 else M0

/-- The field `Sup.extField s f D 3 (if vals.length ≤ 2 then Sup.extNth s vals M0 else M0)` of the
cyclotomic front ends (`Sup.extField` only when `D` is not constant), each irreducibility tested
once. -/
def cycField (s : ℕ) (vals : List ℚ) (f D M0 : CPoly ℚ) : CPoly ℚ :=
  if hM0 : CPoly.Kron.irredQ M0 = true then
    let M1 := if vals.length ≤ 2 then extNthP s vals M0 hM0 else ⟨M0, hM0⟩
    if (CPoly.trim D).length ≤ 1 then M1.1 else extFieldP s f D 3 M1.1 M1.2
  else M0

/-- A root of `sp` in `ℚ[θ]/(M)` or in an extension of it of degree at most 8: the field and
the root (untrusted: the front ends re-check the irreducibility and that it is a root). -/
def rootField (M sp : CPoly ℚ) (cap : ℕ := 8) : Option (CPoly ℚ × CPoly ℚ) :=
  if hM : CPoly.Kron.irredQ M = true then
    haveI : Fact (Irreducible (CPoly.toPoly M)) := ⟨CPoly.Kron.irredQ_sound M hM⟩
    let spK : CPoly (NFC.NF M) := sp.map fun (t : ℚ) ↦ ((t : ℚ) : NFC.NF M)
    match (if CPoly.Kron.degC M ≤ 2 then (NFC.rootsInZ M spK).getD [] else []) with
    | α :: _ => some (M, α.1)
    | [] =>
      match NFC.firstGood M spK with
      | none => none
      | some t =>
      -- the degree of the new field, from the factor found by the quick factor finder, before
      -- the (long) proof of its irreducibility in `NFC.extStep`
      if cap < CPoly.Kron.degC (CPoly.Kron.quickIrr (CPoly.Kron.degC (NFC.normPoly M spK t) + 1)
          (NFC.normPoly M spK t)) then none else
      match NFC.extStep M spK with
      | some ⟨M', hM'⟩ =>
        if cap < CPoly.Kron.degC M' then none
        else
          haveI : Fact (Irreducible (CPoly.toPoly M')) := ⟨CPoly.Kron.irredQ_sound M' hM'⟩
          -- the new generator is `θ = β + t γ` (`β` the root of `sp`, `γ` the generator of the
          -- old field): `β` is the common root of `sp(X)` and `M((θ − X)/t)`
          let θ : NFC.NF M' := NFC.mk M' [0, 1]
          let g1 : CPoly (NFC.NF M') := sp.map fun (c : ℚ) ↦ ((c : ℚ) : NFC.NF M')
          let z : CPoly (NFC.NF M') := [θ / ((t : ℚ) : NFC.NF M'), -(1 / ((t : ℚ) : NFC.NF M'))]
          let g2 : CPoly (NFC.NF M') := M.foldr (fun (c : ℚ) (acc : CPoly (NFC.NF M')) ↦
            CPoly.add [((c : ℚ) : NFC.NF M')] (CPoly.mul z acc)) []
          let G := CPoly.trim (CPoly.egcd g1 g2).1
          if G.length = 2 then some (M', (-(G.getD 0 0) / G.getD 1 0).1)
          else ((NFC.rootsInZ M' g1).getD []).head?.map fun (α : NFC.NF M') ↦ (M', α.1)
      | none => none
  else none

/-- The field of a root `θ` of `Q` with a monic defining polynomial, and `θ` in it: `φ = lc θ` is a
root of the monic `lcⁿ⁻¹ Q(x/lc)` (`lc` the leading coefficient; the front ends reduce the field
modulo primes through its defining polynomial, which works best when it is monic). -/
def monicField (Q : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let Qt := trim Q
  let lc := lead Qt
  if lc = 1 ∨ lc = 0 ∨ Qt.length < 2 then (Qt, [0, 1])
  else
    let n := Qt.length - 1
    ((List.range n).map (fun i ↦ Qt.getD i 0 * lc ^ (n - 1 - i)) ++ [1], [0, 1 / lc])

/-- **The field of a root of `sp` and of `√c`, built directly**: `θ = α + √c` has the minimal
polynomial `N(x) = sp(x − √c) sp(x + √c) = A² − c B²` (where `sp(x − y) = A + y B` modulo
`y² = c`), and `α` is the common root of `sp(X)` and `(θ − X)² − c`, found by a gcd over
`ℚ[θ]/(N)`. The field and the coordinates of `α` (untrusted: the front ends re-check that `N`
is irreducible and that `α` is a root). `none` when `N` is reducible (for instance when `√c`
already lies in the field of `α`). -/
def sqrtRootField (sp : CPoly ℚ) (c : ℚ) : Option (CPoly ℚ × CPoly ℚ) :=
  -- `(P + y Q)(x − y) = (x P − c Q) + y (x Q − P)`
  let AB : CPoly ℚ × CPoly ℚ := (trim sp).reverse.foldl
    (fun (PQ : CPoly ℚ × CPoly ℚ) (a : ℚ) ↦
      (trim (CPoly.add (CPoly.sub (0 :: PQ.1) (CPoly.smul c PQ.2)) [a]),
        trim (CPoly.sub (0 :: PQ.2) PQ.1))) ([], [])
  let N := trim (CPoly.sub (CPoly.mul AB.1 AB.1) (CPoly.smul c (CPoly.mul AB.2 AB.2)))
  if hN : CPoly.Kron.irredQ N = true then
    haveI : Fact (Irreducible (CPoly.toPoly N)) := ⟨CPoly.Kron.irredQ_sound N hN⟩
    let θ : NFC.NF N := NFC.mk N [0, 1]
    let g1 : CPoly (NFC.NF N) := sp.map fun (t : ℚ) ↦ ((t : ℚ) : NFC.NF N)
    let g2 : CPoly (NFC.NF N) := [θ * θ - ((c : ℚ) : NFC.NF N), -(2 * θ), 1]
    let G := CPoly.trim (CPoly.egcd g1 g2).1
    if G.length = 2 then some (N, (-(G.getD 0 0) / G.getD 1 0).1) else none
  else none

/-- **The front ends on `v^s = p'(u)` with the common denominator `D`, as data**: the same
choices as `frontChoose`, in three stages computed on demand (the field constructions are not
free). -/
def frontStages (s : ℕ) (p' D : CPoly ℚ) (heavy : ℕ := 0) :
    List (Unit → List Curves.MT.Front.FrontSel) :=
  let len := (trim p').length
  let deg := len - 1
  let lc := lead (trim p')
  let M0? : Option (CPoly ℚ) :=
    if s = 2 then some ([0, 1] : CPoly ℚ) else if s = 3 then some [1, 1, 1]
    else if s = 4 then some [1, 0, 1] else if s = 6 then some [1, -1, 1]
    else if s = 5 then some [1, 1, 1, 1, 1] else if s = 8 then some [1, 0, 0, 0, 1]
    else if s = 12 then some [1, 0, -1, 0, 1] else if s = 10 then some [1, -1, 1, -1, 1]
    else none
  let vals0 := ((ptCands.filter fun c ↦ CPoly.Kron.evalC D c = 0 ∧
    CPoly.Kron.evalC p' c ≠ 0).dedup.map (CPoly.Kron.evalC p')).dedup
  let ratRoot := (ptCands.filter fun c ↦ CPoly.Kron.evalC p' c = 0).dedup.take 1
  if heavy ≠ 0 then
    -- **the fields that cost more**, by increasing cost (`heavy = 1, …, 5`; the irreducibility
    -- of the defining polynomial is re-checked by the front ends, and that check can be long).
    -- After the Möbius change the points at infinity are poles at a finite place, with
    -- ordinates `ζ lc^(1/s)`.
    [(fun _ ↦
        if heavy = 1 then
          -- `s = 2`, even degree, a rational branch point: `ℚ(√lc)`
          if s = 2 ∧ 5 ≤ len ∧ len % 2 = 1 ∧ (qsqrt? lc).isNone then
            ratRoot.map fun c ↦ Curves.MT.Front.FrontSel.hypMob [-lc, 0, 1] [c] 30
          else []
        else if heavy = 2 then
          -- `s ∣ deg`, a rational branch point: the cyclotomic field with `lc^(1/s)`
          if deg % s = 0 ∧ 3 ≤ s ∧ lc ≠ 1 then
            match M0?, ratRoot with
            | some M0, c :: _ =>
              let vals := (vals0 ++ [lc]).dedup
              let M := if vals.length ≤ 2 then cycNth s vals M0 else M0
              [Curves.MT.Front.FrontSel.supMob M [c] 80]
            | _, _ => []
          else []
        else if heavy = 3 then
          -- `s ∣ deg`, no rational branch point: the field of a root of `p'` itself
          if deg % s = 0 ∧ 3 ≤ s ∧ ratRoot.isEmpty then
            let Me := monicField (CPoly.Kron.quickIrr (CPoly.Kron.degC p' + 1) p')
            [Curves.MT.Front.FrontSel.supMob Me.1 Me.2 80]
          else []
        else if heavy = 4 then
          -- `s = 2`, even degree, no rational branch point: a root of `p'` and `√lc`
          if s = 2 ∧ 5 ≤ len ∧ len % 2 = 1 ∧ ratRoot.isEmpty then
            -- first with an irreducible factor of `p'` (a smaller field: `√lc` and a root of
            -- the factor), then with `p'` itself
            let Q := CPoly.Kron.quickIrr (CPoly.Kron.degC p' + 1) p'
            (((sqrtRootField Q lc).orElse fun _ ↦
                if (trim Q).length < (trim p').length then sqrtRootField p' lc else none).map
              fun (Me : CPoly ℚ × CPoly ℚ) ↦ [Curves.MT.Front.FrontSel.hypMob Me.1 Me.2 30]).getD []
          else []
        else
          -- `s ∣ deg`, no rational branch point: a root of `p'` over the cyclotomic field
          if deg % s = 0 ∧ 3 ≤ s ∧ ratRoot.isEmpty then
            match M0? with
            | some M0 =>
              let M := if vals0.length ≤ 2 then cycNth s vals0 M0 else M0
              match rootField M p' 8 with
              | some Me => [Curves.MT.Front.FrontSel.supMob Me.1 Me.2 80]
              | none => []
            | none => []
          else [])]
  else
  [(fun _ ↦
      if s = 2 ∧ 4 ≤ len ∧ len % 2 = 0 then
        let quad : List (CPoly ℚ) := (ptCands.filter fun c ↦
            CPoly.Kron.evalC D c = 0 ∧ CPoly.Kron.evalC p' c ≠ 0 ∧
              (qsqrt? (CPoly.Kron.evalC p' c)).isNone).dedup.map fun c ↦
          let dd := CPoly.Kron.evalC p' c
          [-((dd.num * dd.den : ℤ) : ℚ), 0, 1]
        (([0, 1] : CPoly ℚ) :: quad.take 2).map fun (M : CPoly ℚ) ↦
          Curves.MT.Front.FrontSel.hypPts M 30
      else []),
    (fun _ ↦
      match M0? with
      | none => []
      | some M0 =>
        -- (the field is built only when a front end will use it)
        let field : Unit → CPoly ℚ := fun _ ↦ cycField s vals0 p' D M0
        if Nat.Coprime s deg then
          let M := field ()
          [Curves.MT.Front.FrontSel.supPts M 80, Curves.MT.Front.FrontSel.supPts M 140]
        else if deg % s = 0 ∧ !ratRoot.isEmpty then
          let M := field ()
          ratRoot.map fun c ↦ Curves.MT.Front.FrontSel.supMob M [c] 80
        else []),
    (fun _ ↦
      if s = 2 ∧ 5 ≤ len ∧ len % 2 = 1 then
        let rat : List (CPoly ℚ × CPoly ℚ) := ratRoot.map fun c ↦ ([0, 1], [c])
        let cands := if rat.isEmpty
          then [monicField (CPoly.Kron.quickIrr (CPoly.Kron.degC p' + 1) p')] else rat
        cands.map fun (Me : CPoly ℚ × CPoly ℚ) ↦ Curves.MT.Front.FrontSel.hypMob Me.1 Me.2 30
      else [])]

def expGcd (p : CPoly ℚ) : ℕ :=
  (p.zipIdx.filter fun ci ↦ ci.1 ≠ 0).foldl (fun g ci ↦ Nat.gcd g ci.2) 0

/-- `P` with `p(x) = P(xᵏ)`. -/
def compress (k : ℕ) (p : CPoly ℚ) : CPoly ℚ :=
  (List.range ((p.length + k - 1) / k)).map fun i ↦ p.getD (i * k) 0

/-- The substitution `u = xᵏ` (`k ≥ 2`) for `∑ⱼ Rⱼ(x) θʲ dx`, `θⁿ = s(x)`, when `s` and every
`x Rⱼ(x)` are functions of `xᵏ`: the exponent, the new radicand and the new components. -/
def powSubst (s : CPoly ℚ) (v : RVec) : Option (ℕ × CPoly ℚ × RVec) :=
  let hs := v.map fun r ↦ RF.mul (RF.ofPoly [0, 1]) r
  let k := hs.foldl (fun g h ↦ Nat.gcd (Nat.gcd g (expGcd h.num)) (expGcd h.den)) (expGcd s)
  if k < 2 then none
  else some (k, compress k s, hs.map fun h ↦
    RF.mk' (compress k h.num) (CPoly.mul [0, (k : ℚ)] (compress k h.den)))

/-! ### Certificates for an expression in `x` and one radical, found by the tool

`kumCertsAux` searches certificates (`Curves.MT.Front.KumCert`) for the integrand `q` on
`yⁿ = sp`, by stages computed on demand: the direct ones (`fast`, `genus0`, `conic`), the
binomial substitution, and the changes of variables `quotT` followed, recursively, by the
certificates of the new integrand on the new curve — the reduction of the index when only
powers `y^{g j}` occur, the substitution `u = xᵏ`, the reduction of a radicand `c qᵏ` — then
the number-field front ends. Nothing here is verified, and nothing needs to be:
`kumDecide_spec` is about `KumCert.run`. -/

/-- One choice of the point sent to infinity in the three-point quotient of a binomial
differential (see `kumCertsAux`): the exponents `E₁`, `E₂`, the exponent of `a` in `κ₀`, `L₁`
and `L₂` as monomials in `x`, `y`, `L₂` as a polynomial in `s`, `dx/ds`, `xᵏ` and `yⁿ` in `s`,
and `dt/ds`. -/
structure TriOpt where
  E1 : ℤ
  E2 : ℤ
  ka : ℤ
  L1x : ℤ
  L1y : ℤ
  L2c : ℚ
  L2x : ℤ
  L2y : ℤ
  L2p : CPoly ℚ
  C : EE
  RX : EE
  RY : EE
  dtds : PE

/-- A step of the search on one curve: certificates to run (given the pass `heavy`, in stages
computed on demand), or a change of variables onto the curve `v^{n'} = p'` with the integrand
`q'`, where the search goes on (`mk`: the certificate of the change of variables, given the tree
of the new integrand and a certificate on the new curve). -/
inductive KStep where
  | certs (g : ℕ → List (Unit → List KumCert))
  | wrap (n' : ℕ) (p' : CPoly ℚ) (q' : PE) (mk : EE → KumCert → KumCert)

/-- **The plan of the search** on `yⁿ = sp0` for the integrand `q`: the steps, in the order in
which they are tried. `c0` is the canonical form of `q` (`PE.canon`), `eD` the tree from which
the poles of the front ends are read (`kumData`). No certificate is run here, and the plan does
not depend on the pass: one plan serves every pass and every way of reaching the curve. -/
def kumPlanC (n : ℕ) (sp0 : CPoly ℚ) (q : PE) (plain : Bool) (c0 : Option RVec) (eD : EE) :
    List KStep :=
    let sp := trim sp0
    -- a change of variables onto `(n', p')` with the integrand `q'`: the search goes on there,
    -- each certificate found being wrapped by `mk` (given the tree of `q'`)
    let wrapS (n' : ℕ) (p' : CPoly ℚ) (q' : PE) (mk : EE → KumCert → KumCert) : List KStep :=
      [KStep.wrap n' p' q' mk]
    -- (the passes `heavy ≥ 1` differ from the first one only in the front ends: the certificates
    -- without a front end are not run again)
    let base : KStep := KStep.certs fun (heavy : ℕ) ↦
      if heavy ≠ 0 then [] else
      [fun (_ : Unit) ↦ [KumCert.fast] ++
        (if n = 2 ∧ sp.length = 3 then
          [KumCert.genus0 (sp.getD 2 0) (sp.getD 1 0) (sp.getD 0 0)] else []) ++
        (if n = 2 then [KumCert.conic] else [])]
    -- a radicand `c qᵏ`, `gcd(k, n) = 1`: `v = y^a q^b`, `vⁿ = c^a q`, `y = c^b v^k`
    let powRad : List KStep :=
      (do
        if sp.length < 2 ∨ n < 2 then none
        let g := qgcd sp (CPoly.deriv sp)
        let q0 := qdiv sp g
        let qq := CPoly.smul (lead q0)⁻¹ q0
        let dq := qq.length - 1
        if dq = 0 then none
        let k := (sp.length - 1) / dq
        let c := lead sp
        if k < 2 ∨ !Nat.Coprime k n ∨ trim (CPoly.sub sp (CPoly.smul c (ppow qq k))) ≠ [] then none
        let a ← (List.range n).find? fun (a : ℕ) ↦ a * k % n = 1
        let nb := (a * k - 1) / n
        let p' := CPoly.smul (c ^ a) qq
        let V : EE := EE.mul (EE.pow EE.y a) (EE.inv (EE.pow (polyE qq) nb))
        let RY : EE := EE.mul (EE.cst (1 / c ^ nb)) (EE.pow EE.y k)
        let R : PE := .mul (.num (1 / c ^ nb)) ((PE.root n (PE.ofPoly p')).npow k)
        let a0 := (q.radicands.head?.map fun (na : ℕ × PE) ↦ na.2).getD (PE.ofPoly sp)
        let qNew := PE.substRootBy .x R n a0 q
        pure (wrapS n p' qNew fun (e' : EE) (c' : KumCert) ↦
          KumCert.quotT EE.x V (EE.cst 1) EE.x RY 1 1 n p' e' c')).getD []
    -- a composite index `n = n₁ m` with `w^(n₁) = sp` parametrised by `u`: `w = y^m = W(u)`,
    -- `v = y · den W`, `v^m = num W · (den W)^(m-1)`
    let comp : List KStep :=
      ((List.range n).filter fun (n1 : ℕ) ↦ 2 ≤ n1 ∧ n % n1 = 0 ∧ 2 ≤ n / n1).flatMap
        fun (n1 : ℕ) ↦
          (do
            let par ← curveParam n1 sp
            let m := n / n1
            let wr ← par.Y.rat?
            let w := RF.mk' wr.1 wr.2
            let p' := CPoly.trim (CPoly.mul w.num
              ((List.range (m - 1)).foldl (fun (acc : CPoly ℚ) _ ↦ CPoly.mul acc w.den) [1]))
            let U : EE := subst2 EE.x (EE.pow EE.y m) par.U
            let V : EE := EE.mul EE.y (polyAt U w.den)
            let dr ← par.D.rat?
            let dR := RF.mk' dr.1 dr.2
            let C : EE := EE.mul (polyAt U dR.num) (EE.inv (polyAt U dR.den))
            let xr ← par.X.rat?
            let xR := RF.mk' xr.1 xr.2
            let RX : EE := EE.mul (polyE xR.num) (EE.inv (polyE xR.den))
            let RY : EE := EE.mul EE.y (EE.inv (polyE w.den))
            let R : PE := .mul (.root m (PE.ofPoly p')) (.inv (PE.ofPoly w.den))
            let a0 := (q.radicands.head?.map fun (na : ℕ × PE) ↦ na.2).getD (PE.ofPoly sp)
            let qNew : PE := PE.mul (PE.substRootBy par.X R n a0 q) par.D
            pure (wrapS m p' qNew fun (e' : EE) (c' : KumCert) ↦
              KumCert.quotT U V C RX RY 1 1 m p' e' c')).getD []
    -- the canonical form `∑ⱼ Rⱼ(x) yʲ` (of the tree with its radical normalised, when that is
    -- the same radical)
    let canon : Option RVec := c0.orElse fun _ ↦
      let qn := q.simpRad
      match qn.radicands with
      | [(n2, a2)] =>
        if n2 = n ∧ (a2.rat?.map fun (nd : CPoly ℚ × CPoly ℚ) ↦ (trim nd.1, trim nd.2)) =
            some (sp, [1]) then PE.canon n sp qn else none
      | _ => none
    -- **A quadratic radicand**, `yⁿ = c x² + b₁ x + c₀`, `n ≥ 3`: with `u = y` and
    -- `v = 2c x + b₁` the curve is `v² = 4c uⁿ + (b₁² − 4c c₀)`, a square root of a binomial
    -- (`x = (v − b₁)/(2c)`, `dx/du = n u^{n-1}/v`)
    let swap : List KStep :=
      if sp.length ≠ 3 ∨ n < 3 then []
      else
        let c := sp.getD 2 0
        let b1 := sp.getD 1 0
        let c0 := sp.getD 0 0
        let Δ := b1 * b1 - 4 * c * c0
        if c = 0 ∨ Δ = 0 then []
        else
          let p' : CPoly ℚ := Δ :: (List.replicate (n - 1) 0 ++ [4 * c])
          let R : PE := .root 2 (PE.ofPoly p')
          let X : PE := .mul (.add R (.num (-b1))) (.num (1 / (2 * c)))
          let a0 := (q.radicands.head?.map fun (na : ℕ × PE) ↦ na.2).getD (PE.ofPoly sp)
          let qNew : PE := .mul (.mul (PE.substRootBy X .x n a0 q)
            (.mul (.num n) (PE.npow .x (n - 1)))) (.inv R)
          let V : EE := polyE [b1, 2 * c]
          let C : EE := EE.mul (EE.mul (EE.cst n) (EE.pow EE.y (n - 1))) (EE.inv V)
          let RX : EE := EE.mul (EE.add EE.y (EE.cst (-b1))) (EE.cst (1 / (2 * c)))
          wrapS 2 p' qNew fun (e' : EE) (c' : KumCert) ↦
            KumCert.quotT EE.y V C RX EE.x 1 1 2 p' e' c'
    -- **A cubic under a cube root with a rational point at infinity**, `y³ = λ³x³ + p₂x² +
    -- p₁x + p₀`: with `s = y − λx` the equation is the quadratic `A(s) x² + B(s) x + C(s) = 0`
    -- (`A = 3λ²s − p₂`, `B = 3λs² − p₁`, `C = s³ − p₀`), so `v = 2A x + B` has
    -- `v² = B² − 4AC`, a quartic in `s`: a square-root curve over `ℚ`
    -- (`x = (v − B)/(2A)`, `y = λx + s`, `dx/ds = −3y²/v`)
    let cubic : List KStep :=
      (do
        if n ≠ 3 ∨ sp.length ≠ 4 then none
        let lam ← qroot? 3 (sp.getD 3 0)
        if lam = 0 then none
        let Ap : CPoly ℚ := [-(sp.getD 2 0), 3 * lam * lam]
        let Bp : CPoly ℚ := [-(sp.getD 1 0), 0, 3 * lam]
        let Cp : CPoly ℚ := [-(sp.getD 0 0), 0, 0, 1]
        let Δ := trim (CPoly.sub (CPoly.mul Bp Bp) (CPoly.smul 4 (CPoly.mul Ap Cp)))
        if Δ.length < 4 ∨ !CPoly.squarefreeCheck Δ then none
        let R : PE := .root 2 (PE.ofPoly Δ)
        let X : PE := .mul (.add R (.neg (PE.ofPoly Bp))) (.inv (.mul (.num 2) (PE.ofPoly Ap)))
        let Y : PE := .add (.mul (.num lam) X) .x
        let a0 := (q.radicands.head?.map fun (na : ℕ × PE) ↦ na.2).getD (PE.ofPoly sp)
        let qNew : PE := .mul (.mul (PE.substRootBy X Y n a0 q) (.mul (.num (-3)) (Y.npow 2)))
          (.inv R)
        let U : EE := EE.add EE.y (EE.mul (EE.cst (-lam)) EE.x)
        let V : EE := EE.add (EE.mul (EE.mul (EE.cst 2) (polyAt U Ap)) EE.x) (polyAt U Bp)
        let C : EE := EE.mul (EE.mul (EE.cst (-3)) (EE.pow EE.y 2)) (EE.inv V)
        let RX : EE := EE.mul (EE.add EE.y (EE.neg (polyE Bp)))
          (EE.inv (EE.mul (EE.cst 2) (polyE Ap)))
        let RY : EE := EE.add (EE.mul (EE.cst lam) RX) EE.x
        pure (wrapS 2 Δ qNew fun (e' : EE) (c' : KumCert) ↦
          KumCert.quotT U V C RX RY 1 1 2 Δ e' c')).getD []
    -- **A quartic under a square root with a rational point**: the cubic model, over `ℚ`.
    -- (a) leading coefficient `μ²`: `Q = G² + (γx + δ)` with `G = μx² + αx + β`; `T = y − G`
    -- satisfies `2μT x² + (2αT − γ)x + (T² + 2βT − δ) = 0`, so `W = 4μT x + 2αT − γ` has
    -- `W² = (2αT − γ)² − 8μT(T² + 2βT − δ)`, a cubic in `T` (`dx/dT = −2y/W`).
    -- (b) a rational point `(x₀, y₀)`, `y₀ ≠ 0`: `σ = 1/(x − x₀)`, `Y = y σ²`,
    -- `Y² = σ⁴ Q(x₀ + 1/σ)`, of leading coefficient `y₀²`; then (a).
    let quartic : List KStep :=
      (do
        if n ≠ 2 ∨ sp.length ≠ 5 then none
        let a0 := (q.radicands.head?.map fun (na : ℕ × PE) ↦ na.2).getD (PE.ofPoly sp)
        match qsqrt? (lead sp) with
        | some mu =>
          if mu = 0 then none
          let al := sp.getD 3 0 / (2 * mu)
          let be := (sp.getD 2 0 - al * al) / (2 * mu)
          let ga := sp.getD 1 0 - 2 * al * be
          let de := sp.getD 0 0 - be * be
          let G : CPoly ℚ := [be, al, mu]
          -- `K(T) = (2αT − γ)² − 8μT(T² + 2βT − δ)`
          let K := trim (CPoly.sub (CPoly.mul [-ga, 2 * al] [-ga, 2 * al])
            (CPoly.smul (8 * mu) [0, -de, 2 * be, 1]))
          if K.length ≠ 4 ∨ !CPoly.squarefreeCheck K then none
          let R : PE := .root 2 (PE.ofPoly K)
          let X : PE := .mul (.add R (.neg (PE.ofPoly [-ga, 2 * al])))
            (.inv (.mul (.num (4 * mu)) .x))
          let Y : PE := .add .x (.add (.add (.num be) (.mul (.num al) X))
            (.mul (.num mu) (.mul X X)))
          let qNew : PE := .mul (.mul (PE.substRootBy X Y n a0 q) (.mul (.num (-2)) Y)) (.inv R)
          let U : EE := EE.add EE.y (EE.neg (polyE G))
          let V : EE := EE.add (EE.mul (EE.mul (EE.cst (4 * mu)) U) EE.x)
            (EE.add (EE.mul (EE.cst (2 * al)) U) (EE.cst (-ga)))
          let C : EE := EE.mul (EE.mul (EE.cst (-2)) EE.y) (EE.inv V)
          let RX : EE := EE.mul (EE.add EE.y (EE.neg (polyE [-ga, 2 * al])))
            (EE.inv (EE.mul (EE.cst (4 * mu)) EE.x))
          let RY : EE := EE.add EE.x (polyAt RX G)
          pure (wrapS 2 K qNew fun (e' : EE) (c' : KumCert) ↦
            KumCert.quotT U V C RX RY 1 1 2 K e' c')
        | none =>
          let x0 ← ptCands.find? fun (c : ℚ) ↦
            CPoly.Kron.evalC sp c ≠ 0 ∧ (qsqrt? (CPoly.Kron.evalC sp c)).isSome
          -- `Q̃(σ) = σ⁴ Q(x₀ + 1/σ)`: the reversed Taylor coefficients at `x₀`
          let tay : CPoly ℚ := (List.range 5).map fun (i : ℕ) ↦
            ((List.range (5 - i)).foldl (fun (acc : ℚ) (jj : ℕ) ↦
              acc + sp.getD (i + jj) 0 * (Nat.choose (i + jj) i : ℚ) * x0 ^ jj) 0)
          let Qt := trim tay.reverse
          if Qt.length ≠ 5 then none
          let R : PE := .root 2 (PE.ofPoly Qt)
          let X : PE := .add (.num x0) (.inv .x)
          let Y : PE := .mul R (.inv (.mul .x .x))
          let qNew : PE := .mul (PE.substRootBy X Y n a0 q) (.neg (.inv (.mul .x .x)))
          let U : EE := EE.inv (EE.add EE.x (EE.cst (-x0)))
          let V : EE := EE.mul EE.y (EE.mul U U)
          let C : EE := EE.neg (EE.mul (EE.add EE.x (EE.cst (-x0))) (EE.add EE.x (EE.cst (-x0))))
          let RX : EE := EE.add (EE.cst x0) (EE.inv EE.x)
          let RY : EE := EE.mul EE.y (EE.inv (EE.mul EE.x EE.x))
          pure (wrapS 2 Qt qNew fun (e' : EE) (c' : KumCert) ↦
            KumCert.quotT U V C RX RY 1 1 2 Qt e' c')).getD []
    match canon with
    | none => base :: (powRad ++ comp ++ swap ++ cubic ++ quartic)
    | some v =>
      -- the binomial substitution `u = y/x` on `yⁿ = a + b xⁿ`
      let binom : List KStep :=
        match (binomSub n sp v).filter fun (qrs : PE × ℕ × ℕ × PE) ↦
            qrs.2.1 = 0 ∨ qrs.2.2.1 < n with
        | some (_, r, s, q') =>
          let a := sp.headD 0
          let b := lead sp
          let Dp : CPoly ℚ := (-b) :: (List.replicate (n - 1) 0 ++ [1])
          let U : EE := EE.mul EE.y (EE.inv EE.x)
          let C : EE := EE.mul (EE.cst (-1 / a)) (EE.mul (EE.pow U (n - 1)) (EE.pow EE.x (n + 1)))
          if r = 0 then
            [KStep.certs fun (heavy : ℕ) ↦
              match (if heavy ≠ 0 then none else q'.rat?) with
              | some AD => [fun (_ : Unit) ↦ [KumCert.ratSub U C (trim AD.1) (trim AD.2)]]
              | none => []]
          else if s = 0 ∨ a = 0 then []
          else
            let p' : CPoly ℚ := CPoly.smul (a ^ (s - 1)) Dp
            let V : EE := EE.mul (EE.cst a) (EE.inv (EE.pow EE.x (n / s)))
            let RX : EE := EE.mul (EE.cst a) (EE.inv (polyE Dp))
            let RY : EE := EE.mul (EE.pow EE.x n) RX
            wrapS s p' q' fun (e' : EE) (c' : KumCert) ↦
              KumCert.quotT U V C RX RY n n s p' e' c'
        | none => []
      -- `yⁿ = a + b xᵏ` and one monomial `c x^m y^J` with `k ∣ m + 1`: `u = y` rationalises
      -- (`dx/dy = n y^{n-1}/(b k x^{k-1})`, `xᵏ = (yⁿ − a)/b`)
      let ysub : List KStep :=
        (do
          let kk := sp.length - 1
          let a := sp.headD 0
          let b := lead sp
          if kk = 0 ∨ a = 0 ∨ !(sp.drop 1).dropLast.all (· = 0) then none
          let nz := (v.zipIdx.filter fun (ci : RF × ℕ) ↦ !ci.1.isZ)
          let (rj, j) ← match nz with
            | [ci] => some ci
            | _ => none
          if j = 0 then none
          let (cm, k') ← (List.range 3).findSome? fun (k' : ℕ) ↦
            (RF.mul rj (RF.ofPoly ((List.range k').foldl
              (fun (acc : CPoly ℚ) _ ↦ CPoly.mul acc sp) [1]))).mono?.map
                fun (cm : ℚ × ℤ) ↦ (cm, k')
          let m := cm.2
          let J : ℤ := (j : ℤ) - (k' * n : ℕ)
          if (m + 1) % (kk : ℤ) ≠ 0 then none
          let t : ℤ := (m + 1) / (kk : ℤ) - 1
          let zpow (e ei : PE) (z : ℤ) : PE := if z ≥ 0 then e.npow z.toNat else ei.npow (-z).toNat
          let W : CPoly ℚ := (-a) :: (List.replicate (n - 1) 0 ++ [1])
          let qy : PE := .mul (.mul (.num (cm.1 * n / (b * kk))) (zpow .x (.inv .x) (J + n - 1)))
            (zpow (pdiv W [b]) (pdiv [b] W) t)
          let AD ← qy.rat?
          let C : EE := EE.mul (EE.cst ((n : ℚ) / (b * kk)))
            (EE.mul (EE.pow EE.y (n - 1)) (EE.inv (EE.pow EE.x (kk - 1))))
          pure [KStep.certs fun (heavy : ℕ) ↦
            if heavy ≠ 0 then []
            else [fun (_ : Unit) ↦ [KumCert.ratSub EE.y C (trim AD.1) (trim AD.2)]]]).getD []
      -- **The three-point quotient of a binomial differential.** On `yⁿ = a + b xᵏ` put
      -- `t = xᵏ`, `g = a + b t = yⁿ`, `w = x^{m+1-k} y^J`: `c x^m y^J dx = (c/k) w dt` and
      -- `w^N = t^A g^B`. The curve of `(t, w)` is branched at `t = 0`, `t = -a/b`, `∞` with
      -- exponents `A`, `B`, `-A-B`. When two of them are equal and prime to `N`, the third point
      -- is sent to infinity (`s = t`, `t/g` or `g/t`) and `v = w^c L₁^{-e₁} L₂^{-e₂}` satisfies
      -- `v^N = κ L₁(s) L₂(s)`, a squarefree quadratic with rational roots: a quotient curve of
      -- small genus, whatever `a`, `b`. Everything is a monomial in `x`, `y`; `quotCheckT`
      -- verifies it.
      let fermat : List KStep :=
        (do
          let kk := sp.length - 1
          let a := sp.headD 0
          let b := lead sp
          if kk = 0 ∨ a = 0 ∨ !(sp.drop 1).dropLast.all (· = 0) then none
          let nz := (v.zipIdx.filter fun (ci : RF × ℕ) ↦ !ci.1.isZ)
          let (rj, j) ← match nz with
            | [ci] => some ci
            | _ => none
          if j = 0 then none
          let (cm, k') ← (List.range 3).findSome? fun (k' : ℕ) ↦
            (RF.mul rj (RF.ofPoly ((List.range k').foldl
              (fun (acc : CPoly ℚ) _ ↦ CPoly.mul acc sp) [1]))).mono?.map
                fun (cm : ℚ × ℤ) ↦ (cm, k')
          let m := cm.2
          let J : ℤ := (j : ℤ) - (k' * n : ℕ)
          let wx : ℤ := m + 1 - (kk : ℤ)
          let qq : ℚ := (wx : ℚ) / (kk : ℚ)
          let Jn : ℚ := (J : ℚ) / (n : ℚ)
          let N := Nat.lcm qq.den Jn.den
          if N < 2 then none
          let A : ℤ := (qq * N).num
          let B : ℤ := (Jn * N).num
          let eeZ (e : EE) (z : ℤ) : EE :=
            if z ≥ 0 then EE.pow e z.toNat else EE.inv (EE.pow e (-z).toNat)
          let peZ (e : PE) (z : ℤ) : PE :=
            if z ≥ 0 then e.npow z.toNat else (PE.inv e).npow (-z).toNat
          let mon (cst : ℚ) (i jj : ℤ) : EE :=
            EE.mul (EE.cst cst) (EE.mul (eeZ EE.x i) (eeZ EE.y jj))
          -- the three choices of the point at infinity: exponents `(E₁, E₂)`, the exponent of
          -- `a` in `κ₀`, `L₁`, `L₂` as monomials in `x, y` (constant, exponents) and as
          -- polynomials in `s`, `dx/ds`, `xᵏ` and `yⁿ` in `s`
          let opts : List TriOpt :=
            [{ E1 := A, E2 := B, ka := 0, L1x := (kk : ℤ), L1y := 0, L2c := 1, L2x := 0,
                L2y := (n : ℤ), L2p := [a, b],
                C := mon (1 / (kk : ℚ)) (-((kk : ℤ) - 1)) 0, RX := EE.x, RY := polyE [a, b],
                dtds := .num 1 },
              { E1 := A, E2 := -A - B, ka := A + B, L1x := (kk : ℤ), L1y := -(n : ℤ), L2c := a,
                L2x := 0, L2y := -(n : ℤ), L2p := [1, -b],
                C := mon (1 / (a * kk)) (-((kk : ℤ) - 1)) (2 * (n : ℤ)),
                RX := EE.mul (EE.mul (EE.cst a) EE.x) (EE.inv (polyE [1, -b])),
                RY := EE.mul (EE.cst a) (EE.inv (polyE [1, -b])),
                dtds := .mul (.num a) (.inv ((PE.ofPoly [1, -b]).npow 2)) },
              { E1 := B, E2 := -A - B, ka := A + B, L1x := -(kk : ℤ), L1y := (n : ℤ), L2c := a,
                L2x := -(kk : ℤ), L2y := 0, L2p := [-b, 1],
                C := mon (-1 / (a * kk)) ((kk : ℤ) + 1) 0,
                RX := EE.mul (EE.cst a) (EE.inv (polyE [-b, 1])),
                RY := EE.mul (EE.mul (EE.cst a) EE.x) (EE.inv (polyE [-b, 1])),
                dtds := .mul (.num (-a)) (.inv ((PE.ofPoly [-b, 1]).npow 2)) }]
          let certs : List (CPoly ℚ × EE × EE × TriOpt × PE) := opts.filterMap
            fun (o : TriOpt) ↦ do
              if (o.E1 - o.E2) % (N : ℤ) ≠ 0 ∨ Nat.gcd (o.E1 % (N : ℤ)).toNat N ≠ 1 then none
              let c ← (List.range N).find? fun (c : ℕ) ↦ ((c : ℤ) * o.E1) % (N : ℤ) = 1
              let d ← (List.range N).find? fun (d : ℕ) ↦ (c * d) % N = 1
              let e1 : ℤ := ((c : ℤ) * o.E1 - 1) / (N : ℤ)
              let e2 : ℤ := ((c : ℤ) * o.E2 - 1) / (N : ℤ)
              let z : ℤ := (1 - ((c * d : ℕ) : ℤ)) / (N : ℤ)
              let κ0 : ℚ := a ^ o.ka
              let p' : CPoly ℚ := trim (CPoly.smul (κ0 ^ c) (CPoly.mul [0, 1] o.L2p))
              let U : EE := mon 1 o.L1x o.L1y
              let V : EE := mon (o.L2c ^ (-e2)) ((c : ℤ) * wx - e1 * o.L1x - e2 * o.L2x)
                ((c : ℤ) * J - e1 * o.L1y - e2 * o.L2y)
              let q' : PE := .mul (.mul (.mul (.mul (.num (cm.1 / kk * κ0 ^ z))
                ((PE.root N (PE.ofPoly p')).npow d)) (peZ .x ((d : ℤ) * e1 + o.E1 * z)))
                (peZ (PE.ofPoly o.L2p) ((d : ℤ) * e2 + o.E2 * z))) o.dtds
              pure (p', U, V, o, q')
          pure (certs.flatMap fun (dat : CPoly ℚ × EE × EE × TriOpt × PE) ↦
            wrapS N dat.1 dat.2.2.2.2
              fun (e' : EE) (c' : KumCert) ↦ KumCert.quotT dat.2.1 dat.2.2.1 dat.2.2.2.1.C dat.2.2.2.1.RX
                dat.2.2.2.1.RY kk n N dat.1 e' c')).getD []
      -- **The same with `t = x^{k'}` for a proper divisor `k'` of `k`** (`e = k/k' ≥ 2`):
      -- `w = x^{m+1-k'} y^J`, `w^N = t^A g^B` with `g = a + b t^e`. When `c B ≡ 1` and
      -- `c A ≡ ε ∈ {0, 1}` modulo `N`, `v = w^c t^{-e₁} g^{-e₂}` has `v^N = t^ε (a + b t^e)`,
      -- a squarefree radicand. Also with `s = 1/t` (`h = b + a s^e = g s^e`,
      -- `w^N = s^{-A-eB} h^B`).
      let fermat2 : List KStep :=
        (do
          let kk := sp.length - 1
          let a := sp.headD 0
          let b := lead sp
          if kk < 2 ∨ a = 0 ∨ !(sp.drop 1).dropLast.all (· = 0) then none
          let nz := (v.zipIdx.filter fun (ci : RF × ℕ) ↦ !ci.1.isZ)
          let (rj, j) ← match nz with
            | [ci] => some ci
            | _ => none
          if j = 0 then none
          let (cm, k0) ← (List.range 3).findSome? fun (k0 : ℕ) ↦
            (RF.mul rj (RF.ofPoly ((List.range k0).foldl
              (fun (acc : CPoly ℚ) _ ↦ CPoly.mul acc sp) [1]))).mono?.map
                fun (cm : ℚ × ℤ) ↦ (cm, k0)
          let m := cm.2
          let J : ℤ := (j : ℤ) - (k0 * n : ℕ)
          let Jn : ℚ := (J : ℚ) / (n : ℚ)
          let eeZ (e : EE) (z : ℤ) : EE :=
            if z ≥ 0 then EE.pow e z.toNat else EE.inv (EE.pow e (-z).toNat)
          let peZ (e : PE) (z : ℤ) : PE :=
            if z ≥ 0 then e.npow z.toNat else (PE.inv e).npow (-z).toNat
          let mon (cst : ℚ) (i jj : ℤ) : EE :=
            EE.mul (EE.cst cst) (EE.mul (eeZ EE.x i) (eeZ EE.y jj))
          let divs := ((List.range kk).filter fun (k' : ℕ) ↦ 1 ≤ k' ∧ kk % k' = 0).reverse
          let all : List (ℕ × ℕ × CPoly ℚ × EE × EE × EE × EE × EE × PE) :=
            divs.flatMap fun (k' : ℕ) ↦
              let e := kk / k'
              let wx : ℤ := m + 1 - (k' : ℤ)
              let qq : ℚ := (wx : ℚ) / (k' : ℚ)
              let N := Nat.lcm qq.den Jn.den
              if N < 2 then [] else
              let A : ℤ := (qq * N).num
              let B : ℤ := (Jn * N).num
              -- (`E₀`, `h`, the exponent of `x` in `s`, the exponents of `x`, `y` in `h`,
              -- `dx/ds`, `x^{k'}`, `yⁿ`, `dt/ds`)
              let ors : List (ℤ × CPoly ℚ × ℤ × ℤ × EE × EE × EE × PE) :=
                [(A, a :: (List.replicate (e - 1) 0 ++ [b]), (k' : ℤ), 0,
                    mon (1 / (k' : ℚ)) (-((k' : ℤ) - 1)) 0, EE.x,
                    polyE (a :: (List.replicate (e - 1) 0 ++ [b])), PE.num 1),
                  (-A - (e : ℤ) * B, b :: (List.replicate (e - 1) 0 ++ [a]), -(k' : ℤ),
                    -(kk : ℤ), mon (-1 / (k' : ℚ)) ((k' : ℤ) + 1) 0, EE.inv EE.x,
                    EE.mul (polyE (b :: (List.replicate (e - 1) 0 ++ [a])))
                      (EE.inv (EE.pow EE.x e)),
                    PE.neg (PE.inv (PE.mul .x .x)))]
              ors.filterMap fun (o : ℤ × CPoly ℚ × ℤ × ℤ × EE × EE × EE × PE) ↦ do
                let E0 := o.1
                let h := o.2.1
                let sx := o.2.2.1
                let hx := o.2.2.2.1
                let c ← (List.range N).find? fun (c : ℕ) ↦
                  ((c : ℤ) * B) % (N : ℤ) = 1 ∧ ((c : ℤ) * E0) % (N : ℤ) ≤ 1
                let ε : ℤ := ((c : ℤ) * E0) % (N : ℤ)
                let d ← (List.range N).find? fun (d : ℕ) ↦ (c * d) % N = 1
                let e1 : ℤ := ((c : ℤ) * E0 - ε) / (N : ℤ)
                let e2 : ℤ := ((c : ℤ) * B - 1) / (N : ℤ)
                let z : ℤ := (1 - ((c * d : ℕ) : ℤ)) / (N : ℤ)
                let p' : CPoly ℚ := trim (if ε = 1 then 0 :: h else h)
                let U : EE := mon 1 sx 0
                let V : EE := mon 1 ((c : ℤ) * wx - e1 * sx - e2 * hx) ((c : ℤ) * J - e2 * (n : ℤ))
                let q' : PE := .mul (.mul (.mul (.mul (.num (cm.1 / k'))
                  ((PE.root N (PE.ofPoly p')).npow d)) (peZ .x ((d : ℤ) * e1 + E0 * z)))
                  (peZ (PE.ofPoly h) ((d : ℤ) * e2 + B * z))) o.2.2.2.2.2.2.2
                pure (k', N, p', U, V, o.2.2.2.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, q')
          pure (all.flatMap fun (dat : ℕ × ℕ × CPoly ℚ × EE × EE × EE × EE × EE × PE) ↦
            wrapS dat.2.1 dat.2.2.1 dat.2.2.2.2.2.2.2.2
              fun (e' : EE) (c' : KumCert) ↦ KumCert.quotT dat.2.2.2.1 dat.2.2.2.2.1 dat.2.2.2.2.2.1
                dat.2.2.2.2.2.2.1 dat.2.2.2.2.2.2.2.1 dat.1 n dat.2.1 dat.2.2.1
                e' c')).getD []
      -- only powers `y^{g j}`: the curve `v^{n/g} = sp`, `v = y^g`
      let idx : List KStep :=
        let g := (v.zipIdx.filter fun (ci : RF × ℕ) ↦ 1 ≤ ci.2 ∧ !ci.1.isZ).foldl
          (fun (g : ℕ) (ci : RF × ℕ) ↦ Nat.gcd g ci.2) n
        if g < 2 ∨ n ≤ g then []
        else
          let n' := n / g
          let v' : RVec := (List.range n').map fun (i : ℕ) ↦ rvGet v (g * i)
          let q' := rvToPE n' sp v'
          wrapS n' sp q' fun (e' : EE) (c' : KumCert) ↦
            KumCert.quotT EE.x (EE.pow EE.y g) (EE.cst 1) EE.x EE.y 1 g n' sp e' c'
      -- `u = xᵏ`
      let pw : List KStep :=
        match powSubst sp v with
        | some (k, s', v') =>
          let q' := rvToPE n s' v'
          wrapS n s' q' fun (e' : EE) (c' : KumCert) ↦
            KumCert.quotT (EE.pow EE.x k) EE.y
              (EE.mul (EE.cst (1 / (k : ℚ))) (EE.inv (EE.pow EE.x (k - 1)))) EE.x EE.y k 1 n s'
              e' c'
        | none => []
      let fronts : List KStep :=
        if !plain then [] else
        match Curves.MT.Front.kumData n sp eD with
        | some AD => [KStep.certs fun (heavy : ℕ) ↦
            (frontStages n sp AD.2 heavy).map fun (g : Unit → List FrontSel) ↦
              fun (_ : Unit) ↦ (g ()).map KumCert.front]
        | none => []
      -- (the cubic model of a quartic after the front ends of the quartic itself: neither order
      -- is always the faster one)
      base :: (ysub ++ idx ++ pw ++ powRad ++ comp ++ binom ++ fermat ++ swap ++ cubic ++ fronts ++
        quartic ++ fermat2)

/-- The plan of `q` itself. -/
def kumPlan (n : ℕ) (sp0 : CPoly ℚ) (q : PE) (plain : Bool) : List KStep :=
  kumPlanC n sp0 q plain (PE.canon n (trim sp0) q) q.toEEy

/-- **The plain run of the plan** (the search as it was written before the plan was separated
from its run; kept as the reference of what `kumCertsM` proposes): each step in turn, the plan
of a new curve made from the substituted integrand and its certificates run on that tree. -/
def kumCertsR {α : Type} : ℕ → ℕ → CPoly ℚ → PE → Bool → ℕ → (KumCert → Option α) → Option α
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, n, sp0, q, plain, heavy, run =>
    (kumPlan n sp0 q plain).findSome? fun (s : KStep) ↦
      match s with
      | .certs g => (g heavy).findSome? fun (th : Unit → List KumCert) ↦ (th ()).findSome? run
      | .wrap n' p' q' wk =>
        kumCertsR fuel n' p' q' true heavy fun (c' : KumCert) ↦ run (wk q'.toEEy c')

/-- The name of a curve with its integrand in the tables of the search. -/
structure KKey where
  n : ℕ
  sp : CPoly ℚ
  q : PE
  plain : Bool
  deriving DecidableEq

/-- **The state of the search**: the plans already made, the canonical forms already computed,
and the curves explored without an answer (with the pass, the fuel, and the checks of the
changes of variables that led there, computed on demand). -/
structure KSt where
  plans : List (KKey × List KStep) := []
  canons : List ((ℕ × CPoly ℚ × PE) × Option RVec) := []
  dead : List (KKey × ℕ × ℕ × List (Thunk Bool)) := []

/-- The check that `KumCert.run` makes for a change of variables `c` proposed on the tree `e` of
`yⁿ = p`. -/
def wrapCheck (n : ℕ) (p : CPoly ℚ) (e : EE) : KumCert → Bool
  | .quotT U V C RX RY kx ky n' p' e' _ =>
    quotCheckT n p (ksOf (kumC n p) e) e U V C RX RY kx ky n' p' e'
  | _ => false

/-- **The search on one curve, with its state.** `q` is the integrand the plan is made from,
`c0` its canonical form, `eR` the tree on which the certificates of this curve are run, `kq`
the integrand that names the curve in the tables; `chk` the checks of the changes of variables
on the way here, `path` the curves on the way here.

What it shares, where `kumCertsR` recomputes:

* **the tree of a new curve is compiled once.** The integrand `q'` after a change of variables
  is a substituted tree, and every certificate of the new curve compiled it again (the residue
  test, the conic test, each front end, the plan itself: seconds each on a tree that is three
  substitutions deep). Here the certificates of the new curve run on the canonical tree
  `∑ⱼ Rⱼ(x) yʲ` of `q'`, behind the identity change of variables
  `quotT x y 1 x y 1 1 n' p' (canonical tree)`: `KumCert.run` checks once, in the function field
  of the new curve, that the two trees are equal — and only when a certificate has answered
  (`KumCert.run_eq_runL`). The plan is still made from `q'`, so the changes of variables
  proposed are the same;
* **the plan of a curve is made once**, for every pass and every way of reaching it;
* **a curve explored without an answer is not explored again** in the same pass with no more
  fuel, provided the changes of variables that led there the first time pass their checks
  (`vf`; each check is computed at most once): then every certificate of that curve failed on
  its own curve, and fails again behind any other change of variables. A curve that is its own
  ancestor on the way is skipped: its certificates are those of the ancestor.

Nothing here is verified, and nothing needs to be: `run` decides. -/
def kumCertsM {α : Type} (vf : Bool) : ℕ → ℕ → CPoly ℚ → PE → Option RVec → EE → PE → Bool → ℕ →
    (KumCert → Option α) → List (Thunk Bool) → List KKey → KSt → Option α × KSt
  | 0, _, _, _, _, _, _, _, _, _, _, _, st => (none, st)
  | fuel + 1, n, sp0, q, c0, eR, kq, plain, heavy, run, chk, path, st =>
    let key : KKey := ⟨n, sp0, kq, plain⟩
    if path.any (fun (k : KKey) ↦ k.plain && decide (k.n = n ∧ k.sp = sp0 ∧ k.q = kq)) then
      (none, st)
    else if st.dead.any (fun (d : KKey × ℕ × ℕ × List (Thunk Bool)) ↦
        decide (d.2.1 = heavy ∧ fuel + 1 ≤ d.2.2.1 ∧ d.1 = key) &&
          (!vf || d.2.2.2.all fun (t : Thunk Bool) ↦ t.get)) then
      (none, st)
    else
      let ps : List KStep × KSt :=
        match st.plans.find? (fun (pk : KKey × List KStep) ↦ decide (pk.1 = key)) with
        | some pk => (pk.2, st)
        | none =>
          let pl := kumPlanC n sp0 q plain c0 eR
          (pl, { st with plans := (key, pl) :: st.plans })
      let r : Option α × KSt := ps.1.foldl (fun (acc : Option α × KSt) (s : KStep) ↦
        if acc.1.isSome then acc else
        match s with
        | .certs g =>
          ((g heavy).findSome? fun (th : Unit → List KumCert) ↦ (th ()).findSome? run, acc.2)
        | .wrap n' p' q' wk =>
          let e' := q'.toEEy
          let ck : Thunk Bool := Thunk.mk fun _ ↦ wrapCheck n sp0 eR (wk e' KumCert.fast)
          let spc := trim p'
          let cs : Option RVec × KSt :=
            match acc.2.canons.find? (fun (cv : (ℕ × CPoly ℚ × PE) × Option RVec) ↦
                decide (cv.1 = (n', spc, q'))) with
            | some cv => (cv.2, acc.2)
            | none =>
              let v := PE.canon n' spc q'
              (v, { acc.2 with canons := ((n', spc, q'), v) :: acc.2.canons })
          match cs.1 with
          | none =>
            kumCertsM vf fuel n' p' q' none e' q' true heavy
              (fun (c' : KumCert) ↦ run (wk e' c')) (ck :: chk) (key :: path) cs.2
          | some v =>
            let qc := rvToPE n' spc v
            let ec := qc.toEEy
            if ec = e' then
              kumCertsM vf fuel n' p' q' (some v) e' qc true heavy
                (fun (c' : KumCert) ↦ run (wk e' c')) (ck :: chk) (key :: path) cs.2
            else
              let idw : KumCert → KumCert := fun (c' : KumCert) ↦
                KumCert.quotT EE.x EE.y (EE.cst 1) EE.x EE.y 1 1 n' p' ec c'
              let ck2 : Thunk Bool := Thunk.mk fun _ ↦ wrapCheck n' p' e' (idw KumCert.fast)
              kumCertsM vf fuel n' p' q' (some v) ec qc true heavy
                (fun (c' : KumCert) ↦ run (wk e' (idw c'))) (ck2 :: ck :: chk) (key :: path)
                cs.2) (none, ps.2)
      if r.1.isSome then r
      else (none, { r.2 with dead := (key, heavy, fuel + 1, chk) :: r.2.dead })

/-- **All the passes** `heavies` of the search (the fields that cost more come later), with one
state: the plans and the curves explored are shared by the passes. -/
def kumCertsAll {α : Type} (vf : Bool) (fuel n : ℕ) (sp0 : CPoly ℚ) (q : PE) (plain : Bool)
    (heavies : List ℕ) (run : KumCert → Option α) : Option α :=
  let c0 := PE.canon n (trim sp0) q
  let e := q.toEEy
  (heavies.foldl (fun (acc : Option α × KSt) (h : ℕ) ↦
    if acc.1.isSome then acc else kumCertsM vf fuel n sp0 q c0 e q plain h run [] [] acc.2)
    (none, {})).1

/-- **One pass of the search** (the search of `RTB.CLI.kumCertsAux`; total: structural recursion
on the fuel). -/
def kumCertsT {α : Type} (fuel n : ℕ) (sp0 : CPoly ℚ) (q : PE) (plain : Bool) (heavy : ℕ)
    (run : KumCert → Option α) : Option α :=
  kumCertsAll true fuel n sp0 q plain [heavy] run

end Rat

/-- **The search for an expression tree on `yⁿ = p(x)`**: the tree as an expression with the
radical `ⁿ√p`, then the passes of the search (`kumCertsAll`: the fields that cost more come
later), as in the tool. Certificates are proposed to `run`; the first result is returned. -/
def searchKS (n : ℕ) (p : CPoly ℚ) (e : EE) (α : Type) (run : KumCert → Option α) : Option α :=
  let sp := trim p
  let q := eeToPE n sp e
  kumCertsAll true 4 n sp q true [0, 1, 2, 3, 4, 5] run

end KS

/-!
### A filter of the search (speed only)

The certificate search `KS.kumCertsT` proposes certificates to a continuation `run`, which runs
them through the verified `KumCert.run`. A certificate `quotT U V C RX RY kx ky n' p' e' c'`
(a change of variables onto the curve `v^{n'} = p'(u)`, then the certificate `c'` of `e'` on the
new curve) runs the check of the change of variables `quotCheckT` (six zero tests in the function
field of the given curve) and then `c'.run n' p' e'`. The search proposes the certificates of the
new curve one after the other, each wrapped by the same change of variables, so the same check
was computed once per inner certificate.

(Since `KumCert.run_eq_runL` the compiled `run` itself runs the inner certificate first and the
check of the change of variables only when it has answered, and the search does not use the
filter below any more; it is kept for its statement.)

`KumCert.innerOK c` is a necessary condition for `c.run n p e ≠ none`, whatever `n`, `p`, `e`:
the inner certificates of `c` give an answer on their own curves. It costs the inner runs and
none of the checks of the changes of variables around them. Nothing here is part of a theorem:
the filter only decides which certificates are proposed.
-/

/-- A necessary condition for `c.run n p e ≠ none` (for every `n`, `p`, `e`): every inner
certificate of a change of variables gives an answer on its own curve. -/
def KumCert.innerOK : KumCert → Bool
  | .quotT _ _ _ _ _ _ _ n' p' e' inner => inner.innerOK && (inner.run n' p' e').isSome
  | _ => true

/-- `innerOK` is necessary: a certificate whose run answers passes it. -/
theorem KumCert.innerOK_of_run : ∀ (c : KumCert) (n : ℕ) (p : CPoly ℚ) (e : EE),
    (c.run n p e).isSome = true → c.innerOK = true
  | .quotT U V C RX RY kx ky n' p' e' inner, n, p, e, h => by
    simp only [KumCert.run] at h
    split_ifs at h with hc
    · simp only [KumCert.innerOK, Bool.and_eq_true]
      exact ⟨KumCert.innerOK_of_run inner n' p' e' h, h⟩
    · simp at h
  | .fast, _, _, _, _ => rfl
  | .genus0 _ _ _, _, _, _, _ => rfl
  | .conic, _, _, _, _ => rfl
  | .front _, _, _, _, _ => rfl
  | .sub _ _ _ _ _ _ _ _ _ _, _, _, _, _ => rfl
  | .quot _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _ => rfl
  | .ratSub _ _ _ _, _, _, _, _ => rfl
  | .anti _, _, _, _, _ => rfl
  | .antiR _, _, _, _, _ => rfl

/-- The certificate at the bottom of the changes of variables. -/
def KumCert.innermost : KumCert → KumCert
  | .quotT _ _ _ _ _ _ _ _ _ _ inner => inner.innermost
  | c => c

/-- Is the certificate at the bottom one whose run costs little (no number field)? -/
def KumCert.cheapInner (c : KumCert) : Bool :=
  match c.innermost with
  | .fast | .genus0 _ _ _ | .conic => true
  | _ => false

/-- **The filter of the search**: a change of variables whose certificate at the bottom is cheap
is proposed only when its inner certificates answer on their own curves (`innerOK`), so the
checks of the changes of variables (`quotCheckT`) are not run for an inner certificate that
gives no answer. A front end at the bottom is proposed as it is: its run can cost more than the
checks, and it would run twice when it answers. -/
def KumCert.propose (c : KumCert) : Bool :=
  match c with
  | .quotT .. => !c.cheapInner || c.innerOK
  | _ => true

/-- The first answer of a certificate proposed by the search, with its witness. (The filter
`KumCert.propose` is not applied any more: the compiled `KumCert.run` runs the inner certificate
of a change of variables before its checks, `KumCert.run_eq_runL`, which is what the filter was
for.) -/
def kumSearchAns (n : ℕ) (p : CPoly ℚ) (e : EE) :
    Option {b : Bool // ∃ c : KumCert, c.run n p e = some b} :=
  KS.searchKS n p e {b : Bool // ∃ c : KumCert, c.run n p e = some b} fun c ↦
    match h : c.run n p e with
    | some b => some ⟨b, c, h⟩
    | none => none

/-- **`kumDecideTotal` with the search first**: for a tree without `exp`, `log`, the first answer
of a certificate proposed by `KS.searchKS`; otherwise `kumDecideTotal`. -/
def kumDecideTotalS (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) : Bool :=
  match (if e.nodesOf.isEmpty then kumSearchAns n p e else none) with
  | some b => b.1
  | none => kumDecideTotal cs n p hk e h

/-- **The search changes nothing but the time**: `kumDecideTotalS = kumDecideTotal`. -/
theorem kumDecideTotalS_eq : @kumDecideTotalS = @kumDecideTotal := by
  funext cs n p hk e h
  unfold kumDecideTotalS
  split
  · next b hb =>
    split_ifs at hb with he
    obtain ⟨c, hc⟩ := b.2
    have hl : e.nodesOf.length = 0 := by
      rw [List.isEmpty_iff] at he
      rw [he]; rfl
    obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hn, hgen⟩ :=
      MTower.exists_of_base (hasBase_of_kumOK n p hk) (ksOf (kumC n p) e) 0
    have h1 := c.sound n p e b.1 hc T hn (fun z ↦ hn ▸ hgen z)
    have h2 := kumDecideTotal_spec cs n p hk e h T (hn.trans hl.symm)
      (fun z ↦ by rw [hl, ← hn]; exact hgen z)
    have : b.1 = true ↔ kumDecideTotal cs n p hk e h = true := h1.trans h2.symm
    cases hb1 : b.1 <;> cases hb2 : kumDecideTotal cs n p hk e h <;> simp_all
  · rfl

/-- `totalRN` with `kumDecideTotalS`. -/
def totalRNS (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if hk : kumOK n p = true then
    if h : frontOKc (kumC n p) t = true then
      if t.nf && t.nodesOf.isEmpty then
        some (zeroE n p (ksOf (kumC n p) t) t || kumDecideTotalS cs n p hk t h)
      else none
    else none
  else none

/-- **The compiled total decision on a radical curve runs the search first** (the same function:
`kumDecideTotalS_eq`). -/
@[csimp] theorem totalRN_eq_totalRNS : @totalRN = @totalRNS := by
  funext cs n p t
  unfold totalRN totalRNS
  rw [kumDecideTotalS_eq]

/-- `totalR` with `kumDecideTotalS`. -/
def totalRS (cs : List KumCert) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if hk : kumOK 2 p = true then
    if h : frontOKc (kumC 2 p) t = true then
      if t.nf && t.nodesOf.isEmpty then
        some (zeroE 2 p (ksOf (kumC 2 p) t) t || kumDecideTotalS cs 2 p hk t h)
      else none
    else none
  else none

/-- The same for the square roots (`totalR`). -/
@[csimp] theorem totalR_eq_totalRS : @totalR = @totalRS := by
  funext cs p t
  unfold totalR totalRS
  rw [kumDecideTotalS_eq]

/-- `biquadTotal` with `totalRS`. -/
def biquadTotalS (cs₁ cs₂ cs₃ : List KumCert) (a b cc g : CPoly ℚ) (e : GenAnti.ME) :
    Option Bool :=
  biquadRunG (totalRS cs₁) (totalRS cs₂) (totalRS cs₃) a b cc g e

/-- The same for two square roots (`biquadTotal`, compiled in `KumBiquad.lean` before the
lemmas above: `Uni.runBiquadT` calls it). -/
@[csimp] theorem biquadTotal_eq_biquadTotalS : @biquadTotal = @biquadTotalS := by
  funext cs₁ cs₂ cs₃ a b cc g e
  unfold biquadTotal biquadTotalS
  rw [totalR_eq_totalRS]

end Curves.MT.Front
