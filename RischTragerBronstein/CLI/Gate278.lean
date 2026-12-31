import RischTragerBronstein.CLI.Where256
import RischTragerBronstein.CLI.RadSign
import RischTragerBronstein.CLI.Gate272
import RischTragerBronstein.Algebraic.PowCert278

/-!
# (a278) The gate of the radicals of even index, before every route

The reading of the radicals with a certified sign (a255, `rd255`) covers the radicands that are
rational in `x`. A radical of even index of another radicand (`sqrt((exp(x)-1)^2)`,
`sqrt(sin(x)^2)`, `sqrt(x^2*exp(2*x))`) was read by whatever route took the input, with one
sign, and one verdict was printed for an integrand that is two different functions on two parts
of its real domain (review a264, C); an input whose radicals have no common real interval
(`sqrt(x-2)*sqrt(1-x)`) was answered (E); a radical read up to a sign beside a composition that
hides a radical (`cos(atan(x)/2)`) was taken as free (D).

`a278Gate` reads the input as typed, before every route and in every mode, and returns

* `refuse`: no real interval (the domain polynomials `realDom255` have no common positive point:
  `RealSign.posCert_spec` applied to the constant `-1`; or a radicand that the sign rules below
  bound above by `0`); radicals that are not found independent; an index reduced by an even
  factor; more sign conditions than the gate answers;
* `rewrite`: every radical of even index whose radicand has a factor `fⁿ` typed as such is
  written `|f| · root(v, n)` and the sign of `f` is given by a rule (`PE.a278SB`): the input with
  `±f · root(v, n)`, parsed back and compared with the input at sample points (`peGuard`);
* `split`: the same with the sign of `f` unknown: the inputs for `f > 0` and for `f < 0`; both
  are answered (`Main.answer`), the verdict of the input is theirs when they agree;
* `pass`: nothing to do. In particular a radical `root(f² v, 2)` whose remaining radical
  `root(v, 2)` is not constant, is not the radical of another radical of the input, and is
  independent of the others, is left as typed: the two signs of `f` are exchanged by the
  conjugation `root(v) ↦ -root(v)`, which fixes the other nodes, and the decision is the same
  on both (the argument of a255's `Rd255.faithful`, which is not formalized).

What is exact and what is not. The independence test is exact in one direction: the radicands
are evaluated at rational points of a model in which `x`, one `exp(u₀/d)`, one logarithm, one
arctangent and one `(cos, sin)(w₀/d)` (a rational point of the circle) are independent
variables; a product of radicands with a value that is not a square of a rational number is not
a square in the field of rational functions of these variables (`RTB.PowCert.not_pow_of_eval`
is this argument for one variable; that the functions named are algebraically independent is
classical and not formalized). When the atoms of the radicands do not fit this model (two
logarithms, nested radicals, …) the independence is not tested and the input goes on as before.
The sign rules are: the certificate of a255 for a rational function (`rfSign255`,
`RealSign.posCert_spec`), `exp > 0`, `exp(w) ≥ w + 1`, `log(v) ≤ v − 1`, `|sin|, |cos| ≤ 1`,
`|atan| < 8/5`, even powers, sums and products; they are true statements about the real
functions, applied by unverified code. Every line printed says which of them it rests on.
-/

namespace RTB.CLI

open Curves CPoly

/-! ### The model of the atoms -/

/-- (a278) The arguments of the outermost exponentials, logarithms, arctangents and of the
sines and cosines of an expression. `none` when a radical occurs. -/
structure At278 where
  exps : List PE := []
  logs : List PE := []
  atans : List PE := []
  trigs : List PE := []

def a278Ins (l : List PE) (a : PE) : List PE := if l.contains a then l else l ++ [a]

def PE.a278Atoms (A : At278) : PE → Option At278
  | .x => some A
  | .num _ => some A
  | .add a b => (a.a278Atoms A).bind fun A' ↦ b.a278Atoms A'
  | .mul a b => (a.a278Atoms A).bind fun A' ↦ b.a278Atoms A'
  | .neg a => a.a278Atoms A
  | .inv a => a.a278Atoms A
  | .exp a => some { A with exps := a278Ins A.exps a }
  | .log a => some { A with logs := a278Ins A.logs a }
  | .atan a => some { A with atans := a278Ins A.atans a }
  | .sin a => some { A with trigs := a278Ins A.trigs a }
  | .cos a => some { A with trigs := a278Ins A.trigs a }
  | .root _ _ => none

/-- A rational function of `x` that is not a constant. -/
def PE.a278RF (e : PE) : Option RF :=
  match e.rat? with
  | some (p, q) => if (trim q).isEmpty then none else some (RF.mk' p q)
  | none => none

def RF.a278Nonconst (r : RF) : Bool := r.num.length ≥ 2 || r.den.length ≥ 2

/-- `u/u₀` when it is a rational number. -/
def a278Ratio (u u₀ : RF) : Option ℚ :=
  let c := RF.mul u (RF.inv u₀)
  if c.den == [1] && c.num.length == 1 then some (c.num.headD 0) else none

/-- A family of arguments `kᵢ u₀`, `kᵢ ∈ ℚ`, `u₀` rational in `x` and not constant: `u₀` and a
common denominator `d` of the `kᵢ`. -/
def a278Family (args : List PE) : Option (Option (RF × ℕ)) :=
  match args with
  | [] => some none
  | a₀ :: _ => do
    let u₀ ← a₀.a278RF
    if !u₀.a278Nonconst then none
    let ks ← args.mapM fun (a : PE) ↦ a.a278RF.bind fun (u : RF) ↦ a278Ratio u u₀
    pure (some (u₀, ks.foldl (fun (m : ℕ) (k : ℚ) ↦ Nat.lcm m k.den) 1))

/-- The arguments of the exponentials (`trig = false`) or of the sines and cosines of an
expression, radicands included. -/
def PE.a278Args (trig : Bool) : PE → List PE
  | .x | .num _ => []
  | .add a b | .mul a b => a.a278Args trig ++ b.a278Args trig
  | .neg a | .inv a | .log a | .atan a | .root _ a => a.a278Args trig
  | .exp a => if trig then a.a278Args trig else [a]
  | .sin a | .cos a => if trig then [a] else a.a278Args trig

/-- (a278) The atoms of the radicands with the exponentials (sines and cosines) of the whole
input whose arguments are rational multiples of theirs: `exp(x/2)` beside `root(exp(x) + 2)`
makes `T = exp(x/2)` the variable of the model, in which `exp(2x) + 2 exp(x)` is
`T² (T² + 2)` (with `T = exp(x)` the radicals `root(exp(x) + 2)`, `root(exp(2x) + 2 exp(x))`
looked independent, and they are not over a field with `exp(x/2)`). -/
def a278Widen (p : PE) (A : At278) : At278 :=
  let add (base cands : List PE) : List PE :=
    match base with
    | [] => []
    | a₀ :: _ =>
      match a₀.a278RF with
      | none => base
      | some u₀ =>
        if !u₀.a278Nonconst then base
        else cands.foldl (fun (l : List PE) (c : PE) ↦
          match c.a278RF with
          | some u => if (a278Ratio u u₀).isSome then a278Ins l c else l
          | none => l) base
  { A with exps := add A.exps (p.a278Args false), trigs := add A.trigs (p.a278Args true) }

/-- (a278) The model: `T = exp(u₀/d)`, one logarithm and one arctangent of non-constant
rational functions, `(cos, sin)(w₀/d)`. -/
structure Fr278 where
  eb : Option (RF × ℕ)
  lg : Option PE
  atn : Option PE
  tb : Option (RF × ℕ)

def a278One (l : List PE) : Option (Option PE) :=
  match l with
  | [] => some none
  | [v] => (v.a278RF.bind fun (r : RF) ↦ if r.a278Nonconst then some (some v) else none)
  | _ => none

def a278Frame (A : At278) : Option Fr278 := do
  let eb ← a278Family A.exps
  let tb ← a278Family A.trigs
  let lg ← a278One A.logs
  let atn ← a278One A.atans
  pure ⟨eb, lg, atn, tb⟩

/-- A point of the model: the values of `x`, `T`, the logarithm, the arctangent, and the
parameter `w` of the point `((1 − w²)/(1 + w²), 2w/(1 + w²))` of the circle. -/
structure Pt278 where
  x : ℚ
  t : ℚ
  l : ℚ
  a : ℚ
  w : ℚ

/-- `(c + i s)^m`. -/
def a278CPow (c s : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | m + 1 => let r := a278CPow c s m; (r.1 * c - r.2 * s, r.1 * s + r.2 * c)

def a278Mult (F : Option (RF × ℕ)) (u : PE) : Option ℤ := do
  let (u₀, d) ← F
  let r ← u.a278RF
  let k ← a278Ratio r u₀
  let m := k * d
  if m.den ≠ 1 then none else pure m.num

/-- The value of an expression at a point of the model (a ring homomorphism where it is
defined). -/
def PE.a278Ev (F : Fr278) (P : Pt278) : PE → Option ℚ
  | .x => some P.x
  | .num q => some q
  | .add a b => do pure ((← a.a278Ev F P) + (← b.a278Ev F P))
  | .mul a b => do pure ((← a.a278Ev F P) * (← b.a278Ev F P))
  | .neg a => do pure (-(← a.a278Ev F P))
  | .inv a => do
    let v ← a.a278Ev F P
    if v = 0 then none else pure v⁻¹
  | .exp u => do
    let m ← a278Mult F.eb u
    if P.t = 0 then none
    else pure (if 0 ≤ m then P.t ^ m.toNat else (P.t ^ (-m).toNat)⁻¹)
  | .log v => if F.lg = some v then some P.l else none
  | .atan v => if F.atn = some v then some P.a else none
  | .sin u => do
    let m ← a278Mult F.tb u
    let c := (1 - P.w * P.w) / (1 + P.w * P.w)
    let s := 2 * P.w / (1 + P.w * P.w)
    let r := a278CPow c s m.natAbs
    pure (if m < 0 then -r.2 else r.2)
  | .cos u => do
    let m ← a278Mult F.tb u
    let c := (1 - P.w * P.w) / (1 + P.w * P.w)
    let s := 2 * P.w / (1 + P.w * P.w)
    pure (a278CPow c s m.natAbs).1
  | .root _ _ => none

def a278Pts : List Pt278 :=
  [⟨2, 3, 5, 7, 1 / 2⟩, ⟨3, 2, 7, 5, 2 / 3⟩, ⟨5 / 2, 5, 3, 2, 3 / 2⟩, ⟨7 / 3, 7, 2, 3, 1 / 3⟩,
   ⟨-3 / 2, 5 / 2, 11, 13, 2⟩, ⟨11, 3 / 2, 13, 11, 3⟩, ⟨-5, 7 / 3, 3 / 5, 5 / 7, 1 / 4⟩,
   ⟨13 / 5, 11, 17, 19, 4 / 3⟩, ⟨1 / 3, 13, 2 / 7, 3 / 11, 5 / 2⟩, ⟨7, 17, 5 / 3, 7 / 2, 3 / 4⟩,
   ⟨-7 / 2, 19, 23, 29, 5⟩, ⟨17 / 3, 1 / 2, 1 / 3, 1 / 5, 1 / 5⟩]

/-- A point of the model at which the expression has a value that is not a square in `ℚ`:
then it is not a square in the field of the model. -/
def a278NonSq (F : Fr278) (e : PE) : Option (Pt278 × ℚ) :=
  a278Pts.findSome? fun (P : Pt278) ↦
    match e.a278Ev F P with
    | some q => if q ≠ 0 && !PowCert.qIsPow 2 q then some (P, q) else none
    | none => none

/-! ### Factors and signs -/

def a278Merge (f g : List (PE × ℤ)) : List (PE × ℤ) :=
  g.foldl (fun (acc : List (PE × ℤ)) (ek : PE × ℤ) ↦
    if acc.any (fun (x : PE × ℤ) ↦ x.1 == ek.1) then
      acc.map fun (x : PE × ℤ) ↦ if x.1 == ek.1 then (x.1, x.2 + ek.2) else x
    else acc ++ [ek]) f

/-- A product as a rational constant and factors with integer exponents (the factors are not
products, quotients, opposites or numbers). -/
def PE.a278Fac : PE → ℚ × List (PE × ℤ)
  | .num q => (q, [])
  | .mul a b =>
    let fa := a.a278Fac
    let fb := b.a278Fac
    (fa.1 * fb.1, a278Merge fa.2 fb.2)
  | .neg a => let fa := a.a278Fac; (-fa.1, fa.2)
  | .inv a =>
    let fa := a.a278Fac
    if fa.1 = 0 then (1, [(.inv a, 1)])
    else (fa.1⁻¹, fa.2.map fun (x : PE × ℤ) ↦ (x.1, -x.2))
  | e => (1, [(e, 1)])

/-- `e^k` for an integer `k`. -/
def PE.a278ZPow (e : PE) (k : ℤ) : PE :=
  if 0 ≤ k then e.npow k.toNat else .inv (e.npow (-k).toNat)

def a278Prod (l : List PE) : PE :=
  match l with
  | [] => .num 1
  | a :: t => t.foldl (fun (acc : PE) (b : PE) ↦ .mul acc b) a

/-- The certified sign from candidate bounds: a lower bound certified `≥ 0`, or an upper bound
certified `≤ 0`, on the domain `gs` (`rfSign255`, `RealSign.posCert_spec`). -/
def a278FromBd (gs : List (CPoly ℚ)) (l u : List RF) : Option Bool :=
  if l.any (fun (r : RF) ↦ rfSign255 gs r == some true) then some true
  else if u.any (fun (r : RF) ↦ (trim r.num).isEmpty || rfSign255 gs r == some false) then
    some false
  else none

/-- (a278) **The sign rules**: `(sign, lower bounds, upper bounds)` of an expression at the real
points where the polynomials of `gs` are positive and the expression has a value; the sign is
`some true` for `≥ 0`, `some false` for `≤ 0`; the bounds are rational functions of `x`.
Rules: a rational function by the certificate of a255; `exp > 0`, `exp(w) ≥ w + 1`;
`log(v) ≤ v − 1`; `−1 ≤ sin, cos ≤ 1`; `−8/5 < atan < 8/5`; an even root is `≥ 0`; products and
quotients by the signs of their factors (even powers are `≥ 0`); sums by the signs of the terms
or by the sums of their bounds. -/
partial def PE.a278SB (gs : List (CPoly ℚ)) (e : PE) : Option Bool × List RF × List RF :=
  match e.a278RF with
  | some r => (rfSign255 gs r, [r], [r])
  | none =>
    let fin (sg : Option Bool) (l u : List RF) : Option Bool × List RF × List RF :=
      let sg := match sg with
        | some b => some b
        | none => a278FromBd gs l u
      (sg, (if sg == some true then RF.zero :: l else l).take 6,
        (if sg == some false then RF.zero :: u else u).take 6)
    match e with
    | .add a b =>
      let ra := a.a278SB gs
      let rb := b.a278SB gs
      let l := (ra.2.1.flatMap fun (x : RF) ↦ rb.2.1.map fun (y : RF) ↦ RF.add x y).take 6
      let u := (ra.2.2.flatMap fun (x : RF) ↦ rb.2.2.map fun (y : RF) ↦ RF.add x y).take 6
      fin (if ra.1.isSome && ra.1 == rb.1 then ra.1 else none) l u
    | .exp w =>
      fin (some true) (match w.a278RF with
        | some r => [RF.add r (RF.ofPoly [1])]
        | none => []) []
    | .log v =>
      fin none [] (match v.a278RF with
        | some r => [RF.sub r (RF.ofPoly [1])]
        | none => [])
    | .sin _ => fin none [RF.ofPoly [-1]] [RF.ofPoly [1]]
    | .cos _ => fin none [RF.ofPoly [-1]] [RF.ofPoly [1]]
    | .atan _ => fin none [RF.ofPoly [-8 / 5]] [RF.ofPoly [8 / 5]]
    | .root n a => if n % 2 == 0 then fin (some true) [] [] else fin (a.a278SB gs).1 [] []
    | _ =>
      -- a product, a quotient or an opposite: the constant and the factors
      let cf := e.a278Fac
      if cf.1 = 0 then (some true, [RF.zero], [RF.zero])
      else
        match cf.2 with
        | [(f, 1)] =>
          -- a constant times one factor: the bounds are scaled
          if f == e then fin none [] []
          else
            let rf := f.a278SB gs
            let sc (l : List RF) : List RF := l.map fun (x : RF) ↦ RF.mul (RF.ofPoly [cf.1]) x
            if 0 < cf.1 then fin rf.1 (sc rf.2.1) (sc rf.2.2)
            else fin (rf.1.map not) (sc rf.2.2) (sc rf.2.1)
        | fs =>
          if fs.any (fun (x : PE × ℤ) ↦ x.1 == e) then fin none [] []
          else
            let sgs := fs.filterMap fun (x : PE × ℤ) ↦
              if x.2 % 2 == 0 then none else some (x.1.a278SB gs).1
            let sg : Option Bool := sgs.foldl (fun (acc : Option Bool) (s : Option Bool) ↦
              match acc, s with
              | some a, some b => some (a == b)
              | _, _ => none) (some (decide (0 < cf.1)))
            fin sg [] []

/-- The sign of an expression by the rules (`PE.a278SB`). -/
def PE.a278Sign (gs : List (CPoly ℚ)) (e : PE) : Option Bool := (e.a278SB gs).1

/-! ### The radicals of even index with a radicand that is not rational in `x` -/

/-- (a278) A radical `root(a, n)` written `pos · out · (± for each factor of sg) · root(v, n)`:
`pos` the exponentials taken out (positive), `out = ∏ f^k` the powers taken out, `sg` the
factors `f` with `k` odd (`|f|^k = ± f^k`), `v` what is left; `red`: `v` is not constant and
all its exponents share an even factor with `n` (an index reduced by an even factor). -/
structure Ex278 where
  n : ℕ
  a : PE
  pos : List PE
  out : List PE
  sg : List PE
  v : PE
  red : Bool
  deriving Inhabited

def Ex278.R (r : Ex278) : PE := .root r.n r.a

def Ex278.trivial (r : Ex278) : Bool := r.pos.isEmpty && r.out.isEmpty

def Ex278.vConst (r : Ex278) : Bool := r.v.const?.isSome

def a278Extract (n : ℕ) (a : PE) : Ex278 :=
  let cf := a.a278Fac
  if cf.1 = 0 || n = 0 then ⟨n, a, [], [], [], a, false⟩
  else
    let N : ℤ := n
    let step (acc : List PE × List PE × List PE × List (PE × ℤ)) (fm : PE × ℤ) :
        List PE × List PE × List PE × List (PE × ℤ) :=
      match fm.1 with
      | .exp w =>
        (acc.1 ++ [PE.exp (if fm.2 == N then w else .mul (.num ((fm.2 : ℚ) / n)) w)], acc.2)
      | f =>
        let k := fm.2.ediv N
        let r := fm.2.emod N
        (acc.1, if k = 0 then acc.2.1 else acc.2.1 ++ [f.a278ZPow k],
          if k % 2 == 0 then acc.2.2.1 else acc.2.2.1 ++ [f],
          if r = 0 then acc.2.2.2 else acc.2.2.2 ++ [(f, r)])
    let res := cf.2.foldl step ([], [], [], [])
    let inner := res.2.2.2
    let vf := inner.map fun (x : PE × ℤ) ↦ x.1.a278ZPow x.2
    let v : PE :=
      if inner.isEmpty then .num cf.1
      else if cf.1 = 1 then a278Prod vf else .mul (.num cf.1) (a278Prod vf)
    let g := inner.foldl (fun (g : ℕ) (x : PE × ℤ) ↦ Nat.gcd g x.2.natAbs) n
    -- a factor left alone under the radical with an odd exponent (`root(f³, 2) = |f| root(f, 2)`)
    -- is `≥ 0` where the radical is real: its sign is not a condition
    let sg := match inner with
      | [(f, r)] => if r % 2 == 1 && 0 < cf.1 then res.2.2.1.filter (· != f) else res.2.2.1
      | _ => res.2.2.1
    if res.1.isEmpty && res.2.1.isEmpty then ⟨n, a, [], [], [], a, !inner.isEmpty && g % 2 == 0⟩
    else ⟨n, a, res.1, res.2.1, sg, v, !inner.isEmpty && g % 2 == 0⟩

/-- The one kind of atom of a radicand: `0` exponentials, `1` one logarithm, `2` one
arctangent. -/
def a278Kind (a : PE) : Option ℕ :=
  match PE.a278Atoms ({} : At278) a with
  | some A =>
    if !A.exps.isEmpty && A.logs.isEmpty && A.atans.isEmpty && A.trigs.isEmpty then some 0
    else if A.exps.isEmpty && A.logs.length == 1 && A.atans.isEmpty && A.trigs.isEmpty then
      some 1
    else if A.exps.isEmpty && A.logs.isEmpty && A.atans.length == 1 && A.trigs.isEmpty then
      some 2
    else none
  | none => none

/-- A radicand without `x` outside its one kind of atom, as a rational function of that atom
(written `x`): `exp(m u₀/d) ↦ x^m`, the logarithm or the arctangent `↦ x`. -/
def PE.a278Pure (F : Fr278) (k : ℕ) : PE → Option PE
  | .x => none
  | .num q => some (.num q)
  | .add a b => do pure (.add (← a.a278Pure F k) (← b.a278Pure F k))
  | .mul a b => do pure (.mul (← a.a278Pure F k) (← b.a278Pure F k))
  | .neg a => do pure (.neg (← a.a278Pure F k))
  | .inv a => do pure (.inv (← a.a278Pure F k))
  -- (a282) not a power over 10000 (`PE.powMax282`)
  | .exp u => if k == 0 then (a278Mult F.eb u).bind fun (m : ℤ) ↦
      if m.natAbs ≤ 10000 then some (PE.x.a278ZPow m) else none else none
  | .log v => if k == 1 && F.lg == some v then some .x else none
  | .atan v => if k == 2 && F.atn == some v then some .x else none
  | .sin _ | .cos _ | .root _ _ => none

/-- The atom of kind `k` of the model, as an expression. -/
def a278AtomPE (F : Fr278) (k : ℕ) : Option PE :=
  match k with
  | 0 => F.eb.map fun (ud : RF × ℕ) ↦
    PE.exp (if ud.2 == 1 then ud.1.toPE else .mul (.num (1 / (ud.2 : ℚ))) ud.1.toPE)
  | 1 => F.lg.map PE.log
  | _ => F.atn.map PE.atan

/-- `x` replaced by `A` in a rational expression. -/
def PE.a278SubX : PE → PE → PE
  | .x, A => A
  | .add a b, A => .add (a.a278SubX A) (b.a278SubX A)
  | .mul a b, A => .mul (a.a278SubX A) (b.a278SubX A)
  | .neg a, A => .neg (a.a278SubX A)
  | .inv a, A => .inv (a.a278SubX A)
  | e, _ => e

/-- (a278) The radical of a radicand that is a rational function `p/q` of one atom `A` alone
(a polynomial in `exp(x)`, in `log(x)`, …), read as a255 reads a rational function of `x`:
`p qⁿ⁻¹ = s rⁿ` (`rootSplit`, exact), `root(p/q, n) = |r/q|(A) · root(s(A), n)`. The radicand
left is a canonical form (two typed radicands that are the same function of `A` give the same
expression). -/
def a278ExtractPure (F : Fr278) (n : ℕ) (a : PE) : Option Ex278 := do
  let k ← a278Kind a
  let A ← a278AtomPE F k
  let b ← a.a278Pure F k
  let (P, Q) ← b.rat?
  if (trim Q).isEmpty || (trim P).isEmpty then none
  let r₀ := RF.mk' P Q
  let sr := rootSplit n (trim (CPoly.mul r₀.num (ppow r₀.den (n - 1))))
  let s := trim sr.1
  if s.isEmpty then none
  let co := RF.mk' sr.2 r₀.den
  let g := ((yun s).zipIdx.filter fun (ai : CPoly ℚ × ℕ) ↦ 2 ≤ (trim ai.1).length).foldl
    (fun (g : ℕ) (ai : CPoly ℚ × ℕ) ↦ Nat.gcd g (ai.2 + 1)) n
  let red := s.length > 1 && g % 2 == 0
  if co.den == [1] && co.num.length == 1 && 0 < co.num.headD 0 then
    pure ⟨n, a, [], [], [], r₀.toPE.a278SubX A, red⟩
  else
    let c := co.toPE.a278SubX A
    pure ⟨n, a, [], [c], [c],
      if s.length == 1 then .num (s.headD 0) else (PE.ofPoly s).a278SubX A, red⟩

/-- The radical with the signs `σ` (`true`: `f ≥ 0`) of the factors of `sg`. -/
def Ex278.read (r : Ex278) (σ : PE → Bool) : PE :=
  let neg := (r.sg.filter fun (f : PE) ↦ !σ f).length % 2 == 1
  let core := a278Prod (r.pos ++ r.out ++
    (if r.vConst && r.v.const? == some 1 then [] else [PE.root r.n r.v]))
  if neg then .neg core else core

/-- The canonical form of a radicand that is a rational function of one atom alone (the
radicand itself otherwise). -/
def a278Canon (F : Fr278) (v : PE) : PE :=
  (do
    let k ← a278Kind v
    let A ← a278AtomPE F k
    let b ← v.a278Pure F k
    let (P, Q) ← b.rat?
    if (trim Q).isEmpty || (trim P).isEmpty then none
    pure ((RF.mk' P Q).toPE.a278SubX A)).getD v

/-- (a278) **The sign of a rational function of one atom on the domain of the radicals in
that atom**: `f = r(A)`, `A` the exponential `T` of the model, its logarithm or its
arctangent; the conditions are `T > 0` (for the exponential) and `s(A) > 0` for every radicand
of even index that is a rational function `s` of the same atom alone; the sign of `r` where
the conditions hold, by the certificate of a255 in the variable `A` (`rfSign255`,
`RealSign.posCert_spec`: for all real values of the variable, a fortiori for the values the
atom takes). `exp(x) - 5 ≤ 0` where `1 - exp(3x) > 0`. -/
def a278SignPure (F : Fr278) (ev : List (ℕ × PE)) (f : PE) : Option Bool := do
  let k ← a278Kind f
  let b ← f.a278Pure F k
  let (P, Q) ← b.rat?
  if (trim Q).isEmpty then none
  let gsT : List (CPoly ℚ) := (if k == 0 then [[0, 1]] else []) ++
    ev.filterMap fun (na : ℕ × PE) ↦
      if a278Kind na.2 == some k then
        (na.2.a278Pure F k).bind fun (b' : PE) ↦ b'.rat?.bind fun (PQ : CPoly ℚ × CPoly ℚ) ↦
          if (trim PQ.2).isEmpty || (trim PQ.1).isEmpty then none
          else some (trim (CPoly.mul PQ.1 PQ.2))
      else none
  rfSign255 gsT (RF.mk' P Q)

/-- A sine or cosine of an arctangent, an exponential of a logarithm: compositions that can be
algebraic (`cos(atan(x)/2)`, `exp(log(x)/2)`). -/
def PE.a278HasAtan : PE → Bool
  | .x | .num _ => false
  | .atan _ => true
  | .add a b | .mul a b => a.a278HasAtan || b.a278HasAtan
  | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .root _ a => a.a278HasAtan

def PE.a278Hidden : PE → Bool
  | .x | .num _ => false
  | .sin a | .cos a => a.a278HasAtan || a.a278Hidden
  | .exp a => a.hasLog255 || a.a278Hidden
  | .add a b | .mul a b => a.a278Hidden || b.a278Hidden
  | .neg a | .inv a | .log a | .atan a | .root _ a => a.a278Hidden

/-- Is `t` a subterm of the expression? -/
def PE.a278Has (t : PE) (e : PE) : Bool :=
  e == t ||
    match e with
    | .x | .num _ => false
    | .add a b | .mul a b => PE.a278Has t a || PE.a278Has t b
    | .neg a | .inv a | .exp a | .log a | .sin a | .cos a | .atan a | .root _ a =>
      PE.a278Has t a

/-- The non-empty sublists. -/
def a278Subsets : List PE → List (List PE)
  | [] => []
  | a :: t => let r := a278Subsets t; [a] :: (r.map fun (l : List PE) ↦ a :: l) ++ r

/-- (a278) The result of the gate. -/
inductive G278 where
  | pass
  | refuse (ls : List String)
  | rewrite (s' note : String)
  | split (note : String) (brs : List (String × String))

def a278ReplaceAll (p : PE) (rs : List (PE × PE)) : PE :=
  rs.foldl (fun (q : PE) (tu : PE × PE) ↦ PE.replaceNode255 tu.1 tu.2 q) p

/-- (a278) **Several radicals of rational radicands read on a branch** (a255's `radAmb` with
two radicals or more: `Main.answer` answered one branch and said that the others were not
answered): when the open sign conditions are at most two (up to sign), the input on each
combination of signs, the radicals replaced by their values there (`Rd255.vals`); a
combination without a real point (`RealSign.posCert_spec` on the constant `-1`) is left out.
`none`: not of this form. -/
def a278AmbSplit (p : PE) (gs : List (CPoly ℚ)) (amb : List Rd255) : Option G278 := do
  let items := amb.filterMap fun (r : Rd255) ↦
    match r.amb, r.vals with
    | [c], some v => some (r, rfNorm255 c, v)
    | _, _ => none
  if items.isEmpty then none
  let reps : List RF := items.foldl (fun (acc : List RF) (it : Rd255 × RF × PE × PE) ↦
    if acc.any (fun (c : RF) ↦ c == it.2.1 || c == RF.neg it.2.1) then acc
    else acc ++ [it.2.1]) []
  if reps.length > 2 then none
  let pats : List (List Bool) :=
    if reps.length == 1 then [[true], [false]]
    else [[true, true], [true, false], [false, true], [false, false]]
  let brs := pats.filterMap fun (bs : List Bool) ↦
    let cb := reps.zip bs
    let sgn (c : RF) : Bool :=
      match cb.find? (fun (x : RF × Bool) ↦ x.1 == c) with
      | some x => x.2
      | none =>
        match cb.find? (fun (x : RF × Bool) ↦ x.1 == RF.neg c) with
        | some x => !x.2
        | none => true
    let extra := cb.map fun (x : RF × Bool) ↦
      let A := trim (CPoly.mul x.1.num x.1.den)
      if x.2 then A else trim (CPoly.neg A)
    if polyNonneg255 (gs ++ extra) [-1] then none
    else
      let p' := a278ReplaceAll p (items.map fun (it : Rd255 × RF × PE × PE) ↦
        (it.1.R, if sgn it.2.1 then it.2.2.1 else it.2.2.2))
      let s' := p'.str
      match parse s' with
      | .ok _ =>
        some (" and ".intercalate (cb.map fun (x : RF × Bool) ↦
          rfStr x.1 ++ (if x.2 then " > 0" else " < 0")), s')
      | .error _ => none
  let rd := "; ".intercalate (items.map fun (it : Rd255 × RF × PE × PE) ↦
    it.1.R.str ++ " = " ++ it.1.readStr ++ " where " ++ it.1.ambStr)
  match brs with
  | [] => none
  | [(c, s')] =>
    pure (.rewrite s' ("read as " ++ s' ++ s!" where {c}: the radicals are read on a branch " ++
      s!"({rd}; the readings of rd255, taken to be those of simpRad), and the other " ++
      "combinations of signs have no real point where the rational radicands of even index " ++
      "and the rational arguments of the logarithms are positive (RealSign.posCert_spec " ++
      "applied to the constant -1); the answer below is the answer for the read expression"))
  | _ =>
    pure (.split (s!"the radicals of the input are read on a branch each ({rd}; the readings " ++
      "of rd255, taken to be those of simpRad): the input is answered on each combination " ++
      "of signs that has a real point, as the input with the radicals replaced by their " ++
      "values there") brs)

/-- (a278) **An input without a real interval answered as a formal expression** (only with
`RTB_FORMAL278` set; the default is a refusal): every radical of even index is a square root,
none inside another, nothing can be taken out of any of them (`a278Extract`, `rootSplit`,
`a278ExtractPure`: the radicand has no square factor that the tool sees), no node hides a
radical, the arguments of the logarithms outside the radicals are positive on a common
interval, and no product of their radicands is a square (a value that is not a square at a
rational point of the model of the atoms, for every subset). Then the square roots are
independent, any choice of their values is a conjugate of any other, and the decision does not
depend on the choice (not formalized). -/
def a278FormalOK (p : PE) (ev : List (ℕ × PE)) : Bool :=
  -- the logarithms alone (the radicals replaced by 1) have a real interval: the values of
  -- logarithms at arguments of opposite signs differ by constants that are not conjugate
  (let pL := ev.foldl (fun (q : PE) (na : ℕ × PE) ↦
      PE.replaceNode255 (.root na.1 na.2) (.num 1) q) p
   let gsL := realDom255 pL
   gsL.isEmpty || !polyNonneg255 gsL [-1]) &&
  !p.a278Hidden && ev.length ≤ 6 &&
  ev.all (fun (na : ℕ × PE) ↦ na.1 == 2 && na.2.radicands.isEmpty) &&
  match (((ev.map (·.2)).foldlM (fun (A : At278) (v : PE) ↦ PE.a278Atoms A v)
      ({} : At278)).map (a278Widen p)).bind a278Frame with
  | none => false
  | some F =>
    ev.all (fun (na : ℕ × PE) ↦
      let e := a278Extract na.1 na.2
      e.trivial && !e.red &&
      match na.2.rat? with
      | some (P, Q) =>
        let r₀ := RF.mk' P Q
        (trim (rootSplit 2 (trim (CPoly.mul r₀.num r₀.den))).2).length ≤ 1
      | none =>
        match a278ExtractPure F na.1 na.2 with
        | some e' => e'.out.isEmpty && !e'.red
        | none => true) &&
    (a278Subsets (ev.map (·.2)).eraseDups).all fun (S : List PE) ↦
      (a278NonSq F (a278Prod S)).isSome

/-- (a278) **The gate** (see the head of the file). `formal`: an input without a real interval
is answered as a formal expression when `a278FormalOK` holds (`RTB_FORMAL278`). -/
def a278Gate (s : String) (formal : Bool := false) : G278 :=
  match parse s with
  | .error _ => .pass
  | .ok p =>
    let ev := p.radicands.filter fun (na : ℕ × PE) ↦ na.1 % 2 == 0
    let gs := realDom255 p
    -- an input without a real interval: refused, or (`formal`) answered as a formal expression
    let noReal (ls : List String) : G278 :=
      if formal && a278FormalOK p ev then
        .rewrite s ("the input has no real value on any interval; with RTB_FORMAL278 it is " ++
          "answered as a formal expression: its radicals of even index are square roots " ++
          "with nothing to take out, and no product of their radicands is a square (values " ++
          "at rational points), so that the decision is the same for every choice of the " ++
          "values of the radicals (a conjugation; the argument is not formalized)")
      else .refuse ls
    -- no real interval: the domain polynomials have no common positive point
    if !gs.isEmpty && polyNonneg255 gs [-1] then
      noReal ["unsupported: the input has no real value on any interval: there is no real " ++
        "x at which " ++ ", ".intercalate (gs.map polyStr) ++ " are all positive (the " ++
        "numerator times the denominator of each rational radicand of even index and of each " ++
        "rational argument of a logarithm; RealSign.posCert_spec applied to the constant -1)"]
    else if ev.isEmpty then .pass
    else
    let nonrat := ev.filter fun (na : ℕ × PE) ↦ na.2.rat?.isNone
    -- a radical read up to a sign beside a composition that can hide a radical
    if p.a278Hidden && (radRds255 p).any (fun (r : Rd255) ↦ !r.amb.isEmpty) &&
        (a163Pre s).isNone then
      .refuse ["unsupported: a radical of the input is read up to a sign (" ++
        "; ".intercalate (((radRds255 p).filter fun (r : Rd255) ↦ !r.amb.isEmpty).map
          fun (r : Rd255) ↦ r.R.str ++ " = " ++ r.readStr ++ " where " ++ r.ambStr) ++
        ") beside a sine or cosine of an arctangent or an exponential of a logarithm, which " ++
        "can be a radical that the tool does not see: the branches of the reading are not " ++
        "known to be exchanged by a conjugation, and no verdict is given"]
    else if nonrat.isEmpty then
      -- two radicals or more of rational radicands read on a branch: every branch is answered
      -- (the readings are computed only when there are two radicals: `radAmb` searches sign
      -- certificates)
      if ev.length < 2 then .pass
      else
        let amb := radAmb p
        if amb.length ≥ 2 then (a278AmbSplit p gs amb).getD .pass else .pass
    else
    -- a radicand bounded above by 0
    match nonrat.find? (fun (na : ℕ × PE) ↦ na.2.radicands.isEmpty &&
        na.2.a278Sign gs == some false) with
    | some na =>
      noReal ["unsupported: the radicand of " ++ (PE.root na.1 na.2).str ++ " is nowhere " ++
        "positive at a real point (sign rules of a278: exp > 0, exp(w) >= w + 1, log(v) <= " ++
        "v - 1, |sin|, |cos| <= 1, |atan| < 8/5, even powers, and the certificate " ++
        "RealSign.posCert_spec for rational functions): the input has no real value on any " ++
        "interval"]
    | none =>
    -- the radicals without a radical inside
    let nested := nonrat.any fun (na : ℕ × PE) ↦ !na.2.radicands.isEmpty
    -- the model of the atoms of the typed radicands
    let frame : Option Fr278 :=
      if nested then none
      else (((ev.map (·.2)).foldlM (fun (A : At278) (v : PE) ↦ PE.a278Atoms A v)
        ({} : At278)).map (a278Widen p)).bind a278Frame
    -- (a radicand with a radical inside is read by its typed powers only: `sqrt(r^2)`, `r` a
    -- radical, is `|r|`)
    let exs := nonrat.map
      fun (na : ℕ × PE) ↦
        let e := a278Extract na.1 na.2
        if e.trivial then (frame.bind fun (F : Fr278) ↦ a278ExtractPure F na.1 na.2).getD e
        else
          match frame with
          | some F => if e.vConst then e else { e with v := a278Canon F e.v }
          | none => e
    match exs.find? (·.red) with
    | some r =>
      .refuse ["unsupported: the radicand of " ++ r.R.str ++ " is a power whose exponent " ++
        s!"shares an even factor with the index {r.n} (after the factors typed as powers are " ++
        "taken out, " ++ r.v.str ++ " is left): the radical is a root of lower index of an " ++
        "absolute value, which the tool does not read when the radicand is not rational in x"]
    | none =>
    -- the radicands left, with those of the rational radicals of even index
    let vsN := (exs.filter fun (r : Ex278) ↦ !r.vConst).map (·.v)
    let vsR := (ev.filter fun (na : ℕ × PE) ↦ na.2.rat?.isSome && na.2.const?.isNone).map (·.2)
    let vs := (vsN ++ vsR).eraseDups
    -- independence: every product of radicands with one that is not rational has a value
    -- that is not a square
    let dep : Option (List PE) :=
      match frame with
      | none => none
      | some F =>
        if vs.length > 6 then some vs
        else (a278Subsets vs).find? fun (S : List PE) ↦
          S.any (fun (v : PE) ↦ vsN.contains v) && (a278NonSq F (a278Prod S)).isNone
    match dep with
    | some S =>
      .refuse ["unsupported: the radicals of even index of the input are not found " ++
        "independent: the product of the radicands " ++ ", ".intercalate (S.map PE.str) ++
        (if S.length > 6 then " (more than six radicals: not tested)" else
          s!" has no value that is not a square at the {a278Pts.length} rational points " ++
          "tried (it may be a square)") ++ "; a reading of these radicals could differ from " ++
        "the real radicals by a sign on a part of the real domain, and no verdict is given"]
    | none =>
    -- the radicals whose sign must be known
    let shared (r : Ex278) : Bool :=
      (exs.filter fun (r' : Ex278) ↦ r'.v == r.v).length > 1 || vsR.contains r.v
    let need0 := exs.filter fun (r : Ex278) ↦ !r.trivial &&
      (r.vConst || shared r || frame.isNone || p.a278Hidden)
    -- innermost first: a radical that contains another one to be rewritten waits for the next
    -- pass of the gate (on the rewritten input)
    let need := need0.filter fun (r : Ex278) ↦
      !need0.any fun (r' : Ex278) ↦ r'.R != r.R && PE.a278Has r'.R r.a
    if need.isEmpty then .pass
    else
    -- the radicals with the radicand of one that is rewritten are written with the same
    -- (canonical) radicand
    let also := exs.filter fun (r : Ex278) ↦ r.trivial && r.v != r.a &&
      need.any fun (r' : Ex278) ↦ r'.v == r.v
    let fsAll := (need.flatMap (·.sg)).eraseDups
    let known := fsAll.filterMap fun (f : PE) ↦
      ((f.a278Sign gs).orElse fun _ ↦ frame.bind fun (F : Fr278) ↦ a278SignPure F ev f).map
        fun (b : Bool) ↦ (f, b)
    let unk := fsAll.filter fun (f : PE) ↦ !known.any fun (fb : PE × Bool) ↦ fb.1 == f
    let mk (σu : PE → Bool) : Option String :=
      let σ (f : PE) : Bool :=
        match known.find? (fun (fb : PE × Bool) ↦ fb.1 == f) with
        | some fb => fb.2
        | none => σu f
      let p' := a278ReplaceAll p ((need ++ also).map fun (r : Ex278) ↦ (r.R, r.read σ))
      let s' := p'.str
      match parse s' with
      | .ok _ => some s'
      | .error _ => none
    let rdTxt (σu : PE → Bool) : String :=
      let σ (f : PE) : Bool :=
        match known.find? (fun (fb : PE × Bool) ↦ fb.1 == f) with
        | some fb => fb.2
        | none => σu f
      "; ".intercalate (need.map fun (r : Ex278) ↦ r.R.str ++ " = " ++ (r.read σ).str)
    let knTxt : String :=
      if known.isEmpty then ""
      else " (signs by the rules of a278 — exp > 0, exp(w) >= w + 1, log(v) <= v - 1, " ++
        "|sin|, |cos| <= 1, |atan| < 8/5, even powers, RealSign.posCert_spec for rational " ++
        "functions of x, or of one exponential or logarithm on the domain of the radicals " ++
        "in it — applied by unverified code: " ++
        ", ".intercalate (known.map fun (fb : PE × Bool) ↦
          fb.1.str ++ (if fb.2 then " >= 0" else " <= 0")) ++ ")"
    if unk.isEmpty then
      match mk (fun _ ↦ true) with
      | some s' =>
        if (match parse s' with
            | .ok q => peGuard p q
            | .error _ => false) then
          .rewrite s' ("read as " ++ s' ++ ": the factors typed as powers are taken out of " ++
            "the radicals of even index, " ++ rdTxt (fun _ ↦ true) ++ knTxt ++
            "; the read expression has the values of the input at sample points (a sanity " ++
            "guard); the answer below is the answer for the read expression")
        else
          .refuse ["unsupported: the reading " ++ rdTxt (fun _ ↦ true) ++ " of the radicals " ++
            "could not be compared with the input at sample points (no sample point where " ++
            "both have a value, or different values)"]
      | none =>
        .refuse ["unsupported: the reading " ++ rdTxt (fun _ ↦ true) ++ " of the radicals " ++
          "of the input could not be written back as an input of the tool"]
    else if unk.length > 2 || !(radAmb p).isEmpty then
      .refuse ["unsupported: the radicals of the input are read up to the signs of " ++
        ", ".intercalate (unk.map PE.str) ++
        (if !(radAmb p).isEmpty then " and of the factors of its rational radicals" else "") ++
        ": more sign conditions than the tool answers branch by branch"]
    else
      let pats : List (List Bool) :=
        if unk.length == 1 then [[true], [false]]
        else [[true, true], [true, false], [false, true], [false, false]]
      let brs := pats.filterMap fun (bs : List Bool) ↦
        let σu (f : PE) : Bool :=
          match (unk.zip bs).find? (fun (fb : PE × Bool) ↦ fb.1 == f) with
          | some fb => fb.2
          | none => true
        let cond := " and ".intercalate ((unk.zip bs).map fun (fb : PE × Bool) ↦
          fb.1.str ++ (if fb.2 then " > 0" else " < 0"))
        (mk σu).map fun (s' : String) ↦ (cond, s')
      if brs.length != pats.length then
        .refuse ["unsupported: the radicals of the input are read up to the signs of " ++
          ", ".intercalate (unk.map PE.str) ++ ", and a branch of the reading could not be " ++
          "written back as an input of the tool"]
      else
        .split ("the radicals of even index are read with the factors typed as powers taken " ++
          "out, " ++ rdTxt (fun _ ↦ true) ++ " where " ++
          " and ".intercalate (unk.map fun (f : PE) ↦ f.str ++ " > 0") ++
          " (the other signs on the other branches)" ++ knTxt ++
          ": the input is answered on each branch, as the input with the radical replaced " ++
          "by its value there") brs

/-- (a282) `1 − cos(v)²` written `sin(v)²` and `1 − sin(v)²` written `cos(v)²`, everywhere in a
tree (the shapes `1 + −(f·f)` of the parser: `1 - cos(v)^2`, and the radicand of `asin`, `acos`
of a sine or cosine). -/
def PE.a282Pyth : PE → PE
  | .x => .x
  | .num q => .num q
  | .add a b =>
    let dflt : PE := .add a.a282Pyth b.a282Pyth
    match a, b with
    | .num q, .neg (.mul f g) =>
      if q = 1 && f == g then
        match f with
        | .cos v => .mul (.sin v.a282Pyth) (.sin v.a282Pyth)
        | .sin v => .mul (.cos v.a282Pyth) (.cos v.a282Pyth)
        | _ => dflt
      else dflt
    | _, _ => dflt
  | .mul a b => .mul a.a282Pyth b.a282Pyth
  | .neg a => .neg a.a282Pyth
  | .inv a => .inv a.a282Pyth
  | .exp a => .exp a.a282Pyth
  | .log a => .log a.a282Pyth
  | .root n a => .root n a.a282Pyth
  | .sin a => .sin a.a282Pyth
  | .cos a => .cos a.a282Pyth
  | .atan a => .atan a.a282Pyth

/-- (a282) `PE.a282Pyth` under the radicals of even index only. -/
def PE.a282TrigSq : PE → PE
  | .x => .x
  | .num q => .num q
  | .add a b => .add a.a282TrigSq b.a282TrigSq
  | .mul a b => .mul a.a282TrigSq b.a282TrigSq
  | .neg a => .neg a.a282TrigSq
  | .inv a => .inv a.a282TrigSq
  | .exp a => .exp a.a282TrigSq
  | .log a => .log a.a282TrigSq
  | .root n a => if n % 2 == 0 then .root n a.a282Pyth else .root n a.a282TrigSq
  | .sin a => .sin a.a282TrigSq
  | .cos a => .cos a.a282TrigSq
  | .atan a => .atan a.a282TrigSq

/-- (a282) **The Pythagorean identity under the radicals of even index**, before the gate:
`sqrt(1 - cos(v)^2)` is `sqrt(sin(v)^2) = |sin(v)|`, which the gate then reads on the two
branches `sin(v) > 0`, `sin(v) < 0` as it does for a square typed as such (it refused these
inputs: "radicals not found independent: the radicand may be a square"; the three vectors
of `tests/regressed.txt` with `sqrt(1 - cos(x+1)^2)`, `sqrt(1 - sin(x+1)^2)` and
`asin(sin(x+1))`, whose labels were those of the reading `sqrt(1 - sin^2) = cos`, right on the
intervals where the cosine is positive only). The identity `sin² + cos² = 1` holds at every
real (and complex) point (`Real.sin_sq_add_cos_sq`); it is applied to the parsed tree by this
function, which no theorem covers: the read input is printed and parsed back, and the tree
read must be the tree computed or have the values of the input at the sample points
(`peGuard`; the printer and the parser group products differently); `none` otherwise, and for
an input without such a radicand or with `where`. -/
def a282TrigSqPre (s : String) : Option (String × String) :=
  if (s.splitOn " where ").length != 1 then none
  else
    match parse s with
    | .error _ => none
    | .ok p =>
      let q := p.a282TrigSq
      if q == p then none
      else
        let s' := q.str
        match parse s' with
        | .ok q' =>
          if q' == q || peGuard p q' then
            some (s', "read as " ++ s' ++ ": under the radicals of even index 1 - cos(v)^2 " ++
              "is written sin(v)^2 and 1 - sin(v)^2 is written cos(v)^2 (the identity " ++
              "sin^2 + cos^2 = 1 of the real functions, Real.sin_sq_add_cos_sq, applied to " ++
              "the parsed tree by unverified code; the radical of the square is then read as " ++
              "an absolute value by the gate of a278, on each sign branch; the text printed " ++
              "here, parsed back, is the tree computed or has the values of the input at " ++
              "sample points); the answer below is the answer for the read expression")
          else none
        | .error _ => none

/-- (a282) **An input that has a value on one sign branch of its radical only** (the
over-refusals of a272's interval gate: `1/(sqrt(x^2) + x)`, `exp(x^2)/(sqrt(x^2) + x)`,
`exp(x^2)/(sqrt((x-100)^2) - x + 100)`: the denominator is identically zero for one value of
the radical, and the interval gate, which tests every determination, refused the input). When
exactly one radical of the input is read on a branch by certificate (`radSignBoth`: the input
with the radical replaced by its value where `c > 0`, and where `c < 0`), the typed input is
not refused by the proved tests (`a260Why`), one of the two inputs is refused by the PROVED
test (`a260Why`: a division by, or the logarithm of, an expression that is identically zero,
`Uni.Deg.invZero_spec`, `logZero_no_model`), and the other passes both the proved tests and
the interval gate (`a272Why`): the real function of the input exists only on the branch of the
second, where it is that expression. The read input and the note; the verdict of the read
input is then the verdict of the input (its whole real domain is that branch). -/
def a282DeadBranch (s : String) : Option (String × String) := do
  if (s.splitOn " where ").length != 1 then none
  let p ← (parse s).toOption
  if (a260Why p).isSome then none
  let (sP, sN, cp, cn, rd) ← radSignBoth s
  let pP ← (parse sP).toOption
  let pN ← (parse sN).toOption
  let note (sA cA sD cD w : String) : String :=
    "read as " ++ sA ++ " where " ++ cA ++ " (" ++ rd ++ " where " ++ cp ++ ", the opposite " ++
    "where " ++ cn ++ ": the sign by the certificate of a255, RealSign.posCert_spec, applied " ++
    "by unverified code); where " ++ cD ++ " the input is " ++ sD ++ ", which has no value " ++
    "at any point: " ++ w ++ "; the real function of the input is defined only where " ++ cA ++
    ", and the answer below, for the read expression, is the answer for the input"
  match a260Why pP, a260Why pN with
  | none, some w => if (a272Why sP).isNone then some (sP, note sP cp sN cn w) else none
  | some w, none => if (a272Why sN).isNone then some (sN, note sN cn sP cp w) else none
  | _, _ => none

/-- (a278) The gate for an input read from a `where` curve (the integrand with an expression
of `y`): the read input, with a note, or a refusal. A reading that needs two branches is
refused. -/
def a278WhereGate (s1 : String) : Except (List String) (String × List String) :=
  match a278Gate s1 with
  | .pass => .ok (s1, [])
  | .rewrite s' note => .ok (s', [note])
  | .refuse ls => .error ls
  | .split note _ =>
    .error ["unsupported: after the reading of the curve, " ++ note ++
      " — the roots of the curve and the branches of the radicals together are not answered"]

/-- (a278) Does the integrand of `<integrand> where <curve>` have a radical of even index of an
expression that contains `y`? -/
def a278YRad (s : String) : Bool :=
  match s.splitOn " where " with
  | [es, _] =>
    match parseXY es with
    | .ok pe => pe.radicands.any fun (na : ℕ × PE) ↦ na.1 != 0 && na.1 % 2 == 0 && na.2.hasY
    | .error _ => false
  | _ => false

/-- (a278) **A reading of a `where` curve in `u = y` whose integrand has a radical of an
expression of `y`** (`sqrt(y^2 + 1)`): the read input may be answered only when every radical
of even index of the read input has a radicand rational in `u` and is read as itself
(`Rd255.plainExact`: no factor is taken out, no index is reduced). Then the two values of the
radical are exchanged by a conjugation whatever the root `y`; a radical read `sqrt(u^2) = ±u`
has a sign that depends on the root (review a264, B: `sqrt(y^2)` was answered on `u > 0` under
a note that said "for every root y"). -/
def a278UOk (s1 : String) : Bool :=
  match parse s1 with
  | .ok p =>
    let ev := p.radicands.filter fun (na : ℕ × PE) ↦ na.1 % 2 == 0
    let gs := realDom255 p
    ev.all fun (na : ℕ × PE) ↦
      match rd255 gs na.1 na.2 with
      | some r => r.direct && r.plainExact
      | none => false
  | .error _ => false

/-- The parity of an expression in the node `R`: `some true` when `R ↦ -R` changes its sign,
`some false` when it does not change it, `none` otherwise (by the structure of the
expression: opposites, inverses, products, sums of terms of one parity; any other node must
have an argument that does not change). -/
def PE.a278Par (R : PE) (e : PE) : Option Bool :=
  if e == R then some true
  else
    match e with
    | .x | .num _ => some false
    | .neg a | .inv a => PE.a278Par R a
    | .mul a b => do
      let pa ← PE.a278Par R a
      let pb ← PE.a278Par R b
      pure (pa != pb)
    | .add a b => do
      let pa ← PE.a278Par R a
      let pb ← PE.a278Par R b
      if pa == pb then pure pa else none
    | .exp a | .log a | .sin a | .cos a | .atan a | .root _ a =>
      if PE.a278Par R a == some false then some false else none

/-- (a278) **The other branch of a radical is the opposite of the input**: the input has one
radical read on a branch (`radSignBranch`), its other value is `-R`, and the input is odd in
`R` by its structure (`PE.a278Par`): the input with `-R` is the opposite of the input with
`R`, term by term, so the decision is the same and an antiderivative is the opposite. The
branch is then not run (`x**(7/3)/(1 + 3/x)**(1/6)`: its branch ran to the clock). -/
def a278OddBranch (s : String) : Bool :=
  match parse s with
  | .ok p =>
    let p := p.mergedRoots.1
    match radAmb p with
    | [r] => r.alt == some (.neg r.R) && PE.a278Par r.R p == some true
    | _ => false
  | .error _ => false

/-- (a278) The first verdict of a list of answer lines. -/
def a278Verdict (ls : List String) : Option Bool :=
  (ls.find? fun (l : String) ↦ l.startsWith "elementary" || l.startsWith "not elementary").map
    fun (l : String) ↦ l.startsWith "elementary"

/-- (a278) **The answers of the branches combined**: `brs` the conditions with the answer lines
of each branch. The same verdict on every branch: the first answer under the note, then the
others, indented; otherwise "unsupported as one question" and every answer, indented (no
verdict for the input). -/
def a278Combine (note : String) (brs : List (String × List String)) : List String :=
  let ind (ls : List String) : List String := ls.map fun (l : String) ↦ "    " ++ l
  match brs with
  | [] => ["unsupported: " ++ note]
  | (c₀, l₀) :: rest =>
    let v₀ := a278Verdict l₀
    if v₀.isSome && rest.all (fun (cl : String × List String) ↦ a278Verdict cl.2 == v₀) then
      [s!"read on the branch {c₀}: " ++ note ++ "; the same verdict on every branch (the " ++
        "other answers follow the first)"] ++ l₀ ++
        rest.flatMap fun (cl : String × List String) ↦
          (s!"branch where {cl.1}: the same verdict; its answer:") :: ind cl.2
    else
      ["unsupported as one question: " ++
        (if brs.all (fun (cl : String × List String) ↦ (a278Verdict cl.2).isSome) then
          "the branches of the radicals of the input have different decisions"
         else "the input is not decided on every branch of its radicals") ++
        " (" ++ note ++ "; the answer on each branch follows; no verdict is given for the " ++
        "input)"] ++
        brs.flatMap fun (cl : String × List String) ↦
          (s!"branch where {cl.1}:") :: ind cl.2

/-- (a278) **A verdict that holds on one branch of a radical while another branch is not
answered** (a255's `radSignNote`: several radicals read on a branch; or the other branch
undecided or out of time) is not printed as the verdict of the input: the answer is kept,
indented, under a line that says so. -/
def a278Demote (why : String) (ls : List String) : List String :=
  if (a278Verdict ls).isNone then ls
  else
    ["unsupported as one question: " ++ why ++ " (what was answered follows; no verdict is given " ++
      "for the input)"] ++
      ls.map fun (l : String) ↦ "    " ++ l

end RTB.CLI
