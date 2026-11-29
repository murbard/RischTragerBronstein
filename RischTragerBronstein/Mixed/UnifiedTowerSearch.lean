import RischTragerBronstein.Mixed.UnifiedRadNorm

/-!
# The certificate search for a root over a tower, inside the library

`uDecideS search e` is correct and total on `uClass` for every `search` (`uDecideS_spec`,
`uDecideS_total`): the search only proposes certificates, which `uRun` checks. For a radical
whose radicand involves an exponential or a logarithm (`x √(eˣ + 1)`, `∛(x + eˣ)`,
`√(log x + x)/(log x − 1)`) `uAuto` has no certificate (`uClass` is false): the decisions
`frontSqrtAuto`, `frontSqrtAutoP`, `frontRootAuto`, `frontRootAutoX` take bounds and, with
poles, the poles of the coefficients of the root. The tool proposed them (`uSearch` in
`CLI/Parse.lean`, the part `rootT`). Here that proposal is a function of the library:

* `towerSearch e`: the certificates `sqrtTower`, `rootTower`, `sqrtTowerP`, `rootTowerX` at the
  tool's bounds, with the poles of the components of the root over the one exponential or
  logarithm `T` computed in `ℚ(x)[T]` (`polesOf`, a copy of the tool's code; the runs check the
  data);
* `uDecideTw e = uDecideS (towerSearch e) e`, correct by `uDecideS_spec` (`uDecideTw_spec`) and
  total on `uClass` (`uDecideTw_total`), with no data proposed by code outside the library;
* `radCertL`: the certificate of the normalization of a radical of a rational function
  (`N Dⁿ⁻¹ = r₀ rⁿ`, `rootSplit`), a copy of the tool's `radCert`, which `uDecideRN` checks;
  with it the decisions after Euler's substitution (`uDecideEuler`) and after `u = tan(x/2)`
  (`hDecideX`, `sqDecideX`) need no data from the tool (`√(x + √(x² + 1))`,
  `sin x/√(1 + cos² x)`).

Nothing here is trusted: every function only proposes data to a checked run.
-/

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace TW

open Curves.MT.Front.KS

/-! ### Rational functions of `x` and polynomials over them (untrusted helpers) -/

/-- A rational function: numerator and monic denominator, in lowest terms. -/
structure QF where
  num : CPoly ℚ
  den : CPoly ℚ
  deriving DecidableEq, Inhabited

namespace QF

def mk' (p q : CPoly ℚ) : QF :=
  let p := trim p
  let q := trim q
  if p.isEmpty || q.isEmpty then ⟨[], [1]⟩ else
    let g := qgcd p q
    let p' := qdiv p g
    let q' := qdiv q g
    let c := (lead q')⁻¹
    ⟨CPoly.smul c p', CPoly.smul c q'⟩

def zero : QF := ⟨[], [1]⟩
def ofPoly (p : CPoly ℚ) : QF := mk' p [1]
def isZ (a : QF) : Bool := a.num.isEmpty
def add (a b : QF) : QF :=
  mk' (CPoly.add (CPoly.mul a.num b.den) (CPoly.mul b.num a.den)) (CPoly.mul a.den b.den)
def neg (a : QF) : QF := ⟨CPoly.neg a.num, a.den⟩
def sub (a b : QF) : QF := add a (neg b)
def mul (a b : QF) : QF := mk' (CPoly.mul a.num b.num) (CPoly.mul a.den b.den)
def inv (a : QF) : QF := mk' a.den a.num

end QF

/-- A polynomial as an expression (Horner), as the tool writes it. -/
def eeOfPoly : List ℚ → EE
  | [] => EE.cst 0
  | [c] => EE.cst c
  | c :: p =>
    let t : EE := if p = [1] then EE.x else EE.mul EE.x (eeOfPoly p)
    if c = 0 then t else EE.add (EE.cst c) t

/-- A rational function as an expression. -/
def QF.toEE (a : QF) : EE :=
  if a.den = [1] then eeOfPoly a.num else EE.mul (eeOfPoly a.num) (EE.inv (eeOfPoly a.den))

/-- Polynomials in `T` over `ℚ(x)`. -/
abbrev TP := List QF

def tget (v : TP) (j : ℕ) : QF := v.getD j QF.zero

def tpAdd (a b : TP) : TP :=
  (List.range (max a.length b.length)).map fun i ↦ QF.add (tget a i) (tget b i)

def tpMul (a b : TP) : TP :=
  if a.isEmpty || b.isEmpty then []
  else (List.range (a.length + b.length - 1)).map fun k ↦
    (List.range (k + 1)).foldl (fun acc i ↦ QF.add acc (QF.mul (tget a i) (tget b (k - i))))
      QF.zero

def tpTrim (a : TP) : TP := (a.reverse.dropWhile QF.isZ).reverse

def tpScale (c : QF) (a : TP) : TP := a.map (QF.mul c)

/-- Division with remainder in `ℚ(x)[T]`. -/
def tpDivMod (a b : TP) : TP × TP :=
  let b := tpTrim b
  if b.isEmpty then ([], a) else
  let lb := (tget b (b.length - 1)).inv
  let rec go : ℕ → TP → TP → TP × TP
    | 0, q, r => (q, r)
    | fuel + 1, q, r =>
      let r := tpTrim r
      if r.length < b.length then (q, r)
      else
        let k := r.length - b.length
        let c := QF.mul (tget r (r.length - 1)) lb
        let mono : TP := List.replicate k QF.zero ++ [c]
        go fuel (tpAdd q mono) (tpAdd r (tpScale (QF.ofPoly [-1]) (tpMul mono b)))
  go (a.length + 1) [] a

def tpGcd (a b : TP) : TP :=
  let rec go : ℕ → TP → TP → TP
    | 0, a, _ => a
    | fuel + 1, a, b =>
      let b := tpTrim b
      if b.isEmpty then tpTrim a else go fuel b (tpDivMod a b).2
  go (a.length + b.length + 2) a b

def tpDeriv (a : TP) : TP :=
  (a.zipIdx.drop 1).map fun (ci : QF × ℕ) ↦ QF.mul (QF.ofPoly [(ci.2 : ℚ)]) ci.1

/-- An expression in `x` and the node `T` as a quotient of polynomials in `T` over `ℚ(x)`. -/
def eeToT (T : EE) : EE → Option (TP × TP)
  | .x => some ([QF.ofPoly [0, 1]], [QF.ofPoly [1]])
  | .y => none
  | .cst c => some ([QF.ofPoly [c]], [QF.ofPoly [1]])
  | .add a b => do
    let u ← eeToT T a
    let v ← eeToT T b
    pure (tpAdd (tpMul u.1 v.2) (tpMul v.1 u.2), tpMul u.2 v.2)
  | .mul a b => do
    let u ← eeToT T a
    let v ← eeToT T b
    pure (tpMul u.1 v.1, tpMul u.2 v.2)
  | .neg a => do let u ← eeToT T a; pure (u.1.map QF.neg, u.2)
  | .inv a => do
    let u ← eeToT T a
    if (tpTrim u.1).isEmpty then none else pure (u.2, u.1)
  | .exp a => if EE.exp a = T then some ([QF.zero, QF.ofPoly [1]], [QF.ofPoly [1]]) else none
  | .log a => if EE.log a = T then some ([QF.zero, QF.ofPoly [1]], [QF.ofPoly [1]]) else none

/-- A square root in `ℚ(x)`, if there is one. -/
def qfSqrt? (r : QF) : Option QF :=
  if r.isZ then some QF.zero
  else
    let sn := rootSplit 2 r.num
    let sd := rootSplit 2 r.den
    match sn.1, sd.1 with
    | [c], [e] => (qsqrt? (c / e)).map fun q ↦ QF.mk' (CPoly.smul q sn.2) sd.2
    | _, _ => none

/-- Candidates for a rational root. -/
def ptCands : List ℚ :=
  (List.range 21).flatMap fun n ↦ (List.range 6).flatMap fun d ↦
    [(n : ℚ) / (d + 1), -(n : ℚ) / (d + 1)]

/-- The roots in `ℚ(x)` of a squarefree polynomial in `T` (`none` if some are not found). -/
def tpRoots (S : TP) : Option (List QF) :=
  let rec peel : ℕ → TP → List QF → TP × List QF
    | 0, S, acc => (S, acc)
    | fuel + 1, S, acc =>
      match ptCands.find? fun c ↦
          (S.zipIdx.foldl (fun (a : QF) (ci : QF × ℕ) ↦
            QF.add a (QF.mul ci.1 (QF.ofPoly [c ^ ci.2]))) QF.zero).isZ with
      | some c => peel fuel (tpDivMod S [QF.ofPoly [-c], QF.ofPoly [1]]).1 (acc ++ [QF.ofPoly [c]])
      | none => (S, acc)
  let pr := peel S.length (tpTrim S) []
  match tpTrim pr.1 with
  | [] | [_] => some pr.2
  | [s0, s1] => some (pr.2 ++ [QF.mul s0.neg s1.inv])
  | [s0, s1, s2] =>
    let disc := QF.sub (QF.mul s1 s1) (QF.mul (QF.ofPoly [4]) (QF.mul s0 s2))
    (qfSqrt? disc).map fun r ↦
      let i2 := (QF.mul (QF.ofPoly [2]) s2).inv
      pr.2 ++ [QF.mul (QF.add s1.neg r) i2, QF.mul (QF.sub s1.neg r) i2]
  | _ => none

/-- **The poles `T = c_q`** of a component `e` outside the zeros of the radicand `A` (and outside
`T = 0` when `T` is an exponential), as expressions. -/
def polesOf (T : EE) (isExp : Bool) (A : TP) (e : EE) : Option (List EE) := do
  let nd ← eeToT T e
  let g := tpGcd nd.1 nd.2
  let D := tpTrim (tpDivMod nd.2 g).1
  let strip (F : TP) (D : TP) : TP :=
    (List.range D.length).foldl (fun (D : TP) _ ↦
      let h := tpGcd D F
      if h.length ≤ 1 then D else tpTrim (tpDivMod D h).1) D
  let D := strip A D
  let D := if isExp then strip [QF.zero, QF.ofPoly [1]] D else D
  let S := tpTrim (tpDivMod D (tpGcd D (tpDeriv D))).1
  let rs ← tpRoots S
  pure (rs.map QF.toEE)

/-- A component in lowest terms: `N(T)/D(T)` with coprime numerator and denominator, as an
expression (Horner in `T`). -/
def reduceT (T : EE) (e : EE) : Option EE := do
  let nd ← eeToT T e
  let g := tpGcd nd.1 nd.2
  let N := tpTrim (tpDivMod nd.1 g).1
  let D := tpTrim (tpDivMod nd.2 g).1
  let lc := (tget D (D.length - 1)).inv
  let toE (P : TP) : EE :=
    match (P.map QF.toEE).reverse with
    | [] => EE.cst 0
    | c :: rest => rest.foldl (fun acc c' ↦
        if c' = EE.cst 0 then EE.mul T acc else EE.add c' (EE.mul T acc)) c
  if N.isEmpty then pure (EE.cst 0)
  else
    let n := toE (tpScale lc N)
    let d := toE (tpScale lc D)
    pure (if d = EE.cst 1 then n else EE.mul n (EE.inv d))

/-- The primes of the decisions over a tower (as the tool's). -/
def primesT : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

end TW

open TW

/-- **The certificate search for one root over a tower of exponentials and logarithms**, as a
function of the library: the certificates `sqrtTower`, `rootTower` at the bounds `3`, `6`; then,
with the poles of the components of the root over the one exponential or logarithm `T`,
`sqrtTowerP` (square roots) or `rootTowerX` (indices `3`, `4`, `6`) — the part `rootT` of the
tool's `uSearch`. Every certificate is checked by `uRun`. Nothing is proposed when the
radicand is a polynomial in `x` and the expression is in the class of `uDecide` (the total
certificate `radTower`, which `uDecideS` runs after the search). -/
def towerSearch (e : UE) (τ : Type) (run : UCert → Option τ) : Option τ :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n aU] =>
    if (e.nodes.any UE.isExpLog) = false then none else
    if (polyOf aU).isSome && uClass e then none else
    let plain : Option τ :=
      if n = 2 then
        ([3, 6].findSome? fun (N : ℕ) ↦ run (.sqrtTower aU primesT 30 2 N)).orElse
          fun _ ↦ [3, 6].findSome? fun (N : ℕ) ↦ run (.rootTower n aU N)
      else [3, 6].findSome? fun (N : ℕ) ↦ run (.rootTower n aU N)
    plain.orElse fun _ ↦
      match toEEt aU, toSEr (.root n aU) e, toEEr (.root n aU) e with
      | some ae, some se, some ey =>
        match (EE.add ae ey).nodesOf with
        | [T] =>
          let isExp := match T with
            | .exp _ => true
            | _ => false
          match eeToT T ae with
          | some (An, _) =>
            if n = 2 then
              let e01 := se.split ae
              let e1 := (reduceT T e01.2).getD e01.2
              match polesOf T isExp An e1 with
              | some (c :: cs) =>
                [3, 6].findSome? fun (N : ℕ) ↦ run (.sqrtTowerP aU (c :: cs) primesT 30 2 N)
              | _ => none
            else
              let comps := (se.splitN n ae).map fun (e : EE) ↦ (reduceT T e).getD e
              match (comps.zipIdx.mapM fun (ej : EE × ℕ) ↦
                  if ej.2 = 0 then some [] else polesOf T isExp An ej.1) with
              | some pls =>
                if pls.all List.isEmpty then
                  [2, 3, 5, 8].findSome? fun (N : ℕ) ↦ run (.rootTowerX false n aU [] [] N)
                else
                  let gcands : List (CPoly ℚ) := [[1], [-1], [2], [1 / 2], [3], [1 / 3],
                    [0, 1], [0, -1], [4], [1 / 4]]
                  gcands.findSome? fun (g : CPoly ℚ) ↦
                    let gss := pls.map fun (l : List EE) ↦ l.map fun _ ↦ g
                    [2, 4, 8].findSome? fun (N : ℕ) ↦
                      (if isExp then none
                        else run (.rootTowerX true n aU pls gss N)).orElse fun _ ↦
                        run (.rootTowerX false n aU pls gss N)
              | none => none
          | none => none
        | _ => none
      | _, _, _ => none
  | _ => none

/-- **The decision with the library's search over a tower**: `uDecideS` with `towerSearch`. -/
def uDecideTw (e : UE) : Option Bool := uDecideS (towerSearch e) e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideTw` is correct**: its answer is the decision for the value of `e`, in every
differential field generated over its constants by `x` and the values of the nodes of `e`. -/
theorem uDecideTw_spec (e : UE) (ans : Bool) (h : uDecideTw e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideS_spec (towerSearch e) e ans h hC hconst x ρ hx hR hG

/-- **`uDecideTw` is total on the class of `uDecide`.** -/
theorem uDecideTw_total (e : UE) (h : uClass e = true) : (uDecideTw e).isSome = true :=
  uDecideS_total (towerSearch e) e h

/-- **The certificate of the normalization of a radical of a rational function** (the one node
of `e`): `N Dⁿ⁻¹ = r₀ rⁿ` with `r₀` free of `n`-th powers (`rootSplit`). Checked by
`uDecideRN`. -/
def radCertL (e : UE) : Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE) :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    (UE.ratOf a).bind fun (ND : CPoly ℚ × CPoly ℚ) ↦
      if (trim ND.2).length ≤ 1 then none
      else
        let F := trim (CPoly.mul ND.1 (cpowN ND.2 (n - 1)))
        let sr := KS.rootSplit n F
        some (n, trim sr.1, trim sr.2, trim ND.2, a)
  | _ => none

end Uni
