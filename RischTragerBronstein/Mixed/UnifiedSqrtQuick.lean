import RischTragerBronstein.Mixed.UnifiedSqrtLaurent
import RischTragerBronstein.Mixed.UnifiedRootPole

/-!
# A square root over an exponential: the coefficient in lowest terms without a gcd, and the
routes that fail fast as one function

**Lowest terms without a gcd.** The candidates of `sqrtPACands` put the coefficient `e₁` of the
root in lowest terms in the generator `T` (`TW.reduceT`, `TW.polesOf`: Euclid's algorithm in
`ℚ(x)[T]` on rational functions of `x`), which takes 45 s on the single fraction
`(x²θ + θ/t)′`, `θ² = t⁴ − t + x²` (a numerator and a denominator of degree 5 in `t`), and each
of the deciders `uDecideSPPL`, `uDecideSPPD`, `uDecideSPPE` runs it again. `TW.reduceFast`
computes the same data from the fraction as it is: the constant roots of the denominator among
`TW.ptCands` are found by evaluation, a remaining factor (its squarefree part) of degree at
most 2 is solved, and the common powers of `T`, of the radicand and of the linear factors are
divided out exactly; the numerator and the radicand are tested coprime at a rational value of
`x`. Only when a remaining factor that this does not split, or the radicand, is not found
coprime to the numerator does the function fall back on `TW.reduceT` and `TW.polesOf`. `sqrtRedQ`: the node `√aU`, the reduced coefficient and its poles. Untrusted.

**The deciders on a given coefficient.** `runSqrtG F aU e₁ cs e`: `e = e₁′ √a` (`SE.split`),
the given `e₁` checked equal to `e₁′` in the tower (`compsAgree`, a zero test on the compiled
codes), then the front end `F` on `e₁` (`runSqrtG_spec`, for every front end with the theorems
of `frontSqrtPellD`: `FrontOK`). The deciders `runSqrtPD`, `runSqrtPEv`, … hand `e₁′` itself to
the front ends, which refuse a fraction that is not in lowest terms: a square root in a
denominator, `G/((T − 1) √a)`, is split as `G (T − 1) √a/((T − 1)² a)`, and the reference
function was outside its class on `(2x eˣ − x − 2eˣ + 2)/((eˣ − 1) √(x² + 4e²ˣ − 2eˣ))`, which
the tool decides (its route reduces `e₁`).

`uSPPLq`, `uSPPDq`, `uSPPPq`, `uSPPEq`, `uSPPFq` (the front ends with poles), `uKPq`, `uKEq`
(without pole), each correct for every candidate (the shape of `uDecideS_spec`).

**`uDecideSQ`**: the three Manin certificates on the data of `sqrtRedQ`, then the pole-free
decider of the parity of the degree (`uKq`), nothing on a radicand that `sqrtHeavy` finds too
heavy for the squarefree test of the front ends. Each answers by a certificate found by a bounded search over
`ℚ(x)` or by a Risch equation, with no torsion oracle, so the function can be run before every
other route of the tool on an expression with one square root over the powers of one
exponential. **`uDecideSPAQ`**: the chain of `uDecideSPA` on the data of `sqrtRedQ`;
**`uDecideLauFQ`**: `uDecideLauF` with it.

`sqrtPConstCurveD d`: the gate `sqrtPConstCurve` with the least degree as an argument and the
data of `sqrtRedQ`. Nothing is proved about the gate and no decision uses it.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

namespace TW

open Curves.MT.Front.KS

/-- The value of a polynomial of `ℚ(x)[T]` at `T = c` (Horner). -/
def tpEval (P : TP) (c : QF) : QF := P.foldr (fun a acc ↦ QF.add a (QF.mul c acc)) QF.zero

/-- The multiplicity of the root `c` of `P` and the cofactor. -/
def tpMult (c : QF) : ℕ → TP → ℕ × TP
  | 0, P => (0, P)
  | fuel + 1, P =>
    if (tpTrim P).length ≤ 1 then (0, P) else
    if (tpEval P c).isZ then
      let r := tpMult c fuel (tpTrim (tpDivMod P [QF.neg c, QF.ofPoly [1]]).1)
      (r.1 + 1, r.2)
    else (0, P)

/-- Divide `D` by `A` as long as the division is exact. -/
def tpStripA (A : TP) : ℕ → TP → TP
  | 0, D => D
  | fuel + 1, D =>
    if (tpTrim A).length ≤ 1 ∨ (tpTrim D).length < (tpTrim A).length then D else
    let qr := tpDivMod D A
    if (tpTrim qr.2).isEmpty then tpStripA A fuel (tpTrim qr.1) else D

/-- Divide the numerator and the denominator by `F` as long as both divisions are exact. -/
def tpCancel (F : TP) : ℕ → TP × TP → TP × TP
  | 0, nd => nd
  | fuel + 1, nd =>
    if (tpTrim F).length ≤ 1 ∨ (tpTrim nd.1).length < (tpTrim F).length ∨
        (tpTrim nd.2).length < (tpTrim F).length then nd else
    let qn := tpDivMod nd.1 F
    let qd := tpDivMod nd.2 F
    if (tpTrim qn.2).isEmpty && (tpTrim qd.2).isEmpty then
      tpCancel F fuel (tpTrim qn.1, tpTrim qd.1)
    else nd

/-- The value of a polynomial of `ℚ[x]` at `x₀`. -/
def qEval (p : CPoly ℚ) (x0 : ℚ) : ℚ := p.foldr (fun c acc ↦ c + x0 * acc) 0

/-- A polynomial of `ℚ(x)[T]` at `x = x₀` (`none` at a pole of a coefficient or when the degree
drops). -/
def tpAt (x0 : ℚ) (P : TP) : Option (CPoly ℚ) :=
  (P.mapM fun (a : QF) ↦
    if qEval a.den x0 = 0 then none else some (qEval a.num x0 / qEval a.den x0)).bind fun p ↦
      if (CPoly.trim p).length = P.length then some p else none

/-- Are `N` and `A` coprime in `ℚ(x)[T]`? `true` when their values at one of the points `x₀`
are coprime in `ℚ[T]` (a sufficient test). -/
def tpCoprime (N A : TP) : Bool :=
  ([2, 3, 5, -7, 11] : List ℚ).any fun x0 ↦
    match tpAt x0 N, tpAt x0 A with
    | some n, some a => decide ((CPoly.trim (qgcd n a)).length ≤ 1)
    | _, _ => false

/-- A polynomial in `T` as an expression (Horner), as `reduceT` writes it. -/
def tpToE (T : EE) (P : TP) : EE :=
  match (P.map QF.toEE).reverse with
  | [] => EE.cst 0
  | c :: rest => rest.foldl (fun acc c' ↦
      if c' = EE.cst 0 then EE.mul T acc else EE.add c' (EE.mul T acc)) c

/-- **A component in lowest terms and its poles** `T = c_q` outside the zeros of the radicand
`A` (and outside `T = 0` when `T` is an exponential), without a gcd of the numerator and the
denominator: the data of `reduceT T e` and `polesOf T isExp A (reduceT T e)`. Untrusted. -/
def reduceFast (T : EE) (isExp : Bool) (A : TP) (e : EE) : Option (EE × List EE) :=
  match eeToT T e with
  | none => none
  | some nd =>
    let N := tpTrim nd.1
    let D0 := tpTrim nd.2
    let A := tpTrim A
    let slow : Unit → Option (EE × List EE) := fun _ ↦
      (polesOf T isExp A ((reduceT T e).getD e)).map fun cs ↦ ((reduceT T e).getD e, cs)
    if N.isEmpty then some (EE.cst 0, []) else
    if D0.isEmpty then none else
    -- the denominator without its powers of `T` (an exponential) and of the radicand
    let D1 := tpStripA A D0.length (if isExp then D0.dropWhile QF.isZ else D0)
    -- its constant roots among the candidates, in their order
    let st : TP × List QF := ptCands.eraseDups.foldl (fun (st : TP × List QF) (c : ℚ) ↦
      let m := tpMult (QF.ofPoly [c]) st.1.length st.1
      if m.1 = 0 then st else (m.2, st.2 ++ [QF.ofPoly [c]])) (D1, [])
    -- the remaining factor: its squarefree part when its degree is at least 3 (a gcd of a
    -- factor of the denominator with its derivative, not with the numerator)
    let L0 := tpTrim st.1
    let L := if L0.length ≤ 3 then L0 else tpTrim (tpDivMod L0 (tpGcd L0 (tpDeriv L0))).1
    let roots : Option (List QF) :=
      match L with
      | [] | [_] => some st.2
      | [s0, s1] => some (st.2 ++ [QF.mul s0.neg s1.inv])
      | [s0, s1, s2] =>
        (qfSqrt? (QF.sub (QF.mul s1 s1) (QF.mul (QF.ofPoly [4]) (QF.mul s0 s2)))).map fun r ↦
          let i2 := (QF.mul (QF.ofPoly [2]) s2).inv
          let r1 := QF.mul (QF.add s1.neg r) i2
          let r2 := QF.mul (QF.sub s1.neg r) i2
          if r1 = r2 then st.2 ++ [r1] else st.2 ++ [r1, r2]
      | _ => none
    match roots with
    | none =>
      -- a factor of the denominator without its roots in `ℚ(x)`: when it is coprime to the
      -- numerator it stays in the reduced denominator, and `polesOf` gives no answer either
      if tpCoprime N L then none else slow ()
    | some rs =>
      let nd1 := tpCancel [QF.zero, QF.ofPoly [1]] N.length (N, D0)
      let nd2 := tpCancel A N.length nd1
      let nd3 := rs.foldl (fun (nd : TP × TP) (c : QF) ↦
        tpCancel [QF.neg c, QF.ofPoly [1]] N.length nd) nd2
      -- a power of the radicand left in the denominator: the numerator coprime to it
      if 1 < A.length && (tpTrim (tpDivMod nd3.2 A).2).isEmpty && !tpCoprime nd3.1 A then
        slow ()
      else
        let poles := rs.filter fun c ↦
          (tpEval nd3.2 c).isZ && !(tpEval A c).isZ && !(isExp && c.isZ)
        let lc := (tget nd3.2 (nd3.2.length - 1)).inv
        let n := tpToE T (tpScale lc nd3.1)
        let d := tpToE T (tpScale lc nd3.2)
        some (if d = EE.cst 1 then n else EE.mul n (EE.inv d), poles.map QF.toEE)

/-- The size of a rational function: the bits of its coefficients. -/
def qfSize (a : QF) : ℕ :=
  (a.num.map fun (q : ℚ) ↦ q.num.natAbs.log2 + q.den.log2 + 1).sum +
    (a.den.map fun (q : ℚ) ↦ q.num.natAbs.log2 + q.den.log2 + 1).sum

/-- The remainder sequence of `a`, `b` in `ℚ(x)[T]` stays small: the sum over its steps of the
largest coefficient size is at most `cap` (the sequence is abandoned beyond). -/
def prsLight (cap : ℕ) : ℕ → ℕ → TP → TP → Bool
  | 0, _, _, _ => true
  | fuel + 1, acc, a, b =>
    if (tpTrim b).isEmpty then true else
    if cap < acc + ((tpTrim b).map qfSize).foldl max 0 then false else
    prsLight cap fuel (acc + ((tpTrim b).map qfSize).foldl max 0) (tpTrim b)
      (tpDivMod a (tpTrim b)).2

end TW

/-- **A gate for the tool** (nothing is proved about it, and no decision uses it): the radicand
of the one square root of `e` is a polynomial in the one exponential or logarithm `T` whose
remainder sequence with its derivative in `T` has small coefficients (`TW.prsLight`, the sum of
the sizes at most `cap`). The front ends check that the radicand is squarefree by this
sequence on the codes, which takes from a second to more than a minute on a radicand of degree
`7` with three coefficients depending on `x` (`e⁷ˣ − x e⁵ˣ + (x − 1) eˣ + x²`: the sizes are
`5, 11, 12, 12, 53, 729, 2279`; `e⁴ˣ − eˣ + x²`: `4, 5, 20`). -/
def sqrtPrs (cap : ℕ) (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    match toEEt aU with
    | some ae =>
      match ae.nodesOf with
      | [] => true
      | [T] =>
        match eeToT T ae with
        | some (An, Ad) =>
          decide ((tpTrim Ad).length ≤ 1) && TW.prsLight cap An.length 0 An (tpDeriv An)
        | none => false
      | _ => false
    | none => false
  | _ => false

/-- The radicand is light: the front ends are run first (`sqrtPrs 1000`). -/
def sqrtLight (e : UE) : Bool := sqrtPrs 1000 e

/-- **A gate for the tool** (nothing is proved about it, and no decision uses it): one square
root over one exponential or logarithm whose radicand is a polynomial in it with a remainder
sequence beyond the sizes `2500`: the squarefree test of the front ends does not end in a
reasonable time (`e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1`: the sizes are
`5, 8, 29, 63, 279, 2136, 5437`, no answer of any front end after minutes), and the tool does
not run them. -/
def sqrtHeavy (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    match toEEt aU with
    | some ae =>
      match ae.nodesOf with
      | [T] =>
        match eeToT T ae with
        | some (An, Ad) =>
          decide ((tpTrim Ad).length ≤ 1) && !TW.prsLight 2500 An.length 0 An (tpDeriv An)
        | none => false
      | _ => false
    | none => false
  | _ => false

/-- The parity of the degree of the radicand in the one exponential or logarithm (`true`: odd),
for the choice between the pole-free deciders (each runs the squarefree test of the radicand
before it looks at the degree). Untrusted. -/
def sqrtOdd (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    match toEEt aU with
    | some ae =>
      match ae.nodesOf with
      | [T] =>
        match eeToT T ae with
        | some (An, Ad) =>
          if (tpTrim Ad).length ≤ 1 ∧ 2 ≤ (tpTrim An).length then
            some (decide ((tpTrim An).length % 2 = 0))
          else none
        | none => none
      | _ => none
    | none => none
  | _ => none

/-- **The node `√aU`, the coefficient of the root in lowest terms and its poles** over the one
exponential or logarithm `T`: the data of the first candidate of `sqrtPACands`, by
`TW.reduceFast`. Untrusted: `runSqrtG` checks the coefficient, the front ends the poles. -/
def sqrtRedQ (e : UE) : Option (UE × EE × List EE) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    if (e.nodes.any UE.isExpLog) = false then none else
    match toEEt aU, toSEr (.root 2 aU) e, toEEr (.root 2 aU) e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [T] =>
        let isExp := match T with
          | .exp _ => true
          | _ => false
        match eeToT T ae with
        | some (An, Ad) =>
          -- (a radicand that is not a polynomial in `T` is refused by every front end)
          if 1 < (tpTrim Ad).length then none else
          let e01 := se.split ae
          if e01.1 ≠ EE.cst 0 then none else
          (TW.reduceFast T isExp An e01.2).map fun r ↦ (aU, r.1, r.2)
        | none => none
      | _ => none
    | _, _, _ => none
  | _ => none

/-- **A front end on a given coefficient**: `e = e₁′ √a` (`SE.split`, `e₀ = 0` checked), the
given `e₁` equal to `e₁′` in the tower of `spE a e₁ cs` (`compsAgree`), then `F a e₁ cs`. -/
def runSqrtG (F : EE → EE → List EE → Option Bool) (aU : UE) (e1 : EE) (cs : List EE)
    (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae e1 cs) = true ∧
        compsAgree (lineC [0, -1]) (spE ae e1 cs) 1 [(s.split ae).2] [e1] = true then
      F ae e1 cs
    else none

/-- The pole-free front end of odd degree as a front end with a list of poles. -/
def fKP (a e1 : EE) : List EE → Option Bool
  | [] => frontSqrtKP [0, -1] a e1
  | _ :: _ => none

/-- The pole-free front end of even degree as a front end with a list of poles. -/
def fKE (a e1 : EE) : List EE → Option Bool
  | [] => frontSqrtKE [0, -1] a e1
  | _ :: _ => none

/-- With poles: the given data, else nothing. -/
def withPoles (c : Option (UE × EE × List EE)) (f : UE → EE → List EE → Option Bool) :
    Option Bool :=
  c.bind fun c ↦ if c.2.2.isEmpty then none else f c.1 c.2.1 c.2.2

/-- The certificate of a combination of the poles, on given data. -/
def uSPPLq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  withPoles c fun aU e1 cs ↦ runSqrtG (frontSqrtPellL [0, -1]) aU e1 cs e

/-- The cubic solver and the algebraic certificate at the bounds `1, 2, 3`, on given data. -/
def uSPPPq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  withPoles c fun aU e1 cs ↦ [1, 2, 3].findSome? fun N ↦
    runSqrtG (fun a e1 cs ↦ frontSqrtPPell [0, -1] a e1 cs N) aU e1 cs e

/-- The certificate with `diff` steps, on given data. -/
def uSPPD1q (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  withPoles c fun aU e1 cs ↦ runSqrtG (frontSqrtPellD [0, -1]) aU e1 cs e

/-- `uDecideSPPD` on given data. -/
def uSPPDq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  (uSPPD1q c e).orElse fun _ ↦ uSPPPq c e

/-- `uDecideSPPE` on given data. -/
def uSPPEq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  withPoles c fun aU e1 cs ↦ runSqrtG (frontSqrtPellE [0, -1]) aU e1 cs e

/-- `uDecideSPPF` (the three Manin certificates, no torsion oracle) on given data. -/
def uSPPFq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  ((uSPPLq c e).orElse fun _ ↦ uSPPD1q c e).orElse fun _ ↦ uSPPEq c e

/-- The pole-free decider of odd degree on the given coefficient (no pole in the data). -/
def uKPq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  c.bind fun c ↦ if c.2.2.isEmpty then runSqrtG fKP c.1 c.2.1 [] e else none

/-- The pole-free decider of even degree on the given coefficient (no pole in the data). -/
def uKEq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  c.bind fun c ↦ if c.2.2.isEmpty then runSqrtG fKE c.1 c.2.1 [] e else none

/-- The pole-free deciders. When `sqrtOdd` reads the parity of the degree of the radicand: the
one decider of that parity, on the reduced coefficient when there is one (each decider runs the
squarefree test of the radicand first, 10 s on `(e⁴ˣ + eˣ + 1)² + x`), else on the expression as
it is. Otherwise all four. -/
def uKq (c : Option (UE × EE × List EE)) (e : UE) : Option Bool :=
  match sqrtOdd e with
  | some true => if c.isSome then uKPq c e else uDecideKP e
  | some false => if c.isSome then uKEq c e else uDecideKE e
  | none =>
    (((uKPq c e).orElse fun _ ↦ uKEq c e).orElse fun _ ↦ uDecideKP e).orElse fun _ ↦
      uDecideKE e

/-- **The routes that fail fast** for one square root over one exponential or logarithm: the
Manin certificates on the data of `sqrtRedQ`, the pole-free deciders of odd and of even
degree. -/
def uDecideSQ (e : UE) : Option Bool :=
  if sqrtHeavy e then none else
  (uSPPFq (sqrtRedQ e) e).orElse fun _ ↦ uKq (sqrtRedQ e) e

/-- **The chain of `uDecideSPA` on the data of `sqrtRedQ`.** -/
def uDecideSPAQ (e : UE) : Option Bool :=
  if sqrtHeavy e then none else
  (((uSPPLq (sqrtRedQ e) e).orElse fun _ ↦ uSPPDq (sqrtRedQ e) e).orElse fun _ ↦
    uSPPEq (sqrtRedQ e) e).orElse fun _ ↦ uKq (sqrtRedQ e) e

/-! (a238) Each front end of `uDecideSPAQ` runs behind `runSqrtG`, whose conditions (`towerOK`,
`compsAgree`: the given coefficient compiled in the tower and compared) do not depend on the
front end: they were computed again for each of the six front ends tried (three of 1.5 s each
under `uDecideHP2` on `√(e³ˣ − eˣ + x²)/((eˣ − 2)⁵(eˣ + 1))`). `sqrtGate` is these conditions;
`uDecideSPAQF` computes `sqrtRedQ` and the gate once. -/

/-- The conditions of `runSqrtG` (the radicand as an `EE` when they hold). -/
def sqrtGate (aU : UE) (e1 : EE) (cs : List EE) (e : UE) : Option EE :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae e1 cs) = true ∧
        compsAgree (lineC [0, -1]) (spE ae e1 cs) 1 [(s.split ae).2] [e1] = true then
      some ae
    else none

lemma runSqrtG_eq_gate (F : EE → EE → List EE → Option Bool) (aU : UE) (e1 : EE) (cs : List EE)
    (e : UE) : runSqrtG F aU e1 cs e = (sqrtGate aU e1 cs e).bind fun ae ↦ F ae e1 cs := by
  unfold runSqrtG sqrtGate
  rcases toEEt aU with _ | ae
  · rfl
  rcases toSEr (.root 2 aU) e with _ | s
  · rfl
  simp only [Option.bind_some]
  split_ifs <;> rfl

/-- **`uDecideSPAQ` with `sqrtRedQ` and the conditions of `runSqrtG` computed once.** -/
def uDecideSPAQF (e : UE) : Option Bool :=
  if sqrtHeavy e then none else
  let c := sqrtRedQ e
  match c with
  | none => uKq c e
  | some d =>
    if d.2.2.isEmpty then uKq c e else
    match sqrtGate d.1 d.2.1 d.2.2 e with
    | none => uKq c e
    | some ae =>
      (((frontSqrtPellL [0, -1] ae d.2.1 d.2.2).orElse fun _ ↦
        (frontSqrtPellD [0, -1] ae d.2.1 d.2.2).orElse fun _ ↦
          [1, 2, 3].findSome? fun N ↦ frontSqrtPPell [0, -1] ae d.2.1 d.2.2 N).orElse fun _ ↦
        frontSqrtPellE [0, -1] ae d.2.1 d.2.2).orElse fun _ ↦ uKq c e

theorem uDecideSPAQF_eq (e : UE) : uDecideSPAQF e = uDecideSPAQ e := by
  unfold uDecideSPAQF uDecideSPAQ
  split_ifs with hH
  · rfl
  simp only [uSPPLq, uSPPDq, uSPPD1q, uSPPPq, uSPPEq, withPoles, runSqrtG_eq_gate]
  rcases sqrtRedQ e with _ | d
  · rfl
  simp only [Option.bind_some]
  by_cases hE : d.2.2.isEmpty = true
  · simp [hE]
  simp only [hE, if_false, Bool.false_eq_true]
  rcases sqrtGate d.1 d.2.1 d.2.2 e with _ | ae
  · simp
  · simp

@[csimp] theorem uDecideSPAQ_eq_F : @uDecideSPAQ = @uDecideSPAQF := by
  funext e
  exact (uDecideSPAQF_eq e).symm

/-- **`uDecideLauF` with `uDecideSPAQ`.** -/
def uDecideLauFQ (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b (.cst 0) a e).bind fun p ↦ uDecideSPAQ p.2
  | _ => none

/-- The radicand of the one square root of `e` is a polynomial of degree at least `d` in the one
exponential or logarithm, with rational coefficients (a syntactic test, before the front end
is run by `sqrtPConstCurveD`: its squarefree test takes seconds on some radicands). -/
def sqrtConstRad (d : ℕ) (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    match toEEt aU with
    | some ae =>
      match ae.nodesOf with
      | [T] =>
        match eeToT T ae with
        | some (An, Ad) =>
          decide ((tpTrim Ad).length ≤ 1) && decide (d + 1 ≤ (tpTrim An).length) &&
            An.all fun (c : QF) ↦ decide (c.num.length ≤ 1) && decide (c.den = [1])
        | none => false
      | _ => false
    | none => false
  | _ => false

/-- `sqrtHeavy` after the normalization `lauData` of a Laurent radicand (a gate, as
`sqrtHeavy`): the expression that `uDecideLauFQ` hands on is too heavy for the front ends. -/
def lauHeavy (b e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => ((lauData b (.cst 0) a e).map fun p ↦ sqrtHeavy p.2).getD false
  | _ => false

/-- **A gate for the tool** (nothing is proved about it, and no decision uses it): with the
data of `sqrtRedQ` and at least one pole, the solver below an exponential is reached with a
radicand of degree at least `d` whose coefficients are constants. -/
def sqrtPConstCurveD (d : ℕ) (e : UE) : Bool :=
  sqrtConstRad d e &&
  ((sqrtRedQ e).bind fun c ↦ if c.2.2.isEmpty then none else (toEEt c.1).bind fun ae ↦
      frontSqrtPEWith [[0, -1], [1]]
        (fun K _ m _ A _ _ _ _ ↦
          if d ≤ Tower.NestM.degG (MO [[0, -1], [1]] K m) A ∧
              (A.all fun a ↦ (MO [[0, -1], [1]] K m).isZero
                ((MO [[0, -1], [1]] K m).deriv a)) = true
          then some true else none)
        (spE ae c.2.1 c.2.2) ae c.2.1 c.2.2 [] 0 (fun _ ↦ 2)) == some true

universe u

variable (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The theorems of a front end** `F a e₁ cs` for `∫ e₁ √a` in the tower of `spE a e₁ cs`, as
those of `frontSqrtPellD` (`frontSqrtPellD_sound`, `frontSqrtPellD_irr`), over the constants of
`E`. -/
def FrontOK (F : EE → EE → List EE → Option Bool) : Prop :=
  ∀ (a e1 : EE) (cs : List EE) (b : Bool), F a e1 cs = some b →
    ∀ (T : MTower (lineC [0, -1]) (ksOf (lineC [0, -1]) (spE a e1 cs)) (constants E) E),
      T.n = (spE a e1 cs).nodesOf.length → ∀ θ : E,
        θ ^ 2 = evE (lineC [0, -1]) T (spE a e1 cs).nodesOf a →
          ((∀ z : E, z ∈ IntermediateField.adjoin (T.F (spE a e1 cs).nodesOf.length) {θ}) →
            (HasElementaryIntegral (evE (lineC [0, -1]) T (spE a e1 cs).nodesOf e1 * θ) ↔
              b = true)) ∧
          ∀ u v : E, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0

/-- The statement of the correctness theorems, for a value `r` on the expression `e`. -/
def SpQ (e : UE) (r : Option Bool) : Prop :=
  ∀ ans : Bool, r = some ans → (∀ c : Kc, c′ = 0) →
    (∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) →
    ∀ (x : E) (ρ : UE → E), x′ = 1 → Realizes x ρ e → Gen Kc x ρ e →
      (ans = true ↔ HasElementaryIntegral (val x ρ e))

variable {Kc E}

lemma frontOK_D : FrontOK E (frontSqrtPellD [0, -1]) := fun a e1 cs b hb T hn θ hθ ↦
  ⟨fun hgen ↦ frontSqrtPellD_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs b
      hb T hn θ hθ hgen,
    frontSqrtPellD_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs b hb T hn θ hθ⟩

lemma frontOK_E : FrontOK E (frontSqrtPellE [0, -1]) := fun a e1 cs b hb T hn θ hθ ↦
  ⟨fun hgen ↦ frontSqrtPellE_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs b
      hb T hn θ hθ hgen,
    frontSqrtPellE_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs b hb T hn θ hθ⟩

lemma frontOK_L : FrontOK E (frontSqrtPellL [0, -1]) := fun a e1 cs b hb T hn θ hθ ↦
  ⟨fun hgen ↦ frontSqrtPellL_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs b
      hb T hn θ hθ hgen,
    frontSqrtPellL_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs b hb T hn θ hθ⟩

lemma frontOK_P (N : ℕ) : FrontOK E (fun a e1 cs ↦ frontSqrtPPell [0, -1] a e1 cs N) :=
  fun a e1 cs b hb T hn θ hθ ↦
    ⟨fun hgen ↦ frontSqrtPPell_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs N
        b hb T hn θ hθ hgen,
      frontSqrtPPell_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 cs N b hb T hn θ
        hθ⟩

lemma frontOK_KP : FrontOK E fKP := fun a e1 cs b hb T hn θ hθ ↦ by
  cases cs with
  | cons c cs => cases hb
  | nil =>
    exact ⟨fun hgen ↦ frontSqrtKP_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 b
        hb T hn θ hθ hgen,
      frontSqrtKP_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 b hb T hn θ hθ⟩

lemma frontOK_KE : FrontOK E fKE := fun a e1 cs b hb T hn θ hθ ↦ by
  cases cs with
  | cons c cs => cases hb
  | nil =>
    exact ⟨fun hgen ↦ frontSqrtKE_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 b
        hb T hn θ hθ hgen,
      frontSqrtKE_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) a e1 b hb T hn θ hθ⟩

/-- **Every answer of `runSqrtG` is correct**, for every front end with its theorems, every
coefficient and every list of poles. -/
theorem runSqrtG_spec (F : EE → EE → List EE → Option Bool) (hF : FrontOK E F) (aU : UE)
    (e1 : EE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtG F aU e1 cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtG at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok, hag⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  obtain ⟨key, hirr⟩ := hF ae e1 cs ans h T hTn (ρ (.root 2 aU)) hθ
  have hc : certC (lineC [0, -1]) (ksOf (lineC [0, -1]) (spE ae e1 cs))
      (lvOf (lineC [0, -1]) (spE ae e1 cs)) (spE ae e1 cs).nodesOf.length = true := by
    have hok' := hok
    simp only [towerOK, Bool.and_eq_true] at hok'
    exact hok'.1.1.1.1.1.1
  obtain ⟨m, hlen⟩ : ∃ m, (spE ae e1 cs).nodesOf.length = m + 1 := by
    rcases h0' : (spE ae e1 cs).nodesOf.length with _ | m
    · unfold compsAgree at hag
      rw [h0'] at hag
      cases hag
    · exact ⟨m, rfl⟩
  rw [hlen] at hc
  have MS := T.mspecs (lineC_monic [0, -1]) (lineC_deg [0, -1])
    (lvOf (lineC [0, -1]) (spE ae e1 cs)) (m + 1) (by omega) hc
  have hagree := compsAgree_spec (spE ae e1 cs) 1 [(s.split ae).2] [e1] hag T m hlen MS.hyp.tr 0
    (by norm_num)
  simp only [List.getD_cons_zero] at hagree
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  rw [hagree]
  exact (key hgen).symm

lemma SpQ.orElse {e : UE} {r : Option Bool} {s : Unit → Option Bool} (h1 : SpQ Kc E e r)
    (h2 : SpQ Kc E e (s ())) : SpQ Kc E e (r.orElse s) := by
  intro ans h
  cases r with
  | none => exact h2 ans (by simpa using h)
  | some b =>
    obtain rfl : b = ans := by simpa using h
    exact h1 b rfl

lemma spq_G (F : EE → EE → List EE → Option Bool) (hF : FrontOK E F) (aU : UE) (e1 : EE)
    (cs : List EE) (e : UE) : SpQ Kc E e (runSqrtG F aU e1 cs e) :=
  fun ans h hC _ x ρ hx hR hG ↦ runSqrtG_spec F hF aU e1 cs e ans h hC x ρ hx hR hG

lemma spq_withPoles (c : Option (UE × EE × List EE)) (f : UE → EE → List EE → Option Bool)
    (e : UE) (hf : ∀ aU e1 cs, SpQ Kc E e (f aU e1 cs)) : SpQ Kc E e (withPoles c f) := by
  intro ans h
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hc
  exact hf c.1 c.2.1 c.2.2 ans hc

lemma spq_L (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uSPPLq c e) :=
  spq_withPoles c _ e fun aU e1 cs ↦ spq_G _ frontOK_L aU e1 cs e

lemma spq_P (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uSPPPq c e) :=
  spq_withPoles c _ e fun aU e1 cs ans h ↦ by
    obtain ⟨N, -, hN⟩ := List.exists_of_findSome?_eq_some h
    exact spq_G _ (frontOK_P N) aU e1 cs e ans hN

lemma spq_D1 (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uSPPD1q c e) :=
  spq_withPoles c _ e fun aU e1 cs ↦ spq_G _ frontOK_D aU e1 cs e

lemma spq_E (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uSPPEq c e) :=
  spq_withPoles c _ e fun aU e1 cs ↦ spq_G _ frontOK_E aU e1 cs e

lemma spq_F (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uSPPFq c e) :=
  ((spq_L c e).orElse (spq_D1 c e)).orElse (spq_E c e)

lemma spq_KPq (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uKPq c e) := by
  intro ans h
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hc
  exact spq_G _ frontOK_KP c.1 c.2.1 [] e ans hc

lemma spq_KEq (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uKEq c e) := by
  intro ans h
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hc
  exact spq_G _ frontOK_KE c.1 c.2.1 [] e ans hc

lemma spq_KP (e : UE) : SpQ Kc E e (uDecideKP e) :=
  fun ans h hC hconst x ρ hx hR hG ↦ uDecideKP_spec e ans h hC hconst x ρ hx hR hG

lemma spq_KE (e : UE) : SpQ Kc E e (uDecideKE e) :=
  fun ans h hC hconst x ρ hx hR hG ↦ uDecideKE_spec e ans h hC hconst x ρ hx hR hG

lemma spq_K (c : Option (UE × EE × List EE)) (e : UE) : SpQ Kc E e (uKq c e) := by
  unfold uKq
  split
  · split
    · exact spq_KPq c e
    · exact spq_KP e
  · split
    · exact spq_KEq c e
    · exact spq_KE e
  · exact (((spq_KPq c e).orElse (spq_KEq c e)).orElse (spq_KP e)).orElse (spq_KE e)

/-- **`uSPPLq` is correct**, for every candidate (the shape of `uDecideS_spec`). -/
theorem uSPPLq_spec (c : Option (UE × EE × List EE)) (e : UE) (ans : Bool)
    (h : uSPPLq c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  spq_L c e ans h hC hconst x ρ hx hR hG

/-- **`uSPPPq` is correct**, for every candidate. -/
theorem uSPPPq_spec (c : Option (UE × EE × List EE)) (e : UE) (ans : Bool)
    (h : uSPPPq c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  spq_P c e ans h hC hconst x ρ hx hR hG

/-- **`uSPPDq` is correct**, for every candidate. -/
theorem uSPPDq_spec (c : Option (UE × EE × List EE)) (e : UE) (ans : Bool)
    (h : uSPPDq c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  ((spq_D1 c e).orElse (spq_P c e)) ans h hC hconst x ρ hx hR hG

/-- **`uSPPEq` is correct**, for every candidate. -/
theorem uSPPEq_spec (c : Option (UE × EE × List EE)) (e : UE) (ans : Bool)
    (h : uSPPEq c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  spq_E c e ans h hC hconst x ρ hx hR hG

/-- **`uSPPFq` is correct**, for every candidate. -/
theorem uSPPFq_spec (c : Option (UE × EE × List EE)) (e : UE) (ans : Bool)
    (h : uSPPFq c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  spq_F c e ans h hC hconst x ρ hx hR hG

/-- **`uKq` is correct**, for every candidate. -/
theorem uKq_spec (c : Option (UE × EE × List EE)) (e : UE) (ans : Bool)
    (h : uKq c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  spq_K c e ans h hC hconst x ρ hx hR hG

/-- **`uDecideSQ` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSQ_spec (e : UE) (ans : Bool) (h : uDecideSQ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  by
    unfold uDecideSQ at h
    split_ifs at h
    exact ((spq_F (sqrtRedQ e) e).orElse (spq_K (sqrtRedQ e) e)) ans h hC hconst x ρ hx hR hG

/-- **`uDecideSPAQ` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPAQ_spec (e : UE) (ans : Bool) (h : uDecideSPAQ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSPAQ at h
  split_ifs at h
  exact ((((spq_L (sqrtRedQ e) e).orElse ((spq_D1 (sqrtRedQ e) e).orElse
    (spq_P (sqrtRedQ e) e))).orElse (spq_E (sqrtRedQ e) e)).orElse (spq_K (sqrtRedQ e) e))
      ans h hC hconst x ρ hx hR hG

/-- **`uDecideLauFQ` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauFQ_spec (b e : UE) (ans : Bool) (h : uDecideLauFQ b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauFQ at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideSPAQ_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

end Uni
