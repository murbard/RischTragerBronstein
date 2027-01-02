import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.CLI.Named298
import RischTragerBronstein.CLI.Assoc298
import RischTragerBronstein.CLI.TowerK288
import RischTragerBronstein.CLI.KRed212

/-!
# (a298) The verified functions of the sums and of the fresh-radical readings, run on the input

`a298Hook` (`Main.lean`, `answer`, after the other hooks and before the grade line) looks at
the lines of an answer of one of three forms and, when the checks below pass, replaces the line
that only *names* a theorem `UOK D → UOK (F D)` by the statement that the verified function was
evaluated:

* **a sum decided part by part** (`termwiseRef`, `a179SplitText`, `a183SplitText`,
  `a222SplitText`: "integrand = …, a sum of …" with lines "part k: … : elementary"): the decider
  `A298D.chain` — `Uni.ES.exactSplit` nested — of the deciders that the tags of the parts name,
  the summands distributed by masks;
* **the product of the radicals read as one fresh radical** (`a167MonoText`): `Uni.MF.mfRun` of
  the decider named by the tag of the chain;
* **a product of two square roots read as one fresh square root** (`a165FreshText`):
  `Uni.pfRun` of that decider.

In each case the decider is evaluated on `PE.toUE` of the parse of the input as typed, and the
new line is printed only when the value is the verdict printed. Everything read from the text of
the answer (which part a summand belongs to, which decider answered) is a proposal: a wrong
guess gives another value or none, and then the answer is left as it was. What the new line
states is `RTB.CLI.a298_spec` for that decider and that expression. No verdict changes.

The evaluation runs the deciders of the parts a second time; under the time limit it is
abandoned after `RTB_MS298` milliseconds (default 4000) and the answer is left as it was.
`RTB_A298=0` switches the hook off.
-/

namespace RTB.CLI

open Uni

/-- The summands of a sum, in order (the leaves of `Uni.ES.splitM`). -/
def a298Leaves : UE → List UE
  | .add a b => a298Leaves a ++ a298Leaves b
  | t => [t]

/-- The depth of parentheses after each character: the final depth, whether the depth was
never zero before the last character, the number of characters read. -/
def a298Scan (cs : List Char) : Int × Bool × Nat :=
  cs.foldl (fun (st : Int × Bool × Nat) (c : Char) ↦
    let d : Int := if c == '(' then st.1 + 1 else if c == ')' then st.1 - 1 else st.1
    (d, st.2.1 && !(d == 0 && decide (st.2.2 + 1 < cs.length)), st.2.2 + 1))
    ((0 : Int), true, 0)

/-- Is the whole text one pair of parentheses? -/
def a298Outer (cs : List Char) : Bool :=
  cs.head? == some '(' && (a298Scan cs).2.1 && (a298Scan cs).1 == 0

/-- The text cut at the first ` + ` outside parentheses. -/
def a298Cut : Nat → List Char → List Char → Option (List Char × List Char)
  | _, _, [] => none
  | d, acc, c :: r =>
    if d == 0 && c == ' ' && r.take 2 == ['+', ' '] then some (acc.reverse, r.drop 2)
    else
      let d' := if c == '(' then d + 1 else if c == ')' then d - 1 else d
      a298Cut d' (c :: acc) r

/-- The summands of the text of a sum printed by `PE.str` (`(a + (b + c))`), as texts. -/
partial def a298Terms (cs : List Char) : List String :=
  let inner := if a298Outer cs then (cs.drop 1).dropLast else cs
  match a298Cut 0 [] inner with
  | some (l, r) => a298Terms l ++ a298Terms r
  | none => [String.ofList cs]

/-- The parts of a sum answer: the lines `part k: <text>: elementary` / `: not elementary`
with the lines indented under each, and the lines from the first other top-level line on. -/
def a298Parts : List String → List (String × Bool × List String) × List String
  | [] => ([], [])
  | l :: rest =>
    if l.startsWith "part " && (l.endsWith ": elementary" || l.endsWith ": not elementary") then
      let b := !l.endsWith ": not elementary"
      let mid := ((l.splitOn ": ").drop 1).dropLast
      let sub := rest.takeWhile fun (x : String) ↦ x.startsWith "  "
      let after := rest.dropWhile fun (x : String) ↦ x.startsWith "  "
      let r := a298Parts after
      ((": ".intercalate mid, b, sub.map fun (x : String) ↦ String.ofList (x.toList.drop 2)) ::
        r.1, r.2)
    else ([], l :: rest)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_dropWhile_le (fun (x : String) ↦ x.startsWith "  ") rest
  omega

/-- The deciders with the arguments of the mode, for `a298Which`: `q` the expression decided
(the search of `Uni.uDecideS` is the tool's search for it). -/
def a298WhichQ (search cert : Bool) (q : PE) (r : List String) : Option A298D :=
  let radC := if cert then radCert else Uni.radCertL
  a298Which (a298Table (.us (uSearch q)) (.us fun _ _ ↦ none) .orx
    { cheb := .cheb (uSearchU search) radC, mob := .mob (uSearchU search) radC,
      conP := .conP (uSearchU search) radC,
      kmix := .kmix (uSearchU false) (a212RadC cert),
      ptrace := .ptrace (uSearchU false) (a212RadC cert) } ++
    [("the value of uDecideRtX on the parsed expression", .rtx (uSearchU search) radC),
      ("the value of aDecideCF on the parsed expression", .cf (uSearchU search) radC)]) r

/-- **The decider of a sum decided part by part** (a proposal): `p` the parse of the input,
`e` its expression, `parts` the parts of the answer. The summands of `e` are matched with the
summands of the texts of the parts; the parts decided "elementary" are split off one after the
other (`A298D.chain`), the last part (the one decided "not elementary", if any) is decided by
its own decider. -/
def a298SumD (search cert : Bool) (p : PE) (e : UE)
    (parts : List (String × Bool × List String)) : Option A298D := do
  let ts := p.terms
  let lv := a298Leaves e
  if parts.length < 2 || ts.length != lv.length then none
  if !((ts.zip lv).all fun (tl : PE × UE) ↦ tl.1.toUE == some tl.2) then none
  let n := parts.length
  let pts : List (List String) := parts.map fun (pt : String × Bool × List String) ↦
    a298Terms pt.1.toList
  -- the part of each summand: the first part that still has a summand of the same text
  let st := ts.foldl (fun (st : List Nat × List (List String)) (t : PE) ↦
    let s := t.str
    match st.2.zipIdx.find? fun (pk : List String × Nat) ↦ pk.1.contains s with
    | some pk =>
      (st.1 ++ [pk.2], st.2.zipIdx.map fun (li : List String × Nat) ↦
        if li.2 == pk.2 then li.1.erase s else li.1)
    | none => (st.1 ++ [n], st.2)) (([] : List Nat), pts)
  if st.1.any (· == n) || st.2.any (fun (l : List String) ↦ !l.isEmpty) then none
  let asg := st.1
  -- the decider of each part, for the sum of its summands
  let ds ← parts.zipIdx.mapM fun (pk : (String × Bool × List String) × Nat) ↦
    let q := sumPE (((ts.zip asg).filter fun (ta : PE × Nat) ↦ ta.2 == pk.2).map (·.1))
    (a298WhichQ search cert q pk.1.2.2).map fun (d : A298D) ↦ (pk.2, pk.1.2.1, d)
  let ord := (ds.filter fun (x : Nat × Bool × A298D) ↦ x.2.1) ++
    (ds.filter fun (x : Nat × Bool × A298D) ↦ !x.2.1)
  match ord.reverse with
  | [] => none
  | last :: revInit =>
    let st2 := revInit.reverse.foldl
      (fun (st : List (A298D × List Bool) × List Nat) (x : Nat × Bool × A298D) ↦
        (st.1 ++ [(x.2.2, st.2.map (· == x.1))], st.2.filter (· != x.1)))
      (([] : List (A298D × List Bool)), asg)
    pure (A298D.chain st2.1 last.2.2)

/-- The verdict line of a sum answer. -/
def a298V (l : String) : Option Bool :=
  if l == "elementary" then some true else if l == "not elementary" then some false else none

/-- **A sum decided part by part**: the tag of the rule replaced by `a298SumTag` when the
decider of `a298SumD`, evaluated on `e`, gives the verdict printed. -/
def a298PostSum (search cert : Bool) (p : PE) (e : UE) (lines : List String) :
    Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !l0.startsWith ("integrand = " ++ p.str ++ ", a sum of ") then none
    else
      let pr := a298Parts rest
      match pr.2 with
      | v :: tg :: _ =>
        if !tg.startsWith "[certified decision: each part decided by the reference function"
        then none
        else
          match a298V v, a298SumD search cert p e pr.1 with
          | some b, some D =>
            if D.run e == some b then
              some (lines.map fun (l : String) ↦ if l == tg then a298SumTag D.name else l)
            else none
          | _, _ => none
      | _ => none
  | [] => none

/-- **The product of the radicals as one fresh radical** (`a167MonoText`): the note replaced by
`a298Proved` when `Uni.MF.mfRun` of the decider named by the tags, evaluated on `e`, gives the
verdict printed. -/
def a298PostMf (search cert : Bool) (e : UE) (lines : List String) : Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !l0.startsWith "read with the product of the radicals of the input as one radical " then
      none
    else do
      let note ← rest.find? fun (l : String) ↦
        l.startsWith "[the reading is certified: " && a273Has l "Uni.MF.mfRun_spec"
      let b ← a292Verdict rest
      let q := ueToPE (Uni.MF.cl (Uni.MF.mfBase e))
      let d ← a298WhichQ search cert q rest
      let D := d.mf
      if D.run e == some b then
        pure (l0 :: a298Proved D.name :: rest.filter fun (l : String) ↦ l != note)
      else none
  | [] => none

/-- The words of a note that say the decider is assumed correct, taken out once the verified
function has been evaluated (the line `[reading proved: …]` then says which decider it is). -/
def a298Unassume (l : String) : String :=
  l.replace "the decision above, of a correct decider on the read expression, is"
    "the decision above, of the decider named in the line [reading proved] above, is"

/-- **A product of two square roots as one fresh square root** (`a165FreshText`): the same with
`Uni.pfRun`, on the typed tree after `Uni.assoc298` (the route works on `PE.a155Assoc` of the
parse; here the two trees are compared exactly). -/
def a298PostPf (search cert : Bool) (p : PE) (e : UE) (lines : List String) :
    Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !(l0.startsWith "read with the product " && a273Has l0 " as one square root ") then none
    else do
      let note ← rest.find? fun (l : String) ↦
        l.startsWith "[the reading is certified: " && a273Has l "Uni.pfRun_spec"
      let b ← a292Verdict rest
      let e' := Uni.assoc298 e
      if p.a155Assoc.toUE != some e' then none
      let ab ← (Uni.pfCands e').find? fun (ab : UE × UE) ↦
        a165FreshSmall ab.1 ab.2 e' && Uni.pfOK ab.1 ab.2 e'
      let q := ueToPE (Uni.pfBase ab.1 ab.2 e')
      let d ← a298WhichQ search cert q rest
      let D := if e' == e then d.pf ab.1 ab.2 else (d.pf ab.1 ab.2).assoc
      if D.run e == some b then
        pure (l0 :: a298Proved D.name :: rest.filter fun (l : String) ↦ l != note)
      else none
  | [] => none

/-- **A product of two square roots on its real branch** (`a155ProdText`): `Uni.pbRun` of the
decider named by the tags, with the plan of `Uni.pbFind`, evaluated on the typed tree after
`Uni.assoc298`; the line says that the decision holds in the realizations satisfying
`Uni.ProdBranch` (`a298Pb_spec`). -/
def a298PostPb (search cert : Bool) (p : PE) (e : UE) (lines : List String) :
    Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !(l0.startsWith "read with the product " && l0.endsWith " on the real branch") then none
    else do
      let note ← rest.find? fun (l : String) ↦
        l.startsWith "[read " && a273Has l "(pbRun_spec)"
      let b ← a292Verdict rest
      let e' := Uni.assoc298 e
      if p.a155Assoc.toUE != some e' then none
      let pl ← Uni.pbFind e'
      let q := ueToPE (pl.base e')
      let d ← a298WhichQ search cert q rest
      if Uni.pbRun d.run pl e' == some b then
        pure (l0 :: a298HypProved "Uni.pbRun (the plan of Uni.pbFind, checked by PBPlan.ok)"
            "RTB.CLI.a298Pb_spec: Uni.pbRun_spec, and Uni.assoc298_ok for the products made adjacent"
            d.name
            ("the product " ++ (ueToPE pl.P).str ++ " of the values of the two roots is the " ++
              "value of " ++ (ueToPE pl.T).str ++ " (the hypothesis Uni.ProdBranch of the " ++
              "theorem; true of the real principal roots where the radicands are >= 0, " ++
              "Uni.prodBranch_real; what the note below says of it is not part of this line)") ::
          rest.map fun (l : String) ↦ if l == note then a298Unassume l else l)
      else none
  | [] => none

/-- **`exp(−b)` read as `1/exp(b)`** (`a155ExpInvText`): `Uni.expInvRun` of the decider named
by the tags, evaluated on the typed tree; the decision holds in the realizations satisfying
`Uni.ExpInv` (`a298ExpInv_spec`). -/
def a298PostExpInv (search cert : Bool) (e : UE) (lines : List String) : Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !l0.startsWith "read with exp(-(" then none
    else do
      let note ← rest.find? fun (l : String) ↦
        l.startsWith "[read " && a273Has l "(expInvRun_spec, nodeRun_spec)"
      let b ← a292Verdict rest
      let bb ← (a155ExpNegs e).head?
      let q := ueToPE (Uni.UE.repl (.exp (.neg bb)) (.inv (.exp bb)) e)
      let d ← a298WhichQ search cert q rest
      if Uni.expInvRun d.run bb e == some b then
        pure (l0 :: a298HypProved "Uni.expInvRun"
            "RTB.CLI.a298ExpInv_spec: Uni.expInvRun_spec, Uni.nodeRun_spec" d.name
            ("the value of exp(-(" ++ (ueToPE bb).str ++ ")) is the inverse of the value of " ++
              "exp(" ++ (ueToPE bb).str ++ ") (the hypothesis Uni.ExpInv of the theorem; true " ++
              "of the real exponential, Uni.expInv_real; what the note below says of it is " ++
              "not part of this line)") ::
          rest.map fun (l : String) ↦ if l == note then a298Unassume l else l)
      else none
  | [] => none

/-- **The eigenfunction decision after the product of the radicals is read as one fresh
radical** (`a181EigText`): the verdict is the value of `Uni.uDecideEigM` on the expression of
the input; the reading line describes a step inside that function. The line `a298Proved` is
added when `Uni.uDecideEigM`, evaluated on `e`, gives the verdict printed. -/
def a298PostEigM (e : UE) (lines : List String) : Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !(l0.startsWith "read with the product of the radicals of the input as one radical " &&
        l0.endsWith "; Uni.MF.mfRun_spec)") then none
    else do
      let b ← a292Verdict rest
      if !(rest.any fun (l : String) ↦
          l.startsWith "[" && a273Has l "the value of uDecideEigM on the parsed expression") then
        none
      if A298D.eigM.run e == some b then pure (l0 :: a298Proved A298D.eigM.name :: rest)
      else none
  | [] => none

/-- **A curve `(y + s(x))ⁿ = p(x)` read as a radical** (`radCurveParts`, `a212WhereText`,
`a221WhereText`, `a202RadEigText`) whose line says that the decision holds on the curve *when*
the decider is correct: `Uni.radDecideD` of the decider named by the tags, guarded by the
check of the typed equation (`a298Rad`), evaluated on the parts of the input; the line
`a298CurveProved` replaces the condition when the value is the verdict printed. The data of
the curve are computed as `radCurveParts` computes them. -/
def a298PostRad (search cert : Bool) (s : String) (lines : List String) :
    Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !(l0.startsWith "read as y = " && a273Has l0 " (radRead_real: ") then none
    else do
      let (pe, Fq, e) ← whereParts s
      let (n, sh, p) ← (Uni.radFind Fq).filter fun r ↦ !a272RadRed r.1 r.2.2
      let pP := PE.ofPoly p
      let t := CPoly.trim (CPoly.neg sh)
      let tP : Option PE := if t = [] then none else some (PE.ofPoly t)
      let σ : PE := match tP with
        | none => .root n pP
        | some b => .add (.root n pP) b
      let pe' := if pe.hasY then PE.subst .x σ pe
        else .add (PE.subst .x σ pe) (.mul (.num 0) (.root n pP))
      let bU : Option Uni.UE ← match tP with
        | none => some none
        | some b => b.toUE.map some
      let aU ← pP.toUE
      let (Lh, Rh) ← a292Sides s
      let c ← a292Lead Lh Rh
      let b ← a292Verdict rest
      let d ← a298WhichQ search cert pe' rest
      if a298Rad d Fq n aU bU e Lh Rh c == some b then
        pure ((l0.splitOn " (radRead_real: ").headD l0 ::
          a298CurveProved "Uni.radDecideD" ("RTB.CLI.a298Rad_spec: Uni.CT292.radDecide_typed, " ++
            "Uni.radDecideD_spec, Uni.radRead_real") d.name :: rest)
      else none
  | [] => none

/-- **A curve read in the variable `y`** (`swapCurveParts`): the same with `Uni.swapDecideD`
(`a298Swap`). -/
def a298PostSwap (search cert : Bool) (s : String) (lines : List String) :
    Option (List String) :=
  match lines with
  | l0 :: rest =>
    if !(l0.startsWith "read in the variable y (written x below)" &&
        a273Has l0 " (swapRead_real: ") then none
    else do
      let (pe, Fq, e) ← whereParts s
      let (m, c, sh, p) ← (Uni.swapFind Fq).filter fun r ↦ !a272RadRed r.1 r.2.2.2
      let t := CPoly.trim (CPoly.neg sh)
      let dp := CPoly.trim (CPoly.deriv p)
      let dt := CPoly.trim (CPoly.deriv t)
      let pP := PE.ofPoly p
      let tP : Option PE := if t = [] then none else some (PE.ofPoly t)
      let dtP : Option PE := if dt = [] then none else some (PE.ofPoly dt)
      let σ : PE := match tP with
        | none => .root m pP
        | some b => .add (.root m pP) b
      let core : PE :=
        .mul (.num (1 / (m : ℚ))) (.mul (PE.ofPoly dp) (.mul (.root m pP) (.inv pP)))
      let φ : PE := match dtP with
        | none => core
        | some d => .add core d
      let pe' : PE := .mul (PE.subst σ .x pe) φ
      let oU (o : Option PE) : Option (Option Uni.UE) := match o with
        | none => some none
        | some b => b.toUE.map some
      let aU ← pP.toUE
      let a'U ← (PE.ofPoly dp).toUE
      let bU ← oU tP
      let b'U ← oU dtP
      let (Lh, Rh) ← a292Sides s
      let c' ← a292Lead Lh Rh
      let b ← a292Verdict rest
      let d ← a298WhichQ search cert pe' rest
      if a298Swap d Fq m c aU bU a'U b'U e Lh Rh c' == some b then
        pure ((l0.splitOn " (swapRead_real: ").headD l0 ::
          a298CurveProved "Uni.swapDecideD" ("RTB.CLI.a298Swap_spec: " ++
            "Uni.CT292.swapDecide_typed, Uni.swapDecideD_spec, Uni.swapRead_real; the " ++
            "expression is dx/dy times the integrand, for the derivation (dx/dy) d/dx") d.name ::
          rest)
      else none
  | [] => none

/-- Does the answer have one of the three forms? (A test of the first line: nothing is
computed for any other answer.) -/
def a298Wants (lines : List String) : Bool :=
  match lines with
  | l0 :: _ =>
    (l0.startsWith "integrand = " && a273Has l0 ", a sum of ") ||
      l0.startsWith "read with the product " || l0.startsWith "read with exp(-(" ||
      (l0.startsWith "read as y = " && a273Has l0 " (radRead_real: ") ||
      (l0.startsWith "read in the variable y (written x below)" &&
        a273Has l0 " (swapRead_real: ")
  | [] => false

/-- **The lines of the answer with the proved line**, `none` when nothing is proved. -/
def a298Post (search cert : Bool) (s : String) (lines : List String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then
    (a298PostRad search cert s lines).orElse fun _ ↦ a298PostSwap search cert s lines
  else
    match parse s with
    | .error _ => none
    | .ok p =>
      match p.toUE with
      | none => none
      | some e =>
        (((((a298PostSum search cert p e lines).orElse fun _ ↦
          a298PostEigM e lines).orElse fun _ ↦
          a298PostMf search cert e lines).orElse fun _ ↦
          a298PostPf search cert p e lines).orElse fun _ ↦
          a298PostPb search cert p e lines).orElse fun _ ↦ a298PostExpInv search cert e lines

/-- **The hook** (`Main.lean`, `answer`, before the grade line): the lines of the answer, and
`true` when the evaluation was abandoned and still runs in its thread. -/
def a298Hook (limit reference nocert : Bool) (s : String) (lines : List String) :
    IO (List String × Bool) := do
  if (← IO.getEnv "RTB_A298") == some "0" then return (lines, false)
  if !a298Wants lines then return (lines, false)
  let search := !(reference || nocert)
  let cert := !nocert
  let ms := ((← IO.getEnv "RTB_MS298").bind String.toNat?).getD 4000
  let r ← if limit then a288Limit ms (fun _ ↦ a298Post search cert s lines)
    else pure (some (a298Post search cert s lines))
  match r with
  | none => return (lines, true)
  | some none => return (lines, false)
  | some (some ls) => return (ls, false)

end RTB.CLI
