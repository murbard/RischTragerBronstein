import RischTragerBronstein.CLI.Post298
import RischTragerBronstein.CLI.Grade291
import RischTragerBronstein.Mixed.Eqv301
import RischTragerBronstein.Mixed.LaurentExp2R
import RischTragerBronstein.Mixed.LamTower
import RischTragerBronstein.Mixed.UnifiedConK

/-!
# (a301) A grade-D answer decided again through a checked reading

`a301Hook` (`Main.lean`, `answer`, after `a298Hook`) looks at an answer whose grade is D — the
tool states a reading that no theorem relates to the input, or a numerical comparison — and
tries to reach the same verdict by a chain in which every step is a theorem:

1. the input as typed is the tree `a` (`PE.toUET`, constructor by constructor);
2. a *reading* `b` is proposed: the input itself, or an expression that the answer prints
   (`integrand = …`, `read as …`), parsed back by the parser of the tool;
3. a decider `D` carried with its proof of `Uni.UOK` (`A298D`: the one named by the tags of the
   answer, then a few general ones) is evaluated on `b` and must return the verdict printed;
4. when `b` is not the input: a rational point `t` at which `Uni.E301.chk` passes between the
   input (read through Euler's formulas when it has sines or cosines) and `b`, with hints
   computed here (`a301Hints`), and both pass `Uni.HR.goodW`.

Then `a301Point_spec` (`Uni.E301.read_chk`) says that the verdict is the truth about the germ at
`t` of the function typed; when `b` is the expression of the input as parsed, `a298_spec` says
so in every realization. Everything proposed (the text read back, the hints, which decider) is
unverified; a wrong proposal makes a check fail and the answer is left as it was. The new
answer is the verdict with the tag of that chain; the answer of the tool follows as a display
when it is "elementary" (without its tags: its antiderivative was certified for its own
reading). No verdict changes. When `b` has a logarithm of a constant, the decision for the
function of `b` rests on Schanuel's theorem (`Uni.RM.uok_real`, existing, stated in the tag)
and only the transfer to the function typed is new (`a301Transfer_spec`, three axioms).

The evaluation is abandoned after `RTB_MS301` milliseconds (default 800) and the answer left
as it was. `RTB_A301=0` switches the hook off.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open Uni Uni.RM Uni.GE Uni.HR

/-! ### Proposals of hints (unverified code: every hint is checked by `Uni.E301.basic`) -/

/-- All subterms, outermost first. -/
def a301Subs : UE → List UE
  | .x => [.x]
  | .cst c => [.cst c]
  | .add a b => .add a b :: (a301Subs a ++ a301Subs b)
  | .mul a b => .mul a b :: (a301Subs a ++ a301Subs b)
  | .neg a => .neg a :: a301Subs a
  | .inv a => .inv a :: a301Subs a
  | .root n a => .root n a :: a301Subs a
  | .exp a => .exp a :: a301Subs a
  | .log a => .log a :: a301Subs a
  | .atan a => .atan a :: a301Subs a

/-- The factors of a product. -/
def a301Factors : UE → List UE
  | .mul a b => a301Factors a ++ a301Factors b
  | e => [e]

/-- A product (no factor `1` appended). -/
def a301Mul : List UE → UE
  | [] => .cst 1
  | f :: r => r.foldl (fun (acc g : UE) ↦ .mul acc g) f

/-- `a^q` as a product of roots. -/
def a301Pow (a : UE) (q : ℚ) : UE :=
  let base : UE := if q.den = 1 then a else .root q.den a
  let p := a301Mul (List.replicate q.num.natAbs base)
  if q.num < 0 then .inv p else p

/-- Equal factors put together. -/
def a301Group (l : List (UE × ℚ)) : List (UE × ℚ) :=
  l.foldl (fun (acc : List (UE × ℚ)) (ak : UE × ℚ) ↦
    if acc.any (fun (bk : UE × ℚ) ↦ bk.1 == ak.1) then
      acc.map fun (bk : UE × ℚ) ↦ if bk.1 == ak.1 then (bk.1, bk.2 + ak.2) else bk
    else acc ++ [ak]) []

/-- A product of rational powers as an expression. -/
def a301Prod (l : List (UE × ℚ)) : UE :=
  a301Mul (((a301Group l).filter fun (ak : UE × ℚ) ↦ ak.2 != 0).map fun (ak : UE × ℚ) ↦
    a301Pow ak.1 ak.2)

/-- The arguments of the exponentials of two expressions. -/
def a301ExpArgs (a b : UE) : List UE :=
  ((a301Subs a ++ a301Subs b).filterMap fun (s : UE) ↦
    match s with
    | .exp u => some u
    | _ => none).eraseDups

/-- **Hints for the exponentials**: `exp(u)` as `exp(v)` for an equal argument met earlier, as
`exp(v)^k`, as `1/exp(v)`, or as `exp(v₁) exp(v₂)`, for arguments `v` of other exponentials of
the two expressions (`Uni.HR.peq` on the arguments). -/
def a301ExpHints (a b : UE) : List (UE × UE) :=
  let us := a301ExpArgs a b
  if us.length > 12 then [] else
  us.zipIdx.filterMap fun (ui : UE × Nat) ↦
    let u := ui.1
    let before := us.take ui.2
    let others := us.filter fun (v : UE) ↦ v != u
    match before.find? fun (v : UE) ↦ peq u v with
    | some v => some (UE.exp u, UE.exp v)
    | none =>
      match (List.range 11).reverse.findSome? fun (i : Nat) ↦
          (others.find? fun (v : UE) ↦ peq u (.mul (.cst ((i + 2 : ℕ) : ℚ)) v)).map
            fun (v : UE) ↦ (UE.exp u, E301.npow (i + 2) (.exp v)) with
      | some h => some h
      | none =>
        match before.find? fun (v : UE) ↦ peq u (.neg v) with
        | some v => some (UE.exp u, UE.inv (.exp v))
        | none =>
          others.findSome? fun (v₁ : UE) ↦
            (others.find? fun (v₂ : UE) ↦ peq u (.add v₁ v₂)).map fun (v₂ : UE) ↦
              (UE.exp u, UE.mul (.exp v₁) (.exp v₂))

/-- A proposal for `root(m, A)` with `A` a product: the factors of multiplicity at least `m`
taken out, with the sign that makes them positive at `t`. -/
def a301RootSplit (t : ℚ) (m : ℕ) (A : UE) : Option UE :=
  if m == 0 then none else
  let gr : List (UE × ℕ) := (a301Factors A).foldl (fun (acc : List (UE × ℕ)) (f : UE) ↦
    if acc.any (fun (g : UE × ℕ) ↦ g.1 == f) then
      acc.map fun (g : UE × ℕ) ↦ if g.1 == f then (g.1, g.2 + 1) else g
    else acc ++ [(f, 1)]) []
  let out : Option (List UE) := gr.foldl (fun (acc : Option (List UE)) (g : UE × ℕ) ↦
    acc.bind fun (o : List UE) ↦
      let j := g.2 / m
      if j == 0 then some o
      else if rposChk t g.1 then some (o ++ List.replicate j g.1)
      else if rposChk t (.neg g.1) then some (o ++ List.replicate j (.neg g.1))
      else none) (some [])
  match out with
  | none => none
  | some [] => none
  | some o =>
    let ins := gr.flatMap fun (g : UE × ℕ) ↦ List.replicate (g.2 % m) g.1
    some (a301Mul (o ++ (if ins.isEmpty then [] else [UE.root m (a301Mul ins)])))

/-- A proposal for the node `root(m, A)`, checked by `Uni.E301.basic 1`: a product of roots of
its positive factors, the factors of high multiplicity taken out, a power of a root of the same
radicand met in `other`, or a positive subterm of `other` whose `m`-th power is `A`. -/
def a301RootHint (t : ℚ) (other : UE) (m : ℕ) (A : UE) : Option UE :=
  let o : UE := .root m A
  let c1 : Option UE := (E301.mono t A).bind fun (l : List (UE × ℚ)) ↦
    if l == [(A, (1 : ℚ))] then none else some (a301Prod (E301.scl (1 / (m : ℚ)) l))
  let os := (a301Subs other).eraseDups
  let c3 : List UE := os.filterMap fun (c : UE) ↦
    match c with
    | .root m' A' =>
      if A' == A && m' != m && m != 0 && m' % m == 0 then some (E301.npow (m' / m) c) else none
    | _ => none
  let c4 : List UE := if os.length > 80 then [] else
    os.filter fun (c : UE) ↦
      match c with
      | .cst _ => false
      | .x => false
      | _ => rposChk t c
  (c1.toList ++ (a301RootSplit t m A).toList ++ c3 ++ c4).find? fun (c : UE) ↦
    c != o && E301.basic 1 t o c

/-- A proposal for the node `log A`: the sum of the logarithms of its positive factors. -/
def a301LogHint (t : ℚ) (A : UE) : Option UE :=
  (E301.mono t A).bind fun (l : List (UE × ℚ)) ↦
    if l == [(A, (1 : ℚ))] then none else some (E301.lsumUE l)

/-- The hints for the roots and logarithms of `e`, outermost first. -/
def a301NodeHints (t : ℚ) (e other : UE) : List (UE × UE) :=
  (a301Subs e).eraseDups.filterMap fun (s : UE) ↦
    match s with
    | .log A => (a301LogHint t A).map fun (n : UE) ↦ (s, n)
    | .root m A => (a301RootHint t other m A).map fun (n : UE) ↦ (s, n)
    | _ => none

/-- The constructor of an expression, as a number. -/
def a301Head : UE → Nat
  | .x => 0 | .cst _ => 1 | .add _ _ => 2 | .mul _ _ => 3 | .neg _ => 4 | .inv _ => 5
  | .root _ _ => 6 | .exp _ => 7 | .log _ => 8 | .atan _ => 9

/-- The nodes of `e` that are not subterms of `other`, each with a subterm of `other` of the
same constructor that `Uni.E301.basic 3` accepts. -/
def a301Cross (t : ℚ) (e other : UE) : List (UE × UE) :=
  let os := (a301Subs other).eraseDups
  if os.length > 120 then [] else
  (a301Subs e).eraseDups.filterMap fun (s : UE) ↦
    if a301Head s < 5 || os.contains s then none
    else (os.find? fun (c : UE) ↦ a301Head c == a301Head s && E301.basic 3 t s c).map
      fun (c : UE) ↦ (s, c)

/-- **The hints for the pair** `(a, b)` at `t`: for `a` and for `b`. -/
def a301Hints (t : ℚ) (a b : UE) : List (UE × UE) × List (UE × UE) :=
  let h1 := (a301ExpHints a b).filter fun (h : UE × UE) ↦ E301.basic 0 t h.1 h.2
  let a1 := E301.applyH h1 a
  let b1 := E301.applyH h1 b
  let ha := a301NodeHints t a1 b1
  let a2 := E301.applyH ha a1
  let hb := a301NodeHints t b1 a2
  let b2 := E301.applyH hb b1
  let hc := a301Cross t a2 b2
  (h1 ++ ha ++ hc, h1 ++ hb)

/-- The depth of `Uni.E301.basic` in the checks. -/
def a301Depth : ℕ := 6

/-- **The check at `t`**: both expressions pass `Uni.HR.goodW`, and `Uni.E301.chk` passes with
the hints of `a301Hints`. -/
def a301Ok (t : ℚ) (a b : UE) : Bool :=
  goodW t a && goodW t b &&
    E301.chk a301Depth t (a301Hints t a b).1 (a301Hints t a b).2 a b

/-- **The search for a point** at which the reading `b` is proved to be the function of the
typed expression `a`. -/
def a301Point (a : UET) (b : UE) : Option ℚ :=
  if decide (a290Size a.toUE ≤ 600) && decide (a290Size b ≤ 600) then
    (a290Cands a b).find? fun (t : ℚ) ↦ a301Ok t a.toUE b
  else none

/-- **What a value of `a301Point` proves** (`Uni.E301.read_chk`): for a decider `D` proved `UOK`
that answers `ans` on the reading `b`, a reading without a logarithm of a constant, `ans = true`
iff the germ at `t` of the function typed has an elementary integral over the differential
field generated over `ℂ` by the germs of `x` and of the nodes of the input read through Euler's
formulas; and the function typed is the function of `b` on a neighbourhood of `t`. -/
theorem a301Point_spec {D : UE → Option Bool} (hD : UOK D) {a : UET} {b : UE} {ans : Bool}
    {t : ℚ} (h : D b = some ans) (hp : a301Point a b = some t) (hn : R290.noCLog b = true) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 b := by
  unfold a301Point at hp
  split_ifs at hp with hc
  have h' := List.find?_some hp
  simp only [a301Ok, Bool.and_eq_true] at h'
  exact E301.read_chk hD h h'.2 (goodW_spec _ h'.1.1) (goodW_spec _ h'.1.2) hn

/-- **The transfer alone** (`Uni.E301.transfer_chk`), whatever the constants of the reading:
the germ at `t` of the function typed has an elementary integral iff the germ of the function
of `b` has one, each over the field generated by its own node functions. -/
theorem a301Transfer_spec {a : UET} {b : UE} {t : ℚ} (hp : a301Point a b = some t) :
    (HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE) ↔
        HasElementaryIntegral (gR (t : ℂ) ov0 b)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 b := by
  unfold a301Point at hp
  split_ifs at hp with hc
  have h' := List.find?_some hp
  simp only [a301Ok, Bool.and_eq_true] at h'
  exact E301.transfer_chk h'.2 (goodW_spec _ h'.1.1) (goodW_spec _ h'.1.2)

/-! ### The deciders -/

/-- `Uni.uDecide`, the verified function of `--ref`. -/
def A298D.uD : A298D := ⟨uDecide, "Uni.uDecide (uDecide_spec)", a294_uDecide⟩

/-- `Uni.lamDecide`. -/
def A298D.lam : A298D := ⟨Uni.lamDecide, "Uni.lamDecide (lamDecide_ok)", Uni.lamDecide_ok⟩

/-- `Uni.akcDecideA`. -/
def A298D.akc : A298D := ⟨Uni.akcDecideA, "Uni.akcDecideA (akcDecideA_ok)", Uni.akcDecideA_ok⟩

/-- `Uni.lx2DecideR`. -/
def A298D.lx2R : A298D := ⟨Uni.lx2DecideR, "Uni.lx2DecideR (lx2DecideR_ok)", Uni.lx2DecideR_ok⟩

/-- **The deciders tried on a reading** (`q` its expression, `r` the lines of the answer): the
one that the tags name (`a298WhichQ`, and three more names), then general ones. A proposal:
the decider is evaluated and must return the verdict printed. -/
def a301Ds (search cert : Bool) (q : PE) (r : List String) : List A298D :=
  (a298WhichQ search cert q r).toList ++
    ((a298Which [("the value of lamDecide on the read expression", A298D.lam),
      ("the value of akcDecideA on the read expression", A298D.akc),
      ("the value of lx2DecideR on the read expression", A298D.lx2R)] r).toList) ++
    [A298D.line, A298D.d0, A298D.us fun _ _ ↦ none, A298D.orx, A298D.sg.orElse A298D.cg,
      A298D.ka, A298D.uD] ++
    -- the certificate search of the tool last: it can run long on an expression that the
    -- route of the answer did not hand to it
    (if search then [A298D.us (uSearch q)] else [])

/-! ### The text read back -/

/-- The longest prefix of `s` that ends before one of the separators and parses, or `s`. -/
def a301ParsePrefix (s : String) : Option PE :=
  let cands : List String := ([": ", ", ", " ("].flatMap fun (sep : String) ↦
    let ps := s.splitOn sep
    (List.range ps.length).map fun (j : Nat) ↦ sep.intercalate (ps.take (j + 1))).eraseDups
  (cands.foldl (fun (best : Option (Nat × PE)) (c : String) ↦
    match best with
    | some (n, _) =>
      if c.length ≤ n then best
      else (match parse c with
        | .ok p => some (c.length, p)
        | .error _ => best)
    | none =>
      (match parse c with
        | .ok p => some (c.length, p)
        | .error _ => none)) none).map (·.2)

/-- The expressions that the answer prints after `integrand = ` and `read as `, parsed back. -/
def a301Readings (lines : List String) : List PE :=
  (lines.flatMap fun (l : String) ↦
    let tx : Option String :=
      if l.startsWith "integrand = " then some (String.ofList (l.toList.drop 12))
      else if l.startsWith "read as " then some (String.ofList (l.toList.drop 8))
      else none
    match tx with
    | some t => ((t.splitOn ", read as ").reverse.filterMap a301ParsePrefix)
    | none => []).eraseDups

/-! ### The lines -/

/-- The tag when the reading is the expression of the input as parsed. -/
def a301TagId (nm : String) : String :=
  "[certified decision: the value of the decider " ++ nm ++ " on the parsed expression " ++
    "(PE.toUE, constructor by constructor), computed here and equal to the verdict " ++
    "(RTB.CLI.a298_spec: the proof of Uni.UOK carried by RTB.CLI.A298D): the decision for " ++
    "the input in every differential field generated over its constants by x and values " ++
    "realizing its nodes]"

/-- What `Uni.E301.chk` is, in the words of the tags. -/
def a301ChkWords : String :=
  "the read expression is, on a neighbourhood of z0, the function of the integrand printed " ++
    "above, with the complex exp, sin, cos and the principal branches of log, atan and the " ++
    "roots (Uni.RM.UET.fv of its tree, constructor by constructor): checked by " ++
    "Uni.E301.chk (chk_spec; hints computed by the tool, each of them checked; the rules: " ++
    "equal as polynomials in atoms, Uni.HR.peq; a290's Uni.R290.rd; a root of an m-th power " ++
    "of an expression positive at z0, rootP; a logarithm of a product of rational powers of " ++
    "expressions positive at z0, logM; two such products, monoE; the same constructor with " ++
    "checked arguments), nothing compared numerically; that integrand read through Euler's " ++
    "formulas and the read expression pass Uni.HR.goodW at z0 (rational enclosures)"

/-- The tag when the reading `b` (its text `bs`) is checked at the point `t` and has no
logarithm of a constant. -/
def a301TagPt (nm bs : String) (t : ℚ) : String :=
  "[certified decision: the value of the decider " ++ nm ++ " on the read expression " ++
    bs ++ ", computed here and equal to the verdict; for the functions near z0 = " ++
    a290Q t ++ ": " ++ a301ChkWords ++ " and the read expression has no logarithm of a " ++
    "constant, so that no transcendence statement is used: by Uni.E301.read_chk with the " ++
    "proof of Uni.UOK carried by RTB.CLI.A298D (RTB.CLI.a301Point_spec) the verdict is the " ++
    "truth about the germ at z0 of that function, over the differential field generated " ++
    "over C by the germs at z0 of x and of the nodes of that integrand read through " ++
    "Euler's formulas]"

/-- The tag when the reading has a logarithm of a constant: the decision for the function of
the reading is `Uni.RM.uok_real` (Schanuel's theorem), the transfer is `a301Transfer_spec`. -/
def a301TagSch (nm bs : String) (t : ℚ) : String :=
  "[certified decision: the value of the decider " ++ nm ++ " on the read expression " ++
    bs ++ ", computed here and equal to the verdict; for the functions near z0 = " ++
    a290Q t ++ ": " ++ a301ChkWords ++ "; the read expression has a logarithm of a " ++
    "constant: the verdict is the truth about the germ at z0 of the function of the read " ++
    "expression by Uni.RM.uok_real with the proof of Uni.UOK carried by RTB.CLI.A298D, in " ++
    "which the transcendence clause of Uni.UE.Realizes holds by Schanuel's theorem " ++
    "(Uni.RM.realizes_R, axiom RTB.Schanuel.schanuel, proved in openai/math); that germ " ++
    "and the germ of the function typed have an elementary integral together, each over " ++
    "the differential field generated over C by the germs at z0 of x and of its own nodes " ++
    "(RTB.CLI.a301Transfer_spec: Uni.E301.transfer_chk, Uni.GE.hei_germ_eq', no axiom " ++
    "beyond the three standard ones); the two theorems are put together here in words, not " ++
    "in one Lean statement]"

/-- The note under the new answer. -/
def a301Note : String :=
  "(this decision was reached again here by a chain of theorems from the input as typed; " ++
    "the routes of the tool gave the same verdict through readings that they state and do " ++
    "not prove)"

/-! ### The hook -/

/-- **The chain for one reading** `q`: the tag, when a decider of `a301Ds` returns the verdict
`v` on its expression and the reading is the input or is checked at a point. -/
def a301One (search cert : Bool) (p : PE) (v : Bool) (lines : List String) (q : PE) :
    Option String :=
  let a := p.toUET
  let b := q.toUET.toUE
  if decide (a290Size b > 600) then none else
  match (a301Ds search cert q lines).find? fun (d : A298D) ↦ d.run b == some v with
  | none => none
  | some d =>
    if p.toUE == some b then some (a301TagId d.name)
    else
      match a301Point a b with
      | none => none
      | some t =>
        if R290.noCLog b then some (a301TagPt d.name q.str t)
        else some (a301TagSch d.name q.str t)

/-- **The lines of the answer decided again**, `none` when no chain is found. -/
def a301Post (search cert : Bool) (s : String) (lines : List String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none
  else
    match parse s with
    | .error _ => none
    | .ok p =>
      match a292Verdict lines with
      | none => none
      | some v =>
        match (p :: (a301Readings lines).filter fun (q : PE) ↦ q != p).findSome?
            (a301One search cert p v lines) with
        | none => none
        | some tag =>
          let old := lines.filter fun (l : String) ↦
            !(a273Body (a273Render l)).startsWith "["
          some (a259Prefer old
            ["integrand = " ++ p.str, if v then "elementary" else "not elementary", tag,
              a301Note])

/-- Does the hook run on this answer: it has a verdict and its grade is D. -/
def a301Wants (lines : List String) : Bool :=
  match a291Grade (a273Lines (a259Gate lines)) with
  | some g => g.grade == .D
  | none => false

/-- **The hook** (`Main.lean`, `answer`): the lines of the answer, and `true` when the
evaluation was abandoned and still runs in its thread. The new answer is taken only when its
grade is better than D. -/
def a301Hook (limit reference nocert : Bool) (s : String) (left : ℕ) (lines : List String) :
    IO (List String × Bool) := do
  if (← IO.getEnv "RTB_A301") == some "0" then return (lines, false)
  if !a301Wants lines then return (lines, false)
  let search := !(reference || nocert)
  let cert := !nocert
  let ms := min left (((← IO.getEnv "RTB_MS301").bind String.toNat?).getD 800)
  if ms == 0 then return (lines, false)
  let r ← if limit then a288Limit ms (fun _ ↦ a301Post search cert s lines)
    else pure (some (a301Post search cert s lines))
  match r with
  | none => return (lines, true)
  | some none => return (lines, false)
  | some (some ls) =>
    if a301Wants ls then return (lines, false) else return (ls, false)

/-! ### Checks (evaluated at compile time) -/

private def a301G (ls : List String) : Option String :=
  (a291Grade (a273Lines ls)).map fun (g : Grade273) ↦ a273Line g.grade g.reasons

#guard a301G ["integrand = x", "not elementary", a301TagId "D", a301Note] == some "[grade: A]"
#guard a301G ["integrand = sin(x)/x", "not elementary", a301TagPt "D" "x" (1 / 2), a301Note] ==
  some "[grade: A]"
#guard a301G ["integrand = x", "elementary", a301TagPt "D" "x" (1 / 2), a301Note] ==
  some "[grade: B]"
#guard a301G ["integrand = x", "not elementary", a301TagSch "D" "x" (1 / 2), a301Note] ==
  some "[grade: C Schanuel]"

private def a301T (s r : String) : Bool :=
  match parse s, parse r with
  | .ok p, .ok q => (a301Point p.toUET q.toUET.toUE).isSome
  | _, _ => false

#guard a301T "sqrt((exp(x)-5)^2*(1-exp(3*x)))" "-(exp(x) + -5)*root((1 + exp(x)*exp(x)*exp(x)*-1), 2)"
#guard a301T "sqrt(exp(2*x)+2*exp(x)+1)" "exp(x) + 1"
#guard a301T "log(3*x)/(log(x)+1)" "(log(3) + log(x))*1/((log(x) + 1))"
#guard a301T "log(2*x)/(log(x)+log(3))" "log(2*x)*1/(((1*log(2*x) + 1*-1*log(2)) + log(3)))"
#guard a301T "sqrt(exp(x**2))" "exp(1/2*x*x)"
#guard a301T "log(4*x^2)/(log(x)+1)" "(2*log(2) + (log(x) + log(x)))*1/((log(x) + 1))"
#guard a301T "log(x/4)/(log(x)+1)" "(log(x) + -2*log(2))*1/((log(x) + 1))"
#guard a301T "log(6*x)/(log(x)+1)" "(log(6) + log(x))*1/((log(x) + 1))"
#guard !a301T "log(4*x)" "3*log(2) + log(x)"
#guard a301T "sqrt(x)*root(x,4)" "root(x, 4)*root(x, 4)*root(x, 4)"
#guard a301T "(13*x + 11)*sqrt(5*x^2 + 3*x + 2)/(35*x^2 + 21*x + 14)^(3/2)" "(13*x + 11)*root(((5*x*x + 3*x) + 2), 2)*1/(root(7, 2)*root(((5*x*x + 3*x) + 2), 2)*root(7, 2)*root(((5*x*x + 3*x) + 2), 2)*root(7, 2)*root(((5*x*x + 3*x) + 2), 2))"
#guard a301T "sqrt(exp(x)+exp(x/2+1)+1)" "root(((exp(1/2*x)*exp(1/2*x) + exp(1)*exp(1/2*x)) + 1), 2)"
-- true near a negative point, and found there
#guard a301T "sqrt(x^2)" "-x"
#guard !a301T "sqrt(x^2)" "x + 1"
#guard !a301T "sqrt(x^2 + 1)" "x + 1"
#guard !a301T "exp(2*x)" "exp(x)"
#guard !a301T "log(3*x)" "log(x)"
#guard !a301T "log(x^2)" "2*log(-x)"
#guard !a301T "sqrt(x)" "x"

end RTB.CLI
