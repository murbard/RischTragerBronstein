import RischTragerBronstein.CLI.Verdict259

/-!
# (a273, round 14) The grade of an answer, as one machine-readable line

Every answer of the command-line tool that carries a verdict ends with one top-level line

* `[grade: A]` — every tag of the answer names its theorem on the input as parsed, and an
  elementary answer has a certified antiderivative;
* `[grade: B]` — the same, elementary without a certified antiderivative;
* `[grade: C <names>]` — under a hypothesis that the answer states, or under the axiom of
  Schanuel (`<names>`: the hypotheses, `Schanuel`);
* `[grade: D <reasons>]` — for a reading that the tool states and does not prove.

**What is structured and what is not.** The routes of the tool return lines of text
(`List String`), and no theorem of Lean speaks of the parsed expressions `PE`; a route cannot
hand a proof to the printer. The structured part is therefore carried in the lines themselves,
by *fixed forms* that a route emits through the constructors of this file and that the grade
reads back exactly:

* `a273Unv name identity` — `[unverified reading <name>: <identity>]`: the verdict rests on the
  identity stated, which no theorem relates to the input (grade D, reason `unverified:<name>`);
* `a273Num name what` — `[reading checked numerically only (<name>): <what>]` (grade D, reason
  `numeric:<name>`);
* `a273Proved thm` — `[reading proved: <thm>]`: the reading line just above is proved by the
  theorem named (no effect on the grade; it discharges that reading line);
* `a273Hyp name` — the words `under the hypothesis <Name>` inside a tag (grade C, name `<Name>`);
  `a273HypProved name thm` — `with <Name> proved (<thm>)` (no effect).

The three line constructors produce *hidden marker lines* (`(#273) …`): the routes of the tool
test the first words of each other's lines (`[certified`, `[unverified reading`,
`[after the change of variable`) to choose what runs next, so a new tag line inside a route
could change an answer; a marker line is a note to every such test. `a273Close`, the last step
before printing, turns the markers into their final lines and appends the grade line.

For the lines of the routes that do not use the constructors, the grade is a conservative
reading of their wording (`a273Marks`): it knows the forms above, the tags of a259
(`[after the change of variable`, `[unverified reading:`), the numerical links, the hypotheses in
the wordings in use, and it lowers to D
* a `[certified …]` tag that does not say that its theorem is applied to the parsed input (one
  of `a273Direct`), reason `object:<name of the decider or theorem>`, or that says it is applied
  to something else (`a273Indirect`), reason `tag:<kind>`;
* a top-level reading line (`read …`, `normalized: …`, …; `a273Openers`) that is not followed by
  one of the three fixed forms, reason `reading:<kind>`;
* a top-level bracketed line of a form it does not know, reason `unknown-tag:<words>`.
It can only lower: nothing in an unconverted answer raises the grade above what the absence of
all these marks gives, and that absence is A only for tags that name the parsed input.

`a273Close_spec`: an answer with a verdict line has a grade line. Together with `a259Gate_spec`
(`a273Final_spec`): a verdict line that the tool prints comes with a tag line and a grade line.
The theorems speak of the printed lines, not of the mathematics: the grade is a summary of what
the tags say.
-/

namespace RTB.CLI

/-- Does `needle` occur in `hay`? -/
def a273Has (hay needle : String) : Bool := (hay.splitOn needle).length != 1

/-- The number of leading spaces of a line. -/
def a273Indent (l : String) : Nat := (l.toList.takeWhile fun (c : Char) ↦ c == ' ').length

/-- A line without its leading spaces. -/
def a273Body (l : String) : String :=
  String.ofList (l.toList.dropWhile fun (c : Char) ↦ c == ' ')

/-- The first words of a hidden marker line. -/
def a273Pre : String := "(#273) "

/-- A hidden marker line that `a273Close` prints as `final`. -/
def a273Mark (final : String) : String := a273Pre ++ final

/-- **An unverified reading**: the verdict of the answer rests on `identity`, which the tool
assumes (computed by unverified code, checked at sample points at most); `name`: the function
of the tool that makes the reading (one word). -/
def a273Unv (name identity : String) : String :=
  a273Mark ("[unverified reading " ++ name ++ ": " ++ identity ++ "]")

/-- **A reading whose only link to the input is numerical.** -/
def a273Num (name what : String) : String :=
  a273Mark ("[reading checked numerically only (" ++ name ++ "): " ++ what ++ "]")

/-- **A proved reading**: the reading line just above is proved by `thm`. -/
def a273Proved (thm : String) : String := a273Mark ("[reading proved: " ++ thm ++ "]")

/-- The fixed words of an undischarged hypothesis `name` (a Lean identifier), inside a tag. -/
def a273Hyp (name : String) : String := "under the hypothesis " ++ name

/-- The fixed words of a hypothesis `name` that the tool has discharged by `thm`. -/
def a273HypProved (name thm : String) : String := "with " ++ name ++ " proved (" ++ thm ++ ")"

/-- **An unverified reading stated inside a tag** (for the routes that return the text of their
tag, not lines): the words are cut out of the tag by `a273Close` and printed as the line
`[unverified reading <name>: <identity>]` after it. No `: ` inside (the sums cut tags there). -/
def a273Inl (name identity : String) : String :=
  " (#273u " ++ name ++ " | " ++ identity ++ " #273)"

/-- A marker line as printed (its indentation kept); other lines unchanged. -/
def a273Render (l : String) : String :=
  let b := a273Body l
  if b.startsWith a273Pre then
    String.ofList (List.replicate (a273Indent l) ' ' ++ b.toList.drop a273Pre.length)
  else l

/-- A line with inline markers (`a273Inl`) as printed: the line without them, then one line
`[unverified reading <name>: <identity>]` for each, with the indentation of the line. -/
def a273Expand (l : String) : List String :=
  match l.splitOn " (#273u " with
  | [] => [l]
  | [_] => [l]
  | h :: rest =>
    let ind := String.ofList (List.replicate (a273Indent l) ' ')
    let cut := rest.map fun (r : String) ↦
      match r.splitOn " #273)" with
      | [] => ("", "")
      | [b] => (b, "")
      | b :: tl => (b, " #273)".intercalate tl)
    (h ++ String.join (cut.map fun (c : String × String) ↦ c.2)) ::
      (cut.map fun (c : String × String) ↦
        ind ++ "[unverified reading " ++
          (match c.1.splitOn " | " with
            | n :: t :: _ => n ++ ": " ++ t
            | _ => c.1) ++ "]").eraseDups

/-! ### (a289) A tag of a curve or tower route beside the statement for the functions

The routes that answer an integrand with one radical by a checked candidate (`checkCand`,
`radTAnti`, `pseudoAnti`) print the tags of their own theorems, which speak of an element of a
curve `yⁿ = s` or of an abstract tower, and do not say so; other routes test the exact text of
these tags, so the routes leave them as they are. When the same candidate is also certified for
the function of the tree (`RTB.CLI.a289Cert_spec`, `CLI/Rad289.lean`), the tags of that
statement follow directly; `a289Fuse` then completes each older tag of the same block with what
it is a statement about and with a pointer to the tag for the functions. It changes no other
line, and nothing when no tag names `RTB.CLI.a289Cert_spec`. -/

/-- The tags of the curve and tower routes, as the routes print them. -/
def a289Old : List String :=
  ["[certified antiderivative: antiCheck_spec]", "[certified decision: antiCheck_elementary]",
    "[certified antiderivative: antiCheckR_elementary, sums over roots by " ++
      "hasElementaryIntegral_rootSum]", "[certified decision: antiCheckR_elementary]",
    "[certified decision: kumFast_spec]", "[certified decision: kumHypMob_spec]",
    "[certified antiderivative: rad1_elementary (gCheck_spec)]",
    "[certified decision: rad1_elementary]",
    "[certified antiderivative: rad1_elementary_rescale (gCheck_spec), for the " ++
      "derivation x d/dx: u = log(x), x = exp(u)]",
    "[certified decision: rad1_elementary_rescale]"]

/-- A tag of `RTB.CLI.a289Cert_spec` (the text of `a289Tags`). -/
def a289IsNew (l : String) : Bool :=
  (l.startsWith "[certified antiderivative: " || l.startsWith "[certified decision: ") &&
    a273Has l "(RTB.CLI.a289Cert_spec), for the functions near z0 = "

/-- An older tag completed: what it speaks of, and where the statement for the functions is. -/
def a289Reword (l : String) : String :=
  String.ofList l.toList.dropLast ++ ", a statement about the algebraic element shown above " ++
    "(the radical read as the generator y of a curve or of a tower); the statement for the " ++
    "functions near z0 is the tag that names RTB.CLI.a289Cert_spec]"

/-- A maximal block of tag lines at one indentation, as printed: the older tags completed when
the block has a tag of `RTB.CLI.a289Cert_spec`. -/
def a289Flush (run : List String) : List String :=
  if run.any (fun (l : String) ↦ a289IsNew (a273Body l)) then
    run.map fun (l : String) ↦
      if a289Old.contains (a273Body l) then
        String.ofList (List.replicate (a273Indent l) ' ') ++ a289Reword (a273Body l)
      else l
  else run

/-- **The older tags beside a tag of `RTB.CLI.a289Cert_spec`, completed**: the lines are cut
into maximal blocks of consecutive lines of one indentation that are older tags (`a289Old`) or
tags of `a289Cert_spec`; `a289Flush` on each block, every other line unchanged. -/
def a289Fuse (ls : List String) : List String :=
  let st := ls.foldr (fun (l : String) (st : List String × List String) ↦
    let b := a273Body l
    if a289Old.contains b || a289IsNew b then
      match st.2 with
      | [] => (st.1, [l])
      | r :: _ =>
        if a273Indent r == a273Indent l then (st.1, l :: st.2)
        else (a289Flush st.2 ++ st.1, [l])
    else (l :: (a289Flush st.2 ++ st.1), [])) (([] : List String), ([] : List String))
  a289Flush st.2 ++ st.1

/-- The lines of an answer as printed: the marker lines and the inline markers rendered, and
(a289) the older tags beside a tag of `RTB.CLI.a289Cert_spec` completed (`a289Fuse`). -/
def a273Lines (ls : List String) : List String :=
  a289Fuse (ls.flatMap fun (l : String) ↦ a273Expand (a273Render l))

/-! ### The words of a line -/

/-- The maximal runs of letters, digits, `_` and `.` of a text. -/
def a273Tokens (s : String) : List String :=
  let (acc, cur) := s.toList.foldl (fun (st : List String × List Char) (c : Char) ↦
    if c.isAlphanum || c == '_' || c == '.' then (st.1, c :: st.2)
    else if st.2.isEmpty then st else (String.ofList st.2.reverse :: st.1, [])) ([], [])
  (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse

/-- A token without its final dots. -/
def a273Strip (t : String) : String :=
  String.ofList (t.toList.reverse.dropWhile fun (c : Char) ↦ c == '.').reverse

/-- Does the token look like the name of a declaration (a capital letter or `_` inside, at
least four characters, starting with a letter)? -/
def a273IsName (t : String) : Bool :=
  t.length ≥ 4 && (t.toList.headD ' ').isAlpha &&
    t.toList.any fun (c : Char) ↦ c.isUpper || c == '_'

/-- The name a tag is known by in the reasons: the first declaration-like word. -/
def a273Slug (l : String) : String :=
  match ((a273Tokens l).map a273Strip).find? a273IsName with
  | some t => t
  | none => "-".intercalate (((a273Tokens l).map a273Strip).take 3)

/-- The text of `s` before the first occurrence of any of the separators. -/
def a273Before (s : String) (seps : List String) : String :=
  seps.foldl (fun (acc : String) (p : String) ↦ (acc.splitOn p).headD "") s

/-! ### The marks of a line -/

/-- The top-level lines that open a block of deeper lines which is not part of the answer
graded: the display of the tool's own answer after a certified one (`a259Prefer`), and the
answer for the other value of a radical (`Main.lean`, `branch where …`). -/
def a273DisplayOpener : String := "(the answer of the tool by its own substitutions and readings"
def a273BranchOpener : String := "branch where"

/-- The lines of the answer that the grade reads, without their indentation: the top-level
lines and the deeper lines under them, except under a display or branch opener. -/
def a273Scope (ls : List String) : List String :=
  (ls.foldl (fun (st : List String × Bool) (l : String) ↦
    if a273Indent l == 0 then
      (l :: st.1, l.startsWith a273DisplayOpener || l.startsWith a273BranchOpener)
    else if st.2 then st else (a273Body l :: st.1, st.2)) ([], false)).1.reverse

/-- The top-level lines of the answer. -/
def a273Top (ls : List String) : List String := ls.filter fun (l : String) ↦ a273Indent l == 0

/-- The phrases by which a `[certified …]` tag says that its theorem is applied to the input
as parsed (the tree of the parser, read by the structural maps `PE.toUE`, `PE.toEE`, or the
…). -/
def a273Direct : List String :=
  ["on the parsed expression", "on the input expression", "the input as parsed",
    "on the input tree", "of the parsed expression", "of the input expression"]

/-- The phrases by which a tag says that its decision is proved for the input as a function
near a rational point (`Uni.HR.read_real`, `Uni.HR.*_real`, `Uni.FR.fsDecide_pt`, the germs at
`z₀` of `x` and of the node functions): a statement about the functions of the input, with the
point named. Such a tag is not lowered by the words that describe the reading it proves. -/
def a273ProvedAt : List String :=
  ["the reading proved, not only sampled", "for the functions near",
    "is that of the parsed expression as a function near",
    -- (the wording of a277: `a277NormS`, `a277Norm2S`)
    "for the input as a function near"]

/-- The phrases by which a tag says that its theorem is applied to something else, with the
name of the reading in the reasons. -/
def a273Indirect : List (String × String) :=
  [("on the read expression", "tag:read-expression"),
    ("on the reading", "tag:the-reading"), ("on the integrand printed above", "tag:printed-integrand"),
    ("for the normalized integrand", "tag:normalize2"),
    ("on the substituted", "tag:substituted"), ("on the expression with", "tag:generators"),
    ("on the expression in", "tag:generators"), ("decision on the curve", "tag:curve"),
    ("as the tool expands them", "tag:where-expansion"),
    -- (a290) `hei_iff_steps` alone is also cited by tags of one decider on the parsed
    -- expression, for a step inside its theorem (`tDecideLX`, `tDecideTGN`, `uDecideHexpMore`,
    -- `frontSemLogDecideC`): those are not sums. A sum whose parts are decided in their own
    -- fields says "each part decided" or "over the field of the sum".
    ("exactSplit_ok", "tag:sum-exactSplit"), ("the field of the sum", "tag:sum-own-fields"),
    ("each part decided", "tag:sum-own-fields"), ("a sum of elementary terms", "tag:sum-termwise"),
    ("term by term", "tag:sum-termwise"), ("both elementary: the sum is", "tag:sum-two-parts"),
    ("with the exponentials rewritten", "tag:normalizeS")]

/-- The kinds of `a273Indirect` whose phrase also occurs in the description of a proved step of
a theorem applied to the parsed input ("tDecideN on the reading through exp(i b_j)", "on the
reading acos(z) = …: rexDecideNA_spec", "decision on the curve"): they lower only a tag that
does not say "on the parsed expression". -/
def a273Weak : List String := ["tag:the-reading", "tag:curve"]

/-- The top-level lines that announce a reading of the input, with their kind. Each must be
followed (as the next top-level line) by `[reading proved: …]`, `[unverified reading <name>: …]`
or `[reading checked numerically only …]`. -/
def a273Openers : List (String × String) :=
  [("read as ", "read-as"), ("read with ", "read-with"), ("read in ", "read-in"),
    ("read on ", "read-on"), ("read ", "read"), ("[read ", "bracket-read"),
    ("normalized: ", "normalize2"), ("exponentials rewritten: ", "normalizeS"),
    ("exponentials read: ", "expPow"), ("radicals of one radicand read", "radicals-as-powers"),
    ("constant factor set aside", "constant-factor"), ("in the variables ", "variables"),
    ("substitution: ", "substitution"), ("reading: ", "mergeBases"),
    ("(reading of the radicals", "simpRad")]

/-- The words of a reading line that name its producer, for the reasons. -/
def a273ReadNames : List (String × String) :=
  [("(a216)", "a216MonoPre"), ("(a229)", "a229"), ("radRead_real", "radCurveParts"),
    ("swapRead_real", "swapCurveParts"), ("Mixed/InvCompRead.lean", "a163Pre"),
    ("Mixed/Read196.lean", "a196Pre"), ("Mixed/GermEq183.lean", "a179ReadText"),
    ("Mixed/CheapRead179.lean", "a179WherePre"), ("Uni.MF.mfRun_spec", "mfRun"),
    ("Uni.RM.goodChk", "goodChk-reading"), ("monicTransfer", "monicRead"),
    ("sqRun_ok", "a147SqText"), ("Uni.EC215", "a215CurvePre"), ("Uni.EC197", "a197CurvePre"),
    ("Euler's substitution", "eulerRead"), ("rootExpU", "rootExpRead"),
    ("expAsinhU", "expAsinhRead"), ("UET.expNeg", "expNegRead"),
    ("the factor i dropped", "a154ImText"), ("simpRad", "simpRad"),
    ("perfect powers on their real branch", "simpRad-perfect-powers"),
    ("equal up to a constant factor", "mergeRoots"), ("denominators taken out", "rootDenRead"),
    ("ProdBranch", "prodBranch"), ("ExpInv", "expInv"), ("rootPowAbs_rv", "a162PowRead"),
    ("rootMul_rv", "a158RadText"), ("rootDen_rv", "a168DenRead"), ("fv_shiftRead", "shiftRead"),
    ("Uni.HR.rootR", "rootProdRead"), ("log(a^(1/k))", "a178ReadQ"), ("x = y + ", "shiftRead")]

/-- The top-level bracketed lines that are notes, not claims of their own (first words). -/
def a273KnownHeads : List String :=
  ["[certified", "[after the change of variable", "[unverified reading", "[reading proved: ",
    "[reading checked numerically only", "[total class: ", "[the same decision is the value of",
    "[the constants ", "[read ", "[the reading ", "[for the reading ", "[for the functions ",
    "[real-domain note: ", "[j = ", "[the remainder of the reduction", "[the integral is ",
    "[the antiderivative", "[antiderivative assembled by", "[node check failed", "[grade: ",
    -- (a290) the note of `Front.logPartTag` (a269) under a base line printed from a log-part
    -- certificate: it names `MTower.baseRat_logPart` (with `CPoly.logPartPropose_check`: the
    -- certificate printed is an accepted one), the theorem of that line; the decision and the
    -- pieces are the `[certified: …]` tag of `integrateTF` that follows
    "[logarithmic part: "]

/-- The fixed forms that discharge a reading line. -/
def a273IsDischarge (l : String) : Bool :=
  l.startsWith "[reading proved: " || l.startsWith "[unverified reading " ||
    l.startsWith "[reading checked numerically only" ||
    -- the lines of a228, a229: `[read with ProdBranch proved, not assumed, for the functions
    -- near z0 = … (Uni.HR.prodBranch_fv …)]`, the reading proved at a point, named
    (l.startsWith "[read " && a273Has l "proved, not assumed" && a273Has l "near z0")

/-- The reason of an undischarged reading line (`kind`: its opener). -/
def a273ReadReason (l kind : String) : String :=
  match a273ReadNames.find? fun (p : String × String) ↦ a273Has l p.1 with
  | some p => "reading:" ++ p.2
  | none => "reading:" ++ kind

/-- The reasons for grade D from the top-level reading lines that are not discharged. -/
def a273ReadMarks : List String → List String
  | [] => []
  | l :: rest =>
    (match (if a273IsDischarge l then none
        else a273Openers.find? fun (p : String × String) ↦ l.startsWith p.1) with
      | some p =>
        if (match rest with
            | n :: _ => a273IsDischarge n
            | [] => false) then []
        else [a273ReadReason l p.2]
      | none => []) ++ a273ReadMarks rest

/-- The name after the first words `pre` of a line, up to the first `:` (a fixed form). -/
def a273NameAfter (l pre : String) : String :=
  let r := String.ofList (l.toList.drop pre.length)
  ((a273Tokens (a273Before r [":"])).headD "unnamed")

/-- The wording of the routes that parse the input into `Uni.UP` or `Uni.TWP` (`PE.toUP`,
`PE.toTWP`: structural, the multiples `k b` of one argument found by exact rational arithmetic,
no sample point): "on the expression with exp(k*b) the k-th power of exp(b)". The value of such
an expression is defined with `exp(k b)` the `k`-th power of the node `exp b` (`Uni.UP.val`) and
the theorems cited are stated for it (`Uni.UP.read_val`, `pRun_spec`, `twpRun_spec`): these tags
speak of the parsed input, like those that say "on the parsed expression" (`Uni.UE`). -/
def a273ExpPow (l : String) : String :=
  ((l.replace "on the expression with exp(k*" "on the parsed expression, exp(k*").replace
    "on the expression with exp(k x)" "on the parsed expression, exp(k x)")

/-- The reasons for grade D of one line in scope (`l` without indentation). -/
def a273LineD (l0 : String) : List String :=
  let l := a273ExpPow l0
  (if l.startsWith "[unverified reading " then ["unverified:" ++ a273NameAfter l "[unverified reading "]
   else if l.startsWith "[unverified reading:" then
     [if a273Has l "canonical form" then "unverified:canon"
      else if a273Has l "after the substitution above" then "unverified:substitution"
      else if a273Has l "written as powers" then "unverified:expPowers"
      else "unverified:other"]
   else if l.startsWith "[after the change of variable" then ["cov"]
   else if a273Has l "unverified reading" then ["unverified:in-text"]
   else []) ++
  (if l.startsWith "[reading checked numerically only (" then
     ["numeric:" ++ a273NameAfter l "[reading checked numerically only ("]
   -- the fixed-form lines `[unverified reading <name>: …]` have their own reason; a line that
   -- says its reading is proved at a point is not "numeric" for naming the sample test too
   else if (a273Has l "sample points" || a273Has l "checked numerically" || a273Has l "ueGuard")
       && !a273Has l "(display check" && !l.startsWith "[unverified reading "
       && !(a273ProvedAt.any fun (p : String) ↦ a273Has l p) then ["numeric"]
   else []) ++
  (if l.startsWith "[node check failed" then ["node"] else []) ++
  (if a273Has l "of a correct decider" || a273Has l "for a decider proved UOK" ||
      a273Has l "holds on the curve by" then ["tag:decider-assumed-correct"] else []) ++
  (if l.startsWith "[certified" then
     -- a tag that says "on the parsed expression" (or that its reading is proved at a point)
     -- claims the input: the words by which it then describes the steps of its theorem ("on
     -- the reading through exp(i b)", "a zero test on the curve") do not lower it. Without
     -- such a phrase: the object it names, or none
     -- (a sum put together from the verdicts of its parts is lowered whatever else its tag
     -- says; then the other objects that are not the input; "on the reading …" and "decision
     -- on the curve" only for a tag that does not claim the parsed input)
     match (a273Indirect.filter fun (p : String × String) ↦ p.2.startsWith "tag:sum-").find?
         fun (p : String × String) ↦ a273Has l p.1 with
     | some p => [p.2]
     | none =>
       if a273ProvedAt.any fun (p : String) ↦ a273Has l p then []
       else match (a273Indirect.filter fun (p : String × String) ↦
           !a273Weak.contains p.2).find? fun (p : String × String) ↦ a273Has l p.1 with
         | some p => [p.2]
         | none =>
           if a273Direct.any fun (p : String) ↦ a273Has l p then []
           else match a273Indirect.find? fun (p : String × String) ↦ a273Has l p.1 with
             | some p => [p.2]
             | none => ["object:" ++ a273Slug l]
   else [])

/-- The reason from the lines `branch where …` of `Main.lean` (the input with the other value
of a radical): `branch-differs` when the other branch has the other verdict, `branch-undecided`
when it has none (or a wording unknown here). `n`: the verdict of the answer is negative. -/
def a273Branch (n : Bool) (top : List String) : List String :=
  let bs := top.filter fun (l : String) ↦ l.startsWith a273BranchOpener
  if bs.any (fun (l : String) ↦
      (a273Has l ": there the integrand has no elementary antiderivative" && !n) ||
      ((a273Has l ", the input with the other value of the radical" ||
        a273Has l ", the input with the opposite sign of the radical") &&
        !a273Has l ": there the integrand has no elementary antiderivative" &&
        !a273Has l ": no decision for the input" &&
        !a273Has l ": no answer within the time limit" && n)) then ["branch-differs"]
  else if bs.any (fun (l : String) ↦
      !(a273Has l ": there the integrand has no elementary antiderivative") &&
      (a273Has l ": no decision for the input" || a273Has l ": no answer within the time limit" ||
        !(a273Has l ", the input with the other value of the radical" ||
          a273Has l ", the input with the opposite sign of the radical"))) then
    ["branch-undecided"]
  else []

/-- The names of the hypotheses stated in a line (grade C): the axiom, the fixed form
`under the hypothesis <Name>`, and the wordings in use before it. -/
def a273LineC (l : String) : List String :=
  (if a273Has l "Schanuel" then ["Schanuel"] else []) ++
  (let assumed := ((l.splitOn "is assumed").dropLast).any fun (p : String) ↦
      !p.endsWith "nothing "
   let tagged := l.startsWith "[certified decision under " ||
      l.startsWith "[certified decision in the function semantics under " ||
      l.startsWith "[certified decision on the reading under "
   let worded := a273Has l "under the hypothesis" || a273Has l "under the hypotheses" ||
      a273Has l "under the named hypothesis" || a273Has l "a hypothesis of the theorem"
   if !(assumed || tagged || worded) then []
   else
     let segs := (l.splitOn "under ").drop 1
     let names := segs.flatMap fun (seg : String) ↦
       let s := a273Before seg ["(", ":", "]"]
       if a273Has s "that the constant W" then ["W-nonzero"]
       else if a273Has s "that mu" then ["mu-transcendental"]
       else if a273Has s "transcendence of" then ["log-transcendental"]
       else ((a273Tokens s).map a273Strip).filter fun (t : String) ↦
         (t.toList.headD ' ').isUpper && t.length ≥ 2
     if names.isEmpty then ["unnamed"] else names)

/-- The tags of a certified antiderivative. -/
def a273IsAnti (l : String) : Bool :=
  a273Has l "[certified: decision and antiderivative" || a273Has l "[certified antiderivative:"

/-- Does an elementary answer come with its certified antiderivative? A tag on the answer
itself, or, for a sum of parts decided apart (`part k: <expr>: elementary`, the lines of a part
indented), a tag in every part. -/
def a273AntiOK (ls : List String) : Bool :=
  let st := ls.foldl (fun (st : Bool × List Bool × Bool) (l : String) ↦
    -- (a tag at the top level, the parts closed so far, inside a part)
    if a273Indent l == 0 then
      if l.startsWith "part " && l.endsWith ": elementary" then (st.1, false :: st.2.1, true)
      else (st.1 || a273IsAnti l, st.2.1, false)
    else if st.2.2 then
      match st.2.1 with
      | b :: r => (st.1, (b || a273IsAnti l) :: r, true)
      | [] => st
    else (st.1 || a273IsAnti l, st.2.1, false)) (false, [], false)
  st.1 || (!st.2.1.isEmpty && st.2.1.all id)

/-- (a290) Are the reading lines that start with `opener` proved by tags of a277? Every such
line of the answer in scope has its `[certified …]` tag that names `thm` and the point
("for the input as a function near z0 = …"): at least as many such tags as lines. -/
def a290NormOK (sc : List String) (opener thm : String) : Bool :=
  let n := (sc.filter fun (l : String) ↦ l.startsWith opener).length
  let m := (sc.filter fun (l : String) ↦ l.startsWith "[certified" && a273Has l thm &&
    a273Has l "for the input as a function near z0 = ").length
  decide (0 < n) && decide (n ≤ m)

/-! ### The grade -/

/-- The four grades. -/
inductive G273 where
  | A | B | C | D
  deriving DecidableEq, Repr, Inhabited

/-- The letter of a grade. -/
def G273.letter : G273 → String
  | .A => "A" | .B => "B" | .C => "C" | .D => "D"

/-- The grade of an answer and its reasons, as structured data. -/
structure Grade273 where
  /-- the verdict is negative -/
  neg : Bool
  grade : G273
  reasons : List String
  deriving Repr, Inhabited

/-- The grade line. -/
def a273Line (g : G273) (reasons : List String) : String :=
  "[grade: " ++ g.letter ++ (if reasons.isEmpty then "" else " " ++ ",".intercalate reasons) ++ "]"

/-- The grade of the final lines of an answer whose verdict is negative (`n`) or positive. -/
def a273GradeOf (n : Bool) (ls : List String) : Grade273 :=
  let sc := a273Scope ls
  let top := a273Top ls
  -- a tag of the answer says that its reading is proved at a point: the line that announces
  -- the reading may also name the sample test that came first, which is then not a reason
  let pr := sc.any fun (l : String) ↦ l.startsWith "[" &&
    a273ProvedAt.any fun (p : String) ↦ a273Has l p
  let d := (sc.flatMap (fun (l : String) ↦
      if pr && !l.startsWith "[" then (a273LineD l).filter fun (r : String) ↦ r != "numeric"
      else a273LineD l) ++ a273Branch n top ++ a273ReadMarks sc ++
    ((top.filter fun (l : String) ↦ l.startsWith "[" &&
        !a273KnownHeads.any fun (h : String) ↦ l.startsWith h).map fun (l : String) ↦
      "unknown-tag:" ++ "-".intercalate ((a273Tokens l).take 3)) ++
    (if top.any fun (l : String) ↦ l.startsWith "[certified" then [] else ["no-certified-tag"])
    ).eraseDups
  -- (a290) the reading lines `exponentials rewritten: …` and `normalized: …` are proved by the
  -- tag of a277 that follows them when it names the theorem at a point (`Uni.FSR.lineSPt_spec`,
  -- `Uni.FSR.line2Pt_spec`: the answer is the decision for the input as a function near z0):
  -- one such tag for every such line of the answer
  let d := d.filter fun (r : String) ↦
    !((r == "reading:normalizeS" &&
        a290NormOK sc "exponentials rewritten: " "Uni.FSR.lineSPt_spec") ||
      (r == "reading:normalize2" && a290NormOK sc "normalized: " "Uni.FSR.line2Pt_spec"))
  -- an answer that states its reading in a fixed form: the reasons read off the wording of
  -- its tags (`tag:…`, `object:…`) say the same thing less precisely and are dropped
  let named := sc.any fun (l : String) ↦ l.startsWith "[unverified reading " ||
    l.startsWith "[reading checked numerically only ("
  let d := if named then d.filter fun (r : String) ↦
      !(r.startsWith "tag:" || r.startsWith "object:") else d
  let c := (sc.flatMap a273LineC).eraseDups
  -- (`[antiderivative assembled by unverified code …]`, a221: the antiderivative shown is
  -- put together by the tool from certified pieces and is not itself covered by a theorem)
  let anti := n || (a273AntiOK ls && !sc.any fun (l : String) ↦
    l.startsWith "[antiderivative assembled by unverified code")
  let extra := (if anti then [] else ["noanti"]) ++
    (if sc.any fun (l : String) ↦
        l.startsWith "(the search for a certified antiderivative was abandoned"
      then ["abandoned"] else [])
  if !d.isEmpty then ⟨n, .D, d ++ c.map (fun (h : String) ↦ "hyp:" ++ h) ++ extra⟩
  else if !c.isEmpty then ⟨n, .C, c ++ extra⟩
  else if anti then ⟨n, .A, []⟩
  else ⟨n, .B, extra.filter fun (r : String) ↦ r != "noanti"⟩

/-- **The grade of the final lines of an answer** (`none`: no verdict line; the verdict is read
from the first verdict line, as `a259FirstIsN` and the benchmark script do). -/
def a273Grade (ls : List String) : Option Grade273 :=
  (ls.find? a259IsVerdict).map fun (v : String) ↦ a273GradeOf (v.startsWith "not elementary") ls

/-- The reasons of a kind (`pre`), without the prefix, at most six. -/
def a273Kinds (pre : String) (rs : List String) : String :=
  ", ".intercalate (((rs.filter fun (r : String) ↦ r.startsWith pre).map fun (r : String) ↦
    String.ofList (r.toList.drop pre.length)).take 6)

/-- **What an answer of grade D assumes, said in words**, for the reasons that come from the
wording of the lines of an unconverted route (`object:`, `tag:`, `reading:`): one line
`[unverified reading: …]`, so that no answer is graded D without saying so in its text. The
routes that state their reading themselves (`a273Unv`, `a273Num`, the tags of a259) have their
own lines. -/
def a273Generic (g : Grade273) : List String :=
  if g.grade != .D then [] else
  let rs := g.reasons
  let sums := rs.filter fun (r : String) ↦ r.startsWith "tag:sum-"
  let dec := rs.contains "tag:decider-assumed-correct"
  let tags := rs.filter fun (r : String) ↦ r.startsWith "tag:" && !r.startsWith "tag:sum-" &&
    r != "tag:decider-assumed-correct"
  let parts : List String :=
    (if (a273Kinds "object:" rs).isEmpty then [] else
      ["the tags that name " ++ a273Kinds "object:" rs ++ " do not say which expression " ++
        "their theorem is applied to; that it is the parsed input is assumed (this line is " ++
        "generated from the wording of the tags, the route was not audited)"]) ++
    (if tags.isEmpty then [] else
      ["by the wording of the tags the theorems named are applied to an expression that the " ++
        "tool computed from the input (" ++ a273Kinds "tag:" tags ++ "); that it has the " ++
        "values of the input is assumed: no line of the answer says [reading proved: ...] " ++
        "(generated from the wording, the route was not audited)"]) ++
    (if sums.isEmpty then [] else
      ["the verdict of the sum is put together by the tool from the printed verdicts of its " ++
        "parts (" ++ a273Kinds "tag:sum-" sums ++ "): the theorems named for the rule are " ++
        "not applied by a checked function to deciders proved correct, and the tags of the " ++
        "parts are not all shown"]) ++
    (if !dec then [] else
      ["a note transfers the decision of a decider proved correct for every realization " ++
        "(UOK, UCorrect); the route of the tool that answered is not checked to be one"]) ++
    (if (a273Kinds "reading:" rs).isEmpty then [] else
      ["the reading stated above (" ++ a273Kinds "reading:" rs ++ ") is not followed by " ++
        "[reading proved: ...]: what its note cites has not been checked against the route " ++
        "that answered"])
  if parts.isEmpty then [] else ["[unverified reading: " ++ "; ".intercalate parts ++ "]"]

/-- **The last step before printing**: the marker lines as their final lines, then, when the
answer has a verdict line, the line of `a273Generic` if any and the grade line. -/
def a273Close (ls : List String) : List String :=
  let r := a273Lines ls
  match a273Grade r with
  | some g => r ++ a273Generic g ++ [a273Line g.grade g.reasons]
  | none => r

/-- The gate of a259, then `a273Close`. -/
def a273Final (ls : List String) : List String := a273Close (a259Gate ls)

/-- `a273Grade` answers exactly on the answers with a verdict line. -/
theorem a273Grade_isSome (ls : List String) (l : String) (hl : l ∈ ls)
    (hv : a259IsVerdict l = true) : (a273Grade ls).isSome = true := by
  unfold a273Grade
  cases h : ls.find? a259IsVerdict with
  | none =>
    have h2 := List.find?_eq_none.mp h l hl
    rw [hv] at h2
    exact absurd rfl h2
  | some v => rfl

/-- **An answer with a verdict line ends with its grade line**: if a line of the answer as
printed (`a273Lines ls`) is a verdict line, the output of `a273Close` is those lines
followed by one grade line `a273Line g rs`. -/
theorem a273Close_spec (ls : List String) (l : String) (hl : l ∈ a273Lines ls)
    (hv : a259IsVerdict l = true) :
    ∃ g : Grade273, a273Grade (a273Lines ls) = some g ∧
      a273Close ls = a273Lines ls ++ a273Generic g ++ [a273Line g.grade g.reasons] := by
  have h := a273Grade_isSome (a273Lines ls) l hl hv
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
  exact ⟨g, hg, by simp [a273Close, hg]⟩

/-- An answer without a verdict line gets no grade line. -/
theorem a273Close_noVerdict (ls : List String)
    (h : (a273Lines ls).any a259IsVerdict = false) : a273Close ls = a273Lines ls := by
  have h2 : (a273Lines ls).find? a259IsVerdict = none := by
    rw [List.find?_eq_none]
    intro x hx hv
    have := List.any_eq_true.mpr ⟨x, hx, hv⟩
    rw [h] at this
    exact absurd this (by simp)
  simp [a273Close, a273Grade, h2]

/-- **No verdict without a tag and a grade** (`a259Gate_spec` extended): a verdict line among
the answer lines that the tool prints (`a273Lines (a259Gate ls)`: the gated answer, the
markers rendered) implies that the output of `a273Final` is those lines followed by one grade
line. (The tag half: `a259Gate_spec`, a verdict line of `a259Gate ls` implies a tag line of
`ls`; the routes emit no marker whose text is a verdict line.) -/
theorem a273Final_spec (ls : List String) (l : String)
    (hl : l ∈ a273Lines (a259Gate ls)) (hv : a259IsVerdict l = true) :
    ∃ g : Grade273, a273Final ls =
      a273Lines (a259Gate ls) ++ a273Generic g ++ [a273Line g.grade g.reasons] := by
  obtain ⟨g, _, hg⟩ := a273Close_spec (a259Gate ls) l hl hv
  exact ⟨g, hg⟩

/-! ### Checks of the fixed forms (evaluated at compile time) -/

#guard a273Render (a273Unv "towerOf" "f = g") == "[unverified reading towerOf: f = g]"
#guard a273Render ("    " ++ a273Proved "Uni.monoRead_spec") == "    [reading proved: Uni.monoRead_spec]"
#guard a273LineD (a273Render (a273Unv "towerOf" "f = g")) == ["unverified:towerOf"]
#guard a273LineD (a273Render (a273Num "ueGuard" "f = g")) == ["numeric:ueGuard"]
#guard a273LineD "[certified decision: Lev.elementary]" == ["object:Lev.elementary"]
#guard a273LineD "[certified decision: the value of uDecideS on the parsed expression]" == []
#guard a273LineC ("[certified decision " ++ a273Hyp "LogLin" ++ " (x)]") == ["LogLin"]
#guard a273LineC ("[certified decision " ++ a273HypProved "ProdBranch" "Uni.HR.prodBranch_fv" ++ "]") == []
#guard (a273Grade ["elementary", "[certified: decision and antiderivative, T on the parsed expression]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"
#guard (a273Grade ["elementary", "[certified decision: T on the parsed expression]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: B]"
#guard (a273Grade ["not elementary", "[certified decision: T on the parsed expression]",
  "[the constants log(2): a hypothesis of those theorems; Schanuel's theorem]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: C Schanuel]"
#guard (a273Grade ["read as x", "not elementary", "[certified decision: T on the parsed expression]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: D reading:read-as]"
#guard (a273Grade ["read as x", "[reading proved: T_spec]", "not elementary",
  "[certified decision: T on the parsed expression]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"
#guard (a273Grade ["unsupported: x"]).isNone
#guard a273Close ["not elementary", "  [certified decision: dec_spec" ++ a273Inl "lamDecide" "f = g" ++ "]"] ==
  ["not elementary", "  [certified decision: dec_spec]", "  [unverified reading lamDecide: f = g]",
    "[grade: D unverified:lamDecide,no-certified-tag]"]
#guard a273Close ["not elementary", "[certified decision: T on the parsed expression]",
    a273Unv "meGuard" "f = g"] ==
  ["not elementary", "[certified decision: T on the parsed expression]",
    "[unverified reading meGuard: f = g]", "[grade: D unverified:meGuard]"]
#guard a273LineD ("[certified decision: prodLLDecide_spec, for the functions near z0 = 1, " ++
  "with LogLin only proved, not assumed]") == []
#guard a273LineD ("[certified decision: the value of rexDecide on the parsed expression " ++
  "(with acos, on the reading acos(z) = atan(r): rexDecideA_spec)]") == []
#guard a273LineD "[certified decision on the reading: the value of T on the read expression]" ==
  ["tag:read-expression"]
#guard a273LineD ("[certified decision: every part elementary, each part decided on the " ++
  "parsed expression (hei_iff_steps)]") == ["tag:sum-own-fields"]
#guard a273LineD "[certified decision on the curve: linDecide_spec]" == ["tag:curve"]
#guard a273LineD ("[unverified reading towerOf: f = g, compared at sample points]") ==
  ["unverified:towerOf"]
#guard (a273Grade ["read with the product r = s on the real branch",
    "[read with ProdBranch proved, not assumed, for the functions near z0 = 2 (T)]",
    "not elementary", "[certified decision: T on the parsed expression]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"
#guard (a273Grade ["elementary", "[certified: decision and antiderivative, T on the parsed expression]",
    "[antiderivative assembled by unverified code (a221Anti), not covered by a theorem]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: B]"

-- (a290)
#guard a273LineD ("[certified decision: the value of tDecideLX tDecide on the parsed " ++
  "expression: x an exponential step over that field (lx_core, hei_iff_steps)]") == []
#guard a273LineD ("[certified decision: each part decided by the reference function in the field " ++
  "of its own nodes (hei_iff_steps)]") == ["tag:sum-own-fields"]
#guard a273LineD ("[certified decision: the term x decided not elementary, over its field iff " ++
  "over the field of the sum (hei_iff_steps)]") == ["tag:sum-own-fields"]
#guard (a273Grade ["exponentials rewritten: x", "elementary",
    "[certified: decision and antiderivative, total integrator integrateTF on the rewritten " ++
      "integrand; this is the decision for the input as a function near z0 = 1/2 " ++
      "(Uni.FSR.lineS_real, Uni.FSR.lineSPt_spec)]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"
#guard (a273Grade ["exponentials rewritten: x", "elementary",
    "[certified: decision and antiderivative, total integrator integrateTF on the parsed " ++
      "expression; (Uni.FSR.lineS_real) no such point was checked here]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: D reading:normalizeS]"
#guard (a273Grade ["elementary", "[logarithmic part: residues grouped (logPartCheck)]",
    "[certified: decision and antiderivative, total integrator integrateTF on the parsed " ++
      "expression]"]).map (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"

/-! ### (a289) Checks of `a289Fuse` -/

#guard a289Fuse ["elementary", "[certified antiderivative: antiCheck_spec]",
    "[certified decision: antiCheck_elementary]"] ==
  ["elementary", "[certified antiderivative: antiCheck_spec]",
    "[certified decision: antiCheck_elementary]"]
#guard (a273Grade (a273Lines ["integrand = y, where y^2 = 5 + 3*x", "elementary; antiderivative:",
    "  (10/9 + 2/3*x)*y", "[certified antiderivative: antiCheck_spec]",
    "[certified decision: antiCheck_elementary]",
    "[certified antiderivative: GenAnti.R287.cert_real287 (RTB.CLI.a289Cert_spec), for the " ++
      "functions near z0 = 1/2: the expression root((3*x + 5), 2), as the function of its tree]",
    "[certified decision: GenAnti.R287.cert_real287 (RTB.CLI.a289Cert_spec), for the " ++
      "functions near z0 = 1/2: the germ]"])).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"
#guard (a273Grade (a273Lines ["elementary; antiderivative:", "  y",
    "[certified antiderivative: antiCheck_spec]",
    "[certified decision: antiCheck_elementary]"])).map
  (fun g ↦ a273Line g.grade g.reasons) ==
    some "[grade: D object:antiCheck_spec,object:antiCheck_elementary]"
-- a tag of another block (a part of a sum, deeper) is not completed
#guard (a289Fuse ["  [certified decision: kumFast_spec]",
    "[certified antiderivative: GenAnti.R287.cert_real287 (RTB.CLI.a289Cert_spec), for the " ++
      "functions near z0 = 1: the expression x]"]).head? ==
  some "  [certified decision: kumFast_spec]"
#guard ((a289Fuse ["[certified antiderivative: antiCheck_spec]",
    "[certified antiderivative: GenAnti.R287.cert_real287 (RTB.CLI.a289Cert_spec), for the " ++
      "functions near z0 = 1: the expression x]",
    "[certified decision: kumFast_spec]"]).map fun (l : String) ↦ a273LineD l) == [[], [], []]

end RTB.CLI
