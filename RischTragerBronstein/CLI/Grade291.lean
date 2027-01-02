import RischTragerBronstein.CLI.Grade273

/-!
# (a291, round 17) The grade after an audit of grade A: a last step that can only lower

`a273Grade` (`CLI/Grade273.lean`) reads the grade off the wording of the tags. An audit of the
answers it grades A (the tag signatures of the four benchmark modes, the statements of the
theorems cited, the code that emits each tag) found four places where the wording claims more
than the chain from the typed text to the verdict supports. `a291Lower` lowers those answers;
`a291Close` is `a273Close` with it. The races and hooks of the tool (`a286Beats`, `a289Wants`,
`a288Hook`) go on using `a273Grade`: nothing but the printed grade line (and the line that says
in words what a grade D assumes) changes, so no answer, verdict or timing changes.

The four gaps.

* **`gap:base-multiples`** (grade D). Many routes run a decider proved correct on an expression
  in which the arguments of `exp`, `sin`, `cos` are integer multiples `k·b` of one base `b`
  (`PE.toUP`, `PE.toTWP`, `PE.toUTrig`, `PE.toUTN`, `PE.toTE`, `PE.toTEsq`, `PE.toTT`,
  `PE.toUEpow/trig/ee/n/m`, `PE.trigNestUE`, `expXRead`). The base and the multiples are
  computed by the tool (`PE.rat?`, `PE.polyArg?`, `polyBase`, `polyRatio`, `PE.xMult?`: then
  the node of the decided expression is `exp(PE.ofPoly b)`, the normal form printed again, not
  the subtree typed; or `PE.scal`, `trigBasesOf`: a rational factor split off the typed argument,
  a lighter step of the same kind). No theorem and no proved checker relates that expression to the tree of the
  parser: the tags say "on the expression with exp(k*b) the k-th power of exp(b)" (which
  `a273ExpPow` counts as "on the parsed expression") or "on the parsed expression" outright
  (`asDep`, `shDecide` on `PE.trigNestUE`; the deciders of `Uni.UT`, `Uni.UTN`, `Uni.TE`). The
  routes of a285, a287, a289, a290 and a277 prove exactly this step (`GenAnti.T285.rd_spec`,
  `Uni.R290.rd_spec`, `Uni.FSR.fv_normalizeS`) and say so in their tag; an answer with such a
  tag is not lowered. Recognised by the wording of the line `integrand = …` and of the tags
  (`a291Mult`), unless a tag of the answer proves the reading at a point (`a291ReadPt`).
* **`gap:curve-by-tool-arithmetic`** (grade D). The tags `kumDecide_spec … on the input tree`,
  `ratRad_spec … on the input tree`, `kum_ratSub_anti on the input tree`: the theorem is about
  the tree `PE.toEEy` (every radical written `y`) on the curve `y^n = P(x)`, and `P` is the
  normal form of the typed radicand computed by `PE.rat?`. When the check `uRadOK` passes the
  tool runs `Uni.uRun` on `PE.toUE` of the parse instead and the tag says so (not lowered); the
  front ends over a tower (`frontSqrtAuto_sound`, …) compare `PE.toSE` of the input with the
  tree decided (not lowered).
* **`gap:value-not-proved`** (grade D). A tag that says itself that the value printed is not
  the value of the function its theorem speaks of (`Uni.KR221.projTrace`: "the equality of this
  value with its value is not proved").
* **`anti-in-display-only`** (grade B, or one more reason of a grade C or D; found by a289).
  `a273AntiOK` reads every line of the answer, so a tag `[certified antiderivative: …]` inside a
  display block (`a259Prefer`: the answer of the tool "by its own substitutions and readings,
  which no theorem relates to the input") or inside the answer for the other value of a radical
  (`branch where …`) counted as an antiderivative certified for the input. Now only the lines
  in scope count (`a291Keep`).

`a291Lower_le`: the grade never goes up. `a291Close_spec`: an answer with a verdict line still
ends with one grade line.
-/

namespace RTB.CLI

/-- The lines of the answer with their indentation, without the lines under a display or branch
opener (`a273Scope` keeps the same lines, without indentation). -/
def a291Keep (ls : List String) : List String :=
  (ls.foldl (fun (st : List String × Bool) (l : String) ↦
    if a273Indent l == 0 then
      (l :: st.1, l.startsWith a273DisplayOpener || l.startsWith a273BranchOpener)
    else if st.2 then st else (l :: st.1, st.2)) ([], false)).1.reverse

/-- The wordings by which the line `integrand = …` or a `[certified …]` tag says that the
expression decided has the arguments of its exponentials, sines or cosines written as multiples
of a base computed by the tool. -/
def a291Mult : List String :=
  ["the multiples of", "the powers of exp(", "an expression in the exponentials of",
    "exp(k*", "exp(k x)", "exp(i k b)", "the k-th power of", "read through t = exp(i",
    "read through t_j = exp(i", "/(2i)", "read with u = tan(", "read with t = tan(",
    "read with w = x^2", "the multiples k u", "the sine and the cosine of x",
    "sines and cosines of", "S = sin u, C = cos u", "for g(sin x) cos x"]

/-- The wordings by which a tag says that the reading of the typed tree is proved at a rational
point by a structural checker: `a290Tag` (`Uni.R290.read_real`), the tags of a285, a287, a289
(`GenAnti.T285.cert_real`, `R285.cert_realR`, `R287.cert_real287`), a277 (`Uni.FSR.lineSPt_spec`,
`line2Pt_spec`), a228 (`Uni.HR.read_real` with `Uni.HR.feq`). -/
def a291ReadPt : List String :=
  ["the read expression is, on a neighbourhood of z0", "as the function of its tree",
    "for the input as a function near z0", "the reading proved, not only sampled"]

/-- A line that announces a reading through multiples of a base. (a295: the antiderivative
line of `a239ExactPE` is no longer counted here, see `a291AntiRdLine`.) -/
def a291MultLine (l : String) : Bool :=
  (l.startsWith "integrand = " || l.startsWith "[certified") &&
    a291Mult.any fun (p : String) ↦ a273Has l p

/-- (a295) `a239ExactPE`: an antiderivative of the expression read through Euler's formulas by
`PE.trigNestUE`, its tag saying "on the parsed expression". a291 counted this line as a reading
of the *decision* through multiples (grade D); it says nothing of the decision (`nestDecide`,
`nestXDecide` decide the structural image `PE.toNE` of the input). What it shows is that the
antiderivative is certified for the reading only: the answer loses its certified antiderivative
(grade B, reason `anti-in-reading-only`), as for an antiderivative certified in a display. -/
def a291AntiRdLine (l : String) : Bool :=
  l.startsWith "antiderivative" && a273Has l "(in the reading through t = exp(i*a)"

/-- A tag of the answer proves its reading at a rational point (`a291ReadPt`). -/
def a291Pt (sc : List String) : Bool :=
  sc.any fun (l : String) ↦ l.startsWith "[" &&
    a291ReadPt.any fun (p : String) ↦ a273Has l p

/-- A tag of a decision or an antiderivative on the tree in `x`, `y` of a curve `y^n = P(x)`
(`PE.toEEy`: every radical written `y`), `P` the normal form of the typed radicand computed by
the tool (`PE.rat?`), when `Uni.uRun` does not take the expression itself (`uRadOK`, `ratRadU`
fail: then the tag would be `uRun_spec … on the input expression`). -/
def a291CurveLine (l : String) : Bool :=
  l.startsWith "[certified" && a273Has l "on the input tree" &&
    (a273Has l "kumDecide_spec" || a273Has l "ratRad_spec" || a273Has l "kum_ratSub_anti")

/-- The new reasons for grade D of an answer (`sc`: its lines in scope). -/
def a291D (sc : List String) : List String :=
  let pt := a291Pt sc
  (if sc.any a291MultLine && !pt then ["gap:base-multiples"] else []) ++
  (if sc.any a291CurveLine && !pt then ["gap:curve-by-tool-arithmetic"] else []) ++
  (if sc.any fun (l : String) ↦ l.startsWith "[certified" && a273Has l "is not proved"
    then ["gap:value-not-proved"] else [])

/-- The rank of a grade: A 0, B 1, C 2, D 3. -/
def G273.rank : G273 → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3

/-- The reasons of a grade C that are not names of hypotheses. -/
def a291Extras : List String :=
  ["noanti", "abandoned", "anti-in-display-only", "anti-in-reading-only"]

/-- **The grade lowered**: `g` is the grade of `a273GradeOf` for the lines `ls`. -/
def a291Lower (ls : List String) (g : Grade273) : Grade273 :=
  let dNew := a291D (a273Scope ls)
  -- an elementary answer whose only certified antiderivative is under a display or branch
  let lostD := !g.neg && a273AntiOK ls && !a273AntiOK (a291Keep ls)
  -- (a295) the antiderivative certified for the reading through Euler's formulas only
  let lostE := !g.neg && a273AntiOK ls && (a273Scope ls).any a291AntiRdLine &&
    !a291Pt (a273Scope ls)
  let lost := lostD || lostE
  let lostR := (if lostD then ["anti-in-display-only"] else []) ++
    (if lostE then ["anti-in-reading-only"] else [])
  if !dNew.isEmpty then
    match g.grade with
    | .D => ⟨g.neg, .D, g.reasons ++ dNew ++ lostR⟩
    | .C => ⟨g.neg, .D, dNew ++
        ((g.reasons.filter fun (r : String) ↦ !a291Extras.contains r).map fun (h : String) ↦
          "hyp:" ++ h) ++ (g.reasons.filter fun (r : String) ↦ a291Extras.contains r) ++ lostR⟩
    | .B => ⟨g.neg, .D, dNew ++ ("noanti" :: g.reasons)⟩
    | .A => ⟨g.neg, .D, dNew ++ lostR⟩
  else if lost then
    match g.grade with
    | .A => ⟨g.neg, .B, lostR⟩
    | _ => ⟨g.neg, g.grade, g.reasons ++ lostR⟩
  else g

/-- **The grade only goes down.** -/
theorem a291Lower_le (ls : List String) (g : Grade273) :
    g.grade.rank ≤ (a291Lower ls g).grade.rank := by
  unfold a291Lower
  dsimp only
  (repeat' split) <;> simp_all [G273.rank]

/-- The verdict side is not changed. -/
theorem a291Lower_neg (ls : List String) (g : Grade273) : (a291Lower ls g).neg = g.neg := by
  unfold a291Lower
  dsimp only
  (repeat' split) <;> rfl

/-- The grade of the final lines of an answer, after the audit. -/
def a291Grade (ls : List String) : Option Grade273 := (a273Grade ls).map (a291Lower ls)

/-- **What the new reasons assume, said in words**: one line per gap, in the form of a259's
tags, so that no answer is graded D without saying why in its text. -/
def a291Generic (g : Grade273) : List String :=
  (if g.reasons.contains "gap:base-multiples" then
    ["[unverified reading: the theorems named are applied to an expression in which the " ++
      "arguments of exp, sin, cos are integer multiples k*b of a base b; the base and the " ++
      "multiples are computed by the tool (normal forms of rational functions: PE.rat?, " ++
      "polyBase, polyRatio, with the node decided the exp, sin or cos of the normal form of " ++
      "b; or a rational factor split off the typed argument: PE.scal, trigBasesOf); no " ++
      "theorem and no proved checker relates that expression to " ++
      "the typed one here (Uni.R290.rd with Uni.R290.read_real, or GenAnti.T285.rd, would)]"]
   else []) ++
  (if g.reasons.contains "gap:curve-by-tool-arithmetic" then
    ["[unverified reading: the theorem named is about the tree in x and y of a curve " ++
      "y^n = P(x), every radical of the input written y; P is the normal form of the typed " ++
      "radicand computed by the tool (PE.rat?), and no theorem and no proved checker relates " ++
      "it to the typed radicand here (Uni.uRun on the expression itself, after the check " ++
      "uRadOK, or GenAnti.R287.cert_real287 would)]"]
   else []) ++
  (if g.reasons.contains "gap:value-not-proved" then
    ["[unverified reading: the tag says that the value printed is not the value of the " ++
      "function of the theorem it names; the verdict is that of the function evaluated]"]
   else []) ++
  (if g.reasons.contains "anti-in-display-only" then
    ["[the antiderivative shown is certified only for the reading of the display block or " ++
      "of the other branch, not for the input]"]
   else []) ++
  (if g.reasons.contains "anti-in-reading-only" then
    ["[the antiderivative shown is certified only for the expression read through " ++
      "t = exp(i*a) (PE.trigNestUE: the base and the multiples of the arguments computed by " ++
      "the tool), not for the input]"]
   else [])

/-- **The last step before printing**, after the audit: as `a273Close`, with the grade of
`a291Grade` and the lines of `a291Generic`. -/
def a291Close (ls : List String) : List String :=
  let r := a273Lines ls
  match a273Grade r with
  | some g0 =>
    let g := a291Lower r g0
    r ++ a273Generic g ++ a291Generic g ++ [a273Line g.grade g.reasons]
  | none => r

/-- **An answer with a verdict line ends with its grade line**, which is not above the grade of
`a273Grade`. -/
theorem a291Close_spec (ls : List String) (l : String) (hl : l ∈ a273Lines ls)
    (hv : a259IsVerdict l = true) :
    ∃ g0 g : Grade273, a273Grade (a273Lines ls) = some g0 ∧ g0.grade.rank ≤ g.grade.rank ∧
      a291Close ls =
        a273Lines ls ++ a273Generic g ++ a291Generic g ++ [a273Line g.grade g.reasons] := by
  obtain ⟨g0, hg0, -⟩ := a273Close_spec ls l hl hv
  exact ⟨g0, a291Lower (a273Lines ls) g0, hg0, a291Lower_le _ _, by simp [a291Close, hg0]⟩

/-- An answer without a verdict line gets no grade line. -/
theorem a291Close_noVerdict (ls : List String)
    (h : (a273Lines ls).any a259IsVerdict = false) : a291Close ls = a273Lines ls := by
  have h2 : (a273Lines ls).find? a259IsVerdict = none := by
    rw [List.find?_eq_none]
    intro x hx hv
    have := List.any_eq_true.mpr ⟨x, hx, hv⟩
    rw [h] at this
    exact absurd this (by simp)
  simp [a291Close, a273Grade, h2]

/-! ### Checks (evaluated at compile time) -/

private def a291G (ls : List String) : Option String :=
  (a291Grade ls).map fun (g : Grade273) ↦ a273Line g.grade g.reasons

-- a tag on the parsed expression, no reading: unchanged
#guard a291G ["integrand = x", "not elementary",
  "[certified decision: the value of uDecideS on the parsed expression]"] == some "[grade: A]"
-- the multiples of a base, by the wording of the tag
#guard a291G ["integrand = exp(2*x), an expression in the powers of exp(x)", "not elementary",
  "[certified decision: the value of uDecideCMu6 on the expression with exp(k*x) the k-th " ++
    "power of exp(x): (uDecideCMu6_spec)]"] == some "[grade: D gap:base-multiples]"
-- by the wording of the integrand line alone, the tag saying "on the parsed expression"
#guard a291G ["integrand = sin(2*x)/x, an expression in the sines and the cosines of the " ++
    "multiples of x", "not elementary",
  "[certified decision: the value of tDecide on the parsed expression (tDecide_spec)]"] ==
  some "[grade: D gap:base-multiples]"
-- the same reading proved at a point by a290's checker: unchanged
#guard a291G ["integrand = sin(x)*sin(cos(x)), read with sin a = (t - 1/t)/(2i), t = exp(i*a)",
  "not elementary",
  "[certified decision: the value of tqChain on the read expression (tqChain_ok); for the " ++
    "functions near z0 = 1/2: the read expression is, on a neighbourhood of z0, the function " ++
    "of the integrand printed above]"] == some "[grade: A]"
-- a hypothesis already stated: D, the hypothesis kept
#guard a291G ["integrand = 2^x*exp(2*x), an expression in the powers of exp(x)", "not elementary",
  "[certified decision: the value of T on the parsed expression]",
  "[the constants log(2): a hypothesis of those theorems; Schanuel's theorem]"] ==
  some "[grade: D gap:base-multiples,hyp:Schanuel]"
-- an antiderivative certified in the display block only
#guard a291G ["integrand = x", "elementary",
  "[certified decision: the value of linR2 on the parsed expression]",
  "(the answer of the tool by its own substitutions and readings, which no theorem relates " ++
    "to the input, shown for its display:)",
  "  elementary; antiderivative:", "    y",
  "  [certified antiderivative: antiCheckR_elementary]"] ==
  some "[grade: B anti-in-display-only]"
#guard (a273Grade ["integrand = x", "elementary",
  "[certified decision: the value of linR2 on the parsed expression]",
  "(the answer of the tool by its own substitutions and readings, which no theorem relates " ++
    "to the input, shown for its display:)",
  "  elementary; antiderivative:", "    y",
  "  [certified antiderivative: antiCheckR_elementary]"]).map
  (fun g ↦ a273Line g.grade g.reasons) == some "[grade: A]"
-- an antiderivative certified at the top level: unchanged
#guard a291G ["integrand = x", "elementary; antiderivative:", "  y",
  "[certified: decision and antiderivative, T on the parsed expression]"] == some "[grade: A]"
-- a sum of parts, each with its certified antiderivative: unchanged
#guard a291G ["part 1: x: elementary", "  [certified antiderivative: T on the parsed expression]",
  "elementary", "[certified decision: T on the parsed expression]"] ==
  (a273Grade ["part 1: x: elementary", "  [certified antiderivative: T on the parsed expression]",
    "elementary", "[certified decision: T on the parsed expression]"]).map
    (fun g ↦ a273Line g.grade g.reasons)
-- a tag that says its value is not that of its theorem
#guard a291G ["integrand = x", "not elementary",
  "[certified decision: found by Uni.KR221.projTrace on the parsed expression (the equality " ++
    "of this value with its value is not proved)]"] == some "[grade: D gap:value-not-proved]"
-- the text of an answer of grade D says why
#guard (a291Close ["integrand = exp(2*x), an expression in the powers of exp(x)", "not elementary",
  "[certified decision: the value of T on the expression with exp(k*x) the k-th power of " ++
    "exp(x)]"]).length == 5
-- the base of a sine read through a change of variable computed by the tool
#guard a291G ["integrand = sin(1*1/(x)), read with u = 1*1/(x): x = 1/u, S = sin u, C = cos u, " ++
    "then t = tan(u/2)", "not elementary",
  "[certified decision: the value of subTXG on the parsed expression (subTXG_spec)]"] ==
  some "[grade: D gap:base-multiples]"
-- the curve of a radical by the arithmetic of the tool
#guard a291G ["integrand = y, where y^3 = 1 + 2*x^2 + x^4", "not elementary",
  "[certified decision: kumDecide_spec (certificates found by the tool, run by KumCert.run), " ++
    "on the input tree]"] == some "[grade: D gap:curve-by-tool-arithmetic]"
#guard a291G ["integrand = 1*1/(y), where y^2 = 1 + x^3", "not elementary",
  "[certified decision: uRun_spec (one radical; certificates found by the tool, run by uRun), " ++
    "on the input expression]"] == some "[grade: A]"
#guard a291G ["integrand = 0 + (1) sqrt(log(x))", "not elementary",
  "[certified decision: frontSqrtAuto_sound, on the input tree]"] == some "[grade: A]"
#guard a291Close ["unsupported: x"] == ["unsupported: x"]
-- (a295) a structural decision with an antiderivative certified for the Euler reading only:
-- B, not D
#guard a291G ["integrand = cos(sin(x))*cos(x), read with u = sin(x)", "elementary",
  "[certified decision: the value of nestDecide on the parsed expression (nestDecide_spec)]",
  "antiderivative (in the reading through t = exp(i*a), i = root(-1, 2), of the sines and " ++
    "cosines) = F",
  "[certified antiderivative: Uni.NZ222.epCert_anti on the parsed expression]"] ==
  some "[grade: B anti-in-reading-only]"
-- the same line under a decision through multiples: D as before, the new reason added
#guard a291G ["integrand = sin(2*x), an expression in the sines and the cosines of the " ++
    "multiples of x", "elementary",
  "[certified decision: the value of tDecide on the parsed expression (tDecide_spec)]",
  "antiderivative (in the reading through t = exp(i*a), i = root(-1, 2), of the sines and " ++
    "cosines) = F",
  "[certified antiderivative: Uni.NZ222.epCert_anti on the parsed expression]"] ==
  some "[grade: D gap:base-multiples,anti-in-reading-only]"

end RTB.CLI
