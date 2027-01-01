import RischTragerBronstein.CLI.TowerK288
import RischTragerBronstein.Mixed.ChebAnti293

/-!
# (a293, round 17) Antiderivatives for three routes that answered "elementary" without one

An answer of the tool with the verdict "elementary" and no certified antiderivative is completed
here, after it is known, when the parsed input is in the class of one of three theorems. Each is
the constructive form of the route that decides such inputs; none searches, none differentiates
a candidate and compares.

* `a293Mob` — an expression in `x` and one radical `w = root((αx + β)/(γx + δ), k)`
  (`Uni.uDecideMob`): the reading in `w` is a rational function `A/D` of `w`
  (`Uni.Mob293.mobRatCert`), and `∫ (A/D)(w) dw` by the library's rational integrator, read at
  `w`, is an antiderivative (`Uni.Mob293.mobRat_anti`).
* `a293Cheb` — a Chebyshev binomial `c x^M (a + b xⁿ)^(R/q)` with `(M+1)/n` or `(M+1)/n + R/q`
  an integer (`Uni.chebDecide`, one radical in `u = xⁿ`): the same with `w = x^g · root(a + b xⁿ, q)`
  (`Uni.Cheb293.chebRatCert`, `Uni.Cheb293.chebRat_anti`).
* `a293Line` — an expression in `x`, `exp`, `log` whose tower is certified (`frontOK`): the total
  integrator `Front.integrateTF` (`integrateTF_some_nat`), which the modes `--ref` and `--nocert`
  did not run. With `--nocert` the pieces are printed by `ADW.render` (no log-part proposal).

`a293Hook` (`Main.lean`, before the grade line, in the four modes):

* an answer "elementary" that has no certified antiderivative and is of grade B: the lines of
  the antiderivative and its tag are appended;
* the same of grade C or D, when `a293Mob` or `a293Cheb` applies: replaced by the answer of this
  file (decision and antiderivative on the parsed expression; the `[total class: ` lines kept);
  when only `a293Line` applies its lines are appended and the grade is unchanged;
* an answer "not elementary" (of any grade) on which `a293Mob` or `a293Cheb` applies: nothing is
  replaced, the line `[a293 disagreement: …]` is appended (one of the two is wrong);
* an answer "elementary" of grade A: unchanged, nothing is run;
* anything else: unchanged. `RTB_A293=0` switches the hook off; `RTB_MS293` (1500) is the clock
  of `a293Line`.

**Printing.** For `a293Mob` and `a293Cheb` the polynomials shown are polynomials of a theorem:
the fractions of `CPoly.integrateRational A D` in lowest terms when `Uni.Mob293.redOK` accepts
them (`mobRat_anti_red`, `chebRat_anti_red`; the head line says so), else those of
`integrateRational` (`mobRat_anti`, `chebRat_anti`). What is not proved there is the writing of
a list of coefficients as text (`polyStr`, the replacement of the letter `x` by `w` or `a`),
the writing of `w` (`PE.str`) and the reading convention of the line "sum over the roots a of
s of (r)/(s′) * log(w - a)". For `a293Line` the theorem speaks of the value `ADW` of
`integrateTF`; its text is made by `ADW.render`/`ADW.renderL`, for which there is no theorem.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front CPoly

/-- `p/g`, `q/g` for the monic gcd `g` (`(p, q)` itself when `p` is zero or the gcd is). No
theorem is needed about it: the result is used only if `Uni.Mob293.redOK` accepts it. -/
def a293Low (p q : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  if CPoly.isZero p then (p, q) else
  let g := qgcd p q
  if CPoly.isZero g then (p, q) else (qdiv p g, qdiv q g)

/-- **The polynomials shown for `∫ A/D`**: `(gn', gd', Q, r', s', checked)`. The fractions of
`CPoly.integrateRational A D` in lowest terms when `Uni.Mob293.redOK` accepts them
(`checked = true`: the polynomials of `ratVar_anti_red`), else those of `integrateRational`
itself (the polynomials of `ratVar_anti`). -/
def a293Polys (A D : CPoly ℚ) :
    CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ × CPoly ℚ × Bool :=
  let I := CPoly.integrateRational A D
  let g := a293Low I.gn I.gd
  let l := a293Low I.r I.s
  if Uni.Mob293.redOK A D g.1 g.2 l.1 l.2 then (g.1, g.2, I.Q, l.1, l.2, true)
  else (I.gn, I.gd, I.Q, I.r, I.s, false)

/-- The text of `gn'(v)/gd'(v) + Q(v) + ∑_{s'(a) = 0} r'(a)/s'′(a) log(v - a)` (`polyStr` for
each polynomial; zero terms are left out), and whether the polynomials are the checked ones. -/
def a293RatStr (v : String) (A D : CPoly ℚ) : String × Bool :=
  let (gn, gd, Q, r, s, ok) := a293Polys A D
  let pv := fun (q : CPoly ℚ) ↦ (polyStr (CPoly.trim q)).replace "x" v
  let pa := fun (q : CPoly ℚ) ↦ (polyStr (CPoly.trim q)).replace "x" "a"
  let gS : List String := if CPoly.isZero gn then [] else ["(" ++ pv gn ++ ")/(" ++ pv gd ++ ")"]
  let qS : List String := if CPoly.isZero Q then [] else [pv Q]
  let lS : List String := if CPoly.isZero r then [] else
    ["sum over the roots a of " ++ pa s ++ " of (" ++ pa r ++ ")/(" ++
      pa (CPoly.deriv s) ++ ") * log(" ++ v ++ " - a)"]
  let ts := gS ++ qS ++ lS
  (if ts.isEmpty then "0" else " + ".intercalate ts, ok)

/-- The head line of the antiderivative. -/
def a293Head (w : String) (ok : Bool) : String :=
  s!"antiderivative, with w = {w}, " ++
    (if ok then "the polynomials accepted by Uni.Mob293.redOK (lowest terms):"
     else "the polynomials of CPoly.integrateRational (not reduced):")

/-- What the two theorems with a rational integrator say, for the tags. -/
def a293How : String :=
  "the integrand is (A/D)(w) w' by the reading of the route, A/D = (gn/gd + Q)' + r/s by " ++
    "Hermite's reduction (CPoly.integrateRational, rationalCheck_integrateRational), the sum " ++
    "over the roots of s by hasElementaryIntegral_rootSum; in every differential field of " ++
    "characteristic zero with x' = 1 and a value of the radical; no search; the polynomials " ++
    "shown are those of the theorem, by ratVar_anti_red when redOK accepts the lowest terms, " ++
    "else those of integrateRational; only the writing of polynomials and of w as text is " ++
    "not proved)]"

/-- The tags of `a293Mob`. -/
def a293MobTagA : String :=
  "[certified antiderivative: Uni.Mob293.mobRat_anti on the parsed expression (the radical w " ++
    "of a Moebius transformation of x as the variable, mobSig_val, mob_alg: " ++ a293How
def a293MobTagE : String :=
  "[certified: decision and antiderivative, Uni.Mob293.mobRat_elementary, mobRat_anti on the " ++
    "parsed expression (the radical w of a Moebius transformation of x as the variable, " ++
    "mobSig_val, mob_alg: " ++ a293How

/-- The tags of `a293Cheb`. -/
def a293ChebTagA : String :=
  "[certified antiderivative: Uni.Cheb293.chebRat_anti on the parsed expression (a Chebyshev " ++
    "binomial read in u = x^n, then in the radical w of a Moebius transformation of u, " ++
    "chebOK1, chebOK2, cheb_id, Uni.Mob293.mobRat_anti for the derivation d/du: " ++ a293How
def a293ChebTagE : String :=
  "[certified: decision and antiderivative, Uni.Cheb293.chebRat_elementary, chebRat_anti on " ++
    "the parsed expression (a Chebyshev binomial read in u = x^n, then in the radical w of a " ++
    "Moebius transformation of u, chebOK1, chebOK2, cheb_id, Uni.Mob293.mobRat_anti for the " ++
    "derivation d/du: " ++ a293How

/-- **One radical of a Möbius transformation of `x`**: the lines of the antiderivative (without
the tag). -/
def a293Mob (ue : Uni.UE) : Option (List String) :=
  ue.nodes.eraseDups.findSome? fun (n : Uni.UE) ↦
    match n with
    | .root k a₀ =>
      (Uni.Mob293.mobRatCert k a₀ ue).map fun (AD : CPoly ℚ × CPoly ℚ) ↦
        let t := a293RatStr "w" AD.1 AD.2
        [a293Head (ueToPE n).str t.2, "  " ++ t.1]
    | _ => none

/-- **A Chebyshev binomial with one radical in `u = xⁿ`**: the lines of the antiderivative. -/
def a293Cheb (ue : Uni.UE) : Option (List String) :=
  (Uni.Cheb293.chebRatCert ue).map fun (r : Uni.ChebPlan × CPoly ℚ × CPoly ℚ) ↦
    let y := (ueToPE r.1.r).str
    let w := if r.1.g == 0 then y else s!"x^({r.1.g})*{y}"
    let t := a293RatStr "w" r.2.1 r.2.2
    [a293Head w t.2, "  " ++ t.1]

/-- The answer of the two routes with a rational integrator: the lines and the two tags
(antiderivative alone; decision and antiderivative). -/
def a293Rat (p : PE) : Option (List String × String × String) := do
  let ue ← p.toUE
  match a293Mob ue with
  | some ls => pure (ls, a293MobTagA, a293MobTagE)
  | none => (a293Cheb ue).map fun (ls : List String) ↦ (ls, a293ChebTagA, a293ChebTagE)

/-- `ADW.render` (`Mixed/FrontIntegrate.lean`) prints the polynomial of a sum over roots of the
base line in `x` ("sum over the roots a of 1 + 1*x^2 of …"); here it is printed in `a`, the
variable of the sum: in each segment between "sum over the roots a of " and " of (" the letter
`x` is replaced. Text only. -/
def a293FixBase (l : String) : String :=
  if !l.startsWith "base (rational in x): " then l else
  match l.splitOn "sum over the roots a of " with
  | [] => l
  | h :: rest => "sum over the roots a of ".intercalate (h :: rest.map fun (c : String) ↦
      match c.splitOn " of (" with
      | [] => c
      | hd :: tl => " of (".intercalate (hd.replace "x" "a" :: tl))

/-- **The total integrator over the line** on the parsed expression: the lines of an answer
"elementary" (`plain`: the pieces by `ADW.render`, without the log-part proposal). -/
def a293Line (p : PE) (plain : Bool) : Option (List String) := do
  let e ← p.toEE
  if Uni.EXSN.heavyTowerDen (Uni.UE.ofEE e) then none
  if h : frontOK [0, -1] e = true then
    match integrateTF [0, -1] e h with
    | none => none
    | some w =>
      -- the hypothesis `nodesOK` of `integrateTF_some_nat`
      if !nodesOK [0, -1] e then none
      else some ("tower of the parsed expression:" :: nodesRender e ++
        "antiderivative = sum of the pieces:" ::
          (if plain then
            (ADW.render (lineC [0, -1]) (ksOf (lineC [0, -1]) e) (boundTF [0, -1] e h) _ w).map
              a293FixBase
          else
            ADW.renderL (lineC [0, -1]) (ksOf (lineC [0, -1]) e) (boundTF [0, -1] e h) 12 _ w) ++
        ["[certified antiderivative: the total integrator integrateTF on the parsed " ++
          "expression (integrateTF_some_nat; no search; the printing of the pieces is not " ++
          "proved)]"])
  else none

/-- The line of a disagreement. -/
def a293Dis : String :=
  "[a293 disagreement: Uni.Mob293.mobRat_elementary or Uni.Cheb293.chebRat_elementary proves " ++
    "the parsed expression elementary; one of the two decisions is wrong]"

/-- The state of the answer: `none` — nothing to do; `some (neg, g)` — one verdict line
(`neg`: "not elementary"), of grade `g`, and no certified antiderivative if positive. -/
def a293Wants (lines : List String) : Option (Bool × G273) :=
  let r := a273Lines lines
  match r.filter a259IsVerdict with
  | [v] =>
    let neg := v.startsWith "not elementary"
    match a273Grade r with
    | some g =>
      if neg then some (true, g.grade)
      else if g.grade == .A then none
      else if g.grade == .B || g.reasons.contains "noanti" then some (false, g.grade)
      else none
    | none => none
  | _ => none

/-- **The merge** with the answer `(ls, tagA, tagE)` of a route with a rational integrator. -/
def a293Merge (p : PE) (st : Bool × G273) (ls : List String) (tagA tagE : String)
    (lines : List String) : List String :=
  if st.1 then lines ++ [a293Dis]
  else if st.2 == .B then lines ++ ls ++ [tagA]
  else [s!"integrand = {p.str}", "elementary"] ++ ls ++ [tagE] ++
    lines.filter fun (l : String) ↦ l.startsWith "[total class: "

/-- **The hook** (`Main.lean`, `answer`, before the grade line): the lines of the answer, and
`true` when `a293Line` was abandoned and still runs in its thread. -/
def a293Hook (limit plain : Bool) (s : String) (lines : List String) :
    IO (List String × Bool) := do
  if (← IO.getEnv "RTB_A293") == some "0" then return (lines, false)
  if (s.splitOn " where ").length != 1 then return (lines, false)
  match a293Wants lines with
  | none => return (lines, false)
  | some st =>
    match parse s with
    | .error _ => return (lines, false)
    | .ok p =>
      match a293Rat p with
      | some (ls, tagA, tagE) => return (a293Merge p st ls tagA tagE lines, false)
      | none =>
        if st.1 then return (lines, false)
        let ms := ((← IO.getEnv "RTB_MS293").bind String.toNat?).getD 1500
        let r ← if limit then a288Limit ms (fun _ ↦ a293Line p plain)
          else pure (some (a293Line p plain))
        match r with
        | none => return (lines, true)
        | some none => return (lines, false)
        | some (some ls) => return (lines ++ ls, false)

/-! ### The grades of the forms of this file -/

#guard (a273Grade ["integrand = 1*1/((x*x + 2)*root((x + 1), 2))", "elementary",
    "[certified decision: the value of uDecideMob on the parsed expression (uDecideMob_spec)]",
    a293Head "root((x + 1), 2)" true, "  w", a293MobTagA]).map (·.grade) == some .A
#guard (a273Grade ["integrand = x", "elementary", a293Head "root(x, 2)" false,
    "  w", a293MobTagE]).map (·.grade) == some .A
#guard (a273Grade ["integrand = x", "elementary", a293Head "root(x, 2)" false,
    "  w", a293ChebTagE]).map (·.grade) == some .A
#guard (a273Grade ["integrand = x", "elementary",
    "[certified decision: the value of chebDecide on the parsed expression (chebDecide_spec)]",
    a293Head "root(x, 2)" false, "  w", a293ChebTagA]).map (·.grade) == some .A
#guard (a273Grade ["integrand = x", "elementary",
    "[certified decision: the value of uDecideS on the parsed expression (uDecideS_spec)]",
    "tower of the parsed expression:", "antiderivative = sum of the pieces:",
    "base (rational in x): ((1/2)*x^2)",
    "[certified antiderivative: the total integrator integrateTF on the parsed " ++
      "expression (integrateTF_some_nat; no search; the printing of the pieces is not " ++
      "proved)]"]).map (·.grade) == some .A
#guard (a273Grade ["integrand = x", "not elementary", "[certified decision: T on the parsed " ++
    "expression]", a293Dis]).map (·.grade) == some .D

/-! ### The two certificates on examples -/

#guard ((parse "1/((x^2+2) sqrt(x+1))").toOption.bind fun (p : PE) ↦ a293Rat p).isSome
#guard ((parse "x*root((3*x+3)/(-1*x+1),4)").toOption.bind fun (p : PE) ↦ a293Rat p).isSome
#guard ((parse "x/sqrt(3x^2+1)").toOption.bind fun (p : PE) ↦ a293Rat p).isSome
#guard ((parse "1/cbrt(3*x^3+7)").toOption.bind fun (p : PE) ↦ a293Rat p).isSome
#guard (a293RatStr "w" [1] [1, 0, 1]) ==
  ("sum over the roots a of 1 + a^2 of (1)/(2*a) * log(w - a)", true)
#guard (a293RatStr "w" [0, 0, 1] [1]) == ("1/3*w^3", true)
#guard (a293RatStr "w" [1] [0, 0, 1]).2
#guard ((parse "sqrt(x^3+1)").toOption.bind fun (p : PE) ↦ a293Rat p).isNone
#guard ((parse "x*exp(x)").toOption.bind fun (p : PE) ↦ a293Line p true).isSome
#guard ((parse "exp(x)/x").toOption.bind fun (p : PE) ↦ a293Line p true).isNone
#guard a293FixBase ("base (rational in x): (1*x) + sum over the roots a of 1 + 1*x^2 of (1)/" ++
    "(2*a) * log(x - a)") == "base (rational in x): (1*x) + sum over the roots a of 1 + 1*a^2 " ++
    "of (1)/(2*a) * log(x - a)"

end RTB.CLI
