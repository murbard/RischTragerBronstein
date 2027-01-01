import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.CLI.Verdict259

/-!
# (a286) Robustness: a size gate before every route

Many routes of the tool, and many functions of the library under them, write an integer power
`tᵏ` as a chain of `k` multiplications and read it by structural recursion, the multiple angle
`sin(k a)` as a tree of `2ᵏ` nodes, a radical of index `n` beside another as a power of a
radical of index `lcm`. With `k` a number of the input, or the ratio of two exponents of the
input, the tool aborted (stack overflow: `Uni.depPowU` under `normDep`, `Uni.UT.upow`,
`Curves.MT.Front.EE.pow`, `Uni.TE.sig`, …), or allocated gigabytes within a second
(`sin(30*x)`, `x^(1/100000)`, `2^(100000000*x)`, `x^x^x^…`).

This module is **refusing code only**: `a286Gate` reads the input string, and the parsed
expression when it parses, and returns a refusal (`unsupported: …`) or nothing. No verdict is
produced here, and no theorem is involved; `a286Gate_noVerdict` says that a refusal of the gate
has no verdict line. The gate measures, each against a bound of `Lim286`:

* the length of the input, and the exponent of a number in scientific notation;
* the number of nodes of the parsed tree (counted with an early exit, so that the count itself
  is cheap on `((x^10000)^10000)^10000`), and the nesting of exponentials, logarithms, radicals
  and trigonometric functions;
* for the exponentials: the arguments that are rational multiples `q · a` of one expression `a`
  (`PE.key286`) are multiples of a common measure, and the largest multiple is bounded (the
  exponent ratio); an argument with the logarithm of a constant (`c^(k x)`) has `k` bounded;
* for the sines and cosines: the same ratio for proportional arguments (one multiple alone is
  not bounded here: the routes that would write `sin(k a)` out in `sin a`, `cos a` are bounded
  where they do it, `PE.trigMax286` in `CLI/Parse.lean` and `CLI/Class236.lean`);
* the least common multiple of the indices of the radicals.

`a286Risky` is the weaker test that decides whether the input is answered in a child process
(`Main.lean`): the same measures against a tenth or less of the bounds, a number of four
digits or more, a long input.
-/

namespace RTB.CLI

/-- The bounds of the gate (defaults; `Main.lean` reads the environment variables
`RTB_RATIO286`, `RTB_TRIG286`, `RTB_ROOT286`, `RTB_NEST286`, `RTB_NODES286`, `RTB_LEN286`). -/
structure Lim286 where
  /-- characters of the input -/
  len : ℕ := 100000
  /-- digits of the exponent of a number in scientific notation -/
  sci : ℕ := 3
  /-- nodes of the parsed tree -/
  nodes : ℕ := 200000
  /-- nesting of exponentials, logarithms, radicals, sines, cosines and arctangents -/
  nest : ℕ := 12
  /-- the ratio of two exponents (the largest multiple of the common measure) -/
  ratio : ℕ := 10000
  /-- numerator and denominator of `k` in `c^(k a)` -/
  lam : ℕ := 10000
  /-- the ratio of two arguments of sines and cosines (the largest multiple of their common
  measure) -/
  trig : ℕ := 10000
  /-- the least common multiple of the indices of the radicals -/
  root : ℕ := 12000
  deriving Repr, Inhabited

/-- The bounds of the test `a286Risky`. -/
def Lim286.soft : Lim286 :=
  { len := 300, sci := 3, nodes := 4000, nest := 4, ratio := 200, lam := 200, trig := 12,
    root := 300 }

/-! ### The input string -/

/-- The state of the scan: `0` elsewhere, `1` in the digits of a number, `2` after the `e` that
follows them (and its sign), `3` in the digits of the exponent; the length of the current run
of digits; the longest run of digits of a number; the longest run of digits of an exponent. -/
structure Scan286 where
  st : ℕ := 0
  run : ℕ := 0
  maxDig : ℕ := 0
  maxSci : ℕ := 0

/-- One character. -/
def Scan286.step (s : Scan286) (c : Char) : Scan286 :=
  if c.isDigit then
    if s.st == 2 || s.st == 3 then
      { s with st := 3, run := s.run + 1, maxSci := max s.maxSci (s.run + 1) }
    else { s with st := 1, run := s.run + 1, maxDig := max s.maxDig (s.run + 1) }
  else if (c == 'e' || c == 'E') && s.st == 1 then { s with st := 2, run := 0 }
  else if (c == '-' || c == '+') && s.st == 2 && s.run == 0 then s
  else if c == '.' && s.st == 1 then s
  else { s with st := 0, run := 0 }

/-- The scan of a string (a left fold: no recursion on the length). -/
def a286Scan (s : String) : Scan286 := s.toList.foldl Scan286.step {}

/-! ### The parsed tree -/

/-- The number of nodes added to `n`, with an early exit above `cap` (at most `cap + 2` nodes
are visited on any path of the count). -/
def PE.cnt286 (cap : ℕ) : PE → ℕ → ℕ
  | .x, n => n + 1
  | .num _, n => n + 1
  | .add a b, n => if n > cap then n else PE.cnt286 cap b (PE.cnt286 cap a (n + 1))
  | .mul a b, n => if n > cap then n else PE.cnt286 cap b (PE.cnt286 cap a (n + 1))
  | .neg a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .inv a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .exp a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .log a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .root _ a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .sin a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .cos a, n => if n > cap then n else PE.cnt286 cap a (n + 1)
  | .atan a, n => if n > cap then n else PE.cnt286 cap a (n + 1)

/-- The arguments of the exponentials (`isE`) or of the sines and cosines, nested ones
included, without repetition, added to `l`. -/
def PE.args286 (isE : Bool) : PE → List PE → List PE
  | .x, l => l
  | .num _, l => l
  | .add a b, l => PE.args286 isE b (PE.args286 isE a l)
  | .mul a b, l => PE.args286 isE b (PE.args286 isE a l)
  | .neg a, l => PE.args286 isE a l
  | .inv a, l => PE.args286 isE a l
  | .log a, l => PE.args286 isE a l
  | .root _ a, l => PE.args286 isE a l
  | .atan a, l => PE.args286 isE a l
  | .exp a, l =>
    let l := PE.args286 isE a l
    if isE && !l.contains a then a :: l else l
  | .sin a, l =>
    let l := PE.args286 isE a l
    if !isE && !l.contains a then a :: l else l
  | .cos a, l =>
    let l := PE.args286 isE a l
    if !isE && !l.contains a then a :: l else l

/-- A rational factor split off a product: `a = q · c` (`c = 1` for a constant). -/
def PE.sc286 : PE → ℚ × PE
  | .num q => (q, .num 1)
  | .neg a => let r := a.sc286; (-r.1, r.2)
  | .mul a b =>
    let ra := a.sc286
    let rb := b.sc286
    (ra.1 * rb.1,
      if ra.2 = .num 1 then rb.2 else if rb.2 = .num 1 then ra.2 else .mul ra.2 rb.2)
  | .inv a =>
    let r := a.sc286
    if r.1 = 0 then (1, .inv a) else (r.1⁻¹, if r.2 = .num 1 then .num 1 else .inv r.2)
  | e => (1, e)

/-- The terms `q · c` of a sum; a constant factor is distributed over a sum. -/
def PE.tm286 : PE → List (ℚ × PE)
  | .add a b => a.tm286 ++ b.tm286
  | .neg a => a.tm286.map fun (t : ℚ × PE) ↦ (-t.1, t.2)
  | .mul a b =>
    match a.const?, b.const? with
    | some q, _ => b.tm286.map fun (t : ℚ × PE) ↦ (q * t.1, t.2)
    | none, some q => a.tm286.map fun (t : ℚ × PE) ↦ (q * t.1, t.2)
    | none, none => [(PE.mul a b).sc286]
  | e => [e.sc286]

/-- An argument as `c · (c₁ + q₂ c₂ + …)`: the first coefficient `c` of its terms that are not
constant, and the terms divided by it (the key under which proportional arguments meet).
`none` for a constant argument. -/
def PE.key286 (a : PE) : Option (ℚ × List (ℚ × PE)) :=
  match a.tm286.filter fun (t : ℚ × PE) ↦ t.2 != .num 1 && t.1 != 0 with
  | [] => none
  | t :: ts => some (t.1, (t :: ts).map fun (u : ℚ × PE) ↦ (u.1 / t.1, u.2))

/-- The arguments grouped by key: each key with the coefficients of its arguments. -/
def a286Pool (args : List PE) : List (List (ℚ × PE) × List ℚ) :=
  args.foldl (fun (acc : List (List (ℚ × PE) × List ℚ)) (a : PE) ↦
    match a.key286 with
    | none => acc
    | some (c, k) =>
      if acc.any fun (g : List (ℚ × PE) × List ℚ) ↦ g.1 == k then
        acc.map fun (g : List (ℚ × PE) × List ℚ) ↦ if g.1 == k then (g.1, c :: g.2) else g
      else (k, [c]) :: acc) []

/-- The largest multiple of the common measure of the coefficients (`1` for one coefficient). -/
def a286Ratio (cs : List ℚ) : ℕ :=
  match cs with
  | [] => 1
  | c :: ds =>
    let g := ds.foldl qgcdRat (if c < 0 then -c else c)
    if g = 0 then 1 else (c :: ds).foldl (fun (m : ℕ) (q : ℚ) ↦ max m (q / g).num.natAbs) 1

/-- The largest multiple of `a/L` among the coefficients, `L` the least common multiple of
their denominators (the base of `trigBasesOf`, `polyBase`). -/
def a286Mult (cs : List ℚ) : ℕ :=
  let L := cs.foldl (fun (d : ℕ) (q : ℚ) ↦ Nat.lcm d q.den) 1
  cs.foldl (fun (m : ℕ) (q : ℚ) ↦ max m (q.num.natAbs * (L / q.den))) 0

/-- The largest numerator or denominator of the coefficients. -/
def a286Height (cs : List ℚ) : ℕ :=
  cs.foldl (fun (m : ℕ) (q : ℚ) ↦ max m (max q.num.natAbs q.den)) 0

/-- Does the expression contain the logarithm of a constant? -/
def PE.logC286 : PE → Bool
  | .x => false
  | .num _ => false
  | .add a b => a.logC286 || b.logC286
  | .mul a b => a.logC286 || b.logC286
  | .neg a => a.logC286
  | .inv a => a.logC286
  | .exp a => a.logC286
  | .log a => a.const?.isSome || a.logC286
  | .root _ a => a.logC286
  | .sin a => a.logC286
  | .cos a => a.logC286
  | .atan a => a.logC286

/-- The least common multiple of the indices of the radicals and `l`, left as it is once above
`cap`. -/
def PE.rootL286 (cap : ℕ) : PE → ℕ → ℕ
  | .x, l => l
  | .num _, l => l
  | .add a b, l => PE.rootL286 cap b (PE.rootL286 cap a l)
  | .mul a b, l => PE.rootL286 cap b (PE.rootL286 cap a l)
  | .neg a, l => PE.rootL286 cap a l
  | .inv a, l => PE.rootL286 cap a l
  | .exp a, l => PE.rootL286 cap a l
  | .log a, l => PE.rootL286 cap a l
  | .sin a, l => PE.rootL286 cap a l
  | .cos a, l => PE.rootL286 cap a l
  | .atan a, l => PE.rootL286 cap a l
  | .root n a, l =>
    let l := PE.rootL286 cap a l
    if n < 2 || l > cap then l else Nat.lcm l n

/-- The largest multiple `k` of the common base among the arguments of the sines and cosines
(`0` without any), the base being the argument divided by the least common multiple of the
denominators (as `trigBasesOf`): the measure bounded by `Lim286.soft` for the child process.
(The test of the total class, `CLI/Class236.lean`, bounds by `PE.trigMax286` the multiples of
each of its three readings in the base of that reading.) -/
def PE.trigMult286 (p : PE) : ℕ :=
  (a286Pool (PE.args286 false p [])).foldl
    (fun (m : ℕ) (g : List (ℚ × PE) × List ℚ) ↦ max m (a286Mult g.2)) 0

/-- The largest ratio to the common measure among proportional arguments of the sines and
cosines (`1` without proportional ones): the measure bounded by `Lim286.trig`. One multiple
alone, however large, is kept as it is by the routes (`sin(100000000*x)` is answered); two
multiples of one base in a large ratio are written out (`sin(100000000*x)*cos(x)`). -/
def PE.trigRatio286 (p : PE) : ℕ :=
  (a286Pool (PE.args286 false p [])).foldl
    (fun (m : ℕ) (g : List (ℚ × PE) × List ℚ) ↦ max m (a286Ratio g.2)) 1

/-- The largest exponent ratio among the exponentials (`1` without proportional ones). -/
def PE.expRatio286 (p : PE) : ℕ :=
  (a286Pool (PE.args286 true p [])).foldl
    (fun (m : ℕ) (g : List (ℚ × PE) × List ℚ) ↦ max m (a286Ratio g.2)) 1

/-- The largest numerator or denominator `k` of an exponential `c^(k a)` (an argument with the
logarithm of a constant); `0` without any. -/
def PE.lamHeight286 (p : PE) : ℕ :=
  (a286Pool (PE.args286 true p [])).foldl
    (fun (m : ℕ) (g : List (ℚ × PE) × List ℚ) ↦
      if g.1.any fun (t : ℚ × PE) ↦ t.2.logC286 then max m (a286Height g.2) else m) 0

/-- The head of every refusal of the gate. -/
def a286Head : String := "unsupported: (a286 size gate, before any route) "

/-- The end of every refusal of the gate. -/
def a286Tail : String :=
  "; no route is run on such an input: the tool writes such a power, multiple or index out " ++
    "in full, and would stop for lack of stack or memory. A refusal, not a decision"

/-- The refusal for the measures of a parsed tree, `none` when all are within the bounds. -/
def PE.gate286 (lim : Lim286) (p : PE) : Option String :=
  let n := PE.cnt286 lim.nodes p 0
  if n > lim.nodes then
    some s!"the expression has more than {lim.nodes} nodes once its integer powers are written out"
  else if p.depthT > lim.nest then
    some (s!"exponentials, logarithms, radicals and trigonometric functions are nested " ++
      s!"{p.depthT} deep (at most {lim.nest})")
  else
    let r := p.expRatio286
    if r > lim.ratio then
      some (s!"two exponentials of the input have exponents in the ratio {r} to the common " ++
        s!"measure of the exponents (at most {lim.ratio})")
    else
      let h := p.lamHeight286
      if h > lim.lam then
        some (s!"an exponential c^(k a) with a constant base has the number {h} in k " ++
          s!"(at most {lim.lam})")
      else
        let t := p.trigRatio286
        if t > lim.trig then
          some (s!"two sines or cosines of the input have arguments in the ratio {t} to " ++
            s!"their common measure (at most {lim.trig})")
        else
          let l := PE.rootL286 lim.root p 1
          if l > lim.root then
            some (s!"the indices of the radicals of the input have a least common multiple " ++
              s!"over {lim.root}")
          else none

/-- The pieces of an input that are parsed apart: the integrand, and the two sides of the
equation of a `where` curve. -/
def a286Pieces (s : String) : List String :=
  (s.splitOn " where ").flatMap fun (t : String) ↦ t.splitOn "="

/-- The refusal for an input string against the bounds `lim` (the text without head and tail),
`none` when every measure is within the bounds or the input does not parse (the parser then
gives its own message). -/
def a286Why (lim : Lim286) (s : String) : Option String :=
  if s.length > lim.len then
    some s!"the input has {s.length} characters (at most {lim.len})"
  else
    let sc := a286Scan s
    if sc.maxSci > lim.sci then
      some (s!"a number in scientific notation has an exponent of {sc.maxSci} digits " ++
        s!"(at most {lim.sci})")
    else
      -- the pieces that parse, as one sum: the exponents of the integrand and of the curve of
      -- a `where` input are measured together
      match (a286Pieces s).filterMap fun (t : String) ↦ (parseXY t).toOption with
      | [] => none
      | p :: ps => PE.gate286 lim (ps.foldl PE.add p)

/-- **The gate**: the refusal lines of an input beyond the bounds, `none` otherwise. -/
def a286Gate (lim : Lim286) (s : String) : Option (List String) :=
  (a286Why lim s).map fun (m : String) ↦ [a286Head ++ m ++ a286Tail]

/-- **The test of the inputs answered in a child process** (`Main.lean`): a measure above the
bounds `Lim286.soft`, or a number of four digits or more. A matter of caution, not of
correctness: the child process gives the same answer, and when it ends abnormally the answer is
`no answer`. -/
def a286Risky (s : String) : Bool :=
  (a286Why Lim286.soft s).isSome || decide ((a286Scan s).maxDig ≥ 4) ||
    ((a286Pieces s).any fun (t : String) ↦
      match parseXY t with
      | .ok p => decide (p.trigMult286 > Lim286.soft.trig)
      | .error _ => false)

/-! ### What the gate returns is a refusal -/

/-- A line that starts with the head of the gate is not a verdict line. -/
theorem a286Head_notVerdict (m : String) : a259IsVerdict (a286Head ++ m) = false := by
  simp [a259IsVerdict, a286Head]

/-- **The gate gives no verdict**: no line of a refusal of `a286Gate` is a verdict line
(`elementary`, `not elementary`). -/
theorem a286Gate_noVerdict (lim : Lim286) (s : String) (ls : List String)
    (h : a286Gate lim s = some ls) (l : String) (hl : l ∈ ls) : a259IsVerdict l = false := by
  unfold a286Gate at h
  cases hw : a286Why lim s with
  | none => rw [hw] at h; cases h
  | some m =>
    rw [hw] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton] at hl
    subst hl
    rw [String.append_assoc]
    exact a286Head_notVerdict _

/-! ### Checks (evaluated at compile time) -/

#guard (a286Gate {} "exp(100000000*x)/(exp(x)+1)").isSome
#guard (a286Gate {} "exp(x)*exp(x/100000000)/x").isSome
#guard (a286Gate {} "exp(100000000*x)").isNone
#guard (a286Gate {} "exp(3000*x)/(exp(x)+1)").isNone
#guard (a286Gate {} "x^x*x^(100000000*x)").isSome
#guard (a286Gate {} "2^(100000000*x)").isSome
#guard (a286Gate {} "2^(10000*x)").isNone
#guard (a286Gate {} "sin(100000000*x)*cos(x)").isSome
#guard (a286Gate {} "tan(x/100000000)+tan(x)").isSome
#guard (a286Gate {} "sin(100000000*x)").isNone
#guard (a286Gate {} "sin(300*x)*cos(x)").isNone
#guard (a286Gate {} "x^(1/101)*x^(1/103)").isNone
#guard (a286Gate {} "x^(1/7)+x^(1/11)+x^(1/13)+x^(1/17)").isSome
#guard (a286Gate {} "exp(x/3)*exp(x/7)*exp(x/11)*exp(x/13)*exp(x/17)*exp(x/19)*exp(x/23)/x").isSome
#guard (a286Gate {} "x^(1/3)*x^(1/100000)").isSome
#guard (a286Gate {} "x^(1/3)*x^(1/1000)").isNone
#guard (a286Gate {} "(((x^100)^100)^100)^100").isSome
#guard (a286Gate {} "(x^100)^100").isNone
#guard (a286Gate {} "x*1e1000").isSome
#guard (a286Gate {} "x*1e100").isNone
#guard (a286Gate {} "exp(100000000*x)*y where y^2 = exp(x)+1").isSome
#guard (a286Gate {} "y where y^2 = x").isNone
#guard (parse "sin(x/30)*cos(x)").toOption.map PE.trigMult286 == some 30
#guard (parse "sin(25*x)+cos(26*x)+sin(27*x)").toOption.map PE.trigMult286 == some 27
#guard (parse "sin(100*x^2)*x").toOption.map PE.trigMult286 == some 100
#guard a286Risky "sin(30*x)" && !a286Risky "sin(3*x)" && a286Risky "x^1000" && !a286Risky "1/(x^2+1)"

end RTB.CLI
