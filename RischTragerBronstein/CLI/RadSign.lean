import RischTragerBronstein.CLI.Parse

/-!
# (a139) The radicals of the input in the printed antiderivative

The reading of the input (`PE.simpRad`, at the top of `integratePE`) writes a radical of even
degree of a rational function `ⁿ√(p/q)` as `co · ⁿ√s` with `p qⁿ⁻¹ = s rⁿ` and `co = r/q`
(`√(x²(3x² + x + 3)) = x √(3x² + x + 3)`, `√((x² + 1)/x²) = √(x² + 1)/x`). The two sides agree
only up to a sign: where `co < 0` the radical of the input is `−co ⁿ√s`. The decision is not
affected (`y ↦ −y` is an automorphism of the field), but an antiderivative `F(x, y)` printed
with `y` the principal root `ⁿ√s` is an antiderivative of the input only where `co > 0`.

Display only (no decision and no theorem is involved):
* when `s` is not constant and no other radical of the input has the radicand `s` after the
  reading, the printed definition `y^n = s` becomes `y = R/co, y^n = s` with `R` the radical of
  the input (`radSignFix`): `y` is then `±ⁿ√s`, a root of `yⁿ = s` on each interval, and
  `F(x, y)` is an antiderivative of the input on its whole real domain;
* otherwise (the radical disappears, `√(x²) = x`, or two radicals share `s` with factors of
  different signs) the answer holds where `co > 0`; `rtb` then also answers the input with
  `R` replaced by `−R`, which the reading turns into the integrand where `co < 0`
  (`radSignBranch`, run by `Main.lean`), and prints both, each with its domain.

(a255) The signs are no longer sampled. The classification of the radicals is that of
`radRds255` (`CLI/Parse.lean`): a factor is taken as positive (or negative) on the real domain
only with a checked certificate (`RealSign.posCert_spec`), the second branch is answered for
negative answers as well as for positive ones, and the radicals whose index is reduced by an
even factor (`root(x^2, 4)`, read as `root(x, 2)` where `x > 0`) have their branch too.
-/

namespace RTB.CLI

open Curves CPoly

/-- (a139) A radical `ⁿ√a` of even degree of a rational function, read as `co · ⁿ√s`. -/
structure RadRead where
  n : ℕ
  a : PE
  s : CPoly ℚ
  co : RF

/-- (a139) The reading of `ⁿ√a` by `PE.simpRad` (`ⁿ√(p/q) = (r/q) ⁿ√s`, `p qⁿ⁻¹ = s rⁿ`), for
`n` even and `a` rational in `x`; `none` when `simpRad` reads it otherwise (a radicand
`c Qᵉ` with `e ≥ 2`, as `√Q^e'`). -/
def radRead (n : ℕ) (a : PE) : Option RadRead := do
  if n % 2 ≠ 0 ∨ n = 0 then none
  let (p, q) ← a.simpRad.rat?
  if (trim q).isEmpty then none
  let (s, r) := rootSplit n (trim (CPoly.mul p (ppow q (n - 1))))
  let s := trim s
  if s.isEmpty then none
  -- the case `s = c Qᵉ` (`e ≥ 2`) of `simpRad`: another radical, not handled here
  if (s.length > 1 && ((yun s).zipIdx.any fun (ai : CPoly ℚ × ℕ) ↦
      2 ≤ (trim ai.1).length && 1 ≤ ai.2)) then none
  pure ⟨n, a, s, RF.mk' r q⟩

/-- (a139) `co` is a positive constant (the reading is exact). -/
def RadRead.exact (r : RadRead) : Bool :=
  r.co.den = [1] && r.co.num.length = 1 && 0 < r.co.num.headD 0

/-- (a139) The radicals of the input that the reading changes up to a sign. -/
def radReads (p : PE) : List RadRead :=
  (p.radicands.filterMap fun (na : ℕ × PE) ↦ radRead na.1 na.2).filter fun r ↦ !r.exact

/-- (a139) All even radicals with their readings (also the exact ones). -/
def radReadsAll (p : PE) : List RadRead :=
  p.radicands.filterMap fun (na : ℕ × PE) ↦ radRead na.1 na.2

/-- (a139) `co` as a text `(r)/(q)`. -/
def rfText (a : RF) : String :=
  if a.den = [1] then polyStr a.num else "(" ++ polyStr a.num ++ ")/(" ++ polyStr a.den ++ ")"

/-- (a139) `R / co` as a text: the radical of the input divided by the factor. -/
def RadRead.yText (r : RadRead) : String :=
  let R := (PE.root r.n r.a).str
  (if r.co.den = [1] then R else R ++ "*(" ++ polyStr r.co.den ++ ")") ++
    "/(" ++ polyStr r.co.num ++ ")"

/-- (a139) The value of a polynomial at a rational point. -/
def pevQ (f : CPoly ℚ) (t : ℚ) : ℚ := f.foldr (fun a acc ↦ a + t * acc) 0

/-- (a139, exact since a255) `0 ≤ a` at every real point where the rational radicands of even
index and the rational arguments of the logarithms of `p` are positive (`realDom255`): decided
by the checked sign certificate (`rfSign255`, `RealSign.posCert_spec`), `false` without one.
(Before a255: a sample of 641 points.) -/
def RF.positiveOn (p : PE) (a : RF) : Bool :=
  rfSign255 (realDom255 p) a == some true

/-- (a139) `r'` reads its radical with the radicand `s` of `r` up to a constant factor `kⁿ`,
`k > 0` rational (its root is `k ⁿ√s`). -/
def RadRead.sameS (r r' : RadRead) : Bool :=
  r'.n == r.n && 1 < r.s.length && r'.s.length == r.s.length &&
    (let c := RF.mk' r'.s r.s
     c.den == [1] && c.num.length == 1 && (qroot? r.n (c.num.headD 0)).isSome)

/-- (a139, a255) The radicals whose printed `y` can be redefined as `R/co`, one for each
radicand `s`: those read faithfully up to the sign of `co` (`Rd255.faithful`) as `co · ⁿ√s`
with the index of the input. -/
def radRedef (p : PE) : List RadRead :=
  let pf := radFlip255 p
  let gs := realDom255 p
  (pf.2.filter fun (r : Rd255) ↦ !r.amb.isEmpty && r.faithful p gs pf.2 && r.m == r.n &&
      r.e == 1 && r.n % 2 == 0).foldl (fun (acc : List RadRead) (r : Rd255) ↦
    let rr : RadRead := ⟨r.n, r.a, r.s, r.co⟩
    if acc.any (fun r' ↦ rr.sameS r') then acc else acc ++ [rr]) []

/-- (a255) The radicals read on a branch only: a sign condition is not certified and the
reading is not faithful (the radical disappears, its index is reduced by an even factor, or it
shares its radicand with a radical whose factor has another sign). -/
def radAmb (p : PE) : List Rd255 :=
  let pf := radFlip255 p
  let gs := realDom255 p
  pf.2.filter fun (r : Rd255) ↦ !r.amb.isEmpty && !r.faithful p gs pf.2

/-- (a139) **The printed definitions of `y` with the radical of the input**: `y^n = s` (and the
same for the names `w`, `v`) becomes `y = R/co, y^n = s`; a radical `root(s, n)` printed in an
antiderivative becomes `(R/co)`. -/
def radSignFix (p : PE) (ls : List String) : List String :=
  let rs := radRedef p
  if rs.isEmpty then ls
  else ls.map fun (l : String) ↦
    rs.foldl (fun (l : String) (r : RadRead) ↦
      let S := polyStr r.s
      let l := ["y", "w", "v"].foldl (fun (l : String) (nm : String) ↦
        let pat := s!"{nm}^{r.n} = " ++ S
        -- (only a whole polynomial: the next character is not part of it)
        let parts := l.splitOn pat
        if parts.length < 2 then l
        else
          let rest := parts.tail.map fun (t : String) ↦
            if t.isEmpty || t.startsWith "," || t.startsWith ";" || t.startsWith ":" ||
                t.startsWith ")" || (t.startsWith " " && !t.startsWith " +" &&
                  !t.startsWith " -" && !t.startsWith " *" && !t.startsWith " /") then
              s!"{nm} = " ++ r.yText ++ s!", {nm}^{r.n} = " ++ S ++ t
            else pat ++ t
          parts.headD "" ++ String.join rest) l
      let inl := "root(" ++ (PE.ofPoly r.s).str ++ s!", {r.n})"
      l.replace inl ("(" ++ r.yText ++ ")")) l

/-- (a139) `p` with the node `t` replaced by `u`. -/
def PE.replaceNode (t u : PE) (e : PE) : PE :=
  if e = t then u else
  match e with
  | .add a b => .add (PE.replaceNode t u a) (PE.replaceNode t u b)
  | .mul a b => .mul (PE.replaceNode t u a) (PE.replaceNode t u b)
  | .neg a => .neg (PE.replaceNode t u a)
  | .inv a => .inv (PE.replaceNode t u a)
  | .exp a => .exp (PE.replaceNode t u a)
  | .log a => .log (PE.replaceNode t u a)
  | .root n a => .root n (PE.replaceNode t u a)
  | .sin a => .sin (PE.replaceNode t u a)
  | .cos a => .cos (PE.replaceNode t u a)
  | .atan a => .atan (PE.replaceNode t u a)
  | e => e

/-- (a255) The lines of an answer in which a radical of the input printed as typed shows that
the route did not read it: not the integrand, the certificates, the notes, nor the headers
`term …:` of a sum answered term by term (which repeat the input). -/
def antiLines255 (ls : List String) : List String :=
  ls.filter fun (l : String) ↦
    !l.startsWith "integrand" && !l.startsWith "[" && !l.startsWith "(display" &&
      !l.startsWith "(reading of the radicals" && !l.startsWith "term "

/-- (a255) The answer does not rest on the reading of the radical `r`: no line states a
reading of the radicals (`radReadMark255`) and the radical is printed as typed in the answer
(the routes on the input tree, the reference function's own readings, which decide both
signs). -/
def notRead255 (ls : List String) (r : Rd255) : Bool :=
  !ls.any (fun (l : String) ↦ (l.splitOn "(reading of the radicals").length > 1) &&
    (antiLines255 ls).any fun (l : String) ↦ (l.splitOn r.R.str).length > 1

/-- (a139, a255) **The second branch**: when exactly one radical of the input is read on a
branch only (`radAmb`) with one open sign condition `c`, the input with that radical replaced
by its value where `c < 0` (`Rd255.alt`: `−R`, or the radical of `−s` when the index was
reduced), as a text, with the texts of the conditions `c > 0`, `c < 0` and of the reading. For
every answer, positive or negative. -/
def radSignBranch (s : String) (ls : List String) :
    Option (String × String × String × String) := do
  let p ← (parse s).toOption
  let p := p.mergedRoots.1
  match radAmb p with
  | [r] =>
    if notRead255 ls r then none
    match r.amb, r.alt with
    | [c], some alt =>
      let p' := PE.replaceNode255 r.R alt p
      let cs := rfText (rfNorm255 c)
      pure (p'.str, cs ++ " > 0", cs ++ " < 0", r.R.str ++ " = " ++ r.readStr)
    | _, _ => none
  | _ => none

/-- (a255) The radical part of the reading as an expression: the constant `ⁿ√c`, or `(ᵐ√s)ᵉ`
(`(ᵐ√(−s))ᵉ` with `negS`). -/
def Rd255.radPE (r : Rd255) (negS : Bool) : PE :=
  if r.m = 0 then
    let c := r.s.headD 0
    match qroot? r.n c with
    | some d => .num d
    | none => .root r.n (.num c)
  else (PE.root r.m (PE.ofPoly (if negS then trim (CPoly.neg r.s) else r.s))).npow r.e

/-- (a255) With exactly one open sign condition: the values of the radical where that condition
is positive and where it is negative, as expressions without the radical (`co · k`, `−co · k`;
for an index reduced by an even factor `±co (ᵐ√s)ᵉ`, `±co (ᵐ√(−s))ᵉ`, the sign that of `co`,
certified). -/
def Rd255.vals (r : Rd255) : Option (PE × PE) :=
  if !r.direct then none else
  let mk (neg negS : Bool) : PE :=
    let b : PE := .mul r.co.toPE (r.radPE negS)
    if neg then .neg b else b
  match r.sgCo, r.sgCond with
  | none, some cd => some (mk false (cd == false), mk true (cd == false))
  | some c, none => some (mk (c == false) false, mk (c == false) true)
  | none, none => if r.amb.length == 1 then some (mk false false, mk true true) else none
  | _, _ => none

/-- (a255) **Both branches as inputs**, for a reading that the sampled guard of `integratePE`
refused (`signGuard`: the sample points lie on both sides of the sign change, or where the
condition is negative): when exactly one radical is read on a branch only, with one open sign
condition `c`, the input with the radical replaced by its value where `c > 0`, the same where
`c < 0`, the texts of the two conditions and of the reading. Each of the two inputs is an
expression without that radical: its answer is the answer of the input on its branch. -/
def radSignBoth (s : String) : Option (String × String × String × String × String) := do
  let p ← (parse s).toOption
  let p := p.mergedRoots.1
  match radAmb p with
  | [r] =>
    match r.amb, r.vals with
    | [c], some (vp, vn) =>
      let cs := rfText (rfNorm255 c)
      pure ((PE.replaceNode255 r.R vp p).str, (PE.replaceNode255 r.R vn p).str,
        cs ++ " > 0", cs ++ " < 0", r.R.str ++ " = " ++ r.readStr)
    | _, _ => none
  | _ => none

/-- (a139, a255) The radicals read on a branch whose other branches are not answered (several
of them, or two open conditions on one): a note with the domain of the answer. `none` when
there is none or `radSignBranch` answers. -/
def radSignNote (s : String) (ls : List String) : Option String := do
  let p ← (parse s).toOption
  let p := p.mergedRoots.1
  let rs := (radAmb p).filter fun (r : Rd255) ↦ !notRead255 ls r
  if rs.isEmpty then none
  if rs.length == 1 && (rs.all fun (r : Rd255) ↦ r.amb.length == 1 && r.alt.isSome) then none
  pure ("(display: the radicals are read as " ++
    ", ".intercalate (rs.map fun (r : Rd255) ↦ r.R.str ++ " = " ++ r.readStr) ++
    "; the answer above holds where " ++
    " and ".intercalate (rs.map Rd255.ambStr) ++
    "; the other branches of these radicals are not answered)")

/-- (a139) The answer lines with the radicals of the input (`radSignFix`) and, for the second
branch, the header lines: the domain of the first answer. -/
def radSignLines (s : String) (ls : List String) : List String :=
  match (parse s).toOption with
  | none => ls
  | some p => radSignFix p.mergedRoots.1 ls

/-- (a255) Is there a decision among the answer lines (`elementary …` or `not elementary`)? -/
def hasVerdictLines (ls : List String) : Bool :=
  ls.any fun (l : String) ↦ l.startsWith "elementary" || l.startsWith "not elementary"

/-- (a139) Is there an antiderivative among the answer lines? -/
def hasAntiLines (ls : List String) : Bool :=
  !ls.any (fun (l : String) ↦ !l.startsWith "[" && (l.splitOn "not elementary").length > 1) &&
  ls.any fun (l : String) ↦
    (l.splitOn "antiderivative").length > 1 && !l.startsWith "(the search"

end RTB.CLI
