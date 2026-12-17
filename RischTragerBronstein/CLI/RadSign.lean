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

/-- (a139) Is `a` non-negative at every sample point `k/8` (`|k| ≤ 320`) where the input `p` has
a real value (`PE.evR`: no logarithm or even root of a non-positive number)? (A factor whose
sign changes only between two sample points, or only where the input is not real, is taken as
positive: then the display is that of before.) -/
def RF.positiveOn (p : PE) (a : RF) : Bool :=
  let f := trim (CPoly.mul a.num a.den)
  (List.range 641).all fun (k : ℕ) ↦
    let t : ℚ := ((k : ℚ) - 320) / 8
    decide (0 ≤ pevQ f t) || (p.evR ((k.toFloat - 320) / 8)).isNone

/-- (a139) `r'` reads its radical with the radicand `s` of `r` up to a constant factor `kⁿ`,
`k > 0` rational (its root is `k ⁿ√s`). -/
def RadRead.sameS (r r' : RadRead) : Bool :=
  r'.n == r.n && 1 < r.s.length && r'.s.length == r.s.length &&
    (let c := RF.mk' r'.s r.s
     c.den == [1] && c.num.length == 1 && (qroot? r.n (c.num.headD 0)).isSome)

/-- (a139) The radicals whose printed `y` can be redefined as `R/co`, one for each radicand `s`
(not constant): every even radical of the input read with `s` has a factor of the same sign
(`co/co′ > 0`), so `R/co = R′/co′ · k` for all of them. -/
def radRedef (p : PE) : List RadRead :=
  let all := radReadsAll p
  (radReads p).foldl (fun (acc : List RadRead) (r : RadRead) ↦
    if 1 < r.s.length && !acc.any (fun r' ↦ r.sameS r') &&
        (all.filter fun r' ↦ r.sameS r').all
          (fun r' ↦ (RF.mul r.co (RF.inv r'.co)).positiveOn p)
    then acc ++ [r] else acc) []

/-- (a139) The radicals that need a second branch: `s` constant (the radical disappears in the
reading) or `s` shared with another radical whose factor has another sign. -/
def radBranch (p : PE) : List RadRead :=
  let redef := radRedef p
  (radReads p).filter fun r ↦ !redef.any fun r' ↦ r.sameS r'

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

/-- (a139) The radical `R` and its reading, as a text `R = co*ⁿ√s` (`co*d` when `s = dⁿ`). -/
def RadRead.readText (r : RadRead) : String :=
  let R := (PE.root r.n r.a).str
  let rd :=
    if 1 < r.s.length then "(" ++ rfText r.co ++ ")*root(" ++ polyStr r.s ++ s!", {r.n})"
    else
      let c := r.s.headD 0
      match qroot? r.n c with
      | some d => "(" ++ rfText (RF.mul r.co (RF.ofPoly [d])) ++ ")"
      | none => "(" ++ rfText r.co ++ ")*root(" ++ qStr c ++ s!", {r.n})"
  R ++ " = " ++ rd

/-- (a139) **The second branch**: when exactly one radical of the input needs one
(`radBranch`) and its factor `co` is not positive, the input with that radical `R` replaced by
`−R` (read by `simpRad` as the integrand where `co < 0`), as a text, with the texts of the
conditions `co > 0`, `co < 0` and of the reading. -/
def radSignBranch (s : String) (ls : List String) :
    Option (String × String × String × String) := do
  -- the lines of the antiderivative (not the integrand, the certificates, the notes)
  let lsAnti := ls.filter fun (l : String) ↦
    !l.startsWith "integrand" && !l.startsWith "[" && !l.startsWith "(display"
  let p ← (parse s).toOption
  let p := p.mergedRoots.1
  match radBranch p with
  | [r] =>
    if r.co.positiveOn p then none
    -- an antiderivative printed with the radical of the input itself (the routes on the input
    -- tree, `Lev.spec`) holds on the whole domain: no second branch
    if (lsAnti.any fun (l : String) ↦ (l.splitOn (PE.root r.n r.a).str).length > 1) then none
    let p' := PE.replaceNode (.root r.n r.a) (.neg (.root r.n r.a)) p
    pure (p'.str, rfText r.co ++ " > 0", rfText r.co ++ " < 0", r.readText)
  | _ => none

/-- (a139) Several radicals that need a second branch: a note with the domain of the answer
(where every factor is positive). `none` when there are fewer than two. -/
def radSignNote (s : String) (ls : List String) : Option String := do
  let p ← (parse s).toOption
  let p := p.mergedRoots.1
  let lsAnti := ls.filter fun (l : String) ↦
    !l.startsWith "integrand" && !l.startsWith "[" && !l.startsWith "(display"
  let rs := (radBranch p).filter fun r ↦ !r.co.positiveOn p &&
    !lsAnti.any fun (l : String) ↦ (l.splitOn (PE.root r.n r.a).str).length > 1
  if rs.length < 2 then none
  pure ("(display: the radicals are read as " ++ ", ".intercalate (rs.map RadRead.readText) ++
    "; the antiderivative above holds where " ++
    " and ".intercalate (rs.map fun r ↦ rfText r.co ++ " > 0") ++ ")")

/-- (a139) The answer lines with the radicals of the input (`radSignFix`) and, for the second
branch, the header lines: the domain of the first answer. -/
def radSignLines (s : String) (ls : List String) : List String :=
  match (parse s).toOption with
  | none => ls
  | some p => radSignFix p.mergedRoots.1 ls

/-- (a139) Is there an antiderivative among the answer lines? -/
def hasAntiLines (ls : List String) : Bool :=
  !ls.any (fun (l : String) ↦ !l.startsWith "[" && (l.splitOn "not elementary").length > 1) &&
  ls.any fun (l : String) ↦
    (l.splitOn "antiderivative").length > 1 && !l.startsWith "(the search"

end RTB.CLI
