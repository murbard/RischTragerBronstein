import RischTragerBronstein.Mixed.MultiCurve229

/-!
# A proposer for the reading of several radicals on one curve (a229; unverified)

Nothing in this file needs a proof: `propose e` returns data that `Uni.MC.mRead` checks
(`Uni.MC.mRead_real`). The radicals `R₁, …, R_k` of `e` (radicands polynomial in `x` and the
earlier radicals) span the algebra `A = ℚ(x)[R₁, …, R_k]/(Rⱼ^{nⱼ} − aⱼ)` of dimension
`D = ∏ nⱼ`, with the monomials `∏ Rⱼ^{eⱼ}`, `eⱼ < nⱼ`, as a basis. For a candidate
`Y ∈ A` (the last radical, the product of the radicals, their sum, …) the powers `1, Y, …, Y^D`
are reduced to that basis and one Gauss–Jordan elimination over `ℚ(x)` gives the monic
polynomial `F(x, y)` of degree `D` with `F(x, Y) = 0` and the coordinates of each `Rⱼ` on
`1, Y, …, Y^{D−1}` (`Y` is refused when these powers are dependent). Among the candidates the
first whose curve the quick curve routes read (degree one in `x`, a radical in `y`, a radical
in `x`) is preferred, then the first with a certificate of geometric irreducibility.
-/

namespace Uni

open Curves Curves.LT Curves.MT CPoly Sup Curves.MT.Front

namespace MC

/-- A fraction of polynomials. -/
abbrev Fr := CPoly ℚ × CPoly ℚ

def frZ : Fr := ([], [1])

def frZero (a : Fr) : Bool := (CPoly.trim a.1).isEmpty

/-- Lowest terms, monic denominator. -/
def frNorm (a : Fr) : Fr :=
  let n := CPoly.trim a.1
  let d := CPoly.trim a.2
  if n.isEmpty then frZ
  else
    let g := CPoly.gcd n d
    let n' := if g.length ≤ 1 then n else CPoly.trim (CPoly.div n g)
    let d' := if g.length ≤ 1 then d else CPoly.trim (CPoly.div d g)
    let lc := d'.getLastD 1
    (n'.map (· / lc), d'.map (· / lc))

def frAdd (a b : Fr) : Fr :=
  frNorm (CPoly.add (CPoly.mul a.1 b.2) (CPoly.mul b.1 a.2), CPoly.mul a.2 b.2)

def frMul (a b : Fr) : Fr := frNorm (CPoly.mul a.1 b.1, CPoly.mul a.2 b.2)

def frNeg (a : Fr) : Fr := (CPoly.neg a.1, a.2)

def frInv (a : Fr) : Fr := frNorm (a.2, a.1)

/-- One column of the Gauss–Jordan elimination. -/
def gaussStep (D : ℕ) (M : List (List Fr)) (c : ℕ) : Option (List (List Fr)) :=
  match (List.range D).find? (fun r ↦ decide (c ≤ r) && !frZero ((M.getD r []).getD c frZ)) with
  | none => none
  | some r =>
    let rowR := M.getD r []
    let rowC := M.getD c []
    let M1 := (M.set r rowC).set c rowR
    let inv := frInv (rowR.getD c frZ)
    let prow := rowR.map (frMul inv)
    some (M1.zipIdx.map fun (ri : List Fr × ℕ) ↦
      if ri.2 = c then prow
      else
        let f := ri.1.getD c frZ
        if frZero f then ri.1
        else List.zipWith (fun a b ↦ frAdd a (frNeg (frMul f b))) ri.1 prow)

def gauss (D : ℕ) (M : List (List Fr)) : Option (List (List Fr)) :=
  (List.range D).foldlM (fun M c ↦ gaussStep D M c) M

/-- The index of a monomial `xⁱ ∏ Rⱼ^{eⱼ}` in the basis (mixed radix in the `eⱼ`). -/
def basisIdx (ns : List ℕ) (m : Mon) : ℕ :=
  (ns.zipIdx.foldl (fun (st : ℕ × ℕ) (nj : ℕ × ℕ) ↦
    (st.1 + m.getD (nj.2 + 1) 0 * st.2, st.2 * nj.1)) (0, 1)).1

/-- The coordinates (polynomials in `x`) of a reduced element. -/
def toVec (ns : List ℕ) (D : ℕ) (p : SP) : List (CPoly ℚ) :=
  p.foldl (fun acc t ↦
    let idx := basisIdx ns t.2
    if idx < D then
      acc.set idx (CPoly.add (acc.getD idx []) (List.replicate (t.2.getD 0 0) 0 ++ [t.1]))
    else acc) (List.replicate D [])

def polyLcm (a b : CPoly ℚ) : CPoly ℚ :=
  let g := CPoly.gcd a b
  let l := if g.length ≤ 1 then CPoly.trim (CPoly.mul a b)
    else CPoly.trim (CPoly.div (CPoly.mul a b) g)
  let lc := l.getLastD 1
  l.map (· / lc)

/-- Trimmed coefficients, zero leading coefficients removed. -/
def bTrim (W : BPoly ℚ) : BPoly ℚ :=
  ((W.map CPoly.trim).reverse.dropWhile (·.isEmpty)).reverse

/-- The data for the candidate `Y`. -/
def proposeY (rs : List (ℕ × UE)) (fuel : ℕ) (Y : SP) : Option Cert := do
  let rels := mkRels rs
  let ns := rs.map (·.1)
  let k := rs.length
  let D := ns.foldl (· * ·) 1
  -- the powers `1, Y, …, Y^D`, reduced
  let pows : List SP := (List.range D).foldl (fun (acc : List SP) _ ↦
    acc ++ [red rels fuel (mul Y (acc.getLastD []))]) [[(1, [])]]
  let vecs := pows.map (toVec ns D)
  -- the unit vectors of the radicals
  let units : List ℕ := (List.range k).map fun j ↦ (ns.take j).foldl (· * ·) 1
  let M : List (List Fr) := (List.range D).map fun r ↦
    ((List.range (D + 1)).map fun c ↦ (((vecs.getD c []).getD r [], [1]) : Fr)) ++
      units.map fun u ↦ ((if u = r then [1] else [], [1]) : Fr)
  let M' ← gauss D M
  let fs := (List.range D).map fun i ↦ (M'.getD i []).getD D frZ
  if !fs.all (fun f ↦ decide (CPoly.trim f.2 = [1])) then none
  let Fq : BPoly ℚ := bTrim (fs.map (fun f ↦ CPoly.neg f.1) ++ [[1]])
  let gs : List (BPoly ℚ × CPoly ℚ) := (List.range k).map fun j ↦
    let col := (List.range D).map fun i ↦ (M'.getD i []).getD (D + 1 + j) frZ
    let d := col.foldl (fun acc g ↦ if frZero g then acc else polyLcm acc g.2) [1]
    let G : BPoly ℚ := col.map fun g ↦
      if frZero g then [] else CPoly.trim (CPoly.mul g.1 (CPoly.div d g.2))
    -- integer coefficients
    let L : ℕ := (d :: G).foldl (fun acc c ↦ c.foldl (fun a q ↦ Nat.lcm a q.den) acc) 1
    (bTrim (G.map fun c ↦ c.map (· * (L : ℚ))), (CPoly.trim d).map (· * (L : ℚ)))
  some ⟨rs, Y, Fq, gs, fuel⟩

/-- The radicals of `e` in the order of its nodes; `none` unless every node is a radical of
order `≥ 2` whose radicand is a polynomial in `x` and the earlier radicals. -/
def radsOf (e : UE) : Option (List (ℕ × UE)) := do
  let rs ← e.nodes.eraseDups.mapM fun t ↦
    match t with
    | .root n a => if 2 ≤ n then some (n, a) else none
    | _ => none
  if (mkRels rs).length = rs.length then some rs else none

/-- The candidates for the primitive element. -/
def candidates (k : ℕ) : List SP :=
  let v : ℕ → SP := fun j ↦ [(1, mvar (j + 1))]
  [v (k - 1),
   [(1, 0 :: List.replicate k 1)],
   (List.range k).flatMap v,
   (List.range k).map (fun (j : ℕ) ↦ ((((j + 1 : ℕ) : ℚ)), mvar (j + 1))),
   [(1, mvar k), (1, mvar (k - 1))],
   (List.range k).map (fun (j : ℕ) ↦ ((if j % 2 = 0 then (1 : ℚ) else -1), mvar (j + 1)))]

/-- Does a quick curve route read the curve? -/
def quickCurve (Fq : BPoly ℚ) : Bool :=
  (linFind Fq).isSome || (radFind Fq).isSome || (swapFind Fq).isSome

/-- **The proposer** (unverified): at least two radicals, a field of degree at most `maxD`. -/
def propose (e : UE) (maxD : ℕ := 12) : Option Cert := do
  let rs ← radsOf e
  let k := rs.length
  if k < 2 ∨ maxD < (rs.map (·.1)).foldl (· * ·) 1 then none
  let cs := (candidates k).filterMap fun Y ↦
    (proposeY rs 64 Y).bind fun c ↦ if mChk c e then some c else none
  match cs.find? (fun c ↦ quickCurve c.Fq) with
  | some c => some c
  | none =>
    match cs.find? (fun c ↦ (curveCertC c.Fq).isSome) with
    | some c => some c
    | none => cs.head?

/-- **The proposer of `rtb`** (unverified): exactly two radicals, a field of degree at most
`maxD`; the first candidate, in the order of `candidates`, that is checked and whose curve a
quick route reads (the candidates after it are not computed). -/
def proposeQuick (e : UE) (maxD : ℕ := 12) : Option Cert := do
  let rs ← radsOf e
  if rs.length ≠ 2 ∨ maxD < (rs.map (·.1)).foldl (· * ·) 1 then none
  (candidates 2).findSome? fun Y ↦
    (proposeY rs 64 Y).bind fun c ↦ if mChk c e && quickCurve c.Fq then some c else none

end MC

end Uni
