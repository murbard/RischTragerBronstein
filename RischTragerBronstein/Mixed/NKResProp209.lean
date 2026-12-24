import RischTragerBronstein.Mixed.NKResFinTower209
import RischTragerBronstein.Mixed.NKProp193
import RischTragerBronstein.Mixed.FrontNKR189
import RischTragerBronstein.Mixed.ZFBounded

/-!
# (a209) The finite places of a curve over a logarithm: the proposal (unverified)

Nothing is proved in this file: `finResFind` proposes a finite place `FinPl` of the curve
`θⁿ + ∑ aᵢ(t) θⁱ = 0` above a root of the denominator `D(t)` of the reduced integrand, with the
Bezout identities that the proved check `finResChk` (`Mixed/NKResFinTower209.lean`) needs. Only
places over `ℚ`-rational data are searched: `D` (made monic) and the `aᵢ` with rational
coefficients.

For an irreducible factor `μ_D` of `D` over `ℚ` and `c ∈ {0, 1, 2}`: the resultant
`R(γ) = Res_t(μ_D(t), F(t, γ − c t))` (evaluation and interpolation) vanishes at the
`γ = θ₀ + c t₀` of the places `(t₀, θ₀)` above the roots of `μ_D`; for an irreducible factor `ν` of
`R`, in the field `ℚ[X]/ν`, `t₀` is the root of `gcd(μ_D(t), F(t, X − c t))` when that gcd is
linear, and `θ₀ = X − c t₀`.
-/

namespace Curves.MT.P209

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX Curves.MT.FR

/-- (untrusted) The resultant of two rational polynomials, by Euclid's algorithm. -/
def resQAux : ℕ → CPoly ℚ → CPoly ℚ → ℚ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    let a := CPoly.trim a
    let b := CPoly.trim b
    if b.isEmpty then 0
    else if b.length = 1 then (b.getD 0 0) ^ (a.length - 1)
    else if a.length < b.length then
      (if (a.length - 1) * (b.length - 1) % 2 = 0 then 1 else -1) * resQAux fuel b a
    else
      let r := CPoly.trim (CPoly.divMod a b).2
      if r.isEmpty then 0 else
      (if (a.length - 1) * (b.length - 1) % 2 = 0 then 1 else -1) *
        (CPoly.lead b) ^ (a.length - r.length) * resQAux fuel b r

/-- (untrusted) The resultant of two rational polynomials. -/
def resQ (a b : CPoly ℚ) : ℚ := resQAux (a.length + b.length + 2) a b

/-- (untrusted) The polynomial with the values `vals` at `0, 1, 2, …` (Lagrange). -/
def interpQ (vals : List ℚ) : CPoly ℚ :=
  let N := vals.length
  (List.range N).foldl (fun (acc : CPoly ℚ) (k : ℕ) ↦
    let num : CPoly ℚ := (List.range N).foldl (fun (p : CPoly ℚ) (j : ℕ) ↦
      if j = k then p else CPoly.mul p [-(j : ℚ), 1]) [1]
    let den : ℚ := (List.range N).foldl (fun (d : ℚ) (j : ℕ) ↦ if j = k then d else d * ((k : ℚ) - j)) 1
    CPoly.add acc (CPoly.smul (vals.getD k 0 / den) num)) []

/-- `F(t, y)` for a polynomial `y` of `t` (`F` the list of the coefficients of the powers of
`Y`). -/
def evYQ (Fq : List (CPoly ℚ)) (y : CPoly ℚ) : CPoly ℚ :=
  Fq.foldr (fun a acc ↦ CPoly.add a (CPoly.mul y acc)) []

/-- (untrusted) `Res_t(μ(t), F(t, γ − c t))` as a polynomial in `γ`. -/
def resPoly (μD : CPoly ℚ) (Fq : List (CPoly ℚ)) (c : ℚ) : CPoly ℚ :=
  let N := (μD.length - 1) * (Fq.length - 1) + 1
  CPoly.trim (interpQ ((List.range N).map fun (k : ℕ) ↦ resQ μD (evYQ Fq [(k : ℚ), -c])))

/-- Polynomials in `t` over `ℚ[X]/ν`. -/
abbrev KP := List (CPoly ℚ)

/-- The remainder modulo `ν`. -/
def redK (ν a : CPoly ℚ) : CPoly ℚ := CPoly.trim (CPoly.divMod a ν).2

def addKP : KP → KP → KP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => CPoly.add a b :: addKP p q

def smulKP (ν c : CPoly ℚ) (p : KP) : KP := p.map fun a ↦ redK ν (CPoly.mul c a)

def mulKP (ν : CPoly ℚ) : KP → KP → KP
  | [], _ => []
  | a :: p, q => addKP (smulKP ν a q) ([] :: mulKP ν p q)

def trimKP (p : KP) : KP := ((p.map CPoly.trim).reverse.dropWhile List.isEmpty).reverse

/-- (untrusted) The inverse modulo `ν`. -/
def invK (ν a : CPoly ℚ) : CPoly ℚ :=
  let e := CPoly.egcd a ν
  let g := CPoly.trim e.1
  redK ν (CPoly.smul (1 / g.getD 0 1) e.2.1)

/-- (untrusted) The remainder of `a` by `b` (`bi` the inverse of the leading coefficient). -/
def remKP (ν : CPoly ℚ) (b : KP) (bi : CPoly ℚ) : ℕ → KP → KP
  | 0, a => a
  | fuel + 1, a =>
    let a := trimKP a
    if a.length < b.length then a else
    let q := redK ν (CPoly.mul (a.getLastD []) bi)
    let s := smulKP ν (CPoly.neg q) b
    remKP ν b bi fuel ((addKP a (List.replicate (a.length - b.length) [] ++ s)).dropLast)

/-- (untrusted) A gcd over `ℚ[X]/ν`. -/
def gcdKP (ν : CPoly ℚ) : ℕ → KP → KP → KP
  | 0, a, _ => trimKP a
  | fuel + 1, a, b =>
    let b := trimKP b
    if b.isEmpty then trimKP a
    else gcdKP ν fuel b (remKP ν b (invK ν (b.getLastD [])) (a.length + 1) a)

/-- `F(t, y)` for `y` a polynomial in `t` over `ℚ[X]/ν`. -/
def evYK (ν : CPoly ℚ) (Fq : List (CPoly ℚ)) (y : KP) : KP :=
  Fq.foldr (fun a acc ↦ addKP (a.map fun q ↦ [q]) (mulKP ν y acc)) []

/-- (untrusted) The irreducible factors over `ℚ` (bounded Zassenhaus, `ZFB.factorZB`; none when
its budget runs out). -/
def facQ (R : CPoly ℚ) : List (CPoly ℚ) :=
  match ZFB.factorZB (NFC.toZP R) with
  | some fs => fs.map fun Fz ↦ CPoly.trim (Fz.map fun a : ℤ ↦ (a : ℚ))
  | none => []

/-- (untrusted) The places `(ν, t₀, θ₀)` above the roots of `μ_D` with the primitive element
`θ₀ + c t₀`, and whether every factor gave one. -/
def candsC (μD : CPoly ℚ) (Fq : List (CPoly ℚ)) (c : ℚ) :
    List (CPoly ℚ × CPoly ℚ × CPoly ℚ) × Bool :=
  let R := resPoly μD Fq c
  if R.length < 2 ∨ R.length > 13 then ([], true) else
  let νs := ((facQ R).map fun ν ↦
    CPoly.smul (1 / CPoly.lead ν) ν).eraseDups.filter fun ν ↦ decide (2 ≤ ν.length)
  let rs := νs.map fun ν ↦
    let g := gcdKP ν (μD.length + Fq.length + 2) (μD.map fun q ↦ [q])
      (evYK ν Fq [[0, 1], [-c]])
    if g.length ≠ 2 then none else
    let pa := redK ν (CPoly.neg (CPoly.mul (g.getD 0 []) (invK ν (g.getD 1 []))))
    some (ν, pa, redK ν (CPoly.sub [0, 1] (CPoly.smul c pa)))
  (rs.filterMap id, rs.all Option.isSome)

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- (untrusted) The place with its Bezout identities. -/
def mkPl {α : Type} (O : COps α) (η : α) (Pp fp : List (GPoly α)) (D μ pa pb : GPoly α) :
    FinPl α :=
  let bz : GPoly α → GPoly α × GPoly α := fun a ↦
    let u := invModU O μ a
    (u, (GPoly.divMod O (GPoly.sub O [O.one] (GPoly.mul O u a)) μ).1)
  let D1 := compG O (GPoly.derivX O D) pa
  let A := evAtG O fp pa pb
  let b1 := bz (GPoly.derivX O μ)
  let bF := bz (evAtG O (curveDCs O Pp) pa pb)
  let bD := bz D1
  let bG := bz (FR.resG O η A D1)
  { μ := μ, u1 := b1.1, v1 := b1.2, pa := pa, pb := pb,
    qD := (GPoly.divMod O (compG O D pa) μ).1,
    qF := (GPoly.divMod O (curveAt O Pp pa pb) μ).1,
    uF := bF.1, vF := bF.2, uD := bD.1, vD := bD.2, uG := bG.1, vG := bG.2 }

/-- (untrusted) The rational polynomial of a code polynomial, if it is one. -/
def ratP (m : ℕ) (p : GPoly (LC m)) : Option (CPoly ℚ) :=
  (Front.allSomeL (p.map fun q ↦ P193.ratOfLC m (redL Fc ks m q))).map CPoly.trim

/-- **The proposal** (unverified): a finite place above a root of `D` that passes the check
`finResChk`, searched among the places defined over `ℚ`-rational data. -/
def finResFind (m : ℕ) (η : LC m) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) :
    Option (FinPl (LC m)) :=
  let O := MOr Fc ks m
  let Dt := GPoly.trim O D
  let lci := O.inv (Dt.getLastD O.one)
  match ratP Fc ks m (GPoly.smul O lci Dt), Front.allSomeL (Pp.map (ratP Fc ks m)) with
  | some Dq, some Fq0 =>
    if Dq.length < 2 ∨ Dq.length > 9 then none else
    let Fq := Fq0 ++ [[1]]
    let μs := (facQ Dq).eraseDups.filter fun μ ↦ decide (2 ≤ μ.length)
    let toG : CPoly ℚ → GPoly (LC m) := fun p ↦ p.map (P193.qC O)
    let tryC : ℚ → Option (FinPl (LC m)) × Bool := fun c ↦
      μs.foldl (fun (acc : Option (FinPl (LC m)) × Bool) μD ↦
        if acc.1.isSome then acc else
        let cs := candsC μD Fq c
        (cs.1.findSome? fun νab ↦
          let pl := mkPl O η Pp fp D (toG νab.1) (toG νab.2.1) (toG νab.2.2)
          if finResChk Fc ks m η Pp fp D pl then some pl else none, acc.2 && cs.2)) (none, true)
    let r0 := tryC 0
    if r0.1.isSome ∨ r0.2 then r0.1 else
    let r1 := tryC 1
    if r1.1.isSome ∨ r1.2 then r1.1 else (tryC 2).1
  | _, _ => none

end Curves.MT.P209
