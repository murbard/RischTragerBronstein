import RischTragerBronstein.Mixed.ConstMove
import RischTragerBronstein.Mixed.ConstPointCert
import RischTragerBronstein.Mixed.ConstPointProp

/-!
# One pole at a time: the check and the route (a104), definitions

`supPtsPC` checks, for `∫ (A₀ + A₁ y)/D` on `y² = f(x)` (`deg f` odd), with all the data given:

* the Hermite reduction over `ℚ` (`linSolve` on the system of `compData`, over `ℚ`, not over the
  field of the poles): `f A₁ D S = S L_D(W) + D² T`, `S` the part of `D` prime to `f`;
* `L` with `T − f L = S Q'`, `deg L < deg S` (then `T/(f S) = L/S + Q'/f`, `L/S` split over the
  roots `aᵢ` of `S` in any field: `∑ᵢ (L(aᵢ)/S′(aᵢ))/(x − aᵢ)`);
* an irreducible factor `S_T` of `S`, a field `ℚ[θ]/(M₁)` with `α`, `β`: `S_T(α) = 0`,
  `β² = f(α)`, `β ≠ 0`, `L(α) ≠ 0` (the residue at `(α, β)` is nonzero);
* the prime certificate `pCert` (`S`, `S_T`, `f` given over `ℤ` up to the checked scalings);
* the torsion oracle over `ℚ[θ]/(M₁)` on `2 (α, β)` (that is, `(α, β) − (α, −β)`): infinite order.

`supPtsP` proposes the data (`PP.invL`, the factors of `S` by `ZFB.factorZB`, `PP.orbitField`,
`PP.certP`) for each factor of `S` in turn.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

/-- `μ = 1/2`. -/
def halfQ : ℚ := ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)

/-- The Hermite solution `(W, T)` over `ℚ` (as `compData`). -/
def hermQ (f A1 D : CPoly ℚ) : Option (CPoly ℚ × CPoly ℚ) :=
  let S := nbPartK f D
  let nT := (mul f A1).length + D.length + S.length + f.length + 3
  (linSolve (colsS halfQ f D S D.length nT) (mul (mul (mul f A1) D) S)).map fun cs ↦
    (cs.take D.length, cs.drop D.length)

/-- The proposal of the two primes (untrusted): `PF.hintT`, refused over a field of degree more
than 4 when the multiple `t` tested over the field itself exceeds 8 (that test is the cost:
`√(e⁵ˣ + eˣ + 1)/(e⁴ˣ + 2)`, `t = 37` over a field of degree 8, more than 40 s). -/
def ptHint (M1 : CPoly ℚ) [Fact (Irreducible (toPoly M1))] (f : CPoly ℚ) (B np maxOrd : ℕ)
    (l : List (NF M1 × NF M1 × ℕ)) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let f1 := liftK (K := NF M1) f
  (PF.hintT (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 2) (primesBelow B) np maxOrd f1
    2 l).bind fun h ↦
    if Kron.degC M1 ≤ 4 ||
        Nat.gcd (h.2.2.1 * h.1 ^ (h.2.2.1 + h.2.2.2)) (h.2.2.2 * h.2.1 ^ (h.2.2.1 + h.2.2.2)) ≤ 8
    then some h else none

/-- The oracle's verdict on `2 (α, β)` over `ℚ[θ]/(M₁)`: infinite order. -/
def pointNonTors (M1 : CPoly ℚ) [Fact (Irreducible (toPoly M1))] (f : CPoly ℚ) (α β : NF M1)
    (B np maxOrd : ℕ) : Bool :=
  let f1 := liftK (K := NF M1) f
  squarefreeCheck f1 && decide (Nat.Coprime 2 (f1.length - 1)) &&
    match torsOracleF (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 2)
        (ptHint M1 f B np maxOrd) f1 2 [(α, β, 2)] with
    | some none => true
    | _ => false

/-- **The check with all the data given.** `true`: not elementary. -/
def supPtsPC (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (L ST M1 αr βr : CPoly ℚ)
    (SZ STZ fZ : List ℤ) (κS κT d : ℚ) (p : ℕ) (rs : List ℕ) (r0 : ℕ) (B np maxOrd : ℕ) :
    Bool :=
  let S := nbPartK f D
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime 2 (f.length - 1)) && !isZero D && squarefreeCheck S &&
      decide (L.length < (trim S).length) && Kron.irredQ ST && isZero (divMod S ST).2 &&
      decide (κS ≠ 0) && decide (κT ≠ 0) && decide (d ≠ 0) &&
      decide (trim (SZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κS S)) &&
      decide (trim (STZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κT ST)) &&
      decide (trim (fZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul (d * d) f)) &&
      PC.pCert p SZ STZ fZ rs r0 && decide ((trim (egcd S f).1).length = 1) then
    match hermQ f (A.getD 1 []) D with
    | some (_, T) =>
      if isZero (divMod (sub T (mul f L)) S).2 then
        if hM : Kron.irredQ M1 = true then
          haveI : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM⟩
          let α := NFC.mk M1 αr
          let β := NFC.mk M1 βr
          decide (evalC (liftK (K := NF M1) ST) α = 0) &&
            decide (β * β = evalC (liftK (K := NF M1) f) α) && decide (β ≠ 0) &&
            decide (evalC (liftK (K := NF M1) L) α ≠ 0) &&
            pointNonTors M1 f α β B np maxOrd
        else false
      else false
    | none => false
  else false

/-- The scaling `d` of `f` to integer coefficients (`d² f ∈ ℤ[x]`). -/
def denF (f : CPoly ℚ) : ℚ := (f.foldl (fun l q ↦ Nat.lcm l q.den) 1 : ℕ)

/-- **The route** (proposals, then `supPtsPC`): the factors of `S` by increasing degree; the
bound on the reduced orders is `maxOrd` over a field of degree at most 4, `maxOrd8` above (the
test over the field of the point grows with the orders and the degree). -/
def supPtsP (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (cap PB B np maxOrd maxOrd8 : ℕ) :
    Bool :=
  let S := trim (nbPartK f D)
  if S.length ≤ 1 then false else
  match hermQ f (A.getD 1 []) D with
  | none => false
  | some (_, T) =>
    let L := PP.invL f S T
    match ZFB.factorZB (toZP S) with
    | none => false
    | some facs =>
      let facs := facs.mergeSort fun a b ↦ a.length ≤ b.length
      let SZ := toZP S
      let κS : ℚ := (SZ.getLastD 0 : ℚ) / S.getLastD 1
      let d := denF f
      let fZ : List ℤ := f.map fun q ↦ (q * d * d).num
      facs.any fun STZ ↦
        let ST : CPoly ℚ := STZ.map fun a : ℤ ↦ (a : ℚ)
        if ST.length ≤ 1 then false else
        match PP.orbitField cap f ST with
        | none => false
        | some (M1, αr, βr) =>
          match PP.certP PB SZ STZ fZ with
          | none => false
          | some (p, rs, r0) =>
            supPtsPC f A D L ST M1 αr βr SZ STZ fZ κS 1 d p rs r0 B np
              (if Kron.degC M1 ≤ 4 then maxOrd else maxOrd8)

end Sup
