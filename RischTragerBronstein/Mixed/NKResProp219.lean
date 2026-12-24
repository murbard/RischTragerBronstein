import RischTragerBronstein.Mixed.NKResTower219
import RischTragerBronstein.Mixed.NKRedChk219
import RischTragerBronstein.Mixed.NKResProp209

/-!
# (a219) Proposals for the non-Kummer front end: reduction, places, Hermite reduction (unverified)

Nothing is proved in this file; every result is checked exactly by the verified front end
(`Mixed/FrontNKRes219.lean`).

* `redQ`: the reduction certificate `Red` of an integrand `Nu/De` modulo the curve: the inverse
  of `De` by a remainder sequence with cofactors in `Fₘ[t][Y]`, common denominators first, then
  products of polynomials in `t` only (the generic route `invModU`, `nkRedR` multiplies and
  adds fractions in `t`, a gcd at every step).
* `resGate`: is `Bⁿ ≡ 0` modulo the curve and `D`? (necessary for a residue-free certificate
  `Bᵏ ≡ U D`, `k ≤ n`, of a189; `nkResK` searches that certificate at a much higher cost).
* `finResFindW`: the place search of a209 (`P209.candsC`) for a top generator of either kind,
  above the simple roots of the reduced denominator only; the Bezout identities over `ℚ` when the
  polynomial to invert is a scalar of `Fₘ` times a rational polynomial (`bzF`).
* `hermProp`: a Hermite reduction on the curve, in the basis `1, θ, …, θⁿ⁻¹`. For
  `f = ∑ⱼ (fpⱼ/D) θʲ`, `D = U Vᵏ` with `V` squarefree, prime to `U`, `k ≥ 2` the largest
  multiplicity: with `Bⱼ ≡ −fpⱼ / ((k − 1) U V′) mod V` (`V′` the derivative of `V(t)`), the
  function `f − (∑ⱼ (Bⱼ/V^{k−1}) θʲ)′` has poles of order at most `k − 1` above the roots of `V`
  that are not branch points. The steps are repeated; the result is `W = Wn(θ)/Wd` and the
  coordinates proposed for `f − W′`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT.P219

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX Curves.MT.FR

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-! ### The reduction with common denominators -/

/-- (untrusted) A fraction divided by the gcd of its terms. -/
def redF (m : ℕ) (c : GPoly (LC m) × GPoly (LC m)) : GPoly (LC m) × GPoly (LC m) :=
  let O := MOr Fc ks m
  let g := GPoly.trim O (GPoly.egcd O c.1 c.2).1
  if g.length ≤ 1 then c else ((GPoly.divMod O c.1 g).1, (GPoly.divMod O c.2 g).1)

/-- (untrusted) Numerators over a common denominator. -/
def cden (m : ℕ) (p : List (GPoly (LC m) × GPoly (LC m))) :
    List (GPoly (LC m)) × GPoly (LC m) :=
  let O := MOr Fc ks m
  let L := lcmGL O (p.map fun c ↦ c.2)
  (p.map fun c ↦ GPoly.mul O c.1 (GPoly.divMod O L c.2).1, L)

/-- The operations on fractions without normalization (used on fractions of denominator 1). -/
def O1q (m : ℕ) : COps (LC (m + 1)) := (MOr Fc ks m).monomial (wKC (MO Fc ks m) (ks m))

/-- (untrusted) The product of two polynomials in `Y` with coefficients polynomials in `t`,
modulo the curve: `n` coefficients. -/
def pmr (m : ℕ) (Pp : List (GPoly (LC m))) (a b : List (GPoly (LC m))) : List (GPoly (LC m)) :=
  let O := MOr Fc ks m
  let Oq := O1q Fc ks m
  let c1 : GPoly (LC m) → LC (m + 1) := fun p ↦ (p, [O.one])
  let P : GPoly (LC (m + 1)) := Pp.map c1 ++ [c1 [O.one]]
  let r := remP Oq P (GPoly.mul Oq (a.map c1) (b.map c1))
  (List.range Pp.length).map fun j ↦
    match r[j]? with
    | none => []
    | some q => GPoly.smul O (O.inv (q.2.getD 0 O.one)) q.1

section YPoly

variable {α : Type} (O : COps α)

/-- A polynomial in `Y` (a list of polynomials in `t`) without its zero leading coefficients. -/
def yTrim (p : List (GPoly α)) : List (GPoly α) :=
  (p.reverse.dropWhile (GPoly.isZero O)).reverse

/-- The difference of two polynomials in `Y`. -/
def ySub : List (GPoly α) → List (GPoly α) → List (GPoly α)
  | [], q => q.map (GPoly.neg O)
  | p, [] => p
  | a :: p, b :: q => GPoly.sub O a b :: ySub p q

/-- The product by a polynomial in `t`. -/
def yScal (a : GPoly α) (p : List (GPoly α)) : List (GPoly α) := p.map (GPoly.mul O a)

/-- (untrusted) Pseudo-division with a cofactor: `(r₀, s₀)` reduced by `(r₁, s₁)` (`l₁` the
leading coefficient of `r₁`, `d₁` its length) while `deg r₀ ≥ deg r₁`. -/
def yPrem (r1 s1 : List (GPoly α)) (l1 : GPoly α) (d1 : ℕ) :
    ℕ → List (GPoly α) × List (GPoly α) → List (GPoly α) × List (GPoly α)
  | 0, x => x
  | fuel + 1, (r0, s0) =>
    let r0 := yTrim O r0
    if r0.length < d1 then (r0, s0) else
    let l0 := r0.getLastD []
    let sh : List (GPoly α) → List (GPoly α) := fun p ↦ List.replicate (r0.length - d1) [] ++ p
    yPrem r1 s1 l1 d1 fuel (ySub O (yScal O l1 r0) (sh (yScal O l0 r1)),
      ySub O (yScal O l1 s0) (sh (yScal O l0 s1)))

/-- A polynomial in `t` divided by its leading coefficient. -/
def monT (p : GPoly α) : GPoly α :=
  let q := GPoly.trim O p
  GPoly.smul O (O.inv (q.getLastD O.one)) q

/-- (untrusted) The gcd of two polynomials in `t`, every remainder made monic (the remainders
of the plain algorithm have coefficients that grow at every step). -/
def gcdM : ℕ → GPoly α → GPoly α → GPoly α
  | 0, a, _ => a
  | fuel + 1, a, b =>
    let b := GPoly.trim O b
    if b.isEmpty then a else
    let b := monT O b
    gcdM fuel b (GPoly.divMod O a b).2

/-- (untrusted) The gcd of a list of polynomials in `t`. -/
def gcdL (l : List (GPoly α)) : GPoly α :=
  l.foldl (fun g b ↦
    if GPoly.isZero O b then g else if GPoly.isZero O g then monT O b
    else if g.length ≤ 1 then g else gcdM O (g.length + 2) b g) []

/-- (untrusted) Divide the polynomials of a list by `g` (exact divisions). -/
def divL (g : GPoly α) (l : List (GPoly α)) : List (GPoly α) :=
  if g.length ≤ 1 then l else l.map fun b ↦ (GPoly.divMod O b g).1

/-- (untrusted) The pair without the common content of its two terms. -/
def yCont (x : List (GPoly α) × List (GPoly α)) : List (GPoly α) × List (GPoly α) :=
  let g := gcdL O (x.1 ++ x.2)
  (divL O g x.1, divL O g x.2)

/-- (untrusted) The remainder sequence with cofactors, until a constant in `Y`. -/
def yEuclid : ℕ → List (GPoly α) × List (GPoly α) → List (GPoly α) × List (GPoly α) →
    List (GPoly α) × List (GPoly α)
  | 0, _, x => x
  | fuel + 1, (r0, s0), (r1, s1) =>
    let r1 := yTrim O r1
    if r1.length ≤ 1 then (r1, s1) else
    yEuclid fuel (r1, s1)
      (yCont O (yPrem O r1 s1 (r1.getLastD []) r1.length (r0.length + 2) (r0, s0)))

end YPoly

/-- **The reduction certificate** (unverified) of `Nu/De` modulo the curve: the inverse of `De`
by a remainder sequence in `Fₘ[t][Y]` with cofactors (no fraction), then `Nu · Ṽ` modulo the
curve over the common denominator, a single gcd. -/
def redQ (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) : Red m :=
  let O := MOr Fc ks m
  let de := cden Fc ks m (De.map (redF Fc ks m))
  let P := Pp ++ [[O.one]]
  let r1 := yPrem O P [] [O.one] P.length (de.1.length + 2) (de.1, [[O.one]])
  let rs := yEuclid O (P.length + 2) (P, []) (yCont O r1)
  let R0 := rs.1.getD 0 []
  let V0 := yScal O de.2 rs.2
  let g := gcdL O (R0 :: V0)
  let R := (divL O g [R0]).getD 0 []
  let Vt := divL O g V0
  let nu := cden Fc ks m (Nu.map (redF Fc ks m))
  let B := pmr Fc ks m Pp nu.1 Vt
  let den := GPoly.trim O (GPoly.mul O R nu.2)
  let g2 := gcdL O (den :: B)
  let D := GPoly.trim O ((divL O g2 [den]).getD 0 [])
  let li := O.inv (D.getLastD O.one)
  { Vt := Vt, R := R, fp := (divL O g2 B).map (GPoly.smul O li), D := GPoly.smul O li D }

/-- (untrusted) `Bⁿ ≡ 0` modulo the curve and `D`: necessary for a residue-free certificate
`Bᵏ ≡ U D`, `k ≤ n`. -/
def resGate (m : ℕ) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) : Bool :=
  let O := MOr Fc ks m
  let red : List (GPoly (LC m)) → List (GPoly (LC m)) := fun l ↦
    l.map fun p ↦ (GPoly.divMod O p D).2
  let B := red fp
  let Bn := (List.range (Pp.length - 1)).foldl (fun acc _ ↦ red (pmr Fc ks m Pp acc B)) B
  Bn.all (GPoly.isZero O)

/-! ### Places -/

/-- (untrusted) Bezout coefficients `u a + v μ = 1` by the extended Euclid of the codes. -/
def bzG {α : Type} (O : COps α) (μ a : GPoly α) : GPoly α × GPoly α :=
  let u := invModU O μ a
  (u, (GPoly.divMod O (GPoly.sub O [O.one] (GPoly.mul O u a)) μ).1)

/-- (untrusted) `a = s • a₀` with `s` the leading coefficient and `a₀` a rational polynomial, if
it is so. -/
def ratScale (m : ℕ) (a : GPoly (LC m)) : Option (LC m × CPoly ℚ) :=
  let O := MOr Fc ks m
  let a1 := GPoly.trim O a
  match a1.getLast? with
  | none => none
  | some s =>
    let si := O.inv s
    (Front.allSomeL (a1.map fun q ↦ P193.ratOfLC m (redL Fc ks m (O.mul q si)))).map
      fun a0 ↦ (s, a0)

/-- (untrusted) Bezout coefficients `u a + v μ = 1`, over `ℚ` when `a` is a scalar times a
rational polynomial; the third component: `some true` when the identity was confirmed over `ℚ`,
`some false` when `a` is not invertible modulo `μ`, `none` when the generic route was taken. -/
def bzF (m : ℕ) (μq : CPoly ℚ) (μ a : GPoly (LC m)) :
    GPoly (LC m) × GPoly (LC m) × Option Bool :=
  let O := MOr Fc ks m
  if GPoly.isZero O a then ([], [], some false) else
  match ratScale Fc ks m a with
  | some sa =>
    let u0 := P209.invK μq sa.2
    let dm := CPoly.divMod (CPoly.sub [1] (CPoly.mul u0 sa.2)) μq
    if (CPoly.trim dm.2).isEmpty then
      (GPoly.smul O (O.inv sa.1) (u0.map (P193.qC O)), dm.1.map (P193.qC O), some true)
    else ([], [], some false)
  | none =>
    let b := bzG O μ a
    (b.1, b.2, none)

/-- (untrusted) The place with its Bezout identities, for the generator of level `m`; `some
false` as soon as one identity is known to fail. -/
def mkPlQ (m : ℕ) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) (μq : CPoly ℚ)
    (pa pb : GPoly (LC m)) : FinPl (LC m) × Option Bool :=
  let O := MOr Fc ks m
  let ω := wKC (MO Fc ks m) (ks m)
  let μ := μq.map (P193.qC O)
  let E := GPoly.mul O (compG O ω pa) (compG O (GPoly.derivX O D) pa)
  let A := evAtG O fp pa pb
  let bad : FinPl (LC m) × Option Bool :=
    ({ μ := μ, u1 := [], v1 := [], pa := pa, pb := pb, qD := [], qF := [], uF := [], vF := [],
       uD := [], vD := [], uG := [], vG := [] }, some false)
  let bG := bzF Fc ks m μq μ (resGE O A E)
  if bG.2.2 == some false then bad else
  let bE := bzF Fc ks m μq μ E
  if bE.2.2 == some false then bad else
  let bF := bzF Fc ks m μq μ (evAtG O (curveDCs O Pp) pa pb)
  if bF.2.2 == some false then bad else
  let b1 := bzF Fc ks m μq μ (GPoly.derivX O μ)
  if b1.2.2 == some false then bad else
  ({ μ := μ, u1 := b1.1, v1 := b1.2.1, pa := pa, pb := pb,
     qD := (GPoly.divMod O (compG O D pa) μ).1,
     qF := (GPoly.divMod O (curveAt O Pp pa pb) μ).1,
     uF := bF.1, vF := bF.2.1, uD := bE.1, vD := bE.2.1, uG := bG.1, vG := bG.2.1 },
    if bG.2.2 == some true && bE.2.2 == some true && bF.2.2 == some true && b1.2.2 == some true
    then some true else none)

/-- **The proposal** (unverified): a finite place above a simple root of `D` (`t₀ ≠ 0` over an
exponential) with a non-constant residue, searched among the places defined over `ℚ`-rational
data (the search of a209, `P209.candsC`). -/
def finResFindW (m : ℕ) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) :
    Option (FinPl (LC m)) :=
  let O := MOr Fc ks m
  let Dt := GPoly.trim O D
  let lci := O.inv (Dt.getLastD O.one)
  match P209.ratP Fc ks m (GPoly.smul O lci Dt), Front.allSomeL (Pp.map (P209.ratP Fc ks m)) with
  | some Dq, some Fq0 =>
    if Dq.length < 2 ∨ Dq.length > 17 then none else
    let Fq := Fq0 ++ [[1]]
    let isExp : Bool := match ks m with
      | .prim _ => false
      | .exp _ => true
    let μs := (P209.facQ Dq).eraseDups.filter fun μ ↦ decide (2 ≤ μ.length) &&
      decide (μ.length ≤ 9) &&
      !(CPoly.trim (CPoly.divMod Dq (CPoly.mul μ μ)).2).isEmpty &&
      !(isExp && decide (μ.getD 0 0 = 0))
    let toG : CPoly ℚ → GPoly (LC m) := fun p ↦ p.map (P193.qC O)
    let tryC : ℚ → Option (FinPl (LC m)) × Bool := fun c ↦
      μs.foldl (fun (acc : Option (FinPl (LC m)) × Bool) μD ↦
        if acc.1.isSome then acc else
        let cs := P209.candsC μD Fq c
        (cs.1.findSome? fun νab ↦
          let pl := mkPlQ Fc ks m Pp fp D νab.1 (toG νab.2.1) (toG νab.2.2)
          match pl.2 with
          | some true => some pl.1
          | some false => none
          | none => if finResChkW Fc ks m Pp fp D pl.1 then some pl.1 else none,
          acc.2 && cs.2)) (none, true)
    let r0 := tryC 0
    if r0.1.isSome ∨ r0.2 then r0.1 else
    let r1 := tryC 1
    if r1.1.isSome ∨ r1.2 then r1.1 else (tryC 2).1
  | _, _ => none

/-! ### Hermite reduction on the curve -/

section Herm

variable {α : Type} (O : COps α)

/-- Remove the factors `t` (the place `t = 0` of an exponential is not a finite place). -/
def stripT : ℕ → GPoly α → GPoly α
  | 0, p => p
  | k + 1, p =>
    match p with
    | [] => []
    | c :: q => if O.isZero c && !q.isEmpty then stripT k q else p

/-- (untrusted) The product `V` of the factors of largest multiplicity `k` of `G`:
`(V, k)`. -/
def topMult : ℕ → GPoly α → ℕ → GPoly α × ℕ
  | 0, G, k => (G, k)
  | fuel + 1, G, k =>
    let G' := GPoly.trim O (GPoly.egcd O G (GPoly.derivX O G)).1
    if G'.length ≤ 1 then (G, k) else topMult fuel G' (k + 1)

/-- `qᵏ`. -/
def powP (q : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => GPoly.mul O (powP q k) q

end Herm

/-- The denominator without its factors `t` over an exponential. -/
def coreD (m : ℕ) (D : GPoly (LC m)) : GPoly (LC m) :=
  let Dt := GPoly.trim (MOr Fc ks m) D
  match ks m with
  | .prim _ => Dt
  | .exp _ => stripT (MOr Fc ks m) Dt.length Dt

/-- (untrusted) Has `D` a multiple root that is a finite place? -/
def hermNeeded (m : ℕ) (D : GPoly (LC m)) : Bool :=
  let D0 := coreD Fc ks m D
  decide (2 ≤ (topMult (MOr Fc ks m) D0.length D0 1).2)

/-- (untrusted) Has `D` a root that is a finite place? -/
def poleGate (m : ℕ) (D : GPoly (LC m)) : Bool := decide (2 ≤ (coreD Fc ks m D).length)

/-- (untrusted) Over an exponential: is there something the routes can use — a multiple root
of `D` that is a finite place, or a place found by `finResFindW`? (When there is none the
function refuses at once and the route tried after it keeps its time.) -/
def expGate (m : ℕ) (Pp fp : List (GPoly (LC m))) (D : GPoly (LC m)) : Bool :=
  poleGate Fc ks m D &&
    (hermNeeded Fc ks m D || (finResFindW Fc ks m Pp fp D).isSome)

/-- The data of a Hermite reduction: `W = Wn(θ)/Wd` and the coordinates `(fp, D)` proposed for
`f − W′`. -/
structure Herm (m : ℕ) where
  Wn : List (GPoly (LC m))
  Wd : GPoly (LC m)
  fp : List (GPoly (LC m))
  D : GPoly (LC m)

/-- (untrusted) One step of the Hermite reduction: the coefficients `Bⱼ/V^{k−1}` of `w` and the
coordinates of `f − w′`; `none` when `D` (without its factors `t` over an exponential) is
squarefree or the step is not possible. `θ′ = (∑ dθnⱼ θʲ)/dd`. -/
def hermStep (m : ℕ) (Pp : List (GPoly (LC m))) (dθn : List (GPoly (LC m))) (dd : GPoly (LC m))
    (fp : List (GPoly (LC m))) (D : GPoly (LC m)) :
    Option (List (GPoly (LC m) × GPoly (LC m)) × List (GPoly (LC m)) × GPoly (LC m)) :=
  let O := MOr Fc ks m
  let ω := wKC (MO Fc ks m) (ks m)
  let Dt := GPoly.trim O D
  let D0 := coreD Fc ks m D
  let Vk := topMult O D0.length D0 1
  if Vk.2 < 2 then none else
  let V := Vk.1
  let k := Vk.2
  let Vk1 := powP O V (k - 1)
  let Vkk := GPoly.mul O Vk1 V
  let U := (GPoly.divMod O Dt Vkk).1
  let V' := GPoly.derivT O ω V
  let c := GPoly.smul O (O.natCast (k - 1)) (GPoly.mul O U V')
  let I := invModU O V c
  if !(GPoly.isZero O (GPoly.divMod O (GPoly.sub O (GPoly.mul O I c) [O.one]) V).2) then none else
  let Bs := fp.map fun b ↦ (GPoly.divMod O (GPoly.mul O (GPoly.neg O b) I) V).2
  -- `(Bⱼ/V^{k−1})′ = t1ⱼ/Vᵏ`
  let t1 := Bs.map fun B ↦ GPoly.sub O (GPoly.mul O (GPoly.derivT O ω B) V)
    (GPoly.smul O (O.natCast (k - 1)) (GPoly.mul O B V'))
  -- `(∑ j Bⱼ θʲ⁻¹) θ′ = (∑ t2ⱼ θʲ)/dd`
  let dB := (List.range (Bs.length - 1)).map fun j ↦
    GPoly.smul O (O.natCast (j + 1)) (Bs.getD (j + 1) [])
  let t2 := pmr Fc ks m Pp dB dθn
  let den := GPoly.mul O Vkk dd
  let fl := (List.range Pp.length).map fun j ↦
    redF Fc ks m (GPoly.sub O (GPoly.mul O (fp.getD j []) den)
      (GPoly.mul O (GPoly.add O (GPoly.mul O (t1.getD j []) dd)
        (GPoly.mul O V (t2.getD j []))) Dt), GPoly.mul O Dt den)
  let r := cden Fc ks m fl
  some (Bs.map fun B ↦ (B, Vk1), r.1, r.2)

/-- (untrusted) The sum of two lists of fractions. -/
def addFr (m : ℕ) : List (GPoly (LC m) × GPoly (LC m)) → List (GPoly (LC m) × GPoly (LC m)) →
    List (GPoly (LC m) × GPoly (LC m))
  | [], q => q
  | p, [] => p
  | a :: p, b :: q =>
    redF Fc ks m (GPoly.add (MOr Fc ks m) (GPoly.mul (MOr Fc ks m) a.1 b.2)
      (GPoly.mul (MOr Fc ks m) b.1 a.2), GPoly.mul (MOr Fc ks m) a.2 b.2) :: addFr m p q

/-- (untrusted) The Hermite reduction: steps while there is a multiple factor. -/
def hermLoop (m : ℕ) (Pp : List (GPoly (LC m))) (dθn : List (GPoly (LC m)))
    (dd : GPoly (LC m)) :
    ℕ → List (GPoly (LC m) × GPoly (LC m)) → List (GPoly (LC m)) → GPoly (LC m) →
      List (GPoly (LC m) × GPoly (LC m)) × List (GPoly (LC m)) × GPoly (LC m)
  | 0, W, fp, D => (W, fp, D)
  | fuel + 1, W, fp, D =>
    match hermStep Fc ks m Pp dθn dd fp D with
    | none => (W, fp, D)
    | some r => hermLoop m Pp dθn dd fuel (addFr Fc ks m W r.1) r.2.1 r.2.2

/-- **The Hermite proposal** (unverified): `W = Wn(θ)/Wd` and the coordinates `(fp′, D′)`
proposed for `f − W′`; `none` when no step was made. -/
def hermProp (m : ℕ) (Pp : List (GPoly (LC m))) (dθ : GPoly (LC (m + 1)))
    (fp : List (GPoly (LC m))) (D : GPoly (LC m)) : Option (Herm m) :=
  let dc := cden Fc ks m (dθ.map (redF Fc ks m))
  let r := hermLoop Fc ks m Pp dc.1 dc.2 4 [] fp D
  if r.1.isEmpty then none else
  let w := cden Fc ks m r.1
  some { Wn := w.1, Wd := w.2, fp := r.2.1, D := r.2.2 }

end Curves.MT.P219
