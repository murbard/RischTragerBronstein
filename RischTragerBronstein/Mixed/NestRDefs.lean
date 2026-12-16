import RischTragerBronstein.Computable.NestP
import RischTragerBronstein.Computable.GReduce

/-!
# Towers of primitives with nested data, with reduced codes: the algorithm (a135)

The algorithm of `Computable/NestP.lean` (`colsOf`, `consys`, `paramLim`, `paramElem`, `nestCert`,
`elemN`), word for word, over the operations `opsQ ηs m` of `Kₘ` in which **every operation is
followed by the reduction `redF`**: a fraction with a constant denominator is divided out, any
other one is divided by the gcd of its numerator and denominator (`GPoly.redFrac`). The values are
those of `Tower.NestP` (`redF_sem`), the codes stay small: on the tower `ℚ(x)(log x)(log log x)
(atan x)` the decision of `log log x · atan x / x` takes 0.06 s instead of 19 s.
The generic parts (`paramPoly`, `polyElem`, …) are those of `Tower.NestP`.
-/

namespace Tower.NestR

open CPoly Tower.PrimN Tower.NestP

/-- **The reduction of a fraction**: a constant denominator divided out, else `GPoly.redFrac`. -/
def redF {α : Type} (O : COps α) (q : GPoly α × GPoly α) : GPoly α × GPoly α :=
  if GPoly.isZero O q.2 then q else
    let d := GPoly.trim O q.2
    if d.length = 1 then
      (GPoly.trim O (GPoly.smul O (O.inv (d.getD 0 O.one)) q.1), [O.one])
    else GPoly.redFrac O q

/-- The operations of `Kₘ` (`tₘ′ = ηs m`), every result reduced by `redF`. -/
def opsQ (ηs : (m : ℕ) → Code (m + 1)) : (m : ℕ) → COps (Code (m + 1))
  | 0 => ops₁g ℚ
  | m + 1 => ((opsQ ηs m).monomial [ηs m]).normalizeBy (redF (opsQ ηs m))

/-- **Columns of the constant system** `∑ cⱼ vⱼ = 0` over `ℚ`. -/
def colsOf (ηs : (m : ℕ) → Code (m + 1)) : (m : ℕ) → List (Code (m + 1)) → List (CPoly ℚ)
  | 0, vs =>
    cross CPoly.mul [1] (vs.map fun v ↦
      if CPoly.isZero (v : GFrac ℚ).2 then (([] : CPoly ℚ), ([1] : CPoly ℚ)) else v)
  | m + 1, vs =>
    let O := opsQ ηs m
    let N := cross (GPoly.mul O) [O.one] (vs.map fun v ↦
      if GPoly.isZero O v.2 then (([] : GPoly (Code (m + 1))), [O.one]) else v)
    let K := (N.map List.length).foldr max 0
    let blocks := (List.range K).map fun k ↦ colsOf ηs m (N.map fun p ↦ p.getD k O.zero)
    glueU vs.length (maxLen blocks) blocks

/-- **A basis of the constant solutions** of `∑ cⱼ vⱼ = 0`, `vⱼ ∈ Kₘ`. -/
def consys (ηs : (m : ℕ) → Code (m + 1)) (m : ℕ) (vs : List (Code (m + 1))) : List (CPoly ℚ) :=
  nullBasis (colsOf ηs m vs)

/-- **Parametric limited integration** in `Kₘ`. -/
def paramLim (ηs : (m : ℕ) → Code (m + 1)) : (m : ℕ) → List (Code (m + 1)) →
    List (List ℚ × Code (m + 1))
  | 0, W =>
    (consys ηs 0 (W.map logPart)).map fun u ↦
      let e := (List.range W.length).map fun i ↦ u.getD i 0
      (e, lcombCode (ops₁g ℚ) (cstN 0) e (W.map fun w ↦ ratPart (ratInt w)))
  | m + 1, W =>
    let O := opsQ ηs m
    let O' := opsQ ηs (m + 1)
    let n := W.length
    let H := W.map fun w ↦
      let w' := if GPoly.isZero O w.2 then (([] : GPoly (Code (m + 1))), [O.one]) else w
      GPoly.hermite O [ηs m] w'.1 w'.2
    let QR := H.map fun h ↦ GPoly.divMod O h.b h.s
    let U := consys ηs (m + 1)
      ((List.zip QR H).map fun p ↦ ((p.1.2, p.2.s) : Code (m + 2)))
    let E := U.map fun u ↦ (List.range n).map fun i ↦ u.getD i 0
    let Pu := E.map fun e ↦ lcombGP O (cstN m) e (QR.map Prod.fst)
    let Gu := E.map fun e ↦ lcombCode O' (cstN (m + 1)) e
      (H.map fun h ↦ ((h.gn, h.gd) : Code (m + 2)))
    (paramPoly O (cstN m) (ηs m) (paramLim ηs m) Pu).map fun r ↦
      (vcomb n r.1 E, O'.add (lcombCode O' (cstN (m + 1)) r.1 Gu) ((r.2, [O.one]) : Code (m + 2)))

/-- **Parametric elementary integration** in `Kₘ`: a basis of the `c ∈ ℚⁿ` (complete over the
constants) for which `∑ cᵢ wᵢ` has an elementary integral. -/
def paramElem (ηs : (m : ℕ) → Code (m + 1)) : (m : ℕ) → List (Code (m + 1)) → List (List ℚ)
  | 0, W => (List.range W.length).map (unitV W.length)
  | m + 1, W =>
    let O := opsQ ηs m
    let n := W.length
    let H := W.map fun w ↦
      let w' := if GPoly.isZero O w.2 then (([] : GPoly (Code (m + 1))), [O.one]) else w
      GPoly.hermite O [ηs m] w'.1 w'.2
    let QR := H.map fun h ↦ GPoly.divMod O h.b h.s
    let S := lcmList O (H.map fun h ↦ h.s)
    if GPoly.squarefreeCheck O S && H.all (fun h ↦ GPoly.isZero O (GPoly.divMod O S h.s).2) then
      let N := (List.zip QR H).map fun p ↦ GPoly.mul O p.1.2 (GPoly.divMod O S p.2.s).1
      let Tt := N.map fun Ni ↦
        (GPoly.divMod O (residueTestCode O (GPoly.residuePoly O [ηs m] Ni S) S) S).2
      let U1 := consys ηs (m + 1) (Tt.map fun T ↦ ((T, [O.one]) : Code (m + 2)))
      let E1 := U1.map fun u ↦ (List.range n).map fun i ↦ u.getD i 0
      let Pu := E1.map fun e ↦ lcombGP O (cstN m) e (QR.map Prod.fst)
      (polyElem O (cstN m) (ηs m) (paramLim ηs m) (paramElem ηs m) Pu).map fun δ ↦
        vcomb n δ E1
    else []

/-- **Independence certificate** for the nested tower of height `n`: for each `m < n`, `ηₘ` has no
antiderivative in `Kₘ` (every basis vector of the parametric problem `y′ = c ηₘ` has `c = 0`). -/
def nestCert (ηs : (m : ℕ) → Code (m + 1)) (n : ℕ) : Bool :=
  (List.range n).all fun m ↦ (paramLim ηs m [ηs m]).all fun r ↦ r.1.getD 0 0 == 0

/-- **Does `A ∈ Kₘ` have an elementary integral?** (`[1]` is in the span of the basis for `[A]`.) -/
def elemN (ηs : (m : ℕ) → Code (m + 1)) (m : ℕ) (A : Code (m + 1)) : Bool :=
  (paramElem ηs m [A]).any fun e ↦ e.getD 0 0 ≠ 0

end Tower.NestR
