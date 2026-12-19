import RischTragerBronstein.Mixed.FrontNKW
import RischTragerBronstein.Mixed.FrontTotal
import RischTragerBronstein.Mixed.Unified

/-!
# The non-Kummer front end over the line, for the CLI (a183)

`Mixed/FrontNK.lean` and `Mixed/FrontNKW.lean` decide `∫ ∑ⱼ eⱼ θʲ` for
`θⁿ + ∑ᵢ aᵢ θⁱ = 0` over a tower whose top generator is a logarithm, the curve with a single
place at infinity (`frontNKLog`, `frontNKLog_sound`; with the antiderivative `frontNKLogW`,
`frontNKLogW_valid`). Here, for the base line `y = x` used by `rtb`:

* `frontNKLine_sound`, `frontNKLineW_valid`: the two theorems with the hypotheses on the base
  curve discharged (`lineC_monic`, `lineC_deg`, `Uni.UE.lineIrr`);
* `frontNKWhy`: when `frontNKLog` has no answer, the first check that fails, as a text (the
  refusal printed by `rtb`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

/-- The base line `y = x` of the CLI. -/
abbrev nkLine : BPoly ℚ := lineC [0, -1]

/-- **Why `frontNKLog` has no answer**: the first check of `frontNKLog` that fails. -/
def frontNKWhy (Fc : BPoly ℚ) (ps es : List EE) (N : ℕ) : String :=
  match (nkE ps es).nodesOf.length with
  | 0 => "no logarithm in the curve or in the integrand (an algebraic function of x alone)"
  | m + 1 =>
    let K := ksOf Fc (nkE ps es)
    let lv := lvOf Fc (nkE ps es)
    if !(curveShape Fc && certC Fc K lv (m + 1)) then
      "the tower of the logarithms and exponentials of the input is not certified (certC: a " ++
        "generator that is not transcendental over the ones before it, or outside the class)"
    else
    match K m with
    | .exp _ =>
      "the top generator of the tower is an exponential: the non-Kummer deciders over an " ++
        "exponential (nk_decidesTEV, nk_decidesTRE) have no front end"
    | .prim _ =>
      let cp : EE → Option (GPoly (LC m)) := fun e ↦
        (comp Fc (nkE ps es).nodesOf K (m + 1) e).bind (polyOf Fc m K)
      match allSomeL (ps.map cp), allSomeL ((List.range ps.length).map fun j ↦
          cp (es.getD j (EE.cst 0))) with
      | none, _ =>
        "a coefficient of the curve is not a polynomial in the top logarithm of the tower"
      | some _, none =>
        "a coefficient of the integrand (a polynomial in y of degree below that of the curve) " ++
          "is not a polynomial in the top logarithm of the tower (a denominator in the " ++
          "logarithm: nk_iffTVR has no front end)"
      | some Pp, some _ =>
        if !(nkShape Fc K m Pp) then
          "the curve y^n + sum a_i y^i has not the shape of a single place at infinity over " ++
            "the top logarithm t (nkShape: deg_t a_0 = d > 0, gcd(n, d) = 1, " ++
            "n deg_t a_i < d (n - i)); the deciders for several places (nk_decidesTR, " ++
            "nkInfVG) have no front end"
        else if !(traceC Fc K m (nkPC Fc K m Pp) (traceCodes Fc K m (nkPC Fc K m Pp))) then
          "the power sums of the curve were not confirmed (traceC)"
        else
          "the exact part (searchTVP on the basis of the shape) or the trace part (elM, bound " ++
            toString N ++ ") has no answer"

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontNKLog` over the line is correct**: for every realization `T` of the
compiled tower and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ` generating `L` over it. -/
theorem frontNKLine_sound (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKLog nkLine ps es N = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKLog_sound (lineC_monic _) (lineC_deg _) ps es N b hb T hn θ hθ hgen

/-- **The printed answer is the answer of `frontNKLog`**: `frontNKLogW` answers as `frontNKLog`
(`frontNKLogW_isSome`), so "not elementary" (`some none`) and "elementary" (`some (some _)`) are
the decisions of `frontNKLine_sound`. -/
theorem frontNKLineW_dec (ps es : List EE) (N : ℕ) (o : Option NKFW)
    (h : frontNKLogW nkLine ps es N = some o) :
    frontNKLog nkLine ps es N = some o.isSome := by
  rw [← frontNKLogW_isSome, h]; rfl

end Curves.MT.Front
