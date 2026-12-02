import RischTragerBronstein.Mixed.UnifiedTrigLinK

/-!
# Do the arguments of the sines and the cosines satisfy an integer relation? (a gate, speed only)

The deciders of the classes of terms of one character (`tDecideXBCK`, `tDecideXBMK`, …) read the
sines and the cosines of the arguments `bⱼ` through independent nodes `exp(i bⱼ)`. When the
arguments satisfy an integer relation in the normal form over `x` and the nodes
(`2 sin(x + eˣ) sin(eˣ) + 2 cos(x + 2eˣ) + cos(x + 2eˣ + 1)`: `(x + eˣ) − eˣ = x`,
`(x + eˣ) + eˣ = x + 2eˣ`), the linearization `TL.trigLin` / `TL.trigLinK` merges them, and the
class deciders on the expression as given spend seconds before they give no answer.

`TL.linMerges bs e` (untrusted, no part of any theorem): the plan of `TL.linPlan` (after
`normDep` when it applies, as `trigLin` does) assigns two terms with vectors other than `±β` to
one argument, a vector other than `±eⱼ` to the old argument `j`, or a nonzero vector to the zero
form. The tool runs `trigL` and `trigLK` first on such inputs.
-/

namespace Uni

namespace TL

/-- `β = ±γ`. -/
def pmEq (β γ : List ℤ) : Bool := vzero (vadd β (vneg γ)) || vzero (vadd β γ)

/-- **A merge in the plan**: a relation between the arguments is used. -/
def mergesP (n : ℕ) (P : Plan) : Bool :=
  let ts := (P.L.zip P.asg).filter fun ta ↦ !vzero ta.1.1
  ts.any fun ta ↦
    match ta.2 with
    | none => true
    | some (m, _) =>
      (decide (m < n) && !pmEq ta.1.1 (vunit n m 1)) ||
        ts.any fun tb ↦
          match tb.2 with
          | some (m', _) => decide (m' = m) && !pmEq ta.1.1 tb.1.1
          | none => false

/-- **The arguments of `e` satisfy an integer relation used by the linearization.** -/
def linMerges (bs : List UE) (e : UTN) : Bool :=
  let be : List UE × UTN :=
    if depOK (e.shadow bs) then
      (bs.map (depPlan (e.shadow bs)).sub, e.mapU (depPlan (e.shadow bs)).sub)
    else (bs, e)
  match linPlan be.1 be.2 with
  | some P => mergesP be.1.length P
  | none => false

end TL

end Uni
