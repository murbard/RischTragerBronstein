import RischTragerBronstein.Mixed.MultiProp229

/-!
# Examples for the reading of several radicals on one curve (a229)

Evaluations (`#guard`, compiled code: not kernel proofs) of the checker `Uni.MC.mChk`, the
reading and the classes on the two expressions named in the README ("missing lemma 4"):
`√(x + √(x² + 1))` and `√(x³ + 1) ∛(x² + 1)`, with the data found by `Uni.MC.propose` and with
data written by hand.
-/

namespace Uni.MC.Examples

open Uni Uni.MC Curves.MT Curves.MT.Front

/-- `x² + 1`. -/
def q1 : UE := .add (.mul .x .x) (.cst 1)
/-- `√(x + √(x² + 1))`. -/
def e1 : UE := .root 2 (.add .x (.root 2 q1))
/-- By hand: `y = R₂`, `y⁴ − 2 x y² − 1 = 0`, `R₁ = y² − x`, `R₂ = y`. -/
def c1 : Cert := Cert.mk [(2, q1), (2, .add .x (.root 2 q1))] [(1, mvar 2)]
  [[-1], [], [0, -2], [], [1]] [([[0, -1], [], [1]], [1]), ([[], [1]], [1])] 20

#guard mChk c1 e1
#guard (mRead c1 e1).isSome
-- the curve is of degree one in `x`: every integrand on it is elementary
#guard mDecide c1 e1 == some true
#guard mClass c1 e1
#guard mDecide c1 (.inv e1) == some true
-- it has no certificate `curveCertC` (two places at infinity, no totally ramified place)
#guard (curveCertC c1.Fq).isNone
-- the proposer finds the same data
#guard (propose e1).map (·.Fq) == some c1.Fq

/-- `x³ + 1`, `x² + 1`. -/
def p3 : UE := .add (.mul (.mul .x .x) .x) (.cst 1)
/-- `√(x³ + 1) ∛(x² + 1)`. -/
def e2 : UE := .mul (.root 2 p3) (.root 3 q1)

-- the proposer: `y = R₁ R₂`, `y⁶ = (x³ + 1)³ (x² + 1)²`, `R₁ = y³/((x³+1)(x²+1))`,
-- `R₂ = y⁴/((x³+1)²(x²+1))`
#guard (propose e2).map (·.Y) == some [(1, [0, 1, 1])]
#guard (propose e2).map (fun c ↦ mChk c e2) == some true
-- one place at infinity (weights 6, 13): the curve is certified, and the reading is in the
-- class `clsCurve` of the total curve decision
#guard (propose e2).map (fun c ↦ curveCertC c.Fq) == some (some (true, 0))
#guard (propose e2).map (fun c ↦ mClass c e2) == some true

-- a wrong curve, a wrong expression of a radical: refused
#guard !mChk { c1 with Fq := [[1], [], [0, -2], [], [1]] } e1
#guard !mChk { c1 with gs := [([[0, 1], [], [1]], [1]), ([[], [1]], [1])] } e1

end Uni.MC.Examples
