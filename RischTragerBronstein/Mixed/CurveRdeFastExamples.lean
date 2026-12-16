import RischTragerBronstein.Mixed.CurveRdeFast

/-!
# Regression examples for the checked common-denominator curve solver

These cover repeated denominators, divisibility between different denominators, the fallback
for a zero denominator, and positive and negative Risch equations over both a line and a curve.
-/

namespace Curves.RdeFastExamples

open CPoly Sup

private def repeated : List (BPoly ℚ × CPoly ℚ) :=
  [([[1]], [1, 1]), ([[2]], [1, 1]), ([[3]], [1, 1])]

#guard (scaledWsLcm repeated).1 = [1, 1]
#guard (scaledWsLcm repeated).2 = [[[1]], [[2]], [[3]]]
#guard (prodQs repeated).length = 4

#guard scaledWsLcm [([[1]], [1, 1]), ([[1]], [1, 2, 1])] =
  ([1, 2, 1], [[[1, 1]], [[1]]])
#guard scaledWsLcm [] = ([1], [])
#guard scaledWsLcm [([[1]], [])] =
  (prodQs [([[1]], [])], scaledWs [([[1]], [])])

private def line : BPoly ℚ := [[0, -1], [1]]
private def x : GPoly (GFrac ℚ) := [([0, 1], [1])]
private def one : GPoly (GFrac ℚ) := [([1], [1])]
private def pole : GPoly (GFrac ℚ) := [([1], [1, 1])]
private def exactRhs : GPoly (GFrac ℚ) := [([0, 1], [1, 2, 1])]

-- z' + z = x/(x+1)^2 has z = 1/(x+1); z' + z = 1/(x+1) has no rational solution.
#guard !(curveRdeFast line x [exactRhs]).isEmpty
#guard (curveRdeFast line x [pole]).isEmpty
#guard curveRdeFast line x [exactRhs] = curveRdeL line x [] [exactRhs]
#guard curveRdeFast line x [pole] = curveRdeL line x [] [pole]

-- A logarithmic potential: z' + z/(x+1) = 1 has a rational solution.
#guard (curveRdeFastL line [] [(1, [([1, 1], [1])])] [one]).any fun r ↦
  r.1.getD 0 0 != 0

-- Two independent parameter directions are retained; the pole contributes none.
#guard (curveRdeFast line x [one, exactRhs, pole]).length = 2

-- On y² = x³ + 1, the derivative of y is exact in the same function field.
private def elliptic : BPoly ℚ := [[-1, 0, 0, -1], [], [1]]
private def y : GPoly (GFrac ℚ) := [([], [1]), ([1], [1])]

#guard (curveRdeFast elliptic [] [(curveOps elliptic).deriv y]).any fun r ↦
  r.1.getD 0 0 != 0

-- The holomorphic differential dx/y has no rational primitive on this elliptic curve.
#guard (curveRdeFast elliptic [] [(curveOps elliptic).inv y]).all fun r ↦
  r.1.getD 0 0 == 0

end Curves.RdeFastExamples
