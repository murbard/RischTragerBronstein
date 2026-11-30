import RischTragerBronstein.Mixed.KYIndep3Main
import RischTragerBronstein.Mixed.KYExamples

/-!
# Example: an independent residue class (cube root of a quadratic over `eˣ`)

`∫ ∛(e²ˣ + 8eˣ − 1)/(eˣ − 1) dx`: the curve `y³ = t² + 8t − 1` is `Y² = X³ + 17` (`B = 17`);
the points over the pole `t = 1` are `(1, 2ζᵏ)` (`P₀ = (2, 5)`), those over `t = 0` are
`(0, −ζᵏ)` (`e = (−1, 4)`), and `(2, 5)`, `(−1, 4)` are independent in `E(ℚ)` (rank 2), certified by the
two-point height certificate at level `4`. The independence branch answers `some false`
(`kyDecideRC3_correct`: not elementary). Evaluated by `#guard` (a few seconds); the full
`kyDecideRC3` first runs the relation search of `kyDecideRC` (several minutes, not in the build).
-/

namespace Curves.MT.KYEx

open Curves Curves.LT Curves.MT CPoly

def cm1 : GPoly (GFrac ℚ) := [([-1], [1])]
def c8 : GPoly (GFrac ℚ) := [([8], [1])]

/-- `A = t² + 8t − 1`. -/
def A17 : GPoly (LC 0) := [cm1, c8, c1]

#guard (match krZ Fc ks lv 0 3 A17 with
  | some z => ky3OK Fc ks 0 3 1 M3 xc A17 [c1] 0 0 [c1] [0, 1] [[2]] z [-1] &&
      kyIndep3 Fc ks 0 3 1 M3 xc A17 [c1] 0 0 [c1] [0, 1] [[2]] z [-1] 6 0
  | none => false)

#guard kyIndepBranch Fc ks lv 0 3 1 xc M3 [0, 1] [[2]] A17 [c1] 0 0 [c1] [-1] 6 = some false

end Curves.MT.KYEx
