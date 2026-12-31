import RischTragerBronstein.Mixed.EigSumUni189
import RischTragerBronstein.Mixed.UnifiedTwRead

/-!
# (a253) A pure radical of a polynomial in `exp x` whose radicand is not squarefree

`root(n, p(exp x))` with `p` divisible by a power of the variable (for instance
`∛(e^{2x} + e^{5x})`) is not read by the Kummer routes over an exponential (the radicand must be
squarefree there). After `v = exp x` the integrand is `root(n, p(v))/v`, an eigenfunction sum on
the curve `yⁿ = p(v)`, decided by `uDecideEigSum` (a189).

* `Uni.uDecideE0Eig = uDecideE0G uDecideEigSum`, **`uDecideE0Eig_ok : UOK uDecideE0Eig`**
  (`uDecideE0G_ok`, `uDecideEigSum_ok`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Uni

open UE

/-- `g(exp x)` read as `g(v)/v` and decided as an eigenfunction sum. -/
def uDecideE0Eig (e : UE) : Option Bool := uDecideE0G uDecideEigSum e

/-- **`uDecideE0Eig` is correct.** -/
theorem uDecideE0Eig_ok : UOK uDecideE0Eig := uDecideE0G_ok _ uDecideEigSum_ok

end Uni
