import RischTragerBronstein.Mixed.CompleteXZ
import RischTragerBronstein.Mixed.CompleteZ250

/-!
# (a280) The union of the two extended classes: `ProblemU`

Two extensions of `ProblemW` (`Mixed/CompleteXY.lean`: a235, with `clsSQ3` of a248 inside
`clsW`) were written side by side:

* `ProblemV` (a249, `Mixed/CompleteXZ.lean`): curves `N(y) = x M(y)`, `N(y) = eˣ M(y)` with
  further nodes, the root of a perfect power in a homogeneous integrand, sums part by part, the
  trigonometric readings over these;
* `ProblemZ` (a250, `Mixed/CompleteZ250.lean`): fourteen further routes on unified expressions
  (`clsZ`), sines and cosines of arguments known up to constants, dependent nodes, fractional
  powers of a sine or cosine.

`ProblemU` is their disjoint sum: a problem of either. **`ProblemU.decideClass_spec`**: on
`ProblemU.cls`, the total decision is `true` exactly when the value has an elementary integral,
in every model in `Type` (the models of the summand). `cls_V`, `cls_Z`, `cls_W`: the class
contains `ProblemV.cls`, `ProblemZ.cls`, `ProblemW.cls`.

This is an assembly: no new mathematics, and no new reading. In particular the two families are
not composed (a sum part by part whose parts are in `clsZ` but not in `clsW` is in neither
class), and the caveats of the summands stay: `clsS` runs the decider on the parts of a sum,
`clsAKC` is "the route `akcDecideA` answers", `clsTLR` and `clsXB2` are smaller than the inputs
on which the tool's routes answer, the trigonometric and fractional-power classes are "the
reading answers".
-/

open Polynomial Differential IntermediateField

namespace Uni

/-- **An integration problem**: a problem of `ProblemV` (a249) or one of `ProblemZ` (a250). -/
inductive ProblemU
  | V (p : ProblemV)
  | Z (p : ProblemZ)

namespace ProblemU

/-- **The class decided totally** (a Boolean function of the input). -/
def cls : ProblemU → Bool
  | .V p => p.cls
  | .Z p => p.cls

/-- The decision with `none` outside the class. -/
def run : ProblemU → Option Bool
  | .V p => p.run
  | .Z p => p.run

theorem run_total (p : ProblemU) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | V p => exact ProblemV.run_total p h
  | Z p => exact ProblemZ.run_total p h

/-- **The total decision**: on the class, `elementary` (`true`) or `not elementary` (`false`). -/
def decideClass (p : ProblemU) (h : p.cls = true) : Bool := p.run.get (p.run_total h)

/-- **The models of a problem**: those of the summand (`ProblemV.Model`, `ProblemZ.Model`). -/
def Model (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : ProblemU → E → Prop
  | .V p, v => p.Model Kc E v
  | .Z p, v => p.Model Kc E v

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `ProblemU.run` is the decision**, in every model in `Type`. -/
theorem run_spec (p : ProblemU) (ans : Bool) (hs : p.run = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | V p => exact ProblemV.run_spec p ans hs hC hconst v hv
  | Z p => exact ProblemZ.run_spec p ans hs hC hconst v hv

/-- **The completeness theorem on the union class**: in every model in `Type`, the total
decision is `true` exactly when the value has an elementary integral. -/
theorem decideClass_spec (p : ProblemU) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClass h = true ↔ HasElementaryIntegral v :=
  run_spec p _ (Option.some_get _).symm hC hconst v hv

/-- The class is decidable: `ProblemU.cls` is a Boolean function of the input. -/
instance : DecidablePred fun p : ProblemU ↦ p.cls = true := fun _ ↦ inferInstance

/-- **The class contains `ProblemV.cls`.** -/
theorem cls_V (p : ProblemV) (h : p.cls = true) : (ProblemU.V p).cls = true := h

/-- **The class contains `ProblemZ.cls`.** -/
theorem cls_Z (p : ProblemZ) (h : p.cls = true) : (ProblemU.Z p).cls = true := h

/-- **The class contains `ProblemW.cls`** (hence every class proved before). -/
theorem cls_W (p : ProblemW) (h : p.cls = true) : (ProblemU.Z (.W p)).cls = true := h

end ProblemU

end Uni
