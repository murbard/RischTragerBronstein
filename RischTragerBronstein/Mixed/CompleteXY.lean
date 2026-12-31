import RischTragerBronstein.Mixed.CompleteXW
import RischTragerBronstein.Mixed.CompleteXS
import RischTragerBronstein.Mixed.CompleteXQ3
import RischTragerBronstein.Mixed.ProdFresh

/-!
# (a235) The total decision, extended: `where` curves read in `y`, fresh products, `√` over an exponential

`ProblemW` extends `ProblemX` (`Mixed/CompleteX.lean`) by three kinds of input, each with a class
that is a check on the input and a theorem that an answer exists on it:

* `logCurve Q e` — an integrand in `x`, `y`, `log x` on the curve `log x = Q(y)`
  (`CW.clsLog`, `CW.decLog_total`, `CW.decLog_spec`; the reading of a202);
* `expCurve pn pm e` — an integrand in `x`, `y`, `exp(j x)` on the curve `N(y) = eˣ M(y)`
  (`CW.clsExp`, `CW.decExp_total`, `CW.decExp_spec`; the readings of a197 and a215);
* `uni e` — a unified expression decided by `decW`: `decU2`; or a product of two square roots
  read as one fresh square root (`pfRd`, the reading `pfRun` of `Mixed/ProdFresh.lean` at the
  first candidate that passes its checks; `mono_pfRd`, `pfRd_ok`) followed by `decU2`; or
  `e₁ √a` over one exponential, with `a` of degree `2` and no pole or with a pole whose squared
  residue is not a constant, decided by `uDecideSQ` (`clsSQ`, `uDecideSQ_total`); or (a248)
  `e₁ √a` over one exponential with `a` of degree `3` and poles, decided by `decSQ3`, the first
  answer of the complete cubic front end `frontSqrtPAuto` (`clsSQ3`, `decSQ3_total`:
  `Mixed/CompleteXH.lean`). Class `clsW`, `decW_total`, `decW_ok`. The models are those of
  `Problem.Model` (`Realizes`), not the function semantics of `ProblemX.uni`.

**`ProblemW.decideClass_spec`**: on `ProblemW.cls`, the total decision is `true` exactly when
the value has an elementary integral, in every model in `Type`. `ProblemW.cls_X`: the class
contains `ProblemX.cls`.

As in `Mixed/CompleteX.lean`, the theorem is an assembly; what is new is the statements of
existence above (`decLog_total`, `decExp_total`, `uDecideSQ_total`, `mono_pfRd`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup CPoly Biquad

open CX

/-! ### A product of two square roots read as one fresh square root -/

/-- **The reading `pfRun` at the first candidate product that answers** (`pfCands`: the products
`√a √b` of the expression whose `√(a b)` is not a node). -/
def pfRd (D : UE → Option Bool) (e : UE) : Option Bool :=
  (pfCands e).findSome? fun ab ↦ pfRun D ab.1 ab.2 e

/-- **`pfRd` answers wherever its decider does.** -/
lemma mono_pfRd : Mono pfRd := by
  intro D₁ D₂ hd e he
  unfold pfRd at he ⊢
  refine dom_findSome _ (fun ab h1 ↦ ?_) he
  unfold pfRun at h1 ⊢
  split_ifs at h1 ⊢
  · exact hd _ h1
  · cases h1

/-- **Every answer of `pfRd D` is the decision**, for a correct decider `D` (`pfRun_spec`). -/
lemma pfRd_ok {D : UE → Option Bool} (hD : UOK D) : UOK (pfRd D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold pfRd at h
  obtain ⟨ab, -, hab⟩ := List.exists_of_findSome?_eq_some h
  exact pfRun_spec D hD ab.1 ab.2 e ans hab hC hconst x ρ hx hR hG

/-! ### Unified expressions: `decU2`, the fresh product, `uDecideSQ` on its class -/

lemma uDecideSQ_ok : UOK uDecideSQ :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideSQ_spec e ans h hC hconst x ρ hx hR hG

/-- `decU2`, then the fresh product followed by `decU2`, then `uDecideSQ`, then (a248) the
total decision `decSQ3` of a cubic radicand with poles. -/
def decW : UE → Option Bool := orC decU2 (orC (pfRd decU2) (orC uDecideSQ decSQ3))

/-- **The class of `decW`**: `clsU2`, or the checks of the fresh product with the read
expression in `clsU2`, or `clsSQ`, or (a248) `clsSQ3`. -/
def clsW (e : UE) : Bool := clsU2 e || (clsOf pfRd clsU2 e || (clsSQ e || clsSQ3 e))

theorem decW_total (e : UE) (h : clsW e = true) : (decW e).isSome = true :=
  orC_total decU2_total (orC_total (clsOf_total mono_pfRd decU2_total)
    (orC_total uDecideSQ_total decSQ3_total)) e h

/-- **Every answer of `decW` is the decision.** -/
theorem decW_ok : UOK decW :=
  orC_ok decU2_ok (orC_ok (pfRd_ok decU2_ok) (orC_ok uDecideSQ_ok decSQ3_ok))

/-- **An integration problem**: a problem of `ProblemX`; a unified expression decided by `decW`
(`uni`); an integrand on a curve `log x = Q(y)`; an integrand on a curve
`N(y) = eˣ M(y)`. -/
inductive ProblemW
  | X (p : ProblemX)
  | uni (e : UE)
  | logCurve (Q : CPoly ℚ) (e : EE)
  | expCurve (pn pm : CPoly ℚ) (e : EE)

namespace ProblemW

/-- **The class decided totally** (a decidable check on the input). -/
def cls : ProblemW → Bool
  | .X p => p.cls
  | .uni e => clsW e
  | .logCurve Q e => CW.clsLog Q e
  | .expCurve pn pm e => CW.clsExp pn pm e

/-- The decision with `none` outside the class. -/
def run : ProblemW → Option Bool
  | .X p => p.run
  | .uni e => decW e
  | .logCurve Q e => CW.decLog Q e
  | .expCurve pn pm e => CW.decExp pn pm e

theorem run_total (p : ProblemW) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | X p => exact ProblemX.run_total p h
  | uni e => exact decW_total e h
  | logCurve Q e => exact CW.decLog_total Q e h
  | expCurve pn pm e => exact CW.decExp_total pn pm e h

/-- **The total decision**: on the class, `elementary` (`true`) or `not elementary` (`false`). -/
def decideClass (p : ProblemW) (h : p.cls = true) : Bool := p.run.get (p.run_total h)

/-- **The models of a problem**: those of `ProblemX.Model`; for `uni e` those of
`Problem.Model` (`x′ = 1`, the nodes realized, `E` generated by `x` and their values); for a curve
`log x = Q(y)`: `x′ = 1`, `t` a logarithm of `x` (`x t′ = 1`), `Q(y) = t`, `E = Kc(x, y, t)`, the
value `LS202.evL x y t e`; for a curve `N(y) = eˣ M(y)`: `x′ = 1`, `t′ = t`, `t ≠ 0`,
`N(y) = t M(y)`, `E = Kc(x, t, y)`, the value `CW.evX x y t e` (`exp(j x)` read as `tʲ`). -/
def Model (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : ProblemW → E → Prop
  | .X p, v => p.Model Kc E v
  | .uni e, v => (Problem.uni e).Model Kc E v
  | .logCurve Q e, v => ∃ (x y t : E), x′ = 1 ∧ x * t′ = 1 ∧ P y Q = t ∧
      (∀ z : E, z ∈ adjoin Kc ({x, y, t} : Set E)) ∧ v = LS202.evL x y t e
  | .expCurve pn pm e, v => ∃ (x t y : E), x′ = 1 ∧ t′ = t ∧ t ≠ 0 ∧ P y pn = t * P y pm ∧
      (∀ z : E, z ∈ adjoin Kc ({x, t, y} : Set E)) ∧ v = CW.evX x y t e

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `ProblemW.run` is the decision**, in every model in `Type`. -/
theorem run_spec (p : ProblemW) (ans : Bool) (hs : p.run = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | X p => exact ProblemX.run_spec p ans hs hC hconst v hv
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    exact decW_ok e ans hs Kc E hC hconst x ρ hx hR hG
  | logCurve Q e =>
    obtain ⟨x, y, t, hx, ht, hy, hgen, rfl⟩ := hv
    exact CW.decLog_spec Q e ans hs hC hconst x y t hx ht hy hgen
  | expCurve pn pm e =>
    obtain ⟨x, t, y, hx, ht, ht0, hy, hgen, rfl⟩ := hv
    exact CW.decExp_spec pn pm e ans hs hC hconst x t y hx ht ht0 hy hgen

/-- **The completeness theorem on the extended class**: in every model in `Type`, the total
decision is `true` exactly when the value has an elementary integral. -/
theorem decideClass_spec (p : ProblemW) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClass h = true ↔ HasElementaryIntegral v :=
  run_spec p _ (Option.some_get _).symm hC hconst v hv

/-- The class is decidable: `ProblemW.cls` is a Boolean function of the input. -/
instance : DecidablePred fun p : ProblemW ↦ p.cls = true := fun _ ↦ inferInstance

/-- **The class contains `ProblemX.cls`** (hence every class proved before). -/
theorem cls_X (p : ProblemX) (h : p.cls = true) : (ProblemW.X p).cls = true := h

end ProblemW

end Uni
