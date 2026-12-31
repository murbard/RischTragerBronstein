import RischTragerBronstein.Mixed.CompleteQ250
import RischTragerBronstein.Mixed.CompleteT250
import RischTragerBronstein.Mixed.CompleteB250
import RischTragerBronstein.Mixed.TrigShiftFree
import RischTragerBronstein.Mixed.FracPowGen

/-!
# (a250) The total decision, extended by fifteen routes outside the classes

`ProblemZ` extends `ProblemW` (`Mixed/CompleteXY.lean`):

* `uni e` — a unified expression decided by `decZ`: `decW`; three readings followed by `decW`
  (`Mixed/CompleteQ250.lean`): a root over a conic read in its value (`decNQ`, `clsNQ`), one
  radical `root k (c xⁿ + b)` beside algebraic constants after a rescaling (`decAKZ`, `clsAKZ`), a
  radical of a Möbius transformation as the variable (`decMob`, `clsMob`); the check `akcDecideA`
  (`clsAKC`: the route itself); the deciders `tqChain`, `AT.asTqS`, `AT.asMore`, `tlChain`,
  `npChain`, `uDecideEigSum`, `lamDecide`, `hexpDecide`, `ehDecide` on their classes `clsTQR`,
  `clsAsTq`, `clsAsMore`, `clsTLR`, `clsNPR`, `clsEigSum`, `clsLam`, `clsHexp`, `clsEH`
  (`Mixed/CompleteT250.lean`); `xbDecideC2` on `clsXB2` (`Mixed/CompleteB250.lean`: sums of exponentials
  over `ℚ(i)(x)(eˣ)` whose terms of non-zero character have pairwise distinct characters).
  Class `clsZ`; `decZ_total`, `decZ_ok`.
* `trigA bs e` — sines and cosines `Sⱼ`, `Cⱼ` of arguments `Aⱼ` **known up to constants**
  (`Aⱼ′ = bⱼ′`: `sin(x + √2)` read with the argument `x + r`, `r` rational) and a nonzero
  constant factor `c`: the reading through `exp(i bⱼ)` (`runTrigN`) over `decZ`. Class
  `(runTrigN (ofCls clsZ) bs e).isSome`. This is the statement of `sfDecide_spec`
  (`Mixed/TrigShiftFree.lean`, `tok_spec_args`) for the total decision; with `Aⱼ = bⱼ`, `c = 1`
  it is the problem `ProblemX.trigN` (`cls_trigN`, `model_trigN`).

* `trigD bs e` — sines and cosines beside dependent nodes (`e^{2x}` beside `eˣ`): the
  normalization `trigDep` (`Mixed/UnifiedTrigDep.lean`, function semantics `RealizesF`), then the
  reading through `exp(i bⱼ)` over `decZ`.

* `frac b q a e`, `fracG c μ b q a e` — fractional powers of a sine or a cosine, or of a
  hyperbolic or scaled pair (`Mixed/TrigFracPow.lean`, `Mixed/FracPowGen.lean`): the graded
  reading in `u = S` or `u = C` with the root of order `q` of the complementary function
  (`fracRead`, `fracReadG`), then `decZ`.

**`ProblemZ.decideClass_spec`**: on `ProblemZ.cls` the total decision is `true` exactly when the
value has an elementary integral, in every model in `Type`. `ProblemZ.cls_W`: the class contains
`ProblemW.cls`.

The theorem is an assembly; the statements of existence are `decNQ_total` (`mono_nqDecide`),
`decAKZ_total` (`mono_akzDecide`), `decMob_total` (`mono_mobRd`), `uDecideEigSum_total`,
`lamDecide_total`, `hexpDecide_total`, `ehDecide_total`, `xbDecideC2_total`,
`tqChain_total`, `asTqS_total`, `asMore_total`, `tlChain_total`, `npChain_total`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup CPoly Biquad

open CX

/-- `decW`, then the readings `decNQ`, `decAKZ`, `decMob`, the check `akcDecideA`, and the tower
deciders `tqChain`, `AT.asTqS`, `AT.asMore`, `tlChain`, `npChain`, `uDecideEigSum`, `lamDecide`,
`hexpDecide`, `ehDecide`, `xbDecideC2`. -/
def decZ : UE → Option Bool :=
  orC decW (orC decNQ (orC decAKZ (orC decMob (orC akcDecideA (orC tqChain (orC AT.asTqS (orC
    AT.asMore (orC tlChain (orC npChain (orC uDecideEigSum (orC lamDecide (orC hexpDecide
    (orC ehDecide xbDecideC2)))))))))))))

/-- **The class of `decZ`.** -/
def clsZ (e : UE) : Bool :=
  clsW e || (clsNQ e || (clsAKZ e || (clsMob e || (clsAKC e || (clsTQR e || (clsAsTq e ||
    (clsAsMore e || (clsTLR e || (clsNPR e || (clsEigSum e || (clsLam e || (clsHexp e ||
    (clsEH e || clsXB2 e)))))))))))))

theorem decZ_total (e : UE) (h : clsZ e = true) : (decZ e).isSome = true :=
  orC_total decW_total (orC_total decNQ_total (orC_total decAKZ_total (orC_total decMob_total
    (orC_total akcDecideA_total (orC_total tqChain_total (orC_total asTqS_total (orC_total
    asMore_total (orC_total tlChain_total (orC_total npChain_total
    (orC_total uDecideEigSum_total (orC_total lamDecide_total
    (orC_total hexpDecide_total (orC_total ehDecide_total xbDecideC2_total))))))))))))) e h

/-- **Every answer of `decZ` is the decision.** -/
theorem decZ_ok : UOK decZ :=
  orC_ok decW_ok (orC_ok decNQ_ok (orC_ok decAKZ_ok (orC_ok decMob_ok (orC_ok akcDecideA_ok
    (orC_ok tqChain_ok (orC_ok AT.asTqS_ok (orC_ok AT.asMore_ok (orC_ok tlChain_ok (orC_ok
    npChain_ok (orC_ok uDecideEigSum_ok (orC_ok lamDecide_ok
    (orC_ok hexpDecide_okX (orC_ok ehDecide_ok xbDecideC2_ok)))))))))))))

lemma clsZ_of_clsW {e : UE} (h : clsW e = true) : clsZ e = true := by
  unfold clsZ
  rw [h]
  rfl

lemma clsZ_of_clsU2 {e : UE} (h : clsU2 e = true) : clsZ e = true :=
  clsZ_of_clsW (by unfold clsW; rw [h]; rfl)

/-- `runTrigN` over a correct decider is correct in the sense of `TOK`. -/
lemma runTrigN_tok {D : UE → Option Bool} (hD : UOK D) : TOK (runTrigN D) :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    runTrigN_spec D hD bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **An integration problem**: a problem of `ProblemW`; a unified expression decided by `decZ`;
sines and cosines of arguments known up to constants, read through `exp(i bⱼ)`, over `decZ`;
the same after the normalization of dependent nodes; fractional powers of a sine, a cosine or a
hyperbolic pair read in the variable `u = S` or `u = C`, over `decZ`. -/
inductive ProblemZ
  | W (p : ProblemW)
  | uni (e : UE)
  | trigA (bs : List UE) (e : UTN)
  | trigD (bs : List UE) (e : UTN)
  | frac (b : Bool) (q : ℕ) (a : ℚ) (e : TE)
  | fracG (c μ : ℚ) (b : Bool) (q : ℕ) (a : ℚ) (e : TE)

namespace ProblemZ

/-- **The class decided totally** (a Boolean function of the input). -/
def cls : ProblemZ → Bool
  | .W p => p.cls
  | .uni e => clsZ e
  | .trigA bs e => (runTrigN (ofCls clsZ) bs e).isSome
  | .trigD bs e => (trigDep (runTrigN (ofCls clsZ)) bs e).isSome
  | .frac b q a e => (fracPowG (ofCls clsZ) b q a e).isSome
  | .fracG c μ b q a e => (fracPowGG (ofCls clsZ) c μ b q a e).isSome

/-- The decision with `none` outside the class. -/
def run : ProblemZ → Option Bool
  | .W p => p.run
  | .uni e => decZ e
  | .trigA bs e => runTrigN decZ bs e
  | .trigD bs e => trigDep (runTrigN decZ) bs e
  | .frac b q a e => fracPowG decZ b q a e
  | .fracG c μ b q a e => fracPowGG decZ c μ b q a e

theorem run_total (p : ProblemZ) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | W p => exact ProblemW.run_total p h
  | uni e => exact decZ_total e h
  | trigA bs e => exact runTrigN_dom (dom_ofCls decZ_total) bs e h
  | trigD bs e =>
    simp only [cls, run] at h ⊢
    unfold trigDep at h ⊢
    split_ifs at h ⊢
    · exact runTrigN_dom (dom_ofCls decZ_total) _ _ h
    · cases h
  | frac b q a e =>
    simp only [cls, run] at h ⊢
    unfold fracPowG at h ⊢
    exact some_bind (fun e₀ h₀ ↦ dom_ofCls decZ_total e₀ h₀) h
  | fracG c μ b q a e =>
    simp only [cls, run] at h ⊢
    unfold fracPowGG at h ⊢
    exact some_bind (fun e₀ h₀ ↦ dom_ofCls decZ_total e₀ h₀) h

/-- **The total decision**: on the class, `elementary` (`true`) or `not elementary` (`false`). -/
def decideClass (p : ProblemZ) (h : p.cls = true) : Bool := p.run.get (p.run_total h)

/-- **The models of a problem**: those of `ProblemW.Model`; for `uni e` those of `Problem.Model`
(`x′ = 1`, the nodes realized, `E` generated by `x` and their values); for `trigA bs e`:
`x′ = 1`, the nodes of the arguments and of the parts realized, arguments `Aⱼ` with
`Aⱼ′ = bⱼ′`, `Sⱼ′ = Aⱼ′ Cⱼ`, `Cⱼ′ = −Aⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`, `E` generated over `Kc` by `x`,
the `Sⱼ`, `Cⱼ` and the values of the nodes, and the value `c · e(S, C)` for a nonzero constant
`c`; for `trigD bs e`: the models of `ProblemX.trigN` in the function semantics (`RealizesF`:
`exp(m a) = exp(a)ᵐ`, the roots of one radicand powers of one branch), which the normalization
of dependent nodes needs; for `frac`, `fracG`: `x′ = 1`, a pair `S′ = a C`, `C′ = −μ a S`,
`μ S² + C² = c` (`μ = c = 1` for `frac`), the nodes of the expression in `S`, `C` realized and
`E` generated (`TE.Realizes`, `TE.Gen`). -/
def Model (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : ProblemZ → E → Prop
  | .W p, v => p.Model Kc E v
  | .uni e, v => (Problem.uni e).Model Kc E v
  | .trigA bs e, v => ∃ (x : E) (ρ : UE → E) (S C A : ℕ → E) (c : E), x′ = 1 ∧
      UE.Realizes x ρ (e.shadow bs) ∧
      (∀ j < bs.length, (A j)′ = (UE.val x ρ (UTN.arg bs j))′) ∧
      (∀ j < bs.length, (S j)′ = (A j)′ * C j) ∧
      (∀ j < bs.length, (C j)′ = -((A j)′ * S j)) ∧
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) ∧
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) ∧
      c′ = 0 ∧ c ≠ 0 ∧ v = c * e.val x ρ S C
  | .trigD bs e, v => ∃ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 ∧
      RealizesF x ρ (e.shadow bs) ∧
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) ∧
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) ∧
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) ∧
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) ∧
      v = e.val x ρ S C
  | .frac _ _ a e, v => ∃ (x S C : E) (ρ : TE → E), x′ = 1 ∧ S′ = (a : E) * C ∧
      C′ = -((a : E) * S) ∧ S ^ 2 + C ^ 2 = 1 ∧ TE.Realizes x S C ρ e ∧ TE.Gen Kc x S C ρ e ∧
      v = TE.val x S C ρ e
  | .fracG c μ _ _ a e, v => ∃ (x S C : E) (ρ : TE → E), x′ = 1 ∧ S′ = (a : E) * C ∧
      C′ = -((μ : E) * (a : E) * S) ∧ (μ : E) * S ^ 2 + C ^ 2 = (c : E) ∧
      TE.Realizes x S C ρ e ∧ TE.Gen Kc x S C ρ e ∧ v = TE.val x S C ρ e

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `ProblemZ.run` is the decision**, in every model in `Type`. -/
theorem run_spec (p : ProblemZ) (ans : Bool) (hs : p.run = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | W p => exact ProblemW.run_spec p ans hs hC hconst v hv
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    exact decZ_ok e ans hs Kc E hC hconst x ρ hx hR hG
  | trigA bs e =>
    obtain ⟨x, ρ, S, C, A, c, hx, hR, hA, hS, hCd, hSC, hG, hc, hc0, rfl⟩ := hv
    exact tok_spec_args (runTrigN_tok decZ_ok) bs e ans hs hC x ρ S C A hx hR hA hS hCd hSC hG
      c hc hc0
  | trigD bs e =>
    obtain ⟨x, ρ, S, C, hx, hRF, hS, hCd, hSC, hG, rfl⟩ := hv
    exact trigDep_spec (runTrigN decZ) (runTrigN_tok decZ_ok) bs e ans hs hC x ρ S C hx hRF hS
      hCd hSC hG
  | frac b q a e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact fracPowG_spec decZ_ok b q a e ans hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | fracG c μ b q a e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact fracPowGG_spec decZ_ok c μ b q a e ans hs hC hconst x S C ρ hx hS hCd hSC hR hG

/-- **The completeness theorem on the extended class**: in every model in `Type`, the total
decision is `true` exactly when the value has an elementary integral. -/
theorem decideClass_spec (p : ProblemZ) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClass h = true ↔ HasElementaryIntegral v :=
  run_spec p _ (Option.some_get _).symm hC hconst v hv

/-- The class is decidable: `ProblemZ.cls` is a Boolean function of the input. -/
instance : DecidablePred fun p : ProblemZ ↦ p.cls = true := fun _ ↦ inferInstance

/-- **The class contains `ProblemW.cls`** (hence every class proved before). -/
theorem cls_W (p : ProblemW) (h : p.cls = true) : (ProblemZ.W p).cls = true := h

/-- The class of `ProblemX.trigN bs e` is contained in that of `trigA bs e`. -/
theorem cls_trigN (bs : List UE) (e : UTN) (h : (ProblemX.trigN bs e).cls = true) :
    (ProblemZ.trigA bs e).cls = true :=
  runTrigN_dom (fun e' he' ↦ by
    rw [ofCls_isSome] at he' ⊢
    exact clsZ_of_clsU2 he') bs e h

/-- A model of `ProblemX.trigN bs e` is a model of `trigA bs e` (`Aⱼ = bⱼ`, `c = 1`). -/
theorem model_trigN (bs : List UE) (e : UTN) (v : E)
    (hv : (ProblemX.trigN bs e).Model Kc E v) : (ProblemZ.trigA bs e).Model Kc E v := by
  obtain ⟨x, ρ, S, C, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
  exact ⟨x, ρ, S, C, fun j ↦ UE.val x ρ (UTN.arg bs j), 1, hx, hR, fun _ _ ↦ rfl, hS, hCd, hSC,
    hG, by simp, one_ne_zero, (one_mul _).symm⟩

end ProblemZ

end Uni
