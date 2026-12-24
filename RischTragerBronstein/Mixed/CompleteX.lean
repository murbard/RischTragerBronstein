import RischTragerBronstein.Mixed.CompleteXR
import RischTragerBronstein.Mixed.CompleteXP

/-!
# The total decision, extended: one class for the classes proved apart, and readings over it

`Mixed/Complete.lean` … `Complete0K.lean` prove the total decision on several classes, each by its
own theorem (`Problem.decideClass_spec`, `…R/RP/RG/D_spec`, `Problem0.decideClass_spec`,
`Problem0.decideClassK_spec`). The census of 2026-12-24 (a227, `notes/totality-census.md`) shows
that the largest families of inputs answered by a decider without a totality theorem and that
*can* have one today are **readings** (changes of variable, rewritings, sines and cosines through
`exp(i b)`) followed by a decider that is total on its class. This file adds them, with the
construction of `Mixed/CompleteXR.lean`: the class of a reading `R` over a class `C` is
`CX.clsOf R C e = (R (ofCls C) e).isSome` — the checks of the reading and `C` on the expression
read —, and a reading that answers wherever its decider does (`CX.Mono`) is total on it
(`CX.clsOf_total`).

1. **`clsU0` / `decU0`** — the classes of unified expressions proved apart, as one decider:
   `uClassC` (`Complete`), `clsRT`, `clsRTP`, `clsRTG` (roots over a tower, `CompleteRoot*`),
   `uClass0` (`Complete0`), `klClass`, `kkClass` (`Complete0K`), and the new class `clsXP` of
   `xpDecide` (`Mixed/CompleteXP.lean`: sums of exponentials of polynomials over `ℚ(i)` with
   pairwise distinct characters); `decU0_total`, `decU0_ok`.
2. **`clsU1`, `clsU2` / `decU1`, `decU2`** — one, then two readings of `CX.rdX` before `decU0`:
   `twrRead` (`v = exp x` without and with the node `log v`, `u = log x`, each also after an affine
   change `x = s w + r`), `daPost` (a constant factor taken out), `mrgRun` (exponentials merged),
   `asRead` (a line of a conic as the variable: square roots of quadratics, arcsines);
   `decU2_total`, `decU2_ok`. Before, only `v = exp x`, `u = log x` followed by `uClass` were in
   the class.
3. **`clsUX` / `decUX`** — the normal form of dependent nodes (`normDep`, function semantics
   `RealizesF`) followed by `decU2`; `decUX_total`, `decUX_spec`.
4. **Sines and cosines over `decU2`**: of the multiples of several arguments (`runTrigN`,
   `ProblemX.trigN`, new in the total decision), of one argument (`runTrigG`), of `x` read in
   `tan(x/2)` and `tan x` (`hDecideG`, `tDecTanG`).

**`ProblemX.decideClass_spec`**: on `ProblemX.cls`, the total decision is `true` exactly when the
value has an elementary integral, in every model in `Type` (the universe of `UOK`); the models of
a unified expression are those of the function semantics (`Problem.ModelF`), which the
normalization of dependent nodes needs — for an expression in `clsU2` every model of
`Problem.Model` will do (`ProblemX.decideClass_uni_spec`).
`ProblemX.cls_ofP_RG`, `cls_ofP_D`, `cls_ofP0_K`: the class contains the classes `Problem.clsRG`,
`Problem.clsD` and `Problem0.clsK` (hence every class proved before).

Nothing new about integration is proved here: as in `Mixed/Complete.lean`, the theorem is an
assembly, and each class is a check on the input, not a run of the integrator (one exception,
stated in `Mixed/CompleteXP.lean`: the terms of character zero).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup


open CX

/-! ### Family 1: the classes of unified expressions proved apart, as one decider -/

/-- **The total deciders of unified expressions, in turn**: `uDecideC`, the roots over a tower
(`decRT`, `decRTP`, `decRTG`), algebraic constants (`uDecide0`, `kLDecide`, `kkDecide`), sums of
exponentials of polynomials over `ℚ(i)` (`xpDecide`). -/
def decU0 : UE → Option Bool :=
  orC uDecideC (orC decRT (orC decRTP (orC decRTG (orC uDecide0 (orC kLDecide (orC kkDecide xpDecide))))))

/-- **The union of the classes proved apart.** -/
def clsU0 (e : UE) : Bool :=
  uClassC e || (clsRT e || (clsRTP e || (clsRTG e || (uClass0 e || (klClass e || (kkClass e || clsXP e))))))

theorem decU0_total (e : UE) (h : clsU0 e = true) : (decU0 e).isSome = true :=
  orC_total uDecideC_total (orC_total decRT_total (orC_total decRTP_total (orC_total decRTG_total
    (orC_total uDecide0_total (orC_total kLDecide_total
      (orC_total kkDecide_total xpDecide_total)))))) e h

lemma uDecideC_okX : UOK uDecideC :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideC_spec e ans h hC hconst x ρ hx hR hG

lemma decRT_okX : UOK decRT :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ decRT_spec e ans h hC x ρ hx hR hG

lemma decRTP_okX : UOK decRTP :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ decRTP_spec e ans h hC x ρ hx hR hG

lemma decRTG_okX : UOK decRTG :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ decRTG_spec e ans h hC x ρ hx hR hG

lemma kLDecide_okX : UOK kLDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ kLDecide_spec e ans h hC x ρ hx hR hG

lemma kkDecide_okX : UOK kkDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ kkDecide_spec e ans h hC x ρ hx hR hG

lemma uDecide0_okX : UOK uDecide0 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecide0_spec e ans h hC hconst x ρ hx hR hG

/-- **Every answer of `decU0` is the decision.** -/
theorem decU0_ok : UOK decU0 :=
  orC_ok uDecideC_okX (orC_ok decRT_okX (orC_ok decRTP_okX (orC_ok decRTG_okX
    (orC_ok uDecide0_okX (orC_ok kLDecide_okX (orC_ok kkDecide_okX xpDecide_ok))))))

/-! ### Family 2: readings over `decU0`, twice -/

/-- `decU0`, then a reading of `rdX` (`twrRead`: `v = exp x`, `u = log x`, affine changes of
variable; `daPost`: a constant factor taken out; `mrgRun`: exponentials merged; `asRead`: a line
of a conic as the variable) followed by `decU0`. -/
def decU1 : UE → Option Bool := orC decU0 (rdX decU0)

/-- **The class of `decU1`**: `clsU0`, or the checks of a reading of `rdX` with the read
expression in `clsU0`. -/
def clsU1 (e : UE) : Bool := clsU0 e || clsOf rdX clsU0 e

theorem decU1_total (e : UE) (h : clsU1 e = true) : (decU1 e).isSome = true :=
  orC_total decU0_total (clsOf_total mono_rdX decU0_total) e h

/-- **Every answer of `decU1` is the decision.** -/
theorem decU1_ok : UOK decU1 := orC_ok decU0_ok (rdX_ok decU0 decU0_ok)

/-- `decU1`, then a reading of `rdX` followed by `decU1` (two readings in a row: a constant
factor taken out, then `v = exp x`; an affine change, then a conic). -/
def decU2 : UE → Option Bool := orC decU1 (rdX decU1)

/-- **The class of `decU2`**: `clsU1`, or the checks of a reading of `rdX` with the read
expression in `clsU1`. -/
def clsU2 (e : UE) : Bool := clsU1 e || clsOf rdX clsU1 e

theorem decU2_total (e : UE) (h : clsU2 e = true) : (decU2 e).isSome = true :=
  orC_total decU1_total (clsOf_total mono_rdX decU1_total) e h

/-- **Every answer of `decU2` is the decision.** -/
theorem decU2_ok : UOK decU2 := orC_ok decU1_ok (rdX_ok decU1 decU1_ok)

lemma clsU2_of_clsU0 (e : UE) (h : clsU0 e = true) : clsU2 e = true := by
  unfold clsU2 clsU1; rw [h]; rfl

/-! ### Family 3: dependent nodes, in the function semantics -/

/-- `decU2`, then `decU2` on the normal form of the dependent nodes. -/
def decUX (e : UE) : Option Bool :=
  (decU2 e).orElse fun _ ↦ if depOK e then decU2 (normDep e) else none

/-- **The class of `decUX`.** -/
def clsUX (e : UE) : Bool := clsU2 e || (depOK e && clsU2 (normDep e))

theorem decUX_total (e : UE) (h : clsUX e = true) : (decUX e).isSome = true := by
  unfold clsUX at h
  unfold decUX
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact isSome_orElse_left (decU2_total e h)
  · rw [Bool.and_eq_true] at h
    refine isSome_orElse_right ?_
    rw [if_pos h.1]
    exact decU2_total _ h.2

/-- **Every answer of `decUX` is the decision in the function semantics.** -/
theorem decUX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : decUX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold decUX at h
  rcases orElse_eq_some h with h | h
  · exact decU2_ok e ans h Kc E hC hconst x ρ hx hRF.1 hG
  · by_cases hd : depOK e = true
    · rw [if_pos hd] at h
      obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
      rw [← hv']
      exact decU2_ok _ ans h Kc E hC hconst x ρ' hx hR' hG'
    · rw [if_neg hd] at h
      cases h

/-! ### One input type, one class, one function, one theorem -/

/-- **An integration problem**: a unified expression; a trigonometric expression in `x`,
`sin x`, `cos x`; a rational expression on a curve; an expression with the sines and cosines of
the multiples of one argument `b`, or of several arguments `bs`. -/
inductive ProblemX
  | uni (e : UE)
  | trig (e : TE)
  | curve (F : Sup.BPoly ℚ) (e : EE)
  | trigB (b : UE) (e : UT)
  | trigN (bs : List UE) (e : UTN)

namespace ProblemX

/-- **The class decided totally** (a decidable check on the input). -/
def cls : ProblemX → Bool
  | .uni e => clsUX e
  | .trig e => (hDecideG (ofCls clsU2) e).isSome || (tDecTanG (ofCls clsU2) e).isSome
  | .curve F e => clsCurve F e
  | .trigB b e => (runTrigG (ofCls clsU2) b e).isSome
  | .trigN bs e => (runTrigN (ofCls clsU2) bs e).isSome

/-- The decision with `none` outside the class. -/
def run : ProblemX → Option Bool
  | .uni e => decUX e
  | .trig e => (hDecideG decU2 e).orElse fun _ ↦ tDecTanG decU2 e
  | .curve F e => decideCurve F e
  | .trigB b e => runTrigG decU2 b e
  | .trigN bs e => runTrigN decU2 bs e

theorem run_total (p : ProblemX) (h : p.cls = true) : p.run.isSome = true := by
  cases p with
  | uni e => exact decUX_total e h
  | trig e =>
    simp only [cls, Bool.or_eq_true] at h
    simp only [run]
    rcases h with h | h
    · exact isSome_orElse_left (hDecideG_dom (dom_ofCls decU2_total) e h)
    · exact isSome_orElse_right (tDecTanG_dom (dom_ofCls decU2_total) e h)
  | curve F e => exact decideCurve_total F e h
  | trigB b e => exact runTrigG_dom (dom_ofCls decU2_total) b e h
  | trigN bs e => exact runTrigN_dom (dom_ofCls decU2_total) bs e h

/-- **The total decision**: on the class, `elementary` (`true`) or `not elementary` (`false`).
No bound, no certificate, no search, no `Option`. -/
def decideClass (p : ProblemX) (h : p.cls = true) : Bool := p.run.get (p.run_total h)

/-- **The models of a problem**: those of `Problem.ModelF` (a unified expression in the function
semantics), `Problem.Model` (`sin x`, `cos x`; a curve), `Problem0.Model` (the sine and the cosine
of `b`); for the sines `S j` and the cosines `C j` of the arguments `bs`: `x′ = 1`, the nodes of
the arguments and of the parts realized, `Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`, and
`E` generated over `Kc` by `x`, the `Sⱼ`, `Cⱼ` and the values of the nodes. -/
def Model (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] : ProblemX → E → Prop
  | .uni e, v => (Problem.uni e).ModelF Kc E v
  | .trig e, v => (Problem.trig e).Model Kc E v
  | .curve F e, v => (Problem.curve F e).Model Kc E v
  | .trigB b e, v => (Problem0.trigB b e).Model Kc E v
  | .trigN bs e, v => ∃ (x : E) (ρ : UE → E) (S C : ℕ → E), x′ = 1 ∧
      UE.Realizes x ρ (e.shadow bs) ∧
      (∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j) ∧
      (∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j)) ∧
      (∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1) ∧
      (∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
        C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) ∧
      v = e.val x ρ S C

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- `decU2` in the shape required by the readings `hDecideG`, `tDecTanG`, `runTrigG`. -/
lemma decU2_correct (e₀ : UE) (ans : Bool) (h : decU2 e₀ = some ans)
    (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e₀) (hG : UE.Gen K' x ρ e₀) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀) :=
  decU2_ok e₀ ans h K' F' hC hconst x ρ hx hR hG

/-- **Every answer of `ProblemX.run` is the decision**, in every model in `Type` (the class is
not needed for correctness). -/
theorem run_spec (p : ProblemX) (ans : Bool) (hs : p.run = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hRF, hG, rfl⟩ := hv
    exact decUX_spec e ans hs hC hconst x ρ hx hRF hG
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    simp only [run] at hs
    rcases orElse_eq_some hs with hs | hs
    · exact hDecideG_spec decU2 decU2_correct e ans hs hC hconst x S C ρ hx hS hCd hSC hR hG
    · exact tDecTanG_spec decU2 decU2_correct e ans hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e ans hs hC hconst x y hx hy hgen
  | trigB b e =>
    obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
    exact runTrigG_spec decU2 decU2_correct b e ans hs hC x ρ S C hx hR hS hCd hSC hG
  | trigN bs e =>
    obtain ⟨x, ρ, S, C, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
    exact runTrigN_spec decU2 decU2_ok bs e ans hs hC x ρ S C hx hR hS hCd hSC hG

/-- **The completeness theorem on the extended class**: in every model in `Type`, the total
decision is `true` exactly when the value has an elementary integral. -/
theorem decideClass_spec (p : ProblemX) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClass h = true ↔ HasElementaryIntegral v :=
  run_spec p _ (Option.some_get _).symm hC hconst v hv

/-- **Without the function semantics**: for a unified expression in `clsU2` (no normalization of
dependent nodes needed) the total decision is the decision in every model of `Problem.Model`
(`Realizes` alone, as in `Problem.decideClass_spec`). -/
theorem decideClass_uni_spec (e : UE) (h : (ProblemX.uni e).cls = true) (h2 : clsU2 e = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : (Problem.uni e).Model Kc E v) :
    (ProblemX.uni e).decideClass h = true ↔ HasElementaryIntegral v := by
  obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
  have hs : decUX e = some ((ProblemX.uni e).decideClass h) := (Option.some_get _).symm
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (decU2_total e h2)
  unfold decUX at hs
  rw [hd] at hs
  change some d = _ at hs
  rw [← Option.some.inj hs]
  exact decU2_ok e d hd Kc E hC hconst x ρ hx hR hG

/-- The class is decidable: `ProblemX.cls` is a Boolean function of the input. -/
instance : DecidablePred fun p : ProblemX ↦ p.cls = true := fun _ ↦ inferInstance

end ProblemX

/-! ### The class contains the classes proved before -/

lemma clsU0_of_uClassC {e : UE} (h : uClassC e = true) : clsU0 e = true := by
  unfold clsU0; rw [h]; rfl

lemma clsU2_of_uClass {e : UE} (h : uClass e = true) : clsU2 e = true :=
  clsU2_of_clsU0 e (clsU0_of_uClassC (by unfold uClassC; rw [h]; rfl))

lemma clsU0_of_RG {e : UE} (h : (uClassC e || clsRT e || clsRTP e || clsRTG e) = true) :
    clsU0 e = true := by
  unfold clsU0
  simp only [Bool.or_eq_true] at h ⊢
  tauto

lemma clsU0_of_0K {e : UE} (h : (uClass0 e || (klClass e || kkClass e)) = true) :
    clsU0 e = true := by
  unfold clsU0
  simp only [Bool.or_eq_true] at h ⊢
  tauto

lemma half_of_clsHalf {e : TE} (h : clsHalf e = true) :
    (hDecideG (ofCls clsU2) e).isSome = true := by
  unfold clsHalf at h
  unfold hDecideG
  generalize TE.sig e = o at h ⊢
  rcases o with _ | e'
  · cases h
  · simp only [Bool.and_eq_true] at h
    rw [Option.bind_some, if_pos h.1, ofCls_isSome]
    exact clsU2_of_uClass h.2

lemma tan_of_clsTan {e : TE} (h : clsTan e = true) :
    (tDecTanG (ofCls clsU2) e).isSome = true := by
  unfold clsTan at h
  unfold tDecTanG
  generalize tanSig e = o at h ⊢
  rcases o with _ | e'
  · cases h
  · simp only [Bool.and_eq_true] at h
    rw [Option.bind_some, if_pos h.1, ofCls_isSome]
    exact clsU2_of_uClass h.2

lemma trigB_of_chk {b : UE} {e : UT} (hc : trigChk b e = true) (h : clsU2 (e.read b) = true) :
    (runTrigG (ofCls clsU2) b e).isSome = true := by
  unfold trigChk at hc
  unfold runTrigG
  rw [if_pos hc, ofCls_isSome]
  exact h

namespace ProblemX

/-- A problem of `Problem` as a problem of `ProblemX`. -/
def ofP : Problem → ProblemX
  | .uni e => .uni e
  | .trig e => .trig e
  | .curve F e => .curve F e

/-- A problem of `Problem0` as a problem of `ProblemX`. -/
def ofP0 : Problem0 → ProblemX
  | .of p => ofP p
  | .trigB b e => .trigB b e

lemma cls_trig_of {e : TE} (h : tClassC e = true) : (ProblemX.trig e).cls = true := by
  simp only [tClassC, Bool.or_eq_true] at h
  simp only [cls, Bool.or_eq_true]
  rcases h with h | h
  · exact Or.inl (half_of_clsHalf h)
  · exact Or.inr (tan_of_clsTan h)

/-- **The class contains `Problem.clsRG`** (hence `Problem.cls`, `clsR`, `clsRP`). -/
theorem cls_ofP_RG (p : Problem) (h : p.clsRG = true) : (ofP p).cls = true := by
  cases p with
  | uni e =>
    change clsUX e = true
    unfold clsUX
    rw [clsU2_of_clsU0 e (clsU0_of_RG h)]
    rfl
  | trig e => exact cls_trig_of h
  | curve F e => exact h

/-- **The class contains `Problem.clsD`** (dependent nodes, function semantics). -/
theorem cls_ofP_D (p : Problem) (h : p.clsD = true) : (ofP p).cls = true := by
  cases p with
  | uni e =>
    change clsUX e = true
    simp only [Problem.clsD, Problem.clsR, Bool.or_eq_true, Bool.and_eq_true] at h
    unfold clsUX
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨hd, h⟩
    · refine Or.inl (clsU2_of_clsU0 e (clsU0_of_RG ?_))
      simp only [Bool.or_eq_true]; tauto
    · refine Or.inr ⟨hd, clsU2_of_clsU0 _ (clsU0_of_RG ?_)⟩
      simp only [Bool.or_eq_true]; tauto
  | trig e => exact cls_trig_of h
  | curve F e => exact h

/-- **The class contains `Problem0.clsK`** (hence `Problem0.cls`). -/
theorem cls_ofP0_K (p : Problem0) (h : p.clsK = true) : (ofP0 p).cls = true := by
  cases p with
  | of p =>
    cases p with
    | uni e =>
      change clsUX e = true
      simp only [Problem0.clsK, Problem0.cls, Problem0.cls0X, Problem0.clsKX, Problem.cls,
        Bool.or_eq_true] at h
      unfold clsUX
      refine (Bool.or_eq_true _ _).mpr (Or.inl (clsU2_of_clsU0 e ?_))
      rcases h with (h | h) | h
      · exact clsU0_of_uClassC h
      · exact clsU0_of_0K (by rw [h]; rfl)
      · exact clsU0_of_0K (by simp only [Bool.or_eq_true] at h ⊢; exact Or.inr h)
    | trig e =>
      simp only [Problem0.clsK, Problem0.cls, Problem0.cls0X, Problem0.clsKX, Problem.cls,
        Bool.or_false] at h
      exact cls_trig_of h
    | curve F e =>
      simp only [Problem0.clsK, Problem0.cls, Problem0.cls0X, Problem0.clsKX, Problem.cls,
        Bool.or_false] at h
      exact h
  | trigB b e =>
    change (runTrigG (ofCls clsU2) b e).isSome = true
    simp only [Problem0.clsK, Problem0.cls, Problem0.clsKX, tClass0, tClassKL, tClassKK,
      Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩
    · exact trigB_of_chk hc (clsU2_of_clsU0 _ (clsU0_of_0K (by rw [h]; rfl)))
    · exact trigB_of_chk hc (clsU2_of_clsU0 _ (clsU0_of_0K (by rw [h]; simp)))
    · exact trigB_of_chk hc (clsU2_of_clsU0 _ (clsU0_of_0K (by rw [h]; simp)))

end ProblemX

end Uni
