import RischTragerBronstein.Mixed.HypReal228
import RischTragerBronstein.Mixed.PowRead228
import RischTragerBronstein.Mixed.UnifiedRexNZ
import RischTragerBronstein.Mixed.UnifiedRadTrans
import RischTragerBronstein.Mixed.RealModelTrig
import RischTragerBronstein.Mixed.LamTower2
import RischTragerBronstein.Mixed.UnifiedCxE
import RischTragerBronstein.Mixed.LogLinProd
import RischTragerBronstein.Mixed.ExpLaurentPole
import RischTragerBronstein.Mixed.ExpLaurentDecide
import RischTragerBronstein.Mixed.UnifiedAsinAK
import RischTragerBronstein.Mixed.UnifiedAsinLogM
import RischTragerBronstein.Mixed.UnifiedAsinQR
import RischTragerBronstein.Mixed.UnifiedAsinQK
import RischTragerBronstein.Mixed.UnifiedAsinRS
import RischTragerBronstein.Mixed.UnifiedSplitNP
import RischTragerBronstein.Mixed.UnifiedAcos
import RischTragerBronstein.Mixed.UnifiedAsinQ
import RischTragerBronstein.Mixed.AsinTrigSub
import RischTragerBronstein.Mixed.UnifiedCstGen
import RischTragerBronstein.Mixed.UnifiedAsinEx
import RischTragerBronstein.Mixed.UnifiedAsin2

/-!
# Hypotheses to theorems: the deciders under `RealBranch`, `ProdBranch`, `ExpInv`, `ExpHom`,
`LogQ`, `LogLin` decide the functions (a228)

Each decider below is proved correct in every differential field realizing the nodes
(`UE.Realizes`, `UE.Gen`) *under a named hypothesis*. Here the hypothesis is proved in the field
`RF z₀ ov0 e` of the functions (the germs at `z₀` of `z` and of the node functions of `e`,
`Mixed/RealModel.lean`), so that the answer is the truth about the elementary integrability of
the function of `e` near `z₀`, without hypothesis:

* `RealBranch`, `ProdBranch`, `ExpInv`: `Uni.HR.realBranch_R`, `prodBranch_R`, `expInv_R`
  (`Mixed/HypReal228.lean`), at a rational point `t` good for `e` where the checks `brOK`,
  `pbOK` pass. Generic transfers `rb_real0`, `rb_real1`, `rb_real2`, `rb_real12` (one plan, the
  plan of a search, two plans, both) and the composed theorems `brDecide_real`,
  `brDecideD_real`, `asnDB_real`, `asnDBF_real`, `axBC_real`, `axBCF_real`, `axB_real`,
  `axB2_real`, `axBX_real`, `axQ1_real`, `axQ2_real`, `axQD_real`, `asnP1B_real`,
  `asnEvB_real`, `asBr_real`, `spxB_real`, `lgB_real`, `lgBM_real`, `qrB_real`, `qkB_real`,
  `akB_real`, `rsB_real`, `acBr_real`, `lgBMA_real`, `qrBA_real`, `pbDecide_real`,
  `expInvRun_real`.
* `LogQ` (`logQ_R`, Hermite–Lindemann from Schanuel's theorem: `Uni.logQ_real`), `LogLin`
  (`logLin_R`, no transcendence: `Uni.logLin_real`), `ExpHom` (`expHom_R`: the exponential
  nodes are the exponential function, `exp(∑ kᵢ aᵢ) = ∏ exp(aᵢ)^{kᵢ}`, `exp(log b) = b`), at
  every point good for `e`. Composed theorems `cbDecideT_real`, `ceDecide_real`,
  `cnDecide_real`, `cnDecideD_real`, `logLinDecide_real`, `lpDecide_real`, `poleDecide_real`,
  `prodLLDecide_real`.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel` (through
the transcendence clause of `Realizes` in the field of the functions, `Uni.RM.realizes_R`, and
`Uni.logQ_real`). The module is listed in `schanuelModules` of `scripts/audit/Axioms.lean`; no
decider depends on it.
-/

open Filter Topology Set Polynomial Differential IntermediateField
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

noncomputable section

namespace Uni.HR

open Uni.RM Uni.GE UE

variable {z₀ : ℂ}

/-! ### Generic transfers under `RealBranch` -/

/-- **One plan**: a decision proved in every realization (function semantics) satisfying
`RealBranch` for the plan is the decision for the functions, where `brOK` passes. -/
theorem rb_real0 {e : UE} {ans : Bool} {t : ℚ} {pl : BRPlan} (hg : Good (t : ℂ) ov0 e)
    (hB : brOK t pl e = true)
    (spec : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → RealizesF x ρ e → UE.Gen K' x ρ e →
      RealBranch x ρ pl → (ans = true ↔ HasElementaryIntegral (UE.val x ρ e))) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T (t : ℂ) ov0 e)
  exact spec ℂ (Uni.RM.RF (t : ℂ) ov0 e) (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizesF_R e hg) (gen_R e hg) (realBranch_R hg hB)

/-- **The plan of a search** (`brFind e`, `brFind (acF e)`, `asBrFind e`). -/
theorem rb_real1 {e : UE} {ans : Bool} {t : ℚ} (o : Option BRPlan) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, o = some pl → brOK t pl e = true)
    (spec : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → RealizesF x ρ e → UE.Gen K' x ρ e →
      (∀ pl, o = some pl → RealBranch x ρ pl) →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e))) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T (t : ℂ) ov0 e)
  exact spec ℂ (Uni.RM.RF (t : ℂ) ov0 e) (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizesF_R e hg) (gen_R e hg) fun pl hpl ↦ realBranch_R hg (hB pl hpl)

/-- **Two plans** (`brFind2 e`) and one (`brFind e`). -/
theorem rb_real12 {e : UE} {ans : Bool} {t : ℚ} (o2 : Option (BRPlan × BRPlan))
    (o : Option BRPlan) (hg : Good (t : ℂ) ov0 e)
    (hB2 : ∀ pp, o2 = some pp → brOK t pp.1 e = true ∧ brOK t pp.2 e = true)
    (hB : ∀ pl, o = some pl → brOK t pl e = true)
    (spec : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → RealizesF x ρ e → UE.Gen K' x ρ e →
      (∀ pp, o2 = some pp → RealBranch x ρ pp.1 ∧ RealBranch x ρ pp.2) →
      (∀ pl, o = some pl → RealBranch x ρ pl) →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e))) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T (t : ℂ) ov0 e)
  exact spec ℂ (Uni.RM.RF (t : ℂ) ov0 e) (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizesF_R e hg) (gen_R e hg)
    (fun pp hpp ↦ ⟨realBranch_R hg (hB2 pp hpp).1, realBranch_R hg (hB2 pp hpp).2⟩)
    fun pl hpl ↦ realBranch_R hg (hB pl hpl)

/-- **Two plans** (`brFind2 e`). -/
theorem rb_real2 {e : UE} {ans : Bool} {t : ℚ} (o2 : Option (BRPlan × BRPlan))
    (hg : Good (t : ℂ) ov0 e)
    (hB2 : ∀ pp, o2 = some pp → brOK t pp.1 e = true ∧ brOK t pp.2 e = true)
    (spec : ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → RealizesF x ρ e → UE.Gen K' x ρ e →
      (∀ pp, o2 = some pp → RealBranch x ρ pp.1 ∧ RealBranch x ρ pp.2) →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e))) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real12 o2 none hg hB2 (fun _ h ↦ by cases h)
    fun K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG h2 _ ↦ spec K' F' hC hc x ρ hx hRF hG h2

/-! ### The deciders under `RealBranch` -/

section Br

variable {e : UE} {ans : Bool} {t : ℚ}

theorem brDecide_real (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (h : brDecide search cert e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    brDecide_spec search cert e ans h hC hc x ρ hx hRF.1 hG hB'

theorem brDecideD_real (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (h : brDecideD search cert e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    brDecideD_spec search cert e ans h hC hc x ρ hx hRF hG hB'

theorem asnDB_real {pl : BRPlan} (h : asnDB pl e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : brOK t pl e = true) : ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real0 hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    asnDB_spec pl e ans h hC hc x ρ hx hRF.1 hG hB'

theorem asnDBF_real {pl : BRPlan} (h : asnDBF pl e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : brOK t pl e = true) : ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real0 hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    asnDBF_spec pl e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axBC_real (h : axBC e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    axBC_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axBCF_real (h : axBCF e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    axBCF_spec e ans h hC hc x ρ hx hRF hG hB'

theorem axB_real (h : AX.axB e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AX.axB_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axBX_real (h : AX.axBX e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AX.axBX_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axB2_real (h : axB2 e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pp, brFind2 e = some pp → brOK t pp.1 e = true ∧ brOK t pp.2 e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real2 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    axB2_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axQ1_real (h : AX.axQ1 e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AX.axQ1_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axQ2_real (h : AX.axQ2 e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pp, brFind2 e = some pp → brOK t pp.1 e = true ∧ brOK t pp.2 e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real2 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AX.axQ2_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem axQD_real (h : AX.axQD e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AX.axQD_spec e ans h hC hc x ρ hx hRF hG hB'

theorem asnP1B_real (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (h : asnP1B (fun g ↦ uDecideS (search g) g) e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    asnP1BS_spec search e ans h hC hc x ρ hx hRF.1 hG hB'

theorem asnEvB_real (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (h : asnEvB (fun g ↦ uDecideS (search g) g) e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    asnEvBS_spec search e ans h hC hc x ρ hx hRF.1 hG hB'

theorem asBr_real (h : AT.asBr e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, AT.asBrFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AT.asBr_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem spxB_real (srch : UE → (α : Type) → (UCert → Option α) → Option α)
    (h : SPX.spxB srch e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    SPX.spxB_spec srch e ans h hC hc x ρ hx hRF hG hB'

theorem lgB_real (h : LG.lgB e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    LG.lgB_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem lgBM_real (h : LG.lgBM e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    LG.lgBM_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem qrB_real (h : QR.qrB e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    QR.qrB_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem qkB_real (srch : UE → (α : Type) → (UCert → Option α) → Option α)
    (h : QK.qkB srch e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    QK.qkB_spec srch e ans h hC hc x ρ hx hRF.1 hG hB'

theorem akB_real (h : AK.akB e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    AK.akB_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem rsB_real (srch : UE → (α : Type) → (UCert → Option α) → Option α)
    (h : RS.rsB srch e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB2 : ∀ pp, brFind2 e = some pp → brOK t pp.1 e = true ∧ brOK t pp.2 e = true)
    (hB : ∀ pl, brFind e = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real12 _ _ hg hB2 hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB2' hB' ↦
    RS.rsB_spec srch e ans h hC hc x ρ hx hRF.1 hG hB2' hB'

theorem acBr_real {D : UE → Option Bool} (hD : UOK D) (h : acBr D e = some ans)
    (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind (AC.acF e) = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    acBr_spec D hD e ans h hC hc x ρ hx hRF.1 hG hB'

theorem lgBMA_real (h : LG.lgBMA e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind (AC.acF e) = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    LG.lgBMA_spec e ans h hC hc x ρ hx hRF.1 hG hB'

theorem qrBA_real (h : QR.qrBA e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, brFind (AC.acF e) = some pl → brOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) :=
  rb_real1 _ hg hB fun _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG hB' ↦
    QR.qrBA_spec e ans h hC hc x ρ hx hRF.1 hG hB'

end Br

/-! ### `ProdBranch`, `ExpInv` -/

/-- **`pbDecide` decides the functions** where `pbOK` passes for its plan. -/
theorem pbDecide_real {D : UE → Option Bool} (hD : UOK D) {e : UE} {ans : Bool} {t : ℚ}
    (h : pbDecide D e = some ans) (hg : Good (t : ℂ) ov0 e)
    (hB : ∀ pl, pbFind e = some pl → pbOK t pl e = true) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T (t : ℂ) ov0 e)
  exact pbDecide_spec D hD e ans h (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (gen_R e hg) fun pl hpl ↦ prodBranch_R hg (hB pl hpl)

/-- **`expInvRun` decides the functions** at every point good for the input. -/
theorem expInvRun_real {D : UE → Option Bool} (hD : UOK D) {b e : UE} {ans : Bool}
    (h : expInvRun D b e = some ans) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  have hn : UE.exp (.neg b) ∈ e.nodes := by
    unfold expInvRun nodeRun at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1
  exact expInvRun_spec D hD b e ans h (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (gen_R e hg) (expInv_R hg hn)

/-! ### `LogQ`, `LogLin`, `ExpHom` -/

/-- The function of a constant logarithm node `log a`, `a` of rational value `c > 0`: the real
logarithm of `c`. -/
lemma ρR_logcv {e : UE} (hg : Good z₀ ov0 e) {a : UE} {c : ℚ} (hm : UE.log a ∈ e.nodes)
    (hc : cval a = some c) (hc0 : 0 < c) :
    ρR z₀ ov0 e (.log a) = algebraMap ℂ (Uni.RM.RF z₀ ov0 e) ((Real.log c : ℝ) : ℂ) := by
  rw [ρR_const hm (c := ((Real.log c : ℝ) : ℂ)) ?_ (good_of_node e hg _ hm)]
  funext z
  change Complex.log (fv ov0 a z) = _
  rw [← fv_val z a, cval_spec z (ρz z) a c hc, Complex.ofReal_log (by exact_mod_cast hc0.le)]
  push_cast; rfl

/-- **`LogQ` holds in the field of the functions** (Hermite–Lindemann, from Schanuel's
theorem). -/
theorem logQ_R (e : UE) (hg : Good z₀ ov0 e) : LogQ (ρR z₀ ov0 e) e := by
  letI : Algebra ℝ (Uni.RM.RF z₀ ov0 e) :=
    ((algebraMap ℂ (Uni.RM.RF z₀ ov0 e)).comp Complex.ofRealHom).toAlgebra
  exact logQ_real _ e fun a c hm hc hc0 ↦ ρR_logcv hg hm hc hc0

/-- **`LogLin` holds in the field of the functions** (no transcendence: the real logarithm is
injective). -/
theorem logLin_R (e : UE) (hg : Good z₀ ov0 e) : LogLin (ρR z₀ ov0 e) e := by
  letI : Algebra ℝ (Uni.RM.RF z₀ ov0 e) :=
    ((algebraMap ℂ (Uni.RM.RF z₀ ov0 e)).comp Complex.ofRealHom).toAlgebra
  exact logLin_real _ e fun c hm hc ↦ ρR_logc hg hc hm

/-- `∑ kᵢ aᵢ(z)` for a word in exponential nodes `exp(aᵢ)`. -/
def argSum (l : List (UE × ℤ)) (z : ℂ) : ℂ := (l.map fun q ↦ (q.2 : ℂ) * fv ov0 (argOf q.1) z).sum

/-- `∑ mⱼ log cⱼ` for a word in constant logarithm nodes. -/
def logSum (m : List (UE × ℤ)) : ℂ := (m.map fun q ↦ (q.2 : ℂ) * ((Real.log (logCv q.1) : ℝ) : ℂ)).sum

lemma intCast_mer (k : ℤ) :
    ((k : Mer z₀)) = mk (fun _ ↦ (k : ℂ)) (MeromorphicAt.const _ z₀) := by
  rw [← Mer.algebraMap_eq, map_intCast]

lemma coe_add' {e : UE} (u v : Uni.RM.RF z₀ ov0 e) :
    ((u + v : Uni.RM.RF z₀ ov0 e) : Mer z₀) = (u : Mer z₀) + (v : Mer z₀) := rfl

lemma coe_mul' {e : UE} (u v : Uni.RM.RF z₀ ov0 e) :
    ((u * v : Uni.RM.RF z₀ ov0 e) : Mer z₀) = (u : Mer z₀) * (v : Mer z₀) := rfl

lemma coe_int' {e : UE} (k : ℤ) :
    (((k : Uni.RM.RF z₀ ov0 e)) : Mer z₀) = (k : Mer z₀) :=
  map_intCast (DS (T z₀ ov0 e)).val.toRingHom k

/-- The sum of the arguments of a word in exponential nodes of `e`, as a germ. -/
lemma argSum_coe {e : UE} (hg : Good z₀ ov0 e) : ∀ l : List (UE × ℤ),
    (∀ q ∈ l, ∃ a, q.1 = .exp a ∧ q.1 ∈ e.nodes) →
    ∃ hm : MeromorphicAt (argSum l) z₀,
      (((l.map fun q ↦ (q.2 : Uni.RM.RF z₀ ov0 e) * UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) (argOf q.1)).sum :
        Uni.RM.RF z₀ ov0 e) : Mer z₀) = mk (argSum l) hm
  | [], _ => by
    have hfun : argSum [] = fun _ ↦ (0 : ℂ) := by funext z; simp [argSum]
    refine ⟨hfun ▸ MeromorphicAt.const 0 z₀, ?_⟩
    simp only [List.map_nil, List.sum_nil, ZeroMemClass.coe_zero]
    rw [mk_zero, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by rw [hfun]
  | q :: l, h => by
    obtain ⟨a, hq, hn⟩ := h q (List.mem_cons_self ..)
    obtain ⟨hm, ih⟩ := argSum_coe hg l fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have hgn : Good z₀ ov0 (.exp a) := good_of_node e hg _ (hq ▸ hn)
    have hga : Good z₀ ov0 a := hgn.1
    have hva : ((UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) (argOf q.1) : Uni.RM.RF z₀ ov0 e) : Mer z₀) =
        mk (fv ov0 a) (mer a hga) := by
      rw [hq]
      change ((UE.val (xR z₀ ov0 e) (ρR z₀ ov0 e) a : Uni.RM.RF z₀ ov0 e) : Mer z₀) = _
      rw [val_R_coe e a (nodes_sub_exp (hq ▸ hn)), val_M a hga]
    have hm1 : MeromorphicAt (fun z ↦ (q.2 : ℂ) * fv ov0 a z) z₀ :=
      (MeromorphicAt.const _ z₀).mul (mer a hga)
    have hfun : argSum (q :: l) = (fun z ↦ (q.2 : ℂ) * fv ov0 a z) + argSum l := by
      funext z
      simp [argSum, hq, argOf]
    refine ⟨hfun ▸ hm1.add hm, ?_⟩
    rw [List.map_cons, List.sum_cons, coe_add', coe_mul', coe_int', ih, hva, intCast_mer, mk_mul,
      mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by rw [hfun]; rfl

/-- The product of a word in exponential nodes of `e`, as a germ: `exp(∑ kᵢ aᵢ)`. -/
lemma wprod_coe {e : UE} (hg : Good z₀ ov0 e) : ∀ l : List (UE × ℤ),
    (∀ q ∈ l, ∃ a, q.1 = .exp a ∧ q.1 ∈ e.nodes) →
    ∃ hm : MeromorphicAt (fun z ↦ Complex.exp (argSum l z)) z₀,
      ((wprod (ρR z₀ ov0 e) l : Uni.RM.RF z₀ ov0 e) : Mer z₀) =
        mk (fun z ↦ Complex.exp (argSum l z)) hm
  | [], _ => ⟨by simp [argSum], by
      simp [wprod, argSum, mk_one]⟩
  | q :: l, h => by
    obtain ⟨a, hq, hn⟩ := h q (List.mem_cons_self ..)
    obtain ⟨hm, ih⟩ := wprod_coe hg l fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have hgn : Good z₀ ov0 (.exp a) := good_of_node e hg _ (hq ▸ hn)
    have hz : ∀ (u : Uni.RM.RF z₀ ov0 e) (k : ℤ), ((u ^ k : Uni.RM.RF z₀ ov0 e) : Mer z₀) = (u : Mer z₀) ^ k :=
      fun u k ↦ map_zpow₀ (DS (T z₀ ov0 e)).val.toRingHom u k
    have hfun : (fun z ↦ Complex.exp (argSum (q :: l) z)) =
        (fv ov0 (.exp a)) ^ q.2 * fun z ↦ Complex.exp (argSum l z) := by
      funext z
      have : argSum (q :: l) z = (q.2 : ℂ) * fv ov0 a z + argSum l z := by
        simp [argSum, hq, argOf]
      rw [this, Complex.exp_add, Complex.exp_int_mul]
      rfl
    refine ⟨hfun ▸ ((mer _ hgn).zpow q.2).mul hm, ?_⟩
    rw [wprod_cons]
    push_cast
    rw [hz, ih, hq, ρR_coe (hq ▸ hn), ρM_eq (mer _ hgn), mk_zpow_eq, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by rw [hfun]

/-- The sum of a word in constant logarithm nodes of `e`: a constant. -/
lemma logSum_R {e : UE} (hg : Good z₀ ov0 e) : ∀ m : List (UE × ℤ),
    (∀ q ∈ m, ∃ a c, q.1 = .log a ∧ q.1 ∈ e.nodes ∧ cval a = some c ∧ 0 < c) →
    (m.map fun q ↦ (q.2 : Uni.RM.RF z₀ ov0 e) * ρR z₀ ov0 e q.1).sum =
        algebraMap ℂ (Uni.RM.RF z₀ ov0 e) (logSum m) ∧
      Complex.exp (logSum m) = ((formPi m : ℚ) : ℂ)
  | [], _ => by simp [logSum, formPi]
  | q :: m, h => by
    obtain ⟨a, c, hq, hn, hc, hc0⟩ := h q (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := logSum_R hg m fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have hlc : logCv q.1 = c := by rw [hq, logCv, hc]; rfl
    have hls : logSum (q :: m) = (q.2 : ℂ) * ((Real.log c : ℝ) : ℂ) + logSum m := by
      simp [logSum, hlc]
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ih1, hls, hq, ρR_logcv hg (hq ▸ hn) hc hc0, map_add,
        map_mul, map_intCast]
    · have hfp : formPi (q :: m) = c ^ q.2 * formPi m := by
        simp only [formPi, List.map_cons, List.prod_cons, hlc]
      rw [hls, Complex.exp_add, Complex.exp_int_mul, ih2, hfp, ← Complex.ofReal_exp,
        Real.exp_log hc']
      push_cast
      rfl

/-- **`ExpHom` holds in the field of the functions**: the exponential nodes are values of the
exponential function. -/
theorem expHom_R (e : UE) (hg : Good z₀ ov0 e) : ExpHom (xR z₀ ov0 e) (ρR z₀ ov0 e) e := by
  intro l m hl hm hsum
  obtain ⟨hm1, h1⟩ := argSum_coe hg l hl
  obtain ⟨hm2, h2⟩ := wprod_coe hg l hl
  obtain ⟨h3, h4⟩ := logSum_R hg m hm
  rw [h3] at hsum
  have hs' := congrArg (fun z : Uni.RM.RF z₀ ov0 e ↦ (z : Mer z₀)) hsum
  rw [h1] at hs'
  change mk (argSum l) hm1 = algebraMap ℂ (Mer z₀) (logSum m) at hs'
  rw [Mer.algebraMap_eq, mk_eq_mk] at hs'
  apply Subtype.ext
  rw [h2]
  change _ = (((formPi m : ℚ) : Uni.RM.RF z₀ ov0 e) : Mer z₀)
  push_cast
  rw [ratCast_eq, mk_eq_mk]
  filter_upwards [hs'] with z hz
  rw [hz, h4]

section Cst

variable {e : UE} {ans : Bool}

/-- **`cbDecideT` decides the functions** (`ExpHom`, `LogQ` proved), at every point good for the
input. -/
theorem cbDecideT_real (srch : UE → (α : Type) → (UCert → Option α) → Option α) {nm : String}
    (h : cbDecideT srch e = some (ans, nm)) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact cbDecideT_spec srch e ans nm h (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (expHom_R e hg) (logQ_R e hg) (gen_R e hg)

/-- **`ceDecide` decides the functions** (`ExpHom`, `LogQ` proved). -/
theorem ceDecide_real (srch : UE → (α : Type) → (UCert → Option α) → Option α) {nm : String}
    (h : ceDecide srch e = some (ans, nm)) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact ceDecide_spec srch e ans nm h (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (expHom_R e hg) (logQ_R e hg) (gen_R e hg)

/-- **`logLinDecide` decides the functions** (`LogLin` proved). -/
theorem logLinDecide_real (h : logLinDecide e = some ans) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact logLinDecide_spec e ans h (fun _ ↦ rfl) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (logLin_R e hg) (gen_R e hg)

/-- **`lpDecide` decides the functions** (`LogLin` proved). -/
theorem lpDecide_real (h : lpDecide e = some ans) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact lpDecide_spec e ans h (fun _ ↦ rfl) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (logLin_R e hg) (gen_R e hg)

/-- **`poleDecide` decides the functions** (`LogLin` proved). -/
theorem poleDecide_real (h : poleDecide e = some ans) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact poleDecide_spec e ans h (fun _ ↦ rfl) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (logLin_R e hg) (gen_R e hg)

/-- **`prodLLDecide` decides the functions** (`LogLin` proved). -/
theorem prodLLDecide_real (h : prodLLDecide e = some ans) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact prodLLDecide_spec e ans h (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (logLin_R e hg) (gen_R e hg)

/-- **`cnDecide` decides the functions** (`LogQ` proved). -/
theorem cnDecide_real (srch : UE → (α : Type) → (UCert → Option α) → Option α) {nm : String}
    (h : cnDecide srch e = some (ans, nm)) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact cnDecide_spec srch e ans nm h (fun _ ↦ rfl) (DF_const _) (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizes_R e hg) (logQ_R e hg) (gen_R e hg)

/-- **`cnDecideD` decides the functions** (`LogQ` proved; the function semantics). -/
theorem cnDecideD_real (h : cnDecideD e = some ans) (hg : Good z₀ ov0 e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov0 e)
  exact cnDecideD_spec e ans h (xR _ ov0 e) (ρR _ ov0 e)
    (xR_deriv e) (realizesF_R e hg) (logQ_R e hg) (gen_R e hg)

end Cst

/-! ### The readings checked by `feq` and `negFold` (formerly numerical, `ueGuard`) -/

section Read

variable {a b : UE} {ans : Bool} {t : ℚ}

/-- **A decision on a reading checked by `feq` is the decision for the input function**: `D` a
correct decider, `b` the reading of `a`. -/
theorem read_real {D : UE → Option Bool} (hD : UOK D) (h : D b = some ans)
    (hf : feq t a b = true) (hg : Good (t : ℂ) ov0 a) (hg' : Good (t : ℂ) ov0 b) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a) :=
  (uok_real hD h _ _ hg').trans (hei_feq hf hg hg').symm

/-- **`rexDecideN` on the reading of the powers** (`x^(x + 2)` read as `x^x · x · x`). -/
theorem rexDecideN_read (h : rexDecideN b = some ans) (hf : feq t a b = true)
    (hg : Good (t : ℂ) ov0 a) (hg' : Good (t : ℂ) ov0 b) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a) :=
  read_real (D := rexDecideN)
    (fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦ rexDecideN_spec e ans h x ρ hx hR)
    h hf hg hg'

/-- **`uDecideS` on the reading of the powers** (`exp(log(x)/k)` read as `root(k, x)`). -/
theorem uDecideS_read (search : (α : Type) → (UCert → Option α) → Option α)
    (h : uDecideS search b = some ans) (hf : feq t a b = true)
    (hg : Good (t : ℂ) ov0 a) (hg' : Good (t : ℂ) ov0 b) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a) :=
  read_real (D := uDecideS search)
    (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      uDecideS_spec search e ans h hC hconst x ρ hx hR hG)
    h hf hg hg'

/-- **`axS` on the reading of the powers.** -/
theorem axS_read (h : AX.axS b = some ans) (hf : feq t a b = true)
    (hg : Good (t : ℂ) ov0 a) (hg' : Good (t : ℂ) ov0 b) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a) :=
  read_real (D := AX.axS)
    (fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      AX.axS_spec e ans h hC hconst x ρ hx hR hG)
    h hf hg hg'

/-- **`rtDecide` on the reading of the powers.** -/
theorem rtDecide_read (h : RTX.rtDecide b = some ans) (hf : feq t a b = true)
    (hg : Good (t : ℂ) ov0 a) (hg' : Good (t : ℂ) ov0 b) :
    ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a) :=
  read_real RTX.rtDecide_ok h hf hg hg'

/-- **`cfDecideG` on the expression with the negated constants folded** (`negFold`). -/
theorem cfDecideG_negFold {e : UE} (h : cfDecideG (negFold e) = some ans)
    (hg : Good z₀ ov0 e) (hg' : Good z₀ ov0 (negFold e)) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) :=
  (uok_real cfDecideG_spec h _ _ hg').trans (hei_negFold hg hg').symm

end Read

end Uni.HR
