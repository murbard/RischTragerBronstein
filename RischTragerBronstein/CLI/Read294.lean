import RischTragerBronstein.CLI.Read290
import RischTragerBronstein.Mixed.ReadAnti294
import RischTragerBronstein.Mixed.RelAnti232
import RischTragerBronstein.Mixed.UnifiedKappa
import RischTragerBronstein.Mixed.ConstPieceE
import RischTragerBronstein.Mixed.ConstPointRoute
import RischTragerBronstein.Mixed.QuartPointRoute
import RischTragerBronstein.Mixed.ConstTraceRoute
import RischTragerBronstein.Mixed.QuartTraceRoute
import RischTragerBronstein.Mixed.MumSextic
import RischTragerBronstein.Mixed.ConstSextic
import RischTragerBronstein.Mixed.ConstQuartKap
import RischTragerBronstein.Mixed.ConstMobRoute
import RischTragerBronstein.Mixed.ConstMoveB
import RischTragerBronstein.Mixed.TowerField
import RischTragerBronstein.Mixed.KumTower
import RischTragerBronstein.Mixed.KumTowerK
import RischTragerBronstein.Mixed.KumTowerS
import RischTragerBronstein.Mixed.KumTowerH
import RischTragerBronstein.Mixed.UnifiedXLDeg
import RischTragerBronstein.Mixed.UnifiedPseudoEll
import RischTragerBronstein.Mixed.UnifiedConstRoot
import RischTragerBronstein.Mixed.UnifiedExpVar
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedNestPrim
import RischTragerBronstein.Mixed.PrimTopAlg
import RischTragerBronstein.Mixed.CompleteXY
import RischTragerBronstein.Mixed.ConstCurveFast
import RischTragerBronstein.Mixed.UnifiedSqrtQuick
import RischTragerBronstein.Mixed.UnifiedSqrtBranchP
import RischTragerBronstein.Mixed.UnifiedSqrtBranchL
import RischTragerBronstein.Mixed.UnifiedSqrtEvenK
import RischTragerBronstein.Mixed.UnifiedSqrtEvenW
import RischTragerBronstein.Mixed.KEEvenWK
import RischTragerBronstein.Mixed.UnifiedHermiteP2
import RischTragerBronstein.Mixed.UnifiedHermiteS
import RischTragerBronstein.Mixed.UnifiedRootPoleF
import RischTragerBronstein.Mixed.SqrtSumGate242
import RischTragerBronstein.Mixed.UnifiedKapLau
import RischTragerBronstein.Mixed.UnifiedSqrtLevels
import RischTragerBronstein.Mixed.UnifiedSubE
import RischTragerBronstein.Mixed.UnifiedSwapXL
import RischTragerBronstein.Mixed.UnifiedDepAff

/-!
# (a294, round 18) The reading "exp(k b) is the k-th power of exp(b)" proved for the typed tree

The routes of `CLI/Parse.lean` that decide an expression in the exponentials of the integer
multiples of one polynomial `b` build `u = Uni.UP.read bU up` (or `Uni.TWP.read bU twp`): the
typed tree with `exp(k b)` replaced by a product of `k` factors `exp(bU)`, `bU` the normal form
of the base printed again. The base and the multiples are computed by unverified code
(`PE.polyArg?`, `polyBase`, `polyRatio`, `PE.toUP`); a291 found that no theorem related `u` to the
tree of the parser (`gap:base-multiples`).

That relation is now checked after the decision, by the checker of a290: `a290Point p.toUET u`
(`Uni.R290.rd` between the typed tree and `u`, `Uni.HR.goodW` on both, no logarithm of a
constant in `u`), and `a290Point_spec` (`Uni.R290.read_real`) then states that the value of a
decider proved `Uni.UOK` on `u` is the truth about the germ at the rational point of the function
typed. `a290Point_spec` asks for a theorem `UOK D` about the function `D` whose value on `u` is
printed. This file provides those theorems for the deciders of these routes whose correctness was
stated only in the unfolded form (`…_spec`), each by one application of that `…_spec`; the
deciders that already have a theorem `…_ok` are listed again under one name so that every name a
tag cites is a declaration of this file, checked by the compiler. Nothing here decides.

The relation routes also print an antiderivative `G + ∑ c log D` with a theorem `…_anti` about
every differential field realizing the nodes of `u`. `a294Anti_spec` (`Uni.R294.anti_real`,
`Mixed/ReadAnti294.lean`) states it for the function typed, as germs at the point of `a290Point`;
`a294AntiS` is the text appended to the tag of the antiderivative when its checks pass.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open Uni Uni.UE CPoly Curves Curves.MT Curves.MT.Front

/-- The unfolded statement of a `…_spec` as `UOK`. -/
local macro "uok_of% " t:term : term =>
  `(fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      $t e ans h hC hconst x ρ hx hR hG)

/-- **The decision printed beside an antiderivative**: when the first component of `DA` is the
decider `D` (the theorems `…A_fst` of `Mixed/RelAnti232.lean`), it is proved `UOK` with `D`. -/
theorem a294_fst {α : Type} {DA : UE → Option (Bool × α)} {D : UE → Option Bool}
    (hfst : ∀ e, (DA e).map (·.1) = D e) (hD : UOK D) : UOK (fun e ↦ (DA e).map (·.1)) :=
  (funext hfst : (fun e ↦ (DA e).map (·.1)) = D) ▸ hD

/-! ### The relation routes (`relPE`, `PE.constRel…?`) -/

theorem a294_RelMX : UOK (fun e ↦ (RA232.uRelMXA e).map (·.1)) :=
  a294_fst RA232.uRelMXA_fst uDecideRelMX_ok

theorem a294_RelMNX : UOK (fun e ↦ (RA232.uRelMNXA e).map (·.1)) :=
  a294_fst RA232.uRelMNXA_fst uDecideRelMNX_ok

theorem a294_RelTX : UOK (fun e ↦ (RA232.uRelTXA e).map (·.1)) :=
  a294_fst RA232.uRelTXA_fst uDecideRelTX_ok

theorem a294_RelTK : UOK uDecideRelTK := uDecideRelTK_ok

theorem a294_RelB : UOK (fun e ↦ (RA232.uRelBA e).map (·.1)) :=
  a294_fst RA232.uRelBA_fst uDecideRelB_ok

theorem a294_RelK0 : UOK (uDecideRelK fun _ _ _ ↦ none) :=
  uok_of% (uDecideRelK_spec fun _ _ _ ↦ none)

theorem a294_RelK : UOK (fun e ↦ (RA232.uRelKA (fun _ _ _ ↦ none) e).map (·.1)) :=
  a294_fst (RA232.uRelKA_fst fun _ _ _ ↦ none) a294_RelK0

theorem a294_RelXEWK : UOK (fun e ↦ (RA232.uRelXEWKA e).map (·.1)) :=
  a294_fst RA232.uRelXEWKA_fst uDecideRelXEWK_ok

theorem a294_KapRel : UOK uDecideKapRel := uDecideKapRel_ok

/-! ### The constant curves (`PE.constPiece?` and its routes) -/

theorem a294_CE : UOK uDecideCE := uok_of% uDecideCE_spec
theorem a294_CP : UOK uDecideCP := uok_of% uDecideCP_spec
theorem a294_CQP : UOK uDecideCQP := uok_of% uDecideCQP_spec
theorem a294_CT : UOK uDecideCT := uok_of% uDecideCT_spec
theorem a294_CQT : UOK uDecideCQT := uok_of% uDecideCQT_spec
theorem a294_CMu6 : UOK uDecideCMu6 := uok_of% uDecideCMu6_spec
theorem a294_C6X : UOK uDecideC6X := uok_of% uDecideC6X_spec
theorem a294_CK4 : UOK uDecideCK4 := uDecideCK4_ok
theorem a294_CMob : UOK uDecideCMob := uok_of% uDecideCMob_spec
theorem a294_CMC (B mo K0 : ℕ) : UOK (uDecideCMC B mo K0) := uok_of% (uDecideCMC_spec B mo K0)
theorem a294_CNQ : UOK uDecideCNQ := uok_of% uDecideCNQ_spec
theorem a294_CQ4Fast : UOK uDecideCQ4Fast := uok_of% uDecideCQ4Fast_spec
theorem a294_CHFast : UOK uDecideCHFast := uok_of% uDecideCHFast_spec

/-! ### Roots over a tower (`PE.a182Kum?` and its relatives, `PE.xlDeg?`) -/

theorem a294_KumX (N : ℕ) : UOK (uDecideKumX N) := uDecideKumX_ok N
theorem a294_KumK (N : ℕ) : UOK (uDecideKumK N) := uDecideKumK_ok N
theorem a294_KumSX (N : ℕ) : UOK (uDecideKumSX N) := uDecideKumSX_ok N
theorem a294_KumH (cl N : ℕ) : UOK (uDecideKumH cl N) := uDecideKumH_ok cl N
theorem a294_XLD : UOK uDecideXLD := uDecideXLD_ok

/-! ### One radical over the powers of `exp(x)` (`pseudoRef`, `constRootRef`, `expVarRef`) -/

theorem a294_PCE (cand : ℕ → CPoly ℚ → EE → Option KAntiR) : UOK (uDecidePCE cand) :=
  uok_of% (uDecidePCE_spec cand)

theorem a294_KFME (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (uDecideKFME search cert) :=
  uok_of% (uDecideKFME_spec search cert)

theorem a294_XES (search : UE → (α : Type) → (UCert → Option α) → Option α) :
    UOK (uDecideXES search) :=
  uok_of% (uDecideXES_spec search)

/-! ### The readings of `Uni.TWP` (`a126Text`, `a135Text`, `a172`'s `viaPTP`) -/

/-- `twrReadP D a e` is the value on `e.read a` of the function of `a294_twrRead`. -/
theorem a294_twrReadP_eq (D : UE → Option Bool) (a : UE) (e : TWP) :
    twrReadP D a e = (fun u ↦ (AX.axDecide u).orElse fun _ ↦ twrRead D u) (e.read a) := rfl

theorem a294_twrRead (D : UE → Option Bool) (hD : UOK D) :
    UOK (fun u ↦ (AX.axDecide u).orElse fun _ ↦ twrRead D u) :=
  AX.axDecide_ok.orElse (twrRead_ok D hD)

theorem a294_twrChainC (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (fun u ↦ (AX.axDecide u).orElse fun _ ↦ twrRead (chainC search cert) u) :=
  a294_twrRead _ (chainC_ok search cert)

theorem a294_npChain : UOK npChain := npChain_ok

/-- `twrPrimTopAlgP a e` is the value of `twrPrimTopAlgN` on `e.read a`. -/
theorem a294_twrPrimTopAlgP_eq (a : UE) (e : TWP) :
    twrPrimTopAlgP a e = twrPrimTopAlgN (e.read a) := rfl

theorem a294_twrPrimTopAlgN : UOK twrPrimTopAlgN := twrPrimTopAlgN_ok

/-! ### One square root over the powers of one exponential (the chain of `refTextE`) -/

theorem a294_SQ : UOK uDecideSQ := uDecideSQ_ok

theorem a294_SPPLq (c : Option (UE × EE × List EE)) : UOK (uSPPLq c) := uok_of% (uSPPLq_spec c)
theorem a294_SPPPq (c : Option (UE × EE × List EE)) : UOK (uSPPPq c) := uok_of% (uSPPPq_spec c)
theorem a294_SPPDq (c : Option (UE × EE × List EE)) : UOK (uSPPDq c) := uok_of% (uSPPDq_spec c)
theorem a294_SPPEq (c : Option (UE × EE × List EE)) : UOK (uSPPEq c) := uok_of% (uSPPEq_spec c)

theorem a294_KPq (c : Option (UE × EE × List EE)) : UOK (uKPq c) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    spq_KPq c e ans h hC hconst x ρ hx hR hG

theorem a294_KEq (c : Option (UE × EE × List EE)) : UOK (uKEq c) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    spq_KEq c e ans h hC hconst x ρ hx hR hG

theorem a294_KP : UOK uDecideKP := uDecideKP_okB
theorem a294_KEK : UOK uDecideKEK := uDecideKEK_ok
theorem a294_KEW : UOK uDecideKEW := uDecideKEW_ok
theorem a294_KEWK : UOK uDecideKEWK := uDecideKEWK_ok
theorem a294_KapKE : UOK uDecideKapKE := uDecideKapKE_ok
theorem a294_HP2 (b : UE) : UOK (uDecideHP2 b) := uDecideHP2_ok b
theorem a294_HS (b : UE) : UOK (uDecideHS b) := uDecideHS_ok b
theorem a294_RPF : UOK uDecideRPF := uok_of% uDecideRPF_spec
theorem a294_KSg (N : ℕ) : UOK (uDecideKSg N) := uDecideKSg_ok N
theorem a294_SPAQ : UOK uDecideSPAQ := uok_of% uDecideSPAQ_spec
theorem a294_SPAW : UOK uDecideSPAW := uok_of% uDecideSPAW_spec
theorem a294_SPAK : UOK uDecideSPAK := uok_of% uDecideSPAK_spec
theorem a294_LauFQ (b : UE) : UOK (uDecideLauFQ b) := uok_of% (uDecideLauFQ_spec b)
theorem a294_LauFW (b : UE) : UOK (uDecideLauFW b) := uok_of% (uDecideLauFW_spec b)
theorem a294_LauFWK (b : UE) : UOK (uDecideLauFWK b) := uok_of% (uDecideLauFWK_spec b)
theorem a294_LauFKap (b : UE) : UOK (uDecideLauFKap b) := uDecideLauFKap_ok b
theorem a294_LauFK (b : UE) : UOK (uDecideLauFK b) := uok_of% (uDecideLauFK_spec b)
theorem a294_LauM (b z : UE) : UOK (uDecideLauM b z) := uok_of% (uDecideLauM_spec b z)
theorem a294_Br (b : UE) : UOK (uDecideBr b) := uok_of% (uDecideBr_spec b)
theorem a294_BrPAL (b : UE) : UOK (uDecideBrPAL b) := uok_of% (uDecideBrPAL_spec b)

theorem a294_E0 (search : (α : Type) → (UCert → Option α) → Option α) :
    UOK (uDecideE0 search) :=
  uok_of% (uDecideE0_spec search)

theorem a294_uDecide : UOK uDecide := uok_of% uDecide_spec
theorem a294_Tw : UOK uDecideTw := uDecideTw_ok
theorem a294_uRun (c : UCert) : UOK (uRun c) := uok_of% (uRun_spec c)

/-! ### The antiderivatives of the relation routes, for the function typed -/

theorem a294_antiMX {e : UE} {b : Bool} {A : RA232.Anti}
    (h : RA232.uRelMXA e = some (b, some A)) : R294.AntiOK e A :=
  fun x ρ hx hR ↦ RA232.uRelMXA_anti e b A h x ρ hx hR

theorem a294_antiMNX {e : UE} {b : Bool} {A : RA232.Anti}
    (h : RA232.uRelMNXA e = some (b, some A)) : R294.AntiOK e A :=
  fun x ρ hx hR ↦ RA232.uRelMNXA_anti e b A h x ρ hx hR

theorem a294_antiTX {e : UE} {b : Bool} {A : RA232.Anti}
    (h : RA232.uRelTXA e = some (b, some A)) : R294.AntiOK e A :=
  fun x ρ hx hR ↦ RA232.uRelTXA_anti e b A h x ρ hx hR

theorem a294_antiB {e : UE} {b : Bool} {A : RA232.Anti}
    (h : RA232.uRelBA e = some (b, some A)) : R294.AntiOK e A :=
  fun x ρ hx hR ↦ RA232.uRelBA_anti e b A h x ρ hx hR

theorem a294_antiK {e : UE} {b : Bool} {A : RA232.Anti}
    (h : RA232.uRelKA (fun _ _ _ ↦ none) e = some (b, some A)) : R294.AntiOK e A :=
  fun x ρ hx hR ↦ RA232.uRelKA_anti (fun _ _ _ ↦ none) e b A h x ρ hx hR

theorem a294_antiXEWK {e : UE} {b : Bool} {A : RA232.Anti}
    (h : RA232.uRelXEWKA e = some (b, some A)) : R294.AntiOK e A :=
  fun x ρ hx hR ↦ RA232.uRelXEWKA_anti e b A h x ρ hx hR

/-- **What a value of `a290Point` proves about an antiderivative** `A` of the reading `u`
(`Uni.R294.anti_real`): when every node of `A` is a node of `u`, the germ at the point of the
function typed is `g′ + ∑ c d′/d` for the germs `g`, `d` of the functions of `A`. -/
theorem a294Anti_spec {a : RM.UET} {u : UE} {A : RA232.Anti} {t : ℚ} (hA : R294.AntiOK u A)
    (hp : a290Point a u = some t) (hs : R294.antiSub u A = true) : R294.AntiAt a t A := by
  unfold a290Point at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  exact R294.anti_real hA h'.1.1 (HR.goodW_spec _ h'.2) hc.1 hs

/-- **The end of the tag of an antiderivative of a relation route**, when the reading is proved
(`a290Point`) and the nodes of the antiderivative are nodes of the read expression
(`Uni.R294.antiSub`); empty otherwise. `thm`: the theorem `AntiOK` of the route. -/
def a294AntiS (a : RM.UET) (u : UE) (A : Option RA232.Anti) (thm : String) : String :=
  match A, a290Point a u with
  | some A, some t =>
    if R294.antiSub u A then
      "; for the functions near z0 = " ++ a290Q t ++ ": the germ at z0 of the function of " ++
        "the integrand printed above (Uni.RM.UET.fv of its tree, principal branches) is " ++
        "g' + sum c d'/d, g and d the germs at z0 of the complex functions of G and of the D " ++
        "of the value G + sum c log(D) returned by the route, whose nodes are nodes of the " ++
        "read expression (Uni.R294.antiSub); the line above prints that value after the " ++
        "removal of its factors 1 and terms 0 (Anti10.tidy, a display step without a " ++
        "theorem): Uni.R294.anti_real with " ++ thm ++ " (RTB.CLI.a294Anti_spec), under the " ++
        "checks of the decision tag below at z0 (Uni.R290.rd, Uni.HR.goodW, no logarithm of " ++
        "a constant in the read expression, so that no transcendence statement is used)"
    else ""
  | _, _ => ""

end RTB.CLI
