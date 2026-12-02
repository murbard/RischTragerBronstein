import RischTragerBronstein.Mixed.KEEven
import RischTragerBronstein.Mixed.UnifiedSqrtPolePellE
import RischTragerBronstein.Mixed.UnifiedSqrtPell
import RischTragerBronstein.Mixed.UnifiedRelPropE

/-!
# A square root of even degree over an exponential, without poles

`e = e₁ √a`, `a = A(t)` squarefree of even degree in `t = exp(…)`, `A(0) ≠ 0`, the denominator
of `e₁` a constant times `tᵏ Aˡ`: no pole at a finite `t ≠ 0`. There are two places above
`t = 0` and two at infinity; the logarithms of a Liouville form are supported there
(`ke_liouville_logs`). `keDecideEven` decides in two cases: no such function but the constants
times powers of `t` (two Manin certificates: `keDecideEv0`), and genus `0` with the radicand
`s² t² + b t + β²` (the two logarithms explicit: `keConic`).

* `keEvenSolve`, `frontSqrtKE`, `frontSqrtKE_sound`: the front end (`frontSqrtPEvenWith` with
  no pole);
* `runSqrtKE`, `uDecideKE`, **`uDecideKE_spec`** (the shape of `uDecideS_spec`);
* `uDecideRelXE`, **`uDecideRelXE_spec`**: the relation case of `uDecideRelX` with `uDecideKE`
  first on the remainders.

It decides `1/√(e²ˣ − eˣ + x²)` (not elementary) and, with `uDecideRelXE`, the genus `0`
relation case `√(e²ˣ − eˣ + x²)/(x (eˣ − 1))` (not elementary).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The exponential-level solver without poles, any degree: `keDecideEven`. -/
def keEvenSolve : SqrtPoleExpSolver := fun K lv m _ A B kt l cq ↦
  match cq with
  | [] => keDecideEven Fc K lv m A B kt l
  | _ :: _ => none

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **The front end for `∫ e₁ √a` without poles, `a` of even degree in an exponential.** -/
def frontSqrtKE (a e1 : EE) : Option Bool :=
  frontSqrtPEvenWith [c0, [1]] (keEvenSolve [c0, [1]]) (spE a e1 []) a e1 []

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontSqrtKE` is correct.** -/
theorem frontSqrtKE_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKE c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 []).nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEvenWith_sound _ hmon hdeg _ a e1 [] b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideEven_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen [c0, [1]] _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen [c0, [1]] _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`√a` is not in the tower** when `frontSqrtKE` answers. -/
lemma frontSqrtKE_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKE c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 :=
  frontSqrtPEvenWith_irr hmon hdeg _ _ a e1 [] b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root of even degree over an exponential without poles**: `e` has the one node
`√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0` checked); the
decision `frontSqrtKE`. -/
def runSqrtKE (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 []) = true then
      frontSqrtKE [0, -1] ae (s.split ae).2
    else none

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtKE` is correct.** -/
theorem runSqrtKE_spec (aU : UE) (e : UE) (ans : Bool)
    (h : runSqrtKE aU e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtKE at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtKE_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtKE_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **A square root of even degree over one exponential, without poles**: the one node of `e`
that is not an exponential or a logarithm is `√aU`, and `runSqrtKE` decides. -/
def uDecideKE (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtKE aU e
  | _ => none

/-- **`uDecideKE` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKE_spec (e : UE) (ans : Bool) (h : uDecideKE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKE at h
  split at h
  · exact runSqrtKE_spec _ e ans h hC x ρ hx hR hG
  · cases h

end Spec

theorem uDecideKE_ok : UOK uDecideKE :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKE_spec e ans h hC hc x ρ hx hR hG

/-! ### The relation case with the pole-free decider of even degree on the remainders -/

/-- The deciders of a remainder: `uDecideKE` (no pole, even degree: both answers), then
`relDE`. -/
def relDK (e : UE) : Option Bool := (uDecideKE e).orElse fun _ ↦ relDE e

theorem relDK_ok : UOK relDK := uDecideKE_ok.orElse relDE_ok

/-- **The relation case `U = p + q θ`** (`uDecideRelE`) with `relDK` on the remainder, then a
second relation on the remainder. -/
def uDecideRelXE (e : UE) : Option Bool :=
  uDecideRelE (fun e' ↦ (relDK e').orElse fun _ ↦ uDecideRelE relDK e') e

theorem uDecideRelXE_ok : UOK uDecideRelXE :=
  uDecideRelE_ok _ (relDK_ok.orElse (uDecideRelE_ok relDK relDK_ok))

/-- **`uDecideRelXE` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelXE_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelXE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelXE_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
