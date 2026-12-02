import RischTragerBronstein.Mixed.KEEvenW
import RischTragerBronstein.Mixed.UnifiedSqrtEvenK

/-!
# A square root of even degree over an exponential, without poles: a function with different
orders above `t = 0`

The front end of `UnifiedSqrtEvenK` with `keDecideEvW` as the solver: for the inputs where
`keDecideEvenG` gives no answer in degree at least 4 (`A(0)` is a square of the tower and the
Manin certificate at `0` does not exist), a function `W₀ = p₁ + q₁ θ` with
`p₁² − A q₁² = κ t^j` is proposed (the Pell unit of the reversed polynomial) and checked; with a
Pell unit of `A` the group of the functions supported above `t = 0` and infinity has rank 3 and
the decision is the parametric Risch equation with the two columns
(`exp(x)/sqrt(exp(4*x)+(2+x)*exp(2*x)+1)`). The solver is `keDecideEvW` alone, so that the tool
runs it after `uDecideKEK` without repeating the work of `keDecideEvenG`.

* `keEvenSolveW`, `frontSqrtKEW`, `frontSqrtKEW_sound`;
* `runSqrtKEW`, `uDecideKEW`, **`uDecideKEW_spec`** (the shape of `uDecideS_spec`);
* `uDecideRelXEW`, **`uDecideRelXEW_spec`**: the relation case with `uDecideKEK`, then
  `uDecideKEW`, first on the remainders;
* `uDecideSPAW` (`uDecideSPAK`, then `uDecideKEW`), **`uDecideSPAW_spec`**; `uDecideLauFW`,
  **`uDecideLauFW_spec`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The exponential-level solver without poles, even degree: `keDecideEvW` (a function with
different orders above `t = 0`). -/
def keEvenSolveW : SqrtPoleExpSolver := fun K lv m _ A B kt l cq ↦
  match cq with
  | [] => keDecideEvW Fc K lv m A B kt l
  | _ :: _ => none

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **The front end for `∫ e₁ √a` without poles, `a` of even degree in an exponential.** -/
def frontSqrtKEW (a e1 : EE) : Option Bool :=
  frontSqrtPEvenWith [c0, [1]] (keEvenSolveW [c0, [1]]) (spE a e1 []) a e1 []

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontSqrtKEW` is correct.** -/
theorem frontSqrtKEW_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKEW c0 a e1 = some b)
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
    have key := T.keDecideEvW_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen [c0, [1]] _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen [c0, [1]] _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`√a` is not in the tower** when `frontSqrtKEW` answers. -/
lemma frontSqrtKEW_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKEW c0 a e1 = some b)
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
decision `frontSqrtKEW`. -/
def runSqrtKEW (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 []) = true then
      frontSqrtKEW [0, -1] ae (s.split ae).2
    else none

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtKEW` is correct.** -/
theorem runSqrtKEW_spec (aU : UE) (e : UE) (ans : Bool)
    (h : runSqrtKEW aU e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtKEW at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtKEW_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtKEW_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **A square root of even degree over one exponential, without poles**: the one node of `e`
that is not an exponential or a logarithm is `√aU`, and `runSqrtKEW` decides. -/
def uDecideKEW (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtKEW aU e
  | _ => none

/-- **`uDecideKEW` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKEW_spec (e : UE) (ans : Bool) (h : uDecideKEW e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKEW at h
  split at h
  · exact runSqrtKEW_spec _ e ans h hC x ρ hx hR hG
  · cases h

end Spec

theorem uDecideKEW_ok : UOK uDecideKEW :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKEW_spec e ans h hC hc x ρ hx hR hG

/-! ### The relation case with the pole-free decider of even degree on the remainders -/

/-- The deciders of a remainder: `uDecideKEK`, `uDecideKEW`, then `relDE`. -/
def relDKW (e : UE) : Option Bool :=
  ((uDecideKEK e).orElse fun _ ↦ uDecideKEW e).orElse fun _ ↦ relDE e

theorem relDKW_ok : UOK relDKW := (uDecideKEK_ok.orElse uDecideKEW_ok).orElse relDE_ok

/-- **The relation case `U = p + q θ`** (`uDecideRelE`) with `relDKW` on the remainder, then a
second relation on the remainder. -/
def uDecideRelXEW (e : UE) : Option Bool :=
  uDecideRelE (fun e' ↦ (relDKW e').orElse fun _ ↦ uDecideRelE relDKW e') e

theorem uDecideRelXEW_ok : UOK uDecideRelXEW :=
  uDecideRelE_ok _ (relDKW_ok.orElse (uDecideRelE_ok relDKW relDKW_ok))

/-- **`uDecideRelXEW` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelXEW_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelXEW e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelXEW_ok e ans h Kc E hC hconst x ρ hx hR hG

/-! ### After the Laurent normalization -/

section Lau

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The chain of `uDecideSPAK` with `uDecideKEW` at the end.** -/
def uDecideSPAW (e : UE) : Option Bool :=
  (uDecideSPAK e).orElse fun _ ↦ uDecideKEW e

/-- **`uDecideSPAW` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPAW_spec (e : UE) (ans : Bool) (h : uDecideSPAW e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideSPAW at h
  rcases h1 : uDecideSPAK e with _ | b
  · rw [h1] at h
    exact uDecideKEW_spec e ans (by simpa using h) hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl : b = ans := by simpa using h
    exact uDecideSPAK_spec e b h1 hC hconst x ρ hx hR hG

/-- **`uDecideSPAW` after the normalization** of the one square root of the expression, its
radicand a Laurent polynomial in `exp b` (`lauData`). -/
def uDecideLauFW (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b (.cst 0) a e).bind fun p ↦ uDecideSPAW p.2
  | _ => none

/-- **`uDecideLauFW` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauFW_spec (b e : UE) (ans : Bool) (h : uDecideLauFW b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauFW at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideSPAW_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

end Lau

end Uni
