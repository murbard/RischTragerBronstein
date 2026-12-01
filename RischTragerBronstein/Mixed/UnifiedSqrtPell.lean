import RischTragerBronstein.Mixed.KEPell
import RischTragerBronstein.Mixed.UnifiedSqrtPolePellD
import RischTragerBronstein.Mixed.UnifiedRelProp

/-!
# A square root of odd degree over an exponential, without poles: the Manin certificate at `0`

`e = e₁ √a`, `a = A(t)` squarefree of odd degree in `t = exp(…)`, `A(0) ≠ 0`, the denominator of
`e₁` a constant times `tᵏ Aˡ`: the integrand has no pole at a finite `t ≠ 0`. The class
`P₊ − P₋` of the points above `t = 0` is proved of infinite order by the Manin certificate with
`diff` steps at the one point `0` (`kePellChk`); then the integral is elementary iff the Risch
equation `y′ + ½ (A′/A) y = e₁` has a solution in the tower (`keDecidePell_correct`).

* `kePellSolve`, `frontSqrtKP`, `frontSqrtKP_sound`: the front end (`frontSqrtPEWith` with no
  pole);
* `runSqrtKP`, `uDecideKP`, **`uDecideKP_spec`** (the shape of `uDecideS_spec`);
* `uDecideRelK`, **`uDecideRelK_spec`**: the relation case (`relProp`, `relRun`) with
  `uDecideKP`, then `uDecideS` and `uDecideTw`, on the remainder.

It decides `1/√(e⁵ˣ − e³ˣ + x²)` (not elementary), the derivatives `(B θ)′` (elementary), and
with `uDecideRelK` the quintic relation case `√(e⁵ˣ − e³ˣ + x²)/(x (e²ˣ − 1))` (not elementary).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

section Solve

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The exponential-level solver without poles: `keDecidePell` when there is no pole. -/
def kePellSolve : SqrtPoleExpSolver := fun K lv m _ A B kt l cq ↦
  match cq with
  | [] => keDecidePell Fc K lv m A B kt l
  | _ :: _ => none

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The denominator `tᵏ Aˡ` of the pole front end without poles. -/
lemma evP_kxDen_nil (T : MTower Fc ks Cc L) (m : ℕ) (h : T.Tr m) (A : GPoly (LC m))
    (kt l : ℕ) : T.evP m (kxDen Fc ks m A kt l []) = T.ts m ^ kt * T.evP m A ^ l := by
  have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m h) q) := fun q ↦
    (T.aeval_toPoly (T.MP m h) (T.sem_MP m h) q).symm
  rw [kxDen, haev, GPoly.toPoly_mul, GPoly.toPoly_mul, map_mul, map_mul, ← haev, ← haev, ← haev,
    T.evP_monoG m h, T.evP_powG m h, show prodLinG Fc ks m [] = [(MO Fc ks m).one] from rfl,
    evP_single Fc T m, T.ev_one_code m h, mul_one]

end Solve

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **The front end for `∫ e₁ √a` without poles, by the Manin certificate at `t = 0`.** -/
def frontSqrtKP (a e1 : EE) : Option Bool :=
  frontSqrtPEWith [c0, [1]] (kePellSolve [c0, [1]]) (spE a e1 []) a e1 [] [] 0 (fun _ ↦ 2)

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontSqrtKP` is correct.** -/
theorem frontSqrtKP_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKP c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 []).nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEWith_sound _ hmon hdeg _ a e1 [] _ _ _ b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp hcop θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecidePell_correct hmon hdeg m hn hc hk A hsq hp hcop θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen [c0, [1]] _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen [c0, [1]] _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`√a` is not in the tower** when `frontSqrtKP` answers. -/
lemma frontSqrtKP_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKP c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  unfold frontSqrtKP at hb
  exact frontSqrtPEWith_irr hmon hdeg _ _ a e1 [] _ _ _ b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root over an exponential without poles, by the Manin certificate at `t = 0`**:
`e` has the one node `√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0`
checked); the decision `frontSqrtKP`. -/
def runSqrtKP (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 []) = true then
      frontSqrtKP [0, -1] ae (s.split ae).2
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtKP` is correct.** -/
theorem runSqrtKP_spec (aU : UE) (e : UE) (ans : Bool)
    (h : runSqrtKP aU e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtKP at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtKP_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtKP_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **A square root of odd degree over one exponential, without poles**: the one node of `e`
that is not an exponential or a logarithm is `√aU`, and `runSqrtKP` decides. -/
def uDecideKP (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtKP aU e
  | _ => none

/-- **`uDecideKP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKP_spec (e : UE) (ans : Bool) (h : uDecideKP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKP at h
  split at h
  · exact runSqrtKP_spec _ e ans h hC x ρ hx hR hG
  · cases h

/-! ### The relation case with the pole-free decider on the remainder -/

open REL

/-- **The relation case** (`uDecideRel`) with `uDecideKP` first on the remainder: the proposal
of `relProp`, checked; *elementary* when the remainder is `0`, else the decision of `uDecideKP`,
`uDecideS` (search `srch`) or `uDecideTw` on the remainder. -/
def uDecideRelK (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  (RelP.relProp e).bind fun p ↦
    (relE p.1 e).orElse fun _ ↦
      relRun (fun e' ↦ (uDecideKP e').orElse fun _ ↦
        (uDecideS (srch e') e').orElse fun _ ↦ uDecideTw e') p.1 p.2 e

/-- **`uDecideRelK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelK_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideRelK srch e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRelK at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h1 : relE p.1 e with
  | some b =>
    rw [h1] at h
    cases h
    exact relE_spec p.1 e ans h1 x ρ hx hR
  | none =>
    rw [h1] at h
    simp only [Option.orElse_none] at h
    refine relRun_spec (Kc := Kc) _ p.1 p.2 e ans h x ρ hx hR hG fun h' hR' hG' ↦ ?_
    cases h0 : uDecideKP p.2 with
    | some b =>
      rw [h0] at h'
      cases h'
      exact uDecideKP_spec _ ans h0 hC hconst x ρ hx hR' hG'
    | none =>
      rw [h0] at h'
      simp only [Option.orElse_none] at h'
      cases h2 : uDecideS (srch p.2) p.2 with
      | some b =>
        rw [h2] at h'
        cases h'
        exact uDecideS_spec _ _ ans h2 hC hconst x ρ hx hR' hG'
      | none =>
        rw [h2] at h'
        simp only [Option.orElse_none] at h'
        exact uDecideTw_spec _ ans h' hC hconst x ρ hx hR' hG'

end Uni
