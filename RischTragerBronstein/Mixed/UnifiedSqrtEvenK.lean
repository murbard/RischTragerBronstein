import RischTragerBronstein.Mixed.KEEvenG
import RischTragerBronstein.Mixed.UnifiedSqrtEven
import RischTragerBronstein.Mixed.UnifiedSqrtLaurent

/-!
# A square root of even degree over an exponential, without poles: constants times squares

`UnifiedSqrtEven` with `keDecideEvenG` in place of `keDecideEven`: in degree at least 4 the
orders above `t = 0` are equal by the certificate or because `A(0)` is not a square, and the
Pell units are excluded (the certificate of the reversed polynomial, or a leading coefficient
that is not a square) or of rank one over a unit found by the continued fraction of `√A`
(`1/√((e²ˣ + eˣ + 1)² + x)`); and on a conic
`θ² = a t² + b t + c` the leading and the constant coefficient may be a rational constant times
a square of the tower (`1/√(2 e²ˣ − 2 eˣ + x²)`: `a = 2`). The functions answer wherever those of
`UnifiedSqrtEven` do, with the same answer.

* `keEvenSolveK`, `frontSqrtKEK`, `frontSqrtKEK_sound`;
* `runSqrtKEK`, `uDecideKEK`, **`uDecideKEK_spec`** (the shape of `uDecideS_spec`);
* `uDecideRelXEK`, **`uDecideRelXEK_spec`**: the relation case with `uDecideKEK` first on the
  remainders;
* `uDecideSPAK`, **`uDecideSPAK_spec`**: the chain of `uDecideSPA` ending with `uDecideKEK`;
  `uDecideLauFK`, **`uDecideLauFK_spec`**: the same after the Laurent normalization
  (`lau_core`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The exponential-level solver without poles, any degree: `keDecideEvenG` (the conic
`keConicK`; in degree at least 4 equal orders above `t = 0`, then a Pell unit or none). -/
def keEvenSolveK : SqrtPoleExpSolver := fun K lv m _ A B kt l cq ↦
  match cq with
  | [] => keDecideEvenG Fc K lv m A B kt l
  | _ :: _ => none

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **The front end for `∫ e₁ √a` without poles, `a` of even degree in an exponential.** -/
def frontSqrtKEK (a e1 : EE) : Option Bool :=
  frontSqrtPEvenWith [c0, [1]] (keEvenSolveK [c0, [1]]) (spE a e1 []) a e1 []

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontSqrtKEK` is correct.** -/
theorem frontSqrtKEK_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKEK c0 a e1 = some b)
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
    have key := T.keDecideEvenG_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen [c0, [1]] _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen [c0, [1]] _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`√a` is not in the tower** when `frontSqrtKEK` answers. -/
lemma frontSqrtKEK_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKEK c0 a e1 = some b)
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
decision `frontSqrtKEK`. -/
def runSqrtKEK (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 []) = true then
      frontSqrtKEK [0, -1] ae (s.split ae).2
    else none

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtKEK` is correct.** -/
theorem runSqrtKEK_spec (aU : UE) (e : UE) (ans : Bool)
    (h : runSqrtKEK aU e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtKEK at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtKEK_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtKEK_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **A square root of even degree over one exponential, without poles**: the one node of `e`
that is not an exponential or a logarithm is `√aU`, and `runSqrtKEK` decides. -/
def uDecideKEK (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtKEK aU e
  | _ => none

/-- **`uDecideKEK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKEK_spec (e : UE) (ans : Bool) (h : uDecideKEK e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKEK at h
  split at h
  · exact runSqrtKEK_spec _ e ans h hC x ρ hx hR hG
  · cases h

end Spec

theorem uDecideKEK_ok : UOK uDecideKEK :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKEK_spec e ans h hC hc x ρ hx hR hG

/-! ### The relation case with the pole-free decider of even degree on the remainders -/

/-- The deciders of a remainder: `uDecideKEK` (no pole, even degree: both answers), then
`relDE`. -/
def relDKK (e : UE) : Option Bool := (uDecideKEK e).orElse fun _ ↦ relDE e

theorem relDKK_ok : UOK relDKK := uDecideKEK_ok.orElse relDE_ok

/-- **The relation case `U = p + q θ`** (`uDecideRelE`) with `relDKK` on the remainder, then a
second relation on the remainder. -/
def uDecideRelXEK (e : UE) : Option Bool :=
  uDecideRelE (fun e' ↦ (relDKK e').orElse fun _ ↦ uDecideRelE relDKK e') e

theorem uDecideRelXEK_ok : UOK uDecideRelXEK :=
  uDecideRelE_ok _ (relDKK_ok.orElse (uDecideRelE_ok relDKK relDKK_ok))

/-- **`uDecideRelXEK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelXEK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelXEK e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelXEK_ok e ans h Kc E hC hconst x ρ hx hR hG

/-! ### After the Laurent normalization -/

section Lau

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The chain of `uDecideSPA` with `uDecideKEK` at the end** (in place of `uDecideKE`, which
it extends): the certificate of a combination of the poles, the certificate with `diff` steps,
the even degree, the pole-free case in odd degree, the pole-free case in even degree. -/
def uDecideSPAK (e : UE) : Option Bool :=
  ((((uDecideSPPL e).orElse fun _ ↦ uDecideSPPD e).orElse fun _ ↦ uDecideSPPE e).orElse fun _ ↦
    uDecideKP e).orElse fun _ ↦ uDecideKEK e

/-- **`uDecideSPAK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPAK_spec (e : UE) (ans : Bool) (h : uDecideSPAK e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideSPAK at h
  rcases h1 : uDecideSPPL e with _ | b
  · rw [h1] at h
    rcases h2 : uDecideSPPD e with _ | b
    · rw [h2] at h
      rcases h3 : uDecideSPPE e with _ | b
      · rw [h3] at h
        rcases h4 : uDecideKP e with _ | b
        · rw [h4] at h
          exact uDecideKEK_spec e ans (by simpa using h) hC hconst x ρ hx hR hG
        · rw [h4] at h
          obtain rfl : b = ans := by simpa using h
          exact uDecideKP_spec e b h4 hC hconst x ρ hx hR hG
      · rw [h3] at h
        obtain rfl : b = ans := by simpa using h
        exact uDecideSPPE_spec e b h3 hC hconst x ρ hx hR hG
    · rw [h2] at h
      obtain rfl : b = ans := by simpa using h
      exact uDecideSPPD_spec e b h2 hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl : b = ans := by simpa using h
    exact uDecideSPPL_spec e b h1 hC hconst x ρ hx hR hG

/-- **`uDecideSPAK` after the normalization** of the one square root of the expression, its
radicand a Laurent polynomial in `exp b` (`lauData`). -/
def uDecideLauFK (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b (.cst 0) a e).bind fun p ↦ uDecideSPAK p.2
  | _ => none

/-- **`uDecideLauFK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauFK_spec (b e : UE) (ans : Bool) (h : uDecideLauFK b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauFK at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideSPAK_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

end Lau

end Uni
