import RischTragerBronstein.Mixed.KEBranch
import RischTragerBronstein.Mixed.FrontSqrtPolePellL
import RischTragerBronstein.Mixed.UnifiedSqrtEven
import RischTragerBronstein.Mixed.UnifiedSqrtLaurent

/-!
# A square root over an exponential with branch points above `t = 0` and at infinity

`e = e₁ √a`, `a = A(t)` squarefree of odd degree in `t = exp(…)` with `A(0) = 0`, the
denominator of `e₁` a constant times `tᵏ Aˡ`: no pole at a finite `t ≠ 0`. There is one place
above `t = 0` and one at infinity; no logarithm can occur (`logsIn_branch`), and the integral is
elementary iff a Risch equation has a solution (`keDecideBr`).

* `keBrSolve`, `frontSqrtKB`, `frontSqrtKB_sound`;
* `runSqrtKB`, `uDecideKB`, **`uDecideKB_spec`** (the shape of `uDecideS_spec`);
* `lauDataO`, **`lau_coreO`**: the reading of `UnifiedSqrtLaurent` for a radicand `∑ cᵢ Tᵏⁱ`
  whose least exponent `μ` is **odd**: `a = T^(μ−1) a′`, `a′ = ∑ cᵢ T^(kᵢ − μ + 1)` divisible by
  `T`, `√a = √a′ · T^((μ−1)/2)` (`lau_real`, which is stated for every even exponent below the
  `kᵢ`);
* `uDecideLauB`, **`uDecideLauB_spec`**; `uDecideBr` (both), **`uDecideBr_spec`**.

It decides `√(eˣ + e⁻ˣ + x)` and `√(e³ˣ + x eˣ)` (not elementary).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The exponential-level solver without poles at a branch point above `t = 0`: `keDecideBr`. -/
def keBrSolve : SqrtPoleExpSolver := fun K lv m _ A B kt l cq ↦
  match cq with
  | [] => keDecideBr Fc K lv m A B kt l
  | _ :: _ => none

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **The front end for `∫ e₁ √a` without poles, `a` of odd degree in an exponential `t`,
`a(0) = 0`.** -/
def frontSqrtKB (a e1 : EE) : Option Bool :=
  frontSqrtPAnyWith [c0, [1]] (keBrSolve [c0, [1]]) (spE a e1 []) a e1 []

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontSqrtKB` is correct.** -/
theorem frontSqrtKB_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKB c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 []).nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPAnyWith_sound _ hmon hdeg _ a e1 [] b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideBr_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen [c0, [1]] _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen [c0, [1]] _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`√a` is not in the tower** when `frontSqrtKB` answers. -/
lemma frontSqrtKB_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKB c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 :=
  frontSqrtPAnyWith_irr hmon hdeg _ _ a e1 [] b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root with a branch point above `t = 0` over an exponential, without poles**: `e` has the one node
`√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0` checked); the
decision `frontSqrtKB`. -/
def runSqrtKB (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 []) = true then
      frontSqrtKB [0, -1] ae (s.split ae).2
    else none

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtKB` is correct.** -/
theorem runSqrtKB_spec (aU : UE) (e : UE) (ans : Bool)
    (h : runSqrtKB aU e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtKB at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtKB_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtKB_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **A square root with a branch point above `t = 0` over one exponential, without poles**: the one node of `e`
that is not an exponential or a logarithm is `√aU`, and `runSqrtKB` decides. -/
def uDecideKB (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtKB aU e
  | _ => none

/-- **`uDecideKB` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKB_spec (e : UE) (ans : Bool) (h : uDecideKB e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKB at h
  split at h
  · exact runSqrtKB_spec _ e ans h hC x ρ hx hR hG
  · cases h

end Spec

theorem uDecideKB_ok : UOK uDecideKB :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKB_spec e ans h hC hc x ρ hx hR hG

/-! ### The Laurent reading with an odd least exponent -/

/-- The data of the normalization of `√a` in `T = exp b` when the least exponent `μ` of the
radicand is odd: the new radicand `a′ = ∑ cᵢ T^(kᵢ − μ + 1)` and the new expression, `√a`
replaced by `√a′ · T^((μ−1)/2)`. The checks are those of `lauData`. -/
def lauDataO (b z a e : UE) : Option (UE × UE) :=
  (lauT (.exp b) a).bind fun ts ↦
    let m := lauMin ts - 1
    let h := m / 2
    let a' := lauPre z (lauSum (.exp b) m ts)
    let t := UE.mul (.root 2 a') (zpowU (.exp b) h)
    let e' := rsub (.root 2 a) t e
    if decide (m = 2 * h) && ts.all (fun ck ↦ decide (m ≤ ck.2)) &&
        decide (UE.exp b ∈ e.nodes) && decide (UE.root 2 a ∈ e.nodes) &&
        !decide (UE.root 2 a' ∈ e.nodes) &&
        a'.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        e'.nodes.all (fun s ↦ decide (s = .root 2 a' ∨ s ∈ e.nodes)) &&
        e.nodes.all (fun s ↦ decide (s = .root 2 a ∨ s ∈ e'.nodes)) &&
        decide (UE.root 2 a' ∈ e'.nodes) && decide (UE.exp b ∈ e'.nodes) then some (a', e')
    else none

section SpecO

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The normalized expression in the same field**, odd least exponent. -/
theorem lau_coreO (b z a e a' e' : UE) (h : lauDataO b z a e = some (a', e'))
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' e' ∧ Gen Kc x ρ' e' ∧ UE.val x ρ' e' = UE.val x ρ e := by
  unfold lauDataO at h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm2, hmin⟩, hT⟩, hy⟩, hy'⟩, ha'n⟩, he'n⟩, hen⟩, hy'e'⟩, hTe'⟩ := hchk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact lau_real (Kc := Kc) b z a e _ ts _ _ hts hm2 hmin rfl hT hy hy' ha'n he'n hen hy'e' hTe'
    x ρ hR hG

/-- **`uDecideKB` after the normalization** of the one square root of the expression, its
radicand a Laurent polynomial in `exp b` with an odd least exponent. -/
def uDecideLauB (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauDataO b (.cst 0) a e).bind fun p ↦ uDecideKB p.2
  | _ => none

/-- **`uDecideLauB` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauB_spec (b e : UE) (ans : Bool) (h : uDecideLauB b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauB at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_coreO (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideKB_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

/-- **A square root over one exponential `T = exp b`, branch points above `T = 0` and at
infinity, no pole**: the radicand `T N(T)` as it is, or a Laurent polynomial with an odd least
exponent. -/
def uDecideBr (b e : UE) : Option Bool :=
  (uDecideKB e).orElse fun _ ↦ uDecideLauB b e

/-- **`uDecideBr` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideBr_spec (b e : UE) (ans : Bool) (h : uDecideBr b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideBr at h
  rcases h1 : uDecideKB e with _ | b'
  · rw [h1] at h
    exact uDecideLauB_spec b e ans (by simpa using h) hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl : b' = ans := by simpa using h
    exact uDecideKB_spec e b' h1 hC hconst x ρ hx hR hG

end SpecO

/-- The greatest exponent. -/
def lauMax : List (UE × ℤ) → ℤ
  | [] => 0
  | [ck] => ck.2
  | ck :: l => max ck.2 (lauMax l)

/-- The gate of the routes for two branch points (untrusted, it only selects the inputs): the
one node that is not an exponential or a logarithm is `√a`, and the least and the greatest
exponent of `a` in `exp b` are both odd. -/
def brGate (b e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] =>
    match lauT (.exp b) a with
    | some ts => decide (lauMin ts % 2 = 1) && decide (lauMax ts % 2 = 1)
    | none => false
  | _ => false

end Uni
