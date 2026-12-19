import RischTragerBronstein.Mixed.UnifiedConicPt

/-!
# The readings of `uDecideMobG` and `uDecideConPG` as expressions (a176)

`uDecideMobG D k a₀ e` (`UnifiedMobRad.lean`: the radical `w = root(k, (αx + β)/(γx + δ))` as the
variable) and `uDecideConPG D a₀ e` (`UnifiedConicPt.lean`: a square root of a quadratic read on a
line through a rational point of its conic) apply a decision function `D` to an expression they
build. Here the expressions themselves:

* `mobRead k a₀ e`, with `uDecideMobG_eq : uDecideMobG D k a₀ e = (mobRead k a₀ e).bind D` and
  `mobRead_ok`: a decision of the reading by a correct `D` is a decision of `e`;
* `conReads a₀ e`: the readings of the conic of `root(2, a₀)` (the point at infinity when the
  leading coefficient is a square, then the points of `conPts`), with `conReads_ok`: a decision
  of any of them by a correct `D` is a decision of `e` (`cSigRun_spec`, `inf_alg`, `pt_alg`);
* `mobCon_ok`: the two in a row — `e₁ = mobRead k a₀ e`, `e₂ ∈ conReads a₁ e₁`, a decision of
  `e₂` by a correct `D` is a decision of `e`.

So a caller can form the reading once, hand it to any decider (the tool's whole chain) and keep
its report: three square roots of linear polynomials under exponentials
(`√(2x + 4) e^{√x} e^{√(2x + 3)}`, survey161 `g082`) become one square root of a quartic in the
parameter of the conic, a radical curve of genus 1 under a tower of exponentials, which the total
integrator `integrateKum` decides.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-- **The reading with `w = root(k, a₀)` as the variable**, `a₀ = (αx + β)/(γx + δ)`: the
expression `uDecideMobG` hands to its decision function. -/
def mobRead (k : ℕ) (a₀ e : UE) : Option UE :=
  match mobCoef a₀ with
  | some (α, β, γ, δ) =>
    if α * δ - β * γ ≠ 0 ∧ mobOK k a₀ (mobX α β γ δ k) e.nodes = true then
      some (.mul (mobF α β γ δ k) (mobSig k a₀ (mobX α β γ δ k) e))
    else none
  | none => none

/-- `uDecideMobG` is its decision function on `mobRead`. -/
lemma uDecideMobG_eq (D : UE → Option Bool) (k : ℕ) (a₀ e : UE) :
    uDecideMobG D k a₀ e = (mobRead k a₀ e).bind D := by
  unfold uDecideMobG mobRead
  rcases mobCoef a₀ with _ | ⟨α, β, γ, δ⟩
  · rfl
  · dsimp only
    split_ifs <;> rfl

/-- **A decision of `mobRead k a₀ e` by a correct decision function is a decision of `e`.** -/
theorem mobRead_ok (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (a₀ e e₁ : UE) (he₁ : mobRead k a₀ e = some e₁) (ans : Bool) (h : D e₁ = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have h' : uDecideMobG D k a₀ e = some ans := by
    rw [uDecideMobG_eq, he₁]
    exact h
  exact uDecideMobG_spec D hD k a₀ e ans h' hC hconst x ρ hx hR hG

/-- The reading with `X`, `Y`, `F`, when the checks of `conPTry` pass. -/
def conPRead (a₀ e X Y F : UE) : Option UE :=
  if conOK a₀ X Y e.nodes = true then some (.mul F (cSig a₀ X Y e)) else none

/-- The reading at the point at infinity, `c₂ = s²`. -/
def conReadInf (a₀ e : UE) (c₀ c₁ c₂ : ℚ) : Option UE :=
  match qSqrt? c₂ with
  | some s =>
    if s * s = c₂ ∧ s ≠ 0 then conPRead a₀ e (infX s c₁ c₀) (infY s c₁ c₀) (infF s c₁ c₀)
    else none
  | none => none

/-- The reading at a finite point, checked. -/
def conReadPt (a₀ e : UE) (c₀ c₁ c₂ : ℚ) (pt : ℚ × ℚ) : Option UE :=
  if pt.2 * pt.2 = c₂ * pt.1 * pt.1 + c₁ * pt.1 + c₀ then
    conPRead a₀ e (ptX c₂ (2 * c₂ * pt.1 + c₁) pt.1 pt.2)
      (ptY c₂ (2 * c₂ * pt.1 + c₁) pt.2) (ptF c₂ (2 * c₂ * pt.1 + c₁) pt.2)
  else none

/-- **The readings of the conic of `root(2, a₀)`**, `a₀ = c₂ x² + c₁ x + c₀` with `c₂ ≠ 0` and a
nonzero discriminant: the point at infinity when `c₂` is a square, then the points of `conPts`
(the expressions `uDecideConPG` hands to its decision function, in its order). -/
def conReads (a₀ e : UE) : List UE :=
  match radPoly? a₀ with
  | some [c₀, c₁, c₂] =>
    if c₂ ≠ 0 ∧ c₁ * c₁ - 4 * c₂ * c₀ ≠ 0 then
      (conReadInf a₀ e c₀ c₁ c₂).toList ++
        (conPts [c₀, c₁, c₂]).filterMap (conReadPt a₀ e c₀ c₁ c₂)
    else []
  | _ => []

set_option maxHeartbeats 1600000 in
-- the two parametrisations, as in `uDecideConPG_spec`
/-- **A decision of a reading of `conReads a₀ e` by a correct decision function is a decision
of `e`.** -/
theorem conReads_ok (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (a₀ e e' : UE) (he' : e' ∈ conReads a₀ e) (ans : Bool) (h : D e' = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold conReads at he'
  split at he'
  swap
  · cases he'
  rename_i c₀ c₁ c₂ heq
  split_ifs at he' with hcd
  swap
  · cases he'
  obtain ⟨hc₂, hdisc⟩ := hcd
  have hy : ∀ hroot : UE.root 2 a₀ ∈ e.nodes, ρ (.root 2 a₀) ^ 2 =
      (c₂ : E) * x ^ 2 + (c₁ : E) * x + (c₀ : E) := fun hroot ↦ by
    have h1 := hR.1 2 a₀ hroot
    rw [radPoly?_val x ρ (fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq) a₀ _ heq] at h1
    rw [h1]
    simp only [P, CPoly.toPoly]
    simp
    ring
  have hroot_of : ∀ X Y : UE, conOK a₀ X Y e.nodes = true → UE.root 2 a₀ ∈ e.nodes :=
    fun X Y hok ↦ by
      simp only [conOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1
  rcases List.mem_append.mp he' with hinf | hfin
  · -- the point at infinity
    have hi : conReadInf a₀ e c₀ c₁ c₂ = some e' := by
      simpa [Option.mem_toList] using hinf
    unfold conReadInf at hi
    split at hi
    · rename_i s _
      split_ifs at hi with hs
      obtain ⟨hss, hs0⟩ := hs
      unfold conPRead at hi
      split_ifs at hi with hok
      obtain rfl := Option.some.inj hi
      have hroot := hroot_of _ _ hok
      have hy' : ρ (.root 2 a₀) ^ 2 = ((s * s : ℚ) : E) * x ^ 2 + (c₁ : E) * x + (c₀ : E) := by
        rw [hss]; exact hy hroot
      have hd' : c₁ * c₁ - 4 * (s * s) * c₀ ≠ 0 := by rw [hss]; exact hdisc
      obtain ⟨hXv, hYv, hc0, hcw⟩ := inf_alg s c₁ c₀ hs0 hd' x (ρ (.root 2 a₀)) hx hy'
      exact cSigRun_spec D hD a₀ _ _ _ e ans h ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (infX_nodes _ _ _)
        (infY_nodes _ _ _) (infF_nodes _ _ _) hok hC hconst x ρ hR hG _ hXv hYv hc0 hcw
    · cases hi
  · -- a finite point
    obtain ⟨pt, -, hpt⟩ := List.mem_filterMap.mp hfin
    unfold conReadPt at hpt
    split_ifs at hpt with hpq
    unfold conPRead at hpt
    split_ifs at hpt with hok
    obtain rfl := Option.some.inj hpt
    have hroot := hroot_of _ _ hok
    obtain ⟨hXv, hYv, hc0, hcw⟩ := pt_alg c₂ c₁ c₀ pt.1 pt.2 hc₂ hdisc hpq x
      (ρ (.root 2 a₀)) hx (hy hroot)
    exact cSigRun_spec D hD a₀ _ _ _ e ans h ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (ptX_nodes _ _ _ _)
      (ptY_nodes _ _ _) (ptF_nodes _ _ _) hok hC hconst x ρ hR hG _ hXv hYv hc0 hcw

/-- **A Möbius radical as the variable, then a conic on a line**: a decision of
`e₂ ∈ conReads a₁ e₁`, `e₁ = mobRead k a₀ e`, by a correct decision function is a decision of
`e`. -/
theorem mobCon_ok (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (a₀ a₁ e e₁ e₂ : UE) (he₁ : mobRead k a₀ e = some e₁) (he₂ : e₂ ∈ conReads a₁ e₁)
    (ans : Bool) (h : D e₂ = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  -- the decision function that answers on `e₁` only
  have hD₁ : UOK (fun q : UE ↦ if q = e₁ then some ans else none) := by
    intro q b hq K' F' _ _ _ _ _ _ _ _ hC' hconst' x' ρ' hx' hR' hG'
    dsimp only at hq
    by_cases hqe : q = e₁
    · rw [if_pos hqe] at hq
      obtain rfl := Option.some.inj hq
      subst hqe
      exact conReads_ok D hD a₁ q e₂ he₂ ans h hC' hconst' x' ρ' hx' hR' hG'
    · rw [if_neg hqe] at hq
      cases hq
  exact mobRead_ok _ hD₁ k a₀ e e₁ he₁ ans (if_pos rfl) hC hconst x ρ hx hR hG

/-- **The readings in two steps**: `w = root(k, a₀)` as the variable, then every conic of a
square root of a quadratic of the reading, in the order of its nodes. -/
def mobConReads (k : ℕ) (a₀ : UE) (e : UE) : List UE :=
  match mobRead k a₀ e with
  | some e₁ =>
    e₁.nodes.eraseDups.flatMap fun nd ↦
      match nd with
      | .root 2 a₁ => conReads a₁ e₁
      | _ => []
  | none => []

/-- **Every reading of `mobConReads` is a correct reading.** -/
theorem mobConReads_ok (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (a₀ e e₂ : UE) (he₂ : e₂ ∈ mobConReads k a₀ e)
    (ans : Bool) (h : D e₂ = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold mobConReads at he₂
  split at he₂
  · rename_i e₁ he₁
    obtain ⟨nd, -, hnd⟩ := List.mem_flatMap.mp he₂
    split at hnd
    · rename_i a₁
      exact mobCon_ok D hD k a₀ a₁ e e₁ e₂ he₁ hnd ans h hC hconst x ρ hx hR hG
    · cases hnd
  · cases he₂

end Uni
