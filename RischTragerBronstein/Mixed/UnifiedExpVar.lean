import RischTragerBronstein.Mixed.UnifiedConstCurve

/-!
# `v = exp x` as the variable when `x` occurs outside `exp x`

`uDecideE0G` reads `e = g(exp x)` as `g(v)/v` in the field of `g`, where `x = log v` is a
logarithm over it (`subG_spec`). When `x` occurs outside `exp x` the reading `sigE e` has the node
`log v` (with value `x`): its field is then the whole field, and only the derivation changes
(`(1/v) d/dx`, under which `v′ = 1`). So any decider `D` in the shape of `uDecideS_spec` decides
`e` from `D (expSubE e)` (**`uDecideXE_spec`**).

Use: `∛(x² + 1) eˣ` is `∛(log² v + 1)` in `v`, a root over one logarithm whose component has no
pole (decided in 30 ms), where the tower `x, ∛(x² + 1), eˣ` asks for a Risch equation on the curve
`y³ = x² + 1` (8 s).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **`e` in the variable `v = exp x`, with `x = log v` a node of the reading**, decided by `D`. -/
def uDecideXE (D : UE → Option Bool) (e : UE) : Option Bool :=
  if decide (tauE (sigE e) = e) && decide (UE.exp .x ∈ e.nodes) &&
      decide (UE.log .x ∈ (sigE e).nodes) && rootsPos (sigE e) then
    D (expSubE e)
  else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the clauses of `Realizes` for the rescaled derivation
/-- **`uDecideXE` is correct**, for every decider correct in the shape of `uDecideS_spec`. -/
theorem uDecideXE_spec (D : UE → Option Bool)
    (hD : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : uDecideXE D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideXE at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hts, hexp⟩, hlx⟩, hroots⟩ := hchk
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  obtain ⟨hv', hv0⟩ := hRe .x hexp
  have hv1 : (ρ (.exp .x))′ = ρ (.exp .x) := by
    rw [hv']
    show x′ * ρ (.exp .x) = ρ (.exp .x)
    rw [hx, one_mul]
  have hc0 : (ρ (.exp .x))⁻¹ ≠ 0 := inv_ne_zero hv0
  have hd : ∀ z : E, (rescale dE (ρ (.exp .x))⁻¹).deriv z = (ρ (.exp .x))⁻¹ * z′ := fun z ↦ rfl
  have hB := valE_tau x ρ
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) (fun a ↦ by
      change (ρ (.exp .x))⁻¹ * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE (ρ (.exp .x))⁻¹).deriv z = 0 →
      z ∈ Set.range (algebraMap Kc E) := fun z hz ↦ by
    rw [hd] at hz
    exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hu : (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) = 1 := by
    rw [hd, hv1, inv_mul_cancel₀ hv0]
  have hmem : ∀ n, n ∈ (sigE e).nodes → n ≠ .log .x → tauE n ∈ e.nodes := fun n hn hne ↦ by
    rcases tauE_nodes _ n hn with rfl | h'
    · exact absurd rfl hne
    · rwa [hts] at h'
  -- the nodes of the reading realize it for the rescaled derivation
  have hR' : @Realizes E _ _ (rescale dE (ρ (.exp .x))⁻¹) (ρ (.exp .x))
      (fun n ↦ UE.val x ρ (tauE n)) (sigE e) := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · have := hRr k (tauE a) (hmem _ hn (by intro h0; cases h0))
      show ρ (.root k (tauE a)) ^ k = _
      rw [hB a]
      exact this
    · have := hRe (tauE a) (hmem _ hn (by intro h0; cases h0))
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp (tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) * ρ (.exp (tauE a)) ∧
        ρ (.exp (tauE a)) ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · by_cases ha : a = .x
      · subst ha
        -- the node `log v`, of value `x`
        show (rescale dE (ρ (.exp .x))⁻¹).deriv (UE.val x ρ (tauE (.log .x))) =
            (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) / ρ (.exp .x) ∧ ρ (.exp .x) ≠ 0
        have e2 : tauE (.log .x) = .x := by simp [tauE]
        rw [e2, hu, hd]
        refine ⟨?_, hv0⟩
        show (ρ (.exp .x))⁻¹ * x′ = 1 / ρ (.exp .x)
        rw [hx, mul_one, one_div]
      · have e2 : tauE (.log a) = .log (tauE a) := by simp [tauE, ha]
        have h' := hmem _ hn (by intro h0; injection h0 with h1; exact ha h1)
        rw [e2] at h'
        have := hRl (tauE a) h'
        show (rescale dE (ρ (.exp .x))⁻¹).deriv (UE.val x ρ (tauE (.log a))) =
            (rescale dE (ρ (.exp .x))⁻¹).deriv
              (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) /
            UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ∧
          UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ≠ 0
        rw [e2, hB a, hd, hd]
        show (ρ (.exp .x))⁻¹ * (ρ (.log (tauE a)))′ =
            (ρ (.exp .x))⁻¹ * (UE.val x ρ (tauE a))′ / UE.val x ρ (tauE a) ∧
          UE.val x ρ (tauE a) ≠ 0
        exact ⟨by rw [this.1]; ring, this.2⟩
    · have := hRa (tauE a) (hmem _ hn (by intro h0; cases h0))
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.atan (tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) /
          (1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ^ 2) ∧
        1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ^ 2 ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have e2 : tauE (.log (.cst c)) = .log (.cst c) := by simp [tauE]
      have h' := hmem _ hn (by intro h0; injection h0 with h1; cases h1)
      rw [e2] at h'
      have := hRt c h' hc P hP
      show P.eval₂ (algebraMap ℚ E) (UE.val x ρ (tauE (.log (.cst c)))) ≠ 0
      rw [e2]
      exact this
  have hnodes0 : (expSubE e).nodes = (sigE e).nodes := by simp [expSubE, nodes]
  have hR0 : @Realizes E _ _ (rescale dE (ρ (.exp .x))⁻¹) (ρ (.exp .x))
      (fun n ↦ UE.val x ρ (tauE n)) (expSubE e) :=
    @realizes_mono E _ (rescale dE (ρ (.exp .x))⁻¹) _ _ _ _ _
      (fun n hn ↦ by rw [← hnodes0]; exact hn) hR'
  -- the field is generated by `v` and the nodes of the reading (`x` is the node `log v`)
  have hG0 : Gen Kc (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (expSubE e) := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · refine subset_adjoin Kc _ (Or.inr ⟨.log .x, by rw [hnodes0]; exact hlx, ?_⟩)
      simp [tauE, UE.val]
    · have hn' : n ∈ (tauE (sigE e)).nodes := by rw [hts]; exact hn
      rcases nodesE_tau x ρ _ n hn' with rfl | ⟨n', hn'', e'⟩
      · exact subset_adjoin Kc _ (Or.inl rfl)
      · rw [← hnodes0] at hn''
        exact subset_adjoin Kc _ (Or.inr ⟨n', hn'', e'⟩)
  have key := @hD (expSubE e) ans h Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) hDA _ _ hC hconst'
    (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) hu hR0 hG0
  have hval : UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (expSubE e) =
      (ρ (.exp .x))⁻¹ * UE.val x ρ e := by
    show (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) .x)⁻¹ *
      UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (sigE e) = _
    rw [hB (sigE e), hts]
    rfl
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE (ρ (.exp .x))⁻¹ _ hc0

/-- **`uDecideXE` with `uDecideS`** and a search for the reading. -/
def uDecideXES (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option Bool :=
  uDecideXE (fun e₀ ↦ uDecideS (search e₀) e₀) e

/-- **`uDecideXES` is correct**, for every search (the shape of `uDecideS_spec`). -/
theorem uDecideXES_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (e : UE) (ans : Bool) (h : uDecideXES search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideXE_spec _
    (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideS_spec (search e₀) e₀ ans' h' hC' hc' x' ρ' hx' hR' hG')
    e ans h hC hconst x ρ hx hR hG

end Uni
