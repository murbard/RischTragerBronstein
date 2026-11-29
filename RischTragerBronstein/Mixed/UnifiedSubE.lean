import RischTragerBronstein.Mixed.UnifiedSub

/-!
# The change of variable `v = exp x`, decided in the field of the expression

The mirror of `UnifiedSubst` / `UnifiedSub`: an expression `e` in `exp x` and nodes over it,
without `x` outside `exp x`, is read in the variable `v = exp x` (`sigE`), the integrand
multiplied by `dx/dv = 1/v`. Its field `N = C(v, nodes)` is closed under `(1/v) d/dx`, and the
whole field is `N(x)` with `x` a logarithm of `v`: an elementary extension (`sub_spec`). So
`uDecideS` on `σ(e)/v` decides `e` (`uDecideE0_spec`): `eˣ/√(e^{2x} + 1)` is `1/√(v² + 1)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace UE

/-- `x ↦ log x`, `exp x ↦ x`: the expression in the variable `v = exp x`. -/
def sigE : UE → UE
  | .x => .log .x
  | .cst q => .cst q
  | .add a b => .add (sigE a) (sigE b)
  | .mul a b => .mul (sigE a) (sigE b)
  | .neg a => .neg (sigE a)
  | .inv a => .inv (sigE a)
  | .root n a => .root n (sigE a)
  | .log a => .log (sigE a)
  | .exp a => if a = .x then .x else .exp (sigE a)
  | .atan a => .atan (sigE a)

/-- The inverse reading: `x ↦ exp x`, `log x ↦ x`. -/
def tauE : UE → UE
  | .x => .exp .x
  | .cst q => .cst q
  | .add a b => .add (tauE a) (tauE b)
  | .mul a b => .mul (tauE a) (tauE b)
  | .neg a => .neg (tauE a)
  | .inv a => .inv (tauE a)
  | .root n a => .root n (tauE a)
  | .log a => if a = .x then .x else .log (tauE a)
  | .exp a => .exp (tauE a)
  | .atan a => .atan (tauE a)

/-- A node of `m` other than `log x` is read as a node of `tauE m`. -/
lemma tauE_nodes : ∀ (m n : UE), n ∈ m.nodes → n = .log .x ∨ tauE n ∈ (tauE m).nodes
  | .x, n, h => by simp [nodes] at h
  | .cst q, n, h => by simp [nodes] at h
  | .add a b, n, h => by
    simp only [nodes, List.mem_append] at h
    simp only [tauE, nodes, List.mem_append]
    rcases h with h | h
    · exact (tauE_nodes a n h).imp id Or.inl
    · exact (tauE_nodes b n h).imp id Or.inr
  | .mul a b, n, h => by
    simp only [nodes, List.mem_append] at h
    simp only [tauE, nodes, List.mem_append]
    rcases h with h | h
    · exact (tauE_nodes a n h).imp id Or.inl
    · exact (tauE_nodes b n h).imp id Or.inr
  | .neg a, n, h => by
    simp only [nodes] at h
    simp only [tauE, nodes]
    exact tauE_nodes a n h
  | .inv a, n, h => by
    simp only [nodes] at h
    simp only [tauE, nodes]
    exact tauE_nodes a n h
  | .root k a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · refine (tauE_nodes a n h).imp id fun h' ↦ ?_
      simp only [tauE, nodes, List.mem_append]
      exact Or.inl h'
    · exact Or.inr (by simp [tauE, nodes])
  | .log a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    by_cases ha : a = .x
    · subst ha
      rcases h with h | rfl
      · simp [nodes] at h
      · exact Or.inl rfl
    · rcases h with h | rfl
      · refine (tauE_nodes a n h).imp id fun h' ↦ ?_
        simp only [tauE, if_neg ha, nodes, List.mem_append]
        exact Or.inl h'
      · exact Or.inr (by simp [tauE, ha, nodes])
  | .exp a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · refine (tauE_nodes a n h).imp id fun h' ↦ ?_
      simp only [tauE, nodes, List.mem_append]
      exact Or.inl h'
    · exact Or.inr (by simp [tauE, nodes])
  | .atan a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · refine (tauE_nodes a n h).imp id fun h' ↦ ?_
      simp only [tauE, nodes, List.mem_append]
      exact Or.inl h'
    · exact Or.inr (by simp [tauE, nodes])

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

/-- The value in the new variable, with the nodes read back. -/
lemma valE_tau : ∀ m : UE,
    val (ρ (.exp .x)) (fun n ↦ val x ρ (tauE n)) m = val x ρ (tauE m)
  | .x => rfl
  | .cst q => rfl
  | .add a b => by simp only [val, tauE, valE_tau a, valE_tau b]
  | .mul a b => by simp only [val, tauE, valE_tau a, valE_tau b]
  | .neg a => by simp only [val, tauE, valE_tau a]
  | .inv a => by simp only [val, tauE, valE_tau a]
  | .root n a => rfl
  | .log a => rfl
  | .exp a => rfl
  | .atan a => rfl

/-- A node of `tauE m` is `exp x` or the reading of a node of `m`, with the same value. -/
lemma nodesE_tau : ∀ (m n : UE), n ∈ (tauE m).nodes →
    n = .exp .x ∨ ∃ n' ∈ m.nodes, val x ρ (tauE n') = ρ n
  | .x, n, h => by
    simp only [tauE, nodes, List.nil_append, List.mem_singleton] at h
    exact Or.inl h
  | .cst q, n, h => by simp [tauE, nodes] at h
  | .add a b, n, h => by
    simp only [tauE, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases nodesE_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · rcases nodesE_tau b n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inr hn', e⟩
  | .mul a b, n, h => by
    simp only [tauE, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases nodesE_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · rcases nodesE_tau b n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inr hn', e⟩
  | .neg a, n, h => by
    simp only [tauE, nodes] at h
    simpa only [nodes] using nodesE_tau a n h
  | .inv a, n, h => by
    simp only [tauE, nodes] at h
    simpa only [nodes] using nodesE_tau a n h
  | .root k a, n, h => by
    simp only [tauE, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodesE_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · exact Or.inr ⟨.root k a, by simp [nodes], by simp [tauE, val]⟩
  | .log a, n, h => by
    by_cases ha : a = .x
    · subst ha
      simp [tauE, nodes] at h
    · simp only [tauE, if_neg ha, nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases nodesE_tau a n h with h' | ⟨n', hn', e⟩
        · exact Or.inl h'
        · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
      · exact Or.inr ⟨.log a, by simp [nodes], by simp [tauE, ha, val]⟩
  | .exp a, n, h => by
    simp only [tauE, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodesE_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · exact Or.inr ⟨.exp a, by simp [nodes], by simp [tauE, val]⟩
  | .atan a, n, h => by
    simp only [tauE, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodesE_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · exact Or.inr ⟨.atan a, by simp [nodes], by simp [tauE, val]⟩

end Sem

end UE

open UE

/-- **The expression after `v = exp x`**: `e/v`, in the variable `v`. -/
def expSubE (e : UE) : UE := .mul (.inv .x) (sigE e)

/-- **`e = g(exp x)`, decided as `g(v)/v` in the field of `g`.** The reading must be faithful,
`exp x` a node of `e`, and the reading without the node `log v` (no `x` outside `exp x`). -/
def uDecideE0 (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  if decide (tauE (sigE e) = e) && decide (UE.exp .x ∈ e.nodes) &&
      decide (UE.log .x ∉ (sigE e).nodes) && rootsPos (sigE e) then
    uDecideS search (expSubE e)
  else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the clauses of `Realizes` for the rescaled derivation, then the subfield
/-- **`uDecideE0` is correct**, for every search. -/
theorem uDecideE0_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideE0 search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideE0 at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hts, hexp⟩, hnl⟩, hroots⟩ := hchk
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
  have hmem : ∀ n, n ∈ (sigE e).nodes → tauE n ∈ e.nodes := fun n hn ↦ by
    rcases tauE_nodes _ n hn with rfl | h'
    · exact absurd hn hnl
    · rwa [hts] at h'
  -- the nodes of the reading realize it for the rescaled derivation
  have hR' : @Realizes E _ _ (rescale dE (ρ (.exp .x))⁻¹) (ρ (.exp .x))
      (fun n ↦ UE.val x ρ (tauE n)) (sigE e) := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · have := hRr k (tauE a) (hmem _ hn)
      show ρ (.root k (tauE a)) ^ k = _
      rw [hB a]
      exact this
    · have := hRe (tauE a) (hmem _ hn)
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp (tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) * ρ (.exp (tauE a)) ∧
        ρ (.exp (tauE a)) ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have ha : a ≠ .x := fun h0 ↦ hnl (h0 ▸ hn)
      have e2 : tauE (.log a) = .log (tauE a) := by simp [tauE, ha]
      have h' := hmem _ hn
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
    · have := hRa (tauE a) (hmem _ hn)
      show (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.atan (tauE a))) =
          (rescale dE (ρ (.exp .x))⁻¹).deriv
            (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a) /
          (1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ^ 2) ∧
        1 + UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) a ^ 2 ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have ha : UE.cst c ≠ .x := fun h0 ↦ by cases h0
      have e2 : tauE (.log (.cst c)) = .log (.cst c) := by simp [tauE]
      have h' := hmem _ hn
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
  have hroots0 : rootsPos (expSubE e) = true := by
    unfold rootsPos at hroots ⊢
    rw [hnodes0]
    exact hroots
  have key := @sub_spec Kc E _ _ _ _ (rescale dE (ρ (.exp .x))⁻¹) hDA _ _ search (expSubE e)
    ans h hroots0 hC hconst' (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) hu hR0 x (ρ (.exp .x))
    (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inl ⟨by
      show (ρ (.exp .x))⁻¹ * dE.deriv x =
        (rescale dE (ρ (.exp .x))⁻¹).deriv (ρ (.exp .x)) / ρ (.exp .x)
      rw [hu]
      show (ρ (.exp .x))⁻¹ * x′ = 1 / ρ (.exp .x)
      rw [hx, mul_one, one_div], hv0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨n, hn, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inl rfl)
      · have hn' : n ∈ (tauE (sigE e)).nodes := by rw [hts]; exact hn
        rcases nodesE_tau x ρ _ n hn' with rfl | ⟨n', hn'', e'⟩
        · exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
        · rw [← hnodes0] at hn''
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', hn'', e'⟩)))
  have hval : UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (expSubE e) =
      (ρ (.exp .x))⁻¹ * UE.val x ρ e := by
    show (UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) .x)⁻¹ *
      UE.val (ρ (.exp .x)) (fun n ↦ UE.val x ρ (tauE n)) (sigE e) = _
    rw [hB (sigE e), hts]
    rfl
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE (ρ (.exp .x))⁻¹ _ hc0

end Uni
