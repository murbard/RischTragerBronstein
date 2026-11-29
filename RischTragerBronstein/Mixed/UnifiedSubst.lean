import RischTragerBronstein.Mixed.UnifiedConst
import RischTragerBronstein.Elementary.Rescale

/-!
# The unified function after the change of variable `u = log x`

An expression `e` in `x`, `log x` and nodes over them is read in the variable `u = log x`:
`x` becomes the node `exp u`, `log x` the variable, and the integrand is multiplied by
`dx/du = x` (`logSubE e = exp(u) · σ e`). The field is the same, with the derivation `x d/dx`
(`Differential.rescale`): the values of the new nodes are those of the old ones
(`ρ' n = val x ρ (τ n)`, `τ` the inverse reading), they realize the new expression for the new
derivation and generate the same field (`logSub_core`). So a decision of `uRun`, `uDecideS`
or `uRun0` on `logSubE e` is the decision for `e` (`logSub_spec`, `logSubS_spec`,
`logSub0_spec`; `hasElementaryIntegral_rescale_iff`): `∛(log x)/(x (log x − 1))`,
`1/(x (1 + ∛(log x)))`, `1/(x log x √(log² x − 1))`, as integrals in `u` over the tower
`C(u, ∛u, exp u)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace UE

/-- `x ↦ exp x`, `log x ↦ x`: the expression in the variable `u = log x`. -/
def sigL : UE → UE
  | .x => .exp .x
  | .cst q => .cst q
  | .add a b => .add (sigL a) (sigL b)
  | .mul a b => .mul (sigL a) (sigL b)
  | .neg a => .neg (sigL a)
  | .inv a => .inv (sigL a)
  | .root n a => .root n (sigL a)
  | .exp a => .exp (sigL a)
  | .log a => if a = .x then .x else .log (sigL a)
  | .atan a => .atan (sigL a)

/-- The inverse reading: `x ↦ log x`, `exp x ↦ x`. -/
def tauL : UE → UE
  | .x => .log .x
  | .cst q => .cst q
  | .add a b => .add (tauL a) (tauL b)
  | .mul a b => .mul (tauL a) (tauL b)
  | .neg a => .neg (tauL a)
  | .inv a => .inv (tauL a)
  | .root n a => .root n (tauL a)
  | .exp a => if a = .x then .x else .exp (tauL a)
  | .log a => .log (tauL a)
  | .atan a => .atan (tauL a)

/-- A node of `m` other than `exp x` is read as a node of `tauL m`. -/
lemma tau_nodes : ∀ (m n : UE), n ∈ m.nodes → n = .exp .x ∨ tauL n ∈ (tauL m).nodes
  | .x, n, h => by simp [nodes] at h
  | .cst q, n, h => by simp [nodes] at h
  | .add a b, n, h => by
    simp only [nodes, List.mem_append] at h
    simp only [tauL, nodes, List.mem_append]
    rcases h with h | h
    · exact (tau_nodes a n h).imp id Or.inl
    · exact (tau_nodes b n h).imp id Or.inr
  | .mul a b, n, h => by
    simp only [nodes, List.mem_append] at h
    simp only [tauL, nodes, List.mem_append]
    rcases h with h | h
    · exact (tau_nodes a n h).imp id Or.inl
    · exact (tau_nodes b n h).imp id Or.inr
  | .neg a, n, h => by
    simp only [nodes] at h
    simp only [tauL, nodes]
    exact tau_nodes a n h
  | .inv a, n, h => by
    simp only [nodes] at h
    simp only [tauL, nodes]
    exact tau_nodes a n h
  | .root k a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · refine (tau_nodes a n h).imp id fun h' ↦ ?_
      simp only [tauL, nodes, List.mem_append]
      exact Or.inl h'
    · exact Or.inr (by simp [tauL, nodes])
  | .exp a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    by_cases ha : a = .x
    · subst ha
      rcases h with h | rfl
      · simp [nodes] at h
      · exact Or.inl rfl
    · rcases h with h | rfl
      · refine (tau_nodes a n h).imp id fun h' ↦ ?_
        simp only [tauL, if_neg ha, nodes, List.mem_append]
        exact Or.inl h'
      · exact Or.inr (by simp [tauL, ha, nodes])
  | .log a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · refine (tau_nodes a n h).imp id fun h' ↦ ?_
      simp only [tauL, nodes, List.mem_append]
      exact Or.inl h'
    · exact Or.inr (by simp [tauL, nodes])
  | .atan a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · refine (tau_nodes a n h).imp id fun h' ↦ ?_
      simp only [tauL, nodes, List.mem_append]
      exact Or.inl h'
    · exact Or.inr (by simp [tauL, nodes])

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

/-- The value in the new variable, with the nodes read back. -/
lemma val_tau : ∀ m : UE,
    val (ρ (.log .x)) (fun n ↦ val x ρ (tauL n)) m = val x ρ (tauL m)
  | .x => rfl
  | .cst q => rfl
  | .add a b => by simp only [val, tauL, val_tau a, val_tau b]
  | .mul a b => by simp only [val, tauL, val_tau a, val_tau b]
  | .neg a => by simp only [val, tauL, val_tau a]
  | .inv a => by simp only [val, tauL, val_tau a]
  | .root n a => rfl
  | .exp a => rfl
  | .log a => rfl
  | .atan a => rfl

/-- A node of `tauL m` is `log x` or the reading of a node of `m`, with the same value. -/
lemma nodes_tau : ∀ (m n : UE), n ∈ (tauL m).nodes →
    n = .log .x ∨ ∃ n' ∈ m.nodes, val x ρ (tauL n') = ρ n
  | .x, n, h => by
    simp only [tauL, nodes, List.nil_append, List.mem_singleton] at h
    exact Or.inl h
  | .cst q, n, h => by simp [tauL, nodes] at h
  | .add a b, n, h => by
    simp only [tauL, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases nodes_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · rcases nodes_tau b n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inr hn', e⟩
  | .mul a b, n, h => by
    simp only [tauL, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases nodes_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · rcases nodes_tau b n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inr hn', e⟩
  | .neg a, n, h => by
    simp only [tauL, nodes] at h
    simpa only [nodes] using nodes_tau a n h
  | .inv a, n, h => by
    simp only [tauL, nodes] at h
    simpa only [nodes] using nodes_tau a n h
  | .root k a, n, h => by
    simp only [tauL, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodes_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · exact Or.inr ⟨.root k a, by simp [nodes], by simp [tauL, val]⟩
  | .exp a, n, h => by
    by_cases ha : a = .x
    · subst ha
      simp [tauL, nodes] at h
    · simp only [tauL, if_neg ha, nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases nodes_tau a n h with h' | ⟨n', hn', e⟩
        · exact Or.inl h'
        · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
      · exact Or.inr ⟨.exp a, by simp [nodes], by simp [tauL, ha, val]⟩
  | .log a, n, h => by
    simp only [tauL, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodes_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · exact Or.inr ⟨.log a, by simp [nodes], by simp [tauL, val]⟩
  | .atan a, n, h => by
    simp only [tauL, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases nodes_tau a n h with h' | ⟨n', hn', e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨n', by simp only [nodes, List.mem_append]; exact Or.inl hn', e⟩
    · exact Or.inr ⟨.atan a, by simp [nodes], by simp [tauL, val]⟩

end Sem

end UE

open UE

/-- **The expression after `u = log x`**: `x e`, in the variable `u`. -/
def logSubE (e : UE) : UE := .mul (.exp .x) (sigL e)

/-- The reading is faithful (`τ (σ e) = e`: no `exp(log x)`), and `log x` is a node of `e`. -/
def logSubOK (e : UE) : Bool := decide (tauL (sigL e) = e) && decide (UE.log .x ∈ e.nodes)

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the five clauses of `Realizes`, for the rescaled derivation
/-- **The same field, in the variable `u = log x` with the derivation `x d/dx`**: the nodes of
`logSubE e`, with the values of the nodes of `e`, realize it and generate the field, and its
value is `x` times the value of `e`. -/
theorem logSub_core (e : UE) (hok : logSubOK e = true) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    x ≠ 0 ∧ ∃ (_ : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE x)),
      (∀ z : E, (rescale dE x).deriv z = 0 → z ∈ Set.range (algebraMap Kc E)) ∧
      (rescale dE x).deriv (ρ (.log .x)) = 1 ∧
      @Realizes E _ _ (rescale dE x) (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) (logSubE e) ∧
      Gen Kc (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) (logSubE e) ∧
      UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) (logSubE e) = x * UE.val x ρ e := by
  simp only [logSubOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hts, hlog⟩ := hok
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  obtain ⟨hu', hx0⟩ := hRl .x hlog
  have hx0 : x ≠ 0 := hx0
  have hu1 : (ρ (.log .x))′ = 1 / x := by
    rw [hu']
    show x′ / x = 1 / x
    rw [hx]
  have hd : ∀ z : E, (rescale dE x).deriv z = x * z′ := fun z ↦ rfl
  have hB := val_tau x ρ
  have e1 : UE.val x ρ (tauL (.exp .x)) = x := by simp [tauL, UE.val]
  have hnodes : (tauL (logSubE e)).nodes = e.nodes := by
    simp [logSubE, tauL, hts, nodes]
  have hmem : ∀ n, n ∈ (logSubE e).nodes → n = .exp .x ∨ tauL n ∈ e.nodes := fun n hn ↦ by
    rw [← hnodes]
    exact tau_nodes _ n hn
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE x) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE x) (fun a ↦ by
      change x * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  refine ⟨hx0, hDA, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hd] at hz
    exact hconst z ((mul_eq_zero.mp hz).resolve_left hx0)
  · rw [hd, hu1]
    field_simp
  · refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · rcases hmem _ hn with h | h
      · cases h
      · have := hRr k (tauL a) h
        show ρ (.root k (tauL a)) ^ k = _
        rw [hB a]
        exact this
    · by_cases ha : a = .x
      · subst ha
        show (rescale dE x).deriv (UE.val x ρ (tauL (.exp .x))) =
            (rescale dE x).deriv (ρ (.log .x)) * UE.val x ρ (tauL (.exp .x)) ∧
          UE.val x ρ (tauL (.exp .x)) ≠ 0
        rw [e1, hd, hd, hx, hu1]
        refine ⟨?_, hx0⟩
        field_simp
      · rcases hmem _ hn with h | h
        · exact absurd (by injection h) ha
        · have e2 : tauL (.exp a) = .exp (tauL a) := by simp [tauL, ha]
          rw [e2] at h
          have := hRe (tauL a) h
          show (rescale dE x).deriv (UE.val x ρ (tauL (.exp a))) =
              (rescale dE x).deriv (UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a) *
                UE.val x ρ (tauL (.exp a)) ∧ UE.val x ρ (tauL (.exp a)) ≠ 0
          rw [e2, hB a, hd, hd]
          show x * (ρ (.exp (tauL a)))′ = x * (UE.val x ρ (tauL a))′ * ρ (.exp (tauL a)) ∧
            ρ (.exp (tauL a)) ≠ 0
          exact ⟨by rw [this.1]; ring, this.2⟩
    · rcases hmem _ hn with h | h
      · cases h
      · have := hRl (tauL a) h
        show (rescale dE x).deriv (ρ (.log (tauL a))) =
            (rescale dE x).deriv (UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a) /
              UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ∧
          UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ≠ 0
        rw [hB a, hd, hd]
        exact ⟨by rw [this.1]; ring, this.2⟩
    · rcases hmem _ hn with h | h
      · cases h
      · have := hRa (tauL a) h
        show (rescale dE x).deriv (ρ (.atan (tauL a))) =
            (rescale dE x).deriv (UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a) /
              (1 + UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ^ 2) ∧
          1 + UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) a ^ 2 ≠ 0
        rw [hB a, hd, hd]
        exact ⟨by rw [this.1]; ring, this.2⟩
    · rcases hmem _ hn with h | h
      · cases h
      · exact hRt c h hc P hP
  · intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inr ⟨.exp .x, by simp [logSubE, nodes], e1⟩)
    · have hn' : n ∈ (tauL (logSubE e)).nodes := by rw [hnodes]; exact hn
      rcases nodes_tau x ρ _ n hn' with rfl | ⟨n', hn'', e⟩
      · exact subset_adjoin Kc _ (Or.inl rfl)
      · exact subset_adjoin Kc _ (Or.inr ⟨n', hn'', e⟩)
  · show UE.val x ρ (tauL (.exp .x)) * UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) (sigL e) = _
    rw [e1, hB, hts]

/-- **A decision of `uRun` after `u = log x` is the decision for `e`.** -/
theorem logSub_spec (c : UCert) (e : UE) (ans : Bool) (hok : logSubOK e = true)
    (h : uRun c (logSubE e) = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  obtain ⟨hx0, hDA, hconst', hu, hR', hG', hval⟩ := logSub_core e hok hC hconst x ρ hx hR hG
  have key := @uRun_spec Kc E _ _ _ _ (rescale dE x) hDA _ _ c (logSubE e) ans h hC hconst'
    (ρ (.log .x)) _ hu hR' hG'
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE x _ hx0

/-- The value of `uDecideS` after `u = log x`. -/
def uDecideL (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  if logSubOK e then uDecideS search (logSubE e) else none

/-- **`uDecideL` is correct**, for every search. -/
theorem uDecideL_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideL search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideL at h
  split_ifs at h with hok
  obtain ⟨hx0, hDA, hconst', hu, hR', hG', hval⟩ := logSub_core e hok hC hconst x ρ hx hR hG
  have key := @uDecideS_spec Kc E _ _ _ _ (rescale dE x) hDA _ _ search (logSubE e) ans h hC
    hconst' (ρ (.log .x)) _ hu hR' hG'
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE x _ hx0

end Uni
