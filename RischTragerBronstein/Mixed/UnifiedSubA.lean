import RischTragerBronstein.Mixed.UnifiedSub

/-!
# `g(atan x)/(1 + x²)` read in `u = atan x`

The mirror of `uDecideL0`: for `e = g/(1 + x²)` where `x` occurs in `g` only inside `atan x`,
read `g` in `u = atan x` (`sigA`: `atan x ↦ u`); with the derivation `D = (1 + x²) d/dx`,
`D u = 1`, the nodes keep their values (read back by `tauA`), and `x` is a tangent of `u` over
the field of `g(u)` (`D x = D u · (1 + x²)`), which does not change the elementary integrals
(`hei_iff_of_tan`, `subG_spec`). So `uDecideS` on `g(u)` decides `e` (`uDecideA0_spec`):
`log(atan x)/(1 + x²)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `atan x ↦ x` (the variable `u`); a bare `x` is kept and excluded by the check. -/
def sigA : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (sigA a) (sigA b)
  | .mul a b => .mul (sigA a) (sigA b)
  | .neg a => .neg (sigA a)
  | .inv a => .inv (sigA a)
  | .root n a => .root n (sigA a)
  | .exp a => .exp (sigA a)
  | .log a => .log (sigA a)
  | .atan a => if a = .x then .x else .atan (sigA a)

/-- The reading back: `x ↦ atan x`. -/
def tauA : UE → UE
  | .x => .atan .x
  | .cst q => .cst q
  | .add a b => .add (tauA a) (tauA b)
  | .mul a b => .mul (tauA a) (tauA b)
  | .neg a => .neg (tauA a)
  | .inv a => .inv (tauA a)
  | .root n a => .root n (tauA a)
  | .exp a => .exp (tauA a)
  | .log a => .log (tauA a)
  | .atan a => .atan (tauA a)

lemma tauA_nodes : ∀ (m n : UE), n ∈ m.nodes → tauA n ∈ (tauA m).nodes
  | .x, n, h => by simp [UE.nodes] at h
  | .cst q, n, h => by simp [UE.nodes] at h
  | .add a b, n, h => by
    simp only [UE.nodes, List.mem_append] at h
    simp only [tauA, UE.nodes, List.mem_append]
    exact h.imp (tauA_nodes a n) (tauA_nodes b n)
  | .mul a b, n, h => by
    simp only [UE.nodes, List.mem_append] at h
    simp only [tauA, UE.nodes, List.mem_append]
    exact h.imp (tauA_nodes a n) (tauA_nodes b n)
  | .neg a, n, h => by simpa only [tauA, UE.nodes] using tauA_nodes a n h
  | .inv a, n, h => by simpa only [tauA, UE.nodes] using tauA_nodes a n h
  | .root k a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauA_nodes a n h)
    · exact Or.inr rfl
  | .exp a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauA_nodes a n h)
    · exact Or.inr rfl
  | .log a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauA_nodes a n h)
    · exact Or.inr rfl
  | .atan a, n, h => by
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (tauA_nodes a n h)
    · exact Or.inr rfl

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma val_tauA : ∀ m : UE,
    UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) m = UE.val x ρ (tauA m)
  | .x => rfl
  | .cst q => rfl
  | .add a b => by simp only [UE.val, tauA, val_tauA a, val_tauA b]
  | .mul a b => by simp only [UE.val, tauA, val_tauA a, val_tauA b]
  | .neg a => by simp only [UE.val, tauA, val_tauA a]
  | .inv a => by simp only [UE.val, tauA, val_tauA a]
  | .root n a => rfl
  | .exp a => rfl
  | .log a => rfl
  | .atan a => rfl

lemma nodes_tauA : ∀ (m n : UE), n ∈ (tauA m).nodes →
    n = .atan .x ∨ ∃ n' ∈ m.nodes, UE.val x ρ (tauA n') = ρ n
  | .x, n, h => by
    simp only [tauA, UE.nodes, List.nil_append, List.mem_singleton] at h
    exact Or.inl h
  | .cst q, n, h => by simp [tauA, UE.nodes] at h
  | .add a b, n, h => by
    simp only [tauA, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · exact (nodes_tauA a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact (nodes_tauA b n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inr h1, h2⟩
  | .mul a b, n, h => by
    simp only [tauA, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · exact (nodes_tauA a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact (nodes_tauA b n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inr h1, h2⟩
  | .neg a, n, h => by
    simp only [tauA, UE.nodes] at h
    simpa only [UE.nodes] using nodes_tauA a n h
  | .inv a, n, h => by
    simp only [tauA, UE.nodes] at h
    simpa only [UE.nodes] using nodes_tauA a n h
  | .root k a, n, h => by
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauA a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.root k a, by simp [UE.nodes], by simp [tauA, UE.val]⟩
  | .exp a, n, h => by
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauA a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.exp a, by simp [UE.nodes], by simp [tauA, UE.val]⟩
  | .log a, n, h => by
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauA a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.log a, by simp [UE.nodes], by simp [tauA, UE.val]⟩
  | .atan a, n, h => by
    simp only [tauA, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_tauA a n h).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', by simp only [UE.nodes, List.mem_append]; exact Or.inl h1, h2⟩
    · exact Or.inr ⟨.atan a, by simp [UE.nodes], by simp [tauA, UE.val]⟩

end Sem

/-- `1 + x²`. -/
def onePlusX2 : UE := .add (.cst 1) (.mul .x .x)

/-- `e = (1 + x²)⁻¹ · g` (the factor at the top of a product, or in each term of a sum). -/
def divX2 : UE → Option UE
  | .mul a b =>
    if a = .inv onePlusX2 then some b
    else if b = .inv onePlusX2 then some a
    else match divX2 a with
      | some g => some (.mul g b)
      | none => (divX2 b).map fun g ↦ .mul a g
  | .neg a => (divX2 a).map .neg
  | .add a b => (divX2 a).bind fun ga ↦ (divX2 b).map fun gb ↦ .add ga gb
  | _ => none

lemma divX2_val {E : Type*} [Field E] (x : E) (ρ : UE → E) :
    ∀ (e g : UE), divX2 e = some g →
      UE.val x ρ e = (1 + x * x)⁻¹ * UE.val x ρ g
  | .mul a b, g, h => by
    simp only [divX2] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      rw [h1]
      simp [UE.val, onePlusX2]
    · obtain rfl := Option.some.inj h
      rw [h2]
      simp only [UE.val, onePlusX2]
      push_cast
      ring
    · rcases hd : divX2 a with _ | ga
      · rw [hd] at h
        obtain ⟨gb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [UE.val]
        rw [divX2_val x ρ b gb hb]
        ring
      · rw [hd] at h
        obtain rfl := Option.some.inj h
        simp only [UE.val]
        rw [divX2_val x ρ a ga hd]
        ring
  | .neg a, g, h => by
    simp only [divX2] at h
    obtain ⟨ga, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [divX2_val x ρ a ga ha]
    ring
  | .add a b, g, h => by
    simp only [divX2] at h
    obtain ⟨ga, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [divX2_val x ρ a ga ha, divX2_val x ρ b gb hb]
    ring
  | .x, g, h => by simp [divX2] at h
  | .cst q, g, h => by simp [divX2] at h
  | .inv a, g, h => by simp [divX2] at h
  | .root k a, g, h => by simp [divX2] at h
  | .exp a, g, h => by simp [divX2] at h
  | .log a, g, h => by simp [divX2] at h
  | .atan a, g, h => by simp [divX2] at h

/-- **`g(atan x)/(1 + x²)`, decided as `g(u)` in the field of `g`.** -/
def uDecideA0 (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  (divX2 e).bind fun g ↦
    if decide (tauA (sigA g) = g) && decide (UE.atan .x ∈ g.nodes) &&
        decide (g.nodes = e.nodes) && rootsPos (sigA g) then
      uDecideS search (sigA g)
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
-- the reading, the rescaled derivation, the subfield with a tangent generator
/-- **`uDecideA0` is correct**, for every search. -/
theorem uDecideA0_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideA0 search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideA0 at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hts, hat⟩, hnodes⟩, hroots⟩ := hchk
  have hRg : Realizes x ρ g := realizes_mono (fun n hn ↦ by rw [← hnodes]; exact hn) hR
  replace hG : Gen Kc x ρ g := fun z ↦ by
    have := hG z
    rw [← hnodes] at this
    exact this
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hRg
  obtain ⟨hu', h1x⟩ := hRa .x hat
  have h1x : 1 + x * x ≠ 0 := by simpa [UE.val, sq] using h1x
  obtain ⟨c, hc⟩ : ∃ c : E, c = 1 + x * x := ⟨_, rfl⟩
  rw [← hc] at h1x
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left h1x)
  obtain ⟨u0, hu0⟩ : ∃ u0 : E, u0 = ρ (.atan .x) := ⟨_, rfl⟩
  have hu0' : u0′ = c⁻¹ := by
    rw [hu0, hu']
    show x′ / (1 + x ^ 2) = c⁻¹
    rw [hx, hc, sq, one_div]
  have hDu : (rescale dE c).deriv u0 = 1 := by rw [hd, hu0', mul_inv_cancel₀ h1x]
  have hB := val_tauA x ρ
  have hmem : ∀ n, n ∈ (sigA g).nodes → tauA n ∈ g.nodes := fun n hn ↦ by
    have := tauA_nodes _ n hn
    rwa [hts] at this
  have hR' : @UE.Realizes E _ _ (rescale dE c) u0 (fun n ↦ UE.val x ρ (tauA n)) (sigA g) := by
    rw [hu0]
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · have := hRr k (tauA a) (hmem _ hn)
      show ρ (.root k (tauA a)) ^ k = _
      rw [hB a]
      exact this
    · have := hRe (tauA a) (hmem _ hn)
      show (rescale dE c).deriv (ρ (.exp (tauA a))) =
          (rescale dE c).deriv (UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a) *
            ρ (.exp (tauA a)) ∧ ρ (.exp (tauA a)) ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have := hRl (tauA a) (hmem _ hn)
      show (rescale dE c).deriv (ρ (.log (tauA a))) =
          (rescale dE c).deriv (UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a) /
            UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a ∧
          UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have := hRa (tauA a) (hmem _ hn)
      show (rescale dE c).deriv (ρ (.atan (tauA a))) =
          (rescale dE c).deriv (UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a) /
            (1 + UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a ^ 2) ∧
          1 + UE.val (ρ (.atan .x)) (fun n ↦ UE.val x ρ (tauA n)) a ^ 2 ≠ 0
      rw [hB a, hd, hd]
      exact ⟨by rw [this.1]; ring, this.2⟩
    · have h1 := hmem _ hn
      exact hRt q (by simpa [tauA] using h1) hq P hP
  have key := @subG_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ (sigA g) ans
    (fun _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR'' hG'' ↦
      uDecideS_spec search (sigA g) ans h hC' hc' x' ρ' hx' hR'' hG'') hroots hC hconst'
    u0 _ hDu hR' x u0 (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inr <| Or.inr <| Or.inl (by
      show c * x′ = c * u0′ * (1 + x ^ 2)
      rw [hx, hu0', mul_inv_cancel₀ h1x, hc, sq]
      ring))
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨n, hn, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inl rfl)
      · have hn' : n ∈ (tauA (sigA g)).nodes := by rw [hts]; exact hn
        rcases nodes_tauA x ρ _ n hn' with rfl | ⟨n', hn'', e'⟩
        · rw [← hu0]
          exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
        · exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', hn'', e'⟩)))
  have hval : UE.val u0 (fun n ↦ UE.val x ρ (tauA n)) (sigA g) = c * UE.val x ρ e := by
    have h1x' : 1 + x ^ 2 ≠ 0 := by rw [sq, ← hc]; exact h1x
    rw [hu0, hB, hts, divX2_val x ρ e g hg, hc]
    field_simp
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE c _ h1x)

end Uni
