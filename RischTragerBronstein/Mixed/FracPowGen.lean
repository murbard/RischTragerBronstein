import RischTragerBronstein.Mixed.TrigFracPow

/-!
# Fractional powers of hyperbolic and scaled trigonometric pairs: the graded reading (a199)

a184's `TrigFracPow` reads an expression in `S = sin(a x + b)`, `C = cos(a x + b)` in the
variable `U = S` or `C`, graded by the powers of a root `r` of the complementary function `V`
(`r ^ q = V`, `r ^ (2 q) = 1 − U²`). This file generalizes the pair to

  `S′ = a C`,  `C′ = −μ a S`,  `μ S² + C² = c`  (`μ = ±1`, `c ≠ 0` rational),

which covers `sinh(a x + b)`, `cosh(a x + b)` (`μ = −1`, `c = 1`) and the scaled pairs
`α sin θ + β cos θ`, `α cos θ − β sin θ` (`μ = 1`, `c = α² + β²`; `sin x + cos x`, survey194 w312).
With `U = S` (`b = true`) or `U = C` (`b = false`), `U′ = σ V` (`σ = a`, resp. `−μ a`),
`V′ = −μ σ U` and `V² = c_b − μ U²` (`c_b = c`, resp. `μ c`):

* `gradG W b q e = some (j, g)` means `val e = r ^ j · val_U g` with `r ^ (2 q) = W(U)`,
  `W = c_b − μ u²` (`wB`): a184's `gradV` with the radicand `1 − u²` replaced by `W`;
* the integrand in `U` is `σ⁻¹ g(U) r ^ (j − q)` (`fracE0G`), one radical of `W` beside the nodes
  of `g`: `sinh(2x)^(1/4) cosh(2x)^(−4/3)` is `u^(1/4) (1 + u²)^(−11/6) / 2` in `u = sinh(2x)`, a
  binomial integral that Chebyshev's theorem decides (a184's `fracPowUD`);
* the field of the expression is the field of the reading with `r` (a root of `W(U)`) and `σ x`
  adjoined: an arctangent of `U / V` when `μ = 1`, a logarithm of `U + V` when `μ = −1`
  (`δ(U + V) = (U + V)/V` for `δ = (σ V)⁻¹ d/dx`), two steps of `subG_spec`, under the rescaled
  derivation (`hasElementaryIntegral_rescale_iff`): `fracPowGG_spec`, `fracPowGen_spec`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

/-- **The graded reading in `U = S` (`b = true`) or `U = C` (`b = false`)** with the radicand
`W` of `r ^ (2 q)`: `some (j, u)` means `val e = r ^ j · val_U u`, where `r ^ q` is the
complementary function `V` (`r ^ (2 q) = W(U)`) and, for `q ≥ 2`, `r` is the value of the node
`root(V, q)`. -/
def gradG (W : UE) (b : Bool) (q : ℕ) : TE → Option (ℕ × UE)
  | .x => none
  | .cst c => some (0, .cst c)
  | .sin => if b then some (0, .x) else some (q, .cst 1)
  | .cos => if b then some (q, .cst 1) else some (0, .x)
  | .neg a =>
    match gradG W b q a with
    | some (ja, ua) => some (ja, .neg ua)
    | none => none
  | .add a c =>
    match gradG W b q a with
    | some (ja, ua) =>
      match gradG W b q c with
      | some (jc, uc) => if ja = jc then some (ja, .add ua uc) else none
      | none => none
    | none => none
  | .mul a c =>
    match gradG W b q a with
    | some (ja, ua) =>
      match gradG W b q c with
      | some (jc, uc) =>
        if ja + jc < 2 * q then some (ja + jc, .mul ua uc)
        else some (ja + jc - 2 * q, .mul W (.mul ua uc))
      | none => none
    | none => none
  | .inv a =>
    match gradG W b q a with
    | some (ja, ua) =>
      if ja = 0 then some (0, .inv ua)
      else if ja ≤ 2 * q then some (2 * q - ja, .inv (.mul W ua)) else none
    | none => none
  | .root n a =>
    if n = q ∧ 2 ≤ q ∧ a = TE.vAtom b then some (1, .cst 1)
    else
      match gradG W b q a with
      | some (ja, ua) => if ja = 0 then some (0, .root n ua) else none
      | none => none
  | .exp a =>
    match gradG W b q a with
    | some (ja, ua) => if ja = 0 then some (0, .exp ua) else none
    | none => none
  | .log a =>
    match gradG W b q a with
    | some (ja, ua) => if ja = 0 then some (0, .log ua) else none
    | none => none
  | .atan a =>
    match gradG W b q a with
    | some (ja, ua) => if ja = 0 then some (0, .atan ua) else none
    | none => none

lemma gradG_nodes (W : UE) (hW : W.nodes = []) (b : Bool) (q : ℕ) : ∀ (m : TE) (j : ℕ) (m' : UE), gradG W b q m = some (j, m') →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, gradG W b q n = some (0, n')
  | .x, _, _, h, _, _ => by simp [gradG] at h
  | .cst _, _, _, h, _, hn => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
  | .sin, _, _, h, _, hn => by
    cases b <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [UE.nodes] at hn
  | .cos, _, _, h, _, hn => by
    cases b <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [UE.nodes] at hn
  | .neg a, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact gradG_nodes W hW b q a ja ua hga n' hn
  | .add a c, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q a ja ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q c jc uc hgc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rw [if_neg hj] at h; cases h
  | .mul a c, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    have key : ∀ n' : UE, n' ∈ ua.nodes ∨ n' ∈ uc.nodes →
        ∃ n ∈ (TE.mul a c).nodes, gradG W b q n = some (0, n') := by
      intro n' hn
      rcases hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q a ja ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q c jc uc hgc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact key n' (List.mem_append.mp hn)
    · rw [if_neg hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [UE.nodes, hW, List.nil_append] at hn
      exact key n' (List.mem_append.mp hn)
  | .inv a, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact gradG_nodes W hW b q a ja ua hga n' hn
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [UE.nodes, hW, List.nil_append] at hn
        exact gradG_nodes W hW b q a ja ua hga n' hn
      · rw [if_neg hj2] at h; cases h
  | .root k a, j, m', h, n', hn => by
    simp only [gradG] at h
    by_cases hsp : k = q ∧ 2 ≤ q ∧ a = TE.vAtom b
    · rw [if_pos hsp] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
    rw [if_neg hsp] at h
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.root k a, by simp [TE.nodes], by simp [gradG, hsp, hga]⟩
    · rw [if_neg hj] at h; cases h
  | .exp a, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.exp a, by simp [TE.nodes], by simp [gradG, hga]⟩
    · rw [if_neg hj] at h; cases h
  | .log a, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.log a, by simp [TE.nodes], by simp [gradG, hga]⟩
    · rw [if_neg hj] at h; cases h
  | .atan a, j, m', h, n', hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradG_nodes W hW b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.atan a, by simp [TE.nodes], by simp [gradG, hga]⟩
    · rw [if_neg hj] at h; cases h

lemma gradG_nodes_fwd (W : UE) (hW : W.nodes = []) (b : Bool) (q : ℕ) :
    ∀ (m : TE) (j : ℕ) (m' : UE), gradG W b q m = some (j, m') →
    ∀ n ∈ m.nodes, (n = .root q (TE.vAtom b) ∧ 2 ≤ q) ∨
      ∃ n', gradG W b q n = some (0, n') ∧ n' ∈ m'.nodes
  | .x, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cst _, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .sin, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cos, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .neg a, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact gradG_nodes_fwd W hW b q a ja ua hga n hn
  | .add a c, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradG_nodes_fwd W hW b q a ja ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rcases gradG_nodes_fwd W hW b q c jc uc hgc n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_right _ h2⟩
    · rw [if_neg hj] at h; cases h
  | .mul a c, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    have key : (n = .root q (TE.vAtom b) ∧ 2 ≤ q) ∨
        ∃ n', gradG W b q n = some (0, n') ∧ (n' ∈ ua.nodes ∨ n' ∈ uc.nodes) := by
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradG_nodes_fwd W hW b q a ja ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, Or.inl h2⟩
      · rcases gradG_nodes_fwd W hW b q c jc uc hgc n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, Or.inr h2⟩
    rcases key with h0 | ⟨n', h1, h2⟩
    · exact Or.inl h0
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inr ⟨n', h1, List.mem_append.mpr h2⟩
    · rw [if_neg hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine Or.inr ⟨n', h1, ?_⟩
      simp only [UE.nodes, hW, List.nil_append]
      exact List.mem_append.mpr h2
  | .inv a, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact gradG_nodes_fwd W hW b q a ja ua hga n hn
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rcases gradG_nodes_fwd W hW b q a ja ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · refine Or.inr ⟨n', h1, ?_⟩
          simp only [UE.nodes, hW, List.nil_append]
          exact h2
      · rw [if_neg hj2] at h; cases h
  | .root k a, j, m', h, n, hn => by
    simp only [gradG] at h
    by_cases hsp : k = q ∧ 2 ≤ q ∧ a = TE.vAtom b
    · obtain ⟨hk, hq2, ha⟩ := hsp
      simp only [TE.nodes, ha, TE.vAtom_nodes, List.nil_append, List.mem_singleton] at hn
      exact Or.inl ⟨by rw [hn, hk], hq2⟩
    rw [if_neg hsp] at h
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradG_nodes_fwd W hW b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.root k ua, by simp [gradG, hsp, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h
  | .exp a, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradG_nodes_fwd W hW b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.exp ua, by simp [gradG, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h
  | .log a, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradG_nodes_fwd W hW b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.log ua, by simp [gradG, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h
  | .atan a, j, m', h, n, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradG_nodes_fwd W hW b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.atan ua, by simp [gradG, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h

/-- The shape of a reading of degree `0`. -/
lemma gradG_node {W : UE} {b : Bool} {q : ℕ} (hq : 0 < q) {m : TE} {m' : UE}
    (h : gradG W b q m = some (0, m')) :
    (∀ c : ℚ, m' = .cst c → m = .cst c) ∧
    (∀ k a', m' = .root k a' → ∃ a, m = .root k a ∧ gradG W b q a = some (0, a')) ∧
    (∀ a', m' = .exp a' → ∃ a, m = .exp a ∧ gradG W b q a = some (0, a')) ∧
    (∀ a', m' = .log a' → ∃ a, m = .log a ∧ gradG W b q a = some (0, a')) ∧
    (∀ a', m' = .atan a' → ∃ a, m = .atan a ∧ gradG W b q a = some (0, a')) := by
  cases m with
  | x => simp [gradG] at h
  | cst c0 =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    rfl
  | sin =>
    cases b
    · obtain ⟨hq0, _⟩ := Prod.mk.inj (Option.some.inj h); omega
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
  | cos =>
    cases b
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · obtain ⟨hq0, _⟩ := Prod.mk.inj (Option.some.inj h); omega
  | neg a =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | add a c =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · rw [if_neg hj] at h; cases h
  | mul a c =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · rw [if_neg hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
  | inv a =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
          cases hc
      · rw [if_neg hj2] at h; cases h
  | root k a =>
    simp only [gradG] at h
    by_cases hsp : k = q ∧ 2 ≤ q ∧ a = TE.vAtom b
    · rw [if_pos hsp] at h
      obtain ⟨h10, _⟩ := Prod.mk.inj (Option.some.inj h); omega
    rw [if_neg hsp] at h
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun k' a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h
  | exp a =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h
  | log a =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h
  | atan a =>
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h

/-- **The value of a graded reading**: `val e = r ^ j · val_U u`. -/
lemma gradG_val {E : Type*} [Field E] [CharZero E] (x S C : E) (ρ : TE → E) (ρ' : UE → E)
    (W : UE) (b : Bool) (q : ℕ) (r : E) (hr0 : r ≠ 0)
    (hr2 : r ^ (2 * q) = UE.val (if b then S else C) ρ' W)
    (hrq : r ^ q = (if b then C else S))
    (hsp : 2 ≤ q → ρ (.root q (TE.vAtom b)) = r) :
    ∀ (m : TE) (j : ℕ) (m' : UE), gradG W b q m = some (j, m') →
      (∀ n ∈ m.nodes, ∀ n', gradG W b q n = some (0, n') → ρ' n' = ρ n) →
      TE.val x S C ρ m = r ^ j * UE.val (if b then S else C) ρ' m'
  | .x, _, _, h, _ => by simp [gradG] at h
  | .cst c, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [TE.val, UE.val]
  | .sin, _, _, h, _ => by
    cases b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val, hrq]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val]
  | .cos, _, _, h, _ => by
    cases b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val, hrq]
  | .neg a, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [TE.val, UE.val, gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hsp a ja ua hga hn, mul_neg]
  | .add a c, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val,
        gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hsp a ja ua hga
          fun n h1 ↦ hn n (List.mem_append_left _ h1),
        gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hsp c ja uc hgc
          fun n h1 ↦ hn n (List.mem_append_right _ h1)]
      ring
    · rw [if_neg hj] at h; cases h
  | .mul a c, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    rcases hgc : gradG W b q c with _ | ⟨jc, uc⟩
    · simp [gradG, hga, hgc] at h
    simp only [gradG, hga, hgc] at h
    have iha := gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hsp a ja ua hga
      fun n h1 ↦ hn n (List.mem_append_left _ h1)
    have ihc := gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hsp c jc uc hgc
      fun n h1 ↦ hn n (List.mem_append_right _ h1)
    have h1v : UE.val (if b then S else C) ρ' W = r ^ (2 * q) := hr2.symm
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, iha, ihc]
      ring
    · rw [if_neg hj] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, iha, ihc, h1v]
      have hpw : r ^ ja * r ^ jc = r ^ (ja + jc - 2 * q) * r ^ (2 * q) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination
        (UE.val (if b then S else C) ρ' ua * UE.val (if b then S else C) ρ' uc) * hpw
  | .inv a, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    have iha := gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hsp a ja ua hga hn
    have h1v : UE.val (if b then S else C) ρ' W = r ^ (2 * q) := hr2.symm
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, iha, pow_zero, one_mul]
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [TE.val, UE.val, iha, h1v]
        have hpw : r ^ (2 * q) = r ^ (2 * q - ja) * r ^ ja := by
          rw [← pow_add]; congr 1; omega
        have h1 : r ^ (2 * q - ja) ≠ 0 := pow_ne_zero _ hr0
        have h2 : r ^ ja ≠ 0 := pow_ne_zero _ hr0
        rw [hpw]
        by_cases hu : UE.val (if b then S else C) ρ' ua = 0
        · simp [hu]
        · rw [mul_inv, mul_inv, mul_inv]
          field_simp
      · rw [if_neg hj2] at h; cases h
  | .root k a, j, m', h, hn => by
    simp only [gradG] at h
    by_cases hsp' : k = q ∧ 2 ≤ q ∧ a = TE.vAtom b
    · rw [if_pos hsp'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, hsp'.1, hsp'.2.2, hsp hsp'.2.1, pow_one, Rat.cast_one, mul_one]
    rw [if_neg hsp'] at h
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradG, hsp', hga])).symm
    · rw [if_neg hj] at h; cases h
  | .exp a, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradG, hga])).symm
    · rw [if_neg hj] at h; cases h
  | .log a, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradG, hga])).symm
    · rw [if_neg hj] at h; cases h
  | .atan a, j, m', h, hn => by
    rcases hga : gradG W b q a with _ | ⟨ja, ua⟩
    · simp [gradG, hga] at h
    simp only [gradG, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradG, hga])).symm
    · rw [if_neg hj] at h; cases h


/-- The order `k` of a node `root(W, k)` with `k ∣ 2 q` (realized by `r ^ (2 q / k)`). -/
def zOrdG (W : UE) (q : ℕ) : UE → Option ℕ
  | .root k a => if a = W ∧ k ∣ 2 * q then some k else none
  | _ => none

lemma zOrdG_some {W : UE} {q : ℕ} {n : UE} {k : ℕ} (h : zOrdG W q n = some k) :
    n = .root k W ∧ k ∣ 2 * q := by
  cases n with
  | root k' a =>
    simp only [zOrdG] at h
    by_cases hc : a = W ∧ k' ∣ 2 * q
    · rw [if_pos hc] at h
      obtain rfl := Option.some.inj h
      exact ⟨by rw [hc.1], hc.2⟩
    · rw [if_neg hc] at h; cases h
  | _ => simp [zOrdG] at h

lemma zOrdG_root {W : UE} {q k : ℕ} (hk : k ∣ 2 * q) : zOrdG W q (.root k W) = some k := by
  simp [zOrdG, hk]

/-- The node of `r ^ gcd(s, 2 q)`: the root of order `2 q / gcd(s, 2 q)` of `W`. -/
def zNodeG (W : UE) (q s : ℕ) : UE := .root (2 * q / Nat.gcd s (2 * q)) W

lemma zNodeG_nodes (W : UE) (hW : W.nodes = []) (q s : ℕ) : (zNodeG W q s).nodes = [zNodeG W q s] := by
  simp [zNodeG, UE.nodes, hW]

/-- **The integrand in `U`**: `± a⁻¹ g(U) r ^ (j − q)`, the power of `r` written with the node
`zNodeG`. -/
def fracE0G (W : UE) (s : ℚ) (q : ℕ) (j : ℕ) (g' : UE) : UE :=
  if q ≤ j then
    .mul (.cst s)
      (.mul g' (TE.powUE (zNodeG W q (j - q)) ((j - q) / Nat.gcd (j - q) (2 * q))))
  else
    .mul (.cst s)
      (.mul g' (.inv (TE.powUE (zNodeG W q (q - j)) ((q - j) / Nat.gcd (q - j) (2 * q)))))

lemma fracE0G_nodes (W : UE) (hW : W.nodes = []) (s : ℚ) (q : ℕ) (j : ℕ) (g' : UE) :
    ∀ n' ∈ (fracE0G W s q j g').nodes, n' ∈ g'.nodes ∨ ∃ s, n' = zNodeG W q s := by
  intro n' hn
  unfold fracE0G at hn
  by_cases hj : q ≤ j
  · rw [if_pos hj] at hn
    simp only [UE.nodes, List.nil_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · have := TE.powUE_nodes _ _ _ hn
      rw [zNodeG_nodes W hW, List.mem_singleton] at this
      exact Or.inr ⟨_, this⟩
  · rw [if_neg hj] at hn
    simp only [UE.nodes, List.nil_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · have := TE.powUE_nodes _ _ _ hn
      rw [zNodeG_nodes W hW, List.mem_singleton] at this
      exact Or.inr ⟨_, this⟩

lemma fracE0G_nodes_g (W : UE) (s : ℚ) (q : ℕ) (j : ℕ) (g' : UE) :
    ∀ n' ∈ g'.nodes, n' ∈ (fracE0G W s q j g').nodes := by
  intro n' hn
  unfold fracE0G
  by_cases hj : q ≤ j
  · rw [if_pos hj]
    simp only [UE.nodes, List.nil_append, List.mem_append]
    exact Or.inl hn
  · rw [if_neg hj]
    simp only [UE.nodes, List.nil_append, List.mem_append]
    exact Or.inl hn

lemma fracE0G_val {E : Type*} [Field E] [CharZero E] (W : UE) (s : ℚ) (q : ℕ) (j : ℕ) (g' : UE)
    (U r : E) (ρ' : UE → E) (hr0 : r ≠ 0)
    (hz : ∀ s : ℕ, ρ' (zNodeG W q s) = r ^ Nat.gcd s (2 * q)) :
    UE.val U ρ' (fracE0G W s q j g') =
      ((s : ℚ) : E) * (UE.val U ρ' g' * r ^ j * (r ^ q)⁻¹) := by
  have hzv : ∀ s : ℕ, UE.val U ρ' (TE.powUE (zNodeG W q s) (s / Nat.gcd s (2 * q))) = r ^ s := by
    intro s
    rw [TE.powUE_val, show UE.val U ρ' (zNodeG W q s) = ρ' (zNodeG W q s) from rfl, hz s, ← pow_mul,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left s (2 * q))]
  have hq0 : r ^ q ≠ 0 := pow_ne_zero _ hr0
  unfold fracE0G
  by_cases hj : q ≤ j
  · rw [if_pos hj]
    simp only [UE.val, hzv]
    have hpw : r ^ (j - q) = r ^ j * (r ^ q)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hq0, ← pow_add]; congr 1; omega
    rw [hpw]; ring
  · rw [if_neg hj]
    simp only [UE.val, hzv]
    have hpw : (r ^ (q - j))⁻¹ = r ^ j * (r ^ q)⁻¹ := by
      have h3 : r ^ (q - j) * r ^ j = r ^ q := by rw [← pow_add]; congr 1; omega
      have h4 : r ^ (q - j) ≠ 0 := pow_ne_zero _ hr0
      rw [← h3]; field_simp
    rw [hpw]; ring

/-- The expression with the node `root(W, 2 q)` (the value of `r`) added, with the
factor `0`. -/
def fracShadowG (W : UE) (q : ℕ) (e₀ : UE) : UE := .add e₀ (.mul (.cst 0) (.root (2 * q) W))

lemma fracShadowG_nodes (W : UE) (hW : W.nodes = []) (q : ℕ) (e₀ : UE) (n : UE) :
    n ∈ (fracShadowG W q e₀).nodes ↔ n ∈ e₀.nodes ∨ n = .root (2 * q) W := by
  simp [fracShadowG, UE.nodes, hW]

/-- Node realization for `gradG`: the roots of `W` of order dividing `2 q` by the powers of
`r`, the other nodes by the nodes of `e` they read. -/
noncomputable def fracRhoG {E : Type*} [Field E] (W : UE) (b : Bool) (q : ℕ) (e : TE) (r : E) (ρ : TE → E)
    (n' : UE) : E :=
  match zOrdG W q n' with
  | some k => r ^ (2 * q / k)
  | none =>
    match e.nodes.find? (fun n ↦ decide (gradG W b q n = some (0, n'))) with
    | some n => ρ n
    | none => 0

/-- Validity checks of the graded reading: `a ≠ 0`, `q ≥ 1`, the node `root(V, q)` present when
`q ≥ 2`, injectivity on the nodes, no node read as a root of `W` of order dividing `2 q`,
positive root orders. -/
def fracOKG (W : UE) (b : Bool) (q : ℕ) (a : ℚ) (e : TE) (e₀ : UE) : Bool :=
  (a != 0) && decide (0 < q) &&
    (decide (q = 1) || decide (TE.root q (TE.vAtom b) ∈ e.nodes)) &&
    e.nodes.all (fun n ↦ e.nodes.all fun m ↦
      decide (gradG W b q n = gradG W b q m) → decide (n = m)) &&
    e.nodes.all (fun n ↦ decide (((gradG W b q n).bind fun p ↦
      if p.1 = 0 then zOrdG W q p.2 else none) = none)) &&
    rootsPos e₀ && rootsPos (fracShadowG W q e₀)


/-! ### The radicand `c_b − μ u²` and the reading -/

/-- The radicand `c − μ u²` of `r ^ (2 q)` in the variable `u`. -/
def wP (c μ : ℚ) : UE := .add (.cst c) (.mul (.cst (-μ)) (.mul .x .x))

lemma wP_nodes (c μ : ℚ) : (wP c μ).nodes = [] := by simp [wP, UE.nodes]

lemma wP_val {E : Type*} [Field E] [CharZero E] (U : E) (ρ : UE → E) (c μ : ℚ) :
    UE.val U ρ (wP c μ) = (c : E) + -((μ : E) * (U * U)) := by
  simp [wP, UE.val]

/-- The constant of `V² = c_b − μ U²`: `c` for `U = S` (`b = true`), `μ c` for `U = C`. -/
def cB (c μ : ℚ) (b : Bool) : ℚ := if b then c else μ * c

/-- The factor `σ` of `U′ = σ V`: `a` for `U = S`, `−μ a` for `U = C`. -/
def sB (a μ : ℚ) (b : Bool) : ℚ := if b then a else -(μ * a)

/-- The radicand of the reading `b`. -/
def wB (c μ : ℚ) (b : Bool) : UE := wP (cB c μ b) μ

lemma wB_nodes (c μ : ℚ) (b : Bool) : (wB c μ b).nodes = [] := wP_nodes _ _

/-- **The substituted `UE`** for `u = S` (`b = true`) or `u = C` (`b = false`), with the root `r`
of order `q` of the complementary function, in a pair `S′ = a C`, `C′ = −μ a S`,
`μ S² + C² = c` (`μ = ±1`, `c ≠ 0`): the integrand `σ⁻¹ g(u) r ^ (j − q)`. -/
def fracReadG (c μ : ℚ) (b : Bool) (q : ℕ) (a : ℚ) (e : TE) : Option UE :=
  match gradG (wB c μ b) b q e with
  | some (j, g') =>
    if ((c != 0) && (μ == 1 || μ == -1)) &&
        fracOKG (wB c μ b) b q a e (fracE0G (wB c μ b) (sB a μ b)⁻¹ q j g') then
      some (fracE0G (wB c μ b) (sB a μ b)⁻¹ q j g')
    else none
  | none => none

/-- Decision by the generalized graded reading. -/
def fracPowGG (D : UE → Option Bool) (c μ : ℚ) (b : Bool) (q : ℕ) (a : ℚ) (e : TE) :
    Option Bool :=
  (fracReadG c μ b q a e).bind D

lemma ratCast_memIF {K F : Type*} [Field K] [Field F] [Algebra K F]
    (M : IntermediateField K F) (q : ℚ) : (q : F) ∈ M :=
  SubfieldClass.ratCast_mem M q

section Proofs

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- rescaled derivation and five realization clauses
/-- Core setup of the generalized graded reading: the rescaled derivation `δ = (σ V)⁻¹ d/dx`, the
realization of `fracShadowG W q e₀` in `(E, δ)`, its value, and `σ x` an arctangent of `U/V`
(`μ = 1`) or a logarithm of `U + V` (`μ = −1`) for `δ`. -/
private lemma fracReadG_core (c μ : ℚ) (b : Bool) (q : ℕ) (a : ℚ) (e : TE) (e₀ : UE)
    (hr : fracReadG c μ b q a e = some e₀)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C)
    (hCd : C′ = -((μ : E) * (a : E) * S))
    (hSC : (μ : E) * S ^ 2 + C ^ 2 = (c : E)) (hR : TE.Realizes x S C ρ e) :
    ∃ (U V r φ qq : E) (ρ' : UE → E),
      a ≠ 0 ∧ 0 < q ∧ U = (if b then S else C) ∧ V = (if b then C else S) ∧
      V ≠ 0 ∧ r ^ q = V ∧ φ ≠ 0 ∧
      rootsPos e₀ = true ∧ rootsPos (fracShadowG (wB c μ b) q e₀) = true ∧
      (rescale dE φ).deriv U = 1 ∧
      (∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E)) ∧
      @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) ∧
      @UE.Realizes E _ _ (rescale dE φ) U ρ' (fracShadowG (wB c μ b) q e₀) ∧
      UE.val U ρ' (fracShadowG (wB c μ b) q e₀) = φ * TE.val x S C ρ e ∧
      ρ' (.root (2 * q) (wB c μ b)) = r ∧
      (∀ n ∈ e.nodes, ρ n = r ∨ ∃ n' ∈ (fracShadowG (wB c μ b) q e₀).nodes, ρ' n' = ρ n) ∧
      sB a μ b ≠ 0 ∧
      (qq = if μ = 1 then U * V⁻¹ else U + V) ∧
      (((rescale dE φ).deriv ((sB a μ b : E) * x) =
          (rescale dE φ).deriv qq / (1 + qq ^ 2) ∧ 1 + qq ^ 2 ≠ 0) ∨
        ((rescale dE φ).deriv ((sB a μ b : E) * x) = (rescale dE φ).deriv qq / qq ∧
          qq ≠ 0)) := by
  classical
  unfold fracReadG at hr
  rcases hpv : gradG (wB c μ b) b q e with _ | ⟨j, g'⟩
  · rw [hpv] at hr; cases hr
  simp only [hpv] at hr
  have hok : (((c != 0) && (μ == 1 || μ == -1)) &&
      fracOKG (wB c μ b) b q a e (fracE0G (wB c μ b) (sB a μ b)⁻¹ q j g')) = true := by
    by_contra hnot
    rw [if_neg hnot] at hr; cases hr
  rw [if_pos hok] at hr
  obtain rfl := Option.some.inj hr
  set W : UE := wB c μ b with hWdef
  have hW : W.nodes = [] := wB_nodes c μ b
  set e₀ : UE := fracE0G W (sB a μ b)⁻¹ q j g' with he₀
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hc0b, hμb⟩, hok⟩ := hok
  have hc0 : c ≠ 0 := by simpa using hc0b
  have hμ : μ = 1 ∨ μ = -1 := by simpa using hμb
  simp only [fracOKG, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨ha0, hq0⟩, hspn⟩, hinj⟩, hnat⟩, hroots0⟩, hroots1⟩ := hok
  have haE0 : (a : E) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  have hμμ : (μ : E) * (μ : E) = 1 := by rcases hμ with h | h <;> simp [h]
  have hμ0 : (μ : E) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hμμ; exact zero_ne_one hμμ
  set U : E := if b then S else C with hU
  set V : E := if b then C else S with hV
  set σ : ℚ := sB a μ b with hσ
  set cb : ℚ := cB c μ b with hcb
  have hσE : (σ : E) = if b then (a : E) else -((μ : E) * (a : E)) := by
    rw [hσ, sB]; cases b <;> simp
  have hcbE : (cb : E) = if b then (c : E) else (μ : E) * (c : E) := by
    rw [hcb, cB]; cases b <;> simp
  have hσ0 : (σ : E) ≠ 0 := by
    rw [hσE]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, neg_eq_zero]
      exact mul_ne_zero hμ0 haE0
    · simpa using haE0
  have hσ0' : σ ≠ 0 := fun h0 ↦ hσ0 (by rw [h0, Rat.cast_zero])
  have hcb0 : (cb : E) ≠ 0 := by
    have hcE : (c : E) ≠ 0 := Rat.cast_ne_zero.mpr hc0
    rw [hcbE]; cases b
    · simpa using mul_ne_zero hμ0 hcE
    · simpa using hcE
  have hU' : U′ = (σ : E) * V := by
    rw [hU, hV, hσE]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hCd]; ring
    · simp only [↓reduceIte, hS]
  have hV' : V′ = -((μ : E) * (σ : E) * U) := by
    rw [hU, hV, hσE]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hS]
      linear_combination (-(a : E) * C) * hμμ
    · simp only [↓reduceIte, hCd]
  have hUV : V ^ 2 = (cb : E) - (μ : E) * U ^ 2 := by
    rw [hU, hV, hcbE]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linear_combination (μ : E) * hSC - S ^ 2 * hμμ
    · simp only [↓reduceIte]
      linear_combination hSC
  have hV0 : V ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have h1 : (μ : E) * σ * U = 0 := by rw [← neg_eq_zero, ← hV', h0, map_zero]
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (mul_ne_zero hμ0 hσ0)
      · exact h
    apply hcb0
    have h2 := hUV
    rw [h0, hU0] at h2
    linear_combination -h2
  set φ : E := ((σ : E) * V)⁻¹ with hφ
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero (mul_ne_zero hσ0 hV0)
  have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun _ ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [deriv_algebraMap k, hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
  have hDU : (rescale dE φ).deriv U = 1 := by rw [hd, hU', hφ]; field_simp
  have hσ' : ((σ : ℚ) : E)′ = 0 := Differential.deriv_ratCast_L σ
  have hdx : (rescale dE φ).deriv ((σ : E) * x) = V⁻¹ := by
    rw [hd, Derivation.leibniz, hσ', hx]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, hφ]
    field_simp
  -- the root `r` of `V`
  set r : E := if 2 ≤ q then ρ (.root q (TE.vAtom b)) else V with hr
  have hspR : 2 ≤ q → ρ (.root q (TE.vAtom b)) = r := fun h2 ↦ by rw [hr, if_pos h2]
  have hrq : r ^ q = V := by
    by_cases h2 : 2 ≤ q
    · have hmem : TE.root q (TE.vAtom b) ∈ e.nodes := by
        rcases hspn with h1 | h1
        · omega
        · exact h1
      have := hR.1 q (TE.vAtom b) hmem
      rw [hr, if_pos h2, this, hV]
      cases b <;> rfl
    · have hq1 : q = 1 := by omega
      rw [hr, if_neg h2, hq1, pow_one]
  have hr0 : r ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hq0)] at hrq; exact hV0 hrq.symm
  set ρ' : UE → E := fracRhoG W b q e r ρ with hρ'
  have hr2 : r ^ (2 * q) = UE.val U ρ' W := by
    rw [hWdef, wB, wP_val, mul_comm, pow_mul, hrq, hUV, hcb]; ring
  have hρ'z : ∀ k : ℕ, k ∣ 2 * q → ρ' (.root k W) = r ^ (2 * q / k) := by
    intro k hk
    simp only [hρ', fracRhoG, zOrdG_root hk]
  have hρ'w : ρ' (.root (2 * q) W) = r := by
    rw [hρ'z _ dvd_rfl, Nat.div_self (by omega), pow_one]
  have h2q0 : 2 * q ≠ 0 := by omega
  have hρ'zn : ∀ s : ℕ, ρ' (zNodeG W q s) = r ^ Nat.gcd s (2 * q) := by
    intro s
    have hd1 : 2 * q / Nat.gcd s (2 * q) ∣ 2 * q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    rw [zNodeG, hρ'z _ hd1, Nat.div_div_self (Nat.gcd_dvd_right _ _) h2q0]
  have hρ'n : ∀ n ∈ e.nodes, ∀ n', gradG W b q n = some (0, n') → ρ' n' = ρ n := by
    intro n hn n' hsn
    have hz : zOrdG W q n' = none := by
      have := hnat n hn
      rw [hsn] at this
      simpa using this
    have hfind : (e.nodes.find? fun m ↦ decide (gradG W b q m = some (0, n'))).isSome := by
      rw [List.find?_isSome]; exact ⟨n, hn, by simp [hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    have hmm := List.mem_of_find?_eq_some hm
    have hsm : gradG W b q m = some (0, n') := by simpa using List.find?_some hm
    have hmn : m = n := hinj m hmm n hn (by rw [hsm, hsn])
    simp only [hρ', fracRhoG, hz, hm, hmn]
  have hvsub : ∀ m : TE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ jm m', gradG W b q m = some (jm, m') →
      TE.val x S C ρ m = r ^ jm * UE.val U ρ' m' := fun m hm jm m' hs ↦
    gradG_val x S C ρ ρ' W b q r hr0 hr2 hrq hspR m jm m' hs
      fun n hn n' hsn ↦ hρ'n n (hm n hn) n' hsn
  have harg : ∀ (f : TE → TE) (m : TE), (∀ s ∈ m.nodes, s ∈ (f m).nodes) → f m ∈ e.nodes →
      ∀ s ∈ m.nodes, s ∈ e.nodes := fun f m hf hn s hs ↦ TE.nodes_sub e _ hn s (hf s hs)
  have hval0 : UE.val U ρ' e₀ = φ * TE.val x S C ρ e := by
    rw [he₀, fracE0G_val W (sB a μ b)⁻¹ q j g' U r ρ' hr0 hρ'zn,
      hvsub e (fun _ hs ↦ hs) j g' hpv, hφ, hrq]
    rw [← hσ]
    push_cast
    field_simp
  have hval1 : UE.val U ρ' (fracShadowG W q e₀) = φ * TE.val x S C ρ e := by
    simp only [fracShadowG, UE.val, Rat.cast_zero, zero_mul, add_zero, hval0]
  have hcls : ∀ n' ∈ (fracShadowG W q e₀).nodes,
      (∃ k, k ∣ 2 * q ∧ n' = .root k W) ∨
        ∃ n ∈ e.nodes, gradG W b q n = some (0, n') := by
    intro n' hn'
    rcases (fracShadowG_nodes W hW q e₀ n').mp hn' with h1 | h1
    · rcases fracE0G_nodes W hW (sB a μ b)⁻¹ q j g' n' h1 with h2 | ⟨s, h2⟩
      · exact Or.inr (gradG_nodes W hW b q e j g' hpv n' h2)
      · exact Or.inl ⟨_, Nat.div_dvd_of_dvd (Nat.gcd_dvd_right s (2 * q)), h2⟩
    · exact Or.inl ⟨_, dvd_rfl, h1⟩
  have hR₁ : @UE.Realizes E _ _ (rescale dE φ) U ρ' (fracShadowG W q e₀) := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun c hn hcq P hP ↦ ?_⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · simp only [UE.root.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        rw [hρ'z k hk₀, ← pow_mul, Nat.div_mul_cancel hk₀, hr2]
      · obtain ⟨m, rfl, hm₀⟩ := (gradG_node hq0 hsn).2.1 k a' rfl
        have hv := hvsub m (harg (TE.root k) m
          (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv]; exact hRr k m hn
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradG_node hq0 hsn).2.2.1 a' rfl
        have hv := hvsub m (harg TE.exp m (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRe m hn; exact ⟨by rw [h1]; ring, h2⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradG_node hq0 hsn).2.2.2.1 a' rfl
        have hv := hvsub m (harg TE.log m (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRl m hn; exact ⟨by rw [h1]; ring, h2⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradG_node hq0 hsn).2.2.2.2 a' rfl
        have hv := hvsub m (harg TE.atan m (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRa m hn; exact ⟨by rw [h1]; ring, h2⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradG_node hq0 hsn).2.2.2.1 _ rfl
        obtain rfl := (gradG_node hq0 hm₀).1 c rfl
        rw [hρ'n _ hn _ hsn]; exact hRt c hn hcq P hP
  -- `σ x` over the field of the reading
  have hdV : (rescale dE φ).deriv V = -((μ : E) * U * V⁻¹) := by
    rw [hd, hV', hφ]; field_simp
  have hxstep : ((rescale dE φ).deriv ((σ : E) * x) =
        (rescale dE φ).deriv (if μ = 1 then U * V⁻¹ else U + V) /
          (1 + (if μ = 1 then U * V⁻¹ else U + V) ^ 2) ∧
        1 + (if μ = 1 then U * V⁻¹ else U + V) ^ 2 ≠ 0) ∨
      ((rescale dE φ).deriv ((σ : E) * x) =
        (rescale dE φ).deriv (if μ = 1 then U * V⁻¹ else U + V) /
          (if μ = 1 then U * V⁻¹ else U + V) ∧
        (if μ = 1 then U * V⁻¹ else U + V) ≠ 0) := by
    rcases hμ with h1 | h1
    · left
      have hμE : (μ : E) = 1 := by rw [h1, Rat.cast_one]
      rw [if_pos h1]
      have h1q : 1 + (U * V⁻¹) ^ 2 = (cb : E) * (V ^ 2)⁻¹ := by
        field_simp; linear_combination hUV - U ^ 2 * hμE
      have hdq : (rescale dE φ).deriv (U * V⁻¹) = (cb : E) * (V ^ 3)⁻¹ := by
        have hl : (rescale dE φ).deriv (U * V⁻¹) =
            (rescale dE φ).deriv U * V⁻¹ + U * (-((rescale dE φ).deriv V) / V ^ 2) := by
          rw [Derivation.leibniz, Derivation.leibniz_inv]
          simp only [smul_eq_mul]; ring
        rw [hl, hDU, hdV, hμE]
        field_simp
        linear_combination hUV - U ^ 2 * hμE
      refine ⟨?_, ?_⟩
      · rw [hdx, hdq, h1q]; field_simp
      · rw [h1q]; exact mul_ne_zero hcb0 (inv_ne_zero (pow_ne_zero 2 hV0))
    · right
      have hμE : (μ : E) = -1 := by rw [h1]; push_cast; ring
      have hμ1 : ¬ μ = 1 := by rw [h1]; norm_num
      rw [if_neg hμ1]
      have hUV0 : U + V ≠ 0 := by
        intro h0
        have hVU : V = -U := by linear_combination h0
        apply hcb0
        have h2 := hUV
        rw [hVU, hμE] at h2
        linear_combination -h2
      refine ⟨?_, hUV0⟩
      rw [hdx, map_add, hDU, hdV, hμE]
      field_simp
      ring
  refine ⟨U, V, r, φ, (if μ = 1 then U * V⁻¹ else U + V), ρ', ha0, hq0, rfl, rfl, hV0, hrq, hφ0,
    hroots0, hroots1, hDU, hconst', hDA, hR₁, hval1, hρ'w, fun n hn ↦ ?_, hσ0', rfl, hxstep⟩
  rcases gradG_nodes_fwd W hW b q e j g' hpv n hn with ⟨rfl, h2⟩ | ⟨n', hsn, hn'⟩
  · exact Or.inl (hspR h2)
  · exact Or.inr ⟨n', (fracShadowG_nodes W hW q e₀ n').mpr
      (Or.inl (fracE0G_nodes_g W (sB a μ b)⁻¹ q j g' n' hn')), hρ'n n hn n' hsn⟩

set_option maxHeartbeats 6400000 in
-- two subfield steps (root, then arctangent or logarithm) under the rescaled derivation
/-- **`fracPowGG` is unconditionally correct** (`ans = true ↔ HasElementaryIntegral`) in every
differential field generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = a C`,
`C′ = −μ a S`, `μ S² + C² = c` (`μ = 1`: `S = √c sin(a x + b)`, `C = √c cos(a x + b)`;
`μ = −1`, `c = 1`: `S = sinh(a x + b)`, `C = cosh(a x + b)`), and the values of the nodes: the
field of the reading in `U = S` or `C`, then `r` (a root of order `2 q` of `c_b − μ U²`), then
`σ x` (an arctangent of `U / V` when `μ = 1`, a logarithm of `U + V` when `μ = −1`). -/
theorem fracPowGG_spec {D : UE → Option Bool} (hD : UOK D) (c μ : ℚ) (b : Bool) (q : ℕ)
    (a : ℚ) (e : TE) (ans : Bool) (h : fracPowGG D c μ b q a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C)
    (hCd : C′ = -((μ : E) * (a : E) * S)) (hSC : (μ : E) * S ^ 2 + C ^ 2 = (c : E))
    (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  obtain ⟨e₀, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨U, V, r, φ, qq, ρ', ha0, hq0, hU, hV, hV0, hrq, hφ0, hroots0, hroots1, hDU, hconst',
    hDA, hR₁, hval1, hρ'w, hfwd, hσ0, hqq, hxstep⟩ :=
    fracReadG_core c μ b q a e e₀ hr hC hconst x S C ρ hx hS hCd hSC hR
  set W : UE := wB c μ b with hWdef
  have hW : W.nodes = [] := wB_nodes c μ b
  set e₁ : UE := fracShadowG W q e₀ with he₁
  set wN : UE := .root (2 * q) W with hwN
  have hn1 : ∀ n', n' ∈ e₁.nodes ↔ n' ∈ e₀.nodes ∨ n' = wN := fracShadowG_nodes W hW q e₀
  have hD₁ : UOK (fun m ↦ if m = e₁ then some ans else none) := by
    intro m ans' hm K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ₁ hx' hR' hG'
    dsimp only at hm
    split_ifs at hm with hme; subst hme
    obtain rfl := Option.some.inj hm
    have hv : UE.val x' ρ₁ e₁ = UE.val x' ρ₁ e₀ := by simp [he₁, fracShadowG, UE.val]
    rw [hv]
    have hsub0 : ∀ n ∈ e₀.nodes, n ∈ e₁.nodes := fun n hn ↦ (hn1 n).mpr (Or.inl hn)
    have hrt : ρ₁ wN ^ (2 * q) = UE.val x' ρ₁ W :=
      hR'.1 (2 * q) W ((hn1 wN).mpr (Or.inr rfl))
    have hxM : x' ∈ adjoin K' (insert x' (ρ₁ '' {s | s ∈ e₀.nodes})) :=
      subset_adjoin K' _ (Or.inl rfl)
    have hWM : UE.val x' ρ₁ W ∈ adjoin K' (insert x' (ρ₁ '' {s | s ∈ e₀.nodes})) := by
      rw [hWdef, wB, wP_val]
      exact add_mem (ratCast_memIF _ _) (neg_mem (mul_mem (ratCast_memIF _ _) (mul_mem hxM hxM)))
    refine subG_spec e₀ ans (hD e₀ ans hans) hroots0 hC' hc' x' ρ₁ hx'
      (realizes_mono hsub0 hR') (ρ₁ wN) (UE.val x' ρ₁ W) hWM
      (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2 * q, by omega, hrt⟩) (fun z ↦ ?_)
    refine (adjoin_le_iff.mpr ?_) (hG' z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin K' _ (Or.inr (Or.inl rfl))
    · rcases (hn1 n).mp hn with hn | rfl
      · exact subset_adjoin K' _ (Or.inr (Or.inr ⟨n, hn, rfl⟩))
      · exact subset_adjoin K' _ (Or.inl rfl)
  have hrM : r ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [← hρ'w]; exact subset_adjoin Kc _ (Or.inr ⟨wN, (hn1 _).mpr (Or.inr rfl), rfl⟩)
  have hVM : V ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [← hrq]; exact pow_mem hrM q
  have hUM : U ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) :=
    subset_adjoin Kc _ (Or.inl rfl)
  have hqM : qq ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [hqq]
    split_ifs
    · exact mul_mem hUM (inv_mem hVM)
    · exact add_mem hUM hVM
  have hθ : ((rescale dE φ).deriv ((sB a μ b : E) * x) =
        (rescale dE φ).deriv qq / (1 + qq ^ 2) ∧ 1 + qq ^ 2 ≠ 0) ∨
      ((rescale dE φ).deriv ((sB a μ b : E) * x) = (rescale dE φ).deriv qq / qq ∧ qq ≠ 0) :=
    hxstep
  have key := @subG_spec Kc E _ _ _ _ (rescale dE φ) hDA _ _ e₁ ans
    (hD₁ e₁ ans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)) hroots1 hC hconst' U ρ' hDU hR₁
    ((sB a μ b : E) * x) qq hqM
    (by
      rcases hθ with hθ | hθ
      · exact Or.inr <| Or.inr <| Or.inl hθ
      · exact Or.inr <| Or.inl hθ)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      set M := adjoin Kc (insert ((sB a μ b : E) * x) (insert U (ρ' '' {s | s ∈ e₁.nodes})))
      have hwM : (sB a μ b : E) * x ∈ M := subset_adjoin Kc _ (Or.inl rfl)
      have hU2 : U ∈ M := subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hr2M : r ∈ M := by
        rw [← hρ'w]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨wN, (hn1 _).mpr (Or.inr rfl), rfl⟩))
      have hV2 : V ∈ M := by rw [← hrq]; exact pow_mem hr2M q
      intro w hw
      rcases hw with hw | hw | hw | ⟨n, hn, rfl⟩
      · rw [hw]
        have hmem : algebraMap Kc E ((sB a μ b)⁻¹ : ℚ) * ((sB a μ b : E) * x) ∈ M :=
          mul_mem (IntermediateField.algebraMap_mem M ((sB a μ b)⁻¹ : ℚ)) hwM
        have hxa : algebraMap Kc E ((sB a μ b)⁻¹ : ℚ) * ((sB a μ b : E) * x) = x := by
          rw [map_ratCast]; push_cast; field_simp [Rat.cast_ne_zero.mpr hσ0]
        rwa [hxa] at hmem
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hV; rwa [← hV]
        · simp only [↓reduceIte] at hU; rwa [← hU]
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU; rwa [← hU]
        · simp only [↓reduceIte] at hV; rwa [← hV]
      · rcases hfwd n hn with hρr | ⟨n', hn', hρeq⟩
        · change ρ n ∈ M
          rw [hρr]; exact hr2M
        · change ρ n ∈ M
          rw [← hρeq]
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', hn', rfl⟩)))
  rw [hval1] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE φ _ hφ0)

end Proofs

/-- **The generalized fractional-power decider**: the graded reading in `u = S` (`b = true`) or
`u = C` (`b = false`) for a pair `S′ = a C`, `C′ = −μ a S`, `μ S² + C² = c`, with the root of order
`q` of the complementary function, then a184's `fracPowUD`. -/
def fracPowGen (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (c μ : ℚ) (b : Bool) (q : ℕ)
    (a : ℚ) (e : TE) : Option Bool :=
  fracPowGG (fracPowUD search cert) c μ b q a e

/-- **`fracPowGen` is unconditionally correct**, for every search and every certificate
function: hyperbolic pairs (`μ = −1`, `c = 1`: `sinh`, `cosh`) and scaled trigonometric pairs
(`μ = 1`: `α sin θ + β cos θ`, `α cos θ − β sin θ`, `c = α² + β²`). -/
theorem fracPowGen_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (c μ : ℚ) (b : Bool) (q : ℕ) (a : ℚ) (e : TE) (ans : Bool)
    (h : fracPowGen search cert c μ b q a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C)
    (hCd : C′ = -((μ : E) * (a : E) * S)) (hSC : (μ : E) * S ^ 2 + C ^ 2 = (c : E))
    (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  fracPowGG_spec (fracPowUD_ok search cert) c μ b q a e ans h hC hconst x S C ρ hx hS hCd hSC
    hR hG

end Uni
