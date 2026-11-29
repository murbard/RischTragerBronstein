import RischTragerBronstein.Mixed.UnifiedRadNorm

/-!
# Trigonometric expressions in `tan x`: the variable `t = tan x`

`TE` expressions in which `sin x`, `cos x` occur only through `sin x/cos x`, `cos x/sin x`,
`sin² x`, `cos² x`, `sin x cos x` (`∛(tan x)`, `√(tan x)/(1 + tan x)`, `log(1 + tan² x)`) are
rational in `t = tan x = S/C`: `S/C = t`, `C² = 1/(1 + t²)`, `S² = t²/(1 + t²)`,
`S C = t/(1 + t²)`. With the derivation `D = C² d/dx` we have `D t = 1` and
`D x = C² = D t/(1 + t²)`: `x` is an arctangent of `t`. The reading `tanSig` (no `x` outside
the trigonometric functions) times `dx/dt = 1/(1 + t²)` is a unified expression `e₁` in `t`.

The field of the integrand is `N(C)(x)` with `N` the field of `e₁`: `C` is a square root
(`C² = 1/(1 + t²) ∈ N`) and `x` an arctangent over `N(C)`. Both are elementary, so the decision
in `N` is the decision in the field (`subG_spec` twice: the outer step for the arctangent `x`
over the field of `e₀ = e₁ + 0 · √(1/(1 + t²))`, the inner step for the root `C` over `N`).

`∫ ∛(tan x) dx` is `∫ ∛t/(1 + t²) dt`, a radical of a squarefree polynomial: in `u = tan(x/2)`
the radicand would be `2u(1 − u²)²/(1 − u²)³`, of mixed multiplicities and genus `2`.

`tDecTanG_spec`: for any decision function `D` with the correctness statement of `uDecideS_spec`;
`tDecTan_spec` (`D = uDecideS`), `tDecTanX_spec` (`D = uDecideX`: `uDecideS`, then the radical
normalized).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open TE

/-- The products of two of `sin x`, `cos x`, `1/sin x`, `1/cos x` that are rational in `t`
(always a product in the image). -/
def tanPat : TE → TE → Option UE
  | .sin, .inv .cos => some (.mul (.cst 1) .x)
  | .cos, .inv .sin => some (.mul (.cst 1) (.inv .x))
  | .sin, .sin => some (.mul (.mul .x .x) (.inv onePlusSq))
  | .cos, .cos => some (.mul (.cst 1) (.inv onePlusSq))
  | .sin, .cos => some (.mul .x (.inv onePlusSq))
  | .cos, .sin => some (.mul .x (.inv onePlusSq))
  | _, _ => none

/-- **The reading in `t = tan x`.** -/
def tanSig : TE → Option UE
  | .x => none
  | .cst q => some (.cst q)
  | .add a b => (tanSig a).bind fun a' ↦ (tanSig b).map fun b' ↦ .add a' b'
  | .mul a b =>
    match tanPat a b with
    | some r => some r
    | none => (tanSig a).bind fun a' ↦ (tanSig b).map fun b' ↦ .mul a' b'
  | .neg a => (tanSig a).map .neg
  | .inv a => (tanSig a).map .inv
  | .sin => none
  | .cos => none
  | .root n a => (tanSig a).map (.root n)
  | .exp a => (tanSig a).map .exp
  | .log a => (tanSig a).map .log
  | .atan a => (tanSig a).map .atan

lemma tanPat_shape {a b : TE} {r : UE} (h : tanPat a b = some r) :
    r.nodes = [] ∧ a.nodes = [] ∧ b.nodes = [] ∧ ∃ u v, r = .mul u v := by
  unfold tanPat at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [UE.nodes, TE.nodes, onePlusSq]

lemma tanSig_mul {a b : TE} {m' : UE} (h : tanSig (.mul a b) = some m') :
    ∃ u v, m' = .mul u v := by
  simp only [tanSig] at h
  rcases hp : tanPat a b with _ | r
  · rw [hp] at h
    obtain ⟨a', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, _, rfl⟩
  · rw [hp] at h
    obtain rfl := Option.some.inj h
    exact (tanPat_shape hp).2.2.2

/-- The nodes of the image are images of nodes. -/
lemma tanSig_nodes : ∀ (m : TE) (m' : UE), tanSig m = some m' →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, tanSig n = some n'
  | .x, m', h, n', hn => by simp [tanSig] at h
  | .sin, m', h, n', hn => by simp [tanSig] at h
  | .cos, m', h, n', hn => by simp [tanSig] at h
  | .cst q, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hn
  | .add a b, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := tanSig_nodes a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := tanSig_nodes b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a b, m', h, n', hn => by
    simp only [tanSig] at h
    rcases hp : tanPat a b with _ | r
    · rw [hp] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := tanSig_nodes a a' ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := tanSig_nodes b b' hb n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rw [hp] at h
      obtain rfl := Option.some.inj h
      rw [(tanPat_shape hp).1] at hn
      cases hn
  | .neg a, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact tanSig_nodes a a' ha n' hn
  | .inv a, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact tanSig_nodes a a' ha n' hn
  | .root k a, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := tanSig_nodes a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.root k a, by simp [TE.nodes], by simp [tanSig, ha]⟩
  | .exp a, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := tanSig_nodes a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.exp a, by simp [TE.nodes], by simp [tanSig, ha]⟩
  | .log a, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := tanSig_nodes a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.log a, by simp [TE.nodes], by simp [tanSig, ha]⟩
  | .atan a, m', h, n', hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := tanSig_nodes a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.atan a, by simp [TE.nodes], by simp [tanSig, ha]⟩

/-- Every node has an image, which is a node of the image. -/
lemma tanSig_nodes_fwd : ∀ (m : TE) (m' : UE), tanSig m = some m' →
    ∀ n ∈ m.nodes, ∃ n', tanSig n = some n' ∧ n' ∈ m'.nodes
  | .x, _, _, n, hn => by simp [TE.nodes] at hn
  | .cst _, _, _, n, hn => by simp [TE.nodes] at hn
  | .sin, _, _, n, hn => by simp [TE.nodes] at hn
  | .cos, _, _, n, hn => by simp [TE.nodes] at hn
  | .add a b, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd b b' hb n hn
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a b, m', h, n, hn => by
    simp only [tanSig] at h
    rcases hp : tanPat a b with _ | r
    · rw [hp] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd a a' ha n hn
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd b b' hb n hn
        exact ⟨n', h1, List.mem_append_right _ h2⟩
    · obtain ⟨-, ha0, hb0, -⟩ := tanPat_shape hp
      simp only [TE.nodes, ha0, hb0, List.nil_append] at hn
      cases hn
  | .neg a, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact tanSig_nodes_fwd a a' ha n hn
  | .inv a, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact tanSig_nodes_fwd a a' ha n hn
  | .root k a, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.root k a', by simp [tanSig, ha], by simp [UE.nodes]⟩
  | .exp a, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.exp a', by simp [tanSig, ha], by simp [UE.nodes]⟩
  | .log a, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.log a', by simp [tanSig, ha], by simp [UE.nodes]⟩
  | .atan a, m', h, n, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := tanSig_nodes_fwd a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.atan a', by simp [tanSig, ha], by simp [UE.nodes]⟩

/-- The inversion of the reading on a node: the node is the node of the same kind of a term
read as the argument. -/
lemma tanSig_node {m : TE} {m' : UE} (h : tanSig m = some m') :
    (∀ c : ℚ, m' = .cst c → m = .cst c) ∧
    (∀ k a', m' = .root k a' → ∃ a, m = .root k a ∧ tanSig a = some a') ∧
    (∀ a', m' = .exp a' → ∃ a, m = .exp a ∧ tanSig a = some a') ∧
    (∀ a', m' = .log a' → ∃ a, m = .log a ∧ tanSig a = some a') ∧
    (∀ a', m' = .atan a' → ∃ a, m = .atan a ∧ tanSig a = some a') := by
  cases m with
  | x => simp [tanSig] at h
  | sin => simp [tanSig] at h
  | cos => simp [tanSig] at h
  | cst q =>
    obtain rfl := Option.some.inj h
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
    rfl
  | add a b =>
    simp only [tanSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | mul a b =>
    obtain ⟨u, v, rfl⟩ := tanSig_mul h
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | neg a =>
    simp only [tanSig] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | inv a =>
    simp only [tanSig] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | root n a =>
    simp only [tanSig] at h
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun k a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    exact ⟨_, rfl, ha₀⟩
  | exp a =>
    simp only [tanSig] at h
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun k a' hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    exact ⟨_, rfl, ha₀⟩
  | log a =>
    simp only [tanSig] at h
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun k a' hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    exact ⟨_, rfl, ha₀⟩
  | atan a =>
    simp only [tanSig] at h
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨fun c hc ↦ ?_, fun k a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_⟩ <;>
      try cases hc
    exact ⟨_, rfl, ha₀⟩

section Val

variable {E : Type*} [Field E] [CharZero E] (x S C t : E) (ρ : TE → E) (ρ' : UE → E)

lemma tanPat_val (hC0 : C ≠ 0) (ht : t * C = S) (h1 : (1 + t * t) * (C * C) = 1) :
    ∀ (a b : TE) (r : UE), tanPat a b = some r →
      UE.val t ρ' r = TE.val x S C ρ a * TE.val x S C ρ b := by
  intro a b r h
  have hinv : (1 + t * t)⁻¹ = C * C := (eq_inv_of_mul_eq_one_right h1).symm
  unfold tanPat at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [UE.val, TE.val, onePlusSq, Rat.cast_one, one_mul, hinv]
  · rw [← ht]; field_simp
  · by_cases hS : S = 0
    · have h0 : t = 0 := by
        rw [← mul_right_inj' hC0, mul_zero, mul_comm, ht, hS]
      rw [hS, h0, inv_zero, mul_zero]
    · have h0 : t ≠ 0 := fun h0 ↦ hS (by rw [← ht, h0, zero_mul])
      rw [← ht]; field_simp
  · rw [← ht]; ring
  · rw [← ht]; ring
  · rw [← ht]; ring

lemma tanSig_val (hC0 : C ≠ 0) (ht : t * C = S) (h1 : (1 + t * t) * (C * C) = 1) :
    ∀ (m : TE) (m' : UE), tanSig m = some m' →
      (∀ n ∈ m.nodes, ∀ n', tanSig n = some n' → ρ' n' = ρ n) →
      UE.val t ρ' m' = TE.val x S C ρ m
  | .x, m', h, _ => by simp [tanSig] at h
  | .sin, m', h, _ => by simp [tanSig] at h
  | .cos, m', h, _ => by simp [tanSig] at h
  | .cst q, m', h, _ => by obtain rfl := Option.some.inj h; rfl
  | .add a b, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, TE.val,
      tanSig_val hC0 ht h1 a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      tanSig_val hC0 ht h1 b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, m', h, hn => by
    simp only [tanSig] at h
    rcases hp : tanPat a b with _ | r
    · rw [hp] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, TE.val,
        tanSig_val hC0 ht h1 a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
        tanSig_val hC0 ht h1 b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
    · rw [hp] at h
      obtain rfl := Option.some.inj h
      exact tanPat_val x S C t ρ ρ' hC0 ht h1 a b r hp
  | .neg a, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, TE.val, tanSig_val hC0 ht h1 a a' ha hn]
  | .inv a, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, TE.val, tanSig_val hC0 ht h1 a a' ha hn]
  | .root k a, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [TE.nodes]) _ (by simp [tanSig, ha])
  | .exp a, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [TE.nodes]) _ (by simp [tanSig, ha])
  | .log a, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [TE.nodes]) _ (by simp [tanSig, ha])
  | .atan a, m', h, hn => by
    simp only [tanSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [TE.nodes]) _ (by simp [tanSig, ha])

end Val

/-- `dx/dt = 1/(1 + t²)`. -/
def dxdt : UE := .inv onePlusSq

/-- `√(1/(1 + t²))`: the node whose value is `cos x`. -/
def wU : UE := .root 2 (.inv onePlusSq)

/-- The expression in `t`: `e(t)/(1 + t²)`. -/
def tanE (e' : UE) : UE := .mul dxdt e'

/-- The same value, with the node `wU` (a root generator over the field of `tanE e'`). -/
def tanE0 (e' : UE) : UE := .add (tanE e') (.mul (.cst 0) wU)

lemma tanE_nodes (e' : UE) : (tanE e').nodes = e'.nodes := by
  simp [tanE, dxdt, onePlusSq, UE.nodes]

lemma tanE0_nodes (e' : UE) : (tanE0 e').nodes = e'.nodes ++ [wU] := by
  simp [tanE0, tanE, dxdt, wU, onePlusSq, UE.nodes]

/-- The values of the nodes of the image: `wU ↦ C`, the image of a node ↦ its value. -/
noncomputable def tanRho {E : Type*} [Field E] (e : TE) (C : E) (ρ : TE → E) (n' : UE) : E :=
  if n' = wU then C
  else match e.nodes.find? (fun n ↦ decide (tanSig n = some n')) with
    | some n => ρ n
    | none => 0

/-- The checks: the reading is injective on the nodes, no node is read as `wU`, the roots have a
positive order. -/
def tanOK (e : TE) (e' : UE) : Bool :=
  e.nodes.all (fun n ↦ e.nodes.all fun m ↦ decide (tanSig n = tanSig m) → decide (n = m)) &&
    e.nodes.all (fun n ↦ decide (tanSig n ≠ some wU)) && rootsPos (tanE0 e') &&
    rootsPos (tanE e')

/-- **The decision of an expression in `tan x`**, read in `t = tan x`, by a decision function `D`
of unified expressions. -/
def tDecTanG (D : UE → Option Bool) (e : TE) : Option Bool :=
  (tanSig e).bind fun e' ↦ if tanOK e e' then D (tanE e') else none

/-- `tDecTanG` with `uDecideS`. -/
def tDecTan (search : (α : Type) → (UCert → Option α) → Option α) (e : TE) : Option Bool :=
  tDecTanG (uDecideS search) e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation, two subfields
/-- **`tDecTanG` is correct** for a correct decision function `D`: in every differential field
generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = C`, `C′ = −S`,
`S² + C² = 1`, and the values of the nodes. -/
theorem tDecTanG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : TE) (ans : Bool) (h : tDecTanG D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  unfold tDecTanG at h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [tanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hinj, hnw⟩, hroots0⟩, hroots1⟩ := hok
  -- `C ≠ 0`, `t = S/C`
  have hC0 : C ≠ 0 := by
    intro h0
    have hs0 : S = 0 := by
      have h2 := hCd
      rw [h0, Derivation.map_zero] at h2
      exact neg_eq_zero.mp h2.symm
    rw [h0, hs0] at hSC
    norm_num at hSC
  obtain ⟨t, htd⟩ : ∃ t : E, t = S / C := ⟨_, rfl⟩
  have ht : t * C = S := by rw [htd]; field_simp
  have h1 : (1 + t * t) * (C * C) = 1 := by
    rw [htd]; field_simp; linear_combination hSC
  have h1t0 : 1 + t * t ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hinv : (1 + t * t)⁻¹ = C * C := (eq_inv_of_mul_eq_one_right h1).symm
  have ht' : t′ = (C * C)⁻¹ := by
    rw [htd, Derivation.leibniz_div, hS, hCd]
    simp only [smul_eq_mul]
    field_simp
    linear_combination hSC
  -- the rescaled derivation `D = C² d/dx`
  obtain ⟨c, hc⟩ : ∃ c : E, c = C * C := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero hC0 hC0
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hDt : (rescale dE c).deriv t = 1 := by rw [hd, ht', hc, mul_inv_cancel₀ (by
    rw [← hc]; exact hc0)]
  have hatanD : (rescale dE c).deriv x = (rescale dE c).deriv t / (1 + t ^ 2) := by
    rw [hDt, hd, hx, mul_one, hc, sq, one_div, hinv]
  -- the values of the nodes of the image
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = tanRho e C ρ := ⟨_, rfl⟩
  have hρ'w : ρ' wU = C := by rw [hρ', tanRho, if_pos rfl]
  have hρ'n : ∀ n ∈ e.nodes, ∀ n', tanSig n = some n' → ρ' n' = ρ n := by
    intro n hn n' hsn
    have hne : n' ≠ wU := fun h0 ↦ hnw n hn (by rw [hsn, h0])
    rw [hρ', tanRho, if_neg hne]
    have hfind : (e.nodes.find? fun m ↦ decide (tanSig m = some n')).isSome := by
      rw [List.find?_isSome]
      exact ⟨n, hn, by simp [hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    rw [hm]
    have hmm := List.mem_of_find?_eq_some hm
    have hsm : tanSig m = some n' := by simpa using List.find?_some hm
    have := hinj m hmm n hn (by rw [hsm, hsn])
    rw [this]
  have hvsub : ∀ m : TE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ m', tanSig m = some m' →
      UE.val t ρ' m' = TE.val x S C ρ m := fun m hm m' hs ↦
    tanSig_val x S C t ρ ρ' hC0 ht h1 m m' hs fun n hn n' hsn ↦ hρ'n n (hm n hn) n' hsn
  have harg : ∀ (f : TE → TE) (a : TE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ e.nodes →
      ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦ TE.nodes_sub e _ hn s (hf s hs)
  -- the new expressions
  have hn0 : ∀ n' ∈ (tanE0 e').nodes, n' = wU ∨ ∃ n ∈ e.nodes, tanSig n = some n' := by
    intro n' hn'
    rw [tanE0_nodes] at hn'
    rcases List.mem_append.mp hn' with hn' | hn'
    · exact Or.inr (tanSig_nodes e e' he' n' hn')
    · exact Or.inl (List.mem_singleton.mp hn')
  have hval : UE.val t ρ' (tanE0 e') = c * TE.val x S C ρ e := by
    show UE.val t ρ' dxdt * UE.val t ρ' e' + (0 : ℚ) * ρ' wU = _
    rw [hvsub e (fun _ hs ↦ hs) e' he']
    simp only [dxdt, onePlusSq, UE.val, Rat.cast_zero, zero_mul, add_zero, Rat.cast_one, hinv,
      hc]
  -- the realization for `D`
  have hR' : @UE.Realizes E _ _ (rescale dE c) t ρ' (tanE0 e') := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · rcases hn0 _ hn with h0 | ⟨n, hn, hsn⟩
      · unfold wU at h0
        injection h0 with h1' h2'
        subst h1' h2'
        rw [show UE.root 2 (.inv onePlusSq) = wU from rfl, hρ'w]
        simp only [onePlusSq, UE.val, Rat.cast_one, hinv]
        ring
      · obtain ⟨a, rfl, ha₀⟩ := (tanSig_node hsn).2.1 k a' rfl
        rw [hρ'n _ hn _ hsn, hvsub a (harg (TE.root k) a
          (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀]
        exact hRr k a hn
    · rcases hn0 _ hn with h0 | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨a, rfl, ha₀⟩ := (tanSig_node hsn).2.2.1 a' rfl
        have hv := hvsub a (harg TE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
        rw [hρ'n _ hn _ hsn, hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRe a hn
        exact ⟨by rw [h1]; ring, h2⟩
    · rcases hn0 _ hn with h0 | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨a, rfl, ha₀⟩ := (tanSig_node hsn).2.2.2.1 a' rfl
        have hv := hvsub a (harg TE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
        rw [hρ'n _ hn _ hsn, hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRl a hn
        exact ⟨by rw [h1]; ring, h2⟩
    · rcases hn0 _ hn with h0 | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨a, rfl, ha₀⟩ := (tanSig_node hsn).2.2.2.2 a' rfl
        have hv := hvsub a (harg TE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
        rw [hρ'n _ hn _ hsn, hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRa a hn
        exact ⟨by rw [h1]; ring, h2⟩
    · rcases hn0 _ hn with h0 | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨a, rfl, ha₀⟩ := (tanSig_node hsn).2.2.2.1 _ rfl
        obtain rfl := (tanSig_node ha₀).1 q rfl
        rw [hρ'n _ hn _ hsn]
        exact hRt q hn hq P hP
  -- the decision for `tanE0 e'`, in every field: the inner step (`C` a square root)
  have hD0 : ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ (tanE0 e') → UE.Gen K' x ρ (tanE0 e') →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ (tanE0 e'))) := by
    intro K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ₁ hx' hR₁ hG₁
    have hsub : ∀ n ∈ (tanE e').nodes, n ∈ (tanE0 e').nodes := by
      intro n hn
      rw [tanE0_nodes]
      rw [tanE_nodes] at hn
      exact List.mem_append_left _ hn
    have hv0 : UE.val x' ρ₁ (tanE0 e') = UE.val x' ρ₁ (tanE e') := by
      show UE.val x' ρ₁ (tanE e') + (0 : ℚ) * ρ₁ wU = _
      simp
    have hwmem : wU ∈ (tanE0 e').nodes := by rw [tanE0_nodes]; simp
    have hw2 : ρ₁ wU ^ 2 = UE.val x' ρ₁ (.inv onePlusSq) := hR₁.1 2 _ hwmem
    rw [hv0]
    exact subG_spec (tanE e') ans (hDs (tanE e') ans h) hroots1 hC' hc' x' ρ₁ hx'
      (realizes_mono hsub hR₁) (ρ₁ wU) (UE.val x' ρ₁ (.inv onePlusSq))
      (UE.val_mem_of_nodes x' ρ₁ _ (subset_adjoin _ _ (Or.inl rfl)) _ (by
        intro n hn; simp [onePlusSq, UE.nodes] at hn))
      (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2, two_pos, hw2⟩)
      (fun z ↦ by
        refine (adjoin_le_iff.mpr ?_) (hG₁ z)
        rintro w (hw | ⟨n, hn, rfl⟩)
        · rw [hw]; exact subset_adjoin _ _ (Or.inr (Or.inl rfl))
        · rw [tanE0_nodes] at hn
          rcases List.mem_append.mp hn with hn | hn
          · rw [← tanE_nodes] at hn
            exact subset_adjoin _ _ (Or.inr (Or.inr ⟨n, hn, rfl⟩))
          · rw [List.mem_singleton.mp hn]
            exact subset_adjoin _ _ (Or.inl rfl))
  -- the outer step: `x` an arctangent of `t`
  have hwmem : wU ∈ (tanE0 e').nodes := by rw [tanE0_nodes]; simp
  have key := @subG_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ (tanE0 e') ans hD0 hroots0 hC
    hconst' t ρ' hDt hR' x t (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inr <| Or.inr <| Or.inl ⟨hatanD, by rw [sq]; exact h1t0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have htM : t ∈ adjoin Kc (insert x (insert t (ρ' '' {s | s ∈ (tanE0 e').nodes}))) :=
        subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hCM : C ∈ adjoin Kc (insert x (insert t (ρ' '' {s | s ∈ (tanE0 e').nodes}))) :=
        subset_adjoin Kc _ (Or.inr (Or.inr ⟨wU, hwmem, hρ'w⟩))
      intro w hw
      rcases hw with hw | hw | hw | ⟨n, hn, rfl⟩
      · rw [hw]; exact subset_adjoin Kc _ (Or.inl rfl)
      · rw [hw, ← ht]; exact mul_mem htM hCM
      · rw [hw]; exact hCM
      · obtain ⟨n', hsn, hn'⟩ := tanSig_nodes_fwd e e' he' n hn
        have hn'' : n' ∈ (tanE0 e').nodes := by
          rw [tanE0_nodes]; exact List.mem_append_left _ hn'
        rw [← hρ'n n hn n' hsn]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', hn'', rfl⟩)))
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE c _ hc0)

/-- **`tDecTan` is correct.** -/
theorem tDecTan_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : TE)
    (ans : Bool) (h : tDecTan search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  tDecTanG_spec (uDecideS search)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideS_spec search e₀ ans h hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x S C ρ hx
    hS hCd hSC hR hG

/-- `tDecTanG` with `uDecideX` (`uDecideS`, then the normalized radical). -/
def tDecTanX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : TE) : Option Bool :=
  tDecTanG (uDecideX search cert) e

/-- **`tDecTanX` is correct**, for every search and every certificate function. -/
theorem tDecTanX_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : TE)
    (ans : Bool) (h : tDecTanX search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  tDecTanG_spec (uDecideX search cert)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') e ans h hC hconst x S C ρ hx
    hS hCd hSC hR hG

end Uni
