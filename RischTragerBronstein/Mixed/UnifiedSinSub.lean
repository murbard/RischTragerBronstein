import RischTragerBronstein.Mixed.UnifiedHalf
import RischTragerBronstein.Mixed.UnifiedKumExact
import RischTragerBronstein.Mixed.UnifiedRadNorm

/-!
# `g(sin x) cos x` and `g(cos x) sin x`: the change of variable `u = sin x` (`u = cos x`)

`e = g(S)·C` (`S = sin x`, `C = cos x`, `S′ = C`, `C′ = −S`, `S² + C² = 1`), `g` without `x`
and without `C`: with the derivation `δ = C⁻¹ d/dx` we have `δS = 1`, and `C⁻¹ e = g(S)` is the
expression `g(u)` read at `u = S` (`TE.sigV`). The field of `g(u)` (`u`, the nodes of `g`) is
`N`; over it the field of the integrand is `N(C)(x)`: `C` a square root of `1 − u²`, and `x` an
arctangent of `S/C` (`δx = C⁻¹ = δ(S/C)/(1 + S²/C²)`). Two applications of `subG_spec` (a root
over `N`, then an arctangent over `N(C)`) and the change of derivation
(`hasElementaryIntegral_rescale_iff`) give the decision of `g(u)` in its own field as the
decision of `e` (`vDecideG_spec`). Likewise `e = g(C)·S` with `u = C`, `δ = −S⁻¹ d/dx`,
the decided expression `−g(u)`.

`cos x/∛(sin x)²` is `u^(-2/3)` over `ℚ(u, ∛u)`, decided at once, where the reading in
`tan(x/2)` gives a curve whose total decision computes in large number fields.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace TE

/-- **The reading in `u = sin x`** (`b`) or `u = cos x` (`!b`): that function is the variable,
`x` and the other trigonometric function are not allowed. -/
def sigV (b : Bool) : TE → Option UE
  | .x => none
  | .cst q => some (.cst q)
  | .add a c => (sigV b a).bind fun a' ↦ (sigV b c).map fun c' ↦ .add a' c'
  | .mul a c => (sigV b a).bind fun a' ↦ (sigV b c).map fun c' ↦ .mul a' c'
  | .neg a => (sigV b a).map .neg
  | .inv a => (sigV b a).map .inv
  | .sin => if b then some .x else none
  | .cos => if b then none else some .x
  | .root n a => (sigV b a).map (.root n)
  | .exp a => (sigV b a).map .exp
  | .log a => (sigV b a).map .log
  | .atan a => (sigV b a).map .atan

/-- The factor: `cos x` for `b`, `sin x` for `!b`. -/
def facV (b : Bool) : TE := if b then .cos else .sin

/-- `e = g · facV b`, the factor found in a product. -/
def splitV (b : Bool) : TE → Option TE
  | .mul a c =>
    if c = facV b then some a
    else if a = facV b then some c
    else
      match splitV b a with
      | some a' => some (.mul a' c)
      | none => (splitV b c).map fun c' ↦ .mul a c'
  | .neg a => (splitV b a).map .neg
  | _ => none

lemma splitV_nodes (b : Bool) : ∀ (e g : TE), splitV b e = some g →
    ∀ n, n ∈ e.nodes ↔ n ∈ g.nodes
  | .mul a c, g, h, n => by
    have hf : (facV b).nodes = [] := by cases b <;> rfl
    simp only [splitV] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      subst h1
      simp [nodes, hf]
    · obtain rfl := Option.some.inj h
      subst h2
      simp [nodes, hf]
    · split at h
      · next a' ha =>
        obtain rfl := Option.some.inj h
        simp only [nodes, List.mem_append, splitV_nodes b a a' ha n]
      · obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [nodes, List.mem_append, splitV_nodes b c c' hc n]
  | .neg a, g, h, n => by
    simp only [splitV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [nodes, splitV_nodes b a a' ha n]
  | .x, _, h, _ => by simp [splitV] at h
  | .cst _, _, h, _ => by simp [splitV] at h
  | .add _ _, _, h, _ => by simp [splitV] at h
  | .inv _, _, h, _ => by simp [splitV] at h
  | .sin, _, h, _ => by simp [splitV] at h
  | .cos, _, h, _ => by simp [splitV] at h
  | .root _ _, _, h, _ => by simp [splitV] at h
  | .exp _, _, h, _ => by simp [splitV] at h
  | .log _, _, h, _ => by simp [splitV] at h
  | .atan _, _, h, _ => by simp [splitV] at h

lemma splitV_val {E : Type*} [Field E] (x S C : E) (ρ : TE → E) (b : Bool) :
    ∀ (e g : TE), splitV b e = some g →
      val x S C ρ e = val x S C ρ g * (if b then C else S)
  | .mul a c, g, h => by
    have hf : val x S C ρ (facV b) = (if b then C else S) := by cases b <;> rfl
    simp only [splitV] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      subst h1
      rw [val, hf]
    · obtain rfl := Option.some.inj h
      subst h2
      rw [val, hf, mul_comm]
    · split at h
      · next a' ha =>
        obtain rfl := Option.some.inj h
        simp only [val, splitV_val x S C ρ b a a' ha]
        ring
      · obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [val, splitV_val x S C ρ b c c' hc]
        ring
  | .neg a, g, h => by
    simp only [splitV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [val, splitV_val x S C ρ b a a' ha]
    ring
  | .x, _, h => by simp [splitV] at h
  | .cst _, _, h => by simp [splitV] at h
  | .add _ _, _, h => by simp [splitV] at h
  | .inv _, _, h => by simp [splitV] at h
  | .sin, _, h => by simp [splitV] at h
  | .cos, _, h => by simp [splitV] at h
  | .root _ _, _, h => by simp [splitV] at h
  | .exp _, _, h => by simp [splitV] at h
  | .log _, _, h => by simp [splitV] at h
  | .atan _, _, h => by simp [splitV] at h

/-- The nodes of the image are images of nodes. -/
lemma sigV_nodes (b : Bool) : ∀ (m : TE) (m' : UE), sigV b m = some m' →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, sigV b n = some n'
  | .x, m', h, n', hn => by simp [sigV] at h
  | .cst q, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hn
  | .add a c, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b c c' hc n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a c, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b c c' hc n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .neg a, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sigV_nodes b a a' ha n' hn
  | .inv a, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sigV_nodes b a a' ha n' hn
  | .sin, m', h, n', hn => by
    cases b <;> simp only [sigV, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hn
  | .cos, m', h, n', hn => by
    cases b <;> simp only [sigV, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hn
  | .root k a, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.root k a, by simp [nodes], by simp [sigV, ha]⟩
  | .exp a, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.exp a, by simp [nodes], by simp [sigV, ha]⟩
  | .log a, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.log a, by simp [nodes], by simp [sigV, ha]⟩
  | .atan a, m', h, n', hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := sigV_nodes b a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.atan a, by simp [nodes], by simp [sigV, ha]⟩

/-- Every node has an image, which is a node of the image. -/
lemma sigV_nodes_fwd (b : Bool) : ∀ (m : TE) (m' : UE), sigV b m = some m' →
    ∀ n ∈ m.nodes, ∃ n', sigV b n = some n' ∧ n' ∈ m'.nodes
  | .x, _, _, n, hn => by simp [nodes] at hn
  | .cst _, _, _, n, hn => by simp [nodes] at hn
  | .sin, _, _, n, hn => by simp [nodes] at hn
  | .cos, _, _, n, hn => by simp [nodes] at hn
  | .add a c, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b c c' hc n hn
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a c, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b c c' hc n hn
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .neg a, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sigV_nodes_fwd b a a' ha n hn
  | .inv a, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sigV_nodes_fwd b a a' ha n hn
  | .root k a, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.root k a', by simp [sigV, ha], by simp [UE.nodes]⟩
  | .exp a, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.exp a', by simp [sigV, ha], by simp [UE.nodes]⟩
  | .log a, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.log a', by simp [sigV, ha], by simp [UE.nodes]⟩
  | .atan a, m', h, n, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := sigV_nodes_fwd b a a' ha n hn
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.atan a', by simp [sigV, ha], by simp [UE.nodes]⟩

lemma sigV_cst {b : Bool} {m : TE} {c : ℚ} (h : sigV b m = some (.cst c)) : m = .cst c := by
  cases m with
  | cst q =>
    simp only [sigV, Option.some.injEq, UE.cst.injEq] at h
    rw [h]
  | sin => cases b <;> simp [sigV] at h
  | cos => cases b <;> simp [sigV] at h
  | _ => simp [sigV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

lemma sigV_root {b : Bool} {m : TE} {k : ℕ} {a' : UE} (h : sigV b m = some (UE.root k a')) :
    ∃ a, m = TE.root k a ∧ sigV b a = some a' := by
  cases m with
  | root n a =>
    simp only [sigV] at h
    obtain ⟨a₀, ha₀, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1 h2
    subst h1 h2
    exact ⟨_, rfl, ha₀⟩
  | sin => cases b <;> simp [sigV] at h
  | cos => cases b <;> simp [sigV] at h
  | _ => simp [sigV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

lemma sigV_exp {b : Bool} {m : TE} {a' : UE} (h : sigV b m = some (UE.exp a')) :
    ∃ a, m = TE.exp a ∧ sigV b a = some a' := by
  cases m with
  | exp a =>
    simp only [sigV] at h
    obtain ⟨a₀, ha₀, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1
    subst h1
    exact ⟨_, rfl, ha₀⟩
  | sin => cases b <;> simp [sigV] at h
  | cos => cases b <;> simp [sigV] at h
  | _ => simp [sigV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

lemma sigV_log {b : Bool} {m : TE} {a' : UE} (h : sigV b m = some (UE.log a')) :
    ∃ a, m = TE.log a ∧ sigV b a = some a' := by
  cases m with
  | log a =>
    simp only [sigV] at h
    obtain ⟨a₀, ha₀, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1
    subst h1
    exact ⟨_, rfl, ha₀⟩
  | sin => cases b <;> simp [sigV] at h
  | cos => cases b <;> simp [sigV] at h
  | _ => simp [sigV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

lemma sigV_atan {b : Bool} {m : TE} {a' : UE} (h : sigV b m = some (UE.atan a')) :
    ∃ a, m = TE.atan a ∧ sigV b a = some a' := by
  cases m with
  | atan a =>
    simp only [sigV] at h
    obtain ⟨a₀, ha₀, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1
    subst h1
    exact ⟨_, rfl, ha₀⟩
  | sin => cases b <;> simp [sigV] at h
  | cos => cases b <;> simp [sigV] at h
  | _ => simp [sigV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

lemma sigV_val {E : Type*} [Field E] (x S C : E) (ρ : TE → E) (ρ' : UE → E) (b : Bool) :
    ∀ (m : TE) (m' : UE), sigV b m = some m' →
      (∀ n ∈ m.nodes, ∀ n', sigV b n = some n' → ρ' n' = ρ n) →
      UE.val (if b then S else C) ρ' m' = val x S C ρ m
  | .x, m', h, _ => by simp [sigV] at h
  | .cst q, m', h, _ => by obtain rfl := Option.some.inj h; rfl
  | .add a c, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, val,
      sigV_val x S C ρ ρ' b a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      sigV_val x S C ρ ρ' b c c' hc fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a c, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, val,
      sigV_val x S C ρ ρ' b a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      sigV_val x S C ρ ρ' b c c' hc fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, val, sigV_val x S C ρ ρ' b a a' ha hn]
  | .inv a, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, val, sigV_val x S C ρ ρ' b a a' ha hn]
  | .sin, m', h, _ => by
    cases b <;> simp only [sigV, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    obtain rfl := Option.some.inj h
    rfl
  | .cos, m', h, _ => by
    cases b <;> simp only [sigV, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    obtain rfl := Option.some.inj h
    rfl
  | .root k a, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [nodes]) _ (by simp [sigV, ha])
  | .exp a, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [nodes]) _ (by simp [sigV, ha])
  | .log a, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [nodes]) _ (by simp [sigV, ha])
  | .atan a, m', h, hn => by
    simp only [sigV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [nodes]) _ (by simp [sigV, ha])

end TE

open TE

/-- `√(1 − u²)`, the other trigonometric function. -/
def rootV : UE := .root 2 (.add (.cst 1) (.neg (.mul .x .x)))

/-- The expression with the node `√(1 − u²)` added (with the factor `0`). -/
def shadowV (e₀ : UE) : UE := .add e₀ (.mul (.cst 0) rootV)

/-- The values of the nodes of the image: `√(1 − u²) ↦ V`, the image of a node ↦ its value. -/
noncomputable def vRho {E : Type*} [Field E] (b : Bool) (g : TE) (V : E) (ρ : TE → E)
    (n' : UE) : E :=
  if n' = rootV then V
  else match g.nodes.find? (fun n ↦ decide (sigV b n = some n')) with
    | some n => ρ n
    | none => 0

/-- The checks: injective on the nodes, no node read as `√(1 − u²)`, roots of positive order. -/
def vOK (b : Bool) (g : TE) (e₀ : UE) : Bool :=
  g.nodes.all (fun n ↦ g.nodes.all fun m ↦ decide (sigV b n = sigV b m) → decide (n = m)) &&
    g.nodes.all (fun n ↦ decide (sigV b n ≠ some rootV)) &&
    rootsPos e₀ && rootsPos (shadowV e₀)

/-- **`e = g(sin x) cos x` (`b`) or `g(cos x) sin x` (`!b`)**, decided as `±g(u)` by `D`. -/
def vDecideG (D : UE → Option Bool) (b : Bool) (e : TE) : Option Bool :=
  (splitV b e).bind fun g ↦ (sigV b g).bind fun g' ↦
    if vOK b g (.mul (.cst (if b then 1 else -1)) g') then D (.mul (.cst (if b then 1 else -1)) g')
    else none

/-- Both readings. -/
def vDecide (D : UE → Option Bool) (e : TE) : Option Bool :=
  (vDecideG D true e).orElse fun _ ↦ vDecideG D false e

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation, two subfields
/-- **`vDecideG` is correct** for a correct decision function `D`. -/
theorem vDecideG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (b : Bool) (e : TE) (ans : Bool) (h : vDecideG D b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  unfold vDecideG at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g', hg', h⟩ := Option.bind_eq_some_iff.mp h
  have hok : vOK b g (.mul (.cst (if b then 1 else -1)) g') = true := by
    by_contra hc
    rw [if_neg hc] at h
    cases h
  rw [if_pos hok] at h
  simp only [vOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hinj, hnat⟩, hroots0⟩, hroots1⟩ := hok
  -- the variable `U`, the other function `V`, the sign `σ`
  obtain ⟨U, hU⟩ : ∃ U : E, U = if b then S else C := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : E, V = if b then C else S := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℚ, σ = if b then 1 else -1 := ⟨_, rfl⟩
  have hU' : U′ = (σ : E) * V := by
    rw [hU, hV, hσ]; cases b <;> simp [hS, hCd]
  have hV' : V′ = -((σ : E) * U) := by
    rw [hU, hV, hσ]; cases b <;> simp [hS, hCd]
  have hUV : U ^ 2 + V ^ 2 = 1 := by
    rw [hU, hV]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linear_combination hSC
  have hσσ : (σ : E) * σ = 1 := by rw [hσ]; cases b <;> norm_num
  have hσ0 : (σ : E) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hσσ; exact zero_ne_one hσσ
  have hV0 : V ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have : (σ : E) * U = 0 := by rw [← neg_eq_zero, ← hV', h0, map_zero]
      exact (mul_eq_zero.mp this).resolve_left hσ0
    rw [hU0, h0] at hUV
    norm_num at hUV
  -- the rescaled derivation `δ = (σ V)⁻¹ d/dx`
  obtain ⟨φ, hφ⟩ : ∃ φ : E, φ = ((σ : E) * V)⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero (mul_ne_zero hσ0 hV0)
  have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
  have hDU : (rescale dE φ).deriv U = 1 := by
    rw [hd, hU', hφ]; field_simp
  -- `x` is an arctangent of `a = σ U / V` for `δ`
  obtain ⟨a, ha⟩ : ∃ a : E, a = (σ : E) * U * V⁻¹ := ⟨_, rfl⟩
  have h1a : 1 + a ^ 2 = (V ^ 2)⁻¹ := by
    rw [ha]
    field_simp
    linear_combination (U ^ 2) * hσσ + hUV
  have h1a0 : 1 + a ^ 2 ≠ 0 := by rw [h1a]; exact inv_ne_zero (pow_ne_zero 2 hV0)
  have hσ' : ((σ : ℚ) : E)′ = 0 := by rw [hσ]; cases b <;> simp
  have hda : a′ = (V ^ 2)⁻¹ := by
    have : a′ = (σ : E) * σ * (U ^ 2 + V ^ 2) / V ^ 2 := by
      rw [ha, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv, hσ', hU', hV']
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [this, hσσ, hUV]
    field_simp
  have hatan : (rescale dE φ).deriv x = (rescale dE φ).deriv a / (1 + a ^ 2) := by
    rw [hd, hd, hx, hda, h1a]
    field_simp
  -- the values of the nodes of the image
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = vRho b g V ρ := ⟨_, rfl⟩
  have hρ'V : ρ' rootV = V := by rw [hρ', vRho, if_pos rfl]
  have hρ'n : ∀ n ∈ g.nodes, ∀ n', sigV b n = some n' → ρ' n' = ρ n := by
    intro n hn n' hsn
    have hne : n' ≠ rootV := fun h0 ↦ hnat n hn (by rw [hsn, h0])
    rw [hρ', vRho, if_neg hne]
    have hfind : (g.nodes.find? fun m ↦ decide (sigV b m = some n')).isSome := by
      rw [List.find?_isSome]
      exact ⟨n, hn, by simp [hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    rw [hm]
    have hmm := List.mem_of_find?_eq_some hm
    have hsm : sigV b m = some n' := by simpa using List.find?_some hm
    have := hinj m hmm n hn (by rw [hsm, hsn])
    rw [this]
  have hnodes : ∀ n, n ∈ e.nodes ↔ n ∈ g.nodes := splitV_nodes b e g hg
  have hvsub : ∀ m : TE, (∀ s ∈ m.nodes, s ∈ g.nodes) → ∀ m', sigV b m = some m' →
      UE.val U ρ' m' = TE.val x S C ρ m := fun m hm m' hs ↦ by
    rw [hU]
    exact sigV_val x S C ρ ρ' b m m' hs fun n hn n' hsn ↦ hρ'n n (hm n hn) n' hsn
  have harg : ∀ (f : TE → TE) (a : TE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ g.nodes →
      ∀ s ∈ a.nodes, s ∈ g.nodes := fun f a hf hn s hs ↦ TE.nodes_sub g _ hn s (hf s hs)
  -- the expressions `e₀ = σ g(u)` and `e₁`, with the node `√(1 − u²)`
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : UE, e₀ = .mul (.cst σ) g' := ⟨_, rfl⟩
  rw [← hσ, ← he₀] at h
  rw [← hσ, ← he₀] at hroots0 hroots1
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : UE, e₁ = shadowV e₀ := ⟨_, rfl⟩
  rw [← he₁] at hroots1
  have hn1 : ∀ n', n' ∈ e₁.nodes ↔ n' ∈ g'.nodes ∨ n' = rootV := by
    intro n'
    rw [he₁, he₀]
    simp [shadowV, rootV, UE.nodes]
  have hn0 : ∀ n', n' ∈ e₀.nodes ↔ n' ∈ g'.nodes := by
    intro n'
    rw [he₀]
    simp [UE.nodes]
  have hval : UE.val U ρ' e₁ = φ * TE.val x S C ρ e := by
    rw [he₁, he₀]
    simp only [shadowV, UE.val]
    rw [hvsub g (fun _ hs ↦ hs) g' hg', splitV_val x S C ρ b e g hg, ← hV, hφ]
    field_simp
    linear_combination (TE.val x S C ρ g) * hσσ
  -- the realization for `δ`
  have hR₁ : @UE.Realizes E _ _ (rescale dE φ) U ρ' e₁ := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := sigV_nodes b g g' hg' _ hn
        obtain ⟨a, rfl, ha₀⟩ := sigV_root hsn
        rw [hρ'n _ hn _ hsn, hvsub a (harg (TE.root k) a
          (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀]
        exact hRr k a ((hnodes _).mpr hn)
      · simp only [rootV, UE.root.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        rw [show UE.root 2 (.add (.cst 1) (.neg (.mul .x .x))) = rootV from rfl, hρ'V]
        simp only [UE.val]
        push_cast
        linear_combination hUV
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := sigV_nodes b g g' hg' _ hn
        obtain ⟨a, rfl, ha₀⟩ := sigV_exp hsn
        have hv := hvsub a (harg TE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
        rw [hρ'n _ hn _ hsn, hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRe a ((hnodes _).mpr hn)
        exact ⟨by rw [h1]; ring, h2⟩
      · simp [rootV] at h0
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := sigV_nodes b g g' hg' _ hn
        obtain ⟨a, rfl, ha₀⟩ := sigV_log hsn
        have hv := hvsub a (harg TE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
        rw [hρ'n _ hn _ hsn, hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRl a ((hnodes _).mpr hn)
        exact ⟨by rw [h1]; ring, h2⟩
      · simp [rootV] at h0
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := sigV_nodes b g g' hg' _ hn
        obtain ⟨a, rfl, ha₀⟩ := sigV_atan hsn
        have hv := hvsub a (harg TE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
        rw [hρ'n _ hn _ hsn, hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRa a ((hnodes _).mpr hn)
        exact ⟨by rw [h1]; ring, h2⟩
      · simp [rootV] at h0
    · rcases (hn1 _).mp hn with hn | h0
      · obtain ⟨n, hn, hsn⟩ := sigV_nodes b g g' hg' _ hn
        obtain ⟨a, rfl, ha₀⟩ := sigV_log hsn
        obtain rfl := sigV_cst ha₀
        rw [hρ'n _ hn _ hsn]
        exact hRt q ((hnodes _).mpr hn) hq P hP
      · simp [rootV] at h0
  -- the decision of `e₁` in its field: `e₀` in its own, `√(1 − u²)` a root over it
  have hD₁ : ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x' : F') (ρ₁ : UE → F'), x'′ = 1 → UE.Realizes x' ρ₁ e₁ → UE.Gen K' x' ρ₁ e₁ →
      (ans = true ↔ HasElementaryIntegral (UE.val x' ρ₁ e₁)) := by
    intro K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ₁ hx' hR' hG'
    have hv : UE.val x' ρ₁ e₁ = UE.val x' ρ₁ e₀ := by
      rw [he₁]
      simp [shadowV, UE.val]
    rw [hv]
    have hsub0 : ∀ n ∈ e₀.nodes, n ∈ e₁.nodes := fun n hn ↦
      (hn1 n).mpr (Or.inl ((hn0 n).mp hn))
    have hrt : ρ₁ rootV ^ 2 = 1 + -(x' * x') := by
      have := hR'.1 2 _ ((hn1 rootV).mpr (Or.inr rfl))
      rw [show rootV = UE.root 2 (.add (.cst 1) (.neg (.mul .x .x))) from rfl, this]
      simp [UE.val]
    have hxM : x' ∈ adjoin K' (insert x' (ρ₁ '' {s | s ∈ e₀.nodes})) :=
      subset_adjoin K' _ (Or.inl rfl)
    refine subG_spec e₀ ans (hDs e₀ ans h) hroots0 hC' hc' x' ρ₁ hx'
      (realizes_mono hsub0 hR') (ρ₁ rootV) (1 + -(x' * x'))
      (add_mem (one_mem _) (neg_mem (mul_mem hxM hxM)))
      (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2, two_pos, hrt⟩) (fun z ↦ ?_)
    refine (adjoin_le_iff.mpr ?_) (hG' z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin K' _ (Or.inr (Or.inl rfl))
    · rcases (hn1 n).mp hn with hn | rfl
      · exact subset_adjoin K' _ (Or.inr (Or.inr ⟨n, (hn0 n).mpr hn, rfl⟩))
      · exact subset_adjoin K' _ (Or.inl rfl)
  -- the field: `x` an arctangent of `a` over the field of `e₁`
  have hVM : V ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [← hρ'V]
    exact subset_adjoin Kc _ (Or.inr ⟨rootV, (hn1 _).mpr (Or.inr rfl), rfl⟩)
  have hUM : U ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) :=
    subset_adjoin Kc _ (Or.inl rfl)
  have haM : a ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [ha]
    refine mul_mem (mul_mem ?_ hUM) (inv_mem hVM)
    rw [← map_ratCast (algebraMap Kc E) σ]
    exact IntermediateField.algebraMap_mem _ _
  have key := @subG_spec Kc E _ _ _ _ (rescale dE φ) hDA _ _ e₁ ans hD₁ hroots1 hC
    hconst' U ρ' hDU hR₁ x a haM (Or.inr <| Or.inr <| Or.inl ⟨hatan, h1a0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hU2 : U ∈ adjoin Kc (insert x (insert U (ρ' '' {s | s ∈ e₁.nodes}))) :=
        subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hV2 : V ∈ adjoin Kc (insert x (insert U (ρ' '' {s | s ∈ e₁.nodes}))) := by
        rw [← hρ'V]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨rootV, (hn1 _).mpr (Or.inr rfl), rfl⟩))
      intro w hw
      rcases hw with hw | hw | hw | ⟨n, hn, rfl⟩
      · rw [hw]
        exact subset_adjoin Kc _ (Or.inl rfl)
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hV
          rw [← hV]; exact hV2
        · simp only [↓reduceIte] at hU
          rw [← hU]; exact hU2
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU
          rw [← hU]; exact hU2
        · simp only [↓reduceIte] at hV
          rw [← hV]; exact hV2
      · have hng : n ∈ g.nodes := (hnodes n).mp hn
        obtain ⟨n', hsn, hn'⟩ := sigV_nodes_fwd b g g' hg' n hng
        rw [← hρ'n n hng n' hsn]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', (hn1 n').mpr (Or.inl hn'), rfl⟩)))
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE φ _ hφ0)

/-- **`vDecide` is correct** for a correct decision function `D`: in every differential field
generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = C`, `C′ = −S`,
`S² + C² = 1`, and the values of the nodes. -/
theorem vDecide_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : TE) (ans : Bool) (h : vDecide D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  unfold vDecide at h
  rcases h1 : vDecideG D true e with _ | b
  · rw [h1, Option.orElse_none] at h
    exact vDecideG_spec D hDs false e ans h hC hconst x S C ρ hx hS hCd hSC hR hG
  · rw [h1, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    exact vDecideG_spec D hDs true e b h1 hC hconst x S C ρ hx hS hCd hSC hR hG

/-- The decision function: the library's exact antiderivative first (`uDecideKA`), then
`uDecideX`. -/
def uDecideKX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (uDecideKA e).orElse fun _ ↦ uDecideX search cert e

/-- **`vDecide` with `uDecideKX`** (`vDecideX`). -/
def vDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : TE) : Option Bool :=
  vDecide (uDecideKX search cert) e

/-- **`vDecideX` is correct**, for every search and every certificate function. -/
theorem vDecideX_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (e : TE) (ans : Bool) (h : vDecideX search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = C) (hCd : C′ = -S)
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  refine vDecide_spec (uDecideKX search cert) (fun e₀ ans h ↦ ?_) e ans h hC hconst x S C ρ hx
    hS hCd hSC hR hG
  intro K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG'
  unfold uDecideKX at h
  rcases h1 : uDecideKA e₀ with _ | b
  · rw [h1, Option.orElse_none] at h
    exact uDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG'
  · rw [h1, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    exact uDecideKA_spec e₀ b h1 hC' hc' x' ρ' hx' hR' hG'

end Uni
