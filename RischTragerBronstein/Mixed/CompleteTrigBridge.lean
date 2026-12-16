import RischTragerBronstein.Mixed.Complete0
import RischTragerBronstein.Elementary.ConstDescent

/-!
# Formal equivalence bridge between trigonometric and complex-exponential models

`Mixed/Complete.lean` defines `Problem.Model Kc E (.trig e) v` for trigonometric expressions
`e : TE` in `x`, `sin x`, `cos x` with `root`/`exp`/`log`/`atan` nodes, whereas
`Mixed/Complete0.lean` defines `Problem0.Model Kc E (.trigB b u) v` for `u : UT` (expressions in
the sines and cosines of multiples of an argument `b : UE`) and decides them through Euler's
exponential reading `u.read b : UE` (`sin b = (τ − τ⁻¹)/(2i)`, `cos b = (τ + τ⁻¹)/2`,
`τ = exp(i b)`, `i = root(−1, 2)`).

This module closes the model gap noted in `README.md` §Where completeness stands:

1. **Syntactic & model equivalence at `b = x`** (`UE.toTE`, `UT.toTE`, `TE.toUE`, `TE.toUT`):
   * `model_trig_toTE_iff`: for every `u : UT`, in every differential field `E` over `Kc` (any
     universe `u`),
       `(Problem.trig u.toTE).Model Kc E v ↔ (Problem0.trigB .x u).Model Kc E v`.
   * `model_trig_iff_trigB`: whenever `e : TE` has `e.toUT = some u` (`sin x`, `cos x` outside
     transcendental/radical nodes),
       `(Problem.trig e).Model Kc E v ↔ (Problem0.trigB .x u).Model Kc E v`.

2. **Euler complex-exponential model equivalence & constant descent**:
   * `trigB_to_uni_model`: every model of `Problem0.trigB b u` (passing `trigChk b u`) embeds into
     the constant extension `M = E(i)` (`i² = −1`, `i′ = 0`) as a `Problem.Model (constants M) M
     (.uni (u.read b)) (algebraMap E M v)`, with `HasElementaryIntegral v ↔
     HasElementaryIntegral (algebraMap E M v)` proved via `Elementary/ConstDescent`
     (`hasElementaryIntegral_const_ext_iff`).
   * `uni_to_trigB_model`: conversely, every `Problem.Model Kc E (.uni (u.read b)) v` (passing
     `trigChk b u`, with `Kc` the constants of `E`) is directly a `Problem0.Model Kc E (.trigB b u) v`
     in the same field `E` via `S = (τ − τ⁻¹)/(2i)`, `C = (τ + τ⁻¹)/2`.

3. **Lifted total trigonometric decisions on `Problem.trig`**:
   * `liftTrigTE`, `tDecideTE`, `clsTrig0`, `tDecideTE_total`, `tDecideTE_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open UE

/-! ### Embedding `UE` and `UT` into `TE`, and extracting `UT` from `TE` -/

/-- Embed a unified expression `UE` (no `sin`/`cos`) into `TE`. -/
def UE.toTE : UE → TE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (toTE a) (toTE b)
  | .mul a b => .mul (toTE a) (toTE b)
  | .neg a => .neg (toTE a)
  | .inv a => .inv (toTE a)
  | .root n a => .root n (toTE a)
  | .exp a => .exp (toTE a)
  | .log a => .log (toTE a)
  | .atan a => .atan (toTE a)

/-- Extract a `UE` from a `TE` expression containing no `sin` or `cos`. -/
def TE.toUE : TE → Option UE
  | .x => some .x
  | .cst q => some (.cst q)
  | .add a b => (toUE a).bind fun a' ↦ (toUE b).map (.add a')
  | .mul a b => (toUE a).bind fun a' ↦ (toUE b).map (.mul a')
  | .neg a => (toUE a).map .neg
  | .inv a => (toUE a).map .inv
  | .sin | .cos => none
  | .root n a => (toUE a).map (.root n)
  | .exp a => (toUE a).map .exp
  | .log a => (toUE a).map .log
  | .atan a => (toUE a).map .atan

lemma TE.toUE_toTE : ∀ w : UE, (w.toTE).toUE = some w
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp [UE.toTE, TE.toUE, toUE_toTE a, toUE_toTE b]
  | .mul a b => by simp [UE.toTE, TE.toUE, toUE_toTE a, toUE_toTE b]
  | .neg a => by simp [UE.toTE, TE.toUE, toUE_toTE a]
  | .inv a => by simp [UE.toTE, TE.toUE, toUE_toTE a]
  | .root _ a => by simp [UE.toTE, TE.toUE, toUE_toTE a]
  | .exp a => by simp [UE.toTE, TE.toUE, toUE_toTE a]
  | .log a => by simp [UE.toTE, TE.toUE, toUE_toTE a]
  | .atan a => by simp [UE.toTE, TE.toUE, toUE_toTE a]

lemma UE.toTE_injective : Function.Injective UE.toTE := fun a b h ↦ by
  have := congrArg TE.toUE h
  rw [TE.toUE_toTE, TE.toUE_toTE] at this
  exact Option.some.inj this

lemma TE.toTE_of_toUE : ∀ {m : TE} {w : UE}, m.toUE = some w → w.toTE = m
  | .x, _, h => by obtain rfl := Option.some.inj h; rfl
  | .cst _, _, h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha, toTE_of_toUE hb]
  | .mul a b, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha, toTE_of_toUE hb]
  | .neg a, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha]
  | .inv a, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha]
  | .sin, _, h => by simp [TE.toUE] at h
  | .cos, _, h => by simp [TE.toUE] at h
  | .root _ a, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha]
  | .exp a, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha]
  | .log a, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha]
  | .atan a, _, h => by
    simp only [TE.toUE] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UE.toTE, toTE_of_toUE ha]

lemma UE.nodes_toTE : ∀ w : UE, (w.toTE).nodes = w.nodes.map UE.toTE
  | .x | .cst _ => rfl
  | .add a b | .mul a b => by simp [UE.toTE, TE.nodes, UE.nodes, nodes_toTE a, nodes_toTE b]
  | .neg a | .inv a => by simp [UE.toTE, TE.nodes, UE.nodes, nodes_toTE a]
  | .root _ a | .exp a | .log a | .atan a => by
    simp [UE.toTE, TE.nodes, UE.nodes, nodes_toTE a]

lemma UE.val_toTE {E : Type*} [Field E] (x S C : E) (ρT : TE → E) :
    ∀ w : UE, TE.val x S C ρT w.toTE = UE.val x (fun s ↦ ρT s.toTE) w
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp [UE.toTE, TE.val, UE.val, val_toTE x S C ρT a, val_toTE x S C ρT b]
  | .mul a b => by simp [UE.toTE, TE.val, UE.val, val_toTE x S C ρT a, val_toTE x S C ρT b]
  | .neg a => by simp [UE.toTE, TE.val, UE.val, val_toTE x S C ρT a]
  | .inv a => by simp [UE.toTE, TE.val, UE.val, val_toTE x S C ρT a]
  | .root _ _ | .exp _ | .log _ | .atan _ => rfl

/-- `(cos(k x), sin(k x))` in `TE`, mirroring `UT.csK`. -/
def teCSK : ℕ → TE × TE
  | 0 => (.cst 1, .cst 0)
  | k + 1 =>
    (.add (.mul (teCSK k).1 .cos) (.neg (.mul (teCSK k).2 .sin)),
     .add (.mul (teCSK k).2 .cos) (.mul (teCSK k).1 .sin))

lemma teCSK_nodes : ∀ k : ℕ, (teCSK k).1.nodes = [] ∧ (teCSK k).2.nodes = []
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := teCSK_nodes k
    simp [teCSK, TE.nodes, h1, h2]

lemma teCSK_val {E : Type*} [Field E] (x S C : E) (ρT : TE → E) :
    ∀ k : ℕ, TE.val x S C ρT (teCSK k).1 = (UT.csK S C k).1 ∧
      TE.val x S C ρT (teCSK k).2 = (UT.csK S C k).2
  | 0 => by simp [teCSK, UT.csK, TE.val]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := teCSK_val x S C ρT k
    simp only [teCSK, UT.csK, TE.val, h1, h2, sub_eq_add_neg]
    exact ⟨trivial, trivial⟩

/-- Embed `u : UT` (at argument `b = x`) into `TE`. -/
def UT.toTE : UT → TE
  | .u w => w.toTE
  | .add a b => .add (toTE a) (toTE b)
  | .mul a b => .mul (toTE a) (toTE b)
  | .neg a => .neg (toTE a)
  | .inv a => .inv (toTE a)
  | .sinK k => (teCSK k).2
  | .cosK k => (teCSK k).1

/-- Extract `u : UT` (at argument `b = x`) from `e : TE` when `sin`, `cos` lie outside nodes. -/
def TE.toUT : TE → Option UT
  | .x => some (.u .x)
  | .cst q => some (.u (.cst q))
  | .sin => some (.sinK 1)
  | .cos => some (.cosK 1)
  | .add a b => (toUT a).bind fun a' ↦ (toUT b).map (.add a')
  | .mul a b => (toUT a).bind fun a' ↦ (toUT b).map (.mul a')
  | .neg a => (toUT a).map .neg
  | .inv a => (toUT a).map .inv
  | .root n a => (a.toUE).map fun a' ↦ .u (.root n a')
  | .exp a => (a.toUE).map fun a' ↦ .u (.exp a')
  | .log a => (a.toUE).map fun a' ↦ .u (.log a')
  | .atan a => (a.toUE).map fun a' ↦ .u (.atan a')

lemma UT.nodes_toTE_core : ∀ u : UT, (u.toTE).nodes = u.core.nodes.map UE.toTE
  | .u w => UE.nodes_toTE w
  | .add a b => by simp [UT.toTE, TE.nodes, UT.core, UE.nodes, nodes_toTE_core a, nodes_toTE_core b]
  | .mul a b => by simp [UT.toTE, TE.nodes, UT.core, UE.nodes, nodes_toTE_core a, nodes_toTE_core b]
  | .neg a => by simp [UT.toTE, TE.nodes, UT.core, nodes_toTE_core a]
  | .inv a => by simp [UT.toTE, TE.nodes, UT.core, nodes_toTE_core a]
  | .sinK k => by simp [UT.toTE, (teCSK_nodes k).2, UT.core, UE.nodes]
  | .cosK k => by simp [UT.toTE, (teCSK_nodes k).1, UT.core, UE.nodes]

lemma UT.shadow_x_nodes (u : UT) : (u.shadow .x).nodes = u.core.nodes := by
  simp [UT.shadow, UE.nodes]

lemma UT.nodes_toTE (u : UT) : (u.toTE).nodes = (u.shadow .x).nodes.map UE.toTE := by
  rw [UT.shadow_x_nodes, UT.nodes_toTE_core]

lemma UT.val_toTE {E : Type*} [Field E] (x S C : E) (ρT : TE → E) :
    ∀ u : UT, TE.val x S C ρT u.toTE = u.val x (fun s ↦ ρT s.toTE) S C
  | .u w => UE.val_toTE x S C ρT w
  | .add a b => by simp [UT.toTE, TE.val, UT.val, val_toTE x S C ρT a, val_toTE x S C ρT b]
  | .mul a b => by simp [UT.toTE, TE.val, UT.val, val_toTE x S C ρT a, val_toTE x S C ρT b]
  | .neg a => by simp [UT.toTE, TE.val, UT.val, val_toTE x S C ρT a]
  | .inv a => by simp [UT.toTE, TE.val, UT.val, val_toTE x S C ρT a]
  | .sinK k => by simp [UT.toTE, UT.val, (teCSK_val x S C ρT k).2]
  | .cosK k => by simp [UT.toTE, UT.val, (teCSK_val x S C ρT k).1]

lemma TE.nodes_of_toUT : ∀ {e : TE} {u : UT}, e.toUT = some u →
    e.nodes = (u.shadow .x).nodes.map UE.toTE
  | .x, _, h => by obtain rfl := Option.some.inj h; rfl
  | .cst _, _, h => by obtain rfl := Option.some.inj h; rfl
  | .sin, _, h => by obtain rfl := Option.some.inj h; rfl
  | .cos, _, h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := nodes_of_toUT ha
    have h2 := nodes_of_toUT hb
    rw [UT.shadow_x_nodes] at h1 h2 ⊢
    simp [TE.nodes, UT.core, UE.nodes, h1, h2]
  | .mul a b, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := nodes_of_toUT ha
    have h2 := nodes_of_toUT hb
    rw [UT.shadow_x_nodes] at h1 h2 ⊢
    simp [TE.nodes, UT.core, UE.nodes, h1, h2]
  | .neg a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := nodes_of_toUT ha
    rw [UT.shadow_x_nodes] at h1 ⊢
    simpa [TE.nodes, UT.core] using h1
  | .inv a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := nodes_of_toUT ha
    rw [UT.shadow_x_nodes] at h1 ⊢
    simpa [TE.nodes, UT.core] using h1
  | .root n a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha, UT.shadow_x_nodes]
    simpa [UT.core, UE.toTE] using UE.nodes_toTE (.root n a')
  | .exp a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha, UT.shadow_x_nodes]
    simpa [UT.core, UE.toTE] using UE.nodes_toTE (.exp a')
  | .log a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha, UT.shadow_x_nodes]
    simpa [UT.core, UE.toTE] using UE.nodes_toTE (.log a')
  | .atan a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha, UT.shadow_x_nodes]
    simpa [UT.core, UE.toTE] using UE.nodes_toTE (.atan a')

lemma TE.val_of_toUT {E : Type*} [Field E] (x S C : E) (ρT : TE → E) :
    ∀ {e : TE} {u : UT}, e.toUT = some u →
      TE.val x S C ρT e = u.val x (fun s ↦ ρT s.toTE) S C
  | .x, _, h => by obtain rfl := Option.some.inj h; rfl
  | .cst _, _, h => by obtain rfl := Option.some.inj h; rfl
  | .sin, _, h => by obtain rfl := Option.some.inj h; simp [TE.val, UT.val, UT.csK]
  | .cos, _, h => by obtain rfl := Option.some.inj h; simp [TE.val, UT.val, UT.csK]
  | .add a b, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [TE.val, UT.val, val_of_toUT x S C ρT ha, val_of_toUT x S C ρT hb]
  | .mul a b, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [TE.val, UT.val, val_of_toUT x S C ρT ha, val_of_toUT x S C ρT hb]
  | .neg a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [TE.val, UT.val, val_of_toUT x S C ρT ha]
  | .inv a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [TE.val, UT.val, val_of_toUT x S C ρT ha]
  | .root n a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha]
    rfl
  | .exp a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha]
    rfl
  | .log a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha]
    rfl
  | .atan a, _, h => by
    simp only [TE.toUT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← TE.toTE_of_toUE ha]
    rfl

/-! ### Equivalence of `TE.Realizes`/`TE.Gen` and `UE.Realizes`/`adjoin` on matching nodes -/

section BridgeAux

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
  [CharZero Kc] [CharZero E]

/-- When `e.nodes = (u.shadow .x).nodes.map UE.toTE`, `TE.Realizes` on `e` transfers to
`UE.Realizes` on `u.shadow .x`. -/
lemma realizes_shadow_of_te {e : TE} {u : UT} (hn : e.nodes = (u.shadow .x).nodes.map UE.toTE)
    (x S C : E) (ρT : TE → E) (hR : TE.Realizes x S C ρT e) :
    UE.Realizes x (fun s ↦ ρT s.toTE) (u.shadow .x) := by
  have hmem : ∀ s ∈ (u.shadow .x).nodes, s.toTE ∈ e.nodes := fun s hs ↦ by
    rw [hn]; exact List.mem_map_of_mem hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k a hs
    have h1 := hR.1 k a.toTE (hmem _ hs)
    rwa [UE.val_toTE] at h1
  · intro a hs
    have h1 := hR.2.1 a.toTE (hmem _ hs)
    rwa [UE.val_toTE] at h1
  · intro a hs
    have h1 := hR.2.2.1 a.toTE (hmem _ hs)
    rwa [UE.val_toTE] at h1
  · intro a hs
    have h1 := hR.2.2.2.1 a.toTE (hmem _ hs)
    rwa [UE.val_toTE] at h1
  · intro c hs hc1 P hP
    exact hR.2.2.2.2 c (hmem _ hs) hc1 P hP

/-- Conversely, `UE.Realizes` on `u.shadow .x` transfers to `TE.Realizes` on `e` via
`ρT t := match t.toUE with | some s => ρU s | none => 0`. -/
def rhoTEOfUE {F : Type*} [Zero F] (ρU : UE → F) (t : TE) : F :=
  match t.toUE with
  | some s => ρU s
  | none => 0

lemma rhoTEOfUE_toTE {F : Type*} [Zero F] (ρU : UE → F) (s : UE) :
    rhoTEOfUE ρU s.toTE = ρU s := by
  simp [rhoTEOfUE, TE.toUE_toTE]

lemma realizes_te_of_shadow {e : TE} {u : UT} (hn : e.nodes = (u.shadow .x).nodes.map UE.toTE)
    (x S C : E) (ρU : UE → E) (hR : UE.Realizes x ρU (u.shadow .x)) :
    TE.Realizes x S C (rhoTEOfUE ρU) e := by
  have hmem : ∀ t ∈ e.nodes, ∃ s ∈ (u.shadow .x).nodes, s.toTE = t := fun t ht ↦ by
    rw [hn] at ht; exact List.mem_map.mp ht
  have hcomp : (fun s ↦ rhoTEOfUE ρU s.toTE) = ρU := funext (rhoTEOfUE_toTE ρU)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k a ht
    obtain ⟨s, hs, hsE⟩ := hmem _ ht
    cases s with
    | root k' a' =>
      simp only [UE.toTE, TE.root.injEq] at hsE
      obtain ⟨rfl, rfl⟩ := hsE
      have h1 := hR.1 k' a' hs
      rw [UE.val_toTE x S C (rhoTEOfUE ρU) a', hcomp,
        show TE.root k' a'.toTE = (UE.root k' a').toTE from rfl, rhoTEOfUE_toTE]
      exact h1
    | _ => simp [UE.toTE] at hsE
  · intro a ht
    obtain ⟨s, hs, hsE⟩ := hmem _ ht
    cases s with
    | exp a' =>
      simp only [UE.toTE, TE.exp.injEq] at hsE
      subst hsE
      have h1 := hR.2.1 a' hs
      rw [UE.val_toTE x S C (rhoTEOfUE ρU) a', hcomp,
        show TE.exp a'.toTE = (UE.exp a').toTE from rfl, rhoTEOfUE_toTE]
      exact h1
    | _ => simp [UE.toTE] at hsE
  · intro a ht
    obtain ⟨s, hs, hsE⟩ := hmem _ ht
    cases s with
    | log a' =>
      simp only [UE.toTE, TE.log.injEq] at hsE
      subst hsE
      have h1 := hR.2.2.1 a' hs
      rw [UE.val_toTE x S C (rhoTEOfUE ρU) a', hcomp,
        show TE.log a'.toTE = (UE.log a').toTE from rfl, rhoTEOfUE_toTE]
      exact h1
    | _ => simp [UE.toTE] at hsE
  · intro a ht
    obtain ⟨s, hs, hsE⟩ := hmem _ ht
    cases s with
    | atan a' =>
      simp only [UE.toTE, TE.atan.injEq] at hsE
      subst hsE
      have h1 := hR.2.2.2.1 a' hs
      rw [UE.val_toTE x S C (rhoTEOfUE ρU) a', hcomp,
        show TE.atan a'.toTE = (UE.atan a').toTE from rfl, rhoTEOfUE_toTE]
      exact h1
    | _ => simp [UE.toTE] at hsE
  · intro c ht hc1 P hP
    obtain ⟨s, hs, hsE⟩ := hmem _ ht
    cases s with
    | log a' =>
      cases a' with
      | cst q =>
        simp only [UE.toTE, TE.log.injEq, TE.cst.injEq] at hsE
        subst hsE
        have h1 := hR.2.2.2.2 q hs hc1 P hP
        rwa [show TE.log (TE.cst q) = (UE.log (.cst q)).toTE from rfl, rhoTEOfUE_toTE]
      | _ => simp [UE.toTE] at hsE
    | _ => simp [UE.toTE] at hsE

/-- Core equivalence when `e.nodes` and `TE.val ... e` match `u` at `b = .x`. -/
theorem model_trig_iff_trigB_of_eq {e : TE} {u : UT}
    (hn : e.nodes = (u.shadow .x).nodes.map UE.toTE)
    (hv : ∀ (x S C : E) (ρT : TE → E), TE.val x S C ρT e = u.val x (fun s ↦ ρT s.toTE) S C)
    (v : E) :
    (Problem.trig e).Model Kc E v ↔ (Problem0.trigB .x u).Model Kc E v := by
  constructor
  · rintro ⟨x, S, C, ρT, hx, hS, hCd, hSC, hR, hG, rfl⟩
    refine ⟨x, S, C, fun s ↦ ρT s.toTE, hx, realizes_shadow_of_te hn x S C ρT hR,
      by simp [UE.val, hx, hS], by simp [UE.val, hx, hCd], hSC, ?_, hv x S C ρT⟩
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | rfl | rfl | ⟨t, ht, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inr rfl)))
    · have ht' : t ∈ e.nodes := ht
      rw [hn] at ht'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'
      exact subset_adjoin Kc _ (Or.inr ⟨s, hs, rfl⟩)
  · rintro ⟨x, S, C, ρU, hx, hR, hS, hCd, hSC, hG, rfl⟩
    have hS' : S′ = C := by simpa [UE.val, hx] using hS
    have hCd' : C′ = -S := by simpa [UE.val, hx] using hCd
    have hcomp : (fun s ↦ rhoTEOfUE ρU s.toTE) = ρU := funext (rhoTEOfUE_toTE ρU)
    refine ⟨x, S, C, rhoTEOfUE ρU, hx, hS', hCd', hSC, realizes_te_of_shadow hn x S C ρU hR,
      ?_, ?_⟩
    · intro z
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w ((rfl | rfl | hrfl) | ⟨s, hs, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inl rfl)
      · exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      · rw [Set.mem_singleton_iff.mp hrfl]
        exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
      · have hst : s.toTE ∈ e.nodes := by rw [hn]; exact List.mem_map_of_mem hs
        rw [← rhoTEOfUE_toTE ρU s]
        exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr ⟨s.toTE, hst, rfl⟩)))
    · rw [hv x S C (rhoTEOfUE ρU), hcomp]

/-- **Model equivalence for every `u : UT` embedded into `TE` (`b = x`).** -/
theorem model_trig_toTE_iff (u : UT) (v : E) :
    (Problem.trig u.toTE).Model Kc E v ↔ (Problem0.trigB .x u).Model Kc E v :=
  model_trig_iff_trigB_of_eq (UT.nodes_toTE u) (fun x S C ρT ↦ UT.val_toTE x S C ρT u) v

/-- **Model equivalence for `e : TE` with `e.toUT = some u` (`b = x`).** -/
theorem model_trig_iff_trigB {e : TE} {u : UT} (hu : e.toUT = some u) (v : E) :
    (Problem.trig e).Model Kc E v ↔ (Problem0.trigB .x u).Model Kc E v :=
  model_trig_iff_trigB_of_eq (TE.nodes_of_toUT hu)
    (fun x S C ρT ↦ TE.val_of_toUT x S C ρT hu) v

end BridgeAux

/-! ### Euler complex-exponential model bridge (`UT` ↔ `UE` via `E(i)` and `ConstDescent`) -/

section EulerBridge

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
/-- **Real/general trig model to Euler complex-exponential model (`ConstDescent` bridge).**
Every model of `Problem0.trigB b u` (passing `trigChk b u`) embeds into the constant extension
`M = E(i)` (`i² = −1`, `i′ = 0`) as a `Problem.Model (constants M) M (.uni (u.read b))`, and
constant descent (`hasElementaryIntegral_const_ext_iff`) shows elementary integrability is
preserved and reflected. -/
theorem trigB_to_uni_model (b : UE) (u : UT) (hchk : trigChk b u = true)
    (hC : ∀ c : Kc, c′ = 0) (v : E) (hv : (Problem0.trigB b u).Model Kc E v) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra E M) (_ : Differential M)
      (_ : DifferentialAlgebra E M) (_ : CharZero M),
      (∀ z : M, z ∈ IntermediateField.adjoin E {c : M | c′ = 0}) ∧
      (Problem.uni (u.read b)).Model (constants M) M (algebraMap E M v) ∧
      (HasElementaryIntegral v ↔ HasElementaryIntegral (algebraMap E M v)) := by
  classical
  obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
  simp only [trigChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hκn, hτn⟩, hτm⟩ := hchk
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure E, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0] at hi; norm_num at hi
  have hi' : i′ = 0 := by
    have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  have hMc : DerivClosed (adjoin E ({i} : Set (AlgebraicClosure E))) := by
    have h := (derivClosed_bot (F := E) (K := AlgebraicClosure E)).adjoin_set {i} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hi']
      exact zero_mem _)
    rwa [bot_sup_eq] at h
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField E (AlgebraicClosure E),
      M = adjoin E ({i} : Set (AlgebraicClosure E)) := ⟨_, rfl⟩
  have hiM : i ∈ M := by rw [hMdef]; exact mem_adjoin_simple_self E i
  rw [← hMdef] at hMc
  let _ : Differential M := differentialOfDerivClosed hMc
  have _ : DifferentialAlgebra M (AlgebraicClosure E) := differentialAlgebra_of_derivClosed hMc
  have _ : DifferentialAlgebra E M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure E) k)⟩
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  obtain ⟨iM, hiMdef⟩ : ∃ iM : M, iM = ⟨i, hiM⟩ := ⟨_, rfl⟩
  have hiM2 : iM ^ 2 = -1 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [hiMdef, map_pow, map_neg, map_one]
    exact hi
  have hiM' : iM′ = 0 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [map_zero, ← deriv_algebraMap, hiMdef]
    exact hi'
  have hiM0 : iM ≠ 0 := fun h0 ↦ by rw [h0] at hiM2; norm_num at hiM2
  obtain ⟨φ, hφ⟩ : ∃ φ : E →+* M, φ = algebraMap E M := ⟨_, rfl⟩
  have hφd : ∀ z : E, (φ z)′ = φ (z′) := fun z ↦ by rw [hφ, deriv_algebraMap]
  obtain ⟨tM, htMdef⟩ : ∃ tM : M, tM = φ C + iM * φ S := ⟨_, rfl⟩
  have hSCM : φ S ^ 2 + φ C ^ 2 = 1 := by rw [← map_pow, ← map_pow, ← map_add, hSC, map_one]
  have htM1 : tM * (φ C - iM * φ S) = 1 := by
    rw [htMdef]
    linear_combination hSCM - φ S ^ 2 * hiM2
  have htM0 : tM ≠ 0 := left_ne_zero_of_mul_eq_one htM1
  have htinv : tM⁻¹ = φ C - iM * φ S := (eq_inv_of_mul_eq_one_right htM1).symm
  have htM' : tM′ = iM * φ ((UE.val x ρ b)′) * tM := by
    rw [htMdef, map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hS, hCd, map_neg, map_mul, map_mul]
    linear_combination (-(φ ((UE.val x ρ b)′) * φ S)) * hiM2
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : UE → M, ρ' = fun s ↦
      if s = UT.kap then iM else if s = UT.tau b then tM else φ (ρ s) := ⟨_, rfl⟩
  have hκτ : UT.kap ≠ UT.tau b := fun h0 ↦ by cases h0
  have hρ'κ : ρ' (.root 2 (.cst (-1))) = iM := by simp [hρ'def, UT.kap]
  have hρ'τ : ρ' (.exp (.mul (.root 2 (.cst (-1))) b)) = tM := by
    rw [hρ'def]
    change (if UT.tau b = UT.kap then iM else if UT.tau b = UT.tau b then tM else _) = tM
    have hne : UT.tau b ≠ UT.kap := fun h0 ↦ hκτ h0.symm
    simp [hne]
  have hρ'sh : ∀ s ∈ (u.shadow b).nodes, ρ' s = φ (ρ s) := fun s hs ↦ by
    rw [hρ'def]
    have h1 : s ≠ UT.kap := fun h0 ↦ hκn (h0 ▸ hs)
    have h2 : s ≠ UT.tau b := fun h0 ↦ hτn (h0 ▸ hs)
    simp [h1, h2]
  have hvalmap : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ (u.shadow b).nodes) →
      UE.val (φ x) ρ' w = φ (UE.val x ρ w) :=
    fun w hw ↦ val_map φ x ρ ρ' w (fun s hs ↦ hρ'sh s (hw s hs))
  have hbsub : ∀ s ∈ b.nodes, s ∈ (u.shadow b).nodes := fun s hs ↦ List.mem_append_left _ hs
  have hcsub : ∀ s ∈ (u.core).nodes, s ∈ (u.shadow b).nodes :=
    fun s hs ↦ List.mem_append_right _ hs
  have hrn : ∀ s ∈ (u.read b).nodes, s = UT.kap ∨ s = UT.tau b ∨ s ∈ (u.shadow b).nodes :=
    fun s hs ↦ by
      rcases read_nodes b u s hs with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (hbsub s h1))
      · exact Or.inr (Or.inr (hcsub s h1))
  have hsubn : ∀ s ∈ (u.shadow b).nodes, ∀ r ∈ s.nodes, r ∈ (u.shadow b).nodes :=
    fun s hs r hr ↦ nodes_sub _ s hs r hr
  have hshr : ∀ s ∈ (u.shadow b).nodes, s ∈ (u.read b).nodes := fun s hs ↦ by
    rcases List.mem_append.mp hs with h1 | h1
    · refine nodes_sub _ (UT.tau b) hτm s ?_
      simp only [UT.tau, UE.nodes, List.mem_append]
      exact Or.inl (Or.inr h1)
    · exact core_nodes_read b u s h1
  have hR' : Realizes (φ x) ρ' (u.read b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · obtain ⟨rfl, rfl⟩ : n = 2 ∧ a = .cst (-1) := by simpa [UT.kap] using h1
        rw [hρ'κ, hiM2]; simp [UE.val]
      · cases h1
      · rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr)),
          ← map_pow, hR.1 n a h1]
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · obtain rfl : a = .mul (.root 2 (.cst (-1))) b := by simpa [UT.tau, UT.kap] using h1
        have e2 : UE.val (φ x) ρ' (.mul (.root 2 (.cst (-1))) b) = iM * φ (UE.val x ρ b) := by
          rw [UE.val, hvalmap b hbsub]
          change ρ' (.root 2 (.cst (-1))) * _ = _
          rw [hρ'κ]
        rw [hρ'τ, e2]
        refine ⟨?_, htM0⟩
        rw [Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, htM']
      · obtain ⟨hd, hne⟩ := hR.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_mul], fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_div₀], fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        refine ⟨by rw [hφd, hφd, hd, map_div₀, map_add, map_one, map_pow], fun h0 ↦ hne ?_⟩
        apply φ.injective
        rw [map_zero, map_add, map_one, map_pow]
        exact h0
    · intro q hmem hq1 P hP
      rcases hrn _ hmem with h1 | h1 | h1
      · cases h1
      · cases h1
      · have h2 := hR.2.2.2.2 q h1 hq1 P hP
        rw [hρ'sh _ h1]
        intro h0
        apply h2
        apply φ.injective
        rw [map_zero, ← h0, Polynomial.hom_eval₂,
          Subsingleton.elim (φ.comp (algebraMap ℚ E)) (algebraMap ℚ M)]
  have hx' : (φ x)′ = 1 := by rw [hφd, hx, map_one]
  have hG' : Gen (constants M) (φ x) ρ' (u.read b) := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (insert (φ x) (ρ' '' {s | s ∈ (u.read b).nodes}))).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]; exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]; exact subset_adjoin (constants M) _ (Set.mem_insert _ _)
    have hnT : ∀ s ∈ (u.read b).nodes, ρ' s ∈ Ts := fun s hs ↦ by
      rw [hTs]; exact subset_adjoin (constants M) _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    have hiT : iM ∈ Ts := hcT _ hiM'
    have htT : tM ∈ Ts := by
      have := hnT _ hτm
      rwa [show ρ' (UT.tau b) = tM from hρ'τ] at this
    have hSM : φ S ∈ Ts := by
      have hne : iM + iM ≠ 0 := fun h0 ↦ by
        have : (2 : M) * iM = 0 := by linear_combination h0
        exact hiM0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
      have hSe : φ S = (tM - tM⁻¹) / (iM + iM) := by rw [eq_div_iff hne, htinv, htMdef]; ring
      rw [hSe]
      exact div_mem (sub_mem htT (inv_mem htT)) (add_mem hiT hiT)
    have hCM : φ C ∈ Ts := by
      have hCe : φ C = tM - iM * φ S := by rw [htMdef]; ring
      rw [hCe]
      exact sub_mem htT (mul_mem hiT hSM)
    have hET : ∀ z : E, φ z ∈ Ts := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (u.shadow b).nodes})) := hG z
      have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪
          (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (u.shadow b).nodes})) ≤ Ts.comap φ := by
        rw [Subfield.closure_le]
        rintro w (⟨k, rfl⟩ | (hw | hw | hw) | ⟨s, hs, rfl⟩)
        · exact hcT _ (by rw [hφd, deriv_algebraMap, hC, map_zero, map_zero])
        · rw [hw]; exact hxT
        · rw [hw]; exact hSM
        · rw [Set.mem_singleton_iff.mp hw]; exact hCM
        · change φ (ρ s) ∈ Ts
          rw [← hρ'sh s hs]
          exact hnT s (hshr s hs)
      exact hle hz
    rintro ⟨zv, hzv⟩
    have hzM : zv ∈
        Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) := by
      have h2 : zv ∈ adjoin E ({i} : Set (AlgebraicClosure E)) := by rw [← hMdef]; exact hzv
      exact h2
    have hle : Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) ≤
        Ts.map (algebraMap M (AlgebraicClosure E)) := by
      rw [Subfield.closure_le]
      rintro w (⟨k, rfl⟩ | hw)
      · exact ⟨φ k, hET k, by rw [hφ]; rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨iM, hiT, by rw [hiMdef]; rfl⟩
    obtain ⟨z', hz'T, hz'⟩ := hle hzM
    have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
    rw [hzz, hTs] at hz'T
    exact hz'T
  have hcs1 : ∀ k : ℕ, (UT.csK S C k).2 ^ 2 + (UT.csK S C k).1 ^ 2 = 1 := by
    intro k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih => simp only [UT.csK]; linear_combination (S ^ 2 + C ^ 2) * ih + hSC
  have hpow : ∀ k : ℕ, tM ^ k = φ (UT.csK S C k).1 + iM * φ (UT.csK S C k).2 := by
    intro k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      rw [pow_succ, ih, htMdef]
      simp only [UT.csK, map_sub, map_add, map_mul]
      linear_combination (φ (UT.csK S C k).2 * φ S) * hiM2
  have hpowinv : ∀ k : ℕ, (tM ^ k)⁻¹ = φ (UT.csK S C k).1 - iM * φ (UT.csK S C k).2 := by
    intro k
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h1 : φ (UT.csK S C k).2 ^ 2 + φ (UT.csK S C k).1 ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hcs1 k, map_one]
    rw [hpow k]
    linear_combination h1 - φ (UT.csK S C k).2 ^ 2 * hiM2
  have hval : ∀ e' : UT, (∀ s ∈ (e'.core).nodes, s ∈ (u.shadow b).nodes) →
      UE.val (φ x) ρ' (e'.read b) = φ (e'.val x ρ S C) := by
    intro e'
    induction e' with
    | u w => intro hw; exact hvalmap w hw
    | add a c iha ihc =>
      intro hw
      simp only [UT.read, UT.val, UE.val, map_add]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hw
      simp only [UT.read, UT.val, UE.val, map_mul]
      rw [iha (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hw; simp only [UT.read, UT.val, UE.val, map_neg]; rw [iha hw]
    | inv a iha =>
      intro hw; simp only [UT.read, UT.val, UE.val, map_inv₀]; rw [iha hw]
    | sinK k =>
      intro _
      simp only [UT.read, UE.val, UT.val, UT.upow_val, UT.tau, UT.kap, hρ'κ, hρ'τ]
      have h2 : ((2 : ℚ) : M) * iM ≠ 0 := mul_ne_zero (by norm_num) hiM0
      rw [hpowinv, hpow, mul_inv_eq_iff_eq_mul₀ h2]
      push_cast; ring
    | cosK k =>
      intro _
      simp only [UT.read, UE.val, UT.val, UT.upow_val, UT.tau, UT.kap, hρ'τ]
      rw [hpowinv, hpow]; push_cast; ring
  have hconstGen : ∀ z : M, z ∈ adjoin E {c : M | c′ = 0} := by
    rintro ⟨zv, hzv⟩
    have hzM : zv ∈
        Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) := by
      have h2 : zv ∈ adjoin E ({i} : Set (AlgebraicClosure E)) := by rw [← hMdef]; exact hzv
      exact h2
    have hle : Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) ≤
        (adjoin E {c : M | c′ = 0}).toSubfield.map (algebraMap M (AlgebraicClosure E)) := by
      rw [Subfield.closure_le]
      rintro w (⟨k, rfl⟩ | hw)
      · exact ⟨algebraMap E M k, (adjoin E {c : M | c′ = 0}).algebraMap_mem k, rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨iM, subset_adjoin E {c : M | c′ = 0} hiM', by rw [hiMdef]; rfl⟩
    obtain ⟨z', hz'T, hz'⟩ := hle hzM
    have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
    rwa [← hzz]
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hconstGen, ⟨φ x, ρ', hx', hR', hG', ?_⟩,
    (hasElementaryIntegral_const_ext_iff hconstGen (u.val x ρ S C)).symm⟩
  rw [← hφ, ← hval u hcsub]

set_option maxHeartbeats 3200000 in
/-- **Euler complex-exponential model to trig model (converse bridge).**
Every `Problem.Model Kc E (.uni (u.read b)) v` (passing `trigChk b u`, with `Kc` the constants of
`E`) is already a `Problem0.Model Kc E (.trigB b u) v` in the same field `E`, with
`S = (τ − τ⁻¹)/(2i)` and `C = (τ + τ⁻¹)/2`. -/
theorem uni_to_trigB_model (b : UE) (u : UT) (hchk : trigChk b u = true)
    (_hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : (Problem.uni (u.read b)).Model Kc E v) :
    (Problem0.trigB b u).Model Kc E v := by
  obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
  simp only [trigChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hκn, hτn⟩, hτm⟩ := hchk
  have hκm : UT.kap ∈ (u.read b).nodes :=
    nodes_sub _ (UT.tau b) hτm UT.kap (by simp [UT.tau, UT.kap, UE.nodes])
  have hshr : ∀ s ∈ (u.shadow b).nodes, s ∈ (u.read b).nodes := fun s hs ↦ by
    rcases List.mem_append.mp hs with h1 | h1
    · refine nodes_sub _ (UT.tau b) hτm s ?_
      simp only [UT.tau, UE.nodes, List.mem_append]
      exact Or.inl (Or.inr h1)
    · exact core_nodes_read b u s h1
  set iE : E := ρ UT.kap with hiE
  set τ : E := ρ (UT.tau b) with hτ
  have hi2 : iE ^ 2 = -1 := by
    have h1 := hR.1 2 (.cst (-1)) hκm
    change iE ^ 2 = UE.val x ρ (.cst (-1)) at h1
    simpa [UE.val] using h1
  have hi0 : iE ≠ 0 := fun h0 ↦ by rw [h0] at hi2; norm_num at hi2
  have hi' : iE′ = 0 := by
    have h1 : (iE ^ 2)′ = 0 := by rw [hi2]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : E) * iE ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : E) * iE ^ (2 - 1) * iE′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  obtain ⟨hτd, hτ0⟩ := hR.2.1 (.mul UT.kap b) hτm
  have hτ_ne : τ ≠ 0 := hτ0
  have hτ' : τ′ = iE * (UE.val x ρ b)′ * τ := by
    change (ρ (.exp (.mul UT.kap b)))′ = _
    rw [hτd]
    change (iE * UE.val x ρ b)′ * τ = _
    rw [Derivation.leibniz, hi', smul_zero, add_zero, smul_eq_mul]
  have h20 : (2 : E) ≠ 0 := two_ne_zero
  have h2i0 : 2 * iE ≠ 0 := mul_ne_zero h20 hi0
  have h2' : (2 : E)′ = 0 := by
    rw [show (2 : E) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
  set S : E := (τ - τ⁻¹) / (2 * iE) with hSdef
  set C : E := (τ + τ⁻¹) / 2 with hCdef
  have hτCS : τ = C + iE * S := by
    rw [hCdef, hSdef]
    field_simp
    ring
  have hτinvCS : τ⁻¹ = C - iE * S := by
    rw [hCdef, hSdef]
    field_simp
    ring
  have hSC : S ^ 2 + C ^ 2 = 1 := by
    have h1 : (C + iE * S) * (C - iE * S) = 1 := by
      rw [← hτCS, ← hτinvCS, mul_inv_cancel₀ hτ_ne]
    linear_combination h1 + S ^ 2 * hi2
  have hτinv' : (τ⁻¹)′ = -(iE * (UE.val x ρ b)′ * τ⁻¹) := by
    rw [Derivation.leibniz_inv, hτ']
    simp only [smul_eq_mul]
    field_simp
  have hS' : S′ = (UE.val x ρ b)′ * C := by
    rw [hSdef, hCdef, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
      Derivation.leibniz, h2', hi']
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [map_sub, hτ', hτinv']
    field_simp
    ring
  have hCd' : C′ = -((UE.val x ρ b)′ * S) := by
    rw [hCdef, hSdef, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, h2']
    simp only [smul_eq_mul, mul_zero]
    rw [map_add, hτ', hτinv']
    field_simp
    linear_combination (UE.val x ρ b)′ * (τ ^ 2 - 1) * hi2
  have hRsh : UE.Realizes x ρ (u.shadow b) :=
    ⟨fun n a hm ↦ hR.1 n a (hshr _ hm),
     fun a hm ↦ hR.2.1 a (hshr _ hm),
     fun a hm ↦ hR.2.2.1 a (hshr _ hm),
     fun a hm ↦ hR.2.2.2.1 a (hshr _ hm),
     fun q hm hq P hP ↦ hR.2.2.2.2 q (hshr _ hm) hq P hP⟩
  have hGsh : ∀ z : E, z ∈ adjoin Kc
      (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (u.shadow b).nodes}) := by
    obtain ⟨ik, hik⟩ := hconst iE hi'
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · have hs' : s ∈ (u.read b).nodes := hs
      rcases read_nodes b u s hs' with rfl | rfl | h1 | h1
      · change iE ∈ _
        rw [← hik]
        exact (adjoin Kc _).algebraMap_mem ik
      · change τ ∈ _
        rw [hτCS]
        refine add_mem (subset_adjoin Kc _ (Or.inl (Or.inr (Or.inr rfl))))
          (mul_mem ?_ (subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))))
        rw [← hik]
        exact (adjoin Kc _).algebraMap_mem ik
      · exact subset_adjoin Kc _ (Or.inr ⟨s, List.mem_append_left _ h1, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inr ⟨s, List.mem_append_right _ h1, rfl⟩)
  have hpow : ∀ k : ℕ, τ ^ k = (UT.csK S C k).1 + iE * (UT.csK S C k).2 := by
    intro k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      rw [pow_succ, ih, hτCS]
      simp only [UT.csK]
      linear_combination ((UT.csK S C k).2 * S) * hi2
  have hcs1 : ∀ k : ℕ, (UT.csK S C k).2 ^ 2 + (UT.csK S C k).1 ^ 2 = 1 := by
    intro k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih => simp only [UT.csK]; linear_combination (S ^ 2 + C ^ 2) * ih + hSC
  have hpowinv : ∀ k : ℕ, (τ ^ k)⁻¹ = (UT.csK S C k).1 - iE * (UT.csK S C k).2 := by
    intro k
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    rw [hpow k]
    linear_combination hcs1 k - (UT.csK S C k).2 ^ 2 * hi2
  have hval : ∀ e' : UT, UE.val x ρ (e'.read b) = e'.val x ρ S C := by
    intro e'
    induction e' with
    | u _ => rfl
    | add a c iha ihc => simp [UT.read, UE.val, UT.val, iha, ihc]
    | mul a c iha ihc => simp [UT.read, UE.val, UT.val, iha, ihc]
    | neg a iha => simp [UT.read, UE.val, UT.val, iha]
    | inv a iha => simp [UT.read, UE.val, UT.val, iha]
    | sinK k =>
      simp only [UT.read, UE.val, UT.val, UT.upow_val]
      change (τ ^ k + -(τ ^ k)⁻¹) * (((2 : ℚ) : E) * iE)⁻¹ = _
      have h2 : ((2 : ℚ) : E) * iE ≠ 0 := mul_ne_zero (by norm_num) hi0
      rw [hpowinv, hpow, mul_inv_eq_iff_eq_mul₀ h2]
      push_cast; ring
    | cosK k =>
      simp only [UT.read, UE.val, UT.val, UT.upow_val]
      change (τ ^ k + (τ ^ k)⁻¹) * ((1 / 2 : ℚ) : E) = _
      rw [hpowinv, hpow]; push_cast; ring
  exact ⟨x, S, C, ρ, hx, hRsh, hS', hCd', hSC, hGsh, hval u⟩

end EulerBridge

/-! ### Lifting `UT` deciders at `b = x` directly onto `TE` / `Problem.trig` -/

/-- Lift any `UT` decider (at argument `b = x`) to `TE` via `TE.toUT`. -/
def liftTrigTE (D : UT → Option Bool) (e : TE) : Option Bool :=
  e.toUT.bind D

/-- Lift a `UT` class predicate to `TE` via `TE.toUT`. -/
def liftTrigCls (cls : UT → Bool) (e : TE) : Bool :=
  match e.toUT with
  | some u => cls u
  | none => false

theorem liftTrigTE_total {cls : UT → Bool} {D : UT → Option Bool}
    (htot : ∀ u, cls u = true → (D u).isSome = true) (e : TE)
    (h : liftTrigCls cls e = true) : (liftTrigTE D e).isSome = true := by
  unfold liftTrigCls at h
  unfold liftTrigTE
  rcases hu : e.toUT with _ | u
  · rw [hu] at h; cases h
  · rw [hu] at h
    rw [Option.bind_some]
    exact htot u h

theorem liftTrigTE_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (D : UT → Option Bool)
    (hD : ∀ (u : UT) (ans : Bool), D u = some ans →
      (∀ c : Kc, c′ = 0) → ∀ v : E, (Problem0.trigB .x u).Model Kc E v →
      (ans = true ↔ HasElementaryIntegral v))
    (e : TE) (ans : Bool) (h : liftTrigTE D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (v : E) (hv : (Problem.trig e).Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v := by
  unfold liftTrigTE at h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  exact hD u ans h hC v ((model_trig_iff_trigB hu v).mp hv)

/-- **The class of `tDecide .x` on `TE`**: `e.toUT = some u` and `tClass0 .x u`. -/
def clsTrig0 (e : TE) : Bool := liftTrigCls (tClass0 .x) e

/-- **`tDecide .x` lifted to `TE`.** -/
def tDecideBridgeTE (e : TE) : Option Bool := liftTrigTE (tDecide .x) e

theorem tDecideBridgeTE_total (e : TE) (h : clsTrig0 e = true) :
    (tDecideBridgeTE e).isSome = true :=
  liftTrigTE_total (tDecide_total .x) e h

theorem tDecideBridgeTE_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : TE) (ans : Bool) (h : tDecideBridgeTE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (v : E) (hv : (Problem.trig e).Model Kc E v) :
    ans = true ↔ HasElementaryIntegral v :=
  liftTrigTE_spec (tDecide .x)
    (fun u ans h hC v hv ↦ by
      obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
      exact tDecide_spec .x u ans h hC x ρ S C hx hR hS hCd hSC hG)
    e ans h hC v hv

end Uni
