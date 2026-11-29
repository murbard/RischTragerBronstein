import RischTragerBronstein.Mixed.UnifiedRepl
import RischTragerBronstein.Mixed.UnifiedTrig
import RischTragerBronstein.Elementary.Closed
import RischTragerBronstein.Mixed.TanExt

/-!
# A decision in the subfield of the expression, under an exponential generator of the field

`e₀` is an expression whose nodes do not generate the field `E`: one more generator `θ`, an
exponential of an element of the field `N` of `e₀` (`θ′ = a′ θ`), is needed. `N` is closed under
the derivation (`node_deriv_mem`), `ρ` realizes `e₀` in `N`, and `E = N(θ)` is an elementary
extension of `N`, so the decision of `uDecideS` on `e₀` — taken in `N` — is the decision in `E`
(`sub_spec`, `hasElementaryIntegral_elementary_iff`).

With `u = log x` (`UnifiedSubst`): for `e = g(log x)/x` the expression in `u` is `g(u)`, without
the node `exp u = x`, and `x` is the exponential generator: `uDecideL0`, `uDecideL0_spec`.
`1/(x √(log² x + 1))` is `1/√(u² + 1)` over `C(u, √(u²+1))`, decided as an algebraic function,
not in the tower `C(u, √(u²+1), eᵘ)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `a = x · a₀`. -/
def mulX : UE → Option UE
  | .x => some (.cst 1)
  | .mul a b =>
    match mulX a with
    | some a₀ => some (.mul a₀ b)
    | none => (mulX b).map fun b₀ ↦ .mul a b₀
  | .neg a => (mulX a).map .neg
  | _ => none

/-- `e = x⁻¹ · g`. -/
def divX : UE → Option UE
  | .inv a => (mulX a).map .inv
  | .mul a b =>
    match divX a with
    | some g => some (.mul g b)
    | none => (divX b).map fun g ↦ .mul a g
  | .neg a => (divX a).map .neg
  | .add a b => (divX a).bind fun ga ↦ (divX b).map fun gb ↦ .add ga gb
  | _ => none

/-- The root nodes have a positive order. -/
def rootsPos (e : UE) : Bool :=
  e.nodes.all fun n ↦
    match n with
    | .root k _ => k != 0
    | _ => true

lemma rootsPos_spec {e : UE} (h : rootsPos e = true) (k : ℕ) (a : UE)
    (hn : UE.root k a ∈ e.nodes) : k ≠ 0 := by
  have := (List.all_eq_true.mp h) _ hn
  simpa using this

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma mulX_val : ∀ (a a₀ : UE), mulX a = some a₀ → UE.val x ρ a = x * UE.val x ρ a₀
  | .x, a₀, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val]
  | .mul a b, r, h => by
    rcases hm : mulX a with _ | a₁
    · simp only [mulX, hm] at h
      obtain ⟨b₀, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val]
      rw [mulX_val b b₀ hb]
      ring
    · simp only [mulX, hm] at h
      obtain rfl := Option.some.inj h
      simp only [UE.val]
      rw [mulX_val a a₁ hm]
      ring
  | .neg a, r, h => by
    simp only [mulX] at h
    obtain ⟨a₀, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [mulX_val a a₀ ha]
    ring
  | .cst q, r, h => by simp [mulX] at h
  | .add a b, r, h => by simp [mulX] at h
  | .inv a, r, h => by simp [mulX] at h
  | .root k a, r, h => by simp [mulX] at h
  | .exp a, r, h => by simp [mulX] at h
  | .log a, r, h => by simp [mulX] at h
  | .atan a, r, h => by simp [mulX] at h

lemma divX_val : ∀ (e g : UE), divX e = some g → UE.val x ρ e = x⁻¹ * UE.val x ρ g
  | .inv a, r, h => by
    simp only [divX] at h
    obtain ⟨a₀, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [mulX_val x ρ a a₀ ha, mul_inv]
  | .mul a b, r, h => by
    rcases hm : divX a with _ | g
    · simp only [divX, hm] at h
      obtain ⟨g, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val]
      rw [divX_val b g hb]
      ring
    · simp only [divX, hm] at h
      obtain rfl := Option.some.inj h
      simp only [UE.val]
      rw [divX_val a g hm]
      ring
  | .neg a, r, h => by
    simp only [divX] at h
    obtain ⟨g, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [divX_val a g ha]
    ring
  | .add a b, r, h => by
    simp only [divX] at h
    obtain ⟨ga, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [divX_val a ga ha, divX_val b gb hb]
    ring
  | .x, r, h => by simp [divX] at h
  | .cst q, r, h => by simp [divX] at h
  | .root k a, r, h => by simp [divX] at h
  | .exp a, r, h => by simp [divX] at h
  | .log a, r, h => by simp [divX] at h
  | .atan a, r, h => by simp [divX] at h

end Val

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- Realization depends on the nodes only. -/
lemma realizes_mono {x : E} {ρ : UE → E} {e₁ e₂ : UE} (h : ∀ n ∈ e₁.nodes, n ∈ e₂.nodes)
    (hR : Realizes x ρ e₂) : Realizes x ρ e₁ :=
  ⟨fun k a hn ↦ hR.1 k a (h _ hn), fun a hn ↦ hR.2.1 a (h _ hn), fun a hn ↦ hR.2.2.1 a (h _ hn),
    fun a hn ↦ hR.2.2.2.1 a (h _ hn), fun c hn ↦ hR.2.2.2.2 c (h _ hn)⟩

/-- The derivative of a value lies in a field that contains `x`, `x′`, the values of the nodes
and their derivatives. -/
lemma deriv_val_mem (M : IntermediateField Kc E) (x : E) (ρ : UE → E) (hx : x ∈ M)
    (hx' : x′ ∈ M) : ∀ m : UE, (∀ n ∈ m.nodes, ρ n ∈ M ∧ (ρ n)′ ∈ M) → (UE.val x ρ m)′ ∈ M
  | .x, _ => hx'
  | .cst q, _ => by
    show ((q : ℚ) : E)′ ∈ M
    rw [Differential.deriv_ratCast_L]
    exact zero_mem _
  | .add a b, h => by
    have ha := deriv_val_mem M x ρ hx hx' a fun n hn ↦
      h n (by simp only [nodes, List.mem_append]; exact Or.inl hn)
    have hb := deriv_val_mem M x ρ hx hx' b fun n hn ↦
      h n (by simp only [nodes, List.mem_append]; exact Or.inr hn)
    simp only [UE.val, map_add]
    exact add_mem ha hb
  | .mul a b, h => by
    have ha := deriv_val_mem M x ρ hx hx' a fun n hn ↦
      h n (by simp only [nodes, List.mem_append]; exact Or.inl hn)
    have hb := deriv_val_mem M x ρ hx hx' b fun n hn ↦
      h n (by simp only [nodes, List.mem_append]; exact Or.inr hn)
    have hva := val_mem_of_nodes x ρ M hx a fun n hn ↦
      (h n (by simp only [nodes, List.mem_append]; exact Or.inl hn)).1
    have hvb := val_mem_of_nodes x ρ M hx b fun n hn ↦
      (h n (by simp only [nodes, List.mem_append]; exact Or.inr hn)).1
    simp only [UE.val]
    rw [Derivation.leibniz]
    exact add_mem (mul_mem hva hb) (mul_mem hvb ha)
  | .neg a, h => by
    have ha := deriv_val_mem M x ρ hx hx' a fun n hn ↦ h n (by simpa only [nodes] using hn)
    simp only [UE.val, map_neg]
    exact neg_mem ha
  | .inv a, h => by
    have ha := deriv_val_mem M x ρ hx hx' a fun n hn ↦ h n (by simpa only [nodes] using hn)
    have hva := val_mem_of_nodes x ρ M hx a fun n hn ↦ (h n (by simpa only [nodes] using hn)).1
    simp only [UE.val]
    rw [Derivation.leibniz_inv]
    exact mul_mem (neg_mem (pow_mem (inv_mem hva) 2)) ha
  | .root k a, h => (h _ (by simp [nodes])).2
  | .exp a, h => (h _ (by simp [nodes])).2
  | .log a, h => (h _ (by simp [nodes])).2
  | .atan a, h => (h _ (by simp [nodes])).2

set_option maxHeartbeats 800000 in
-- one case per kind of node
/-- **The derivatives of the nodes** lie in a field that contains `x`, `x′` and the values of
the nodes of `e₀`. -/
lemma node_deriv_mem (M : IntermediateField Kc E) (x : E) (ρ : UE → E) (hx : x ∈ M)
    (hx' : x′ ∈ M) (e₀ : UE) (hR : Realizes x ρ e₀) (hk : rootsPos e₀ = true)
    (hM : ∀ n ∈ e₀.nodes, ρ n ∈ M) :
    ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) → ∀ n ∈ m.nodes, (ρ n)′ ∈ M
  | .x, _, n, hn => by simp [nodes] at hn
  | .cst q, _, n, hn => by simp [nodes] at hn
  | .add a b, h, n, hn => by
    simp only [nodes, List.mem_append] at hn
    rcases hn with hn | hn
    · exact node_deriv_mem M x ρ hx hx' e₀ hR hk hM a
        (fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inl hs)) n hn
    · exact node_deriv_mem M x ρ hx hx' e₀ hR hk hM b
        (fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inr hs)) n hn
  | .mul a b, h, n, hn => by
    simp only [nodes, List.mem_append] at hn
    rcases hn with hn | hn
    · exact node_deriv_mem M x ρ hx hx' e₀ hR hk hM a
        (fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inl hs)) n hn
    · exact node_deriv_mem M x ρ hx hx' e₀ hR hk hM b
        (fun s hs ↦ h s (by simp only [nodes, List.mem_append]; exact Or.inr hs)) n hn
  | .neg a, h, n, hn =>
    node_deriv_mem M x ρ hx hx' e₀ hR hk hM a (fun s hs ↦ h s (by simpa only [nodes] using hs)) n
      (by simpa only [nodes] using hn)
  | .inv a, h, n, hn =>
    node_deriv_mem M x ρ hx hx' e₀ hR hk hM a (fun s hs ↦ h s (by simpa only [nodes] using hs)) n
      (by simpa only [nodes] using hn)
  | .root k a, h, n, hn => by
    have hsub : ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun s hs ↦
      h s (by simp only [nodes, List.mem_append]; exact Or.inl hs)
    have ih := node_deriv_mem M x ρ hx hx' e₀ hR hk hM a hsub
    simp only [nodes, List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact ih n hn
    · have hmem : UE.root k a ∈ e₀.nodes := h _ (by simp [nodes])
      have hv' := deriv_val_mem M x ρ hx hx' a fun s hs ↦ ⟨hM s (hsub s hs), ih s hs⟩
      have hpow := hR.1 k a hmem
      have htM := hM _ hmem
      by_cases ht : ρ (.root k a) = 0
      · rw [ht, map_zero]
        exact zero_mem _
      · have hk0 : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr (rootsPos_spec hk k a hmem)
        have h1 : (ρ (.root k a) ^ k)′ = (UE.val x ρ a)′ := by rw [hpow]
        rw [Derivation.leibniz_pow] at h1
        simp only [nsmul_eq_mul, smul_eq_mul] at h1
        have h2 : (ρ (.root k a))′ =
            (UE.val x ρ a)′ / ((k : E) * ρ (.root k a) ^ (k - 1)) :=
          eq_div_of_mul_eq (mul_ne_zero hk0 (pow_ne_zero _ ht)) (by rw [← h1]; ring)
        rw [h2]
        exact div_mem hv' (mul_mem (IntermediateField.natCast_mem M k) (pow_mem htM _))
  | .exp a, h, n, hn => by
    have hsub : ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun s hs ↦
      h s (by simp only [nodes, List.mem_append]; exact Or.inl hs)
    have ih := node_deriv_mem M x ρ hx hx' e₀ hR hk hM a hsub
    simp only [nodes, List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact ih n hn
    · have hmem : UE.exp a ∈ e₀.nodes := h _ (by simp [nodes])
      have hv' := deriv_val_mem M x ρ hx hx' a fun s hs ↦ ⟨hM s (hsub s hs), ih s hs⟩
      rw [(hR.2.1 a hmem).1]
      exact mul_mem hv' (hM _ hmem)
  | .log a, h, n, hn => by
    have hsub : ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun s hs ↦
      h s (by simp only [nodes, List.mem_append]; exact Or.inl hs)
    have ih := node_deriv_mem M x ρ hx hx' e₀ hR hk hM a hsub
    simp only [nodes, List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact ih n hn
    · have hmem : UE.log a ∈ e₀.nodes := h _ (by simp [nodes])
      have hv' := deriv_val_mem M x ρ hx hx' a fun s hs ↦ ⟨hM s (hsub s hs), ih s hs⟩
      have hv := val_mem_of_nodes x ρ M hx a fun s hs ↦ hM s (hsub s hs)
      rw [(hR.2.2.1 a hmem).1]
      exact div_mem hv' hv
  | .atan a, h, n, hn => by
    have hsub : ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun s hs ↦
      h s (by simp only [nodes, List.mem_append]; exact Or.inl hs)
    have ih := node_deriv_mem M x ρ hx hx' e₀ hR hk hM a hsub
    simp only [nodes, List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact ih n hn
    · have hmem : UE.atan a ∈ e₀.nodes := h _ (by simp [nodes])
      have hv' := deriv_val_mem M x ρ hx hx' a fun s hs ↦ ⟨hM s (hsub s hs), ih s hs⟩
      have hv := val_mem_of_nodes x ρ M hx a fun s hs ↦ hM s (hsub s hs)
      rw [(hR.2.2.2.1 a hmem).1]
      exact div_mem hv' (add_mem (one_mem _) (pow_mem hv 2))

set_option maxHeartbeats 3200000 in
-- instances on a subfield
/-- **The decision in the field of the expression, under an exponential generator.** `ρ`
realizes `e₀`; the field is generated by `x`, the nodes of `e₀` and one more element `θ`, an
exponential, a logarithm, an arctangent, a tangent or a root of an element `a` of the field `N` of `e₀`. Then the value of `uDecideS` on `e₀`
is the decision for the value of `e₀`. -/
theorem subG_spec (e₀ : UE) (ans : Bool)
    (hD : ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → Realizes x ρ e₀ → Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (hk : rootsPos e₀ = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e₀)
    (θ a : E) (ha : a ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e₀.nodes})))
    (hθ : (θ′ = a′ * θ ∧ θ ≠ 0) ∨ (θ′ = a′ / a ∧ a ≠ 0) ∨
      (θ′ = a′ / (1 + a ^ 2) ∧ 1 + a ^ 2 ≠ 0) ∨ θ′ = a′ * (1 + θ ^ 2) ∨
      (∃ k : ℕ, 0 < k ∧ θ ^ k = a))
    (hgen : ∀ z : E, z ∈ adjoin Kc (insert θ (insert x (ρ '' {s | s ∈ e₀.nodes})))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = insert x (ρ '' {s | s ∈ e₀.nodes}) := ⟨_, rfl⟩
  rw [← hS] at ha hgen
  obtain ⟨N, hN⟩ : ∃ N : IntermediateField Kc E, N = adjoin Kc S := ⟨_, rfl⟩
  have hxN : x ∈ N := by rw [hN, hS]; exact subset_adjoin Kc _ (Or.inl rfl)
  have hnN : ∀ n ∈ e₀.nodes, ρ n ∈ N := fun n hn ↦ by
    rw [hN, hS]; exact subset_adjoin Kc _ (Or.inr ⟨n, hn, rfl⟩)
  have hx'N : x′ ∈ N := by rw [hx]; exact one_mem _
  have hNc : DerivClosed N := by
    have h := (derivClosed_bot (F := Kc) (K := E)).adjoin_set S (by
      intro w hw
      refine (le_sup_right : adjoin Kc S ≤ ⊥ ⊔ adjoin Kc S) ?_
      rw [← hN]
      rw [hS] at hw
      rcases hw with rfl | ⟨n, hn, rfl⟩
      · exact hx'N
      · exact node_deriv_mem N x ρ hxN hx'N e₀ hR hk hnN e₀ (fun _ hs ↦ hs) n hn)
    rwa [bot_sup_eq, ← hN] at h
  letI : Differential N := differentialOfDerivClosed hNc
  haveI : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  haveI : DifferentialAlgebra Kc N := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := E) k)⟩
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
  obtain ⟨x', hx'def⟩ : ∃ x' : N, (x' : E) = x := ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨ρN, hρN⟩ : ∃ ρN : UE → N, ∀ n ∈ e₀.nodes, ((ρN n : N) : E) = ρ n :=
    ⟨fun n ↦ if hn : ρ n ∈ N then ⟨ρ n, hn⟩ else 0, fun n hn ↦ by
      simp only [dif_pos (hnN n hn)]⟩
  have hvalN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e₀.nodes) →
      ((UE.val x' ρN m : N) : E) = UE.val x ρ m := fun m hm ↦ by
    have := val_map (algebraMap N E) x' ρN ρ m fun s hs ↦ (hρN s (hm s hs)).symm
    rw [← hx'def]
    exact this.symm
  have hsubn : ∀ (n : UE), n ∈ e₀.nodes → ∀ s ∈ n.nodes, s ∈ e₀.nodes := fun n hn s hs ↦
    nodes_sub e₀ n hn s hs
  have harg : ∀ (c : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (c a).nodes) → c a ∈ e₀.nodes →
      ∀ s ∈ a.nodes, s ∈ e₀.nodes := fun c a hc hn s hs ↦ hsubn _ hn s (hc s hs)
  have hx1 : x'′ = 1 := Subtype.ext (by
    show ((x' : N) : E)′ = 1
    rw [hx'def, hx])
  -- the realization in `N`
  have hRN : Realizes x' ρN e₀ := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · apply Subtype.ext
      show ((ρN (.root k a) : N) : E) ^ k = ((UE.val x' ρN a : N) : E)
      rw [hρN _ hn, hvalN a (harg (UE.root k) a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)]
      exact hR.1 k a hn
    · have hva := hvalN a (harg UE.exp a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.1 a hn).2 ?_⟩
      · show ((ρN (.exp a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ * ((ρN (.exp a) : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.1 a hn).1
      · rw [← hρN _ hn, h0]
        rfl
    · have hva := hvalN a (harg UE.log a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.log a) : N) : E)′ = ((UE.val x' ρN a : N) : E)′ / ((UE.val x' ρN a : N) : E)
        rw [hρN _ hn, hva]
        exact (hR.2.2.1 a hn).1
      · rw [← hva, h0]
        rfl
    · have hva := hvalN a (harg UE.atan a
        (fun s hs ↦ by simp only [nodes, List.mem_append]; exact Or.inl hs) hn)
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hR.2.2.2.1 a hn).2 ?_⟩
      · show ((ρN (.atan a) : N) : E)′ =
          ((UE.val x' ρN a : N) : E)′ / (1 + ((UE.val x' ρN a : N) : E) ^ 2)
        rw [hρN _ hn, hva]
        exact (hR.2.2.2.1 a hn).1
      · rw [← hva]
        exact congrArg (algebraMap N E) h0
    · intro h0
      apply hR.2.2.2.2 c hn hc P hP
      have h1 := congrArg (algebraMap N E) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← hρN _ hn]
      have hcomp : (algebraMap N E).comp (algebraMap ℚ N) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      rw [hcomp] at h1
      exact h1
  -- generation in `N`
  have hGN : Gen Kc x' ρN e₀ := by
    intro z
    have himg : N.val '' (insert x' (ρN '' {s | s ∈ e₀.nodes})) = S := by
      have h1 : N.val x' = x := hx'def
      have h2 : (fun n ↦ N.val (ρN n)) '' {s | s ∈ e₀.nodes} = ρ '' {s | s ∈ e₀.nodes} :=
        Set.image_congr fun n hn ↦ hρN n hn
      rw [hS, Set.image_insert_eq, Set.image_image, h1, h2]
    have hz : (z : E) ∈ (adjoin Kc (insert x' (ρN '' {s | s ∈ e₀.nodes}))).map N.val := by
      rw [adjoin_map, himg, ← hN]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]
    exact hw
  have hconstN : ∀ z : N, z′ = 0 → z ∈ Set.range (algebraMap Kc N) := fun z hz ↦ by
    have hzE : (z : E)′ = 0 := congrArg Subtype.val hz
    obtain ⟨k, hk'⟩ := hconst (z : E) hzE
    exact ⟨k, Subtype.ext hk'⟩
  have key := hD Kc N hC hconstN x' ρN hx1 hRN hGN
  -- `E = N(θ)`
  have hle : adjoin Kc (insert θ S) ≤ (N⟮θ⟯).restrictScalars Kc := by
    rw [adjoin_le_iff]
    rintro w (rfl | hw)
    · exact mem_adjoin_simple_self N w
    · have hwN : w ∈ N := by rw [hN]; exact subset_adjoin Kc _ hw
      exact (N⟮θ⟯).algebraMap_mem ⟨w, hwN⟩
  have htopE : ∀ z : E, z ∈ N⟮θ⟯ := fun z ↦ hle (hgen z)
  have htop : (⊥ : IntermediateField N E) ⊔ N⟮θ⟯ = ⊤ := by
    rw [bot_sup_eq, eq_top_iff]
    intro z _
    exact htopE z
  have haN : a ∈ N := by rw [hN]; exact ha
  have hab : a ∈ (⊥ : IntermediateField N E) :=
    (⊥ : IntermediateField N E).algebraMap_mem ⟨a, haN⟩
  rw [key, ← hvalN e₀ fun _ hs ↦ hs]
  rcases hθ with ⟨hθ, hθ0⟩ | ⟨hθ, ha0⟩ | ⟨hθ, ha1⟩ | hθ | ⟨k, hk0, hθk⟩
  · have hel : IsElementaryExtension N E := by
      unfold IsElementaryExtension
      rw [← htop]
      refine IsElementaryTower.adjoin ⊥ θ IsElementaryTower.base
        (Or.inr (Or.inr ⟨hθ0, a, hab, ?_⟩))
      rw [logDeriv, hθ, mul_div_assoc, div_self hθ0, mul_one]
    exact (hasElementaryIntegral_elementary_iff hel (UE.val x' ρN e₀)).symm
  · have hel : IsElementaryExtension N E := by
      unfold IsElementaryExtension
      rw [← htop]
      exact IsElementaryTower.adjoin ⊥ θ IsElementaryTower.base
        (Or.inr (Or.inl ⟨a, hab, ha0, by rw [logDeriv, hθ]⟩))
    exact (hasElementaryIntegral_elementary_iff hel (UE.val x' ρN e₀)).symm
  · exact (hei_iff_of_atan N hNc θ a haN hθ ha1 htopE (UE.val x' ρN e₀)).symm
  · exact (hei_iff_of_tan N hNc θ a haN hθ htopE (UE.val x' ρN e₀)).symm
  · -- `θ` is algebraic over `N`: `E` is a finite extension
    have hint : IsIntegral N θ := IsIntegral.of_pow hk0 (by
      have h1 : θ ^ k = algebraMap N E ⟨a, haN⟩ := by rw [hθk]; rfl
      rw [h1]
      exact isIntegral_algebraMap)
    haveI : FiniteDimensional N E := by
      have h1 : FiniteDimensional N (N⟮θ⟯) := IntermediateField.adjoin.finiteDimensional hint
      have h2 : N⟮θ⟯ = ⊤ := by
        rw [eq_top_iff]
        intro z _
        exact htopE z
      rw [h2] at h1
      exact (IntermediateField.topEquiv (F := N) (E := E)).toLinearEquiv.finiteDimensional
    exact (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional
      (UE.val x' ρN e₀)).symm

/-- **`subG_spec` for `uDecideS`.** -/
theorem sub_spec (search : (α : Type) → (UCert → Option α) → Option α) (e₀ : UE) (ans : Bool)
    (h : uDecideS search e₀ = some ans) (hk : rootsPos e₀ = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e₀)
    (θ a : E) (ha : a ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e₀.nodes})))
    (hθ : (θ′ = a′ * θ ∧ θ ≠ 0) ∨ (θ′ = a′ / a ∧ a ≠ 0) ∨
      (θ′ = a′ / (1 + a ^ 2) ∧ 1 + a ^ 2 ≠ 0) ∨ θ′ = a′ * (1 + θ ^ 2) ∨
      (∃ k : ℕ, 0 < k ∧ θ ^ k = a))
    (hgen : ∀ z : E, z ∈ adjoin Kc (insert θ (insert x (ρ '' {s | s ∈ e₀.nodes})))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀) :=
  subG_spec e₀ ans (fun _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    uDecideS_spec search e₀ ans h hC' hc' x' ρ' hx' hR' hG') hk hC hconst x ρ hx hR θ a ha hθ hgen

/-- **`e = g(log x)/x`, decided as `g(u)` in the field of `g`**: `divX` removes the factor
`1/x`, `sigL` reads `g` in `u = log x`; the reading must be faithful, without the node `exp u`,
and `log x` must be a node. -/
def uDecideL0 (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  (divX e).bind fun g ↦
    if logSubOK g && decide (g.nodes = e.nodes) && decide (UE.exp .x ∉ (sigL g).nodes) &&
        rootsPos (sigL g) then
      uDecideS search (sigL g)
    else none

set_option maxHeartbeats 1600000 in
-- the change of variable, then the subfield
/-- **`uDecideL0` is correct**, for every search. -/
theorem uDecideL0_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideL0 search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideL0 at h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hok, hnodes⟩, hnx⟩, hroots⟩ := hchk
  have hRg : Realizes x ρ g := realizes_mono (fun n hn ↦ by rw [← hnodes]; exact hn) hR
  have hGg : Gen Kc x ρ g := by
    intro z
    have := hG z
    rw [← hnodes] at this
    exact this
  have hval_e := divX_val x ρ e g hg
  obtain ⟨hx0, hDA, hconst', hu, hR', hG', -⟩ := logSub_core g hok hC hconst x ρ hx hRg hGg
  have hts : tauL (sigL g) = g := by
    simp only [logSubOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1
  have hvalg : UE.val (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) (sigL g) = UE.val x ρ g := by
    rw [val_tau x ρ (sigL g), hts]
  have hnodesL : (logSubE g).nodes = UE.exp .x :: (sigL g).nodes := by
    simp [logSubE, nodes]
  have hR'' : @Realizes E _ _ (rescale dE x) (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n))
      (sigL g) :=
    @realizes_mono E _ (rescale dE x) _ _ _ _ _
      (fun n hn ↦ by rw [hnodesL]; exact List.mem_cons_of_mem _ hn) hR'
  have e1 : UE.val x ρ (tauL (.exp .x)) = x := by simp [tauL, UE.val]
  have key := @sub_spec Kc E _ _ _ _ (rescale dE x) hDA _ _ search (sigL g) ans h hroots hC
    hconst' (ρ (.log .x)) (fun n ↦ UE.val x ρ (tauL n)) hu hR'' x (ρ (.log .x))
    (subset_adjoin Kc _ (Or.inl rfl))
    (Or.inl ⟨by
      show x * dE.deriv x = (rescale dE x).deriv (ρ (.log .x)) * x
      rw [hu, one_mul]
      show x * x′ = x
      rw [hx, mul_one], hx0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG' z)
      rintro w (rfl | ⟨n, hn, rfl⟩)
      · exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      · rw [hnodesL] at hn
        rcases List.mem_cons.mp hn with rfl | hn
        · show UE.val x ρ (tauL (.exp .x)) ∈ _
          rw [e1]
          exact subset_adjoin Kc _ (Or.inl rfl)
        · exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  rw [hvalg] at key
  rw [key]
  have hxe : UE.val x ρ g = x * UE.val x ρ e := by
    rw [hval_e, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  rw [hxe]
  exact hasElementaryIntegral_rescale_iff dE x _ hx0

end Uni
