import RischTragerBronstein.Mixed.UnifiedAsinSc

/-!
# Inverses of rational constants folded: `x/3` read as `(1/3) x`

The parser writes `x/3` as `x · 3⁻¹`, which is not a polynomial expression for `polyOf`; the
readings that look for `asin L` with `L = q + p x` (`findAsin`, `aOK`) miss `asin(x/3)`.
`cfold` replaces every `(cst c)⁻¹` by `cst c⁻¹`, inside the nodes too. When `cfold` is injective on
the nodes of `e` (`cfoldInj`) and no node is a logarithm of an inverse constant (`cfoldLogOK`), the
values `ρ' (cfold n) = ρ n` realize `cfold e`, generate the same field, and `cfold e` has the value of `e`
(`cfold_core`); so any correct decision `D` of `cfold e` decides `e` (`cfoldRun_spec`).
`aDecideCF`: `aDecideX`, `aDecideSg`, `aDecideSgC` after the folding (`aDecideCF_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- The folded inverse: `(cst c)⁻¹ ↦ cst c⁻¹`, otherwise the inverse of the folded argument. -/
def cfoldI : UE → UE → UE
  | .cst q, _ => .cst q⁻¹
  | _, a' => .inv a'

/-- **Constant folding** of the inverses of rational constants. -/
def cfold : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (cfold a) (cfold b)
  | .mul a b => .mul (cfold a) (cfold b)
  | .neg a => .neg (cfold a)
  | .inv a => cfoldI a (cfold a)
  | .root n a => .root n (cfold a)
  | .exp a => .exp (cfold a)
  | .log a => .log (cfold a)
  | .atan a => .atan (cfold a)

/-- `cfold` is injective on the nodes of `e`. -/
def cfoldInj (e : UE) : Bool :=
  e.nodes.all fun n₁ ↦ e.nodes.all fun n₂ ↦ !(cfold n₁ == cfold n₂) || n₁ == n₂

/-- No node of `e` is the logarithm of an inverse constant. -/
def cfoldLogOK (e : UE) : Bool :=
  e.nodes.all fun n ↦
    match n with
    | .log (.inv (.cst _)) => false
    | _ => true

lemma cfold_inv_cases (b : UE) : (∃ q, cfold (.inv b) = .cst q ∧ b = .cst q⁻¹) ∨
    cfold (.inv b) = .inv (cfold b) := by
  cases b with
  | cst q => exact Or.inl ⟨q⁻¹, by simp [cfold, cfoldI], by rw [inv_inv]⟩
  | _ => exact Or.inr rfl

lemma nodes_cfold : ∀ m : UE, (cfold m).nodes = m.nodes.map cfold
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp [cfold, nodes, nodes_cfold a, nodes_cfold b]
  | .mul a b => by simp [cfold, nodes, nodes_cfold a, nodes_cfold b]
  | .neg a => by simp [cfold, nodes, nodes_cfold a]
  | .inv a => by
    rcases cfold_inv_cases a with ⟨q, hq, rfl⟩ | h
    · rw [hq]; simp [nodes]
    · rw [h]; simp [nodes, nodes_cfold a]
  | .root n a => by simp [cfold, nodes, nodes_cfold a]
  | .exp a => by simp [cfold, nodes, nodes_cfold a]
  | .log a => by simp [cfold, nodes, nodes_cfold a]
  | .atan a => by simp [cfold, nodes, nodes_cfold a]

lemma cfold_eq_root {n : UE} {k : ℕ} {a' : UE} (h : cfold n = .root k a') :
    ∃ a, n = .root k a ∧ cfold a = a' := by
  cases n with
  | root k' a => simp only [cfold, UE.root.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨a, rfl, rfl⟩
  | inv b =>
    rcases cfold_inv_cases b with ⟨q, hq, -⟩ | hb
    · rw [hq] at h; cases h
    · rw [hb] at h; cases h
  | _ => simp [cfold] at h

lemma cfold_eq_exp {n : UE} {a' : UE} (h : cfold n = .exp a') : ∃ a, n = .exp a ∧ cfold a = a' := by
  cases n with
  | exp a => simp only [cfold, UE.exp.injEq] at h; exact ⟨a, rfl, h⟩
  | inv b =>
    rcases cfold_inv_cases b with ⟨q, hq, -⟩ | hb
    · rw [hq] at h; cases h
    · rw [hb] at h; cases h
  | _ => simp [cfold] at h

lemma cfold_eq_log {n : UE} {a' : UE} (h : cfold n = .log a') : ∃ a, n = .log a ∧ cfold a = a' := by
  cases n with
  | log a => simp only [cfold, UE.log.injEq] at h; exact ⟨a, rfl, h⟩
  | inv b =>
    rcases cfold_inv_cases b with ⟨q, hq, -⟩ | hb
    · rw [hq] at h; cases h
    · rw [hb] at h; cases h
  | _ => simp [cfold] at h

lemma cfold_eq_atan {n : UE} {a' : UE} (h : cfold n = .atan a') : ∃ a, n = .atan a ∧ cfold a = a' := by
  cases n with
  | atan a => simp only [cfold, UE.atan.injEq] at h; exact ⟨a, rfl, h⟩
  | inv b =>
    rcases cfold_inv_cases b with ⟨q, hq, -⟩ | hb
    · rw [hq] at h; cases h
    · rw [hb] at h; cases h
  | _ => simp [cfold] at h

lemma cfold_eq_cst {a : UE} {c : ℚ} (h : cfold a = .cst c) : a = .cst c ∨ a = .inv (.cst c⁻¹) := by
  cases a with
  | cst q => simp only [cfold, UE.cst.injEq] at h; exact Or.inl (by rw [h])
  | inv b =>
    rcases cfold_inv_cases b with ⟨q, hq, rfl⟩ | hb
    · rw [hq] at h
      simp only [UE.cst.injEq] at h
      exact Or.inr (by rw [h])
    · rw [hb] at h; cases h
  | _ => simp [cfold] at h

section Sem

variable {E : Type*} [Field E] [CharZero E] (x : E)

/-- The values of the folded nodes: those of the nodes of `e` they come from. -/
noncomputable def cfoldRho (ρ : UE → E) (e : UE) (n' : UE) : E :=
  match e.nodes.find? (fun n ↦ cfold n == n') with
  | some n => ρ n
  | none => 0

lemma cfoldRho_cf (ρ : UE → E) (e : UE) (hinj : cfoldInj e = true) {n : UE} (hn : n ∈ e.nodes) :
    cfoldRho ρ e (cfold n) = ρ n := by
  unfold cfoldRho
  cases hf : e.nodes.find? (fun n₀ ↦ cfold n₀ == cfold n) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf n hn
    simp at this
  | some n₀ =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    simp only [cfoldInj, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hinj
    rcases hinj n₀ h2 n hn with h | h
    · exact absurd h1 h
    · rw [h]

lemma val_cfold (ρ : UE → E) (e : UE) (hinj : cfoldInj e = true) :
    ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e.nodes) → UE.val x (cfoldRho ρ e) (cfold m) = UE.val x ρ m
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [cfold, UE.val]
    rw [val_cfold ρ e hinj a fun n hn ↦ h n (by simp [nodes, hn]),
      val_cfold ρ e hinj b fun n hn ↦ h n (by simp [nodes, hn])]
  | .mul a b, h => by
    simp only [cfold, UE.val]
    rw [val_cfold ρ e hinj a fun n hn ↦ h n (by simp [nodes, hn]),
      val_cfold ρ e hinj b fun n hn ↦ h n (by simp [nodes, hn])]
  | .neg a, h => by
    simp only [cfold, UE.val]
    rw [val_cfold ρ e hinj a fun n hn ↦ h n (by simpa [nodes] using hn)]
  | .inv a, h => by
    rcases cfold_inv_cases a with ⟨q, hq, rfl⟩ | hb
    · rw [hq]
      simp [UE.val]
    · rw [hb]
      simp only [UE.val]
      rw [val_cfold ρ e hinj a fun n hn ↦ h n (by simpa [nodes] using hn)]
  | .root k a, h => by
    change cfoldRho ρ e (cfold (.root k a)) = ρ (.root k a)
    exact cfoldRho_cf ρ e hinj (h _ (by simp [nodes]))
  | .exp a, h => by
    change cfoldRho ρ e (cfold (.exp a)) = ρ (.exp a)
    exact cfoldRho_cf ρ e hinj (h _ (by simp [nodes]))
  | .log a, h => by
    change cfoldRho ρ e (cfold (.log a)) = ρ (.log a)
    exact cfoldRho_cf ρ e hinj (h _ (by simp [nodes]))
  | .atan a, h => by
    change cfoldRho ρ e (cfold (.atan a)) = ρ (.atan a)
    exact cfoldRho_cf ρ e hinj (h _ (by simp [nodes]))

end Sem

/-- The nodes of a node are nodes. -/
lemma cfold_nodes_sub : ∀ (w s : UE), s ∈ w.nodes → ∀ r ∈ s.nodes, r ∈ w.nodes
  | .x, s, h, _, _ => by simp [nodes] at h
  | .cst _, s, h, _, _ => by simp [nodes] at h
  | .add a b, s, h, r, hr => by
    simp only [nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (cfold_nodes_sub a s h r hr)
    · exact Or.inr (cfold_nodes_sub b s h r hr)
  | .mul a b, s, h, r, hr => by
    simp only [nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (cfold_nodes_sub a s h r hr)
    · exact Or.inr (cfold_nodes_sub b s h r hr)
  | .neg a, s, h, r, hr => by
    simp only [nodes] at h ⊢
    exact cfold_nodes_sub a s h r hr
  | .inv a, s, h, r, hr => by
    simp only [nodes] at h ⊢
    exact cfold_nodes_sub a s h r hr
  | .root k a, s, h, r, hr => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (cfold_nodes_sub a s h r hr)
    · simp only [nodes, List.mem_append, List.mem_singleton] at hr
      exact hr
  | .exp a, s, h, r, hr => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (cfold_nodes_sub a s h r hr)
    · simp only [nodes, List.mem_append, List.mem_singleton] at hr
      exact hr
  | .log a, s, h, r, hr => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (cfold_nodes_sub a s h r hr)
    · simp only [nodes, List.mem_append, List.mem_singleton] at hr
      exact hr
  | .atan a, s, h, r, hr => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (cfold_nodes_sub a s h r hr)
    · simp only [nodes, List.mem_append, List.mem_singleton] at hr
      exact hr

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The folded expression is realized** by the values of the nodes it comes from, generates
the same field and has the same value. -/
theorem cfold_core (e : UE) (hinj : cfoldInj e = true) (hlog : cfoldLogOK e = true)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    Realizes x (cfoldRho ρ e) (cfold e) ∧ Gen Kc x (cfoldRho ρ e) (cfold e) ∧
      UE.val x (cfoldRho ρ e) (cfold e) = UE.val x ρ e := by
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  have hV : ∀ s ∈ e.nodes, ∀ a, (∀ r ∈ a.nodes, r ∈ s.nodes) →
      UE.val x (cfoldRho ρ e) (cfold a) = UE.val x ρ a := fun s hs a ha ↦
    val_cfold x ρ e hinj a fun r hr ↦ cfold_nodes_sub e s hs r (ha r hr)
  have hmem : ∀ n' ∈ (cfold e).nodes, ∃ n ∈ e.nodes, cfold n = n' := fun n' hn' ↦ by
    rw [nodes_cfold] at hn'
    exact List.mem_map.mp hn'
  refine ⟨⟨fun k a' hn' ↦ ?_, fun a' hn' ↦ ?_, fun a' hn' ↦ ?_, fun a' hn' ↦ ?_,
    fun c hn' hc P hP ↦ ?_⟩, fun z ↦ ?_, ?_⟩
  · obtain ⟨n, hn, hcf⟩ := hmem _ hn'
    obtain ⟨a, rfl, rfl⟩ := cfold_eq_root hcf
    rw [← hcf, cfoldRho_cf ρ e hinj hn, hV _ hn a (fun r hr ↦ by simp [nodes, hr])]
    exact hRr k a hn
  · obtain ⟨n, hn, hcf⟩ := hmem _ hn'
    obtain ⟨a, rfl, rfl⟩ := cfold_eq_exp hcf
    rw [← hcf, cfoldRho_cf ρ e hinj hn, hV _ hn a (fun r hr ↦ by simp [nodes, hr])]
    exact hRe a hn
  · obtain ⟨n, hn, hcf⟩ := hmem _ hn'
    obtain ⟨a, rfl, rfl⟩ := cfold_eq_log hcf
    rw [← hcf, cfoldRho_cf ρ e hinj hn, hV _ hn a (fun r hr ↦ by simp [nodes, hr])]
    exact hRl a hn
  · obtain ⟨n, hn, hcf⟩ := hmem _ hn'
    obtain ⟨a, rfl, rfl⟩ := cfold_eq_atan hcf
    rw [← hcf, cfoldRho_cf ρ e hinj hn, hV _ hn a (fun r hr ↦ by simp [nodes, hr])]
    exact hRa a hn
  · obtain ⟨n, hn, hcf⟩ := hmem _ hn'
    obtain ⟨a, rfl, ha⟩ := cfold_eq_log hcf
    rcases cfold_eq_cst ha with rfl | rfl
    · rw [← hcf, cfoldRho_cf ρ e hinj hn]
      exact hRt c hn hc P hP
    · exfalso
      simp only [cfoldLogOK, List.all_eq_true] at hlog
      have := hlog _ hn
      simp at this
  · refine adjoin.mono Kc _ _ ?_ (hG z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨cfold n, ?_, cfoldRho_cf ρ e hinj hn⟩
      change cfold n ∈ (cfold e).nodes
      rw [nodes_cfold]
      exact List.mem_map_of_mem hn
  · exact val_cfold x ρ e hinj e fun n hn ↦ hn

/-- **The decision after the folding**, by any decision function. -/
def cfoldRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  if decide (cfold e ≠ e) && cfoldInj e && cfoldLogOK e then D (cfold e) else none

/-- **`cfoldRun` is correct** for a correct decision function `D`. -/
theorem cfoldRun_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (e : UE) (ans : Bool) (h : cfoldRun D e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold cfoldRun at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hinj⟩, hlog⟩ := hok
  obtain ⟨hR', hG', hval⟩ := cfold_core e hinj hlog x ρ hR hG
  have key := hDs _ _ h Kc E hC hconst x _ hx hR' hG'
  rwa [hval] at key

/-- **The readings in `u = asin L` after the folding** (`asin(x/3)`): `aDecideX`, then the
other square root of `1 − L²` (`aDecideSg`) or of a multiple of it (`aDecideSgC`). -/
def aDecideCF (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  cfoldRun (fun e' ↦ ((aDecideX search cert e').orElse fun _ ↦ aDecideSg search cert e').orElse
    fun _ ↦ aDecideSgC search cert e') e

/-- **`aDecideCF` is correct**, for every search and every certificate function. -/
theorem aDecideCF_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : aDecideCF search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  refine cfoldRun_spec _ (fun e₀ ans h₀ K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦ ?_) e ans h
    hC hconst x ρ hx hR hG
  rcases h1 : aDecideX search cert e₀ with _ | b1
  · simp only [h1, Option.orElse] at h₀
    rcases h2 : aDecideSg search cert e₀ with _ | b2
    · simp only [h2, Option.orElse] at h₀
      exact aDecideSgC_spec search cert e₀ ans h₀ hC' hc' x' ρ' hx' hR' hG'
    · simp only [h2, Option.orElse] at h₀
      obtain rfl := Option.some.inj h₀
      exact aDecideSg_spec search cert e₀ b2 h2 hC' hc' x' ρ' hx' hR' hG'
  · simp only [h1, Option.orElse] at h₀
    obtain rfl := Option.some.inj h₀
    exact aDecideX_spec search cert e₀ b1 h1 hC' hc' x' ρ' hx' hR' hG'

end Uni
