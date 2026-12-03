import RischTragerBronstein.Mixed.UnifiedAsinQ

/-!
# A part split off, read in a smaller field, the nodes put back

`e = κ · g[σ] + e₂`: an untrusted plan proposes an expression `g`, fresh nodes with their values
`σ = [(n₁, v₁), …]` (`vᵢ` expressions in the nodes of `e`) and a constant `κ` (an expression in the
nodes of `e`). `g[σ]` (`sub`) is `g` with the fresh nodes replaced by their values.

* **The checks** (`planOK`): each fresh node is not a node of `e` and is realized by its value
  (`frOK`: a root `root k a` with `vᵏ = a`, an exponential `exp a` with `v′ = a′ v`, `v ≠ 0`, a
  logarithm `log a` with `v′ a = a′`, `a ≠ 0`, the arguments `a` without nodes, the identities by
  the zero test `MG.zeroT` in the normal forms over the atoms of `e`); the other nodes of `g` are
  nodes of `e`; `κ′ = 0` (zero test of its symbolic derivative), `κ ≠ 0` (`nzU`: a product of
  nonzero rationals and exponential nodes); the nodes of `e` put back one by one over the field of
  `g` (`zOK`).
* **The decision** (`spxRun`): a decision function `D₂` says that `e₂ = e − κ g[σ]` has an
  elementary integral, a decision function `D₁` decides `g`. Then `∫ e` is elementary iff `∫ g[σ]`
  is (`κ` a nonzero constant), and the value of `g[σ]` is the value of `g` under the values of the
  fresh nodes (`val_sub`), a realization of `g` and of the nodes of `e` that generates the field of
  `e` (`rlz_sub`, `gen_sub'`): `zsum_spec` gives the decision of `D₁` in that field.
* **`spxRun_ok`**: for correct `D₁`, `D₂` (the shape of `uDecideS_spec`), `spxRun D₁ D₂ p` is correct,
  whatever the plan `p`.

Use (a102): `(…)′ + 4(x + 1) √(11 − x²) U/(√(9 − x²)(U² + 1))`, `U = exp(2x² + 4x − 2)`: the second
part, with `√(11 − x²)/√(9 − x²) = M/(9 − x²)`, `M = √((9 − x²)(11 − x²))` a fresh root of value
`√(9 − x²) √(11 − x²)`, is decided by `uDecideS` (a non-constant residue at `U = ± i`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad

namespace SPX

/-! ### Fresh nodes replaced by their values -/

/-- The nodes of `g` that are keys of `fr` replaced by their values (whole nodes only). -/
def sub (fr : List (UE × UE)) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (sub fr a) (sub fr b)
  | .mul a b => .mul (sub fr a) (sub fr b)
  | .neg a => .neg (sub fr a)
  | .inv a => .inv (sub fr a)
  | .root n a => (fr.lookup (.root n a)).getD (.root n a)
  | .exp a => (fr.lookup (.exp a)).getD (.exp a)
  | .log a => (fr.lookup (.log a)).getD (.log a)
  | .atan a => (fr.lookup (.atan a)).getD (.atan a)

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

/-- The values of the fresh nodes added to `ρ`. -/
noncomputable def rho' (fr : List (UE × UE)) (u : UE) : E :=
  match fr.lookup u with
  | some v => UE.val x ρ v
  | none => ρ u

lemma val_node_sub (fr : List (UE × UE)) (u : UE) (hu : UE.val x ρ u = ρ u) :
    UE.val x ρ ((fr.lookup u).getD u) = rho' x ρ fr u := by
  unfold rho'
  cases fr.lookup u with
  | none => simpa using hu
  | some v => rfl

/-- **The value of `g[σ]` is the value of `g` under the values of the fresh nodes.** -/
lemma val_sub (fr : List (UE × UE)) : ∀ g : UE, UE.val x ρ (sub fr g) = UE.val x (rho' x ρ fr) g
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp only [sub, UE.val, val_sub fr a, val_sub fr b]
  | .mul a b => by simp only [sub, UE.val, val_sub fr a, val_sub fr b]
  | .neg a => by simp only [sub, UE.val, val_sub fr a]
  | .inv a => by simp only [sub, UE.val, val_sub fr a]
  | .root n a => val_node_sub x ρ fr _ rfl
  | .exp a => val_node_sub x ρ fr _ rfl
  | .log a => val_node_sub x ρ fr _ rfl
  | .atan a => val_node_sub x ρ fr _ rfl

lemma rho'_of_none (fr : List (UE × UE)) (u : UE) (h : fr.lookup u = none) :
    rho' x ρ fr u = ρ u := by
  unfold rho'; rw [h]

lemma rho'_of_some (fr : List (UE × UE)) (u v : UE) (h : fr.lookup u = some v) :
    rho' x ρ fr u = UE.val x ρ v := by
  unfold rho'; rw [h]

end Val

lemma nodes_sub_sub (fr : List (UE × UE)) : ∀ g : UE, ∀ s ∈ (sub fr g).nodes,
    s ∈ g.nodes ∨ ∃ n v, fr.lookup n = some v ∧ s ∈ v.nodes
  | .x, s, h => by simp [sub, UE.nodes] at h
  | .cst _, s, h => by simp [sub, UE.nodes] at h
  | .add a b, s, h => by
    simp only [sub, UE.nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases nodes_sub_sub fr a s h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases nodes_sub_sub fr b s h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .mul a b, s, h => by
    simp only [sub, UE.nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases nodes_sub_sub fr a s h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases nodes_sub_sub fr b s h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .neg a, s, h => by
    simp only [sub, UE.nodes] at h ⊢
    exact nodes_sub_sub fr a s h
  | .inv a, s, h => by
    simp only [sub, UE.nodes] at h ⊢
    exact nodes_sub_sub fr a s h
  | .root n a, s, h => by
    simp only [sub] at h
    cases hl : fr.lookup (.root n a) with
    | none => rw [hl] at h; exact Or.inl (by simpa using h)
    | some v => rw [hl] at h; exact Or.inr ⟨_, v, hl, by simpa using h⟩
  | .exp a, s, h => by
    simp only [sub] at h
    cases hl : fr.lookup (.exp a) with
    | none => rw [hl] at h; exact Or.inl (by simpa using h)
    | some v => rw [hl] at h; exact Or.inr ⟨_, v, hl, by simpa using h⟩
  | .log a, s, h => by
    simp only [sub] at h
    cases hl : fr.lookup (.log a) with
    | none => rw [hl] at h; exact Or.inl (by simpa using h)
    | some v => rw [hl] at h; exact Or.inr ⟨_, v, hl, by simpa using h⟩
  | .atan a, s, h => by
    simp only [sub] at h
    cases hl : fr.lookup (.atan a) with
    | none => rw [hl] at h; exact Or.inl (by simpa using h)
    | some v => rw [hl] at h; exact Or.inr ⟨_, v, hl, by simpa using h⟩

/-! ### Nonzero products -/

/-- A product of nonzero rationals and exponential nodes of `L` (and inverses, negatives). -/
def nzU (L : List UE) : UE → Bool
  | .cst q => q != 0
  | .mul a b => nzU L a && nzU L b
  | .inv a => nzU L a
  | .neg a => nzU L a
  | .exp a => decide (UE.exp a ∈ L)
  | _ => false

lemma nzU_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
    (hR : Realizes x ρ e) : ∀ u : UE, nzU e.nodes u = true → UE.val x ρ u ≠ 0
  | .cst q, h => by
    simp only [nzU, bne_iff_ne, ne_eq] at h
    simp only [UE.val, ne_eq, Rat.cast_eq_zero]
    exact h
  | .mul a b, h => by
    simp only [nzU, Bool.and_eq_true] at h
    simp only [UE.val]
    exact mul_ne_zero (nzU_ne x ρ e hR a h.1) (nzU_ne x ρ e hR b h.2)
  | .inv a, h => by
    simp only [nzU] at h
    simp only [UE.val]
    exact inv_ne_zero (nzU_ne x ρ e hR a h)
  | .neg a, h => by
    simp only [nzU] at h
    simp only [UE.val]
    exact neg_ne_zero.mpr (nzU_ne x ρ e hR a h)
  | .exp a, h => by
    simp only [nzU, decide_eq_true_eq] at h
    exact (hR.2.1 a h).2
  | .x, h => by simp [nzU] at h
  | .add _ _, h => by simp [nzU] at h
  | .root _ _, h => by simp [nzU] at h
  | .log _, h => by simp [nzU] at h
  | .atan _, h => by simp [nzU] at h

/-! ### The checks -/

/-- `a` is not a rational constant (the clause of `Realizes` on logarithms of constants). -/
def notCst : UE → Bool
  | .cst _ => false
  | _ => true

/-- **A fresh node realized by its value** `v`. -/
def frOK (e : UE) (n v : UE) : Bool :=
  !decide (n ∈ e.nodes) && v.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
  match n with
  | .root k a => decide (0 < k) && a.nodes.isEmpty && MG.zeroT e (.add (pw v k) (.neg a))
  | .exp a => a.nodes.isEmpty && nzU e.nodes v &&
    (match dUE v, dUE a with
      | some dv, some da => MG.zeroT e (.add dv (.neg (.mul da v)))
      | _, _ => false)
  | .log a => a.nodes.isEmpty && notCst a &&
    (match ratOf a with
      | some p => !isZero p.1
      | none => false) &&
    (match dUE v, dUE a with
      | some dv, some da => MG.zeroT e (.add (.mul dv a) (.neg da))
      | _, _ => false)
  | _ => false

/-- `κ′ = 0`: a rational constant, or the zero test of the symbolic derivative. -/
def kOK (e κ : UE) : Bool :=
  match κ with
  | .cst _ => true
  | _ => match dUE κ with
    | some dk => MG.zeroT e dk
    | none => false

lemma kOK_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e κ : UE)
    (hR : Realizes x ρ e) (hx : x′ = 1) (hn : ∀ s ∈ κ.nodes, s ∈ e.nodes) (h : kOK e κ = true) :
    (UE.val x ρ κ)′ = 0 := by
  unfold kOK at h
  split at h
  · simp only [UE.val, Differential.deriv_ratCast_L]
  · split at h
    · next dk hdk =>
      rw [← dUE_val x ρ hR hx κ dk hn hdk]
      exact MG.zeroT_val x ρ e _ hR hx h
    · cases h

/-- **A plan**: the expression `g` to decide, the fresh nodes with their values, the constant
factor `κ`. -/
structure Plan where
  g : UE
  fr : List (UE × UE)
  κ : UE
  deriving Inhabited

/-- The nodes put back: those of `e`, the outermost first. -/
def Rn (e : UE) : List UE := e.nodes.reverse

namespace Plan

variable (p : Plan)

/-- `κ · g[σ]`. -/
def e₁ : UE := .mul p.κ (sub p.fr p.g)

/-- `e − κ · g[σ]`. -/
def e₂ (e : UE) : UE := .add e (.neg p.e₁)

/-- **The checks of a plan.** -/
def ok (e : UE) : Bool :=
  p.fr.all (fun t ↦ frOK e t.1 t.2) &&
  p.g.nodes.all (fun m ↦ (p.fr.lookup m).isSome || decide (m ∈ e.nodes)) &&
  p.κ.nodes.all (fun s ↦ decide (s ∈ e.nodes)) && nzU e.nodes p.κ &&
  kOK e p.κ &&
  (sub p.fr p.g).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
  zOK p.g (Rn e)

end Plan

/-! ### Correctness -/

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma lookup_mem : ∀ {fr : List (UE × UE)} {n v : UE}, fr.lookup n = some v → (n, v) ∈ fr
  | [], _, _, h => by simp at h
  | (a, b) :: fr, n, v, h => by
    simp only [List.lookup] at h
    split at h
    · next hab =>
      obtain rfl := Option.some.inj h
      have : n = a := by simpa using hab
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- **The fresh nodes and the nodes of `e` realized.** Every node of `e'` is a node of `e` or a
fresh node checked by `frOK`. -/
lemma rlz_sub (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e e' : UE)
    (fr : List (UE × UE)) (hR : Realizes x ρ e)
    (hfr : ∀ t ∈ fr, frOK e t.1 t.2 = true)
    (hn : ∀ m ∈ e'.nodes, m ∈ e.nodes ∨ (fr.lookup m).isSome = true) :
    Realizes x (rho' x ρ fr) e' := by
  classical
  -- a node of `e` is not fresh
  have hnf : ∀ m ∈ e.nodes, fr.lookup m = none := by
    intro m hm
    cases hl : fr.lookup m with
    | none => rfl
    | some v =>
      have := hfr _ (lookup_mem hl)
      simp only [frOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact absurd hm this.1.1
  have hagree : ∀ m ∈ e.nodes, rho' x ρ fr m = ρ m := fun m hm ↦ rho'_of_none x ρ fr m (hnf m hm)
  -- the value of an argument with nodes in `e`
  have hval : ∀ a : UE, (∀ s ∈ a.nodes, s ∈ e.nodes) →
      UE.val x (rho' x ρ fr) a = UE.val x ρ a := fun a ha ↦
    val_congr x _ ρ a fun s hs ↦ hagree s (ha s hs)
  have hval0 : ∀ a : UE, a.nodes = [] → UE.val x (rho' x ρ fr) a = UE.val x ρ a := fun a ha ↦
    hval a (by simp [ha])
  -- the data of a fresh node
  have hfresh : ∀ m, (fr.lookup m).isSome = true → ∃ v, fr.lookup m = some v ∧
      frOK e m v = true ∧ rho' x ρ fr m = UE.val x ρ v := by
    intro m hm
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
    exact ⟨v, hv, hfr _ (lookup_mem hv), rho'_of_some x ρ fr m v hv⟩
  have hPne : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  refine ⟨fun k a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun c hm hc P hP ↦ ?_⟩
  · rcases hn _ hm with he | hs
    · rw [hagree _ he, hval a fun s hs ↦ nodes_sub e _ he s (by simp [UE.nodes]; exact Or.inl hs)]
      exact hR.1 k a he
    · obtain ⟨v, -, hok, hρ⟩ := hfresh _ hs
      simp only [frOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        List.isEmpty_iff] at hok
      obtain ⟨⟨-, hvn⟩, ⟨-, ha0⟩, hz⟩ := hok
      have hv := MG.zeroT_val x ρ e _ hR hx hz
      simp only [UE.val, val_pw] at hv
      rw [hρ, hval0 a ha0]
      linear_combination hv
  · rcases hn _ hm with he | hs
    · rw [hagree _ he, hval a fun s hs ↦ nodes_sub e _ he s (by simp [UE.nodes]; exact Or.inl hs)]
      exact hR.2.1 a he
    · obtain ⟨v, -, hok, hρ⟩ := hfresh _ hs
      simp only [frOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        List.isEmpty_iff] at hok
      obtain ⟨⟨-, hvn⟩, ⟨ha0, hnz⟩, hz⟩ := hok
      split at hz
      · next dv da hdv hda =>
        have hv := MG.zeroT_val x ρ e _ hR hx hz
        have h1 := dUE_val x ρ hR hx v dv hvn hdv
        have h2 := dUE_val x ρ hR hx a da (by simp [ha0]) hda
        simp only [UE.val] at hv
        rw [hρ, hval0 a ha0]
        refine ⟨?_, nzU_ne x ρ e hR v hnz⟩
        rw [← h1, ← h2]
        linear_combination hv
      · cases hz
  · rcases hn _ hm with he | hs
    · rw [hagree _ he, hval a fun s hs ↦ nodes_sub e _ he s (by simp [UE.nodes]; exact Or.inl hs)]
      exact hR.2.2.1 a he
    · obtain ⟨v, -, hok, hρ⟩ := hfresh _ hs
      simp only [frOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        List.isEmpty_iff] at hok
      obtain ⟨⟨-, hvn⟩, ⟨⟨ha0, -⟩, hrat⟩, hz⟩ := hok
      have ha : UE.val x ρ a ≠ 0 := by
        split at hrat
        · next p hp =>
          rw [ratOf_val x ρ hPne a p hp]
          have hp1 : isZero p.1 = false := by simpa using hrat
          exact div_ne_zero (hPne _ hp1) (hPne _ (ratOf_den a p hp))
        · cases hrat
      split at hz
      · next dv da hdv hda =>
        have hv := MG.zeroT_val x ρ e _ hR hx hz
        have h1 := dUE_val x ρ hR hx v dv hvn hdv
        have h2 := dUE_val x ρ hR hx a da (by simp [ha0]) hda
        simp only [UE.val] at hv
        rw [hρ, hval0 a ha0]
        refine ⟨?_, ha⟩
        rw [← h1, ← h2, eq_div_iff ha]
        linear_combination hv
      · cases hz
  · rcases hn _ hm with he | hs
    · rw [hagree _ he, hval a fun s hs ↦ nodes_sub e _ he s (by simp [UE.nodes]; exact Or.inl hs)]
      exact hR.2.2.2.1 a he
    · obtain ⟨v, -, hok, -⟩ := hfresh _ hs
      simp [frOK] at hok
  · rcases hn _ hm with he | hs
    · intro h0
      apply hR.2.2.2.2 c he hc P hP
      rwa [hagree _ he] at h0
    · obtain ⟨v, -, hok, -⟩ := hfresh _ hs
      simp [frOK, notCst] at hok

/-- **`spxRun`**: `D₁` on `g` (first), then `D₂` on `e − κ g[σ]` must answer *elementary*. -/
def spxRun (D₁ D₂ : UE → Option Bool) (p : Plan) (e : UE) : Option Bool :=
  if p.ok e then
    match D₁ p.g with
    | some b => if D₂ (p.e₂ e) = some true then some b else none
    | none => none
  else none

set_option maxHeartbeats 1600000 in
/-- **`spxRun` is correct** for correct `D₁`, `D₂`, whatever the plan. -/
theorem spxRun_ok (D₁ D₂ : UE → Option Bool) (hD₁ : UOK D₁) (hD₂ : UOK D₂) (p : Plan) :
    UOK (spxRun D₁ D₂ p) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold spxRun at h
  by_cases hok : p.ok e = true
  swap
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hok, ↓reduceIte] at h
  by_cases h2 : D₂ (p.e₂ e) = some true
  swap
  · simp only [h2, ↓reduceIte] at h
    split at h <;> cases h
  cases hb : D₁ p.g with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [h2, ↓reduceIte] at h
    obtain rfl := Option.some.inj h
    simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨hfr, hgn⟩, hκn⟩, hκz⟩, hdk⟩, hsn⟩, hz⟩ := hok
    -- the nodes of `e₂` are those of `e`
    have hn₂ : ∀ s ∈ (p.e₂ e).nodes, s ∈ e.nodes := by
      intro s hs
      simp only [Plan.e₂, Plan.e₁, UE.nodes, List.mem_append] at hs
      rcases hs with hs | hs | hs
      · exact hs
      · exact hκn s hs
      · exact hsn s hs
    have hn₂' : ∀ s ∈ e.nodes, s ∈ (p.e₂ e).nodes := fun s hs ↦ by
      simp only [Plan.e₂, UE.nodes, List.mem_append]; exact Or.inl hs
    have hE₂ : HasElementaryIntegral (UE.val x ρ (p.e₂ e)) :=
      (hD₂ _ true h2 K' F' hC hconst x ρ hx (realizes_mono hn₂ hR) (gen_sub hG hn₂')).mp rfl
    have hsplit : UE.val x ρ e = UE.val x ρ p.e₁ + UE.val x ρ (p.e₂ e) := by
      simp only [Plan.e₂, UE.val]; ring
    -- `κ` is a nonzero constant
    have hκ0 : UE.val x ρ p.κ ≠ 0 := nzU_ne x ρ e hR _ hκz
    have hκd : (UE.val x ρ p.κ)′ = 0 := kOK_deriv x ρ e p.κ hR hx hκn hdk
    have hκi : ((UE.val x ρ p.κ)⁻¹)′ = 0 := by
      simp [Derivation.leibniz_inv, hκd]
    -- the decision of `g` in the field of `e`
    have hRg : Realizes x (rho' x ρ p.fr) (.add p.g (zsum (Rn e))) := by
      refine rlz_sub hC x ρ hx e _ p.fr hR hfr fun m hm ↦ ?_
      simp only [UE.nodes, List.mem_append] at hm
      rcases hm with hm | hm
      · rcases hgn m hm with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
      · obtain ⟨n, hn, hs⟩ := zsum_nodes _ m hm
        exact Or.inl (nodes_sub e n (List.mem_reverse.mp hn) m hs)
    have hnf : ∀ m ∈ e.nodes, p.fr.lookup m = none := by
      intro m hm
      cases hl : p.fr.lookup m with
      | none => rfl
      | some v =>
        have := hfr _ (lookup_mem hl)
        simp only [frOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact absurd hm this.1.1
    have hGg : Gen K' x (rho' x ρ p.fr) (.add p.g (zsum (Rn e))) := by
      intro z
      refine gen_mono hG e.nodes (fun s hs ↦ hs) _ (Set.mem_insert _ _) (fun s hs ↦ ?_) z
      refine Set.mem_insert_of_mem _ ⟨s, ?_, rho'_of_none x ρ p.fr s (hnf s hs)⟩
      simp only [UE.nodes, List.mem_append, Set.mem_ofPred_eq]
      exact Or.inr (nodes_zsum _ s (List.mem_reverse.mpr hs) s (self_mem_nodesU e s hs))
    have key := zsum_spec p.g b (fun K'' F'' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      hD₁ p.g b hb K'' F'' hC' hc' x' ρ' hx' hR' hG') (Rn e) hz K' F' hC hconst x
      (rho' x ρ p.fr) hx hRg hGg
    rw [key, hsplit, hasElementaryIntegral_add_iff_left hE₂]
    simp only [Plan.e₁, UE.val, val_sub]
    constructor
    · intro hg
      exact hg.const_mul _ hκd
    · intro hg
      have := hg.const_mul _ hκi
      rwa [← mul_assoc, inv_mul_cancel₀ hκ0, one_mul] at this

/-! ### A value-preserving rewriting before a decision -/

/-- **`D` on `e′`**, an expression with nodes among those of `e` and the value of `e` (zero test),
the nodes of `e` put back (`zsum_spec`). -/
def simpRun (S : UE → UE) (D : UE → Option Bool) (e : UE) : Option Bool :=
  let e' := S e
  if e'.nodes.all (fun s ↦ decide (s ∈ e.nodes)) && MG.zeroT e (.add e (.neg e')) &&
    zOK e' (Rn e) then D e' else none

set_option maxHeartbeats 800000 in
lemma simpRun_ok (S : UE → UE) (D : UE → Option Bool) (hD : UOK D) : UOK (simpRun S D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold simpRun at h
  dsimp only at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hn, hz0⟩, hz⟩ := hok
  have hv : UE.val x ρ e = UE.val x ρ (S e) := by
    have := MG.zeroT_val x ρ e _ hR hx hz0
    simp only [UE.val] at this
    linear_combination this
  have hR' : Realizes x ρ (.add (S e) (zsum (Rn e))) := by
    refine realizes_mono (fun m hm ↦ ?_) hR
    simp only [UE.nodes, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hn m hm
    · obtain ⟨n, hn', hs⟩ := zsum_nodes _ m hm
      exact nodes_sub e n (List.mem_reverse.mp hn') m hs
  have hG' : Gen K' x ρ (.add (S e) (zsum (Rn e))) := by
    refine gen_sub hG fun s hs ↦ ?_
    simp only [UE.nodes, List.mem_append]
    exact Or.inr (nodes_zsum _ s (List.mem_reverse.mpr hs) s (self_mem_nodesU e s hs))
  have key := zsum_spec (S e) ans (fun K'' F'' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR'' hG'' ↦
    hD (S e) ans h K'' F'' hC' hc' x' ρ' hx' hR'' hG'') (Rn e) hz K' F' hC hconst x ρ hx hR' hG'
  rw [key, hv]

/-- **Plans in turn.** -/
def spxList (D₁ D₂ : UE → Option Bool) : List Plan → UE → Option Bool
  | [], _ => none
  | p :: ps, e => (spxRun D₁ D₂ p e).orElse fun _ ↦ spxList D₁ D₂ ps e

lemma spxList_ok (D₁ D₂ : UE → Option Bool) (hD₁ : UOK D₁) (hD₂ : UOK D₂) :
    ∀ ps : List Plan, UOK (spxList D₁ D₂ ps)
  | [] => fun _ _ h ↦ by cases h
  | p :: ps => fun e ans h ↦ by
    simp only [spxList] at h
    rcases orElse_some_T h with h | h
    · exact spxRun_ok D₁ D₂ hD₁ hD₂ p e ans h
    · exact spxList_ok D₁ D₂ hD₁ hD₂ ps e ans h

/-- **The plans of a proposal function** (untrusted), in turn. -/
def spx (P : UE → List Plan) (D₁ D₂ : UE → Option Bool) (e : UE) : Option Bool :=
  spxList D₁ D₂ (P e) e

lemma spx_ok (P : UE → List Plan) (D₁ D₂ : UE → Option Bool) (hD₁ : UOK D₁) (hD₂ : UOK D₂) :
    UOK (spx P D₁ D₂) := fun e ans h ↦ spxList_ok D₁ D₂ hD₁ hD₂ (P e) e ans h

end SPX

end Uni
