import RischTragerBronstein.Mixed.ConstBaseSpec
import RischTragerBronstein.Mixed.UnifiedSubE
import RischTragerBronstein.Mixed.UnifiedMobRad
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# Constant factors and rescaled exponentials

Computer algebra systems write constants as `exp(1)`, `exp(-1/2)`, `log 2`, `√3` inside
expressions: `2 e/(4x² + 1)`, `2 e eˣ/(e x + e)`, `exp(e eˣ)`, `e⁻¹ e^{2x}/(e⁻² e^{2x} + 1)`.
Under `Realizes` such a node is a non-zero constant of the field (`exp c`: `θ′ = 0`, `θ ≠ 0`;
`log c`, `c ≠ 1`: transcendental, so non-zero; `root n c`, `c ≠ 0`), with no relation needed
between them.

**The rewriting** (`CFPlan.sp`): every subterm `u` is written as `m · f`, with `m` a product of
integer powers of the constant nodes `ks` (an exponent vector) and `f` an expression without
them; sums need equal vectors, the arguments of exponentials, roots and arctangents the zero
vector, and the argument of a logarithm any vector (`log(m f)′ = log(f)′`). An exponential node
`exp a` may be **rescaled**: its image `exp f` gets the value `m_s · exp a` (`m_s` a product of
constant nodes, the scaling `s` of the plan), which is again an exponential of the same argument
(`(m_s θ)′ = a′ (m_s θ)`): `exp(e eˣ)` is `exp(u)` for the exponential `u = e eˣ` of `x`.

**`cfRun_ok`**: for every decision function `D` correct in the shape of `uDecideS_spec` (`UOK`)
and every plan passing its checks (`CFPlan.ok`: the constant nodes, injectivity of the images, no
new constant logarithm), `cfRun D P` is correct in the same shape: `∫ m f` is elementary iff
`∫ f` is (`m` a non-zero constant), and `f` is realized in the same field by the images.
No hypothesis beyond `Realizes` is used.

`cfPlan` (library code, not trusted) chooses the constant nodes and solves the scalings;
`cfChain` is the chain of deciders run on `f`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly

/-! ### Constant nodes -/

/-- **A constant node**: `exp a` with `a` a rational constant expression, `log c` for a rational
`c ≠ 1`, `root n c` (`n > 0`) of a rational `c ≠ 0`. -/
def cfCN : UE → Bool
  | .exp a => (cval a).isSome
  | .log (.cst c) => decide (c ≠ 1)
  | .root n (.cst c) => decide (0 < n) && decide (c ≠ 0)
  | _ => false

lemma cval_nodes : ∀ (a : UE) (c : ℚ), cval a = some c → a.nodes = []
  | .cst _, _, _ => rfl
  | .add a b, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h
    simp [UE.nodes, cval_nodes a p hp, cval_nodes b q hq]
  | .mul a b, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h
    simp [UE.nodes, cval_nodes a p hp, cval_nodes b q hq]
  | .neg a, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h
    simp [UE.nodes, cval_nodes a p hp]
  | .inv a, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h
    simp [UE.nodes, cval_nodes a p hp]
  | .x, _, h => by simp [cval] at h
  | .root _ _, _, h => by simp [cval] at h
  | .exp _, _, h => by simp [cval] at h
  | .log _, _, h => by simp [cval] at h
  | .atan _, _, h => by simp [cval] at h

/-- The nodes of a constant node other than itself: none. -/
lemma cfCN_nodes {t s : UE} (hc : cfCN t = true) (hs : s ∈ t.nodes) : s = t := by
  cases t with
  | exp a =>
    obtain ⟨c, hcv⟩ := Option.isSome_iff_exists.mp hc
    simpa [UE.nodes, cval_nodes a c hcv] using hs
  | log a =>
    cases a with
    | cst c => simpa [UE.nodes] using hs
    | _ => simp [cfCN] at hc
  | root n a =>
    cases a with
    | cst c => simpa [UE.nodes] using hs
    | _ => simp [cfCN] at hc
  | _ => simp [cfCN] at hc

/-- Nodes are roots, exponentials, logarithms, arctangents. -/
lemma mem_nodes_shape : ∀ (u t : UE), t ∈ u.nodes →
    (∃ n a, t = .root n a) ∨ (∃ a, t = .exp a) ∨ (∃ a, t = .log a) ∨ (∃ a, t = .atan a)
  | .x, _, h => by cases h
  | .cst _, _, h => by cases h
  | .add a b, t, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_shape a t h
    · exact mem_nodes_shape b t h
  | .mul a b, t, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_shape a t h
    · exact mem_nodes_shape b t h
  | .neg a, t, h => mem_nodes_shape a t h
  | .inv a, t, h => mem_nodes_shape a t h
  | .root n a, t, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_shape a t h
    · rw [List.mem_singleton.mp h]; exact Or.inl ⟨n, a, rfl⟩
  | .exp a, t, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_shape a t h
    · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inl ⟨a, rfl⟩)
  | .log a, t, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_shape a t h
    · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | .atan a, t, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_shape a t h
    · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

section CN

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

/-- **The value of a constant node is a non-zero constant.** -/
lemma cfCN_prop {e t : UE} (hR : Realizes x ρ e) (ht : t ∈ e.nodes) (hc : cfCN t = true) :
    ρ t ≠ 0 ∧ (ρ t)′ = 0 := by
  cases t with
  | exp a =>
    obtain ⟨c, hcv⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨h1, h2⟩ := hR.2.1 a ht
    refine ⟨h2, ?_⟩
    rw [h1, cval_spec x ρ a c hcv, Differential.deriv_ratCast_L, zero_mul]
  | log a =>
    cases a with
    | cst c =>
      simp only [cfCN, decide_eq_true_eq] at hc
      have h1 := (hR.2.2.1 (.cst c) ht).1
      refine ⟨?_, ?_⟩
      · have := hR.2.2.2.2 c ht hc X X_ne_zero
        simpa using this
      · rw [h1]
        simp [UE.val, Differential.deriv_ratCast_L]
    | _ => simp [cfCN] at hc
  | root n a =>
    cases a with
    | cst c =>
      simp only [cfCN, Bool.and_eq_true, decide_eq_true_eq] at hc
      have h1 : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) ht
      have hne : ρ (.root n (.cst c)) ≠ 0 := by
        intro h0
        rw [h0, zero_pow hc.1.ne'] at h1
        exact hc.2 (by exact_mod_cast h1.symm)
      refine ⟨hne, ?_⟩
      have := constE_deriv x ρ (.root n (.cst c)) (by simp [constE, hc.1]) (by
        intro m b hb
        simp only [UE.nodes, List.nil_append, List.mem_singleton, UE.root.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hR.1 m (.cst c) ht)
      simpa [UE.val] using this
    | _ => simp [cfCN] at hc
  | _ => simp [cfCN] at hc

end CN

/-! ### Exponent vectors over the constant nodes -/

/-- The sum of two exponent vectors (the shorter padded with zeros). -/
def vadd : List ℤ → List ℤ → List ℤ
  | [], w => w
  | a :: v, [] => a :: v
  | a :: v, b :: w => (a + b) :: vadd v w

def vneg (v : List ℤ) : List ℤ := v.map (fun a ↦ -a)

def vz (v : List ℤ) : Bool := v.all (fun a ↦ decide (a = 0))

def unitV : ℕ → List ℤ
  | 0 => [1]
  | i + 1 => 0 :: unitV i

/-- The position of `t` in `ks`. -/
def cfIdx (t : UE) : List UE → Option ℕ
  | [] => none
  | k :: ks => if k = t then some 0 else (cfIdx t ks).map (· + 1)

lemma cfIdx_none {t : UE} : ∀ {ks : List UE}, cfIdx t ks = none → t ∉ ks
  | [], _ => by simp
  | k :: ks, h => by
    by_cases hk : k = t
    · simp [cfIdx, hk] at h
    · simp only [cfIdx, if_neg hk, Option.map_eq_none_iff] at h
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact hk hm.symm
      · exact cfIdx_none h hm

lemma cfIdx_mem {t : UE} : ∀ {ks : List UE} {i : ℕ}, cfIdx t ks = some i → t ∈ ks
  | [], _, h => by simp [cfIdx] at h
  | k :: ks, i, h => by
    by_cases hk : k = t
    · subst hk; exact List.mem_cons_self
    · simp only [cfIdx, if_neg hk] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.mem_cons_of_mem _ (cfIdx_mem hj)

section Vec

variable {E : Type*} [Field E]

/-- **The value of an exponent vector**: `∏ ρ(kᵢ)^{vᵢ}`. -/
noncomputable def mval (ρ : UE → E) : List UE → List ℤ → E
  | [], _ => 1
  | _ :: _, [] => 1
  | k :: ks, a :: v => ρ k ^ a * mval ρ ks v

variable (ρ : UE → E)

lemma mval_nil : ∀ ks, mval ρ ks [] = 1
  | [] => rfl
  | _ :: _ => rfl

lemma mval_vadd : ∀ (ks : List UE) (v w : List ℤ), (∀ k ∈ ks, ρ k ≠ 0) →
    mval ρ ks (vadd v w) = mval ρ ks v * mval ρ ks w
  | [], _, _, _ => by simp [mval]
  | _ :: _, [], w, _ => by simp [vadd, mval]
  | _ :: _, _ :: _, [], _ => by simp [vadd, mval]
  | k :: ks, a :: v, b :: w, h => by
    simp only [vadd, mval]
    rw [zpow_add₀ (h k List.mem_cons_self),
      mval_vadd ks v w (fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk'))]
    ring

lemma mval_vneg : ∀ (ks : List UE) (v : List ℤ), (∀ k ∈ ks, ρ k ≠ 0) →
    mval ρ ks (vneg v) = (mval ρ ks v)⁻¹
  | [], _, _ => by simp [mval]
  | _ :: _, [], _ => by simp [vneg, mval]
  | k :: ks, a :: v, h => by
    have hv : vneg (a :: v) = (-a) :: vneg v := rfl
    rw [hv, mval, mval, mval_vneg ks v (fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')),
      zpow_neg, mul_inv]

lemma mval_vz : ∀ (ks : List UE) (v : List ℤ), vz v = true → mval ρ ks v = 1
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, a :: v, h => by
    simp only [vz, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [mval, h.1, zpow_zero, one_mul]
    exact mval_vz ks v h.2

lemma mval_ne_zero : ∀ (ks : List UE) (v : List ℤ), (∀ k ∈ ks, ρ k ≠ 0) → mval ρ ks v ≠ 0
  | [], _, _ => one_ne_zero
  | _ :: _, [], _ => one_ne_zero
  | k :: ks, a :: v, h =>
    mul_ne_zero (zpow_ne_zero _ (h k List.mem_cons_self))
      (mval_ne_zero ks v fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk'))

lemma mval_mem {S : Type*} [SetLike S E] [SubfieldClass S E] (s : S) :
    ∀ (ks : List UE) (v : List ℤ), (∀ k ∈ ks, ρ k ∈ s) → mval ρ ks v ∈ s
  | [], _, _ => one_mem s
  | _ :: _, [], _ => one_mem s
  | k :: ks, a :: v, h =>
    mul_mem (zpow_mem (h k List.mem_cons_self) a)
      (mval_mem s ks v fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk'))

lemma mval_unit {t : UE} : ∀ (ks : List UE) (i : ℕ), cfIdx t ks = some i →
    mval ρ ks (unitV i) = ρ t
  | [], _, h => by simp [cfIdx] at h
  | k :: ks, i, h => by
    by_cases hk : k = t
    · subst hk
      simp [cfIdx] at h
      subst h
      simp [unitV, mval, mval_nil]
    · simp only [cfIdx, if_neg hk] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [unitV, mval, zpow_zero, one_mul]
      exact mval_unit ks j hj

end Vec

section ConstSub

variable {E : Type*} [Field E] [Differential E]

/-- The constants of a differential field, as a subfield. -/
def constSubF : Subfield E where
  carrier := {z | z′ = 0}
  mul_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb]; simp
  one_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := fun {a} ha ↦ by
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  inv_mem' := fun a ha ↦ by
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha]; simp

/-- A product of integer powers of constants is a constant. -/
lemma mval_deriv (ρ : UE → E) (ks : List UE) (v : List ℤ) (h : ∀ k ∈ ks, (ρ k)′ = 0) :
    (mval ρ ks v)′ = 0 :=
  mval_mem ρ (constSubF (E := E)) ks v h

end ConstSub

/-! ### The plan and the rewriting -/

/-- **A plan**: the constant nodes `ks`, and scalings `sc` of exponential nodes (the image of
`exp a` has the value `mval ks s · exp a`). -/
structure CFPlan where
  ks : List UE
  sc : List (UE × List ℤ)

/-- A constant logarithm `log c`. -/
def isLogC : UE → Bool
  | .log (.cst _) => true
  | _ => false

namespace CFPlan

variable (D : CFPlan)

/-- The scaling of a node (exponentials only). -/
def scl (t : UE) : List ℤ :=
  match t with
  | .exp _ => (D.sc.lookup t).getD []
  | _ => []

/-- **The rewriting**: `u = mval v · f`. -/
def sp : UE → Option (List ℤ × UE)
  | .x => some ([], .x)
  | .cst q => some ([], .cst q)
  | .add a b => (sp a).bind fun p ↦ (sp b).bind fun r ↦
      if vz (vadd p.1 (vneg r.1)) then some (p.1, .add p.2 r.2) else none
  | .mul a b => (sp a).bind fun p ↦ (sp b).map fun r ↦ (vadd p.1 r.1, .mul p.2 r.2)
  | .neg a => (sp a).map fun p ↦ (p.1, .neg p.2)
  | .inv a => (sp a).map fun p ↦ (vneg p.1, .inv p.2)
  | .root n a =>
    match cfIdx (.root n a) D.ks with
    | some i => some (unitV i, .cst 1)
    | none => (sp a).bind fun p ↦ if vz p.1 then some ([], .root n p.2) else none
  | .exp a =>
    match cfIdx (.exp a) D.ks with
    | some i => some (unitV i, .cst 1)
    | none => (sp a).bind fun p ↦
        if vz p.1 then some (vneg (D.scl (.exp a)), .exp p.2) else none
  | .log a =>
    match cfIdx (.log a) D.ks with
    | some i => some (unitV i, .cst 1)
    | none => (sp a).map fun p ↦ ([], .log p.2)
  | .atan a =>
    match cfIdx (.atan a) D.ks with
    | some i => some (unitV i, .cst 1)
    | none => (sp a).bind fun p ↦ if vz p.1 then some ([], .atan p.2) else none

/-- The image of a node. -/
def img (t : UE) : Option UE := (D.sp t).map Prod.snd

/-- **The new realization**: the image of a node gets the scaled value of the node. -/
noncomputable def rho {E : Type*} [Field E] (e : UE) (ρ : UE → E) (t' : UE) : E :=
  match (e.nodes.filter fun t ↦ !decide (t ∈ D.ks)).find? (fun t ↦ decide (D.img t = some t')) with
  | some t => mval ρ D.ks (D.scl t) * ρ t
  | none => 0

/-- **The checks of a plan**: the constant nodes are constant nodes of `e`; distinct nodes have
distinct images; no image is a new constant logarithm. -/
def ok (e : UE) : Bool :=
  D.ks.all (fun k ↦ cfCN k && decide (k ∈ e.nodes)) &&
  e.nodes.all (fun t₁ ↦ e.nodes.all fun t₂ ↦
    decide (t₁ ∈ D.ks) || decide (t₂ ∈ D.ks) || !decide (D.img t₁ = D.img t₂) ||
      decide (t₁ = t₂)) &&
  e.nodes.all (fun t ↦ decide (t ∈ D.ks) || (match D.img t with
    | some s => !isLogC s || decide (t = s)
    | none => true))

/-- The checks, as propositions. -/
structure OK (e : UE) : Prop where
  ks : ∀ k ∈ D.ks, cfCN k = true ∧ k ∈ e.nodes
  inj : ∀ t₁ ∈ e.nodes, ∀ t₂ ∈ e.nodes, t₁ ∉ D.ks → t₂ ∉ D.ks → ∀ s, D.img t₁ = some s →
    D.img t₂ = some s → t₁ = t₂
  logc : ∀ t ∈ e.nodes, t ∉ D.ks → ∀ s, D.img t = some s → isLogC s = true → t = s

lemma ok_spec {e : UE} (h : D.ok e = true) : D.OK e := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hks, hinj⟩, hlc⟩ := h
  refine ⟨fun k hk ↦ by simpa using hks k hk, fun t₁ h₁ t₂ h₂ hn₁ hn₂ s hs₁ hs₂ ↦ ?_,
    fun t ht hn s hs hl ↦ ?_⟩
  · have := hinj t₁ h₁ t₂ h₂
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    rcases this with ((h | h) | h) | h
    · exact absurd h hn₁
    · exact absurd h hn₂
    · exact absurd (hs₁.trans hs₂.symm) h
    · exact h
  · have := hlc t ht
    rw [hs] at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rcases this with h | h | h
    · exact absurd h hn
    · rw [hl] at h; cases h
    · exact h

end CFPlan

/-! ### The images -/

namespace CFPlan

variable {D : CFPlan}

lemma img_exp {a f : UE} {v : List ℤ} (hn : cfIdx (.exp a) D.ks = none)
    (h : D.sp (.exp a) = some (v, f)) :
    ∃ va fa, D.sp a = some (va, fa) ∧ vz va = true ∧ v = vneg (D.scl (.exp a)) ∧ f = .exp fa := by
  simp only [sp, hn] at h
  obtain ⟨⟨va, fa⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨va, fa, hp, hz, rfl, rfl⟩

lemma img_log {a f : UE} {v : List ℤ} (hn : cfIdx (.log a) D.ks = none)
    (h : D.sp (.log a) = some (v, f)) :
    ∃ va fa, D.sp a = some (va, fa) ∧ v = [] ∧ f = .log fa := by
  simp only [sp, hn] at h
  obtain ⟨⟨va, fa⟩, hp, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨va, fa, hp, rfl, rfl⟩

lemma img_root {n : ℕ} {a f : UE} {v : List ℤ} (hn : cfIdx (.root n a) D.ks = none)
    (h : D.sp (.root n a) = some (v, f)) :
    ∃ va fa, D.sp a = some (va, fa) ∧ vz va = true ∧ v = [] ∧ f = .root n fa := by
  simp only [sp, hn] at h
  obtain ⟨⟨va, fa⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨va, fa, hp, hz, rfl, rfl⟩

lemma img_atan {a f : UE} {v : List ℤ} (hn : cfIdx (.atan a) D.ks = none)
    (h : D.sp (.atan a) = some (v, f)) :
    ∃ va fa, D.sp a = some (va, fa) ∧ vz va = true ∧ v = [] ∧ f = .atan fa := by
  simp only [sp, hn] at h
  obtain ⟨⟨va, fa⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨va, fa, hp, hz, rfl, rfl⟩

lemma cfIdx_none_of {t : UE} (h : t ∉ D.ks) : cfIdx t D.ks = none := by
  rcases hi : cfIdx t D.ks with _ | i
  · rfl
  · exact absurd (cfIdx_mem hi) h

variable {e : UE} (hok : D.OK e) {E : Type*} [Field E] (ρ : UE → E)
include hok

/-- The value of an image. -/
lemma rho_img {t t' : UE} (ht : t ∈ e.nodes) (hn : t ∉ D.ks) (hi : D.img t = some t') :
    D.rho e ρ t' = mval ρ D.ks (D.scl t) * ρ t := by
  unfold rho
  have hex : ∃ s ∈ e.nodes.filter (fun t ↦ !decide (t ∈ D.ks)),
      decide (D.img s = some t') = true :=
    ⟨t, List.mem_filter.mpr ⟨ht, by simpa using hn⟩, by simpa using hi⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hs]
  have hm := List.mem_filter.mp (List.mem_of_find?_eq_some hs)
  have hsi := List.find?_some hs
  simp only [decide_eq_true_eq] at hsi
  have hsn : s ∉ D.ks := by simpa using hm.2
  rw [hok.inj s hm.1 t ht hsn hn t' hsi hi]

end CFPlan

/-! ### Values, nodes, realization, generation -/

namespace CFPlan

variable {D : CFPlan} {e : UE} (hok : D.OK e) {E : Type*} [Field E] [CharZero E]
  [Differential E] (x : E) (ρ : UE → E) (hR : Realizes x ρ e)
include hok hR

lemma ks_ne : ∀ k ∈ D.ks, ρ k ≠ 0 := fun k hk ↦
  (cfCN_prop x ρ hR (hok.ks k hk).2 (hok.ks k hk).1).1

lemma ks_const : ∀ k ∈ D.ks, (ρ k)′ = 0 := fun k hk ↦
  (cfCN_prop x ρ hR (hok.ks k hk).2 (hok.ks k hk).1).2

/-- A node that is not constant: its value is `mval v · ρ'(image)`. -/
lemma val_nodeF {t f : UE} {v : List ℤ} (ht : t ∈ e.nodes) (hn : t ∉ D.ks)
    (hsp : D.sp t = some (v, f)) (hv : v = vneg (D.scl t)) :
    ρ t = mval ρ D.ks v * D.rho e ρ f := by
  have hi : D.img t = some f := by simp [img, hsp]
  rw [rho_img hok ρ ht hn hi, hv, mval_vneg ρ _ _ (ks_ne hok x ρ hR), ← mul_assoc,
    inv_mul_cancel₀ (mval_ne_zero ρ _ _ (ks_ne hok x ρ hR)), one_mul]

/-- **The value is preserved**: `⟦u⟧ = mval v · ⟦f⟧′`. -/
theorem val_sp : ∀ u : UE, (∀ s ∈ u.nodes, s ∈ e.nodes) → ∀ (v : List ℤ) (f : UE),
    D.sp u = some (v, f) → val x ρ u = mval ρ D.ks v * val x (D.rho e ρ) f
  | .x, _, v, f, h => by
    simp only [sp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val, mval_nil]
  | .cst q, _, v, f, h => by
    simp only [sp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val, mval_nil]
  | .add a b, hs, v, f, h => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vb, fb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hne := ks_ne hok x ρ hR
    have hm := mval_vz ρ D.ks _ hz
    rw [mval_vadd ρ _ _ _ hne, mval_vneg ρ _ _ hne] at hm
    have hab : mval ρ D.ks vb = mval ρ D.ks va := by
      rw [mul_inv_eq_one₀ (mval_ne_zero ρ D.ks vb hne)] at hm
      exact hm.symm
    rw [UE.val, UE.val, val_sp a (fun s h ↦ hs s (List.mem_append_left _ h)) va fa ha,
      val_sp b (fun s h ↦ hs s (List.mem_append_right _ h)) vb fb hb, hab]
    ring
  | .mul a b, hs, v, f, h => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vb, fb⟩, hb, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [UE.val, UE.val, val_sp a (fun s h ↦ hs s (List.mem_append_left _ h)) va fa ha,
      val_sp b (fun s h ↦ hs s (List.mem_append_right _ h)) vb fb hb,
      mval_vadd ρ _ _ _ (ks_ne hok x ρ hR)]
    ring
  | .neg a, hs, v, f, h => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [UE.val, UE.val, val_sp a hs va fa ha]
    ring
  | .inv a, hs, v, f, h => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [UE.val, UE.val, val_sp a hs va fa ha, mval_vneg ρ _ _ (ks_ne hok x ρ hR), mul_inv]
  | .root n a, hs, v, f, h => by
    have ht : UE.root n a ∈ e.nodes := hs _ (by simp [UE.nodes])
    rcases hi : cfIdx (.root n a) D.ks with _ | i
    · obtain ⟨va, fa, -, -, hv, rfl⟩ := img_root hi h
      rw [UE.val, UE.val]
      exact val_nodeF hok x ρ hR ht (cfIdx_none hi) h (by rw [hv]; rfl)
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [UE.val, mval_unit ρ D.ks i hi]
      simp [UE.val]
  | .exp a, hs, v, f, h => by
    have ht : UE.exp a ∈ e.nodes := hs _ (by simp [UE.nodes])
    rcases hi : cfIdx (.exp a) D.ks with _ | i
    · obtain ⟨va, fa, -, -, hv, rfl⟩ := img_exp hi h
      rw [UE.val, UE.val]
      exact val_nodeF hok x ρ hR ht (cfIdx_none hi) h hv
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [UE.val, mval_unit ρ D.ks i hi]
      simp [UE.val]
  | .log a, hs, v, f, h => by
    have ht : UE.log a ∈ e.nodes := hs _ (by simp [UE.nodes])
    rcases hi : cfIdx (.log a) D.ks with _ | i
    · obtain ⟨va, fa, -, hv, rfl⟩ := img_log hi h
      rw [UE.val, UE.val]
      exact val_nodeF hok x ρ hR ht (cfIdx_none hi) h (by rw [hv]; rfl)
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [UE.val, mval_unit ρ D.ks i hi]
      simp [UE.val]
  | .atan a, hs, v, f, h => by
    have ht : UE.atan a ∈ e.nodes := hs _ (by simp [UE.nodes])
    rcases hi : cfIdx (.atan a) D.ks with _ | i
    · obtain ⟨va, fa, -, -, hv, rfl⟩ := img_atan hi h
      rw [UE.val, UE.val]
      exact val_nodeF hok x ρ hR ht (cfIdx_none hi) h (by rw [hv]; rfl)
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [UE.val, mval_unit ρ D.ks i hi]
      simp [UE.val]

/-- A node with a zero vector argument: the argument keeps its value. -/
lemma val_arg {a fa : UE} {va : List ℤ} (hs : ∀ s ∈ a.nodes, s ∈ e.nodes)
    (ha : D.sp a = some (va, fa)) (hz : vz va = true) :
    val x (D.rho e ρ) fa = val x ρ a := by
  rw [val_sp hok x ρ hR a hs va fa ha, mval_vz ρ _ _ hz, one_mul]

end CFPlan

namespace CFPlan

variable {D : CFPlan}

/-- **The nodes of the rewritten expression are images** of nodes that are not constant. -/
lemma nodes_sp : ∀ (u : UE) (v : List ℤ) (f : UE), D.sp u = some (v, f) →
    ∀ t' ∈ f.nodes, ∃ t ∈ u.nodes, t ∉ D.ks ∧ D.img t = some t'
  | .x, v, f, h, t', ht' => by
    simp only [sp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases ht'
  | .cst _, v, f, h, t', ht' => by
    simp only [sp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases ht'
  | .add a b, v, f, h, t', ht' => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vb, fb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rcases List.mem_append.mp ht' with h1 | h1
    · obtain ⟨t, ht, h2⟩ := nodes_sp a va fa ha t' h1
      exact ⟨t, List.mem_append_left _ ht, h2⟩
    · obtain ⟨t, ht, h2⟩ := nodes_sp b vb fb hb t' h1
      exact ⟨t, List.mem_append_right _ ht, h2⟩
  | .mul a b, v, f, h, t', ht' => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vb, fb⟩, hb, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases List.mem_append.mp ht' with h1 | h1
    · obtain ⟨t, ht, h2⟩ := nodes_sp a va fa ha t' h1
      exact ⟨t, List.mem_append_left _ ht, h2⟩
    · obtain ⟨t, ht, h2⟩ := nodes_sp b vb fb hb t' h1
      exact ⟨t, List.mem_append_right _ ht, h2⟩
  | .neg a, v, f, h, t', ht' => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact nodes_sp a va fa ha t' ht'
  | .inv a, v, f, h, t', ht' => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact nodes_sp a va fa ha t' ht'
  | .root n a, v, f, h, t', ht' => by
    rcases hi : cfIdx (.root n a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, -, rfl⟩ := img_root hi h
      rcases List.mem_append.mp ht' with h1 | h1
      · obtain ⟨t, ht, h2⟩ := nodes_sp a va fa ha t' h1
        exact ⟨t, List.mem_append_left _ ht, h2⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), cfIdx_none hi,
          by simp [img, h]⟩
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases ht'
  | .exp a, v, f, h, t', ht' => by
    rcases hi : cfIdx (.exp a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, -, rfl⟩ := img_exp hi h
      rcases List.mem_append.mp ht' with h1 | h1
      · obtain ⟨t, ht, h2⟩ := nodes_sp a va fa ha t' h1
        exact ⟨t, List.mem_append_left _ ht, h2⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), cfIdx_none hi,
          by simp [img, h]⟩
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases ht'
  | .log a, v, f, h, t', ht' => by
    rcases hi : cfIdx (.log a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, rfl⟩ := img_log hi h
      rcases List.mem_append.mp ht' with h1 | h1
      · obtain ⟨t, ht, h2⟩ := nodes_sp a va fa ha t' h1
        exact ⟨t, List.mem_append_left _ ht, h2⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), cfIdx_none hi,
          by simp [img, h]⟩
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases ht'
  | .atan a, v, f, h, t', ht' => by
    rcases hi : cfIdx (.atan a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, -, rfl⟩ := img_atan hi h
      rcases List.mem_append.mp ht' with h1 | h1
      · obtain ⟨t, ht, h2⟩ := nodes_sp a va fa ha t' h1
        exact ⟨t, List.mem_append_left _ ht, h2⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), cfIdx_none hi,
          by simp [img, h]⟩
    · simp only [sp, hi, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases ht'

/-- **Every node that is not constant has its image among the nodes of the rewritten
expression** (the constant nodes have no other nodes). -/
lemma cover_sp (hks : ∀ k ∈ D.ks, cfCN k = true) : ∀ (u : UE) (v : List ℤ) (f : UE),
    D.sp u = some (v, f) → ∀ t ∈ u.nodes, t ∉ D.ks → ∃ t', D.img t = some t' ∧ t' ∈ f.nodes
  | .x, _, _, _, _, ht, _ => by cases ht
  | .cst _, _, _, _, _, ht, _ => by cases ht
  | .add a b, v, f, h, t, ht, hn => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vb, fb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rcases List.mem_append.mp ht with h1 | h1
    · obtain ⟨t', h2, h3⟩ := cover_sp hks a va fa ha t h1 hn
      exact ⟨t', h2, List.mem_append_left _ h3⟩
    · obtain ⟨t', h2, h3⟩ := cover_sp hks b vb fb hb t h1 hn
      exact ⟨t', h2, List.mem_append_right _ h3⟩
  | .mul a b, v, f, h, t, ht, hn => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vb, fb⟩, hb, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases List.mem_append.mp ht with h1 | h1
    · obtain ⟨t', h2, h3⟩ := cover_sp hks a va fa ha t h1 hn
      exact ⟨t', h2, List.mem_append_left _ h3⟩
    · obtain ⟨t', h2, h3⟩ := cover_sp hks b vb fb hb t h1 hn
      exact ⟨t', h2, List.mem_append_right _ h3⟩
  | .neg a, v, f, h, t, ht, hn => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact cover_sp hks a va fa ha t ht hn
  | .inv a, v, f, h, t, ht, hn => by
    simp only [sp] at h
    obtain ⟨⟨va, fa⟩, ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact cover_sp hks a va fa ha t ht hn
  | .root n a, v, f, h, t, ht, hn => by
    rcases hi : cfIdx (.root n a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, -, rfl⟩ := img_root hi h
      rcases List.mem_append.mp ht with h1 | h1
      · obtain ⟨t', h2, h3⟩ := cover_sp hks a va fa ha t h1 hn
        exact ⟨t', h2, List.mem_append_left _ h3⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, by simp [img, h], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · have hk := cfIdx_mem hi
      have := cfCN_nodes (hks _ hk) ht
      rw [this] at hn
      exact absurd hk hn
  | .exp a, v, f, h, t, ht, hn => by
    rcases hi : cfIdx (.exp a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, -, rfl⟩ := img_exp hi h
      rcases List.mem_append.mp ht with h1 | h1
      · obtain ⟨t', h2, h3⟩ := cover_sp hks a va fa ha t h1 hn
        exact ⟨t', h2, List.mem_append_left _ h3⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, by simp [img, h], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · have hk := cfIdx_mem hi
      have := cfCN_nodes (hks _ hk) ht
      rw [this] at hn
      exact absurd hk hn
  | .log a, v, f, h, t, ht, hn => by
    rcases hi : cfIdx (.log a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, rfl⟩ := img_log hi h
      rcases List.mem_append.mp ht with h1 | h1
      · obtain ⟨t', h2, h3⟩ := cover_sp hks a va fa ha t h1 hn
        exact ⟨t', h2, List.mem_append_left _ h3⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, by simp [img, h], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · have hk := cfIdx_mem hi
      have := cfCN_nodes (hks _ hk) ht
      rw [this] at hn
      exact absurd hk hn
  | .atan a, v, f, h, t, ht, hn => by
    rcases hi : cfIdx (.atan a) D.ks with _ | i
    · obtain ⟨va, fa, ha, -, -, rfl⟩ := img_atan hi h
      rcases List.mem_append.mp ht with h1 | h1
      · obtain ⟨t', h2, h3⟩ := cover_sp hks a va fa ha t h1 hn
        exact ⟨t', h2, List.mem_append_left _ h3⟩
      · rw [List.mem_singleton.mp h1]
        exact ⟨_, by simp [img, h], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · have hk := cfIdx_mem hi
      have := cfCN_nodes (hks _ hk) ht
      rw [this] at hn
      exact absurd hk hn

end CFPlan

namespace CFPlan

variable {D : CFPlan} {e : UE} (hok : D.OK e) {E : Type*} [Field E] [CharZero E]
  [Differential E] (x : E) (ρ : UE → E) (hR : Realizes x ρ e)
include hok hR

/-- The factor of a vector is a non-zero constant. -/
lemma vec_prop (v : List ℤ) : mval ρ D.ks v ≠ 0 ∧ (mval ρ D.ks v)′ = 0 :=
  ⟨mval_ne_zero ρ _ _ (ks_ne hok x ρ hR), mval_deriv ρ _ _ (ks_const hok x ρ hR)⟩

/-- **An expression whose nodes are images is realized** by the new values. -/
theorem realizes_img {f : UE} (himg : ∀ t' ∈ f.nodes, ∃ t ∈ e.nodes, t ∉ D.ks ∧ D.img t = some t') :
    Realizes x (D.rho e ρ) f := by
  have hsubA : ∀ {t a : UE}, t ∈ e.nodes → (∀ s ∈ a.nodes, s ∈ t.nodes) →
      ∀ s ∈ a.nodes, s ∈ e.nodes :=
    fun ht ha s hs ↦ nodes_trans (ha s hs) e ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n a' hm
    obtain ⟨t, ht, hn, hi⟩ := himg _ hm
    obtain ⟨⟨tv, tf⟩, hsp, htf⟩ := Option.map_eq_some_iff.mp hi
    simp only at htf
    subst htf
    rcases mem_nodes_shape e t ht with ⟨m, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨va, fa, ha, hz, -, hf⟩ := img_root (cfIdx_none_of hn) hsp
      simp only [UE.root.injEq] at hf
      obtain ⟨rfl, hfa⟩ := hf
      subst fa
      rw [rho_img hok ρ ht hn hi]
      simp only [scl, mval_nil, one_mul]
      rw [val_arg hok x ρ hR (hsubA ht fun s hs ↦ List.mem_append_left _ hs) ha hz]
      exact hR.1 n a ht
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_exp (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, -, -, hf⟩ := img_log (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_atan (cfIdx_none_of hn) hsp
      cases hf
  · intro a' hm
    obtain ⟨t, ht, hn, hi⟩ := himg _ hm
    obtain ⟨⟨tv, tf⟩, hsp, htf⟩ := Option.map_eq_some_iff.mp hi
    simp only at htf
    subst htf
    rcases mem_nodes_shape e t ht with ⟨m, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_root (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, ha, hz, -, hf⟩ := img_exp (cfIdx_none_of hn) hsp
      simp only [UE.exp.injEq] at hf
      subst fa
      rw [rho_img hok ρ ht hn hi,
        val_arg hok x ρ hR (hsubA ht fun s hs ↦ List.mem_append_left _ hs) ha hz]
      obtain ⟨hs0, hs'⟩ := vec_prop hok x ρ hR (D.scl (.exp a))
      obtain ⟨h1, h2⟩ := hR.2.1 a ht
      refine ⟨?_, mul_ne_zero hs0 h2⟩
      rw [Derivation.leibniz, hs', h1]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    · obtain ⟨va, fa, -, -, hf⟩ := img_log (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_atan (cfIdx_none_of hn) hsp
      cases hf
  · intro a' hm
    obtain ⟨t, ht, hn, hi⟩ := himg _ hm
    obtain ⟨⟨tv, tf⟩, hsp, htf⟩ := Option.map_eq_some_iff.mp hi
    simp only at htf
    subst htf
    rcases mem_nodes_shape e t ht with ⟨m, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_root (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_exp (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, ha, -, hf⟩ := img_log (cfIdx_none_of hn) hsp
      simp only [UE.log.injEq] at hf
      subst fa
      rw [rho_img hok ρ ht hn hi]
      simp only [scl, mval_nil, one_mul]
      have hv := val_sp hok x ρ hR a (hsubA ht fun s hs ↦ List.mem_append_left _ hs) va _ ha
      obtain ⟨h1, h2⟩ := hR.2.2.1 a ht
      obtain ⟨hm0, hm'⟩ := vec_prop hok x ρ hR va
      rw [hv] at h1 h2
      have hA : val x (D.rho e ρ) a' ≠ 0 := fun h0 ↦ h2 (by rw [h0, mul_zero])
      refine ⟨?_, hA⟩
      rw [h1, Derivation.leibniz, hm']
      simp only [smul_eq_mul, mul_zero, add_zero]
      rw [mul_div_mul_left _ _ hm0]
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_atan (cfIdx_none_of hn) hsp
      cases hf
  · intro a' hm
    obtain ⟨t, ht, hn, hi⟩ := himg _ hm
    obtain ⟨⟨tv, tf⟩, hsp, htf⟩ := Option.map_eq_some_iff.mp hi
    simp only at htf
    subst htf
    rcases mem_nodes_shape e t ht with ⟨m, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_root (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, -, -, -, hf⟩ := img_exp (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, -, -, hf⟩ := img_log (cfIdx_none_of hn) hsp
      cases hf
    · obtain ⟨va, fa, ha, hz, -, hf⟩ := img_atan (cfIdx_none_of hn) hsp
      simp only [UE.atan.injEq] at hf
      subst fa
      rw [rho_img hok ρ ht hn hi]
      simp only [scl, mval_nil, one_mul]
      rw [val_arg hok x ρ hR (hsubA ht fun s hs ↦ List.mem_append_left _ hs) ha hz]
      exact hR.2.2.2.1 a ht
  · intro c hm hc1
    obtain ⟨t, ht, hn, hi⟩ := himg _ hm
    have := hok.logc t ht hn _ hi rfl
    subst this
    rw [rho_img hok ρ ht hn hi]
    simp only [scl, mval_nil, one_mul]
    exact hR.2.2.2.2 c ht hc1

/-- **The rewritten expression is realized** by the new values. -/
theorem realizes_sp {v : List ℤ} {f : UE} (h : D.sp e = some (v, f)) :
    Realizes x (D.rho e ρ) f :=
  realizes_img hok x ρ hR (nodes_sp e v f h)

end CFPlan

namespace CFPlan

variable {D : CFPlan} {e : UE} (hok : D.OK e) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
  [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
  (x : F') (ρ : UE → F') (hR : Realizes x ρ e)
include hok hR

/-- **An expression containing the images of all the nodes that are not constant generates the
field.** -/
theorem gen_img (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (hG : Gen K' x ρ e) {f : UE}
    (hcov : ∀ s ∈ e.nodes, s ∉ D.ks → ∃ t', D.img s = some t' ∧ t' ∈ f.nodes) :
    Gen K' x (D.rho e ρ) f := by
  intro z
  refine (IntermediateField.adjoin_le_iff.mpr ?_) (hG z)
  rintro w (rfl | ⟨s, hs, rfl⟩)
  · exact IntermediateField.subset_adjoin K' _ (Set.mem_insert _ _)
  · have hs' : s ∈ e.nodes := hs
    by_cases hk : s ∈ D.ks
    · obtain ⟨q, hq⟩ := hconst _ (ks_const hok x ρ hR s hk)
      rw [← hq]
      exact IntermediateField.algebraMap_mem _ q
    · obtain ⟨t', hi, ht'⟩ := hcov s hs' hk
      have hr := rho_img hok ρ hs' hk hi
      obtain ⟨hs0, hsc⟩ := vec_prop hok x ρ hR (D.scl s)
      obtain ⟨q, hq⟩ := hconst _ hsc
      have hρ : ρ s = (algebraMap K' F' q)⁻¹ * D.rho e ρ t' := by
        rw [hr, hq, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      rw [hρ]
      exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ q))
        (IntermediateField.subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨t', ht', rfl⟩))

/-- **The rewritten expression generates the field.** -/
theorem gen_sp (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (hG : Gen K' x ρ e) {v : List ℤ} {f : UE} (h : D.sp e = some (v, f)) :
    Gen K' x (D.rho e ρ) f :=
  gen_img hok x ρ hR hconst hG (cover_sp (fun k hk ↦ (hok.ks k hk).1) e v f h)

end CFPlan

/-! ### The decision -/

/-- **The decision after the constant factor is taken out**: `D` on `f`. -/
def cfRun (D : UE → Option Bool) (P : CFPlan) (e : UE) : Option Bool :=
  if P.ok e then (P.sp e).bind fun p ↦ D p.2 else none

/-- **`cfRun` is correct** for every correct `D` and every plan. -/
theorem cfRun_ok (D : UE → Option Bool) (hD : UOK D) (P : CFPlan) : UOK (cfRun D P) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cfRun at h
  split_ifs at h with hok
  obtain ⟨⟨v, f⟩, hsp, hDf⟩ := Option.bind_eq_some_iff.mp h
  have hOK := P.ok_spec hok
  have key := hD f ans hDf K' F' hC hconst x (P.rho e ρ) hx (CFPlan.realizes_sp hOK x ρ hR hsp)
    (CFPlan.gen_sp hOK x ρ hR hconst hG hsp)
  rw [CFPlan.val_sp hOK x ρ hR e (fun s hs ↦ hs) v f hsp]
  obtain ⟨hm0, hm'⟩ := CFPlan.vec_prop hOK x ρ hR v
  rw [hei_const_mul_iff _ _ hm' hm0]
  exact key

/-! ### Sums with different constant factors: elementary when every term is -/

/-- The terms of a sum. -/
def sumTerms : UE → List UE
  | .add a b => sumTerms a ++ sumTerms b
  | t => [t]

lemma sumTerms_nodes : ∀ (u t : UE), t ∈ sumTerms u → ∀ s ∈ t.nodes, s ∈ u.nodes
  | .add a b, t, ht, s, hs => by
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ (sumTerms_nodes a t h s hs)
    · exact List.mem_append_right _ (sumTerms_nodes b t h s hs)
  | .x, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .cst _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .mul _ _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .neg _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .inv _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .root _ _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .exp _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .log _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs
  | .atan _, t, ht, s, hs => by simp only [sumTerms, List.mem_singleton] at ht; subst ht; exact hs

lemma nodes_sumTerms : ∀ (u s : UE), s ∈ u.nodes → ∃ t ∈ sumTerms u, s ∈ t.nodes
  | .add a b, s, hs => by
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨t, ht, h'⟩ := nodes_sumTerms a s h
      exact ⟨t, List.mem_append_left _ ht, h'⟩
    · obtain ⟨t, ht, h'⟩ := nodes_sumTerms b s h
      exact ⟨t, List.mem_append_right _ ht, h'⟩
  | .x, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .cst _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .mul _ _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .neg _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .inv _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .root _ _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .exp _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .log _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩
  | .atan _, s, hs => ⟨_, List.mem_singleton.mpr rfl, hs⟩

lemma hei_sumTerms {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) :
    ∀ u : UE, (∀ t ∈ sumTerms u, HasElementaryIntegral (val x ρ t)) →
      HasElementaryIntegral (val x ρ u)
  | .add a b, h => by
    rw [UE.val]
    exact (hei_sumTerms x ρ a fun t ht ↦ h t (List.mem_append_left _ ht)).add
      (hei_sumTerms x ρ b fun t ht ↦ h t (List.mem_append_right _ ht))
  | .x, h => h _ (List.mem_singleton.mpr rfl)
  | .cst _, h => h _ (List.mem_singleton.mpr rfl)
  | .mul _ _, h => h _ (List.mem_singleton.mpr rfl)
  | .neg _, h => h _ (List.mem_singleton.mpr rfl)
  | .inv _, h => h _ (List.mem_singleton.mpr rfl)
  | .root _ _, h => h _ (List.mem_singleton.mpr rfl)
  | .exp _, h => h _ (List.mem_singleton.mpr rfl)
  | .log _, h => h _ (List.mem_singleton.mpr rfl)
  | .atan _, h => h _ (List.mem_singleton.mpr rfl)

/-- The rewriting of every term. -/
def CFPlan.spAll (P : CFPlan) : List UE → Option (List (List ℤ × UE))
  | [] => some []
  | t :: ts => (P.sp t).bind fun r ↦ (CFPlan.spAll P ts).map (r :: ·)

lemma CFPlan.spAll_mem (P : CFPlan) : ∀ (l : List UE) (rs : List (List ℤ × UE)),
    P.spAll l = some rs → ∀ t ∈ l, ∃ r ∈ rs, P.sp t = some r
  | [], _, _, t, ht => by cases ht
  | t₀ :: ts, rs, h, t, ht => by
    simp only [spAll] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨r, List.mem_cons_self, hr⟩
    · obtain ⟨r', h1, h2⟩ := CFPlan.spAll_mem P ts rs' hrs' t ht
      exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩

lemma CFPlan.spAll_mem' (P : CFPlan) : ∀ (l : List UE) (rs : List (List ℤ × UE)),
    P.spAll l = some rs → ∀ r ∈ rs, ∃ t ∈ l, P.sp t = some r
  | [], rs, h, r, hr => by simp only [spAll, Option.some.injEq] at h; subst h; cases hr
  | t₀ :: ts, rs, h, r, hr => by
    simp only [spAll] at h
    obtain ⟨r₀, hr₀, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨t₀, List.mem_cons_self, hr₀⟩
    · obtain ⟨t, h1, h2⟩ := CFPlan.spAll_mem' P ts rs' hrs' r hr
      exact ⟨t, List.mem_cons_of_mem _ h1, h2⟩

/-- **A sum whose terms have different constant factors** (`log 2 · x + log x`,
`2 log x/x + 2 log 3/x`): each term `mᵢ fᵢ` rewritten, `D` run on each `fᵢ` in the field of all
the images (the other images put back as `0 · n`, `zsum_spec`); elementary when every `fᵢ` is. -/
def cfLin (D : UE → Option Bool) (P : CFPlan) (e : UE) : Option Bool :=
  if P.ok e then
    match P.spAll (sumTerms e) with
    | some rs =>
      let R := (rs.flatMap fun r ↦ r.2.nodes).reverse
      if 1 < rs.length ∧ rs.all (fun r ↦ D r.2 == some true && zOK r.2 R) then some true
      else none
    | none => none
  else none

/-- **`cfLin` is correct** (it answers only "elementary"). -/
theorem cfLin_ok (D : UE → Option Bool) (hD : UOK D) (P : CFPlan) : UOK (cfLin D P) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cfLin at h
  split_ifs at h with hok
  split at h
  next rs hrs =>
    dsimp only at h
    split_ifs at h with hall
    obtain rfl := (Option.some.inj h).symm
    have hOK := P.ok_spec hok
    obtain ⟨-, hall⟩ := hall
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
    set R := (rs.flatMap fun r ↦ r.2.nodes).reverse with hRdef
    -- every image node is the image of a node of `e`
    have himgR : ∀ m ∈ R, ∀ t' ∈ m.nodes, ∃ t ∈ e.nodes, t ∉ P.ks ∧ P.img t = some t' := by
      intro m hm t' ht'
      rw [hRdef, List.mem_reverse, List.mem_flatMap] at hm
      obtain ⟨r, hr, hmr⟩ := hm
      obtain ⟨t₀, ht₀, hsp⟩ := P.spAll_mem' _ rs hrs r hr
      obtain ⟨t, ht, hn, hi⟩ := CFPlan.nodes_sp t₀ r.1 r.2 hsp t' (nodes_trans ht' r.2 hmr)
      exact ⟨t, sumTerms_nodes e t₀ ht₀ t ht, hn, hi⟩
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    refine hei_sumTerms x ρ e fun t₀ ht₀ ↦ ?_
    obtain ⟨⟨v, f⟩, hr, hsp⟩ := P.spAll_mem _ rs hrs t₀ ht₀
    obtain ⟨hDf, hz⟩ := hall _ hr
    have hRf : Realizes x (P.rho e ρ) (.add f (zsum R)) := by
      refine CFPlan.realizes_img hOK x ρ hR ?_
      intro t' ht'
      rcases List.mem_append.mp ht' with h1 | h1
      · obtain ⟨t, ht, hn, hi⟩ := CFPlan.nodes_sp t₀ v f hsp t' h1
        exact ⟨t, sumTerms_nodes e t₀ ht₀ t ht, hn, hi⟩
      · obtain ⟨m, hm, hm'⟩ := zsum_nodes R t' h1
        exact himgR m hm t' hm'
    have hGf : Gen K' x (P.rho e ρ) (.add f (zsum R)) := by
      refine CFPlan.gen_img hOK x ρ hR hconst hG ?_
      intro s hs hn
      obtain ⟨t₁, ht₁, hs₁⟩ := nodes_sumTerms e s hs
      obtain ⟨r₁, hr₁, hsp₁⟩ := P.spAll_mem _ rs hrs t₁ ht₁
      obtain ⟨t', hi, ht'⟩ :=
        CFPlan.cover_sp (fun k hk ↦ (hOK.ks k hk).1) t₁ r₁.1 r₁.2 hsp₁ s hs₁ hn
      refine ⟨t', hi, List.mem_append_right _ (nodes_zsum R t' ?_ t' ?_)⟩
      · rw [hRdef, List.mem_reverse, List.mem_flatMap]
        exact ⟨r₁, hr₁, ht'⟩
      · exact self_mem_nodesU r₁.2 t' ht'
    have key := zsum_spec f true (fun K'' F'' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      hD f true hDf K'' F'' hC' hc' x' ρ' hx' hR' hG') R hz K' F' hC hconst x (P.rho e ρ) hx
      hRf hGf
    have hf : HasElementaryIntegral (val x (P.rho e ρ) f) := key.mp rfl
    rw [CFPlan.val_sp hOK x ρ hR t₀ (fun s hs ↦ sumTerms_nodes e t₀ ht₀ s hs) v f hsp]
    obtain ⟨-, hm'⟩ := CFPlan.vec_prop hOK x ρ hR v
    exact hf.const_mul _ hm'
  next => cases h

/-! ### The plan (library code, not trusted: `cfRun_ok` holds for every plan) -/

/-- A linear form in the unknown scalings: a constant vector and integer coefficients of the
scalings of exponential nodes. -/
abbrev CFLin := List ℤ × List (UE × ℤ)

def lfAdd (a b : CFLin) : CFLin := (vadd a.1 b.1, a.2 ++ b.2)

def lfNeg (a : CFLin) : CFLin := (vneg a.1, a.2.map fun p ↦ (p.1, -p.2))

/-- The vector of an expression as a linear form, and the constraints of `sp` (pairs of forms
that must agree). -/
def cfCons (ks : List UE) : UE → CFLin × List (CFLin × CFLin)
  | .x => (([], []), [])
  | .cst _ => (([], []), [])
  | .add a b =>
    let ra := cfCons ks a
    let rb := cfCons ks b
    (ra.1, ra.2 ++ rb.2 ++ [(ra.1, rb.1)])
  | .mul a b =>
    let ra := cfCons ks a
    let rb := cfCons ks b
    (lfAdd ra.1 rb.1, ra.2 ++ rb.2)
  | .neg a => cfCons ks a
  | .inv a =>
    let ra := cfCons ks a
    (lfNeg ra.1, ra.2)
  | .root n a =>
    match cfIdx (.root n a) ks with
    | some i => ((unitV i, []), [])
    | none =>
      let ra := cfCons ks a
      (([], []), ra.2 ++ [(ra.1, ([], []))])
  | .exp a =>
    match cfIdx (.exp a) ks with
    | some i => ((unitV i, []), [])
    | none =>
      let ra := cfCons ks a
      (([], [(.exp a, -1)]), ra.2 ++ [(ra.1, ([], []))])
  | .log a =>
    match cfIdx (.log a) ks with
    | some i => ((unitV i, []), [])
    | none => (([], []), (cfCons ks a).2)
  | .atan a =>
    match cfIdx (.atan a) ks with
    | some i => ((unitV i, []), [])
    | none =>
      let ra := cfCons ks a
      (([], []), ra.2 ++ [(ra.1, ([], []))])

/-- A term added to a list of coefficients. -/
def cfAddTerm : List (UE × ℤ) → UE × ℤ → List (UE × ℤ)
  | [], p => [p]
  | q :: qs, p => if q.1 = p.1 then (q.1, q.2 + p.2) :: qs else q :: cfAddTerm qs p

/-- A form with the known scalings substituted. -/
def lfEval (σ : List (UE × List ℤ)) (a : CFLin) : CFLin :=
  a.2.foldl (fun acc p ↦
    match σ.lookup p.1 with
    | some s => (vadd acc.1 (s.map (p.2 * ·)), acc.2)
    | none => (acc.1, cfAddTerm acc.2 p)) (a.1, [])

/-- A constraint with one unknown scaling of coefficient `±1`: its value. -/
def cfStep (σ : List (UE × List ℤ)) (c : CFLin × CFLin) : Option (UE × List ℤ) :=
  let r := lfEval σ (lfAdd c.1 (lfNeg c.2))
  match r.2.filter (fun p ↦ p.2 ≠ 0) with
  | [(t, 1)] => some (t, vneg r.1)
  | [(t, -1)] => some (t, r.1)
  | _ => none

def cfSolve (cs : List (CFLin × CFLin)) : ℕ → List (UE × List ℤ) → List (UE × List ℤ)
  | 0, σ => σ
  | n + 1, σ =>
    match cs.findSome? (cfStep σ) with
    | some p => cfSolve cs n (σ ++ [p])
    | none => σ

/-- **The plan**: the constant nodes of `e`, and the scalings solved from the constraints. -/
def cfPlan (e : UE) : CFPlan :=
  let ks := (e.nodes.filter cfCN).eraseDups
  let cs := (cfCons ks e).2
  ⟨ks, cfSolve cs (cs.length + 1) []⟩

/-- `e` has a constant node. -/
def cfHas (e : UE) : Bool := e.nodes.any cfCN

/-- **The deciders run on the rewritten expression**: `chainU` (`uDecideX`, `uDecide0`,
`hexpDecide`, `epDecide`, `ldDecide`, `exDecide`), `uDecideE0`, `uDecideMob`, `uDecideRtX`,
`uDecideTw`. -/
def cfChain (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((((chainU search cert e).orElse fun _ ↦ uDecideE0 (search (expSubE e)) e).orElse fun _ ↦
    uDecideMob search cert e).orElse fun _ ↦ uDecideRtX search cert e).orElse fun _ ↦
    uDecideTw e

lemma cfChain_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (cfChain search cert) := by
  have h2 : UOK (fun e ↦ uDecideE0 (search (expSubE e)) e) :=
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideE0_spec _ e ans h hC hc x ρ hx hR hG
  have h3 : UOK (uDecideMob search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideMob_spec search cert e ans h hC hc x ρ hx hR hG
  have h4 : UOK (uDecideRtX search cert) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideRtX_spec search cert e ans h hC hc x ρ hx hR hG
  have h5 : UOK uDecideTw := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideTw_spec e ans h hC hc x ρ hx hR hG
  exact ((((chainU_ok search cert).orElse h2).orElse h3).orElse h4).orElse h5

/-- **The decision with constant factors**: the plan of `cfPlan`, then `cfChain`. -/
def cfDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  if cfHas e then cfRun (cfChain search cert) (cfPlan e) e else none

/-- **The sums with different constant factors**: `cfLin` with the plan of `cfPlan`. -/
def cfDecideL (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  if cfHas e then cfLin (cfChain search cert) (cfPlan e) e else none

/-- **`cfDecideL` is correct** (it answers only "elementary"). -/
theorem cfDecideL_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (cfDecideL search cert) := by
  intro e ans h
  unfold cfDecideL at h
  split_ifs at h
  exact cfLin_ok _ (cfChain_ok search cert) (cfPlan e) e ans h

/-- **`cfDecide` is correct**: every answer is the decision, in every differential field
generated over its constants by `x` and values of the nodes realizing them (`Realizes`). -/
theorem cfDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (cfDecide search cert) := by
  intro e ans h
  unfold cfDecide at h
  split_ifs at h
  exact cfRun_ok _ (cfChain_ok search cert) (cfPlan e) e ans h

/-- The rewritten expression (for printing). -/
def cfNorm (e : UE) : Option UE := ((cfPlan e).sp e).map Prod.snd

end Uni
