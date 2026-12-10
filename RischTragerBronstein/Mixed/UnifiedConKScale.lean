import RischTragerBronstein.Mixed.UnifiedConK

/-!
# A binomial radicand with algebraic coefficients: rescaling `x`

`yᵏ = c xⁿ + b` with `c`, `b` nonzero constants built from nonzero rationals and roots of
nonzero rationals (`√2`, `∛2`, `√−1`): with `λⁿ = b/c`, `μᵏ = b` (constants adjoined in a finite,
hence algebraic, extension: `SplittingField`), `x = λ u`, `y = μ y'` give `y'ᵏ = uⁿ + 1`, a curve
over `ℚ`. An expression `e` that is *weighted homogeneous* (`akzT`: every sum has terms of the
same weight `λⁱ μʲ` without algebraic factors) becomes `κ e'(u, y')`, `κ` a nonzero constant, `e'`
with rational coefficients; with the derivation `λ d/dx` (`u′ = 1`):

  `∫ e dx` elementary ⟺ `∫ λ e` elementary for `λ d/dx` ⟺ `∫ e'(u, y')` elementary,

and `e'` is decided by any decider `D` correct in the shape of `uDecideS_spec` (`UOK D`).
`√(x³ + √2)`, `1/√(x⁴ + √2)`, `(x² + √2)^{1/3}`: not elementary; `x²/√(x³ + √2)`: elementary.

* `akzDecide D`, **`akzDecide_ok`**: `UOK D → UOK (akzDecide D)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE ConK

/-! ### The reading -/

/-- A nonzero rational (`−1` is `neg (cst 1)` for the parser). -/
def akzQ : UE → Bool
  | .cst q => decide (q ≠ 0)
  | .neg a => akzQ a
  | .x => false
  | .add _ _ => false
  | .mul _ _ => false
  | .inv _ => false
  | .root _ _ => false
  | .exp _ => false
  | .log _ => false
  | .atan _ => false

/-- (a117) `e = c₀ + c₁ √q`, `e` built from rationals and `√q` by `+`, `·`, `−`, `⁻¹` (an inverse
only of a nonzero norm `c₀² − q c₁²`). -/
def akzEv (q : ℚ) : UE → Option (ℚ × ℚ)
  | .cst r => some (r, 0)
  | .root n a => if n = 2 ∧ a = .cst q then some (0, 1) else none
  | .add a b => (akzEv q a).bind fun u ↦ (akzEv q b).map fun v ↦ (u.1 + v.1, u.2 + v.2)
  | .neg a => (akzEv q a).map fun u ↦ (-u.1, -u.2)
  | .mul a b => (akzEv q a).bind fun u ↦ (akzEv q b).map fun v ↦
      (u.1 * v.1 + q * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  | .inv a => (akzEv q a).bind fun u ↦
      if u.1 * u.1 - q * u.2 * u.2 = 0 then none
      else some (u.1 / (u.1 * u.1 - q * u.2 * u.2), -u.2 / (u.1 * u.1 - q * u.2 * u.2))
  | .x => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The radicand `q` of the first node `√q` (untrusted). -/
def akzSumQ (e : UE) : Option ℚ :=
  match e.nodes.head? with
  | some (.root 2 (.cst q)) => some q
  | _ => none

/-- (a117) **A sum that is a nonzero constant** (`(1 + √5)/2`): `c₀ + c₁ √q` with the norm
`c₀² − q c₁²` nonzero, so the value is nonzero whatever `√q` is (the norm test). -/
def akzSum (e : UE) : Bool :=
  match akzSumQ e with
  | some q => decide (q ≠ 0) && decide (UE.root 2 (.cst q) ∈ e.nodes) &&
      match akzEv q e with
      | some c => decide (c.1 * c.1 - q * c.2 * c.2 ≠ 0)
      | none => false
  | none => false

/-- Nonzero constants: nonzero rationals, roots of nonzero rationals, `·`, `⁻¹`, `−`, and (a117)
sums `c₀ + c₁ √q` of nonzero norm (`akzSum`). -/
def akzC : UE → Bool
  | .cst q => decide (q ≠ 0)
  | .root n a => decide (0 < n) && akzQ a
  | .mul a b => akzC a && akzC b
  | .inv a => akzC a
  | .neg a => akzC a
  | .x => false
  | .add a b => akzSum (.add a b)
  | .exp _ => false
  | .log _ => false
  | .atan _ => false

/-- `c xⁿ`, `c` a nonzero constant. -/
def akzMono : UE → Option (UE × ℕ)
  | .x => some (.cst 1, 1)
  | .mul a b => (akzMono a).bind fun p ↦ (akzMono b).map fun q ↦ (.mul p.1 q.1, p.2 + q.2)
  | .neg a => (akzMono a).map fun p ↦ (.neg p.1, p.2)
  | .cst q => if akzC (.cst q) then some (.cst q, 0) else none
  | .root n a => if akzC (.root n a) then some (.root n a, 0) else none
  | .inv a => if akzC (.inv a) then some (.inv a, 0) else none
  | .add a b => if akzC (.add a b) then some (.add a b, 0) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- `c xⁿ + b`, `n > 0`, `c`, `b` nonzero constants. -/
def akzBin0 : UE → Option (UE × ℕ × UE)
  | .add p q =>
    ((akzMono p).bind fun cn ↦
      if akzC q && decide (0 < cn.2) then some (cn.1, cn.2, q) else none).orElse fun _ ↦
    (akzMono q).bind fun cn ↦
      if akzC p && decide (0 < cn.2) then some (cn.1, cn.2, p) else none
  | _ => none

/-- `c xⁿ + b`, also (a117) `(c xⁿ + b₁) + b₂` read as `c xⁿ + (b₁ + b₂)` (`x⁴ + 1 + √2`). -/
def akzBin (A : UE) : Option (UE × ℕ × UE) :=
  (akzBin0 A).orElse fun _ ↦
    match A with
    | .add (.add p₁ p₂) q => akzBin0 (.add p₁ (.add p₂ q))
    | _ => none

/-- `xⁿ`. -/
def akzXpow : ℕ → UE
  | 0 => .cst 1
  | n + 1 => .mul (akzXpow n) .x

/-- `xⁿ + 1`. -/
def akzXn1 (n : ℕ) : UE := .add (akzXpow n) (.cst 1)

/-- Products of the constant factors, `1` kept out. -/
def akzKmul (a b : UE) : UE := if a = .cst 1 then b else if b = .cst 1 then a else .mul a b

/-- Inverse of a constant factor. -/
def akzKinv (a : UE) : UE := if a = .cst 1 then .cst 1 else .inv a

/-- **The weighted reading**: `m = K λⁱ μʲ m'(u, y')`, `K` a nonzero constant expression,
`m'` with rational coefficients in `x` (for `u`) and `root k (xⁿ + 1)` (for `y'`). -/
def akzT (y : UE) (k n : ℕ) : UE → Option (UE × ℤ × ℤ × UE)
  | .x => some (.x, 1, 0, .cst 1)
  | .cst q => some (.cst q, 0, 0, .cst 1)
  | .add a b =>
    (akzT y k n a).bind fun ra ↦ (akzT y k n b).bind fun rb ↦
      if ra.2.1 = rb.2.1 ∧ ra.2.2.1 = rb.2.2.1 ∧ ra.2.2.2 = .cst 1 ∧ rb.2.2.2 = .cst 1 then
        some (.add ra.1 rb.1, ra.2.1, ra.2.2.1, .cst 1)
      else none
  | .mul a b =>
    (akzT y k n a).bind fun ra ↦ (akzT y k n b).map fun rb ↦
      (.mul ra.1 rb.1, ra.2.1 + rb.2.1, ra.2.2.1 + rb.2.2.1, akzKmul ra.2.2.2 rb.2.2.2)
  | .neg a => (akzT y k n a).map fun ra ↦ (.neg ra.1, ra.2.1, ra.2.2.1, ra.2.2.2)
  | .inv a => (akzT y k n a).map fun ra ↦ (.inv ra.1, -ra.2.1, -ra.2.2.1, akzKinv ra.2.2.2)
  | .root m a =>
    if UE.root m a = y then some (.root k (akzXn1 n), 0, 1, .cst 1)
    else if akzC (.root m a) then some (.cst 1, 0, 0, .root m a) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- **The decision after rescaling** by `D`: one non-constant radical `root k (c xⁿ + b)`, the
expression weighted homogeneous. -/
def akzDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  match akcRads e with
  | [] => none
  | y :: _ =>
    match y with
    | .root k A =>
      if 0 < k then
        match akzBin A with
        | some (_, n, _) =>
          match akzT y k n e with
          | some (e', _, _, _) => D e'
          | none => none
        | none => none
      else none
    | _ => none

/-! ### Values -/

section Val

variable {F : Type*} [Field F]

lemma akzQ_spec : ∀ a : UE, akzQ a = true →
    a.nodes = [] ∧ akcC a = true ∧ ∀ (x : F) (ρ : UE → F) [CharZero F], UE.val x ρ a ≠ 0
  | .cst q, h => ⟨rfl, rfl, fun x ρ _ ↦ by simpa [akzQ, UE.val] using h⟩
  | .neg a, h => by
    obtain ⟨h1, h2, h3⟩ := akzQ_spec a h
    exact ⟨h1, h2, fun x ρ _ ↦ by simpa [UE.val] using h3 x ρ⟩
  | .x, h | .add _ _, h | .mul _ _, h | .inv _, h | .root _ _, h | .exp _, h
  | .log _, h | .atan _, h => by simp [akzQ] at h

lemma akzSum_spec {e : UE} (h : akzSum e = true) : ∃ q c, q ≠ 0 ∧ UE.root 2 (.cst q) ∈ e.nodes ∧
    akzEv q e = some c ∧ c.1 * c.1 - q * c.2 * c.2 ≠ 0 := by
  unfold akzSum at h
  split at h
  · rename_i q _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, hm⟩, h⟩ := h
    split at h
    · rename_i c hc
      exact ⟨q, c, hq, hm, hc, by simpa using h⟩
    · cases h
  · cases h

lemma akzEv_val [CharZero F] (x : F) (ρ : UE → F) (q : ℚ)
    (hκ : ρ (.root 2 (.cst q)) ^ 2 = (q : F)) :
    ∀ (e : UE) (c : ℚ × ℚ), akzEv q e = some c →
      UE.val x ρ e = (c.1 : F) + (c.2 : F) * ρ (.root 2 (.cst q))
  | .cst r, c, h => by
    simp only [akzEv, Option.some.injEq] at h; subst h; simp [UE.val]
  | .root n a, c, h => by
    simp only [akzEv] at h
    split_ifs at h with h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [Option.some.injEq] at h; subst h; simp [UE.val]
  | .add a b, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    simp only [UE.val, akzEv_val x ρ q hκ a u hu, akzEv_val x ρ q hκ b v hv]
    push_cast; ring
  | .neg a, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    simp only [UE.val, akzEv_val x ρ q hκ a u hu]
    push_cast; ring
  | .mul a b, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    simp only [UE.val, akzEv_val x ρ q hκ a u hu, akzEv_val x ρ q hκ b v hv]
    push_cast
    linear_combination ((u.2 : F) * v.2) * hκ
  | .inv a, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hn
    simp only [Option.some.injEq] at h
    subst h
    simp only [UE.val, akzEv_val x ρ q hκ a u hu]
    have hn' : ((u.1 * u.1 - q * u.2 * u.2 : ℚ) : F) ≠ 0 := by exact_mod_cast hn
    have hprod : ((u.1 : F) + u.2 * ρ (.root 2 (.cst q))) *
        ((u.1 : F) - u.2 * ρ (.root 2 (.cst q))) = ((u.1 * u.1 - q * u.2 * u.2 : ℚ) : F) := by
      push_cast; linear_combination (-(u.2 : F) * u.2) * hκ
    have hne : (u.1 : F) + u.2 * ρ (.root 2 (.cst q)) ≠ 0 := fun h0 ↦ hn' (by
      rw [← hprod, h0, zero_mul])
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    push_cast at hprod hn' ⊢
    have key : ∀ (A B K n : F), n ≠ 0 → (A + B * K) * (A - B * K) = n →
        (A / n + -B / n * K) * (A + B * K) = 1 := by
      intro A B K n hn h
      have : (A / n + -B / n * K) * (A + B * K) = ((A + B * K) * (A - B * K)) / n := by ring
      rw [this, h, div_self hn]
    exact key _ _ _ _ hn' hprod
  | .x, c, h | .exp _, c, h | .log _, c, h | .atan _, c, h => by simp [akzEv] at h

lemma akzEv_akcC (q : ℚ) : ∀ (e : UE) (c : ℚ × ℚ), akzEv q e = some c → akcC e = true
  | .cst r, c, h => rfl
  | .root n a, c, h => by
    simp only [akzEv] at h
    split_ifs at h with h1
    obtain ⟨rfl, rfl⟩ := h1
    simp [akcC]
  | .add a b, c, h | .mul a b, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp h
    simp [akcC, akzEv_akcC q a u hu, akzEv_akcC q b v hv]
  | .neg a, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp h
    simp [akcC, akzEv_akcC q a u hu]
  | .inv a, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, -⟩ := Option.bind_eq_some_iff.mp h
    simp [akcC, akzEv_akcC q a u hu]
  | .x, c, h | .exp _, c, h | .log _, c, h | .atan _, c, h => by simp [akzEv] at h

lemma akzEv_nodes (q : ℚ) : ∀ (e : UE) (c : ℚ × ℚ), akzEv q e = some c →
    ∀ nd ∈ e.nodes, nd = .root 2 (.cst q)
  | .cst r, c, h => by simp [UE.nodes]
  | .root n a, c, h => by
    simp only [akzEv] at h
    split_ifs at h with h1
    obtain ⟨rfl, rfl⟩ := h1
    simp [UE.nodes]
  | .add a b, c, h | .mul a b, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp h
    intro nd hnd
    rcases List.mem_append.mp hnd with hnd | hnd
    exacts [akzEv_nodes q a u hu nd hnd, akzEv_nodes q b v hv nd hnd]
  | .neg a, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp h
    exact akzEv_nodes q a u hu
  | .inv a, c, h => by
    simp only [akzEv] at h
    obtain ⟨u, hu, -⟩ := Option.bind_eq_some_iff.mp h
    exact akzEv_nodes q a u hu
  | .x, c, h | .exp _, c, h | .log _, c, h | .atan _, c, h => by simp [akzEv] at h

/-- Nonzero constants are nonzero; their nodes are roots of nonzero rationals. -/
lemma akzC_ne [CharZero F] (x : F) (ρ : UE → F) (e : UE) (hroot : ∀ n a, UE.root n a ∈ e.nodes →
    ρ (.root n a) ^ n = UE.val x ρ a) :
    ∀ m : UE, (∀ nd ∈ m.nodes, nd ∈ e.nodes) → akzC m = true → UE.val x ρ m ≠ 0
  | .cst q, _, h => by simpa [akzC, UE.val] using h
  | .root n a, hm, h => by
    simp only [akzC, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, -, hq⟩ := akzQ_spec (F := F) a h.2
    have h1 := hroot n a (hm _ (by simp [UE.nodes]))
    intro h0
    simp only [UE.val] at h0
    rw [h0, zero_pow h.1.ne'] at h1
    exact hq x ρ h1.symm
  | .mul a b, hm, h => by
    simp only [akzC, Bool.and_eq_true] at h
    exact mul_ne_zero (akzC_ne x ρ e hroot a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1)
      (akzC_ne x ρ e hroot b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2)
  | .inv a, hm, h => inv_ne_zero (akzC_ne x ρ e hroot a hm h)
  | .neg a, hm, h => neg_ne_zero.mpr (akzC_ne x ρ e hroot a hm h)
  | .add a b, hm, h => by
    obtain ⟨q, c, -, hmem, hc, hn⟩ := akzSum_spec (e := .add a b) h
    have hκ : ρ (.root 2 (.cst q)) ^ 2 = (q : F) := by
      simpa [UE.val] using hroot 2 (.cst q) (hm _ hmem)
    rw [akzEv_val x ρ q hκ _ c hc]
    intro h0
    have hn' : ((c.1 * c.1 - q * c.2 * c.2 : ℚ) : F) ≠ 0 := by exact_mod_cast hn
    apply hn'
    have : ((c.1 : F) + c.2 * ρ (.root 2 (.cst q))) * ((c.1 : F) - c.2 * ρ (.root 2 (.cst q))) =
        0 := by rw [h0, zero_mul]
    push_cast
    linear_combination this + ((c.2 : F) * c.2) * hκ
  | .x, _, h | .exp _, _, h | .log _, _, h | .atan _, _, h => by
    simp [akzC] at h

lemma akzC_akcC : ∀ m : UE, akzC m = true → akcC m = true
  | .cst _, _ => rfl
  | .root n a, h => by
    simp only [akzC, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ha, -⟩ := akzQ_spec (F := ℚ) a h.2
    simp [akcC, h.1, ha]
  | .mul a b, h => by
    simp only [akzC, Bool.and_eq_true] at h
    simp [akcC, akzC_akcC a h.1, akzC_akcC b h.2]
  | .inv a, h => by simpa [akcC] using akzC_akcC a h
  | .neg a, h => by simpa [akcC] using akzC_akcC a h
  | .add a b, h => by
    obtain ⟨q, c, -, -, hc, -⟩ := akzSum_spec (e := .add a b) h
    exact akzEv_akcC q _ c hc
  | .x, h | .exp _, h | .log _, h | .atan _, h => by simp [akzC] at h

/-- The nodes of a nonzero constant are nonzero constants. -/
lemma akzC_nodes : ∀ m : UE, akzC m = true → ∀ nd ∈ m.nodes, akzC nd = true
  | .cst _, _, nd, h => by simp [UE.nodes] at h
  | .root n a, h, nd, hnd => by
    simp only [akzC, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, -, -⟩ := akzQ_spec (F := ℚ) a h.2
    simp only [UE.nodes, ha, List.nil_append, List.mem_singleton] at hnd
    rw [hnd]
    simp only [akzC, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2⟩
  | .mul a b, h, nd, hnd => by
    simp only [akzC, Bool.and_eq_true] at h
    rcases List.mem_append.mp hnd with hnd | hnd
    exacts [akzC_nodes a h.1 nd hnd, akzC_nodes b h.2 nd hnd]
  | .inv a, h, nd, hnd => akzC_nodes a h nd hnd
  | .neg a, h, nd, hnd => akzC_nodes a h nd hnd
  | .add a b, h, nd, hnd => by
    obtain ⟨q, c, hq, -, hc, -⟩ := akzSum_spec (e := .add a b) h
    rw [akzEv_nodes q _ c hc nd hnd]
    simp [akzC, akzQ, hq]
  | .x, h, _, _ | .exp _, h, _, _ | .log _, h, _, _ | .atan _, h, _, _ => by
    simp [akzC] at h

lemma akzMono_spec (x : F) (ρ : UE → F) : ∀ (m c : UE) (n : ℕ), akzMono m = some (c, n) →
    akzC c = true ∧ UE.val x ρ m = UE.val x ρ c * x ^ n ∧ (∀ nd ∈ c.nodes, nd ∈ m.nodes) ∧
      ∀ nd ∈ m.nodes, akzC nd = true
  | .x, c, n, h => by
    simp only [akzMono, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [akzC], by simp [UE.val], by simp [UE.nodes], by simp [UE.nodes]⟩
  | .mul a b, c, n, h => by
    simp only [akzMono] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := akzMono_spec x ρ a p.1 p.2 hp
    obtain ⟨h1', h2', h3', h4'⟩ := akzMono_spec x ρ b q.1 q.2 hq
    refine ⟨by simp [akzC, h1, h1'], by simp only [UE.val, h2, h2']; ring, fun nd hnd ↦ ?_,
      fun nd hnd ↦ ?_⟩
    · rcases List.mem_append.mp hnd with hnd | hnd
      · exact List.mem_append_left _ (h3 nd hnd)
      · exact List.mem_append_right _ (h3' nd hnd)
    · rcases List.mem_append.mp hnd with hnd | hnd
      exacts [h4 nd hnd, h4' nd hnd]
  | .neg a, c, n, h => by
    simp only [akzMono] at h
    obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := akzMono_spec x ρ a p.1 p.2 hp
    exact ⟨by simpa [akzC] using h1, by simp only [UE.val, h2]; ring, h3, h4⟩
  | .cst q, c, n, h => by
    simp only [akzMono] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, by simp, fun _ h ↦ h, fun nd h ↦ by simp [UE.nodes] at h⟩
  | .root k a, c, n, h => by
    simp only [akzMono] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, by simp, fun _ h ↦ h, akzC_nodes _ hc⟩
  | .inv a, c, n, h => by
    simp only [akzMono] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, by simp, fun _ h ↦ h, akzC_nodes _ hc⟩
  | .add a b, c, n, h => by
    simp only [akzMono] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, by simp, fun _ h ↦ h, akzC_nodes _ hc⟩
  | .exp _, _, _, h | .log _, _, _, h | .atan _, _, _, h => by
    simp [akzMono] at h

lemma akzBin0_spec (x : F) (ρ : UE → F) (A c b : UE) (n : ℕ) (h : akzBin0 A = some (c, n, b)) :
    akzC c = true ∧ akzC b = true ∧ 0 < n ∧
      UE.val x ρ A = UE.val x ρ c * x ^ n + UE.val x ρ b ∧
      (∀ nd ∈ c.nodes, nd ∈ A.nodes) ∧ (∀ nd ∈ b.nodes, nd ∈ A.nodes) ∧
      ∀ nd ∈ A.nodes, akzC nd = true := by
  cases A with
  | add p q =>
    simp only [akzBin0] at h
    rcases h1 : (akzMono p).bind (fun cn ↦
        if akzC q && decide (0 < cn.2) then some (cn.1, cn.2, q) else none) with _ | r
    · rw [h1] at h
      simp only [Option.orElse] at h
      obtain ⟨cn, hcn, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨m1, m2, m3, m4⟩ := akzMono_spec x ρ q cn.1 cn.2 hcn
      refine ⟨m1, hok.1, hok.2, by simp only [UE.val, m2]; ring, fun nd hnd ↦
        List.mem_append_right _ (m3 nd hnd), fun nd hnd ↦ List.mem_append_left _ hnd,
        fun nd hnd ↦ ?_⟩
      rcases List.mem_append.mp hnd with hnd | hnd
      exacts [akzC_nodes _ hok.1 nd hnd, m4 nd hnd]
    · rw [h1] at h
      simp only [Option.orElse, Option.some.injEq] at h
      subst h
      obtain ⟨cn, hcn, h⟩ := Option.bind_eq_some_iff.mp h1
      split_ifs at h with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨m1, m2, m3, m4⟩ := akzMono_spec x ρ p cn.1 cn.2 hcn
      refine ⟨m1, hok.1, hok.2, by simp only [UE.val, m2], fun nd hnd ↦
        List.mem_append_left _ (m3 nd hnd), fun nd hnd ↦ List.mem_append_right _ hnd,
        fun nd hnd ↦ ?_⟩
      rcases List.mem_append.mp hnd with hnd | hnd
      exacts [m4 nd hnd, akzC_nodes _ hok.1 nd hnd]
  | _ => simp [akzBin0] at h

lemma akzBin_spec (x : F) (ρ : UE → F) (A c b : UE) (n : ℕ) (h : akzBin A = some (c, n, b)) :
    akzC c = true ∧ akzC b = true ∧ 0 < n ∧
      UE.val x ρ A = UE.val x ρ c * x ^ n + UE.val x ρ b ∧
      (∀ nd ∈ c.nodes, nd ∈ A.nodes) ∧ (∀ nd ∈ b.nodes, nd ∈ A.nodes) ∧
      ∀ nd ∈ A.nodes, akzC nd = true := by
  unfold akzBin at h
  rcases h0 : akzBin0 A with _ | r
  · rw [h0] at h
    simp only [Option.orElse] at h
    split at h
    · rename_i p₁ p₂ q
      have hn : (UE.add (.add p₁ p₂) q).nodes = (UE.add p₁ (.add p₂ q)).nodes := by
        simp [UE.nodes, List.append_assoc]
      have hv : UE.val x ρ (.add (.add p₁ p₂) q) = UE.val x ρ (.add p₁ (.add p₂ q)) := by
        simp only [UE.val]; ring
      rw [hn, hv]
      exact akzBin0_spec x ρ _ c b n h
    · cases h
  · rw [h0] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    exact akzBin0_spec x ρ A c b n h0

lemma akzXpow_val (u : F) (ρ : UE → F) : ∀ n : ℕ, UE.val u ρ (akzXpow n) = u ^ n
  | 0 => by simp [akzXpow, UE.val]
  | n + 1 => by simp only [akzXpow, UE.val, akzXpow_val u ρ n, pow_succ]

lemma akzXpow_nodes : ∀ n : ℕ, (akzXpow n).nodes = []
  | 0 => rfl
  | n + 1 => by simp [akzXpow, UE.nodes, akzXpow_nodes n]

lemma akzXn1_nodes (n : ℕ) : (akzXn1 n).nodes = [] := by simp [akzXn1, UE.nodes, akzXpow_nodes]

lemma akzKmul_val (x : F) (ρ : UE → F) (a b : UE) :
    UE.val x ρ (akzKmul a b) = UE.val x ρ a * UE.val x ρ b := by
  unfold akzKmul
  split_ifs with h1 h2
  · subst h1; simp [UE.val]
  · subst h2; simp [UE.val]
  · rfl

lemma akzKinv_val (x : F) (ρ : UE → F) (a : UE) : UE.val x ρ (akzKinv a) = (UE.val x ρ a)⁻¹ := by
  unfold akzKinv
  split_ifs with h1
  · subst h1; simp [UE.val]
  · rfl

lemma akzKmul_akzC {a b : UE} (ha : akzC a = true) (hb : akzC b = true) : akzC (akzKmul a b) = true := by
  unfold akzKmul
  split_ifs
  · exact hb
  · exact ha
  · simp [akzC, ha, hb]

lemma akzKinv_akzC {a : UE} (ha : akzC a = true) : akzC (akzKinv a) = true := by
  unfold akzKinv
  split_ifs
  · simp [akzC]
  · simpa [akzC] using ha

lemma akzKmul_nodes (a b : UE) : ∀ nd ∈ (akzKmul a b).nodes, nd ∈ a.nodes ∨ nd ∈ b.nodes := by
  intro nd hnd
  unfold akzKmul at hnd
  split_ifs at hnd
  · exact Or.inr hnd
  · exact Or.inl hnd
  · exact List.mem_append.mp hnd

lemma akzKinv_nodes (a : UE) : ∀ nd ∈ (akzKinv a).nodes, nd ∈ a.nodes := by
  intro nd hnd
  unfold akzKinv at hnd
  split_ifs at hnd
  · simp [UE.nodes] at hnd
  · exact hnd

/-- **The value of the reading.** -/
lemma akzT_val (y : UE) (k n : ℕ) (x u l μ y' : F) (ρ ρ' : UE → F) (hl : l ≠ 0) (hμ : μ ≠ 0)
    (hxu : x = l * u) (hy : ρ y = μ * y') (hρ' : ρ' (.root k (akzXn1 n)) = y') :
    ∀ (m m' : UE) (i j : ℤ) (km : UE), akzT y k n m = some (m', i, j, km) →
      akzC km = true ∧
        UE.val x ρ m = UE.val x ρ km * l ^ i * μ ^ j * UE.val u ρ' m'
  | .x, m', i, j, km, h => by
    simp only [akzT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨by simp [akzC], ?_⟩
    simp only [UE.val, hxu]; simp
  | .cst q, m', i, j, km, h => by
    simp only [akzT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by simp [akzC], by simp [UE.val]⟩
  | .add a b, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hok
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := hok
    have ea := (akzT_val y k n x u l μ y' ρ ρ' hl hμ hxu hy hρ' a ra.1 ra.2.1 ra.2.2.1 ra.2.2.2
      (by rw [hra])).2
    have eb := (akzT_val y k n x u l μ y' ρ ρ' hl hμ hxu hy hρ' b rb.1 rb.2.1 rb.2.2.1 rb.2.2.2
      (by rw [hrb])).2
    refine ⟨by simp [akzC], ?_⟩
    rw [h3] at ea
    rw [h4, ← h1, ← h2] at eb
    simp only [UE.val] at ea eb ⊢
    rw [ea, eb]
    push_cast; ring
  | .mul a b, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨ca, ea⟩ := akzT_val y k n x u l μ y' ρ ρ' hl hμ hxu hy hρ' a ra.1 ra.2.1 ra.2.2.1
      ra.2.2.2 (by rw [hra])
    obtain ⟨cb, eb⟩ := akzT_val y k n x u l μ y' ρ ρ' hl hμ hxu hy hρ' b rb.1 rb.2.1 rb.2.2.1
      rb.2.2.2 (by rw [hrb])
    refine ⟨akzKmul_akzC ca cb, ?_⟩
    simp only [UE.val, akzKmul_val, zpow_add₀ hl, zpow_add₀ hμ] at ea eb ⊢
    rw [ea, eb]
    ring
  | .neg a, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨ca, ea⟩ := akzT_val y k n x u l μ y' ρ ρ' hl hμ hxu hy hρ' a ra.1 ra.2.1 ra.2.2.1
      ra.2.2.2 (by rw [hra])
    refine ⟨ca, ?_⟩
    simp only [UE.val] at ea ⊢
    rw [ea]; ring
  | .inv a, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨ca, ea⟩ := akzT_val y k n x u l μ y' ρ ρ' hl hμ hxu hy hρ' a ra.1 ra.2.1 ra.2.2.1
      ra.2.2.2 (by rw [hra])
    refine ⟨akzKinv_akzC ca, ?_⟩
    simp only [UE.val, akzKinv_val, zpow_neg] at ea ⊢
    rw [ea]
    simp only [mul_inv]
  | .root m a, m', i, j, km, h => by
    simp only [akzT] at h
    split_ifs at h with hy1 hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨by simp [akzC], ?_⟩
      show ρ (.root m a) = _
      rw [hy1, hy]
      simp [UE.val, hρ']
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hc, by simp [UE.val]⟩
  | .exp _, _, _, _, _, h | .log _, _, _, _, _, h | .atan _, _, _, _, _, h => by
    simp [akzT] at h

/-- The nodes of the reading. -/
lemma akzT_nodes (y : UE) (k n : ℕ) : ∀ (m m' : UE) (i j : ℤ) (km : UE),
    akzT y k n m = some (m', i, j, km) →
      (∀ nd ∈ m'.nodes, nd = .root k (akzXn1 n)) ∧ (y ∈ m.nodes → UE.root k (akzXn1 n) ∈ m'.nodes) ∧
      (∀ nd ∈ m.nodes, akzC nd = true ∨ nd ∈ y.nodes) ∧ (∀ nd ∈ km.nodes, nd ∈ m.nodes)
  | .x, m', i, j, km, h => by
    simp only [akzT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [UE.nodes]
  | .cst q, m', i, j, km, h => by
    simp only [akzT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [UE.nodes]
  | .add a b, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hok
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3, -⟩ := akzT_nodes y k n a ra.1 ra.2.1 ra.2.2.1 ra.2.2.2 (by rw [hra])
    obtain ⟨b1, b2, b3, -⟩ := akzT_nodes y k n b rb.1 rb.2.1 rb.2.2.1 rb.2.2.2 (by rw [hrb])
    refine ⟨fun nd hnd ↦ ?_, fun hy ↦ ?_, fun nd hnd ↦ ?_, by simp [UE.nodes]⟩
    · rcases List.mem_append.mp hnd with hnd | hnd
      exacts [a1 nd hnd, b1 nd hnd]
    · rcases List.mem_append.mp hy with hy | hy
      exacts [List.mem_append_left _ (a2 hy), List.mem_append_right _ (b2 hy)]
    · rcases List.mem_append.mp hnd with hnd | hnd
      exacts [a3 nd hnd, b3 nd hnd]
  | .mul a b, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := akzT_nodes y k n a ra.1 ra.2.1 ra.2.2.1 ra.2.2.2 (by rw [hra])
    obtain ⟨b1, b2, b3, b4⟩ := akzT_nodes y k n b rb.1 rb.2.1 rb.2.2.1 rb.2.2.2 (by rw [hrb])
    refine ⟨fun nd hnd ↦ ?_, fun hy ↦ ?_, fun nd hnd ↦ ?_, fun nd hnd ↦ ?_⟩
    · rcases List.mem_append.mp hnd with hnd | hnd
      exacts [a1 nd hnd, b1 nd hnd]
    · rcases List.mem_append.mp hy with hy | hy
      exacts [List.mem_append_left _ (a2 hy), List.mem_append_right _ (b2 hy)]
    · rcases List.mem_append.mp hnd with hnd | hnd
      exacts [a3 nd hnd, b3 nd hnd]
    · rcases akzKmul_nodes _ _ nd hnd with hnd | hnd
      exacts [List.mem_append_left _ (a4 nd hnd), List.mem_append_right _ (b4 nd hnd)]
  | .neg a, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact akzT_nodes y k n a ra.1 ra.2.1 ra.2.2.1 ra.2.2.2 (by rw [hra])
  | .inv a, m', i, j, km, h => by
    simp only [akzT] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := akzT_nodes y k n a ra.1 ra.2.1 ra.2.2.1 ra.2.2.2 (by rw [hra])
    exact ⟨a1, a2, a3, fun nd hnd ↦ a4 nd (akzKinv_nodes _ nd hnd)⟩
  | .root m a, m', i, j, km, h => by
    simp only [akzT] at h
    split_ifs at h with hy1 hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨fun nd hnd ↦ ?_, fun _ ↦ by simp [UE.nodes], fun nd hnd ↦ Or.inr (by rwa [← hy1]),
        by simp [UE.nodes]⟩
      simpa [UE.nodes, akzXn1_nodes] using hnd
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨by simp [UE.nodes], fun hy ↦ ?_, fun nd hnd ↦ Or.inl (akzC_nodes _ hc nd hnd),
        fun _ h ↦ h⟩
      exact absurd (akzC_nodes _ hc y hy) (by
        intro hyc
        apply hy1
        have := akzC_nodes _ hc
        simp only [UE.nodes, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · simp only [akzC, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨ha, -, -⟩ := akzQ_spec (F := ℚ) a hc.2
          simp [ha] at hy
        · exact hy.symm)
  | .exp _, _, _, _, _, h | .log _, _, _, _, _, h | .atan _, _, _, _, _, h => by
    simp [akzT] at h

/-- A ring hom commutes with values. -/
lemma akzValMap {F' : Type*} [Field F'] (ι : F →+* F') (x : F) (ρ : UE → F) :
    ∀ m : UE, UE.val (ι x) (fun nd ↦ ι (ρ nd)) m = ι (UE.val x ρ m)
  | .x => rfl
  | .cst q => by simp [UE.val]
  | .add a b => by simp [UE.val, akzValMap ι x ρ a, akzValMap ι x ρ b]
  | .mul a b => by simp [UE.val, akzValMap ι x ρ a, akzValMap ι x ρ b]
  | .neg a => by simp [UE.val, akzValMap ι x ρ a]
  | .inv a => by simp [UE.val, akzValMap ι x ρ a]
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

/-- The value of a node is its `ρ`. -/
lemma akzValNode (x : F) (ρ : UE → F) : ∀ (e nd : UE), nd ∈ e.nodes → UE.val x ρ nd = ρ nd := by
  intro e nd h
  induction e with
  | x => simp [UE.nodes] at h
  | cst _ => simp [UE.nodes] at h
  | add a b iha ihb =>
    rcases List.mem_append.mp h with h | h
    exacts [iha h, ihb h]
  | mul a b iha ihb =>
    rcases List.mem_append.mp h with h | h
    exacts [iha h, ihb h]
  | neg a iha => exact iha h
  | inv a iha => exact iha h
  | root n a iha =>
    rcases List.mem_append.mp h with h | h
    · exact iha h
    · rw [List.mem_singleton.mp h]; rfl
  | exp a iha =>
    rcases List.mem_append.mp h with h | h
    · exact iha h
    · rw [List.mem_singleton.mp h]; rfl
  | log a iha =>
    rcases List.mem_append.mp h with h | h
    · exact iha h
    · rw [List.mem_singleton.mp h]; rfl
  | atan a iha =>
    rcases List.mem_append.mp h with h | h
    · exact iha h
    · rw [List.mem_singleton.mp h]; rfl

end Val

/-- A root of a nonzero constant is a constant. -/
lemma akzRootConst {L : Type*} [Field L] [CharZero L] [Differential L] {r d : L} {m : ℕ}
    (hm : 0 < m) (hr : r ^ m = d) (hd : d′ = 0) : r′ = 0 := by
  by_cases h0 : r = 0
  · rw [h0, map_zero]
  have h2 : (r ^ m)′ = 0 := by rw [hr, hd]
  rw [Derivation.leibniz_pow] at h2
  simp only [nsmul_eq_mul, smul_eq_mul] at h2
  have h3 : (m : L) * r ^ (m - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ h0)
  have h4 : (m : L) * r ^ (m - 1) * r′ = 0 := by linear_combination h2
  exact (mul_eq_zero.mp h4).resolve_left h3

/-- A root of `X^m − d` in a splitting field. -/
lemma akzRootDvd {F L : Type*} [Field F] [Field L] [Algebra F L] (P : F[X]) (hP0 : P ≠ 0)
    (hs : Splits (P.map (algebraMap F L))) (m : ℕ) (hm : 0 < m) (d : F) (hd : (X ^ m - C d) ∣ P) :
    ∃ r : L, r ^ m = algebraMap F L d := by
  have hs' : Splits ((X ^ m - C d).map (algebraMap F L)) :=
    hs.of_dvd ((Polynomial.map_ne_zero_iff (algebraMap F L).injective).mpr hP0)
      (Polynomial.map_dvd _ hd)
  have hdeg : ((X ^ m - C d).map (algebraMap F L)).degree ≠ 0 := by
    rw [degree_map, degree_X_pow_sub_C hm]
    exact_mod_cast hm.ne'
  obtain ⟨r, hr⟩ := hs'.exists_eval_eq_zero hdeg
  refine ⟨r, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C] at hr
  linear_combination hr

/-- **`akzDecide` is correct** for a correct decision function. -/
theorem akzDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (akzDecide D) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hc x ρ hx hR hG
  unfold akzDecide at h
  rcases hys : akcRads e with _ | ⟨y, ys⟩
  · rw [hys] at h; simp at h
  rw [hys] at h
  obtain ⟨k, A, rfl⟩ : ∃ k A, y = UE.root k A := by
    cases y <;> first | exact ⟨_, _, rfl⟩ | simp at h
  simp only at h
  split_ifs at h with hk
  rcases hbin : akzBin A with _ | ⟨c, n, b⟩
  · rw [hbin] at h; simp at h
  rw [hbin] at h
  simp only at h
  rcases hT : akzT (.root k A) k n e with _ | ⟨e', i, j, ke⟩
  · rw [hT] at h; simp at h
  rw [hT] at h
  simp only at h
  -- the radical
  have hye : UE.root k A ∈ e.nodes := by
    have : UE.root k A ∈ akcRads e := by rw [hys]; exact List.mem_cons_self
    exact (List.mem_filter.mp this).1
  have hAn : ∀ nd ∈ A.nodes, nd ∈ e.nodes := fun nd hnd ↦
    akc_nodes_trans (List.mem_append_left _ hnd) _ hye
  obtain ⟨hc1, hb1, hn, hAv, hcn, hbn, hAa⟩ := akzBin_spec x ρ A c b n hbin
  set cv := UE.val x ρ c with hcv
  set bv := UE.val x ρ b with hbv
  have hcv0 : cv ≠ 0 := akzC_ne x ρ e hR.1 c (fun nd h ↦ hAn nd (hcn nd h)) hc1
  have hbv0 : bv ≠ 0 := akzC_ne x ρ e hR.1 b (fun nd h ↦ hAn nd (hbn nd h)) hb1
  have hcv' : cv′ = 0 := akcC_deriv x ρ hR c (fun nd h ↦ hAn nd (hcn nd h)) (akzC_akcC c hc1)
  have hbv' : bv′ = 0 := akcC_deriv x ρ hR b (fun nd h ↦ hAn nd (hbn nd h)) (akzC_akcC b hb1)
  have hyk : ρ (.root k A) ^ k = cv * x ^ n + bv := by rw [hR.1 k A hye, hAv]
  -- the extension `F' = F(λ, μ)`
  set P : F[X] := (X ^ n - C (bv / cv)) * (X ^ k - C bv) with hP
  have hP0 : P ≠ 0 := mul_ne_zero (X_pow_sub_C_ne_zero hn _) (X_pow_sub_C_ne_zero hk _)
  letI dF' : Differential (SplittingField P) := differentialFiniteDimensional F (SplittingField P)
  haveI : DifferentialAlgebra F (SplittingField P) := differentialAlgebraFiniteDimensional
  haveI : CharZero (SplittingField P) :=
    charZero_of_injective_algebraMap (algebraMap F (SplittingField P)).injective
  have halg : Algebra.IsAlgebraic F (SplittingField P) := Algebra.IsAlgebraic.of_finite _ _
  set ι := algebraMap F (SplittingField P) with hι
  obtain ⟨l, hl⟩ := akzRootDvd P hP0 (SplittingField.splits P) n hn (bv / cv)
    (dvd_mul_right _ _)
  obtain ⟨μ, hμ⟩ := akzRootDvd P hP0 (SplittingField.splits P) k hk bv
    (dvd_mul_left _ _)
  have hιc : ∀ z : F, z′ = 0 → (ι z)′ = 0 := fun z hz ↦ by rw [deriv_algebraMap, hz, map_zero]
  have hl' : l′ = 0 := akzRootConst hn hl (hιc _ (by
    rw [Derivation.leibniz_div, hbv', hcv']; simp))
  have hμ' : μ′ = 0 := akzRootConst hk hμ (hιc _ hbv')
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hl
    exact div_ne_zero hbv0 hcv0 ((_root_.map_eq_zero ι).mp hl.symm)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne'] at hμ
    exact hbv0 ((_root_.map_eq_zero ι).mp hμ.symm)
  set u := ι x / l with hu
  set y' := ι (ρ (.root k A)) / μ with hy'
  have hxu : ι x = l * u := by rw [hu]; field_simp
  have hyy : ι (ρ (.root k A)) = μ * y' := by rw [hy']; field_simp
  -- `y'ᵏ = uⁿ + 1`
  have hy'k : y' ^ k = u ^ n + 1 := by
    have h1 : (μ * y') ^ k = ι (cv * x ^ n + bv) := by rw [← hyy, ← map_pow, hyk]
    rw [mul_pow, hμ, map_add, map_mul, map_pow, hxu, mul_pow, hl, map_div₀] at h1
    have hιb : ι bv ≠ 0 := (_root_.map_ne_zero ι).mpr hbv0
    have hιc0 : ι cv ≠ 0 := (_root_.map_ne_zero ι).mpr hcv0
    have h2 : ι cv * (ι bv / ι cv * u ^ n) = ι bv * u ^ n := by field_simp
    apply mul_left_cancel₀ hιb
    linear_combination h1 + h2
  -- the rescaled derivation `λ d/dx`
  have hDd : ∀ z, (rescale dF' l).deriv z = l * z′ := fun z ↦ rfl
  have hu' : (rescale dF' l).deriv u = 1 := by
    rw [hDd, hu, Derivation.leibniz_div, hl', deriv_algebraMap, hx, map_one]
    simp only [smul_eq_mul, mul_zero, sub_zero, mul_one]
    field_simp
  -- the reading
  set ρ' : UE → SplittingField P := fun _ ↦ y' with hρ'
  obtain ⟨hke, hval⟩ := akzT_val (.root k A) k n (ι x) u l μ y' (fun nd ↦ ι (ρ nd)) ρ' hl0 hμ0
    hxu hyy rfl e e' i j ke hT
  obtain ⟨hn1, hn2, hn3, hn4⟩ := akzT_nodes (.root k A) k n e e' i j ke hT
  rw [akzValMap ι x ρ e] at hval
  set κ := UE.val (ι x) (fun nd ↦ ι (ρ nd)) ke with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, akzValMap]
    exact (_root_.map_ne_zero ι).mpr (akzC_ne x ρ e hR.1 ke (fun nd h ↦ hn4 nd h) hke)
  have hκ' : κ′ = 0 := by
    rw [hκ, akzValMap]
    exact hιc _ (akcC_deriv x ρ hR ke (fun nd h ↦ hn4 nd h) (akzC_akcC ke hke))
  set c₀ := l * (κ * l ^ i * μ ^ j) with hc₀
  have hc₀0 : c₀ ≠ 0 := mul_ne_zero hl0 (mul_ne_zero (mul_ne_zero hκ0 (zpow_ne_zero _ hl0))
    (zpow_ne_zero _ hμ0))
  have hc₀' : (rescale dF' l).deriv c₀ = 0 := by
    rw [hDd]
    have : c₀ ∈ constants (SplittingField P) :=
      (constants _).mul_mem hl' ((constants _).mul_mem ((constants _).mul_mem hκ'
        ((constants _).zpow_mem hl' i)) ((constants _).zpow_mem hμ' j))
    rw [show c₀′ = 0 from this, mul_zero]
  -- the decision of `e'` in `F'` with `λ d/dx`
  letI : Differential (constants (SplittingField P)) := ⟨0⟩
  have hDA' : @DifferentialAlgebra (constants (SplittingField P)) (SplittingField P) _ _ _ _ (rescale dF' l) :=
    @DifferentialAlgebra.mk _ _ _ _ _ _ (rescale dF' l) (fun r ↦ by
      change l * (r : SplittingField P)′ = _
      rw [show (r : SplittingField P)′ = 0 from r.2, mul_zero]
      rfl)
  haveI : CharZero (constants (SplittingField P)) := by
    constructor
    intro a b hab
    have h := congrArg (fun z : constants (SplittingField P) ↦ (z : SplittingField P)) hab
    exact_mod_cast h
  have hconst' : ∀ z : SplittingField P, (rescale dF' l).deriv z = 0 →
      z ∈ Set.range (algebraMap (constants (SplittingField P)) (SplittingField P)) := by
    intro z hz
    rw [hDd] at hz
    exact ⟨⟨z, (mul_eq_zero.mp hz).resolve_left hl0⟩, rfl⟩
  have hR' : @Realizes (SplittingField P) _ _ (rescale dF' l) u ρ' e' := by
    refine ⟨fun m a hma ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun c' hc' ↦ ?_⟩
    · have := hn1 _ hma
      obtain ⟨rfl, rfl⟩ : m = k ∧ a = akzXn1 n := by
        injection this with h1 h2
        exact ⟨h1, h2⟩
      show y' ^ _ = UE.val u ρ' (akzXn1 n)
      simp only [akzXn1, UE.val, akzXpow_val]
      rw [hy'k]; simp
    · exact absurd (hn1 _ ha) (by simp)
    · exact absurd (hn1 _ ha) (by simp)
    · exact absurd (hn1 _ ha) (by simp)
    · exact absurd (hn1 _ hc') (by simp)
  have hG' : @UE.Gen (SplittingField P) _ (constants (SplittingField P)) _ _ u ρ' e' := by
    intro z
    set T := IntermediateField.adjoin (constants (SplittingField P))
      (insert u (ρ' '' {t | t ∈ e'.nodes})) with hT'
    have hCT : ∀ w : SplittingField P, w′ = 0 → w ∈ T := fun w hw ↦
      T.algebraMap_mem (⟨w, hw⟩ : constants (SplittingField P))
    have huT : u ∈ T := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hyT : y' ∈ T := IntermediateField.subset_adjoin _ _
      (Set.mem_insert_of_mem _ ⟨_, hn2 (by exact hye), rfl⟩)
    -- the image of `F`
    have hFT : ∀ w : F, ι w ∈ T := by
      intro w
      have hw : w ∈ Subfield.closure (Set.range (algebraMap K F) ∪
          insert x (ρ '' {t | t ∈ e.nodes})) := hG w
      have hle : Subfield.closure (Set.range (algebraMap K F) ∪
          insert x (ρ '' {t | t ∈ e.nodes})) ≤ T.toSubfield.comap ι := by
        rw [Subfield.closure_le]
        rintro v (⟨kk, rfl⟩ | hv | ⟨nd, hnd, rfl⟩)
        · show ι (algebraMap K F kk) ∈ T
          exact hCT _ (hιc _ (by rw [deriv_algebraMap, hC, map_zero]))
        · rw [Set.mem_singleton_iff.mp hv]
          show ι x ∈ T
          rw [hxu]
          exact T.mul_mem (hCT l hl') huT
        · show ι (ρ nd) ∈ T
          rcases hn3 nd hnd with hz | hz
          · refine hCT _ (hιc _ ?_)
            rw [← akzValNode x ρ e nd hnd]
            exact akcC_deriv x ρ hR nd (fun n' h' ↦ akc_nodes_trans h' _ hnd) (akzC_akcC nd hz)
          · simp only [UE.nodes, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · refine hCT _ (hιc _ ?_)
              rw [← akzValNode x ρ e nd hnd]
              exact akcC_deriv x ρ hR nd (fun n' h' ↦ akc_nodes_trans h' _ hnd)
                (akzC_akcC nd (hAa nd hz))
            · rw [hyy]
              exact T.mul_mem (hCT μ hμ') hyT
      exact hle hw
    -- the roots of `P`
    have hz : z ∈ Algebra.adjoin F (P.rootSet (SplittingField P)) := by
      rw [SplittingField.adjoin_rootSet]; trivial
    have hz' : z ∈ (Algebra.adjoin F (P.rootSet (SplittingField P))).toSubring := hz
    rw [Algebra.adjoin_eq_ring_closure] at hz'
    have hle : Subring.closure (Set.range (algebraMap F (SplittingField P)) ∪
        P.rootSet (SplittingField P)) ≤ T.toSubfield.toSubring := by
      rw [Subring.closure_le]
      rintro v (⟨w, rfl⟩ | hv)
      · exact hFT w
      · rw [mem_rootSet'] at hv
        have hv2 : aeval v ((X ^ n - C (bv / cv)) * (X ^ k - C bv)) = 0 := by
          rw [← hP]; exact hv.2
        rw [map_mul, mul_eq_zero] at hv2
        refine hCT v ?_
        rcases hv2 with hv2 | hv2
        · simp only [map_sub, map_pow, aeval_X, aeval_C] at hv2
          exact akzRootConst hn (sub_eq_zero.mp hv2) (hιc _ (by
            rw [Derivation.leibniz_div, hbv', hcv']; simp))
        · simp only [map_sub, map_pow, aeval_X, aeval_C] at hv2
          exact akzRootConst hk (sub_eq_zero.mp hv2) (hιc _ hbv')
    exact hle hz'
  have key := @hD e' ans h (constants (SplittingField P)) (SplittingField P) _ _ _ _ (rescale dF' l) hDA' _ _
    (fun _ ↦ rfl) hconst' u ρ' hu' hR' hG'
  -- the chain of equivalences
  rw [key, ← hasElementaryIntegral_isAlgebraic_iff halg,
    ← hasElementaryIntegral_rescale_iff dF' l _ hl0, hval]
  have hfac : l * (κ * l ^ i * μ ^ j * UE.val u ρ' e') = c₀ * UE.val u ρ' e' := by
    rw [hc₀]; ring
  rw [hfac]
  constructor
  · intro h1
    exact @HasElementaryIntegral.const_mul _ _ (rescale dF' l) _ h1 c₀ hc₀'
  · intro h1
    have h2 := @HasElementaryIntegral.const_mul _ _ (rescale dF' l) _ h1 c₀⁻¹ (by
      rw [hDd, Derivation.leibniz_inv]
      have : c₀′ = 0 := by
        have := hc₀'
        rw [hDd] at this
        exact (mul_eq_zero.mp this).resolve_left hl0
      rw [this, smul_zero, mul_zero])
    rwa [← mul_assoc, inv_mul_cancel₀ hc₀0, one_mul] at h2

end Uni

namespace Uni

/-- `uDecideX` in the shape `UOK`. -/
theorem akzUX_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (uDecideX search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideX_spec search cert e ans h hC hc x ρ hx hR hG

/-- **The rescaling route with `uDecideX`** (the search and the certificates of the tool). -/
def akzDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  akzDecide (uDecideX search cert)

/-- **`akzDecideX` is correct**, for every search and every certificate function. -/
theorem akzDecideX_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (akzDecideX search cert) :=
  akzDecide_ok _ (akzUX_ok search cert)

end Uni
