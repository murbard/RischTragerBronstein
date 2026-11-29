import RischTragerBronstein.Mixed.CompleteRoot
import RischTragerBronstein.Mixed.UnifiedTowerSearch

/-!
# Dependent nodes: the function semantics and a verified normalization

Under `UE.Realizes` a node is *any* solution of its defining equation: `exp(2x)` is any `θ` with
`θ′ = 2θ`, that is `c · exp(x)²` for an arbitrary nonzero constant `c`, and `root(x, 4)²` is
`± √x`. For inputs whose nodes depend on each other (`exp(2x)/(exp(x) + 1)`,
`(exp(2x) − exp(x)²)/x`, `√x · ⁴√x`) the answer can depend on these constants, so such inputs
are outside the total theorem (`Problem.decideClassR_spec`).

This file adds the relations that the real (or complex) functions satisfy and proves that, under
them, a normalization rewriting dependent nodes into independent ones preserves the value, the
equations of the nodes and the generation of the field.

**`RealizesF x ρ e`** (the function semantics) is `Realizes x ρ e` together with

* `ExpRel`: for exponential nodes `exp a`, `exp b` of `e` and integers `m`, `n`,
  `m · a = n · b → (exp a)ᵐ = (exp b)ⁿ`;
* `RootRel`: for root nodes `root m a`, `root n a` of `e` with the *same radicand* (`m, n ≥ 1`)
  and natural numbers `m′`, `n′` with `m′ n = n′ m`, `(root m a)^{m′} = (root n a)^{n′}`.

These are true of the functions: `exp` is single-valued and `exp(m f) = exp(f)ᵐ` for every
integer `m`, so `m f = n g` gives `exp(f)ᵐ = exp(g)ⁿ`; if the roots of one radicand `a` are
`exp(L/n)` for **one** logarithm `L` of `a` (the principal roots `exp(Log a / n)` on a domain
where `a` avoids `(−∞, 0]`, or the positive real roots on an interval where `a > 0`), then
`(root m a)^{m′} = exp(m′ L/m) = exp(n′ L/n) = (root n a)^{n′}`.

**The normalization** (`DepPlan`, `depPlan`, `normDep`): the exponentials whose arguments are
proportional polynomials `pᵢ = kᵢ pb` (`kᵢ ∈ ℤ`, coprime) become powers `exp(pb)^{kᵢ}` of one
exponential, and the roots `root nᵢ a` of one radicand become powers `root(N, a)^{N/nᵢ}` of one
root, `N = lcm nᵢ`. The new node gets the value `∏ θᵢ^{cᵢ}` (`∑ cᵢ kᵢ = 1`, Bézout), which lies
in the field and satisfies the equation of the new node. Everything is checked by `DepPlan.ok`
(a Boolean function), so the planner itself is not trusted.

**`DepPlan.normalize_spec`**: if `D.ok e`, then for every `ρ` with `RealizesF x ρ e` there is
`ρ′` with `Realizes x ρ′ (D.sub e)`, `UE.val x ρ′ (D.sub e) = UE.val x ρ e`, and
`Gen Kc x ρ e → Gen Kc x ρ′ (D.sub e)`.

**`Problem.decideClassD_spec`**: the class `Problem.clsD` (the class `clsR`, plus the inputs whose
normal form is in `clsR`), a total decision `decideClassD`, and the iff in every model of
`Problem.ModelF` (the model `Problem.Model` with `RealizesF` in place of `Realizes`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Sup

/-! ### The function semantics -/

section Sem

variable {E : Type*} [Field E]

/-- **The exponential nodes are values of one exponential function**: integer relations between
their arguments hold between their values. -/
def ExpRel (x : E) (ρ : UE → E) (e : UE) : Prop :=
  ∀ a b, UE.exp a ∈ e.nodes → UE.exp b ∈ e.nodes → ∀ m n : ℤ,
    (m : E) * UE.val x ρ a = (n : E) * UE.val x ρ b → ρ (.exp a) ^ m = ρ (.exp b) ^ n

/-- **The roots of one radicand are powers of one branch**: `(root m a)^{m′} = (root n a)^{n′}`
whenever `m′/m = n′/n`. -/
def RootRel (ρ : UE → E) (e : UE) : Prop :=
  ∀ m n a, UE.root m a ∈ e.nodes → UE.root n a ∈ e.nodes → 0 < m → 0 < n → ∀ m' n' : ℕ,
    m' * n = n' * m → ρ (.root m a) ^ m' = ρ (.root n a) ^ n'

/-- **The function semantics of an expression**: the nodes are realized (`Realizes`), the
exponentials satisfy `exp(m f) = exp(f)ᵐ`, the roots of one radicand are powers of one branch. -/
def RealizesF [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE) : Prop :=
  Realizes x ρ e ∧ ExpRel x ρ e ∧ RootRel ρ e

lemma RealizesF.realizes [CharZero E] [Differential E] {x : E} {ρ : UE → E} {e : UE}
    (h : RealizesF x ρ e) : Realizes x ρ e := h.1

end Sem

/-! ### Powers as expressions -/

/-- `t^(j+1)`. -/
def depPowU (t : UE) : ℕ → UE
  | 0 => t
  | j + 1 => .mul (depPowU t j) t

/-- `tᵏ` (`k ≠ 0`). -/
def depPowZU (t : UE) (k : ℤ) : UE :=
  if 0 < k then depPowU t (k.toNat - 1) else .inv (depPowU t ((-k).toNat - 1))

lemma val_depPowU {E : Type*} [Field E] (x : E) (ρ : UE → E) (t : UE) :
    ∀ j, UE.val x ρ (depPowU t j) = UE.val x ρ t ^ (j + 1)
  | 0 => by simp [depPowU]
  | j + 1 => by rw [depPowU, UE.val, val_depPowU x ρ t j]; ring

lemma val_depPowZU {E : Type*} [Field E] (x : E) (ρ : UE → E) (t : UE) (k : ℤ) (hk : k ≠ 0) :
    UE.val x ρ (depPowZU t k) = UE.val x ρ t ^ k := by
  unfold depPowZU
  split_ifs with h
  · rw [val_depPowU, ← zpow_natCast]
    congr 1
    omega
  · rw [UE.val, val_depPowU]
    have : ((((-k).toNat - 1 + 1 : ℕ)) : ℤ) = -k := by omega
    rw [← zpow_natCast, this, zpow_neg, inv_inv]

lemma nodes_depPowU (t : UE) : ∀ j, ∀ s, s ∈ (depPowU t j).nodes ↔ s ∈ t.nodes
  | 0, s => Iff.rfl
  | j + 1, s => by
    simp only [depPowU, nodes, List.mem_append, nodes_depPowU t j s, or_self]

lemma nodes_depPowZU (t : UE) (k : ℤ) (s : UE) : s ∈ (depPowZU t k).nodes ↔ s ∈ t.nodes := by
  unfold depPowZU
  split_ifs
  · exact nodes_depPowU t _ s
  · simp only [nodes]; exact nodes_depPowU t _ s

/-- `xⁱ`. -/
def xPowT : ℕ → UE
  | 0 => .cst 1
  | 1 => .x
  | j + 2 => .mul (xPowT (j + 1)) .x

/-- `c xⁱ`. -/
def monoT (c : ℚ) (i : ℕ) : UE :=
  if c = 1 then xPowT i else if i = 0 then .cst c else .mul (.cst c) (xPowT i)

/-- `a + b`, without a zero `b`. -/
def addT (a b : UE) : UE := if b = .cst 0 then a else .add a b

/-- `xⁱ (c₀ + c₁ x + …)`, the nonzero monomials only. -/
def polyTAux : ℕ → CPoly ℚ → UE
  | _, [] => .cst 0
  | i, c :: cs => if c = 0 then polyTAux (i + 1) cs else addT (monoT c i) (polyTAux (i + 1) cs)

/-- **A polynomial as an expression** (the nonzero monomials: `[0, 1]` is `x`). -/
def polyT (p : CPoly ℚ) : UE := polyTAux 0 p

section PolyT

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma P_cons (c : ℚ) (l : CPoly ℚ) : P x (c :: l) = (c : E) + x * P x l := by
  simp [P, toPoly_cons]

lemma val_xPowT : ∀ i, UE.val x ρ (xPowT i) = x ^ i
  | 0 => by simp [xPowT, UE.val]
  | 1 => by simp [xPowT, UE.val]
  | j + 2 => by rw [xPowT, UE.val, val_xPowT (j + 1), UE.val]; ring

lemma val_monoT (c : ℚ) (i : ℕ) : UE.val x ρ (monoT c i) = (c : E) * x ^ i := by
  unfold monoT
  split_ifs with h1 h2
  · rw [val_xPowT, h1]; simp
  · rw [h2]; simp [UE.val]
  · rw [UE.val, UE.val, val_xPowT]

lemma val_addT (a b : UE) : UE.val x ρ (addT a b) = UE.val x ρ a + UE.val x ρ b := by
  unfold addT
  split_ifs with h
  · rw [h]; simp [UE.val]
  · rfl

lemma val_polyTAux : ∀ (l : CPoly ℚ) (i : ℕ), UE.val x ρ (polyTAux i l) = x ^ i * P x l
  | [], i => by simp [polyTAux, UE.val, P_nil]
  | c :: cs, i => by
    rw [P_cons]
    unfold polyTAux
    split_ifs with h
    · rw [val_polyTAux cs (i + 1), h]; simp; ring
    · rw [val_addT, val_monoT, val_polyTAux cs (i + 1)]; ring

lemma polyT_val (p : CPoly ℚ) : UE.val x ρ (polyT p) = P x p := by
  rw [polyT, val_polyTAux]; simp

end PolyT

lemma nodes_xPowT : ∀ i, (xPowT i).nodes = []
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by simp [xPowT, nodes, nodes_xPowT (j + 1)]

lemma nodes_polyTAux : ∀ (l : CPoly ℚ) (i : ℕ), (polyTAux i l).nodes = []
  | [], _ => rfl
  | c :: cs, i => by
    unfold polyTAux
    split_ifs
    · exact nodes_polyTAux cs (i + 1)
    · unfold addT monoT
      split_ifs <;> simp [nodes, nodes_xPowT, nodes_polyTAux cs (i + 1)]

lemma nodes_polyT (p : CPoly ℚ) : (polyT p).nodes = [] := nodes_polyTAux p 0

/-- A polynomial expression, constant denominators allowed (`x/2`). -/
def polyOfQ : UE → Option (CPoly ℚ)
  | .x => some [0, 1]
  | .cst q => some [q]
  | .add a b => (polyOfQ a).bind fun p ↦ (polyOfQ b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyOfQ a).bind fun p ↦ (polyOfQ b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyOfQ a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyOfQ a).bind fun p ↦
      if CPoly.isZero (p.drop 1) && decide (p.headD 0 ≠ 0) then some [(p.headD 0)⁻¹] else none
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma polyOfQ_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (a : UE) (p : CPoly ℚ), polyOfQ a = some p → UE.val x ρ a = P x p
  | .x, p, h => by obtain rfl := Option.some.inj h; simp [UE.val, P_X]
  | .cst q, p, h => by obtain rfl := Option.some.inj h; simp [UE.val, P_cst]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyOfQ_val x ρ a p₁ h₁, polyOfQ_val x ρ b p₂ h₂, P_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyOfQ_val x ρ a p₁ h₁, polyOfQ_val x ρ b p₂ h₂, P_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyOfQ_val x ρ a p₁ h₁, P_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [UE.val, polyOfQ_val x ρ a p₁ h₁, P_cst]
    rcases p₁ with _ | ⟨c, l⟩
    · simp at hc
    · have hl : P x l = 0 := by
        simp only [P, (isZero_iff _).mp (by simpa using hc.1), map_zero]
      rw [P_cons, hl]
      simp
  | .root _ _, _, h => by cases h
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

lemma nodes_of_polyOfQ : ∀ (a : UE) (p : CPoly ℚ), polyOfQ a = some p → a.nodes = []
  | .x, _, _ => rfl
  | .cst _, _, _ => rfl
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, nodes_of_polyOfQ a p₁ h₁, nodes_of_polyOfQ b p₂ h₂]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, nodes_of_polyOfQ a p₁ h₁, nodes_of_polyOfQ b p₂ h₂]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, nodes_of_polyOfQ a p₁ h₁]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, nodes_of_polyOfQ a p₁ h₁]
  | .root _ _, _, h => by cases h
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

/-- The nodes of a node are nodes. -/
lemma nodes_trans {s t : UE} (hs : s ∈ t.nodes) : ∀ u : UE, t ∈ u.nodes → s ∈ u.nodes
  | .x, h => by cases h
  | .cst _, h => by cases h
  | .add a b, h => by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (nodes_trans hs a) (nodes_trans hs b)
  | .mul a b, h => by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (nodes_trans hs a) (nodes_trans hs b)
  | .neg a, h => nodes_trans hs a h
  | .inv a, h => nodes_trans hs a h
  | .root n a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_trans hs a h)
    · simpa [nodes] using hs
  | .exp a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_trans hs a h)
    · simpa [nodes] using hs
  | .log a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_trans hs a h)
    · simpa [nodes] using hs
  | .atan a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (nodes_trans hs a h)
    · simpa [nodes] using hs

/-! ### Products of integer powers -/

section Prod

variable {E : Type*} [Field E]

/-- `∏ ρ(tᵢ)^{cᵢ}`. -/
noncomputable def wprod (ρ : UE → E) (w : List (UE × ℤ)) : E :=
  (w.map fun q ↦ ρ q.1 ^ q.2).prod

lemma wprod_cons (ρ : UE → E) (q : UE × ℤ) (w : List (UE × ℤ)) :
    wprod ρ (q :: w) = ρ q.1 ^ q.2 * wprod ρ w := by
  simp [wprod]

/-- **Bézout for powers**: if `ρ(tᵢ)ᵏ = y^{kᵢ}` and `∑ cᵢ kᵢ = 1` then `(∏ ρ(tᵢ)^{cᵢ})ᵏ = y`. -/
lemma wprod_zpow (ρ : UE → E) (kf : UE → ℤ) (y : E) (k : ℤ) (hk : k ≠ 0) :
    ∀ w : List (UE × ℤ), (∀ q ∈ w, kf q.1 ≠ 0) → (∀ q ∈ w, ρ q.1 ^ k = y ^ kf q.1) →
      (w.map fun q ↦ q.2 * kf q.1).sum = 1 → wprod ρ w ^ k = y := by
  intro w hkf hrel hsum
  by_cases hy : y = 0
  · subst hy
    have hex : ∃ q ∈ w, q.2 ≠ 0 := by
      by_contra hno
      push_neg at hno
      have : (w.map fun q ↦ q.2 * kf q.1).sum = 0 :=
        List.sum_eq_zero fun z hz ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
          simp [hno q hq]
      omega
    obtain ⟨q, hq, hc⟩ := hex
    have h0 : ρ q.1 = 0 := by
      have := hrel q hq
      rw [zero_zpow _ (hkf q hq)] at this
      exact (zpow_eq_zero_iff hk).mp this
    have : wprod ρ w = 0 := by
      unfold wprod
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨q, hq, by rw [h0, zero_zpow _ hc]⟩
    rw [this, zero_zpow _ hk]
  · have key : ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ q.1 ^ k = y ^ kf q.1) →
        wprod ρ w ^ k = y ^ (w.map fun q ↦ q.2 * kf q.1).sum := by
      intro w
      induction w with
      | nil => intro _; simp [wprod]
      | cons q w ih =>
        intro h
        rw [wprod_cons, mul_zpow, ih fun r hr ↦ h r (List.mem_cons_of_mem _ hr),
          List.map_cons, List.sum_cons, zpow_add₀ hy, ← zpow_mul, mul_comm q.2 k, zpow_mul,
          h q (List.mem_cons_self), ← zpow_mul, mul_comm (kf q.1)]
    rw [key w hrel, hsum, zpow_one]

lemma logDeriv_zpowF [CharZero E] [Differential E] (a : E) (ha : a ≠ 0) (n : ℤ) :
    logDeriv (a ^ n) = n * logDeriv a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, Differential.logDeriv_pow]; simp
  · rw [zpow_neg, zpow_natCast, ← one_div, Differential.logDeriv_div _ _ one_ne_zero (pow_ne_zero _ ha),
      Differential.logDeriv_one, Differential.logDeriv_pow]
    simp

lemma wprod_ne_zero (ρ : UE → E) : ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ q.1 ≠ 0) → wprod ρ w ≠ 0
  | [], _ => by simp [wprod]
  | q :: w, h => by
    rw [wprod_cons]
    exact mul_ne_zero (zpow_ne_zero _ (h q List.mem_cons_self))
      (wprod_ne_zero ρ w fun r hr ↦ h r (List.mem_cons_of_mem _ hr))

lemma logDeriv_wprod [CharZero E] [Differential E] (ρ : UE → E) :
    ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ q.1 ≠ 0) →
      logDeriv (wprod ρ w) = (w.map fun q ↦ (q.2 : E) * logDeriv (ρ q.1)).sum
  | [], _ => by simp [wprod]
  | q :: w, h => by
    have h1 := h q List.mem_cons_self
    have h2 : ∀ r ∈ w, ρ r.1 ≠ 0 := fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    rw [wprod_cons, Differential.logDeriv_mul _ _ (zpow_ne_zero _ h1) (wprod_ne_zero ρ w h2),
      logDeriv_zpowF _ h1, logDeriv_wprod ρ w h2, List.map_cons, List.sum_cons]

lemma wprod_mem {S : Type*} [SetLike S E] [SubfieldClass S E] (s : S) (ρ : UE → E) :
    ∀ w : List (UE × ℤ), (∀ q ∈ w, ρ q.1 ∈ s) → wprod ρ w ∈ s
  | [], _ => by simp only [wprod, List.map_nil, List.prod_nil]; exact one_mem s
  | q :: w, h => by
    rw [wprod_cons]
    exact mul_mem (zpow_mem (h q List.mem_cons_self) _)
      (wprod_mem s ρ w fun r hr ↦ h r (List.mem_cons_of_mem _ hr))

end Prod

/-! ### The plan of a normalization -/

/-- **A normalization plan.** `ex`: `(p, k, pb)`, an exponential whose argument is the polynomial
`p = k pb` becomes `exp(pb)ᵏ`; `ew`: `(pb, w)`, the value of `exp(pb)` is `∏ ρ(t)^c` over `w`;
`rt`: `(a, N, w)`, a root `root n a` with `n ∣ N` becomes `root(N, a)^{N/n}`, and the value of
`root(N, a)` is `∏ ρ(t)^c` over `w`. -/
structure DepPlan where
  ex : List (CPoly ℚ × ℤ × CPoly ℚ)
  ew : List (CPoly ℚ × List (UE × ℤ))
  rt : List (UE × ℕ × List (UE × ℤ))

namespace DepPlan

variable (D : DepPlan)

/-- The exponent and the base polynomial of `exp a`, if it is rewritten. -/
def expOf (a : UE) : Option (ℤ × CPoly ℚ) :=
  (polyOfQ a).bind fun p ↦ (D.ex.find? fun r ↦ decide (r.1 = p)).map (·.2)

/-- The order `N` of the common root of `root n a`, if it is rewritten. -/
def rootOf (n : ℕ) (a : UE) : Option ℕ :=
  (D.rt.find? fun r ↦ decide (r.1 = a)).bind fun r ↦
    if 0 < n ∧ n ∣ r.2.1 then some r.2.1 else none

/-- **The normalized expression.** -/
def sub : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (sub a) (sub b)
  | .mul a b => .mul (sub a) (sub b)
  | .neg a => .neg (sub a)
  | .inv a => .inv (sub a)
  | .root n a =>
    match D.rootOf n a with
    | some N => depPowU (.root N (sub a)) (N / n - 1)
    | none => .root n (sub a)
  | .exp a =>
    match D.expOf a with
    | some kp => depPowZU (.exp (polyT kp.2)) kp.1
    | none => .exp (sub a)
  | .log a => .log (sub a)
  | .atan a => .atan (sub a)

/-- The nodes that are not rewritten. -/
def kept : UE → Bool
  | .root n a => (D.rootOf n a).isNone
  | .exp a => (D.expOf a).isNone
  | _ => true

/-- The new nodes. -/
def isBase (t : UE) : Bool :=
  D.ew.any (fun w ↦ decide (UE.exp (polyT w.1) = t)) ||
    D.rt.any (fun r ↦ decide (UE.root r.2.1 (D.sub r.1) = t))

/-- The exponent of a member of a family of exponentials. -/
def kE (t : UE) : ℤ :=
  match t with
  | .exp a => ((D.expOf a).map Prod.fst).getD 0
  | _ => 0

/-- `t` is an exponential of the family of `exp(pb)`. -/
def inFamE (pb : CPoly ℚ) (t : UE) : Bool :=
  match t with
  | .exp a => decide ((D.expOf a).map Prod.snd = some pb)
  | _ => false

end DepPlan

/-- The exponent `N/n` of a member `root n a` of a family of roots. -/
def kR (N : ℕ) (t : UE) : ℤ :=
  match t with
  | .root n _ => ((N / n : ℕ) : ℤ)
  | _ => 0

/-- `t` is a root `root n a` with `n ∣ N`. -/
def inFamR (a : UE) (N : ℕ) (t : UE) : Bool :=
  match t with
  | .root n a' => decide (a' = a) && decide (0 < n) && decide (n ∣ N)
  | _ => false

namespace DepPlan

variable (D : DepPlan)

/-- **The checks of a plan** (a Boolean function): the polynomial identities `p = k pb`
(`k ≠ 0`), a word for every base, the words are Bézout relations among nodes of the family,
the roots `root(N, sub a)` determine `a`, and the nodes that are not rewritten are sent
injectively to nodes that are not new. -/
def ok (e : UE) : Bool :=
  D.ex.all (fun r ↦ decide (r.2.1 ≠ 0) &&
    CPoly.isZero (CPoly.sub r.1 (CPoly.smul (r.2.1 : ℚ) r.2.2)) &&
    D.ew.any (fun w ↦ decide (w.1 = r.2.2))) &&
  D.ew.all (fun w ↦ w.2.all (fun q ↦ decide (q.1 ∈ e.nodes) && D.inFamE w.1 q.1) &&
    decide ((w.2.map fun q ↦ q.2 * D.kE q.1).sum = 1)) &&
  D.rt.all (fun r ↦ decide (0 < r.2.1) &&
    r.2.2.all (fun q ↦ decide (q.1 ∈ e.nodes) && inFamR r.1 r.2.1 q.1) &&
    decide ((r.2.2.map fun q ↦ q.2 * kR r.2.1 q.1).sum = 1)) &&
  D.ew.all (fun w₀ ↦ D.ew.all fun w ↦ !decide (polyT w₀.1 = polyT w.1) || decide (w₀.1 = w.1)) &&
  D.rt.all (fun r₀ ↦ D.rt.all fun r ↦
    !decide (UE.root r₀.2.1 (D.sub r₀.1) = UE.root r.2.1 (D.sub r.1)) || decide (r₀.1 = r.1)) &&
  e.nodes.all (fun t ↦ !D.kept t || !D.isBase (D.sub t)) &&
  e.nodes.all (fun t₁ ↦ e.nodes.all fun t₂ ↦
    !D.kept t₁ || !D.kept t₂ || !decide (D.sub t₁ = D.sub t₂) || decide (t₁ = t₂))

/-- The checks, as propositions. -/
structure OK (e : UE) : Prop where
  ex : ∀ r ∈ D.ex, r.2.1 ≠ 0 ∧ CPoly.isZero (CPoly.sub r.1 (CPoly.smul (r.2.1 : ℚ) r.2.2)) = true ∧
    ∃ w ∈ D.ew, w.1 = r.2.2
  ew : ∀ w ∈ D.ew, (∀ q ∈ w.2, q.1 ∈ e.nodes ∧ D.inFamE w.1 q.1 = true) ∧
    (w.2.map fun q ↦ q.2 * D.kE q.1).sum = 1
  rt : ∀ r ∈ D.rt, 0 < r.2.1 ∧ (∀ q ∈ r.2.2, q.1 ∈ e.nodes ∧ inFamR r.1 r.2.1 q.1 = true) ∧
    (r.2.2.map fun q ↦ q.2 * kR r.2.1 q.1).sum = 1
  ewInj : ∀ w₀ ∈ D.ew, ∀ w ∈ D.ew, polyT w₀.1 = polyT w.1 → w₀.1 = w.1
  rtInj : ∀ r₀ ∈ D.rt, ∀ r ∈ D.rt,
    UE.root r₀.2.1 (D.sub r₀.1) = UE.root r.2.1 (D.sub r.1) → r₀.1 = r.1
  notBase : ∀ t ∈ e.nodes, D.kept t = true → D.isBase (D.sub t) = false
  inj : ∀ t₁ ∈ e.nodes, ∀ t₂ ∈ e.nodes, D.kept t₁ = true → D.kept t₂ = true →
    D.sub t₁ = D.sub t₂ → t₁ = t₂

lemma ok_spec {e : UE} (h : D.ok e = true) : D.OK e := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hex, hew⟩, hrt⟩, hwi⟩, hri⟩, hnb⟩, hinj⟩ := h
  refine ⟨fun r hr ↦ ?_, fun w hw ↦ ?_, fun r hr ↦ ?_, fun w₀ h₀ w hw hb ↦ ?_,
    fun r₀ h₀ r hr hb ↦ ?_, fun t ht hk ↦ ?_, fun t₁ h₁ t₂ h₂ hk₁ hk₂ hs ↦ ?_⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hex r hr
    exact ⟨a, b, c⟩
  · obtain ⟨a, b⟩ := hew w hw
    exact ⟨fun q hq ↦ a q hq, b⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hrt r hr
    exact ⟨a, fun q hq ↦ b q hq, c⟩
  · rcases hwi w₀ h₀ w hw with h | h
    · exact absurd hb h
    · exact h
  · rcases hri r₀ h₀ r hr with h | h
    · exact absurd hb h
    · exact h
  · rcases hnb t ht with h | h
    · rw [hk] at h; cases h
    · exact h
  · rcases hinj t₁ h₁ t₂ h₂ with ((h | h) | h) | h
    · rw [hk₁] at h; cases h
    · rw [hk₂] at h; cases h
    · exact absurd hs h
    · exact h

/-! ### The lookups -/

lemma expOf_spec {a : UE} {k : ℤ} {pb : CPoly ℚ} (h : D.expOf a = some (k, pb)) :
    ∃ p, polyOfQ a = some p ∧ (p, k, pb) ∈ D.ex := by
  unfold expOf at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, hrk⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hr
  have := List.find?_some hr
  simp only [decide_eq_true_eq] at this
  refine ⟨p, hp, ?_⟩
  rw [← this, ← hrk]
  exact hm

lemma rootOf_spec {n : ℕ} {a : UE} {N : ℕ} (h : D.rootOf n a = some N) :
    0 < n ∧ n ∣ N ∧ ∃ w, (a, N, w) ∈ D.rt := by
  unfold rootOf at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hn
  obtain rfl := Option.some.inj h
  have hm := List.mem_of_find?_eq_some hr
  have := List.find?_some hr
  simp only [decide_eq_true_eq] at this
  refine ⟨hn.1, hn.2, r.2.2, ?_⟩
  rw [← this]
  exact hm

end DepPlan

/-! ### The new values -/

namespace DepPlan

variable (D : DepPlan) {E : Type*} [Field E]

/-- **The new realization**: a node that is not rewritten keeps the value of its preimage; a new
exponential or root gets the product of its word. -/
noncomputable def rho (e : UE) (ρ : UE → E) (t' : UE) : E :=
  match (e.nodes.filter D.kept).find? (fun t ↦ decide (D.sub t = t')) with
  | some t => ρ t
  | none =>
    match D.ew.find? (fun w ↦ decide (UE.exp (polyT w.1) = t')) with
    | some w => wprod ρ w.2
    | none =>
      match D.rt.find? (fun r ↦ decide (UE.root r.2.1 (D.sub r.1) = t')) with
      | some r => wprod ρ r.2.2
      | none => 0

variable {D} {e : UE} (hok : D.OK e) (ρ : UE → E)
include hok

lemma rho_kept {t : UE} (ht : t ∈ e.nodes) (hk : D.kept t = true) :
    D.rho e ρ (D.sub t) = ρ t := by
  unfold rho
  have hex : ∃ s ∈ e.nodes.filter D.kept, decide (D.sub s = D.sub t) = true :=
    ⟨t, List.mem_filter.mpr ⟨ht, hk⟩, by simp⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hs]
  have hm := List.mem_filter.mp (List.mem_of_find?_eq_some hs)
  have hsub := List.find?_some hs
  simp only [decide_eq_true_eq] at hsub
  rw [hok.inj s hm.1 t ht hm.2 hk hsub]

lemma find_kept_none {t' : UE} (hb : D.isBase t' = true) :
    (e.nodes.filter D.kept).find? (fun t ↦ decide (D.sub t = t')) = none := by
  rw [List.find?_eq_none]
  intro s hs h
  have hm := List.mem_filter.mp hs
  simp only [decide_eq_true_eq] at h
  have := hok.notBase s hm.1 hm.2
  rw [h, hb] at this
  cases this

lemma rho_expBase {pb : CPoly ℚ} (hpb : ∃ w ∈ D.ew, w.1 = pb) :
    ∃ w ∈ D.ew, w.1 = pb ∧ D.rho e ρ (UE.exp (polyT pb)) = wprod ρ w.2 := by
  have hb : D.isBase (UE.exp (polyT pb)) = true := by
    obtain ⟨w, hw, rfl⟩ := hpb
    simp only [isBase, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨w, hw, rfl⟩
  unfold rho
  rw [find_kept_none hok hb]
  obtain ⟨w₁, hw₁, hw₁pb⟩ := hpb
  have hex : ∃ w ∈ D.ew, decide (UE.exp (polyT w.1) = UE.exp (polyT pb)) = true :=
    ⟨w₁, hw₁, by simp [hw₁pb]⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hw]
  have hm := List.mem_of_find?_eq_some hw
  have he := List.find?_some hw
  simp only [decide_eq_true_eq, UE.exp.injEq] at he
  exact ⟨w, hm, (hok.ewInj w hm w₁ hw₁ (by rw [he, hw₁pb])).trans hw₁pb, rfl⟩

lemma rho_rootBase {a : UE} {N : ℕ} {w₀ : List (UE × ℤ)} (hr : (a, N, w₀) ∈ D.rt) :
    ∃ r ∈ D.rt, r.1 = a ∧ r.2.1 = N ∧ D.rho e ρ (UE.root N (D.sub a)) = wprod ρ r.2.2 := by
  have hb : D.isBase (UE.root N (D.sub a)) = true := by
    simp only [isBase, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨_, hr, rfl⟩
  unfold rho
  rw [find_kept_none hok hb]
  have hnone : D.ew.find? (fun w ↦ decide (UE.exp (polyT w.1) = UE.root N (D.sub a))) = none := by
    rw [List.find?_eq_none]
    intro w _
    simp
  rw [hnone]
  have hex : ∃ r ∈ D.rt, decide (UE.root r.2.1 (D.sub r.1) = UE.root N (D.sub a)) = true :=
    ⟨_, hr, by simp⟩
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hr']
  have hm := List.mem_of_find?_eq_some hr'
  have he := List.find?_some hr'
  simp only [decide_eq_true_eq] at he
  have hra := hok.rtInj r hm _ hr he
  simp only [UE.root.injEq] at he
  exact ⟨r, hm, hra, he.1, rfl⟩

end DepPlan

/-! ### The families -/

namespace DepPlan

variable {D : DepPlan} {e : UE} (hok : D.OK e) {E : Type*} [Field E] [CharZero E]
  [Differential E] (x : E) (ρ : UE → E)
include hok

lemma val_of_expOf {a : UE} {k : ℤ} {pb : CPoly ℚ} (h : D.expOf a = some (k, pb)) :
    UE.val x ρ a = (k : E) * P x pb ∧ k ≠ 0 ∧ a.nodes = [] ∧ ∃ w ∈ D.ew, w.1 = pb := by
  obtain ⟨p, hp, hm⟩ := D.expOf_spec h
  obtain ⟨hk, hz, hw⟩ := hok.ex _ hm
  refine ⟨?_, hk, nodes_of_polyOfQ a p hp, hw⟩
  rw [polyOfQ_val x ρ a p hp]
  have h0 : P x (CPoly.sub p (CPoly.smul (k : ℚ) pb)) = 0 := by
    simp only [P, (isZero_iff _).mp hz, map_zero]
  rw [P_sub, P_smul] at h0
  rw [sub_eq_zero.mp h0]
  push_cast
  rfl

/-- **The new exponential**: `(∏ ρ(tᵢ)^{cᵢ})ᵏ = exp a` for every member `exp a` (`k` its
exponent). -/
lemma wprod_exp (hRF : RealizesF x ρ e) {w : CPoly ℚ × List (UE × ℤ)} (hw : w ∈ D.ew)
    {a : UE} {k : ℤ} (ha : UE.exp a ∈ e.nodes) (hka : D.expOf a = some (k, w.1)) :
    wprod ρ w.2 ^ k = ρ (.exp a) := by
  obtain ⟨hva, hk, -, -⟩ := val_of_expOf hok x ρ hka
  obtain ⟨hmem, hsum⟩ := hok.ew w hw
  have hfam : ∀ q ∈ w.2, ∃ b k', q.1 = UE.exp b ∧ D.expOf b = some (k', w.1) ∧ D.kE q.1 = k' := by
    intro q hq
    obtain ⟨-, hf⟩ := hmem q hq
    rcases hq1 : q.1 with _ | _ | _ | _ | _ | _ | _ | b | _ | _ <;>
      rw [hq1] at hf <;> simp only [inFamE, Bool.false_eq_true] at hf
    simp only [decide_eq_true_eq] at hf
    obtain ⟨⟨k', pb'⟩, hb, he⟩ := Option.map_eq_some_iff.mp hf
    simp only at he
    subst he
    exact ⟨b, k', rfl, hb, by simp [kE, hb]⟩
  refine wprod_zpow ρ D.kE (ρ (.exp a)) k hk w.2 ?_ ?_ hsum
  · intro q hq
    obtain ⟨b, k', hq1, hb, hkq⟩ := hfam q hq
    rw [hkq]
    exact (val_of_expOf hok x ρ hb).2.1
  · intro q hq
    obtain ⟨b, k', hq1, hb, hkq⟩ := hfam q hq
    rw [hkq, hq1]
    have hbm : UE.exp b ∈ e.nodes := hq1 ▸ (hmem q hq).1
    obtain ⟨hvb, -, -, -⟩ := val_of_expOf hok x ρ hb
    apply hRF.2.1 b a hbm ha k k'
    rw [hvb, hva]
    ring

/-- **The new root**: `(∏ ρ(tᵢ)^{cᵢ})^{N/n} = root n a` for every root `root n a` with
`n ∣ N`. -/
lemma wprod_root (hRF : RealizesF x ρ e) {r : UE × ℕ × List (UE × ℤ)} (hr : r ∈ D.rt)
    {n : ℕ} (ha : UE.root n r.1 ∈ e.nodes) (hn : 0 < n) (hnN : n ∣ r.2.1) :
    wprod ρ r.2.2 ^ (((r.2.1 / n : ℕ)) : ℤ) = ρ (.root n r.1) := by
  obtain ⟨hN, hmem, hsum⟩ := hok.rt r hr
  have hdiv : ∀ m, 0 < m → m ∣ r.2.1 → 0 < r.2.1 / m := fun m hm hmN ↦
    Nat.div_pos (Nat.le_of_dvd hN hmN) hm
  have hfam : ∀ q ∈ r.2.2, ∃ m, q.1 = UE.root m r.1 ∧ 0 < m ∧ m ∣ r.2.1 := by
    intro q hq
    obtain ⟨-, hf⟩ := hmem q hq
    rcases hq1 : q.1 with _ | _ | _ | _ | _ | _ | ⟨m, b⟩ | _ | _ | _ <;>
      rw [hq1] at hf <;> simp only [inFamR, Bool.false_eq_true] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, hm⟩, hmN⟩ := hf
    exact ⟨m, rfl, hm, hmN⟩
  refine wprod_zpow ρ (kR r.2.1) (ρ (.root n r.1)) _ ?_ r.2.2 ?_ ?_ hsum
  · exact_mod_cast (hdiv n hn hnN).ne'
  · intro q hq
    obtain ⟨m, hq1, hm, hmN⟩ := hfam q hq
    rw [hq1, kR]
    exact_mod_cast (hdiv m hm hmN).ne'
  · intro q hq
    obtain ⟨m, hq1, hm, hmN⟩ := hfam q hq
    rw [hq1, kR, zpow_natCast, zpow_natCast]
    have hmm : UE.root m r.1 ∈ e.nodes := hq1 ▸ (hmem q hq).1
    apply hRF.2.2 m n r.1 hmm ha hm hn
    rw [Nat.div_mul_cancel hnN, Nat.div_mul_cancel hmN]

end DepPlan

/-! ### The normalized expression: values, nodes -/

namespace DepPlan

variable {D : DepPlan} {e : UE} (hok : D.OK e) {E : Type*} [Field E] [CharZero E]
  [Differential E] (x : E) (ρ : UE → E) (hRF : RealizesF x ρ e)
include hok hRF

/-- **The value is preserved.** -/
theorem val_sub : ∀ u : UE, (∀ t ∈ u.nodes, t ∈ e.nodes) →
    UE.val x (D.rho e ρ) (D.sub u) = UE.val x ρ u
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [nodes, List.mem_append] at h
    rw [sub, UE.val, UE.val, val_sub a fun t ht ↦ h t (Or.inl ht), val_sub b fun t ht ↦ h t (Or.inr ht)]
  | .mul a b, h => by
    simp only [nodes, List.mem_append] at h
    rw [sub, UE.val, UE.val, val_sub a fun t ht ↦ h t (Or.inl ht), val_sub b fun t ht ↦ h t (Or.inr ht)]
  | .neg a, h => by rw [sub, UE.val, UE.val, val_sub a h]
  | .inv a, h => by rw [sub, UE.val, UE.val, val_sub a h]
  | .root n a, h => by
    have hm : UE.root n a ∈ e.nodes := h _ (by simp [nodes])
    rcases hN : D.rootOf n a with _ | N
    · have hk : D.kept (.root n a) = true := by simp [kept, hN]
      have := rho_kept hok ρ hm hk
      simp only [sub, hN] at this ⊢
      rw [UE.val, this, UE.val]
    · simp only [sub, hN]
      obtain ⟨hn, hnN, w₀, hr⟩ := D.rootOf_spec hN
      obtain ⟨r, hrm, rfl, rfl, hv⟩ := rho_rootBase hok ρ hr
      obtain ⟨hpos, -, -⟩ := hok.rt r hrm
      have hj : r.2.1 / n - 1 + 1 = r.2.1 / n :=
        Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd hpos hnN) hn)
      rw [val_depPowU, hj, UE.val, hv, UE.val, ← zpow_natCast]
      exact wprod_root hok x ρ hRF hrm hm hn hnN
  | .exp a, h => by
    have hm : UE.exp a ∈ e.nodes := h _ (by simp [nodes])
    rcases hE : D.expOf a with _ | ⟨k, pb⟩
    · have hk : D.kept (.exp a) = true := by simp [kept, hE]
      have := rho_kept hok ρ hm hk
      simp only [sub, hE] at this ⊢
      rw [UE.val, this, UE.val]
    · simp only [sub, hE]
      obtain ⟨-, hk0, -, hpb⟩ := val_of_expOf hok x ρ hE
      obtain ⟨w, hw, rfl, hv⟩ := rho_expBase hok ρ hpb
      rw [val_depPowZU _ _ _ _ hk0, UE.val, hv, UE.val]
      exact wprod_exp hok x ρ hRF hw hm hE
  | .log a, h => by
    have hm : UE.log a ∈ e.nodes := h _ (by simp [nodes])
    have := rho_kept hok ρ hm (by simp [kept])
    simp only [sub] at this ⊢
    rw [UE.val, this, UE.val]
  | .atan a, h => by
    have hm : UE.atan a ∈ e.nodes := h _ (by simp [nodes])
    have := rho_kept hok ρ hm (by simp [kept])
    simp only [sub] at this ⊢
    rw [UE.val, this, UE.val]

end DepPlan

namespace DepPlan

variable {D : DepPlan}

/-- The classification of a node of the normalized expression. -/
abbrev Cls (D : DepPlan) (u t' : UE) : Prop :=
  (∃ t ∈ u.nodes, D.kept t = true ∧ D.sub t = t') ∨
  (∃ a k pb, UE.exp a ∈ u.nodes ∧ D.expOf a = some (k, pb) ∧ t' = UE.exp (polyT pb)) ∨
  (∃ n a N, UE.root n a ∈ u.nodes ∧ D.rootOf n a = some N ∧ t' = UE.root N (D.sub a))

lemma Cls.mono {u v t' : UE} (h : Cls D u t') (huv : ∀ s ∈ u.nodes, s ∈ v.nodes) : Cls D v t' := by
  rcases h with ⟨t, ht, h1, h2⟩ | ⟨a, k, pb, ht, h1, h2⟩ | ⟨n, a, N, ht, h1, h2⟩
  · exact Or.inl ⟨t, huv t ht, h1, h2⟩
  · exact Or.inr (Or.inl ⟨a, k, pb, huv _ ht, h1, h2⟩)
  · exact Or.inr (Or.inr ⟨n, a, N, huv _ ht, h1, h2⟩)

/-- **The nodes of the normalized expression**: images of nodes that are not rewritten, new
exponentials, new roots. -/
lemma nodes_sub : ∀ u : UE, ∀ t' ∈ (D.sub u).nodes, Cls D u t'
  | .x, _, h => by cases h
  | .cst _, _, h => by cases h
  | .add a b, t', h => by
    simp only [sub, nodes, List.mem_append] at h
    rcases h with h | h
    · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
    · exact (nodes_sub b t' h).mono fun s hs ↦ by simp [nodes, hs]
  | .mul a b, t', h => by
    simp only [sub, nodes, List.mem_append] at h
    rcases h with h | h
    · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
    · exact (nodes_sub b t' h).mono fun s hs ↦ by simp [nodes, hs]
  | .neg a, t', h => by
    simp only [sub, nodes] at h
    exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
  | .inv a, t', h => by
    simp only [sub, nodes] at h
    exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
  | .root n a, t', h => by
    rcases hN : D.rootOf n a with _ | N
    · simp only [sub, hN, nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
      · exact Or.inl ⟨.root n a, by simp [nodes], by simp [kept, hN], by simp [sub, hN]⟩
    · simp only [sub, hN] at h
      rw [nodes_depPowU] at h
      simp only [nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
      · exact Or.inr (Or.inr ⟨n, a, N, by simp [nodes], hN, rfl⟩)
  | .exp a, t', h => by
    rcases hE : D.expOf a with _ | ⟨k, pb⟩
    · simp only [sub, hE, nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
      · exact Or.inl ⟨.exp a, by simp [nodes], by simp [kept, hE], by simp [sub, hE]⟩
    · simp only [sub, hE] at h
      rw [nodes_depPowZU] at h
      simp only [nodes, nodes_polyT, List.nil_append, List.mem_singleton] at h
      exact Or.inr (Or.inl ⟨a, k, pb, by simp [nodes], hE, h⟩)
  | .log a, t', h => by
    simp only [sub, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
    · exact Or.inl ⟨.log a, by simp [nodes], by simp [kept], by simp [sub]⟩
  | .atan a, t', h => by
    simp only [sub, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact (nodes_sub a t' h).mono fun s hs ↦ by simp [nodes, hs]
    · exact Or.inl ⟨.atan a, by simp [nodes], by simp [kept], by simp [sub]⟩


/-- The nodes of the image of a node are nodes of the image. -/
lemma nodes_sub_mono : ∀ u : UE, ∀ t ∈ u.nodes, ∀ s ∈ (D.sub t).nodes, s ∈ (D.sub u).nodes
  | .x, _, h, _, _ => by cases h
  | .cst _, _, h, _, _ => by cases h
  | .add a b, t, h, s, hs => by
    simp only [nodes, List.mem_append] at h
    simp only [sub, nodes, List.mem_append]
    exact h.imp (fun h ↦ nodes_sub_mono a t h s hs) (fun h ↦ nodes_sub_mono b t h s hs)
  | .mul a b, t, h, s, hs => by
    simp only [nodes, List.mem_append] at h
    simp only [sub, nodes, List.mem_append]
    exact h.imp (fun h ↦ nodes_sub_mono a t h s hs) (fun h ↦ nodes_sub_mono b t h s hs)
  | .neg a, t, h, s, hs => by simp only [sub, nodes] at h ⊢; exact nodes_sub_mono a t h s hs
  | .inv a, t, h, s, hs => by simp only [sub, nodes] at h ⊢; exact nodes_sub_mono a t h s hs
  | .root n a, t, h, s, hs => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := nodes_sub_mono a t h s hs
      rcases hN : D.rootOf n a with _ | N
      · simp [sub, hN, nodes, this]
      · simp only [sub, hN]
        rw [nodes_depPowU]
        simp [nodes, this]
    · exact hs
  | .exp a, t, h, s, hs => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := nodes_sub_mono a t h s hs
      rcases hE : D.expOf a with _ | ⟨k, pb⟩
      · simp [sub, hE, nodes, this]
      · obtain ⟨p, hp, -⟩ := D.expOf_spec hE
        rw [nodes_of_polyOfQ a p hp] at h
        cases h
    · exact hs
  | .log a, t, h, s, hs => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · simp [sub, nodes, nodes_sub_mono a t h s hs]
    · exact hs
  | .atan a, t, h, s, hs => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · simp [sub, nodes, nodes_sub_mono a t h s hs]
    · exact hs

/-- The image of a node that is not rewritten has the same head. -/
lemma sub_kept {t : UE} (hk : D.kept t = true) :
    (∀ n a, t = .root n a → D.sub t = .root n (D.sub a)) ∧
    (∀ a, t = .exp a → D.sub t = .exp (D.sub a)) := by
  constructor
  · rintro n a rfl
    simp only [kept, Option.isNone_iff_eq_none] at hk
    simp [sub, hk]
  · rintro a rfl
    simp only [kept, Option.isNone_iff_eq_none] at hk
    simp [sub, hk]

lemma depPowU_ne_cst {t : UE} (ht : ∀ q, t ≠ .cst q) : ∀ j q, depPowU t j ≠ .cst q
  | 0, q => ht q
  | _ + 1, _ => by simp [depPowU]

lemma sub_eq_cst : ∀ {a : UE} {c : ℚ}, D.sub a = .cst c → a = .cst c
  | .x, _, h => by cases h
  | .cst _, _, h => h
  | .add _ _, _, h => by cases h
  | .mul _ _, _, h => by cases h
  | .neg _, _, h => by cases h
  | .inv _, _, h => by cases h
  | .root n a, c, h => by
    rcases hN : D.rootOf n a with _ | N
    · simp [sub, hN] at h
    · simp only [sub, hN] at h
      exact absurd h (depPowU_ne_cst (by simp) _ _)
  | .exp a, c, h => by
    rcases hE : D.expOf a with _ | ⟨k, pb⟩
    · simp [sub, hE] at h
    · simp only [sub, hE] at h
      unfold depPowZU at h
      split_ifs at h <;> first | exact absurd h (depPowU_ne_cst (by simp) _ _) | cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

/-- The nodes are the four kinds. -/
lemma nodes_kind : ∀ {u t : UE}, t ∈ u.nodes →
    (∃ n a, t = .root n a) ∨ (∃ a, t = .exp a) ∨ (∃ a, t = .log a) ∨ (∃ a, t = .atan a)
  | .x, _, h => by cases h
  | .cst _, _, h => by cases h
  | .add a b, t, h => by
    simp only [nodes, List.mem_append] at h
    rcases h with h | h
    · exact nodes_kind h
    · exact nodes_kind h
  | .mul a b, t, h => by
    simp only [nodes, List.mem_append] at h
    rcases h with h | h
    · exact nodes_kind h
    · exact nodes_kind h
  | .neg a, t, h => nodes_kind (u := a) h
  | .inv a, t, h => nodes_kind (u := a) h
  | .root n a, t, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact nodes_kind h
    · exact Or.inl ⟨n, a, rfl⟩
  | .exp a, t, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact nodes_kind h
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
  | .log a, t, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact nodes_kind h
    · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | .atan a, t, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact nodes_kind h
    · exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

/-- A kept node whose image is `c a'` for one of the node constructors `c`. -/
lemma kept_image {t : UE} (ht : ∃ u : UE, t ∈ u.nodes) (hk : D.kept t = true) :
    (∃ n a, t = .root n a ∧ D.sub t = .root n (D.sub a)) ∨
    (∃ a, t = .exp a ∧ D.sub t = .exp (D.sub a)) ∨
    (∃ a, t = .log a ∧ D.sub t = .log (D.sub a)) ∨
    (∃ a, t = .atan a ∧ D.sub t = .atan (D.sub a)) := by
  obtain ⟨u, hu⟩ := ht
  rcases nodes_kind hu with ⟨n, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨n, a, rfl, (sub_kept hk).1 n a rfl⟩
  · exact Or.inr (Or.inl ⟨a, rfl, (sub_kept hk).2 a rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, rfl, by simp [sub]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, rfl, by simp [sub]⟩))

end DepPlan

/-! ### The normalization theorem -/

namespace DepPlan

variable {D : DepPlan} {e : UE} (hok : D.OK e) {E : Type u} [Field E] [CharZero E]
  [Differential E] (x : E) (ρ : UE → E) (hRF : RealizesF x ρ e)
include hok hRF

/-- **The equations of the nodes hold for the new realization.** -/
theorem realizes_sub : Realizes x (D.rho e ρ) (D.sub e) := by
  have hR := hRF.1
  have hsub : ∀ t ∈ e.nodes, ∀ s ∈ t.nodes, s ∈ e.nodes := fun t ht s hs ↦ nodes_trans hs e ht
  -- a node of the image of a kept node `c a`: its argument has the value of `a`
  have hval : ∀ t ∈ e.nodes, ∀ a,
      (∀ s ∈ a.nodes, s ∈ t.nodes) → UE.val x (D.rho e ρ) (D.sub a) = UE.val x ρ a :=
    fun t ht a has ↦ val_sub hok x ρ hRF a fun s hs ↦ hsub t ht s (has s hs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n a' hm
    rcases nodes_sub e _ hm with ⟨t, ht, hk, h2⟩ | ⟨a, k, pb, ht, h1, h2⟩ | ⟨n₀, a, N, ht, h1, h2⟩
    · rcases kept_image ⟨e, ht⟩ hk with ⟨n₁, a, rfl, h3⟩ | ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩ |
        ⟨a, rfl, h3⟩ <;> rw [h3] at h2 <;> simp only [reduceCtorEq, UE.root.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [← h3, rho_kept hok ρ ht hk, hval _ ht a (fun s hs ↦ by simp [nodes, hs])]
      exact hR.1 _ _ ht
    · cases h2
    · simp only [UE.root.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hn, hnN, w₀, hr⟩ := D.rootOf_spec h1
      obtain ⟨r, hrm, rfl, rfl, hv⟩ := rho_rootBase hok ρ hr
      rw [hv, hval _ ht r.1 (fun s hs ↦ by simp [nodes, hs])]
      obtain ⟨hpos, -, -⟩ := hok.rt r hrm
      have h4 := wprod_root hok x ρ hRF hrm ht hn hnN
      rw [zpow_natCast] at h4
      rw [← Nat.div_mul_cancel hnN, pow_mul, h4]
      exact hR.1 _ _ ht
  · intro a' hm
    rcases nodes_sub e _ hm with ⟨t, ht, hk, h2⟩ | ⟨a, k, pb, ht, h1, h2⟩ | ⟨n₀, a, N, ht, h1, h2⟩
    · rcases kept_image ⟨e, ht⟩ hk with ⟨n₁, a, rfl, h3⟩ | ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩ |
        ⟨a, rfl, h3⟩ <;> rw [h3] at h2 <;> simp only [reduceCtorEq, UE.exp.injEq] at h2
      subst h2
      rw [← h3, rho_kept hok ρ ht hk, hval _ ht a (fun s hs ↦ by simp [nodes, hs])]
      exact hR.2.1 _ ht
    · simp only [UE.exp.injEq] at h2
      subst h2
      obtain ⟨-, -, -, hpb⟩ := val_of_expOf hok x ρ h1
      obtain ⟨w, hw, rfl, hv⟩ := rho_expBase hok ρ hpb
      rw [hv, polyT_val]
      obtain ⟨hmem, hsum⟩ := hok.ew w hw
      have hfam : ∀ q ∈ w.2, ∃ b k', q.1 = UE.exp b ∧ D.expOf b = some (k', w.1) ∧
          D.kE q.1 = k' := by
        intro q hq
        obtain ⟨-, hf⟩ := hmem q hq
        rcases hq1 : q.1 with _ | _ | _ | _ | _ | _ | _ | b | _ | _ <;>
          rw [hq1] at hf <;> simp only [inFamE, Bool.false_eq_true] at hf
        simp only [decide_eq_true_eq] at hf
        obtain ⟨⟨k', pb'⟩, hb, he⟩ := Option.map_eq_some_iff.mp hf
        simp only at he
        subst he
        exact ⟨b, k', rfl, hb, by simp [kE, hb]⟩
      have hne : ∀ q ∈ w.2, ρ q.1 ≠ 0 := by
        intro q hq
        obtain ⟨b, k', hq1, -, -⟩ := hfam q hq
        rw [hq1]
        exact (hR.2.1 b (hq1 ▸ (hmem q hq).1)).2
      have hθ := wprod_ne_zero ρ w.2 hne
      refine ⟨?_, hθ⟩
      have hl := logDeriv_wprod ρ w.2 hne
      have hterm : ∀ q ∈ w.2, (q.2 : E) * logDeriv (ρ q.1) =
          ((q.2 * D.kE q.1 : ℤ) : E) * (P x w.1)′ := by
        intro q hq
        obtain ⟨b, k', hq1, hb, hkq⟩ := hfam q hq
        have hbm : UE.exp b ∈ e.nodes := hq1 ▸ (hmem q hq).1
        obtain ⟨hd, h0⟩ := hR.2.1 b hbm
        obtain ⟨hvb, -, -, -⟩ := val_of_expOf hok x ρ hb
        rw [hkq, hq1, Differential.logDeriv, hd, mul_div_assoc, div_self h0, mul_one, hvb]
        rw [show ((k' : ℤ) : E) * P x w.1 = (k' : ℤ) • P x w.1 from (zsmul_eq_mul _ _).symm,
          Derivation.map_smul, zsmul_eq_mul]
        push_cast
        ring
      rw [List.map_congr_left hterm] at hl
      have hs : (w.2.map fun q ↦ ((q.2 * D.kE q.1 : ℤ) : E) * (P x w.1)′).sum =
          (((w.2.map fun q ↦ q.2 * D.kE q.1).sum : ℤ) : E) * (P x w.1)′ := by
        rw [Int.cast_list_sum, List.sum_map_mul_right, List.map_map]
        rfl
      rw [hs, hsum, Int.cast_one, one_mul] at hl
      unfold Differential.logDeriv at hl
      rw [← hl, div_mul_cancel₀ _ hθ]
    · cases h2
  · intro a' hm
    rcases nodes_sub e _ hm with ⟨t, ht, hk, h2⟩ | ⟨a, k, pb, ht, h1, h2⟩ | ⟨n₀, a, N, ht, h1, h2⟩
    · rcases kept_image ⟨e, ht⟩ hk with ⟨n₁, a, rfl, h3⟩ | ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩ |
        ⟨a, rfl, h3⟩ <;> rw [h3] at h2 <;> simp only [reduceCtorEq, UE.log.injEq] at h2
      subst h2
      rw [← h3, rho_kept hok ρ ht hk, hval _ ht a (fun s hs ↦ by simp [nodes, hs])]
      exact hR.2.2.1 _ ht
    · cases h2
    · cases h2
  · intro a' hm
    rcases nodes_sub e _ hm with ⟨t, ht, hk, h2⟩ | ⟨a, k, pb, ht, h1, h2⟩ | ⟨n₀, a, N, ht, h1, h2⟩
    · rcases kept_image ⟨e, ht⟩ hk with ⟨n₁, a, rfl, h3⟩ | ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩ |
        ⟨a, rfl, h3⟩ <;> rw [h3] at h2 <;> simp only [reduceCtorEq, UE.atan.injEq] at h2
      subst h2
      rw [← h3, rho_kept hok ρ ht hk, hval _ ht a (fun s hs ↦ by simp [nodes, hs])]
      exact hR.2.2.2.1 _ ht
    · cases h2
    · cases h2
  · intro c hm hc
    rcases nodes_sub e _ hm with ⟨t, ht, hk, h2⟩ | ⟨a, k, pb, ht, h1, h2⟩ | ⟨n₀, a, N, ht, h1, h2⟩
    · rcases kept_image ⟨e, ht⟩ hk with ⟨n₁, a, rfl, h3⟩ | ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩ |
        ⟨a, rfl, h3⟩ <;> rw [h3] at h2 <;> simp only [reduceCtorEq, UE.log.injEq] at h2
      have ha := sub_eq_cst h2
      subst ha
      rw [show UE.log (UE.cst c) = D.sub (UE.log (UE.cst c)) from rfl, rho_kept hok ρ ht hk]
      exact hR.2.2.2.2 c ht hc
    · cases h2
    · cases h2

/-- **The value is preserved.** -/
theorem val_sub_e : UE.val x (D.rho e ρ) (D.sub e) = UE.val x ρ e :=
  val_sub hok x ρ hRF e fun _ h ↦ h

/-- **The field is still generated** by `x` and the values of the new nodes. -/
theorem gen_sub {Kc : Type u} [Field Kc] [Algebra Kc E] (hG : Gen Kc x ρ e) :
    Gen Kc x (D.rho e ρ) (D.sub e) := by
  intro z
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField Kc E,
      F = adjoin Kc (insert x (D.rho e ρ '' {t | t ∈ (D.sub e).nodes})) := ⟨_, rfl⟩
  rw [← hF]
  have hmem : ∀ t' ∈ (D.sub e).nodes, D.rho e ρ t' ∈ F := fun t' ht' ↦ by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨t', ht', rfl⟩)
  have hS : ∀ s ∈ e.nodes, ρ s ∈ (F : Set E) := by
    intro s hs
    have hsub := nodes_sub_mono (D := D) e s hs
    rcases hk : D.kept s
    · -- a rewritten node
      rcases nodes_kind hs with ⟨n, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rcases hN : D.rootOf n a with _ | N
        · simp [kept, hN] at hk
        obtain ⟨hn, hnN, w₀, hr⟩ := D.rootOf_spec hN
        obtain ⟨r, hrm, rfl, rfl, hv⟩ := rho_rootBase hok ρ hr
        have hb : UE.root r.2.1 (D.sub r.1) ∈ (D.sub e).nodes := by
          apply hsub
          simp only [sub, hN]
          rw [nodes_depPowU]
          simp [nodes]
        rw [← wprod_root hok x ρ hRF hrm hs hn hnN, ← hv]
        exact zpow_mem (hmem _ hb) _
      · rcases hE : D.expOf a with _ | ⟨k, pb⟩
        · simp [kept, hE] at hk
        obtain ⟨-, -, -, hpb⟩ := val_of_expOf hok x ρ hE
        obtain ⟨w, hw, rfl, hv⟩ := rho_expBase hok ρ hpb
        have hb : UE.exp (polyT w.1) ∈ (D.sub e).nodes := by
          apply hsub
          simp only [sub, hE]
          rw [nodes_depPowZU]
          simp [nodes, nodes_polyT]
        rw [← wprod_exp hok x ρ hRF hw hs hE, ← hv]
        exact zpow_mem (hmem _ hb) _
      · simp [kept] at hk
      · simp [kept] at hk
    · rw [← rho_kept hok ρ hs hk]
      apply hmem
      apply hsub
      rcases kept_image ⟨e, hs⟩ hk with ⟨n, a, rfl, h3⟩ | ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩ |
        ⟨a, rfl, h3⟩ <;> rw [h3] <;> simp [nodes]
  have hxF : x ∈ (F : Set E) := by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert _ _)
  have := adjoin.mono Kc _ (F : Set E) (by
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact hxF
    · exact hS s hs) (hG z)
  exact (adjoin_le_iff.mpr le_rfl) this

/-- **The normalization theorem**: under the function semantics, the normalized expression has
a realization with the same value, satisfying the equations of its nodes, generating the same
field. -/
theorem normalize_spec {Kc : Type u} [Field Kc] [Algebra Kc E] (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' (D.sub e) ∧ Gen Kc x ρ' (D.sub e) ∧
      UE.val x ρ' (D.sub e) = UE.val x ρ e :=
  ⟨D.rho e ρ, realizes_sub hok x ρ hRF, gen_sub hok x ρ hRF hG, val_sub_e hok x ρ hRF⟩

end DepPlan

/-! ### The plan, computed (not trusted: `DepPlan.ok` checks it) -/

/-- The leading coefficient. -/
def leadQ (p : CPoly ℚ) : Option ℚ := (p.filter (· ≠ 0)).getLast?

/-- `p = r q`, `r ≠ 0`. -/
def ratioP (p q : CPoly ℚ) : Option ℚ :=
  match leadQ p, leadQ q with
  | some a, some b =>
    if a / b ≠ 0 ∧ CPoly.isZero (CPoly.sub p (CPoly.smul (a / b) q)) then some (a / b) else none
  | _, _ => none

/-- Insert a polynomial into the classes of proportional polynomials. -/
def insertG (p : CPoly ℚ) :
    List (CPoly ℚ × List (CPoly ℚ × ℚ)) → List (CPoly ℚ × List (CPoly ℚ × ℚ))
  | [] => [(p, [(p, 1)])]
  | (q, ms) :: gs =>
    match ratioP p q with
    | some r => (q, if ms.any (fun m ↦ decide (m.1 = p)) then ms else ms ++ [(p, r)]) :: gs
    | none => (q, ms) :: insertG p gs

/-- The greatest common divisor of two rationals (`ℤ`-module generator). -/
def depRatGcd (a b : ℚ) : ℚ :=
  ((Int.gcd (a.num * b.den) (b.num * a.den) : ℕ) : ℚ) / ((a.den * b.den : ℕ) : ℚ)

/-- Bézout coefficients: `(g, cs)` with `∑ cᵢ kᵢ = g = gcd kᵢ`. -/
def bezL : List ℤ → ℤ × List ℤ
  | [] => (0, [])
  | k :: ks =>
    let gc := bezL ks
    ((Int.gcd k gc.1 : ℤ), Int.gcdA k gc.1 :: gc.2.map (· * Int.gcdB k gc.1))

/-- The exponential nodes with a nonzero polynomial argument. -/
def expArgs (e : UE) : List (CPoly ℚ × UE) :=
  e.nodes.filterMap fun t ↦
    match t with
    | .exp a =>
      match polyOfQ a with
      | some p => if CPoly.isZero p then none else some (p, t)
      | none => none
    | _ => none

/-- The plan for the exponentials: the classes with at least two exponents. -/
def expPlan (e : UE) : List (CPoly ℚ × ℤ × CPoly ℚ) × List (CPoly ℚ × List (UE × ℤ)) :=
  let args := expArgs e
  let gs := (args.map Prod.fst).foldl (fun gs p ↦ insertG p gs) []
  gs.foldl (fun acc g ↦
    let ms := g.2
    if (ms.map Prod.snd).eraseDups.length < 2 then acc
    else
      let gq := ms.foldl (fun c m ↦ depRatGcd c m.2) 0
      let pb := CPoly.smul gq g.1
      let ks := ms.map fun m ↦ (m.2 / gq).num
      let cs := (bezL ks).2
      let word := (ms.zip cs).filterMap fun mc ↦
        (args.find? fun a ↦ decide (a.1 = mc.1.1)).map fun a ↦ (a.2, mc.2)
      (acc.1 ++ ms.map (fun m ↦ (m.1, (m.2 / gq).num, pb)), acc.2 ++ [(pb, word)]))
    ([], [])

/-- The root nodes `(n, a)`, `n ≥ 1`. -/
def rootArgs (e : UE) : List (ℕ × UE) :=
  e.nodes.filterMap fun t ↦
    match t with
    | .root n a => if 0 < n then some (n, a) else none
    | _ => none

/-- The plan for the roots: the radicands with at least two orders. -/
def rootPlan (e : UE) : List (UE × ℕ × List (UE × ℤ)) :=
  let rs := rootArgs e
  (rs.map Prod.snd).eraseDups.filterMap fun a ↦
    let ns := ((rs.filter fun r ↦ decide (r.2 = a)).map Prod.fst).eraseDups
    if ns.length < 2 then none
    else
      let N := ns.foldl Nat.lcm 1
      let cs := (bezL (ns.map fun n ↦ ((N / n : ℕ) : ℤ))).2
      some (a, N, (ns.zip cs).map fun nc ↦ (UE.root nc.1 a, nc.2))

/-- **The plan of the normalization of dependent nodes.** -/
def depPlan (e : UE) : DepPlan :=
  let ep := expPlan e
  ⟨ep.1, ep.2, rootPlan e⟩

/-- **The normalized expression**: dependent exponentials and roots as powers of one node. -/
def normDep (e : UE) : UE := (depPlan e).sub e

/-- **The plan passes its checks** and rewrites something. -/
def depOK (e : UE) : Bool :=
  (depPlan e).ok e && !((depPlan e).ex.isEmpty && (depPlan e).rt.isEmpty)

/-- **The normalization theorem for `normDep`.** -/
theorem normDep_spec {E : Type u} [Field E] [CharZero E] [Differential E] {Kc : Type u} [Field Kc]
    [Algebra Kc E] (e : UE) (h : depOK e = true) (x : E) (ρ : UE → E) (hRF : RealizesF x ρ e)
    (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' (normDep e) ∧ Gen Kc x ρ' (normDep e) ∧
      UE.val x ρ' (normDep e) = UE.val x ρ e := by
  simp only [depOK, Bool.and_eq_true] at h
  exact DepPlan.normalize_spec (DepPlan.ok_spec _ h.1) x ρ hRF hG

/-- **The decision after the normalization of dependent nodes**, for the tool: on the normal
form, `uDecideS` (search `srch e′`), then `g(exp x)` as `g(v)/v` (`uDecideE0`), then, if `tw`,
the library's search for a root over a tower (`uDecideTw`). Every answer is the decision under
the function semantics (`depDecide_spec`). -/
def depDecide (srch : UE → (α : Type) → (UCert → Option α) → Option α) (tw : Bool) (e : UE) :
    Option Bool :=
  if depOK e then
    let e' := normDep e
    ((uDecideS (srch e') e').orElse fun _ ↦ uDecideE0 (srch (expSubE e')) e').orElse fun _ ↦
      if tw then uDecideTw e' else none
  else none

/-- **Every answer of `depDecide` is the decision in the function semantics.** -/
theorem depDecide_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (srch : UE → (α : Type) → (UCert → Option α) → Option α) (tw : Bool) (e : UE) (ans : Bool)
    (h : depDecide srch tw e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold depDecide at h
  by_cases hd : depOK e = true
  · rw [if_pos hd] at h
    dsimp only at h
    obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
    rw [← hv']
    rcases orElse_eq_some h with h | h
    · rcases orElse_eq_some h with h | h
      · exact uDecideS_spec _ _ ans h hC hconst x ρ' hx hR' hG'
      · exact uDecideE0_spec _ _ ans h hC hconst x ρ' hx hR' hG'
    · cases tw
      · cases h
      · exact uDecideTw_spec _ ans h hC hconst x ρ' hx hR' hG'
  · rw [if_neg hd] at h
    cases h

/-! ### The problem with the function semantics -/

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

namespace Problem

/-- **The models of a problem in the function semantics**: as `Problem.Model`, with
`RealizesF` (exponentials of one exponential function, roots of one radicand powers of one
branch) in place of `Realizes` for unified expressions. -/
def ModelF (Kc E : Type u) [Field Kc] [Field E] [Algebra Kc E] [Differential E] [CharZero Kc]
    [CharZero E] :
    Problem → E → Prop
  | .uni e, v => ∃ (x : E) (ρ : UE → E), x′ = 1 ∧ RealizesF x ρ e ∧ UE.Gen Kc x ρ e ∧
      v = UE.val x ρ e
  | .trig e, v => ∃ (x S C : E) (ρ : TE → E), x′ = 1 ∧ S′ = C ∧ C′ = -S ∧ S ^ 2 + C ^ 2 = 1 ∧
      TE.Realizes x S C ρ e ∧ TE.Gen Kc x S C ρ e ∧ v = TE.val x S C ρ e
  | .curve F e, v => ∃ (x y : E), x′ = 1 ∧
      (((toB F).map (Polynomial.mapRingHom (algebraMap ℚ Kc))).map
        (Polynomial.aeval x).toRingHom).eval y = 0 ∧
      (∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) ∧ v = evRaw x y e

/-- A model in the function semantics is a model. -/
lemma ModelF.model {p : Problem} {v : E} (h : p.ModelF Kc E v) : p.Model Kc E v := by
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, hv⟩ := h
    exact ⟨x, ρ, hx, hR.1, hG, hv⟩
  | trig e => exact h
  | curve F e => exact h

/-- Every answer of `runR` on a unified expression is the decision. -/
theorem runR_uni_spec (e : UE) (ans : Bool) (h : (Problem.uni e).runR = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  rcases orElse_eq_some h with h | h
  · exact uDecideC_spec e _ h hC hconst x ρ hx hR hG
  · exact decRT_spec e _ h hC x ρ hx hR hG

/-- **The class with dependent nodes**: the class `clsR`, and the unified expressions whose
normal form `normDep e` is in it. -/
def clsD : Problem → Bool
  | .uni e => (Problem.uni e).clsR || (depOK e && (Problem.uni (normDep e)).clsR)
  | .trig e => (Problem.trig e).clsR
  | .curve F e => (Problem.curve F e).clsR

theorem clsD_of_clsR (p : Problem) (h : p.clsR = true) : p.clsD = true := by
  cases p with
  | uni e => simp only [clsD, Bool.or_eq_true]; exact Or.inl h
  | trig e => exact h
  | curve F e => exact h

/-- The decision with `none` outside the class. -/
def runD : Problem → Option Bool
  | .uni e => ((Problem.uni e).runR).orElse fun _ ↦
      if depOK e then (Problem.uni (normDep e)).runR else none
  | .trig e => (Problem.trig e).runR
  | .curve F e => (Problem.curve F e).runR

theorem runD_total (p : Problem) (h : p.clsD = true) : p.runD.isSome = true := by
  cases p with
  | uni e =>
    simp only [clsD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hd, h⟩
    · exact isSome_orElse_left (runR_total _ h)
    · refine isSome_orElse_right ?_
      rw [if_pos hd]
      exact runR_total _ h
  | trig e => exact runR_total (Problem.trig e) h
  | curve F e => exact runR_total (Problem.curve F e) h

/-- **The total decision with dependent nodes.** No bound, no certificate, no search, no
`Option`. -/
def decideClassD (p : Problem) (h : p.clsD = true) : Bool := p.runD.get (p.runD_total h)

/-- **The completeness theorem with dependent nodes**: in every model of the function semantics,
the total decision is `true` exactly when the value has an elementary integral. -/
theorem decideClassD_spec (p : Problem) (h : p.clsD = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.ModelF Kc E v) :
    p.decideClassD h = true ↔ HasElementaryIntegral v := by
  have hs : p.runD = some (p.decideClassD h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hRF, hG, rfl⟩ := hv
    rcases orElse_eq_some hs with hs | hs
    · exact runR_uni_spec e _ hs hC hconst x ρ hx hRF.1 hG
    · by_cases hd : depOK e = true
      · rw [if_pos hd] at hs
        obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
        rw [← hv']
        exact runR_uni_spec _ _ hs hC hconst x ρ' hx hR' hG'
      · rw [if_neg hd] at hs
        cases hs
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact tDecideC_spec e _ hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e _ hs hC hconst x y hx hy hgen

end Problem

end Uni
