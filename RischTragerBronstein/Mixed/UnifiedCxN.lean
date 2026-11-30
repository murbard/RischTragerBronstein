import RischTragerBronstein.Mixed.UnifiedCxL
import RischTragerBronstein.Mixed.ConstBaseSpec
import RischTragerBronstein.Mixed.UnifiedRadExact
import RischTragerBronstein.Mixed.UnifiedHexp
import RischTragerBronstein.Mixed.UnifiedRexNZ

/-!
# Logarithms of rational constants that are powers of one base

`2^(x−1) (x log 4 + 1)/√x`, `9ˣ (… log 3 …)`: the logarithm nodes `log c` of positive rational
constants `cᵢ = bᵏⁱ` (integers `kᵢ`, one base `b`) are replaced by `kᵢ · log b` everywhere in the
expression (inside the arguments of the exponentials, radicals, logarithms and arctangents
too); every other node keeps its value. Under `LogQ` (`∑ kᵢ log cᵢ = 0` when `∏ cᵢᵏⁱ = 1`, true
of the real logarithm) the rewritten expression `cnNorm e` has a realization with the same
value, generating the same field (`cnNorm_spec`); the value of `log b` is `∑ rᵢ ρ(log cᵢ)` with
`∑ rᵢ kᵢ = 1`. The deciders then run on the rewritten expression (`cnDecide_spec`), also in the
function semantics (`cnDecideD_spec`: `RealizesF` is carried over).

The plan (the base, the exponents, the Bezout coefficients) is computed by unverified code and
checked by `CNPlan.ok`; the rewriting must be injective on the nodes other than the constant
logarithms (no two nodes become one).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open UE CPoly

/-- **A plan**: the base `b` and the entries `(c, k, r)`: `c = bᵏ`, `∑ r k = 1`. -/
structure CNPlan where
  b : ℚ
  tab : List (ℚ × ℤ × ℤ)
  rep : List (ℚ × UE)

namespace CNPlan

variable (D : CNPlan)

/-- `c` is a constant of the table. -/
def isKey (c : ℚ) : Bool := D.tab.any fun t ↦ t.1 == c

/-- The exponent of `c`. -/
def kOf (c : ℚ) : ℤ := ((D.tab.find? fun t ↦ t.1 == c).map (·.2.1)).getD 0

/-- The argument of a logarithm node of `e` of value `c`. -/
def repOf (c : ℚ) : UE := ((D.rep.find? fun r ↦ r.1 == c).map (·.2)).getD (.cst c)

/-- The constant of a key logarithm argument (a constant expression of value `c`). -/
def keyC (a : UE) : Option ℚ :=
  match cval a with
  | some c => if D.isKey c then some c else none
  | none => none

/-- The image of `log c`: `log b`, or `k · log b`. -/
def keyImg (c : ℚ) : UE :=
  if c = D.b then .log (.cst D.b) else .mul (.cst (D.kOf c : ℚ)) (.log (.cst D.b))

/-- **The rewriting.** -/
def sg : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (sg a) (sg b)
  | .mul a b => .mul (sg a) (sg b)
  | .neg a => .neg (sg a)
  | .inv a => .inv (sg a)
  | .root n a => .root n (sg a)
  | .exp a => .exp (sg a)
  | .log a =>
    match D.keyC a with
    | some c => D.keyImg c
    | none => .log (sg a)
  | .atan a => .atan (sg a)

/-- A key logarithm node. -/
def isKeyNode : UE → Bool
  | .log a => (D.keyC a).isSome
  | _ => false

/-- **The checks.** -/
def ok1 : Bool := decide (0 < D.b) && decide (D.b ≠ 1) && !D.tab.isEmpty

def ok2 (e : UE) : Bool := D.tab.all fun t ↦
  decide (0 < t.1 ∧ t.1 ≠ 1 ∧ D.b ^ t.2.1 = t.1 ∧ UE.log (D.repOf t.1) ∈ e.nodes ∧
    (t.1 = D.b → t.2.1 = 1) ∧ cval (D.repOf t.1) = some t.1)

def ok3 : Bool := decide ((D.tab.map fun t ↦ t.2.2 * t.2.1).sum = 1)

def ok4 (e : UE) : Bool := e.nodes.all fun s ↦ match s with
  | .log a => (match cval a with
    | some c => D.isKey c
    | none => true)
  | _ => true

def ok5 (e : UE) : Bool := e.nodes.all fun s₁ ↦ e.nodes.all fun s₂ ↦
  decide (D.isKeyNode s₁ = false → D.isKeyNode s₂ = false → D.sg s₁ = D.sg s₂ → s₁ = s₂)

def ok6 (e : UE) : Bool := e.nodes.all fun s₁ ↦ e.nodes.all fun s₂ ↦ match s₁, s₂ with
  | .root _ a₁, .root _ a₂ => decide (D.sg a₁ = D.sg a₂ → a₁ = a₂)
  | _, _ => true

def ok (e : UE) : Bool := D.ok1 && D.ok2 e && D.ok3 && D.ok4 e && D.ok5 e && D.ok6 e

end CNPlan

/-! ### Computing a plan (not trusted) -/

/-- The integer `n`-th root of `p`, when `p` is an `n`-th power. -/
def cnNthRoot (p n : ℕ) : Option ℕ :=
  let r := (List.range (p + 1)).find? fun r ↦ p ≤ r ^ n
  match r with
  | some r => if r ^ n = p then some r else none
  | none => none

/-- The largest `n ≤ 32` with `c = rⁿ`, and `r` (`r > 1` when `c > 1`). -/
def cnPrimRoot (c : ℚ) : ℚ × ℕ :=
  let p := c.num.natAbs
  let q := c.den
  ((List.range 31).reverse.map (· + 2)).foldl (fun acc n ↦
    if acc.2 ≠ 1 then acc else
    match cnNthRoot p n, cnNthRoot q n with
    | some a, some d => ((a : ℚ) / d, n)
    | _, _ => acc) (c, 1)

/-- `c = bᵏ` for some `|k| ≤ 64`. -/
def cnZlog (b c : ℚ) : Option ℤ :=
  ((List.range 129).map fun i ↦ (i : ℤ) - 64).find? fun k ↦ decide (b ^ k = c) && k != 0

/-- Bezout coefficients of a list: `∑ rᵢ kᵢ = gcd`. -/
def cnBezL : List ℤ → ℤ × List ℤ
  | [] => (0, [])
  | k :: ks =>
    let (g, rs) := cnBezL ks
    let g' := Int.gcd k g
    let a := Int.gcdA k g
    let bb := Int.gcdB k g
    ((g' : ℤ), a :: rs.map (bb * ·))

/-- **The plan**: the constant logarithm nodes, one base. -/
def cnPlan (e : UE) : Option CNPlan := do
  let reps := e.nodes.filterMap fun s ↦ match s with
    | .log a => (cval a).map fun c ↦ (c, a)
    | _ => none
  let cs := (reps.map (·.1)).eraseDups
  let c₀ ← cs.head?
  if c₀ ≤ 0 then none
  let r₀ := (cnPrimRoot (if c₀ < 1 then c₀⁻¹ else c₀)).1
  let ks ← cs.mapM (cnZlog r₀)
  let g := ks.foldl (fun g k ↦ Int.gcd g k) 0
  if g = 0 then none
  let b := r₀ ^ (g : ℕ)
  let ks' := ks.map (· / (g : ℤ))
  let (g', rs) := cnBezL ks'
  if g' ≠ 1 then none
  pure ⟨b, (cs.zip (ks'.zip rs)).map fun t ↦ (t.1, t.2.1, t.2.2), reps⟩

/-- The plan passes its checks, and it rewrites something. -/
def cnOK (e : UE) : Bool :=
  match cnPlan e with
  | some D => D.ok e && D.sg e != e
  | none => false

/-- **The rewritten expression.** -/
def cnNorm (e : UE) : UE :=
  match cnPlan e with
  | some D => D.sg e
  | none => e

/-! ### Correctness -/

namespace CNPlan

variable (D : CNPlan)

lemma keyC_spec {a : UE} {c : ℚ} (h : D.keyC a = some c) : cval a = some c ∧ D.isKey c = true := by
  unfold keyC at h
  split at h
  · rename_i c' hc'
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    exact ⟨hc', h1⟩
  · cases h

lemma cval_nodes : ∀ (a : UE) (c : ℚ), cval a = some c → a.nodes = []
  | .x, _, h => by simp [cval] at h
  | .cst _, _, _ => rfl
  | .add a b, c, h => by
    simp only [cval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, -⟩ := h
    simp [nodes, cval_nodes a p hp, cval_nodes b q hq]
  | .mul a b, c, h => by
    simp only [cval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, -⟩ := h
    simp [nodes, cval_nodes a p hp, cval_nodes b q hq]
  | .neg a, c, h => by
    simp only [cval, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, -⟩ := h
    simp [nodes, cval_nodes a p hp]
  | .inv a, c, h => by
    simp only [cval, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, -⟩ := h
    simp [nodes, cval_nodes a p hp]
  | .root _ _, _, h => by simp [cval] at h
  | .exp _, _, h => by simp [cval] at h
  | .log _, _, h => by simp [cval] at h
  | .atan _, _, h => by simp [cval] at h

lemma keyC_none {a : UE} (hk : D.isKeyNode (.log a) = false) : D.keyC a = none := by
  cases hc : D.keyC a with
  | none => rfl
  | some c => simp [isKeyNode, hc] at hk

lemma keyC_none_of_mem {a s : UE} (h : s ∈ a.nodes) : D.keyC a = none := by
  unfold keyC
  rcases hc : cval a with _ | c
  · rfl
  · rw [cval_nodes a c hc] at h; cases h

lemma sg_log_none {a : UE} (hc : D.keyC a = none) : D.sg (.log a) = .log (D.sg a) := by
  simp only [sg, hc]

lemma sg_eq_cst : ∀ {a : UE} {q : ℚ}, D.sg a = .cst q → a = .cst q
  | .x, _, h => by simp [sg] at h
  | .cst _, _, h => by simpa [sg] using h
  | .add _ _, _, h => by simp [sg] at h
  | .mul _ _, _, h => by simp [sg] at h
  | .neg _, _, h => by simp [sg] at h
  | .inv _, _, h => by simp [sg] at h
  | .root _ _, _, h => by simp [sg] at h
  | .exp _, _, h => by simp [sg] at h
  | .log a, _, h => by
    cases hc : D.keyC a with
    | none => rw [D.sg_log_none hc] at h; simp at h
    | some c =>
      simp only [sg, hc, keyImg] at h
      split_ifs at h <;> simp at h
  | .atan _, _, h => by simp [sg] at h

/-- The preimage of a node of the image. -/
lemma sg_inv {s t : UE} (hk : D.isKeyNode s = false) (h : D.sg s = t) :
    (∀ n a', t = .root n a' → ∃ a, s = .root n a ∧ D.sg a = a') ∧
    (∀ a', t = .exp a' → ∃ a, s = .exp a ∧ D.sg a = a') ∧
    (∀ a', t = .log a' → ∃ a, s = .log a ∧ D.sg a = a') ∧
    (∀ a', t = .atan a' → ∃ a, s = .atan a ∧ D.sg a = a') := by
  subst h
  cases s with
  | log a =>
    rw [D.sg_log_none (D.keyC_none hk)]
    refine ⟨fun n a' he ↦ by simp at he, fun a' he ↦ by simp at he, fun a' he ↦ ?_,
      fun a' he ↦ by simp at he⟩
    simp only [UE.log.injEq] at he
    exact ⟨a, rfl, he⟩
  | root m a =>
    refine ⟨fun n a' he ↦ ?_, fun a' he ↦ by simp [sg] at he, fun a' he ↦ by simp [sg] at he,
      fun a' he ↦ by simp [sg] at he⟩
    simp only [sg, UE.root.injEq] at he
    obtain ⟨rfl, h2⟩ := he
    exact ⟨a, rfl, h2⟩
  | exp a =>
    refine ⟨fun n a' he ↦ by simp [sg] at he, fun a' he ↦ ?_, fun a' he ↦ by simp [sg] at he,
      fun a' he ↦ by simp [sg] at he⟩
    simp only [sg, UE.exp.injEq] at he
    exact ⟨a, rfl, he⟩
  | atan a =>
    refine ⟨fun n a' he ↦ by simp [sg] at he, fun a' he ↦ by simp [sg] at he,
      fun a' he ↦ by simp [sg] at he, fun a' he ↦ ?_⟩
    simp only [sg, UE.atan.injEq] at he
    exact ⟨a, rfl, he⟩
  | _ => exact ⟨fun _ _ he ↦ by simp [sg] at he, fun _ he ↦ by simp [sg] at he,
      fun _ he ↦ by simp [sg] at he, fun _ he ↦ by simp [sg] at he⟩

/-- **The nodes of the image**: `log b`, or images of nodes other than key logarithms. -/
lemma nodes_sg : ∀ (t : UE), ∀ n ∈ (D.sg t).nodes,
    n = .log (.cst D.b) ∨ ∃ s ∈ t.nodes, D.isKeyNode s = false ∧ D.sg s = n
  | .x, n, h => by simp [sg, nodes] at h
  | .cst _, n, h => by simp [sg, nodes] at h
  | .add a b, n, h => by
    simp only [sg, nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases nodes_sg a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · rcases nodes_sg b n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inr hs, hk, he⟩
  | .mul a b, n, h => by
    simp only [sg, nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases nodes_sg a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · rcases nodes_sg b n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inr hs, hk, he⟩
  | .neg a, n, h => by
    simp only [sg, nodes] at h ⊢
    exact nodes_sg a n h
  | .inv a, n, h => by
    simp only [sg, nodes] at h ⊢
    exact nodes_sg a n h
  | .root m a, n, h => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · rcases nodes_sg a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · exact Or.inr ⟨.root m a, Or.inr rfl, rfl, rfl⟩
  | .exp a, n, h => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · rcases nodes_sg a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · exact Or.inr ⟨.exp a, Or.inr rfl, rfl, rfl⟩
  | .atan a, n, h => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · rcases nodes_sg a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · exact Or.inr ⟨.atan a, Or.inr rfl, rfl, rfl⟩
  | .log a, n, h => by
    cases hc : D.keyC a with
    | some c =>
      left
      simp only [sg, hc, keyImg] at h
      split_ifs at h with hb
      · simpa [nodes] using h
      · simpa [nodes] using h
    | none =>
      rw [D.sg_log_none hc] at h
      simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | rfl
      · rcases nodes_sg a n h with h | ⟨s, hs, hk, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
      · refine Or.inr ⟨.log a, Or.inr rfl, ?_, D.sg_log_none hc⟩
        simp [isKeyNode, hc]

/-- The image of a node other than a key logarithm is a node of the image. -/
lemma sg_mem : ∀ (t : UE), ∀ s ∈ t.nodes, D.isKeyNode s = false → D.sg s ∈ (D.sg t).nodes
  | .x, s, h, _ => by cases h
  | .cst _, s, h, _ => by cases h
  | .add a b, s, h, hk => by
    simp only [sg, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ sg_mem a s h hk) (fun h ↦ sg_mem b s h hk)
  | .mul a b, s, h, hk => by
    simp only [sg, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ sg_mem a s h hk) (fun h ↦ sg_mem b s h hk)
  | .neg a, s, h, hk => sg_mem a s h hk
  | .inv a, s, h, hk => sg_mem a s h hk
  | .root m a, s, h, hk => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (sg_mem a s h hk)
    · exact Or.inr rfl
  | .exp a, s, h, hk => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (sg_mem a s h hk)
    · exact Or.inr rfl
  | .atan a, s, h, hk => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (sg_mem a s h hk)
    · exact Or.inr rfl
  | .log a, s, h, hk => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have hc := D.keyC_none_of_mem h
      rw [D.sg_log_none hc]
      simp only [nodes, List.mem_append]
      exact Or.inl (sg_mem a s h hk)
    · rw [D.sg_log_none (D.keyC_none hk)]
      simp [nodes]

/-- A key logarithm node gives the node `log b` of the image. -/
lemma logb_mem : ∀ (t : UE), ∀ s ∈ t.nodes, D.isKeyNode s = true →
    UE.log (.cst D.b) ∈ (D.sg t).nodes
  | .x, s, h, _ => by cases h
  | .cst _, s, h, _ => by cases h
  | .add a b, s, h, hk => by
    simp only [sg, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ logb_mem a s h hk) (fun h ↦ logb_mem b s h hk)
  | .mul a b, s, h, hk => by
    simp only [sg, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ logb_mem a s h hk) (fun h ↦ logb_mem b s h hk)
  | .neg a, s, h, hk => logb_mem a s h hk
  | .inv a, s, h, hk => logb_mem a s h hk
  | .root m a, s, h, hk => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (logb_mem a s h hk)
    · simp [isKeyNode] at hk
  | .exp a, s, h, hk => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (logb_mem a s h hk)
    · simp [isKeyNode] at hk
  | .atan a, s, h, hk => by
    simp only [sg, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (logb_mem a s h hk)
    · simp [isKeyNode] at hk
  | .log a, s, h, hk => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have hc := D.keyC_none_of_mem h
      rw [D.sg_log_none hc]
      simp only [nodes, List.mem_append]
      exact Or.inl (logb_mem a s h hk)
    · have hk' : (D.keyC a).isSome = true := hk
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk'
      simp only [sg, hc, keyImg]
      split_ifs <;> simp [nodes]

/-! ### The semantics -/

section Sem

variable {E : Type*} [Field E] [CharZero E]

/-- The value of `log b`: `∑ r ρ(log c)`. -/
noncomputable def lamV (ρ : UE → E) : E :=
  (D.tab.map fun t ↦ (t.2.2 : E) * ρ (.log (D.repOf t.1))).sum

/-- **The realization of the image**: `log b ↦ ∑ r ρ(log c)`, the image of a node `s` (other
than a key logarithm) `↦ ρ s`. -/
noncomputable def rho (e : UE) (ρ : UE → E) (n : UE) : E :=
  if n = .log (.cst D.b) then D.lamV ρ
  else match e.nodes.find? (fun s ↦ !D.isKeyNode s && D.sg s == n) with
    | some s => ρ s
    | none => 0

/-- The checks on the table, as propositions. -/
structure OKB (e : UE) : Prop where
  b0 : 0 < D.b
  b1 : D.b ≠ 1
  ne : D.tab ≠ []
  tab : ∀ t ∈ D.tab, 0 < t.1 ∧ t.1 ≠ 1 ∧ D.b ^ t.2.1 = t.1 ∧ UE.log (D.repOf t.1) ∈ e.nodes ∧
    (t.1 = D.b → t.2.1 = 1) ∧ cval (D.repOf t.1) = some t.1
  bez : (D.tab.map fun t ↦ t.2.2 * t.2.1).sum = 1
  keys : ∀ a c, UE.log a ∈ e.nodes → cval a = some c → D.isKey c = true

/-- The checks, as propositions. -/
structure OKP (e : UE) : Prop extends D.OKB e where
  inj : ∀ s₁ ∈ e.nodes, ∀ s₂ ∈ e.nodes, D.isKeyNode s₁ = false → D.isKeyNode s₂ = false →
    D.sg s₁ = D.sg s₂ → s₁ = s₂
  root : ∀ m₁ a₁ m₂ a₂, UE.root m₁ a₁ ∈ e.nodes → UE.root m₂ a₂ ∈ e.nodes →
    D.sg a₁ = D.sg a₂ → a₁ = a₂

lemma ok_spec {e : UE} (h : D.ok e = true) : D.OKP e := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [ok1, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h1
  obtain ⟨⟨hb0, hb1⟩, hne⟩ := h1
  refine ⟨⟨hb0, hb1, hne, fun t ht ↦ ?_, ?_, fun a c ha hc ↦ ?_⟩, fun s₁ h₁ s₂ h₂ ↦ ?_,
    fun m₁ a₁ m₂ a₂ h₁ h₂ ↦ ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp h2 t ht)
  · exact of_decide_eq_true h3
  · have := List.all_eq_true.mp h4 _ ha
    simp only [hc] at this
    exact this
  · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h5 s₁ h₁) s₂ h₂)
  · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h6 _ h₁) _ h₂)

variable {D} {e : UE}

lemma isKey_mem {c : ℚ} (h : D.isKey c = true) : ∃ t ∈ D.tab, t.1 = c := by
  simp only [isKey, List.any_eq_true, beq_iff_eq] at h
  exact h

lemma kOf_spec {e : UE} (hok : D.OKB e) {c : ℚ} (h : D.isKey c = true) :
    D.b ^ D.kOf c = c := by
  unfold kOf
  obtain ⟨t, ht, rfl⟩ := isKey_mem h
  have hf : (D.tab.find? fun t' ↦ t'.1 == t.1).isSome := by
    rw [List.find?_isSome]; exact ⟨t, ht, by simp⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hf
  have h1 := List.mem_of_find?_eq_some ht'
  have h2 : t'.1 = t.1 := by simpa using List.find?_some ht'
  rw [ht']
  simp only [Option.map_some, Option.getD_some]
  rw [(hok.tab t' h1).2.2.1, h2]

lemma kOf_tab (hok : D.OKB e) {t : ℚ × ℤ × ℤ} (ht : t ∈ D.tab) : D.kOf t.1 = t.2.1 := by
  have hkey : D.isKey t.1 = true := by
    simp only [isKey, List.any_eq_true, beq_iff_eq]; exact ⟨t, ht, rfl⟩
  have h1 := kOf_spec hok hkey
  have h2 := (hok.tab t ht).2.2.1
  exact zpow_right_injective₀ hok.b0 hok.b1 (h1.trans h2.symm)

/-- `formPi` of a list of key logarithms with integer exponents `n`: `b^(∑ k n)`. -/
lemma logCv_of {a : UE} {c : ℚ} (h : cval a = some c) : logCv (.log a) = c := by
  simp only [logCv, h, Option.getD_some]

lemma formPi_keys (hok : D.OKB e) : ∀ l : List (UE × ℤ),
    (∀ q ∈ l, ∃ a c, q.1 = .log a ∧ cval a = some c ∧ D.isKey c = true) →
    formPi l = D.b ^ (l.map fun q ↦ D.kOf (logCv q.1) * q.2).sum
  | [], _ => by simp [formPi]
  | q :: l, h => by
    obtain ⟨a, c, hq, hca, hc⟩ := h q (List.mem_cons_self ..)
    have ih := formPi_keys hok l fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')
    have hb0 : D.b ≠ 0 := hok.b0.ne'
    unfold formPi at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, zpow_add₀ hb0, hq,
      logCv_of hca, zpow_mul, kOf_spec hok hc]

lemma key_pos (hok : D.OKB e) {c : ℚ} (hc : D.isKey c = true) : 0 < c := by
  obtain ⟨t, ht, rfl⟩ := isKey_mem hc
  exact (hok.tab t ht).1

lemma isKey_tab {t : ℚ × ℤ × ℤ} (ht : t ∈ D.tab) : D.isKey t.1 = true := by
  simp only [isKey, List.any_eq_true, beq_iff_eq]; exact ⟨t, ht, rfl⟩

/-- **The key logarithms are multiples of `log b`** (`LogQ`). -/
lemma key_val (hok : D.OKB e) (ρ : UE → E) (hL : LogQ ρ e) {a : UE} {c : ℚ}
    (ha : UE.log a ∈ e.nodes) (hca : cval a = some c) (hc : D.isKey c = true) :
    ρ (.log a) = (D.kOf c : E) * D.lamV ρ := by
  have hmem : ∀ q ∈ (D.tab.map fun t ↦ (UE.log (D.repOf t.1), t.2.2 * D.kOf c)) ++
      [(UE.log a, (-1 : ℤ))],
      ∃ a c', q.1 = .log a ∧ q.1 ∈ e.nodes ∧ cval a = some c' ∧ 0 < c' := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      exact ⟨D.repOf t.1, t.1, rfl, (hok.tab t ht).2.2.2.1, (hok.tab t ht).2.2.2.2.2,
        (hok.tab t ht).1⟩
    · rw [List.mem_singleton.mp hq]
      exact ⟨a, c, rfl, ha, hca, key_pos hok hc⟩
  have hkeys : ∀ q ∈ (D.tab.map fun t ↦ (UE.log (D.repOf t.1), t.2.2 * D.kOf c)) ++
      [(UE.log a, (-1 : ℤ))], ∃ a' c', q.1 = .log a' ∧ cval a' = some c' ∧
        D.isKey c' = true := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      exact ⟨D.repOf t.1, t.1, rfl, (hok.tab t ht).2.2.2.2.2, isKey_tab ht⟩
    · rw [List.mem_singleton.mp hq]; exact ⟨a, c, rfl, hca, hc⟩
  have hexp : (((D.tab.map fun t ↦ (UE.log (D.repOf t.1), t.2.2 * D.kOf c)) ++
      [(UE.log a, (-1 : ℤ))]).map fun q ↦ D.kOf (logCv q.1) * q.2).sum = 0 := by
    rw [List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, logCv_of hca]
    have : (D.tab.map fun t ↦ D.kOf (logCv (UE.log (D.repOf t.1))) * (t.2.2 * D.kOf c)) =
        (D.tab.map fun t ↦ (t.2.2 * t.2.1) * D.kOf c) :=
      List.map_congr_left fun t ht ↦ by
        rw [logCv_of (hok.tab t ht).2.2.2.2.2, kOf_tab hok ht]; ring
    rw [this, List.sum_map_mul_right, hok.bez]
    ring
  have hpi := formPi_keys hok _ hkeys
  rw [hexp, zpow_zero] at hpi
  have h0 := (hL _ hmem).1 hpi
  rw [List.map_append, List.sum_append, List.map_map] at h0
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at h0
  have h3 : (D.tab.map fun t ↦ ((t.2.2 * D.kOf c : ℤ) : E) * ρ (.log (D.repOf t.1))).sum =
      (D.kOf c : E) * D.lamV ρ := by
    unfold lamV
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun t _ ↦ by push_cast; ring
  rw [h3] at h0
  push_cast at h0
  linear_combination -h0

/-- The image of a node other than a key logarithm has its value. -/
lemma rho_sg (hok : D.OKP e) (ρ : UE → E) {s : UE} (hs : s ∈ e.nodes)
    (hk : D.isKeyNode s = false) : D.rho e ρ (D.sg s) = ρ s := by
  unfold rho
  rw [if_neg]
  · have hf : (e.nodes.find? fun s' ↦ !D.isKeyNode s' && D.sg s' == D.sg s).isSome := by
      rw [List.find?_isSome]; exact ⟨s, hs, by simp [hk]⟩
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hf
    have h1 := List.mem_of_find?_eq_some hs'
    have h2 := List.find?_some hs'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
    rw [hs', hok.inj s' h1 s hs h2.1 hk h2.2]
  · intro hb
    cases s with
    | log a =>
      have hc : D.keyC a = none := D.keyC_none hk
      rw [D.sg_log_none hc, UE.log.injEq] at hb
      have ha := D.sg_eq_cst hb
      subst ha
      have := hok.keys _ D.b hs rfl
      simp [keyC, cval, this] at hc
    | _ => simp [sg] at hb

/-- **The values are kept.** -/
lemma val_sg (hok : D.OKP e) (x : E) (ρ : UE → E) (hL : LogQ ρ e) :
    ∀ t : UE, (∀ s ∈ t.nodes, s ∈ e.nodes) → UE.val x (D.rho e ρ) (D.sg t) = UE.val x ρ t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [sg, UE.val]
    rw [val_sg hok x ρ hL a fun s hs ↦ h s (List.mem_append_left _ hs),
      val_sg hok x ρ hL b fun s hs ↦ h s (List.mem_append_right _ hs)]
  | .mul a b, h => by
    simp only [sg, UE.val]
    rw [val_sg hok x ρ hL a fun s hs ↦ h s (List.mem_append_left _ hs),
      val_sg hok x ρ hL b fun s hs ↦ h s (List.mem_append_right _ hs)]
  | .neg a, h => by
    simp only [sg, UE.val]
    rw [val_sg hok x ρ hL a h]
  | .inv a, h => by
    simp only [sg, UE.val]
    rw [val_sg hok x ρ hL a h]
  | .root n a, h => by
    have hs : UE.root n a ∈ e.nodes := h _ (by simp [nodes])
    exact rho_sg hok ρ hs rfl
  | .exp a, h => by
    have hs : UE.exp a ∈ e.nodes := h _ (by simp [nodes])
    exact rho_sg hok ρ hs rfl
  | .atan a, h => by
    have hs : UE.atan a ∈ e.nodes := h _ (by simp [nodes])
    exact rho_sg hok ρ hs rfl
  | .log a, h => by
    have hs : UE.log a ∈ e.nodes := h _ (by simp [nodes])
    rcases hc : D.keyC a with _ | c
    · have hk : D.isKeyNode (.log a) = false := by simp [isKeyNode, hc]
      have h1 := rho_sg hok ρ hs hk
      rw [D.sg_log_none hc] at h1 ⊢
      exact h1
    · obtain ⟨hca, hkc⟩ := D.keyC_spec hc
      have hb : D.rho e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rho]
      simp only [sg, hc, keyImg]
      rw [show UE.val x ρ (UE.log a) = ρ (UE.log a) from rfl,
        key_val hok.toOKB ρ hL hs hca hkc]
      split_ifs with hcb
      · obtain ⟨t, ht, ht1⟩ := isKey_mem hkc
        have hk1 : D.kOf c = 1 := by
          rw [← ht1, kOf_tab hok.toOKB ht]; exact (hok.tab t ht).2.2.2.2.1 (ht1.trans hcb)
        rw [hk1]
        simp [UE.val, hb]
      · simp only [UE.val, hb]
        push_cast
        ring

end Sem

section Main

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

variable {D} {e : UE}

lemma deriv_sum_zero : ∀ l : List E, (∀ y ∈ l, y′ = 0) → l.sum′ = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [List.sum_cons, map_add, h a (List.mem_cons_self ..),
      deriv_sum_zero l (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)), add_zero]

lemma lamV_deriv (hok : D.OKB e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) :
    (D.lamV ρ)′ = 0 := by
  unfold lamV
  refine deriv_sum_zero _ fun y hy ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  have hl := (hR.2.2.1 _ (hok.tab t ht).2.2.2.1).1
  have h1 : (ρ (.log (D.repOf t.1)))′ = 0 := by
    rw [hl, cval_spec x ρ _ _ (hok.tab t ht).2.2.2.2.2, Differential.deriv_ratCast_L, zero_div]
  have h2 : ((t.2.2 : E))′ = 0 := by
    have : ((t.2.2 : ℤ) : E) = (((t.2.2 : ℤ) : ℚ) : E) := by push_cast; rfl
    rw [this, Differential.deriv_ratCast_L]
  rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

/-- **The rewritten expression is realized.** -/
lemma realizes_sg (hok : D.OKP e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hL : LogQ ρ e) :
    Realizes x (D.rho e ρ) (D.sg e) := by
  have hpre : ∀ n ∈ (D.sg e).nodes, n ≠ .log (.cst D.b) →
      ∃ s ∈ e.nodes, D.isKeyNode s = false ∧ D.sg s = n := fun n hn hb ↦
    (D.nodes_sg e n hn).resolve_left hb
  have hsub : ∀ s ∈ e.nodes, ∀ a : UE, (∀ r ∈ a.nodes, r ∈ s.nodes) → ∀ r ∈ a.nodes,
      r ∈ e.nodes :=
    fun s hs a ha r hr ↦ nodes_sub e s hs r (ha r hr)
  have hV : ∀ s ∈ e.nodes, ∀ a : UE, (∀ r ∈ a.nodes, r ∈ s.nodes) →
      UE.val x (D.rho e ρ) (D.sg a) = UE.val x ρ a := fun s hs a ha ↦
    val_sg hok x ρ hL a (hsub s hs a ha)
  refine ⟨fun n a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun c hn hc1 ↦ ?_⟩
  · obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simp)
    obtain ⟨a, rfl, rfl⟩ := (D.sg_inv hk he).1 n a' rfl
    rw [← he, rho_sg hok ρ hs hk, hR.1 n a hs,
      hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
  · obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simp)
    obtain ⟨a, rfl, rfl⟩ := (D.sg_inv hk he).2.1 a' rfl
    rw [← he, rho_sg hok ρ hs hk, hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
    exact hR.2.1 a hs
  · by_cases hb : UE.log a' = .log (.cst D.b)
    · obtain rfl : a' = .cst D.b := by simpa using hb
      have h1 : D.rho e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rho]
      rw [h1, lamV_deriv hok.toOKB x ρ hR]
      refine ⟨?_, ?_⟩
      · change (0 : E) = ((D.b : E))′ / (D.b : E)
        rw [Differential.deriv_ratCast_L, zero_div]
      · change ((D.b : ℚ) : E) ≠ 0
        exact_mod_cast hok.b0.ne'
    · obtain ⟨s, hs, hk, he⟩ := hpre _ hn hb
      obtain ⟨a, rfl, rfl⟩ := (D.sg_inv hk he).2.2.1 a' rfl
      rw [← he, rho_sg hok ρ hs hk, hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
      exact hR.2.2.1 a hs
  · obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simp)
    obtain ⟨a, rfl, rfl⟩ := (D.sg_inv hk he).2.2.2 a' rfl
    rw [← he, rho_sg hok ρ hs hk, hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
    exact hR.2.2.2.1 a hs
  · -- the only constant logarithm of the image is `log b`
    have hcb : c = D.b := by
      by_contra hne
      obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simpa using hne)
      obtain ⟨a, rfl, ha⟩ := (D.sg_inv hk he).2.2.1 _ rfl
      have := D.sg_eq_cst ha
      subst this
      have hkey := hok.keys _ c hs rfl
      simp [isKeyNode, keyC, cval, hkey] at hk
    subst hcb
    have h1 : D.rho e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rho]
    rw [h1]
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hok.ne
    obtain ⟨h0, h1', hk, hmem, -, hcv⟩ := hok.tab t ht
    have hkey : D.isKey t.1 = true := isKey_tab ht
    have hkv := key_val hok.toOKB ρ hL hmem hcv hkey
    have hk0 : (D.kOf t.1 : ℚ) ≠ 0 := by
      intro h0'
      have := kOf_spec hok.toOKB hkey
      rw [show D.kOf t.1 = 0 by exact_mod_cast h0', zpow_zero] at this
      exact h1' this.symm
    have htr : RFC.Transc (algebraMap ℚ E) (ρ (.log (D.repOf t.1))) := by
      have h2 := (hL [(UE.log (D.repOf t.1), 1)] (by
        intro q hq
        rw [List.mem_singleton.mp hq]
        exact ⟨D.repOf t.1, t.1, rfl, hmem, hcv, h0⟩)).2 (by
          simp only [formPi, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, logCv_of hcv, zpow_one]
          exact h1')
      simpa using h2
    intro P hP hPv
    refine htr (P.comp (C ((D.kOf t.1 : ℚ)⁻¹) * X)) ?_ ?_
    · intro hc
      rcases (Polynomial.comp_eq_zero_iff).mp hc with h | ⟨-, h⟩
      · exact hP h
      · have := congrArg (fun p ↦ p.coeff 1) h
        simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_C, one_ne_zero, if_false] at this
        exact inv_ne_zero hk0 this
    · rw [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, hkv, map_inv₀, eq_ratCast]
      have hk0' : ((D.kOf t.1 : ℚ) : E) ≠ 0 := by exact_mod_cast hk0
      rw [show ((D.kOf t.1 : ℤ) : E) = ((D.kOf t.1 : ℚ) : E) by push_cast; rfl,
        inv_mul_cancel_left₀ hk0']
      exact hPv

/-- **The rewritten expression generates the same field.** -/
lemma gen_sg (hok : D.OKP e) (x : E) (ρ : UE → E) (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    Gen Kc x (D.rho e ρ) (D.sg e) := by
  intro z
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField Kc E,
      F = adjoin Kc (insert x (D.rho e ρ '' {t | t ∈ (D.sg e).nodes})) := ⟨_, rfl⟩
  rw [← hF]
  have hmem : ∀ t ∈ (D.sg e).nodes, D.rho e ρ t ∈ F := fun t ht ↦ by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
  have hS : ∀ s ∈ e.nodes, ρ s ∈ (F : Set E) := by
    intro s hs
    rcases hk : D.isKeyNode s with _ | _
    · rw [← rho_sg hok ρ hs hk]
      exact hmem _ (D.sg_mem e s hs hk)
    · cases s with
      | log a =>
        have hk' : (D.keyC a).isSome = true := hk
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk'
        obtain ⟨hca, hkc⟩ := D.keyC_spec hc
        rw [key_val hok.toOKB ρ hL hs hca hkc]
        have hb : D.rho e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rho]
        refine mul_mem ?_ ?_
        · rw [← map_intCast (algebraMap Kc E)]
          exact F.algebraMap_mem _
        · rw [← hb]
          exact hmem _ (D.logb_mem e _ hs hk)
      | _ => simp [isKeyNode] at hk
  have hxF : x ∈ (F : Set E) := by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert _ _)
  have := adjoin.mono Kc _ (F : Set E) (by
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact hxF
    · exact hS s hs) (hG z)
  exact (adjoin_le_iff.mpr le_rfl) this

/-- The function semantics is carried over. -/
lemma realizesF_sg (hok : D.OKP e) (x : E) (ρ : UE → E) (hRF : RealizesF x ρ e)
    (hL : LogQ ρ e) : RealizesF x (D.rho e ρ) (D.sg e) := by
  obtain ⟨hR, hE, hRt⟩ := hRF
  refine ⟨realizes_sg hok x ρ hR hL, fun a' b' ha hb m n hmn ↦ ?_, fun m n a' ha hb hm hn m' n'
    hmn ↦ ?_⟩
  · obtain ⟨s, hs, hk, he⟩ := (D.nodes_sg e _ ha).resolve_left (by simp)
    obtain ⟨a, rfl, rfl⟩ := (D.sg_inv hk he).2.1 a' rfl
    obtain ⟨t, ht, hk', he'⟩ := (D.nodes_sg e _ hb).resolve_left (by simp)
    obtain ⟨b, rfl, rfl⟩ := (D.sg_inv hk' he').2.1 b' rfl
    rw [← he, ← he', rho_sg hok ρ hs hk, rho_sg hok ρ ht hk']
    refine hE a b hs ht m n ?_
    rw [← val_sg hok x ρ hL a (fun r hr ↦ nodes_sub e _ hs r (by simp [nodes, hr])),
      ← val_sg hok x ρ hL b (fun r hr ↦ nodes_sub e _ ht r (by simp [nodes, hr]))]
    exact hmn
  · obtain ⟨s, hs, hk, he⟩ := (D.nodes_sg e _ ha).resolve_left (by simp)
    obtain ⟨a₁, rfl, h₁⟩ := (D.sg_inv hk he).1 m a' rfl
    obtain ⟨t, ht, hk', he'⟩ := (D.nodes_sg e _ hb).resolve_left (by simp)
    obtain ⟨a₂, rfl, h₂⟩ := (D.sg_inv hk' he').1 n a' rfl
    have h12 := hok.root m a₁ n a₂ hs ht (h₁.trans h₂.symm)
    subst h12
    rw [← he, ← he', rho_sg hok ρ hs hk, rho_sg hok ρ ht hk']
    exact hRt m n a₁ hs ht hm hn m' n' hmn

end Main

end CNPlan

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The normalization theorem**: under `Realizes` and `LogQ`, `cnNorm e` has a realization
with the same value, satisfying the equations of its nodes and generating the same field. -/
theorem cnNorm_spec (e : UE) (h : cnOK e = true) (x : E) (ρ : UE → E) (hR : Realizes x ρ e)
    (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' (cnNorm e) ∧ Gen Kc x ρ' (cnNorm e) ∧
      UE.val x ρ' (cnNorm e) = UE.val x ρ e := by
  unfold cnOK at h
  split at h
  · rename_i D hD
    simp only [Bool.and_eq_true] at h
    have hok := D.ok_spec h.1
    have hc : cnNorm e = D.sg e := by simp [cnNorm, hD]
    rw [hc]
    exact ⟨D.rho e ρ, CNPlan.realizes_sg hok x ρ hR hL, CNPlan.gen_sg hok x ρ hL hG,
      CNPlan.val_sg hok x ρ hL e fun s hs ↦ hs⟩
  · cases h

/-- The same in the function semantics. -/
theorem cnNorm_specF (e : UE) (h : cnOK e = true) (x : E) (ρ : UE → E) (hRF : RealizesF x ρ e)
    (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, RealizesF x ρ' (cnNorm e) ∧ Gen Kc x ρ' (cnNorm e) ∧
      UE.val x ρ' (cnNorm e) = UE.val x ρ e := by
  unfold cnOK at h
  split at h
  · rename_i D hD
    simp only [Bool.and_eq_true] at h
    have hok := D.ok_spec h.1
    have hc : cnNorm e = D.sg e := by simp [cnNorm, hD]
    rw [hc]
    exact ⟨D.rho e ρ, CNPlan.realizesF_sg hok x ρ hRF hL, CNPlan.gen_sg hok x ρ hL hG,
      CNPlan.val_sg hok x ρ hL e fun s hs ↦ hs⟩
  · cases h

end Spec

/-! ### The deciders on the rewritten expression -/

/-- The deciders, with their names. -/
def cnRun (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e' : UE) :
    Option (Bool × String) :=
  ((((((((cxDecide e').map (·, "cxDecide")).orElse fun _ ↦
    (uDecideS (srch e') e').map (·, "uDecideS")).orElse fun _ ↦
    (uDecide0 e').map (·, "uDecide0")).orElse fun _ ↦
    (rexDecide e').map (·, "rexDecide")).orElse fun _ ↦
    (rexDecideN e').map (·, "rexDecideN")).orElse fun _ ↦
    (exDecide e').map (·, "exDecide")).orElse fun _ ↦
    (ldDecide e').map (·, "ldDecide")).orElse fun _ ↦
    (epDecide e').map (·, "epDecide")

/-- **The decision with the constant logarithms in one base.** -/
def cnDecide (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option (Bool × String) :=
  if cnOK e then cnRun srch (cnNorm e) else none

/-- The same, then `rexDecideD` (dependent exponentials, function semantics). -/
def cnDecideD (e : UE) : Option Bool :=
  if cnOK e then rexDecideD (cnNorm e) else none

section Dec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma cnOrElse {α : Type*} {a : Option α} {f : Unit → Option α} {v : α}
    (h : a.orElse f = some v) : a = some v ∨ f () = some v := by
  cases a with
  | none => exact Or.inr h
  | some w => exact Or.inl h

lemma cnTag {o : Option Bool} {s : String} {ans : Bool} {nm : String}
    (h : o.map (·, s) = some (ans, nm)) : o = some ans := by
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  rw [hb, he.1]

/-- **Every answer of `cnDecide` is the decision** under `Realizes` and `LogQ`. -/
theorem cnDecide_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (nm : String) (h : cnDecide srch e = some (ans, nm))
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hL : LogQ ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold cnDecide at h
  split_ifs at h with hok
  obtain ⟨ρ', hR', hG', hv⟩ := cnNorm_spec e hok x ρ hR hL hG
  rw [← hv]
  unfold cnRun at h
  rcases cnOrElse h with h | h
  · rcases cnOrElse h with h | h
    · rcases cnOrElse h with h | h
      · rcases cnOrElse h with h | h
        · rcases cnOrElse h with h | h
          · rcases cnOrElse h with h | h
            · rcases cnOrElse h with h | h
              · exact cxDecide_spec _ ans (cnTag h) hC x ρ' hx hR' hG'
              · exact uDecideS_spec _ _ ans (cnTag h) hC hconst x ρ' hx hR' hG'
            · exact uDecide0_spec _ ans (cnTag h) hC hconst x ρ' hx hR' hG'
          · exact rexDecide_spec _ ans (cnTag h) x ρ' hx hR'
        · exact rexDecideN_spec _ ans (cnTag h) x ρ' hx hR'
      · exact exDecide_spec _ ans (cnTag h) x ρ' hx hR'
    · exact ldDecide_spec _ ans (cnTag h) x ρ' hx hR'
  · exact epDecide_spec _ ans (cnTag h) x ρ' hx hR'

/-- **Every answer of `cnDecideD` is the decision** under `RealizesF` and `LogQ`. -/
theorem cnDecideD_spec (e : UE) (ans : Bool) (h : cnDecideD e = some ans)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hL : LogQ ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold cnDecideD at h
  split_ifs at h with hok
  obtain ⟨ρ', hRF', hG', hv⟩ := cnNorm_specF e hok x ρ hRF hL hG
  rw [← hv]
  exact rexDecideD_spec _ ans h x ρ' hx hRF' hG'

end Dec

end Uni
