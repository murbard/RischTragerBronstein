import RischTragerBronstein.Mixed.UnifiedCxN
import RischTragerBronstein.Mixed.UnifiedRexNZ
import RischTragerBronstein.Mixed.UnifiedRoot2

/-!
# Exponentials of `q(x) log b` merged up to integer powers of `b`

`2^(x+2) x + 2ˣ log x …`: after the logarithms of the rational constants are written in one base
`b` (`UnifiedCxN.lean`), every exponential node `exp(p(x) log c)` (`p` a polynomial, `c` a
constant of the table) is `exp(q(x) λ)` with `q = k p` and `λ = log b`; it is rewritten as
`bᵐ exp((q − m)(x) λ)`, `m` the constant term of `q` when it is an integer (`2^(x+2) = 4 · 2ˣ`),
with the polynomial written in a canonical form (`polyT`), so that exponentials that differ by
an integer power of `b` become one node. Under `ExpHom` (`exp(a₁)/exp(a₂) = b^(m₁−m₂)` when
`a₁ − a₂ = (m₁ − m₂) log b`, true of the exponential function) and `LogQ`, the rewritten
expression has a realization with the same value, generating the same field (`ceNorm_spec`);
the deciders then run on it (`ceDecide_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### The rewriting -/

namespace CNPlan

variable (D : CNPlan)

/-- `exp(p(x) log c)`: the polynomial `q = k p` (`c = bᵏ`). -/
def pureArg : UE → Option (CPoly ℚ)
  | .mul p (.log c) => (polyOf p).bind fun pp ↦ (D.keyC c).map fun c' ↦
      CPoly.smul (D.kOf c' : ℚ) pp
  | _ => none

/-- The integer constant term. -/
def shE (q : CPoly ℚ) : ℤ := if (q.getD 0 0).den = 1 then (q.getD 0 0).num else 0

/-- `q − m`. -/
def qmE (q : CPoly ℚ) : CPoly ℚ := CPoly.sub q [((shE q : ℤ) : ℚ)]

/-- The canonical argument `(q − m)(x) log b`. -/
def argE (q : CPoly ℚ) : UE := .mul (polyT (qmE q)) (.log (.cst D.b))

/-- `r · t`. -/
def mulC (r : ℚ) (t : UE) : UE := if r = 1 then t else .mul (.cst r) t

/-- The image of `exp a`. -/
def expImg (a a' : UE) : UE :=
  match D.pureArg a with
  | some q => mulC (D.b ^ shE q) (.exp (D.argE q))
  | none => .exp a'

/-- **The rewriting**: the constant logarithms in the base `b`, the exponentials of
`p(x) log c` merged. -/
def sgE : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (sgE a) (sgE b)
  | .mul a b => .mul (sgE a) (sgE b)
  | .neg a => .neg (sgE a)
  | .inv a => .inv (sgE a)
  | .root n a => .root n (sgE a)
  | .exp a => D.expImg a (sgE a)
  | .log a =>
    match D.keyC a with
    | some c => D.keyImg c
    | none => .log (sgE a)
  | .atan a => .atan (sgE a)

/-- The node of the image of a node. -/
def tauE : UE → UE
  | .exp a =>
    match D.pureArg a with
    | some q => .exp (D.argE q)
    | none => .exp (D.sgE a)
  | s => D.sgE s

/-- The power of `b` taken out of a node. -/
def mE : UE → ℤ
  | .exp a =>
    match D.pureArg a with
    | some q => shE q
    | none => 0
  | _ => 0

/-- Two exponential nodes merged with the same polynomial. -/
def pairOK : UE → UE → Bool
  | .exp a₁, .exp a₂ =>
    match D.pureArg a₁, D.pureArg a₂ with
    | some q₁, some q₂ => trim (qmE q₁) == trim (qmE q₂)
    | _, _ => false
  | _, _ => false

def ok5E (e : UE) : Bool := e.nodes.all fun s₁ ↦ e.nodes.all fun s₂ ↦
  decide (D.isKeyNode s₁ = false → D.isKeyNode s₂ = false → D.tauE s₁ = D.tauE s₂ →
    s₁ = s₂ ∨ D.pairOK s₁ s₂ = true)

/-- **The checks.** -/
def okE (e : UE) : Bool := D.ok1 && D.ok2 e && D.ok3 && D.ok4 e && D.ok5E e

end CNPlan

/-- The plan passes its checks, and the rewriting merges something. -/
def ceOK (e : UE) : Bool :=
  match cnPlan e with
  | some D => D.okE e && D.sgE e != e && D.sgE e != cnNorm e
  | none => false

/-- **The rewritten expression.** -/
def ceNorm (e : UE) : UE :=
  match cnPlan e with
  | some D => D.sgE e
  | none => e

/-! ### Correctness -/

namespace CNPlan

variable (D : CNPlan)

structure OKE (e : UE) : Prop extends D.OKB e where
  injE : ∀ s₁ ∈ e.nodes, ∀ s₂ ∈ e.nodes, D.isKeyNode s₁ = false → D.isKeyNode s₂ = false →
    D.tauE s₁ = D.tauE s₂ → s₁ = s₂ ∨ D.pairOK s₁ s₂ = true

lemma okE_spec {e : UE} (h : D.okE e = true) : D.OKE e := by
  simp only [okE, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [ok1, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h1
  obtain ⟨⟨hb0, hb1⟩, hne⟩ := h1
  refine ⟨⟨hb0, hb1, hne, fun t ht ↦ ?_, ?_, fun a c ha hc ↦ ?_⟩, fun s₁ h₁ s₂ h₂ ↦ ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp h2 t ht)
  · exact of_decide_eq_true h3
  · have := List.all_eq_true.mp h4 _ ha
    simp only [hc] at this
    exact this
  · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h5 s₁ h₁) s₂ h₂)

lemma pureArg_spec {a : UE} {q : CPoly ℚ} (h : D.pureArg a = some q) :
    ∃ p c pp c', a = .mul p (.log c) ∧ polyOf p = some pp ∧ D.keyC c = some c' ∧
      q = CPoly.smul (D.kOf c' : ℚ) pp := by
  cases a with
  | mul p l =>
    cases l with
    | log c =>
      simp only [pureArg, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨pp, hpp, c', hc', rfl⟩ := h
      exact ⟨p, c, pp, c', rfl, hpp, hc', rfl⟩
    | _ => simp [pureArg] at h
  | _ => simp [pureArg] at h

lemma sgE_log_none {a : UE} (hc : D.keyC a = none) : D.sgE (.log a) = .log (D.sgE a) := by
  simp only [sgE, hc]

lemma mulC_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (r : ℚ) (t : UE) :
    UE.val x ρ (mulC r t) = (r : E) * UE.val x ρ t := by
  unfold mulC
  split_ifs with h
  · subst h; simp
  · rfl

lemma mulC_nodes (r : ℚ) (t : UE) : (mulC r t).nodes = t.nodes := by
  unfold mulC
  split_ifs <;> simp [nodes]

lemma argE_nodes (q : CPoly ℚ) : (D.argE q).nodes = [UE.log (.cst D.b)] := by
  simp [argE, nodes, nodes_polyT]

/-- The image of a node other than a key logarithm: a power of `b` times its node. -/
lemma sgE_node {s : UE} (hk : D.isKeyNode s = false)
    (hs : (∃ n a, s = .root n a) ∨ (∃ a, s = .exp a) ∨ (∃ a, s = .log a) ∨
      (∃ a, s = .atan a)) :
    D.sgE s = mulC ((D.b : ℚ) ^ D.mE s) (D.tauE s) := by
  rcases hs with ⟨n, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp [sgE, tauE, mE, mulC]
  · simp only [sgE, tauE, mE, expImg]
    split <;> simp [mulC]
  · simp [tauE, mE, mulC]
  · simp [sgE, tauE, mE, mulC]

/-- The preimage of a node of the image. -/
lemma tauE_inv {s t : UE} (hk : D.isKeyNode s = false) (h : D.tauE s = t) :
    (∀ n a', t = .root n a' → ∃ a, s = .root n a ∧ D.sgE a = a') ∧
    (∀ a', t = .exp a' → ∃ a, s = .exp a ∧
      ((∃ q, D.pureArg a = some q ∧ a' = D.argE q) ∨ (D.pureArg a = none ∧ a' = D.sgE a))) ∧
    (∀ a', t = .log a' → ∃ a, s = .log a ∧ D.sgE a = a') ∧
    (∀ a', t = .atan a' → ∃ a, s = .atan a ∧ D.sgE a = a') := by
  subst h
  cases s with
  | log a =>
    have hc := D.keyC_none hk
    have : D.tauE (.log a) = .log (D.sgE a) := by simp [tauE, sgE, hc]
    rw [this]
    refine ⟨fun n a' he ↦ by simp at he, fun a' he ↦ by simp at he, fun a' he ↦ ?_,
      fun a' he ↦ by simp at he⟩
    simp only [UE.log.injEq] at he
    exact ⟨a, rfl, he⟩
  | root m a =>
    refine ⟨fun n a' he ↦ ?_, fun a' he ↦ by simp [tauE, sgE] at he,
      fun a' he ↦ by simp [tauE, sgE] at he, fun a' he ↦ by simp [tauE, sgE] at he⟩
    simp only [tauE, sgE, UE.root.injEq] at he
    obtain ⟨rfl, h2⟩ := he
    exact ⟨a, rfl, h2⟩
  | exp a =>
    refine ⟨fun n a' he ↦ ?_, fun a' he ↦ ?_, fun a' he ↦ ?_, fun a' he ↦ ?_⟩
    all_goals
      simp only [tauE] at he
      rcases hq : D.pureArg a with _ | q <;> rw [hq] at he
    all_goals simp only [reduceCtorEq, UE.exp.injEq] at he
    · exact ⟨a, rfl, Or.inr ⟨hq, he.symm⟩⟩
    · exact ⟨a, rfl, Or.inl ⟨q, hq, he.symm⟩⟩
  | atan a =>
    refine ⟨fun n a' he ↦ by simp [tauE, sgE] at he, fun a' he ↦ by simp [tauE, sgE] at he,
      fun a' he ↦ by simp [tauE, sgE] at he, fun a' he ↦ ?_⟩
    simp only [tauE, sgE, UE.atan.injEq] at he
    exact ⟨a, rfl, he⟩
  | _ => exact ⟨fun _ _ he ↦ by simp [tauE, sgE] at he, fun _ he ↦ by simp [tauE, sgE] at he,
      fun _ he ↦ by simp [tauE, sgE] at he, fun _ he ↦ by simp [tauE, sgE] at he⟩

lemma sgE_eq_cst : ∀ {a : UE} {q : ℚ}, D.sgE a = .cst q → a = .cst q
  | .x, _, h => by simp [sgE] at h
  | .cst _, _, h => by simpa [sgE] using h
  | .add _ _, _, h => by simp [sgE] at h
  | .mul _ _, _, h => by simp [sgE] at h
  | .neg _, _, h => by simp [sgE] at h
  | .inv _, _, h => by simp [sgE] at h
  | .root _ _, _, h => by simp [sgE] at h
  | .exp a, _, h => by
    simp only [sgE, expImg] at h
    split at h
    · unfold mulC at h; split_ifs at h <;> simp at h
    · simp at h
  | .log a, _, h => by
    cases hc : D.keyC a with
    | none => rw [D.sgE_log_none hc] at h; simp at h
    | some c =>
      simp only [sgE, hc, keyImg] at h
      split_ifs at h <;> simp at h
  | .atan _, _, h => by simp [sgE] at h

/-- **The nodes of the image.** -/
lemma nodes_sgE : ∀ (t : UE), ∀ n ∈ (D.sgE t).nodes,
    n = .log (.cst D.b) ∨ ∃ s ∈ t.nodes, D.isKeyNode s = false ∧ D.tauE s = n
  | .x, n, h => by simp [sgE, nodes] at h
  | .cst _, n, h => by simp [sgE, nodes] at h
  | .add a b, n, h => by
    simp only [sgE, nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases nodes_sgE a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · rcases nodes_sgE b n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inr hs, hk, he⟩
  | .mul a b, n, h => by
    simp only [sgE, nodes, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases nodes_sgE a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · rcases nodes_sgE b n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inr hs, hk, he⟩
  | .neg a, n, h => by
    simp only [sgE, nodes] at h ⊢
    exact nodes_sgE a n h
  | .inv a, n, h => by
    simp only [sgE, nodes] at h ⊢
    exact nodes_sgE a n h
  | .root m a, n, h => by
    simp only [sgE, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · rcases nodes_sgE a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · exact Or.inr ⟨.root m a, Or.inr rfl, rfl, rfl⟩
  | .atan a, n, h => by
    simp only [sgE, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · rcases nodes_sgE a n h with h | ⟨s, hs, hk, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
    · exact Or.inr ⟨.atan a, Or.inr rfl, rfl, rfl⟩
  | .exp a, n, h => by
    simp only [sgE, expImg] at h
    rcases hq : D.pureArg a with _ | q <;> rw [hq] at h
    · simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | rfl
      · rcases nodes_sgE a n h with h | ⟨s, hs, hk, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
      · exact Or.inr ⟨.exp a, Or.inr rfl, rfl, by simp [tauE, hq]⟩
    · rw [mulC_nodes] at h
      simp only [nodes, List.mem_append, List.mem_singleton, D.argE_nodes] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨.exp a, by simp [nodes], rfl, by simp [tauE, hq]⟩
  | .log a, n, h => by
    cases hc : D.keyC a with
    | some c =>
      left
      simp only [sgE, hc, keyImg] at h
      split_ifs at h with hb
      · simpa [nodes] using h
      · simpa [nodes] using h
    | none =>
      rw [D.sgE_log_none hc] at h
      simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | rfl
      · rcases nodes_sgE a n h with h | ⟨s, hs, hk, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, Or.inl hs, hk, he⟩
      · refine Or.inr ⟨.log a, Or.inr rfl, ?_, by simp [tauE, sgE, hc]⟩
        simp [isKeyNode, hc]

/-- The node of the image of a node other than a key logarithm is a node of the image. -/
lemma tauE_mem : ∀ (t : UE), ∀ s ∈ t.nodes, D.isKeyNode s = false →
    D.tauE s ∈ (D.sgE t).nodes
  | .x, s, h, _ => by cases h
  | .cst _, s, h, _ => by cases h
  | .add a b, s, h, hk => by
    simp only [sgE, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ tauE_mem a s h hk) (fun h ↦ tauE_mem b s h hk)
  | .mul a b, s, h, hk => by
    simp only [sgE, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ tauE_mem a s h hk) (fun h ↦ tauE_mem b s h hk)
  | .neg a, s, h, hk => tauE_mem a s h hk
  | .inv a, s, h, hk => tauE_mem a s h hk
  | .root m a, s, h, hk => by
    simp only [sgE, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (tauE_mem a s h hk)
    · exact Or.inr (by simp [tauE, sgE])
  | .atan a, s, h, hk => by
    simp only [sgE, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (tauE_mem a s h hk)
    · exact Or.inr (by simp [tauE, sgE])
  | .exp a, s, h, hk => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [sgE, expImg]
    rcases hq : D.pureArg a with _ | q
    · simp only [nodes, List.mem_append, List.mem_singleton]
      rcases h with h | rfl
      · exact Or.inl (tauE_mem a s h hk)
      · exact Or.inr (by simp [tauE, hq])
    · rw [mulC_nodes]
      simp only [nodes, List.mem_append, List.mem_singleton]
      rcases h with h | rfl
      · exfalso
        obtain ⟨p, c, pp, c', rfl, hpp, hc', -⟩ := D.pureArg_spec hq
        simp only [nodes, List.mem_append, List.mem_singleton, polyOf_nodes p pp hpp,
          List.not_mem_nil, false_or] at h
        rcases h with h | rfl
        · rw [D.keyC_none_of_mem h] at hc'; cases hc'
        · simp [isKeyNode, hc'] at hk
      · exact Or.inr (by simp [tauE, hq])
  | .log a, s, h, hk => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have hc := D.keyC_none_of_mem h
      rw [D.sgE_log_none hc]
      simp only [nodes, List.mem_append]
      exact Or.inl (tauE_mem a s h hk)
    · have hc := D.keyC_none hk
      rw [D.sgE_log_none hc]
      simp [nodes, tauE, sgE, hc]

/-- A key logarithm node gives the node `log b` of the image. -/
lemma logbE_mem : ∀ (t : UE), ∀ s ∈ t.nodes, D.isKeyNode s = true →
    UE.log (.cst D.b) ∈ (D.sgE t).nodes
  | .x, s, h, _ => by cases h
  | .cst _, s, h, _ => by cases h
  | .add a b, s, h, hk => by
    simp only [sgE, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ logbE_mem a s h hk) (fun h ↦ logbE_mem b s h hk)
  | .mul a b, s, h, hk => by
    simp only [sgE, nodes, List.mem_append] at h ⊢
    exact h.imp (fun h ↦ logbE_mem a s h hk) (fun h ↦ logbE_mem b s h hk)
  | .neg a, s, h, hk => logbE_mem a s h hk
  | .inv a, s, h, hk => logbE_mem a s h hk
  | .root m a, s, h, hk => by
    simp only [sgE, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (logbE_mem a s h hk)
    · simp [isKeyNode] at hk
  | .atan a, s, h, hk => by
    simp only [sgE, nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (logbE_mem a s h hk)
    · simp [isKeyNode] at hk
  | .exp a, s, h, hk => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [sgE, expImg]
    rcases hq : D.pureArg a with _ | q
    · simp only [nodes, List.mem_append, List.mem_singleton]
      rcases h with h | rfl
      · exact Or.inl (logbE_mem a s h hk)
      · simp [isKeyNode] at hk
    · rw [mulC_nodes]
      simp [nodes, D.argE_nodes]
  | .log a, s, h, hk => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have hc := D.keyC_none_of_mem h
      rw [D.sgE_log_none hc]
      simp only [nodes, List.mem_append]
      exact Or.inl (logbE_mem a s h hk)
    · have hk' : (D.keyC a).isSome = true := hk
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk'
      simp only [sgE, hc, keyImg]
      split_ifs <;> simp [nodes]

/-! ### The semantics -/

section Sem

variable {E : Type*} [Field E] [CharZero E]

/-- **The realization of the image**: `log b ↦ ∑ r ρ(log c)`, the node of the image of a node
`s` `↦ ρ(s) b^(−m)`. -/
noncomputable def rhoE (e : UE) (ρ : UE → E) (n : UE) : E :=
  if n = .log (.cst D.b) then D.lamV ρ
  else match e.nodes.find? (fun s ↦ !D.isKeyNode s && D.tauE s == n) with
    | some s => ρ s * ((D.b : ℚ) : E) ^ (-D.mE s)
    | none => 0

variable {D} {e : UE}

/-- The value of a merged exponent: `q(x) λ`. -/
lemma pure_val (hok : D.OKB e) (x : E) (ρ : UE → E) (hL : LogQ ρ e) {a : UE}
    {q : CPoly ℚ} (hq : D.pureArg a = some q) (ha : ∀ r ∈ a.nodes, r ∈ e.nodes) :
    UE.val x ρ a = P x q * D.lamV ρ := by
  obtain ⟨p, c, pp, c', rfl, hpp, hc', rfl⟩ := D.pureArg_spec hq
  obtain ⟨hca, hkc⟩ := D.keyC_spec hc'
  have hmem : UE.log c ∈ e.nodes := ha _ (by simp [nodes])
  simp only [UE.val]
  rw [polyOf_val x ρ p pp hpp, key_val hok ρ hL hmem hca hkc, P_smul]
  push_cast
  ring

lemma P_qmE (x : E) (q : CPoly ℚ) : P x (qmE q) = P x q - ((shE q : ℤ) : E) := by
  unfold qmE
  rw [P_sub, P_cst]
  push_cast
  ring

variable [Differential E]

/-- **Two merged exponentials** (`ExpHom`). -/
lemma cons_pair (hok : D.OKB e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) {s₁ s₂ : UE} (h₁ : s₁ ∈ e.nodes) (h₂ : s₂ ∈ e.nodes)
    (hp : D.pairOK s₁ s₂ = true) :
    ρ s₁ * ((D.b : ℚ) : E) ^ (-D.mE s₁) = ρ s₂ * ((D.b : ℚ) : E) ^ (-D.mE s₂) := by
  cases s₁ with
  | exp a₁ =>
    cases s₂ with
    | exp a₂ =>
      simp only [pairOK] at hp
      rcases hq₁ : D.pureArg a₁ with _ | q₁ <;> rcases hq₂ : D.pureArg a₂ with _ | q₂ <;>
        rw [hq₁, hq₂] at hp <;> simp only [Bool.false_eq_true] at hp
      have hqe : trim (qmE q₁) = trim (qmE q₂) := by simpa using hp
      have hPq : P x (qmE q₁) = P x (qmE q₂) := by
        unfold P; rw [← toPoly_trim, hqe, toPoly_trim]
      rw [P_qmE, P_qmE] at hPq
      have hv₁ := pure_val hok x ρ hL hq₁ (fun r hr ↦ nodes_sub e _ h₁ r (by simp [nodes, hr]))
      have hv₂ := pure_val hok x ρ hL hq₂ (fun r hr ↦ nodes_sub e _ h₂ r (by simp [nodes, hr]))
      set n : ℤ := shE q₁ - shE q₂ with hn
      have hb0 : ((D.b : ℚ) : E) ≠ 0 := by exact_mod_cast hok.b0.ne'
      have hsumR : ((D.tab.map fun t ↦ (UE.log (D.repOf t.1), t.2.2 * n)).map
          fun q ↦ (q.2 : E) * ρ q.1).sum = (n : E) * D.lamV ρ := by
        rw [List.map_map]
        unfold lamV
        rw [← List.sum_map_mul_left]
        congr 1
        exact List.map_congr_left fun t _ ↦ by simp only [Function.comp_apply]; push_cast; ring
      have hsumL : ([(UE.exp a₁, (1 : ℤ)), (UE.exp a₂, -1)].map
          fun q ↦ (q.2 : E) * UE.val x ρ (argOf q.1)).sum = UE.val x ρ a₁ - UE.val x ρ a₂ := by
        simp [argOf]
        ring
      have hd : P x q₁ - P x q₂ = (n : E) := by rw [hn]; push_cast; linear_combination hPq
      -- `exp(a₁)/exp(a₂) = b^n`
      have hrel := hE [(UE.exp a₁, 1), (UE.exp a₂, -1)]
        (D.tab.map fun t ↦ (UE.log (D.repOf t.1), t.2.2 * n))
        (by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨a₁, rfl, h₁⟩
          · exact ⟨a₂, rfl, h₂⟩)
        (by
          intro q hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
          exact ⟨D.repOf t.1, t.1, rfl, (hok.tab t ht).2.2.2.1, (hok.tab t ht).2.2.2.2.2,
            (hok.tab t ht).1⟩)
        (by
          rw [hsumL, hsumR, hv₁, hv₂]
          linear_combination D.lamV ρ * hd)
      have hpi : formPi (D.tab.map fun t ↦ (UE.log (D.repOf t.1), t.2.2 * n)) = D.b ^ n := by
        rw [formPi_keys hok _ (by
          intro q hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
          exact ⟨D.repOf t.1, t.1, rfl, (hok.tab t ht).2.2.2.2.2, isKey_tab ht⟩)]
        congr 1
        rw [List.map_map]
        have : (D.tab.map ((fun q : UE × ℤ ↦ D.kOf (logCv q.1) * q.2) ∘
            fun t ↦ (UE.log (D.repOf t.1), t.2.2 * n))) =
            (D.tab.map fun t ↦ (t.2.2 * t.2.1) * n) :=
          List.map_congr_left fun t ht ↦ by
            simp only [Function.comp_apply]
            rw [logCv_of (hok.tab t ht).2.2.2.2.2, kOf_tab hok ht]; ring
        rw [this, List.sum_map_mul_right, hok.bez, one_mul]
      rw [hpi] at hrel
      simp only [wprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one, zpow_neg] at hrel
      have hA₂ : ρ (.exp a₂) ≠ 0 := (hR.2.1 a₂ h₂).2
      rw [mul_inv_eq_iff_eq_mul₀ hA₂] at hrel
      push_cast at hrel
      simp only [mE, hq₁, hq₂]
      rw [hrel, hn, zpow_neg, zpow_neg, zpow_sub₀ hb0]
      field_simp
    | _ => simp [pairOK] at hp
  | _ => simp [pairOK] at hp


lemma mem_nodes_kind : ∀ {t s : UE}, s ∈ t.nodes →
    (∃ n a, s = .root n a) ∨ (∃ a, s = .exp a) ∨ (∃ a, s = .log a) ∨ (∃ a, s = .atan a)
  | .x, _, h => by cases h
  | .cst _, _, h => by cases h
  | .add a b, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_kind h
    · exact mem_nodes_kind h
  | .mul a b, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_kind h
    · exact mem_nodes_kind h
  | .neg a, s, h => mem_nodes_kind (t := a) h
  | .inv a, s, h => mem_nodes_kind (t := a) h
  | .root n a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_kind h
    · rw [List.mem_singleton.mp h]; exact Or.inl ⟨n, a, rfl⟩
  | .exp a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_kind h
    · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inl ⟨a, rfl⟩)
  | .log a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_kind h
    · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | .atan a, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact mem_nodes_kind h
    · rw [List.mem_singleton.mp h]; exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

/-- The node of the image is a node: its value is its realization. -/
lemma tauE_val (x : E) (ρ' : UE → E) {s : UE} (hk : D.isKeyNode s = false)
    (hkind : (∃ n a, s = .root n a) ∨ (∃ a, s = .exp a) ∨ (∃ a, s = .log a) ∨
      (∃ a, s = .atan a)) : UE.val x ρ' (D.tauE s) = ρ' (D.tauE s) := by
  rcases hkind with ⟨n, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rfl
  · simp only [tauE]; split <;> rfl
  · have : D.tauE (.log a) = .log (D.sgE a) := by simp [tauE, sgE, D.keyC_none hk]
    rw [this]; rfl
  · rfl

/-- The node of the image is not `log b`. -/
lemma tauE_ne (hok : D.OKB e) {s : UE} (hs : s ∈ e.nodes) (hk : D.isKeyNode s = false) :
    D.tauE s ≠ .log (.cst D.b) := by
  intro hb
  rcases mem_nodes_kind hs with ⟨n, a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp [tauE, sgE] at hb
  · simp only [tauE] at hb; split at hb <;> simp at hb
  · have hc := D.keyC_none hk
    have : D.tauE (.log a) = .log (D.sgE a) := by simp [tauE, sgE, hc]
    rw [this, UE.log.injEq] at hb
    have ha := D.sgE_eq_cst hb
    subst ha
    have := hok.keys _ D.b hs rfl
    simp [keyC, cval, this] at hc
  · simp [tauE, sgE] at hb

/-- **The realization of the node of the image**: `ρ(s) b^(−m)`. -/
lemma rhoE_tau (hok : D.OKE e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) {s : UE} (hs : s ∈ e.nodes) (hk : D.isKeyNode s = false) :
    D.rhoE e ρ (D.tauE s) = ρ s * ((D.b : ℚ) : E) ^ (-D.mE s) := by
  unfold rhoE
  rw [if_neg (tauE_ne hok.toOKB hs hk)]
  have hf : (e.nodes.find? fun s' ↦ !D.isKeyNode s' && D.tauE s' == D.tauE s).isSome := by
    rw [List.find?_isSome]; exact ⟨s, hs, by simp [hk]⟩
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hf
  have h1 := List.mem_of_find?_eq_some hs'
  have h2 := List.find?_some hs'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  rw [hs']
  rcases hok.injE s' h1 s hs h2.1 hk h2.2 with rfl | hp
  · rfl
  · exact cons_pair hok.toOKB x ρ hR hE hL h1 hs hp

/-- The image of a node other than a key logarithm has its value. -/
lemma val_node_img (hok : D.OKE e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e)
    (hE : ExpHom x ρ e) (hL : LogQ ρ e) {s : UE} (hs : s ∈ e.nodes)
    (hk : D.isKeyNode s = false) : UE.val x (D.rhoE e ρ) (D.sgE s) = ρ s := by
  have hkind := mem_nodes_kind hs
  rw [D.sgE_node hk hkind, mulC_val, tauE_val x _ hk hkind, rhoE_tau hok x ρ hR hE hL hs hk]
  have hb0 : ((D.b : ℚ) : E) ≠ 0 := by exact_mod_cast hok.b0.ne'
  push_cast
  rw [zpow_neg]
  field_simp

/-- **The values are kept.** -/
lemma valE (hok : D.OKE e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) :
    ∀ t : UE, (∀ s ∈ t.nodes, s ∈ e.nodes) → UE.val x (D.rhoE e ρ) (D.sgE t) = UE.val x ρ t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [sgE, UE.val]
    rw [valE hok x ρ hR hE hL a fun s hs ↦ h s (List.mem_append_left _ hs),
      valE hok x ρ hR hE hL b fun s hs ↦ h s (List.mem_append_right _ hs)]
  | .mul a b, h => by
    simp only [sgE, UE.val]
    rw [valE hok x ρ hR hE hL a fun s hs ↦ h s (List.mem_append_left _ hs),
      valE hok x ρ hR hE hL b fun s hs ↦ h s (List.mem_append_right _ hs)]
  | .neg a, h => by
    simp only [sgE, UE.val]
    rw [valE hok x ρ hR hE hL a h]
  | .inv a, h => by
    simp only [sgE, UE.val]
    rw [valE hok x ρ hR hE hL a h]
  | .root n a, h => val_node_img hok x ρ hR hE hL (h _ (by simp [nodes])) rfl
  | .exp a, h => val_node_img hok x ρ hR hE hL (h _ (by simp [nodes])) rfl
  | .atan a, h => val_node_img hok x ρ hR hE hL (h _ (by simp [nodes])) rfl
  | .log a, h => by
    have hs : UE.log a ∈ e.nodes := h _ (by simp [nodes])
    rcases hc : D.keyC a with _ | c
    · exact val_node_img hok x ρ hR hE hL hs (by simp [isKeyNode, hc])
    · obtain ⟨hca, hkc⟩ := D.keyC_spec hc
      have hb : D.rhoE e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rhoE]
      simp only [sgE, hc, keyImg]
      rw [show UE.val x ρ (UE.log a) = ρ (UE.log a) from rfl,
        key_val hok.toOKB ρ hL hs hca hkc]
      split_ifs with hcb
      · obtain ⟨t, ht, ht1⟩ := isKey_mem hkc
        have hk1 : D.kOf c = 1 := by
          rw [← ht1, kOf_tab hok.toOKB ht]
          exact (hok.tab t ht).2.2.2.2.1 (ht1.trans hcb)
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

/-- **The rewritten expression is realized.** -/
lemma realizesE (hok : D.OKE e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e)
    (hE : ExpHom x ρ e) (hL : LogQ ρ e) : Realizes x (D.rhoE e ρ) (D.sgE e) := by
  have hpre : ∀ n ∈ (D.sgE e).nodes, n ≠ .log (.cst D.b) →
      ∃ s ∈ e.nodes, D.isKeyNode s = false ∧ D.tauE s = n := fun n hn hb ↦
    (D.nodes_sgE e n hn).resolve_left hb
  have hV : ∀ s ∈ e.nodes, ∀ a : UE, (∀ r ∈ a.nodes, r ∈ s.nodes) →
      UE.val x (D.rhoE e ρ) (D.sgE a) = UE.val x ρ a := fun s hs a ha ↦
    valE hok x ρ hR hE hL a (fun r hr ↦ nodes_sub e s hs r (ha r hr))
  have hm0 : ∀ s, (∀ a, s ≠ .exp a) → D.mE s = 0 := by
    intro s hs
    cases s with
    | exp a => exact absurd rfl (hs a)
    | _ => rfl
  have hb0 : ((D.b : ℚ) : E) ≠ 0 := by exact_mod_cast hok.b0.ne'
  refine ⟨fun n a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun c hn hc1 ↦ ?_⟩
  · obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simp)
    obtain ⟨a, rfl, rfl⟩ := (D.tauE_inv hk he).1 n a' rfl
    rw [← he, rhoE_tau hok x ρ hR hE hL hs hk, hm0 _ (by simp), neg_zero, zpow_zero, mul_one,
      hR.1 n a hs, hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
  · obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simp)
    obtain ⟨a, rfl, hcase⟩ := (D.tauE_inv hk he).2.1 a' rfl
    rw [← he, rhoE_tau hok x ρ hR hE hL hs hk]
    have hex := hR.2.1 a hs
    rcases hcase with ⟨q, hq, rfl⟩ | ⟨hq, rfl⟩
    · -- a merged exponential: `ρ(exp a) b^(−m)`, argument `(q − m) λ`
      have hva : UE.val x ρ a = P x q * D.lamV ρ :=
        pure_val hok.toOKB x ρ hL hq (fun r hr ↦ nodes_sub e _ hs r (by simp [nodes, hr]))
      have hb : D.rhoE e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rhoE]
      have hvA : UE.val x (D.rhoE e ρ) (D.argE q) =
          (P x q - ((shE q : ℤ) : E)) * D.lamV ρ := by
        simp only [argE, UE.val]
        rw [polyT_val, P_qmE, hb]
      have hL' := lamV_deriv hok.toOKB x ρ hR
      have hcst : (((D.b : ℚ) : E) ^ (-D.mE (.exp a)))′ = 0 := by
        rw [show ((D.b : ℚ) : E) ^ (-D.mE (.exp a)) = (((D.b ^ (-D.mE (.exp a)) : ℚ)) : E) by
          push_cast; rfl, Differential.deriv_ratCast_L]
      have hsh : (((shE q : ℤ) : E))′ = 0 := by
        rw [show ((shE q : ℤ) : E) = (((shE q : ℤ) : ℚ) : E) by push_cast; rfl,
          Differential.deriv_ratCast_L]
      refine ⟨?_, mul_ne_zero hex.2 (zpow_ne_zero _ hb0)⟩
      rw [hvA, Derivation.leibniz, hcst, hex.1, hva]
      simp only [Derivation.leibniz, map_sub, hsh, hL', smul_eq_mul, mul_zero, zero_add,
        sub_zero, add_zero]
      ring
    · have hm : D.mE (.exp a) = 0 := by simp [mE, hq]
      rw [hm, neg_zero, zpow_zero, mul_one, hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
      exact hex
  · by_cases hb : UE.log a' = .log (.cst D.b)
    · obtain rfl : a' = .cst D.b := by simpa using hb
      have h1 : D.rhoE e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rhoE]
      rw [h1, lamV_deriv hok.toOKB x ρ hR]
      refine ⟨?_, ?_⟩
      · change (0 : E) = ((D.b : E))′ / (D.b : E)
        rw [Differential.deriv_ratCast_L, zero_div]
      · change ((D.b : ℚ) : E) ≠ 0
        exact hb0
    · obtain ⟨s, hs, hk, he⟩ := hpre _ hn hb
      obtain ⟨a, rfl, rfl⟩ := (D.tauE_inv hk he).2.2.1 a' rfl
      rw [← he, rhoE_tau hok x ρ hR hE hL hs hk, hm0 _ (by simp), neg_zero, zpow_zero,
        mul_one, hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
      exact hR.2.2.1 a hs
  · obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simp)
    obtain ⟨a, rfl, rfl⟩ := (D.tauE_inv hk he).2.2.2 a' rfl
    rw [← he, rhoE_tau hok x ρ hR hE hL hs hk, hm0 _ (by simp), neg_zero, zpow_zero, mul_one,
      hV _ hs a (fun r hr ↦ by simp [nodes, hr])]
    exact hR.2.2.2.1 a hs
  · have hcb : c = D.b := by
      by_contra hne
      obtain ⟨s, hs, hk, he⟩ := hpre _ hn (by simpa using hne)
      obtain ⟨a, rfl, ha⟩ := (D.tauE_inv hk he).2.2.1 _ rfl
      have := D.sgE_eq_cst ha
      subst this
      have hkey := hok.keys _ c hs rfl
      simp [isKeyNode, keyC, cval, hkey] at hk
    subst hcb
    have h1 : D.rhoE e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rhoE]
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
lemma genE (hok : D.OKE e) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) (hG : Gen Kc x ρ e) : Gen Kc x (D.rhoE e ρ) (D.sgE e) := by
  intro z
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField Kc E,
      F = adjoin Kc (insert x (D.rhoE e ρ '' {t | t ∈ (D.sgE e).nodes})) := ⟨_, rfl⟩
  rw [← hF]
  have hmem : ∀ t ∈ (D.sgE e).nodes, D.rhoE e ρ t ∈ F := fun t ht ↦ by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
  have hb0 : ((D.b : ℚ) : E) ≠ 0 := by exact_mod_cast hok.b0.ne'
  have hS : ∀ s ∈ e.nodes, ρ s ∈ (F : Set E) := by
    intro s hs
    rcases hk : D.isKeyNode s with _ | _
    · have h1 := rhoE_tau hok x ρ hR hE hL hs hk
      have h2 : ρ s = D.rhoE e ρ (D.tauE s) * (((D.b ^ D.mE s : ℚ)) : E) := by
        rw [h1]; push_cast; rw [zpow_neg]; field_simp
      rw [h2]
      refine mul_mem (hmem _ (D.tauE_mem e s hs hk)) ?_
      rw [← map_ratCast (algebraMap Kc E)]
      exact F.algebraMap_mem _
    · cases s with
      | log a =>
        have hk' : (D.keyC a).isSome = true := hk
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk'
        obtain ⟨hca, hkc⟩ := D.keyC_spec hc
        rw [key_val hok.toOKB ρ hL hs hca hkc]
        have hb : D.rhoE e ρ (.log (.cst D.b)) = D.lamV ρ := by simp [rhoE]
        refine mul_mem ?_ ?_
        · rw [← map_intCast (algebraMap Kc E)]
          exact F.algebraMap_mem _
        · rw [← hb]
          exact hmem _ (D.logbE_mem e _ hs hk)
      | _ => simp [isKeyNode] at hk
  have hxF : x ∈ (F : Set E) := by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert _ _)
  have := adjoin.mono Kc _ (F : Set E) (by
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact hxF
    · exact hS s hs) (hG z)
  exact (adjoin_le_iff.mpr le_rfl) this

end Main

end CNPlan

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The normalization theorem**: under `Realizes`, `ExpHom` and `LogQ`, `ceNorm e` has a
realization with the same value, satisfying the equations of its nodes and generating the same
field. -/
theorem ceNorm_spec (e : UE) (h : ceOK e = true) (x : E) (ρ : UE → E) (hR : Realizes x ρ e)
    (hE : ExpHom x ρ e) (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' (ceNorm e) ∧ Gen Kc x ρ' (ceNorm e) ∧
      UE.val x ρ' (ceNorm e) = UE.val x ρ e := by
  unfold ceOK at h
  split at h
  · rename_i D hD
    simp only [Bool.and_eq_true] at h
    have hok := D.okE_spec h.1.1
    have hc : ceNorm e = D.sgE e := by simp [ceNorm, hD]
    rw [hc]
    exact ⟨D.rhoE e ρ, CNPlan.realizesE hok x ρ hR hE hL, CNPlan.genE hok x ρ hR hE hL hG,
      CNPlan.valE hok x ρ hR hE hL e fun s hs ↦ hs⟩
  · cases h

end Spec

/-- The deciders on the rewritten expression, with their names. -/
def ceRun (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e' : UE) :
    Option (Bool × String) :=
  ((((((((cxDecide e').map (·, "cxDecide")).orElse fun _ ↦
    (uDecideS (srch e') e').map (·, "uDecideS")).orElse fun _ ↦
    (uDecide0 e').map (·, "uDecide0")).orElse fun _ ↦
    (rexDecide e').map (·, "rexDecide")).orElse fun _ ↦
    (rexDecideN e').map (·, "rexDecideN")).orElse fun _ ↦
    (exDecide e').map (·, "exDecide")).orElse fun _ ↦
    (ldDecide e').map (·, "ldDecide")).orElse fun _ ↦
    (epDecide e').map (·, "epDecide")

/-- **The decision with the exponentials of `p(x) log c` merged.** -/
def ceDecide (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option (Bool × String) :=
  if ceOK e then ceRun srch (ceNorm e) else none

section Dec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `ceDecide` is the decision** under `Realizes`, `ExpHom` and `LogQ`. -/
theorem ceDecide_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (nm : String) (h : ceDecide srch e = some (ans, nm))
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold ceDecide at h
  split_ifs at h with hok
  obtain ⟨ρ', hR', hG', hv⟩ := ceNorm_spec e hok x ρ hR hE hL hG
  rw [← hv]
  unfold ceRun at h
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

end Dec

end Uni
