import RischTragerBronstein.Mixed.CompleteXY

/-!
# (a249) The total decision on `where` curves read in `y`, integrands with their own nodes

`Mixed/CompleteXW.lean` (a235) gives the total decision on a curve `N(y) = eˣ M(y)` for an
integrand in `x`, `y`, `exp(j x)`. The tool also reads in the variable `u = y`

* a curve `N(y) = x M(y)` (`x` a rational function of `y`: `y³ + y = x`, `y³ + x y = 1`) with an
  integrand that has exponentials and logarithms (`exp(x) y`, `log(x) y`, `exp(x²) y`): a215's
  `EC215.xrSpecN`;
* a curve `N(y) = eˣ M(y)` with an integrand that has further nodes (`1/log x`, `exp(x²)`,
  `exp(exp x)`): a215's `EC215.ecrSpecN`.

Both theorems of a215 speak of the tree *read* and of a realization of its nodes. Here the
reading is a function of the integrand as given (`CV.rdG`), the integrand has a value of its own
(`CV.evG`: each exponential and logarithm of the input is realized by `ρ : EE → E`, for the
derivation `d/dx`, `CV.RealizesG`), and the theorems are about that value:

* **`CV.clsXr pn pm e`**, `CV.decXr`, `decXr_total`, `decXr_spec`: the curve `N(y) = x M(y)`;
* **`CV.clsExpN pn pm e`**, `CV.decExpN`, `decExpN_total`, `decExpN_spec`: the curve
  `N(y) = eˣ M(y)`; an exponential `exp(j x)`, `j` an integer, has the value `tʲ` (`t = eˣ` the
  exponential of the curve), every other exponential and every logarithm is a node.

The classes are checks on the input: the reading is injective on the nodes of the integrand
(`CV.injOK`: two different nodes are not read as the same node, so a realization of the nodes
of the input is one of the nodes read), the checks of a215 pass (`EC215.xrOKN`, `ecrOKN`, with
the Bézout pair of `CW.bez`), and the tree read is in `clsU2`. No decider runs in the class.

`ProblemV` (`Mixed/CompleteXZ.lean`) has these two kinds of problem.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup CPoly Biquad

open CX

namespace CV

/-! ### Integrands in `x`, `y` with exponential and logarithm nodes -/

/-- With the flag `b`: `j` when the expression is `j x`, `j` an integer (the exponential
`exp(j x)` is then a power of the exponential of the curve, not a node). -/
def kk (b : Bool) (a : EE) : Option ℤ := if b then CW.expK a else none

/-- **The nodes of an integrand**: its exponentials and logarithms, arguments first. -/
def nodesG (b : Bool) : EE → List EE
  | .x => []
  | .y => []
  | .cst _ => []
  | .add a c => nodesG b a ++ nodesG b c
  | .mul a c => nodesG b a ++ nodesG b c
  | .neg a => nodesG b a
  | .inv a => nodesG b a
  | .exp a =>
    match kk b a with
    | some _ => []
    | none => nodesG b a ++ [.exp a]
  | .log a => nodesG b a ++ [.log a]

/-- **The value of an integrand**: `ρ` gives the values of the nodes; with the flag, `exp(j x)`
has the value `tʲ`. -/
noncomputable def evG {M : Type*} [Field M] (b : Bool) (x y t : M) (ρ : EE → M) : EE → M
  | .x => x
  | .y => y
  | .cst c => (c : M)
  | .add a c => evG b x y t ρ a + evG b x y t ρ c
  | .mul a c => evG b x y t ρ a * evG b x y t ρ c
  | .neg a => -evG b x y t ρ a
  | .inv a => (evG b x y t ρ a)⁻¹
  | .exp a =>
    match kk b a with
    | some j => t ^ j
    | none => ρ (.exp a)
  | .log a => ρ (.log a)

/-- **The reading in `u = y`**: `x ↦ X`, `y ↦ u` (the variable), `exp(j x) ↦ Tʲ` with the flag,
the other exponentials and the logarithms kept, their arguments read. -/
def rdG (b : Bool) (X T : UE) : EE → UE
  | .x => X
  | .y => .x
  | .cst c => .cst c
  | .add a c => .add (rdG b X T a) (rdG b X T c)
  | .mul a c => .mul (rdG b X T a) (rdG b X T c)
  | .neg a => .neg (rdG b X T a)
  | .inv a => .inv (rdG b X T a)
  | .exp a =>
    match kk b a with
    | some j => CW.powZ T j
    | none => .exp (rdG b X T a)
  | .log a => .log (rdG b X T a)

variable (b : Bool) (X T : UE)

lemma nodesG_exp_none {a : EE} (hk : kk b a = none) :
    nodesG b (.exp a) = nodesG b a ++ [.exp a] := by
  simp only [nodesG, hk]

lemma nodesG_exp_some {a : EE} {j : ℤ} (hk : kk b a = some j) : nodesG b (.exp a) = [] := by
  simp only [nodesG, hk]

lemma nodesG_log (a : EE) : nodesG b (.log a) = nodesG b a ++ [.log a] := by
  simp only [nodesG]

lemma rd_exp_none {a : EE} (hk : kk b a = none) :
    rdG b X T (.exp a) = .exp (rdG b X T a) := by
  simp only [rdG, hk]

lemma rd_exp_some {a : EE} {j : ℤ} (hk : kk b a = some j) :
    rdG b X T (.exp a) = CW.powZ T j := by
  simp only [rdG, hk]

lemma rd_log (a : EE) : rdG b X T (.log a) = .log (rdG b X T a) := by
  simp only [rdG]

lemma evG_exp_none {M : Type*} [Field M] (x y t : M) (ρ : EE → M) {a : EE}
    (hk : kk b a = none) : evG b x y t ρ (.exp a) = ρ (.exp a) := by
  simp only [evG, hk]

lemma evG_exp_some {M : Type*} [Field M] (x y t : M) (ρ : EE → M) {a : EE} {j : ℤ}
    (hk : kk b a = some j) : evG b x y t ρ (.exp a) = t ^ j := by
  simp only [evG, hk]

/-- A node is an exponential that is not a power of the exponential of the curve, or a
logarithm. -/
lemma nodesG_shape : ∀ (e n : EE), n ∈ nodesG b e →
    (∃ a, n = .exp a ∧ kk b a = none) ∨ ∃ a, n = .log a
  | .x, n, h => by simp [nodesG] at h
  | .y, n, h => by simp [nodesG] at h
  | .cst _, n, h => by simp [nodesG] at h
  | .add a c, n, h => by
    simp only [nodesG, List.mem_append] at h
    rcases h with h | h
    · exact nodesG_shape a n h
    · exact nodesG_shape c n h
  | .mul a c, n, h => by
    simp only [nodesG, List.mem_append] at h
    rcases h with h | h
    · exact nodesG_shape a n h
    · exact nodesG_shape c n h
  | .neg a, n, h => by
    simp only [nodesG] at h
    exact nodesG_shape a n h
  | .inv a, n, h => by
    simp only [nodesG] at h
    exact nodesG_shape a n h
  | .exp a, n, h => by
    rcases hk : kk b a with _ | j
    · rw [nodesG_exp_none b hk, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact nodesG_shape a n h
      · exact Or.inl ⟨a, h, hk⟩
    · rw [nodesG_exp_some b hk] at h
      simp at h
  | .log a, n, h => by
    rw [nodesG_log, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact nodesG_shape a n h
    · exact Or.inr ⟨a, h⟩

/-- The nodes of a node are nodes. -/
lemma nodesG_sub : ∀ (e n : EE), n ∈ nodesG b e → ∀ m ∈ nodesG b n, m ∈ nodesG b e
  | .x, n, h, m, hm => by simp [nodesG] at h
  | .y, n, h, m, hm => by simp [nodesG] at h
  | .cst _, n, h, m, hm => by simp [nodesG] at h
  | .add a c, n, h, m, hm => by
    simp only [nodesG, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (nodesG_sub a n h m hm)
    · exact Or.inr (nodesG_sub c n h m hm)
  | .mul a c, n, h, m, hm => by
    simp only [nodesG, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (nodesG_sub a n h m hm)
    · exact Or.inr (nodesG_sub c n h m hm)
  | .neg a, n, h, m, hm => by
    simp only [nodesG] at h ⊢
    exact nodesG_sub a n h m hm
  | .inv a, n, h, m, hm => by
    simp only [nodesG] at h ⊢
    exact nodesG_sub a n h m hm
  | .exp a, n, h, m, hm => by
    rcases hk : kk b a with _ | j
    · rw [nodesG_exp_none b hk, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · rw [nodesG_exp_none b hk, List.mem_append]
        exact Or.inl (nodesG_sub a n h m hm)
      · rw [h] at hm
        exact hm
    · rw [nodesG_exp_some b hk] at h
      simp at h
  | .log a, n, h, m, hm => by
    rw [nodesG_log, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rw [nodesG_log, List.mem_append]
      exact Or.inl (nodesG_sub a n h m hm)
    · rw [h] at hm
      exact hm

lemma nodesG_arg_exp (e a : EE) (h : EE.exp a ∈ nodesG b e) :
    ∀ m ∈ nodesG b a, m ∈ nodesG b e := by
  intro m hm
  refine nodesG_sub b e _ h m ?_
  rcases nodesG_shape b e _ h with ⟨a', ha', hk⟩ | ⟨a', ha'⟩
  · cases ha'
    rw [nodesG_exp_none b hk, List.mem_append]
    exact Or.inl hm
  · cases ha'

lemma nodesG_arg_log (e a : EE) (h : EE.log a ∈ nodesG b e) :
    ∀ m ∈ nodesG b a, m ∈ nodesG b e := by
  intro m hm
  refine nodesG_sub b e _ h m ?_
  rw [nodesG_log, List.mem_append]
  exact Or.inl hm

lemma nodes_powN {T : UE} (hT : T.nodes = []) : ∀ n : ℕ, (CW.powN T n).nodes = []
  | 0 => rfl
  | n + 1 => by
    have := nodes_powN hT n
    simp only [CW.powN, UE.nodes, this, hT, List.append_nil]

lemma nodes_powZ {T : UE} (hT : T.nodes = []) : ∀ j : ℤ, (CW.powZ T j).nodes = []
  | .ofNat n => nodes_powN hT n
  | .negSucc n => by
    change (CW.powN T (n + 1)).nodes = []
    exact nodes_powN hT (n + 1)

/-- A node of the tree read is a node of `X` or the reading of a node of the integrand. -/
lemma rd_nodes (hT : T.nodes = []) : ∀ (e : EE) (s : UE), s ∈ (rdG b X T e).nodes →
    s ∈ X.nodes ∨ ∃ n ∈ nodesG b e, s = rdG b X T n
  | .x, s, h => Or.inl h
  | .y, s, h => by simp [rdG, UE.nodes] at h
  | .cst _, s, h => by simp [rdG, UE.nodes] at h
  | .add a c, s, h => by
    simp only [rdG, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · rcases rd_nodes hT a s h with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, by simp only [nodesG, List.mem_append]; exact Or.inl hn, h⟩
    · rcases rd_nodes hT c s h with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, by simp only [nodesG, List.mem_append]; exact Or.inr hn, h⟩
  | .mul a c, s, h => by
    simp only [rdG, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · rcases rd_nodes hT a s h with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, by simp only [nodesG, List.mem_append]; exact Or.inl hn, h⟩
    · rcases rd_nodes hT c s h with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, by simp only [nodesG, List.mem_append]; exact Or.inr hn, h⟩
  | .neg a, s, h => by
    simp only [rdG, UE.nodes] at h
    rcases rd_nodes hT a s h with h | ⟨n, hn, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, by simp only [nodesG]; exact hn, h⟩
  | .inv a, s, h => by
    simp only [rdG, UE.nodes] at h
    rcases rd_nodes hT a s h with h | ⟨n, hn, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, by simp only [nodesG]; exact hn, h⟩
  | .exp a, s, h => by
    rcases hk : kk b a with _ | j
    · rw [rd_exp_none b X T hk] at h
      simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · rcases rd_nodes hT a s h with h | ⟨n, hn, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨n, ?_, h⟩
          rw [nodesG_exp_none b hk, List.mem_append]
          exact Or.inl hn
      · refine Or.inr ⟨.exp a, ?_, ?_⟩
        · rw [nodesG_exp_none b hk, List.mem_append, List.mem_singleton]
          exact Or.inr rfl
        · rw [rd_exp_none b X T hk]
          exact h
    · rw [rd_exp_some b X T hk, nodes_powZ hT j] at h
      simp at h
  | .log a, s, h => by
    rw [rd_log] at h
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rcases rd_nodes hT a s h with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨n, ?_, h⟩
        rw [nodesG_log, List.mem_append]
        exact Or.inl hn
    · refine Or.inr ⟨.log a, ?_, ?_⟩
      · rw [nodesG_log, List.mem_append, List.mem_singleton]
        exact Or.inr rfl
      · rw [rd_log]
        exact h

/-- The reading of a node of the integrand is a node of the tree read. -/
lemma nodes_rd : ∀ (e n : EE), n ∈ nodesG b e → rdG b X T n ∈ (rdG b X T e).nodes
  | .x, n, h => by simp [nodesG] at h
  | .y, n, h => by simp [nodesG] at h
  | .cst _, n, h => by simp [nodesG] at h
  | .add a c, n, h => by
    simp only [nodesG, List.mem_append] at h
    simp only [rdG, UE.nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (nodes_rd a n h)
    · exact Or.inr (nodes_rd c n h)
  | .mul a c, n, h => by
    simp only [nodesG, List.mem_append] at h
    simp only [rdG, UE.nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (nodes_rd a n h)
    · exact Or.inr (nodes_rd c n h)
  | .neg a, n, h => by
    simp only [nodesG] at h
    simp only [rdG, UE.nodes]
    exact nodes_rd a n h
  | .inv a, n, h => by
    simp only [nodesG] at h
    simp only [rdG, UE.nodes]
    exact nodes_rd a n h
  | .exp a, n, h => by
    rcases hk : kk b a with _ | j
    · rw [nodesG_exp_none b hk, List.mem_append, List.mem_singleton] at h
      rw [rd_exp_none b X T hk]
      simp only [UE.nodes, List.mem_append, List.mem_singleton]
      rcases h with h | h
      · exact Or.inl (nodes_rd a n h)
      · rw [h, rd_exp_none b X T hk]
        exact Or.inr rfl
    · rw [nodesG_exp_some b hk] at h
      simp at h
  | .log a, n, h => by
    rw [nodesG_log, List.mem_append, List.mem_singleton] at h
    rw [rd_log]
    simp only [UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | h
    · exact Or.inl (nodes_rd a n h)
    · rw [h, rd_log]
      exact Or.inr rfl

/-- A reading equal to a constant other than `1` is the reading of that constant. -/
lemma rd_eq_cst (hXc : ∀ c, X ≠ .cst c) : ∀ (a : EE) (c : ℚ), rdG b X T a = .cst c → c ≠ 1 →
    a = .cst c
  | .x, c, h, _ => absurd h (hXc c)
  | .y, c, h, _ => by
    have h' : UE.x = UE.cst c := h
    cases h'
  | .cst c', c, h, _ => by
    have h' : UE.cst c' = UE.cst c := h
    cases h'
    rfl
  | .add a d, c, h, _ => by
    have h' : UE.add (rdG b X T a) (rdG b X T d) = UE.cst c := h
    cases h'
  | .mul a d, c, h, _ => by
    have h' : UE.mul (rdG b X T a) (rdG b X T d) = UE.cst c := h
    cases h'
  | .neg a, c, h, _ => by
    have h' : UE.neg (rdG b X T a) = UE.cst c := h
    cases h'
  | .inv a, c, h, _ => by
    have h' : UE.inv (rdG b X T a) = UE.cst c := h
    cases h'
  | .exp a, c, h, hc => by
    rcases hk : kk b a with _ | j
    · rw [rd_exp_none b X T hk] at h
      cases h
    · rw [rd_exp_some b X T hk] at h
      exfalso
      rcases j with n | n
      · rcases n with _ | n
        · have h' : UE.cst 1 = UE.cst c := h
          cases h'
          exact hc rfl
        · have h' : UE.mul (CW.powN T n) T = UE.cst c := h
          cases h'
      · have h' : UE.inv (CW.powN T (n + 1)) = UE.cst c := h
        cases h'
  | .log a, c, h, _ => by
    rw [rd_log] at h
    cases h

/-! ### The realization of the nodes read -/

/-- **The reading is injective on the nodes of the integrand**, and reads none of them as a node
of `X`. -/
def injOK (e : EE) : Bool :=
  ((nodesG b e).all fun n ↦ (nodesG b e).all fun m ↦
    decide (rdG b X T n = rdG b X T m → n = m)) &&
  (nodesG b e).all fun n ↦ decide (rdG b X T n ∉ X.nodes)

/-- The values of the nodes read: that of the node of the integrand read as `u`, `ρX u` when
there is none. -/
noncomputable def rhoU {F : Type*} (ρ : EE → F) (ρX : UE → F) (e : EE) : UE → F := fun u ↦
  match (nodesG b e).find? (fun n ↦ decide (rdG b X T n = u)) with
  | some n => ρ n
  | none => ρX u

lemma rhoU_node {F : Type*} (ρ : EE → F) (ρX : UE → F) {e : EE} (h : injOK b X T e = true)
    (n : EE) (hn : n ∈ nodesG b e) : rhoU b X T ρ ρX e (rdG b X T n) = ρ n := by
  simp only [injOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold rhoU
  rcases hf : (nodesG b e).find? (fun m ↦ decide (rdG b X T m = rdG b X T n)) with _ | m
  · exfalso
    have h0 := List.find?_eq_none.mp hf n hn
    simp at h0
  · have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have hmn : m = n := h.1 m hm n hn hp
    simp only [hmn]

lemma rhoU_X {F : Type*} (ρ : EE → F) (ρX : UE → F) {e : EE} (h : injOK b X T e = true)
    (s : UE) (hs : s ∈ X.nodes) : rhoU b X T ρ ρX e s = ρX s := by
  simp only [injOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold rhoU
  rcases hf : (nodesG b e).find? (fun m ↦ decide (rdG b X T m = s)) with _ | m
  · rfl
  · exfalso
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    exact h.2 m hm (hp ▸ hs)

section Val

variable {F : Type*} [Field F] [CharZero F]

/-- **The value of the tree read is the value of the integrand**, when `X` has the value `x`,
`T` the value `t` and each node read the value of the node of the integrand. -/
lemma val_rdG (x y t : F) (ρ : EE → F) (ρ' : UE → F) (hX : UE.val y ρ' X = x)
    (hT : UE.val y ρ' T = t) :
    ∀ e : EE, (∀ n ∈ nodesG b e, ρ' (rdG b X T n) = ρ n) →
      UE.val y ρ' (rdG b X T e) = evG b x y t ρ e
  | .x, _ => by simp only [rdG, evG, hX]
  | .y, _ => by simp only [rdG, evG, UE.val]
  | .cst c, _ => by simp only [rdG, evG, UE.val]
  | .add a c, h => by
    have ha := val_rdG x y t ρ ρ' hX hT a
      (fun n hn ↦ h n (by simp only [nodesG, List.mem_append]; exact Or.inl hn))
    have hc := val_rdG x y t ρ ρ' hX hT c
      (fun n hn ↦ h n (by simp only [nodesG, List.mem_append]; exact Or.inr hn))
    simp only [rdG, evG, UE.val, ha, hc]
  | .mul a c, h => by
    have ha := val_rdG x y t ρ ρ' hX hT a
      (fun n hn ↦ h n (by simp only [nodesG, List.mem_append]; exact Or.inl hn))
    have hc := val_rdG x y t ρ ρ' hX hT c
      (fun n hn ↦ h n (by simp only [nodesG, List.mem_append]; exact Or.inr hn))
    simp only [rdG, evG, UE.val, ha, hc]
  | .neg a, h => by
    have ha := val_rdG x y t ρ ρ' hX hT a (fun n hn ↦ h n (by simp only [nodesG]; exact hn))
    simp only [rdG, evG, UE.val, ha]
  | .inv a, h => by
    have ha := val_rdG x y t ρ ρ' hX hT a (fun n hn ↦ h n (by simp only [nodesG]; exact hn))
    simp only [rdG, evG, UE.val, ha]
  | .exp a, h => by
    rcases hk : kk b a with _ | j
    · have h1 := h (.exp a) (by
        rw [nodesG_exp_none b hk, List.mem_append, List.mem_singleton]
        exact Or.inr rfl)
      rw [rd_exp_none b X T hk] at h1
      rw [rd_exp_none b X T hk, evG_exp_none b x y t ρ hk, ← h1]
      rfl
    · rw [rd_exp_some b X T hk, evG_exp_some b x y t ρ hk, CW.val_powZ, hT]
  | .log a, h => by
    have h1 := h (.log a) (by
      rw [nodesG_log, List.mem_append, List.mem_singleton]
      exact Or.inr rfl)
    rw [rd_log] at h1
    rw [rd_log]
    exact h1

end Val

section Real

variable {F : Type} [Field F] [CharZero F] [Differential F]

/-- **`ρ` realizes the nodes of the integrand** (for the derivation of the model, `d/dx`): an
exponential, a logarithm of the value of the argument; the logarithm of a rational constant other
than `1` is transcendental over `ℚ` (the clause of `UE.Realizes`). -/
def RealizesG (x y t : F) (ρ : EE → F) (e : EE) : Prop :=
  (∀ a, EE.exp a ∈ nodesG b e →
    (ρ (.exp a))′ = (evG b x y t ρ a)′ * ρ (.exp a) ∧ ρ (.exp a) ≠ 0) ∧
  (∀ a, EE.log a ∈ nodesG b e →
    (ρ (.log a))′ = (evG b x y t ρ a)′ / evG b x y t ρ a ∧ evG b x y t ρ a ≠ 0) ∧
  (∀ c : ℚ, EE.log (.cst c) ∈ nodesG b e → c ≠ 1 →
    ∀ Q : ℚ[X], Q ≠ 0 → Q.eval₂ (algebraMap ℚ F) (ρ (.log (.cst c))) ≠ 0)

lemma realizes_nil (y : F) (ρ' : UE → F) (w : UE) (h : w.nodes = []) : UE.Realizes y ρ' w := by
  simp [UE.Realizes, h]

/-- **A realization of the nodes of the integrand is one of the nodes of the tree read**, for
the same derivation. -/
lemma realizes_rd (x y t : F) (ρ : EE → F) (ρ' : UE → F) (e : EE)
    (hXc : ∀ c, X ≠ .cst c) (hXv : UE.val y ρ' X = x) (hTv : UE.val y ρ' T = t)
    (hρ : ∀ n ∈ nodesG b e, ρ' (rdG b X T n) = ρ n)
    (hX : UE.Realizes y ρ' X) (hR : RealizesG b x y t ρ e)
    (w : UE) (hw : ∀ s ∈ w.nodes, s ∈ X.nodes ∨ ∃ n ∈ nodesG b e, s = rdG b X T n) :
    UE.Realizes y ρ' w := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX
  obtain ⟨r2, r3, r5⟩ := hR
  have hval : ∀ a, (∀ m ∈ nodesG b a, m ∈ nodesG b e) →
      UE.val y ρ' (rdG b X T a) = evG b x y t ρ a :=
    fun a ha ↦ val_rdG b X T x y t ρ ρ' hXv hTv a (fun n hn ↦ hρ n (ha n hn))
  refine ⟨fun k a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun c hm hc ↦ ?_⟩
  · rcases hw _ hm with h | ⟨n, hn, h⟩
    · exact x1 k a h
    · exfalso
      rcases nodesG_shape b e n hn with ⟨a', rfl, hk⟩ | ⟨a', rfl⟩
      · rw [rd_exp_none b X T hk] at h
        cases h
      · rw [rd_log] at h
        cases h
  · rcases hw _ hm with h | ⟨n, hn, h⟩
    · exact x2 a h
    · rcases nodesG_shape b e n hn with ⟨a', rfl, hk⟩ | ⟨a', rfl⟩
      · have hr := hρ _ hn
        rw [rd_exp_none b X T hk] at hr h
        have ha : a = rdG b X T a' := by injection h
        rw [ha, hr, hval a' (nodesG_arg_exp b e a' hn)]
        exact r2 a' hn
      · rw [rd_log] at h
        cases h
  · rcases hw _ hm with h | ⟨n, hn, h⟩
    · exact x3 a h
    · rcases nodesG_shape b e n hn with ⟨a', rfl, hk⟩ | ⟨a', rfl⟩
      · rw [rd_exp_none b X T hk] at h
        cases h
      · have hr := hρ _ hn
        rw [rd_log] at hr h
        have ha : a = rdG b X T a' := by injection h
        rw [ha, hr, hval a' (nodesG_arg_log b e a' hn)]
        exact r3 a' hn
  · rcases hw _ hm with h | ⟨n, hn, h⟩
    · exact x4 a h
    · exfalso
      rcases nodesG_shape b e n hn with ⟨a', rfl, hk⟩ | ⟨a', rfl⟩
      · rw [rd_exp_none b X T hk] at h
        cases h
      · rw [rd_log] at h
        cases h
  · rcases hw _ hm with h | ⟨n, hn, h⟩
    · exact x5 c h hc
    · rcases nodesG_shape b e n hn with ⟨a', rfl, hk⟩ | ⟨a', rfl⟩
      · rw [rd_exp_none b X T hk] at h
        cases h
      · rw [rd_log] at h
        have h' : UE.cst c = rdG b X T a' := by injection h
        have ha' : a' = .cst c := rd_eq_cst b X T hXc a' c h'.symm hc
        subst ha'
        have hr := hρ _ hn
        rw [rd_log] at hr
        have hr' : ρ' (UE.log (UE.cst c)) = ρ (EE.log (EE.cst c)) := hr
        intro Q hQ
        rw [hr']
        exact r5 c hn hc Q hQ

end Real

/-! ### A curve `N(y) = x M(y)` -/

/-- The read integrand times `dx/du = W/M²`. -/
def xTree (pn pm : CPoly ℚ) (g : UE) : UE :=
  .mul g (.mul (HP.cUE (EC215.wronsk pn pm)) (.inv (HP.cUE (CPoly.mul pm pm))))

/-- The reading of an integrand on the curve `N(y) = x M(y)`: `x ↦ N(u)/M(u)`, `y ↦ u`. -/
def rdXr (pn pm : CPoly ℚ) (e : EE) : UE := rdG false (CW.aOf pn pm) (.cst 0) e

/-- The checks of the reading: it is injective on the nodes, and `EC215.xrOKN` passes with the
Bézout pair of `CW.bez`. -/
def okXr (pn pm : CPoly ℚ) (e : EE) : Bool :=
  injOK false (CW.aOf pn pm) (.cst 0) e &&
  EC215.xrOKN pn pm (CW.bez pn pm).1 (CW.bez pn pm).2 1 (xTree pn pm (rdXr pn pm e))

/-- **The class of the curve `N(y) = x M(y)`**: the checks of the reading, and the read integrand
times `W/M²` in the class `clsU2` of the total decider. -/
def clsXr (pn pm : CPoly ℚ) (e : EE) : Bool :=
  okXr pn pm e && clsU2 (xTree pn pm (rdXr pn pm e))

/-- The total decider on the reading. -/
def decXr (pn pm : CPoly ℚ) (e : EE) : Option Bool :=
  if okXr pn pm e = true then decU2 (xTree pn pm (rdXr pn pm e)) else none

/-- **An answer exists on the class.** -/
theorem decXr_total (pn pm : CPoly ℚ) (e : EE) (h : clsXr pn pm e = true) :
    (decXr pn pm e).isSome = true := by
  unfold clsXr at h
  rw [Bool.and_eq_true] at h
  unfold decXr
  rw [if_pos h.1]
  exact decU2_total _ h.2

lemma aOf_nodes (pn pm : CPoly ℚ) : (CW.aOf pn pm).nodes = [] := by
  simp only [CW.aOf, UE.nodes, HP.nodes_cUE, List.append_nil]

lemma aOf_ne_cst (pn pm : CPoly ℚ) (c : ℚ) : CW.aOf pn pm ≠ .cst c := by
  intro h
  have h' : UE.mul (HP.cUE pn) (.inv (HP.cUE pm)) = UE.cst c := h
  cases h'

lemma xTree_nodes (pn pm : CPoly ℚ) (g : UE) : (xTree pn pm g).nodes = g.nodes := by
  simp only [xTree, UE.nodes, HP.nodes_cUE, List.append_nil]

lemma expTree_nodes (pn pm : CPoly ℚ) (g : UE) : (CW.expTree pn pm g).nodes = g.nodes := by
  simp only [CW.expTree, UE.nodes, HP.nodes_cUE, List.append_nil]

/-- `M(y) ≠ 0` on the curve, by the Bézout identity. -/
lemma pm_ne_zero {E : Type} [Field E] [CharZero E] [Differential E] (pn pm ca cb : CPoly ℚ) (y s : E)
    (hbz : isZero (CPoly.sub (CPoly.add (CPoly.mul ca pn) (CPoly.mul cb pm)) [1]) = true)
    (hy : P y pn = s * P y pm) : P y pm ≠ 0 := by
  have hbez : P y ca * P y pn + P y cb * P y pm = 1 := by
    rw [← P_mul, ← P_mul, ← P_add, EC197.P_eq_of_isZero_sub y hbz, P_one]
  intro h0
  have hn : P y pn = 0 := by rw [hy, h0, mul_zero]
  rw [hn, h0] at hbez
  simp at hbez

/-- **Every answer is the decision on the curve**: in every differential field `E` generated over
its constants `Kc` by `x` (`x′ = 1`), a root `y` of `N(y) = x M(y)` and the values of the nodes of
the integrand, for every realization `ρ` of these nodes. -/
theorem decXr_spec (pn pm : CPoly ℚ) (e : EE) (ans : Bool) (h : decXr pn pm e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (ρ : EE → E) (hx : x′ = 1) (hy : P y pn = x * P y pm)
    (hR : RealizesG false x y 0 ρ e)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x (insert y (ρ '' {n | n ∈ nodesG false e})))) :
    ans = true ↔ HasElementaryIntegral (evG false x y 0 ρ e) := by
  unfold decXr at h
  split_ifs at h with hok
  unfold okXr at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hinj, hxr⟩ := hok
  have hbz : isZero (CPoly.sub (CPoly.add (CPoly.mul (CW.bez pn pm).1 pn)
      (CPoly.mul (CW.bez pn pm).2 pm)) [1]) = true := by
    have h' := hxr
    simp only [EC215.xrOKN, Bool.and_eq_true] at h'
    exact h'.2
  have hpm0 : P y pm ≠ 0 := pm_ne_zero pn pm _ _ y x hbz hy
  have hxe : x = P y pn / P y pm := eq_div_of_mul_eq hpm0 hy.symm
  let ρ' : UE → E := rhoU false (CW.aOf pn pm) (.cst 0) ρ (fun _ ↦ 0) e
  have hXv : UE.val y ρ' (CW.aOf pn pm) = x := by
    simp only [CW.aOf, UE.val, HP.val_cUE]
    rw [hy, mul_inv_cancel_right₀ hpm0]
  have hTv : UE.val y ρ' (.cst 0) = (0 : E) := by simp [UE.val]
  have hρ : ∀ n ∈ nodesG false e, ρ' (rdG false (CW.aOf pn pm) (.cst 0) n) = ρ n :=
    fun n hn ↦ rhoU_node false _ _ ρ _ hinj n hn
  have hw : ∀ s ∈ (xTree pn pm (rdXr pn pm e)).nodes, s ∈ (CW.aOf pn pm).nodes ∨
      ∃ n ∈ nodesG false e, s = rdG false (CW.aOf pn pm) (.cst 0) n := by
    intro s hs
    rw [xTree_nodes] at hs
    exact rd_nodes false _ _ rfl e s hs
  have hR' : UE.Realizes y ρ' (xTree pn pm (rdXr pn pm e)) :=
    realizes_rd false _ _ x y 0 ρ ρ' e (aOf_ne_cst pn pm) hXv hTv hρ
      (realizes_nil y ρ' _ (aOf_nodes pn pm)) hR _ hw
  have hG' : UE.Gen Kc y ρ' (xTree pn pm (rdXr pn pm e)) := by
    intro z
    have hyF : y ∈ adjoin Kc (insert y (ρ' '' {t | t ∈ (xTree pn pm (rdXr pn pm e)).nodes})) :=
      subset_adjoin Kc _ (Set.mem_insert _ _)
    have hle : adjoin Kc (insert x (insert y (ρ '' {n | n ∈ nodesG false e}))) ≤
        adjoin Kc (insert y (ρ' '' {t | t ∈ (xTree pn pm (rdXr pn pm e)).nodes})) := by
      refine adjoin_le_iff.mpr ?_
      intro v hv
      rcases hv with hv | hv | ⟨n, hn, hv⟩
      · rw [hv, hxe]
        exact div_mem (EC197.P_mem_adjoin _ y hyF pn) (EC197.P_mem_adjoin _ y hyF pm)
      · rw [hv]
        exact hyF
      · refine subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨_, ?_, (hρ n hn).trans hv⟩)
        change _ ∈ (xTree pn pm (rdXr pn pm e)).nodes
        rw [xTree_nodes]
        exact nodes_rd false _ _ e n hn
    exact hle (hG z)
  have key := EC215.xrSpecN decU2_ok pn pm (CW.bez pn pm).1 (CW.bez pn pm).2 1 (rdXr pn pm e)
    (HP.cUE (EC215.wronsk pn pm)) (HP.cUE (CPoly.mul pm pm)) ans hxr h Kc E hC hconst x y ρ'
    hx hy hR' hG'
  rw [key]
  have hval := val_rdG false (CW.aOf pn pm) (.cst 0) x y 0 ρ ρ' hXv hTv e hρ
  change HasElementaryIntegral (UE.val y ρ' (rdG false (CW.aOf pn pm) (.cst 0) e)) ↔ _
  rw [hval]

/-! ### A curve `N(y) = eˣ M(y)`, an integrand with further nodes -/

/-- The reading of an integrand on the curve `N(y) = eˣ M(y)`: `x ↦ log(N(u)/M(u))`,
`exp(j x) ↦ (N(u)/M(u))ʲ`, `y ↦ u`. -/
def rdEN (pn pm : CPoly ℚ) (e : EE) : UE :=
  rdG true (.log (CW.aOf pn pm)) (CW.aOf pn pm) e

/-- The checks of the reading: it is injective on the nodes and reads none of them as
`log(N/M)`, and `EC215.ecrOKN` passes with the Bézout pair of `CW.bez`. -/
def okEN (pn pm : CPoly ℚ) (e : EE) : Bool :=
  injOK true (.log (CW.aOf pn pm)) (CW.aOf pn pm) e &&
  EC215.ecrOKN pn pm (CW.bez pn pm).1 (CW.bez pn pm).2 1 (CW.aOf pn pm)
    (CW.expTree pn pm (rdEN pn pm e))

/-- **The class of the curve `N(y) = eˣ M(y)`, integrands with further nodes**: the checks of
the reading, and the read integrand times `W/(N M)` in the class `clsU2`. -/
def clsExpN (pn pm : CPoly ℚ) (e : EE) : Bool :=
  okEN pn pm e && clsU2 (CW.expTree pn pm (rdEN pn pm e))

/-- The total decider on the reading. -/
def decExpN (pn pm : CPoly ℚ) (e : EE) : Option Bool :=
  if okEN pn pm e = true then decU2 (CW.expTree pn pm (rdEN pn pm e)) else none

/-- **An answer exists on the class.** -/
theorem decExpN_total (pn pm : CPoly ℚ) (e : EE) (h : clsExpN pn pm e = true) :
    (decExpN pn pm e).isSome = true := by
  unfold clsExpN at h
  rw [Bool.and_eq_true] at h
  unfold decExpN
  rw [if_pos h.1]
  exact decU2_total _ h.2

set_option maxHeartbeats 800000 in
-- the realization of the node `log(N/M)` and the field generated
/-- **Every answer is the decision on the curve**: in every differential field `E` generated over
its constants `Kc` by `x` (`x′ = 1`), `t = eˣ` (`t′ = t`, `t ≠ 0`), a root `y` of
`N(y) = t M(y)` and the values of the nodes of the integrand, for every realization `ρ` of these
nodes; `exp(j x)` has the value `tʲ`. -/
theorem decExpN_spec (pn pm : CPoly ℚ) (e : EE) (ans : Bool) (h : decExpN pn pm e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x t y : E) (ρ : EE → E) (hx : x′ = 1) (ht : t′ = t) (ht0 : t ≠ 0)
    (hy : P y pn = t * P y pm) (hR : RealizesG true x y t ρ e)
    (hG : ∀ z : E, z ∈ adjoin Kc
      (insert x (insert t (insert y (ρ '' {n | n ∈ nodesG true e}))))) :
    ans = true ↔ HasElementaryIntegral (evG true x y t ρ e) := by
  unfold decExpN at h
  split_ifs at h with hok
  unfold okEN at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hinj, hec⟩ := hok
  have hbz : isZero (CPoly.sub (CPoly.add (CPoly.mul (CW.bez pn pm).1 pn)
      (CPoly.mul (CW.bez pn pm).2 pm)) [1]) = true := by
    have h' := hec
    simp only [EC215.ecrOKN, Bool.and_eq_true] at h'
    exact h'.1.2
  have hpm0 : P y pm ≠ 0 := pm_ne_zero pn pm _ _ y t hbz hy
  have hte : t = P y pn / P y pm := eq_div_of_mul_eq hpm0 hy.symm
  let ρ' : UE → E := rhoU true (.log (CW.aOf pn pm)) (CW.aOf pn pm) ρ (fun _ ↦ x) e
  have hLn : (UE.log (CW.aOf pn pm)).nodes = [UE.log (CW.aOf pn pm)] := by
    simp only [UE.nodes, aOf_nodes, List.nil_append]
  have hL : ρ' (.log (CW.aOf pn pm)) = x :=
    rhoU_X true _ _ ρ _ hinj _ (by rw [hLn]; exact List.mem_singleton.mpr rfl)
  have hTv : UE.val y ρ' (CW.aOf pn pm) = t := by
    simp only [CW.aOf, UE.val, HP.val_cUE]
    rw [hy, mul_inv_cancel_right₀ hpm0]
  have hXv : UE.val y ρ' (.log (CW.aOf pn pm)) = x := hL
  have hρ : ∀ n ∈ nodesG true e,
      ρ' (rdG true (.log (CW.aOf pn pm)) (CW.aOf pn pm) n) = ρ n :=
    fun n hn ↦ rhoU_node true _ _ ρ _ hinj n hn
  have hXR : UE.Realizes y ρ' (.log (CW.aOf pn pm)) := by
    refine ⟨fun k a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun c hm hc ↦ ?_⟩
    · rw [hLn, List.mem_singleton] at hm
      cases hm
    · rw [hLn, List.mem_singleton] at hm
      cases hm
    · rw [hLn, List.mem_singleton] at hm
      have ha : a = CW.aOf pn pm := by injection hm
      rw [ha, hL, hTv, hx, ht, div_self ht0]
      exact ⟨rfl, ht0⟩
    · rw [hLn, List.mem_singleton] at hm
      cases hm
    · rw [hLn, List.mem_singleton] at hm
      have ha : UE.cst c = CW.aOf pn pm := by injection hm
      exact absurd ha.symm (aOf_ne_cst pn pm c)
  set W : UE := .add (CW.expTree pn pm (rdEN pn pm e)) (zsum [.log (CW.aOf pn pm)]) with hW
  have hWn : ∀ s, s ∈ W.nodes ↔ s ∈ (rdEN pn pm e).nodes ∨ s = .log (CW.aOf pn pm) := by
    intro s
    simp only [hW, zsum, UE.nodes, expTree_nodes, aOf_nodes, List.mem_append,
      List.nil_append, List.mem_singleton]
  have hw : ∀ s ∈ W.nodes, s ∈ (UE.log (CW.aOf pn pm)).nodes ∨
      ∃ n ∈ nodesG true e, s = rdG true (.log (CW.aOf pn pm)) (CW.aOf pn pm) n := by
    intro s hs
    rcases (hWn s).mp hs with hs | hs
    · exact rd_nodes true _ _ (aOf_nodes pn pm) e s hs
    · exact Or.inl (by rw [hLn, hs]; exact List.mem_singleton.mpr rfl)
  have hR' : UE.Realizes y ρ' W :=
    realizes_rd true _ _ x y t ρ ρ' e (fun c hc ↦ by cases hc) hXv hTv hρ hXR hR _ hw
  have hG' : UE.Gen Kc y ρ' W := by
    intro z
    have hyF : y ∈ adjoin Kc (insert y (ρ' '' {s | s ∈ W.nodes})) :=
      subset_adjoin Kc _ (Set.mem_insert _ _)
    have hle : adjoin Kc (insert x (insert t (insert y (ρ '' {n | n ∈ nodesG true e})))) ≤
        adjoin Kc (insert y (ρ' '' {s | s ∈ W.nodes})) := by
      refine adjoin_le_iff.mpr ?_
      intro v hv
      rcases hv with hv | hv | hv | ⟨n, hn, hv⟩
      · refine subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨_, ?_, hL.trans hv.symm⟩)
        exact (hWn _).mpr (Or.inr rfl)
      · rw [hv, hte]
        exact div_mem (EC197.P_mem_adjoin _ y hyF pn) (EC197.P_mem_adjoin _ y hyF pm)
      · rw [hv]
        exact hyF
      · refine subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨_, ?_, (hρ n hn).trans hv⟩)
        exact (hWn _).mpr (Or.inl (nodes_rd true _ _ e n hn))
    exact hle (hG z)
  have key := EC215.ecrSpecN decU2_ok pn pm (CW.bez pn pm).1 (CW.bez pn pm).2 1 (CW.aOf pn pm)
    (rdEN pn pm e) (HP.cUE (EC215.wronsk pn pm)) (HP.cUE (CPoly.mul pn pm)) ans hec h Kc E hC
    hconst t y ρ' ht ht0 hy hR' hG'
  rw [key]
  have hval := val_rdG true (.log (CW.aOf pn pm)) (CW.aOf pn pm) x y t ρ ρ' hXv hTv e hρ
  change HasElementaryIntegral (UE.val y ρ' (rdG true (.log (CW.aOf pn pm)) (CW.aOf pn pm) e)) ↔ _
  rw [hval]

end CV

end Uni
