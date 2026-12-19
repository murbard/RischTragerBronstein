import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# A sum with an elementary part: the rest decides (a183)

Survey174 n235: `F′ + log(log x)` where `F′` and `log(log x)` share the node `log x`. The parts
of such a sum have a common node, so they are not decided in fields without a common generator
(`termwiseRef`), and neither part contains all the nodes of the sum (a179's `a179SplitText`).
What is true in general: if the part `f` has an elementary integral over the field of the sum,
then `f + h` has one iff `h` has one; and a decision for a part in the field of its own nodes is
a decision in the field of the sum, the other nodes being put back one at a time
(`Uni.zsum_spec`: each an exponential, a logarithm, an arctangent or a root of an element of the
field before it).

* `splitM`: the top-level summands of an expression distributed into two parts by a mask (a
  proposal: any mask is correct).
* `exactSplit D₁ D m`: the first part decided "elementary" by `D₁` in the field of its own
  nodes, the second part decided by `D` in the field of its own nodes; the answer of `D`.
* **`exactSplit_ok : UOK D₁ → UOK D → UOK (exactSplit D₁ D m)`**, and `exactSplitL_ok` for a list
  of masks tried in turn.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Differential

namespace Uni

namespace ES

/-- The sum of two optional parts. -/
def addO : Option UE → Option UE → Option UE
  | none, b => b
  | some a, none => some a
  | some a, some b => some (.add a b)

/-- An optional part as an expression (`0` when absent). -/
def ovU (o : Option UE) : UE := o.getD (.cst 0)

/-- A summand to the first part (`true`) or to the second (`false`, or the mask exhausted). -/
def leafM (t : UE) : List Bool → Option UE × Option UE × List Bool
  | true :: m => (some t, none, m)
  | false :: m => (none, some t, m)
  | [] => (none, some t, [])

/-- **The top-level summands distributed by the mask** (in the order of the sum): the first
part, the second part, the rest of the mask. -/
def splitM : UE → List Bool → Option UE × Option UE × List Bool
  | .add a b, m =>
    let r1 := splitM a m
    let r2 := splitM b r1.2.2
    (addO r1.1 r2.1, addO r1.2.1 r2.2.1, r2.2.2)
  | .x, m => leafM .x m
  | .cst q, m => leafM (.cst q) m
  | .mul a b, m => leafM (.mul a b) m
  | .neg a, m => leafM (.neg a) m
  | .inv a, m => leafM (.inv a) m
  | .root n a, m => leafM (.root n a) m
  | .exp a, m => leafM (.exp a) m
  | .log a, m => leafM (.log a) m
  | .atan a, m => leafM (.atan a) m

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma addO_val (a b : Option UE) :
    UE.val x ρ (ovU (addO a b)) = UE.val x ρ (ovU a) + UE.val x ρ (ovU b) := by
  cases a <;> cases b <;> simp [addO, ovU, UE.val]

lemma leafM_val (t : UE) (m : List Bool) :
    UE.val x ρ (ovU (leafM t m).1) + UE.val x ρ (ovU (leafM t m).2.1) = UE.val x ρ t := by
  rcases m with _ | ⟨b, m⟩
  · simp [leafM, ovU, UE.val]
  · cases b <;> simp [leafM, ovU, UE.val]

/-- **The two parts add up to the expression.** -/
lemma splitM_val : ∀ (e : UE) (m : List Bool),
    UE.val x ρ (ovU (splitM e m).1) + UE.val x ρ (ovU (splitM e m).2.1) = UE.val x ρ e
  | .add a b, m => by
    have h1 := splitM_val a m
    have h2 := splitM_val b (splitM a m).2.2
    simp only [splitM, addO_val, UE.val]
    rw [← h1, ← h2]
    ring
  | .x, m => leafM_val x ρ _ m
  | .cst _, m => leafM_val x ρ _ m
  | .mul _ _, m => leafM_val x ρ _ m
  | .neg _, m => leafM_val x ρ _ m
  | .inv _, m => leafM_val x ρ _ m
  | .root _ _, m => leafM_val x ρ _ m
  | .exp _, m => leafM_val x ρ _ m
  | .log _, m => leafM_val x ρ _ m
  | .atan _, m => leafM_val x ρ _ m

end Val

lemma addO_nodes (a b : Option UE) (s : UE) (h : s ∈ (ovU (addO a b)).nodes) :
    s ∈ (ovU a).nodes ∨ s ∈ (ovU b).nodes := by
  cases a <;> cases b <;> simp_all [addO, ovU, UE.nodes]

lemma leafM_nodes (t : UE) (m : List Bool) (s : UE) :
    (s ∈ (ovU (leafM t m).1).nodes → s ∈ t.nodes) ∧
      (s ∈ (ovU (leafM t m).2.1).nodes → s ∈ t.nodes) := by
  rcases m with _ | ⟨b, m⟩
  · simp [leafM, ovU, UE.nodes]
  · cases b <;> simp [leafM, ovU, UE.nodes]

/-- **The nodes of the parts are nodes of the expression.** -/
lemma splitM_nodes : ∀ (e : UE) (m : List Bool) (s : UE),
    (s ∈ (ovU (splitM e m).1).nodes → s ∈ e.nodes) ∧
      (s ∈ (ovU (splitM e m).2.1).nodes → s ∈ e.nodes)
  | .add a b, m, s => by
    have h1 := splitM_nodes a m s
    have h2 := splitM_nodes b (splitM a m).2.2 s
    simp only [splitM]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases addO_nodes _ _ s h with h | h
      · exact List.mem_append_left _ (h1.1 h)
      · exact List.mem_append_right _ (h2.1 h)
    · rcases addO_nodes _ _ s h with h | h
      · exact List.mem_append_left _ (h1.2 h)
      · exact List.mem_append_right _ (h2.2 h)
  | .x, m, s => leafM_nodes _ m s
  | .cst _, m, s => leafM_nodes _ m s
  | .mul _ _, m, s => leafM_nodes _ m s
  | .neg _, m, s => leafM_nodes _ m s
  | .inv _, m, s => leafM_nodes _ m s
  | .root _ _, m, s => leafM_nodes _ m s
  | .exp _, m, s => leafM_nodes _ m s
  | .log _, m, s => leafM_nodes _ m s
  | .atan _, m, s => leafM_nodes _ m s

/-- The nodes of `e` that are not nodes of `base`, the last first (the order in which
`Uni.zsum_spec` puts them back: the arguments of a node are among the nodes before it). -/
def missing (base e : UE) : List UE :=
  (e.nodes.filter fun s ↦ !decide (s ∈ base.nodes)).reverse

lemma missing_sub (base e : UE) :
    (∀ s ∈ (UE.add base (zsum (missing base e))).nodes, s ∈ e.nodes ∨ s ∈ base.nodes) ∧
      ∀ s ∈ e.nodes, s ∈ (UE.add base (zsum (missing base e))).nodes := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact Or.inr hs
    · obtain ⟨n, hn, hsn⟩ := zsum_nodes _ s hs
      have hn' : n ∈ e.nodes := (List.mem_filter.mp (List.mem_reverse.mp hn)).1
      exact Or.inl (nodes_sub e n hn' s hsn)
  · by_cases hb : s ∈ base.nodes
    · exact List.mem_append_left _ hb
    · refine List.mem_append_right _ (nodes_zsum _ s ?_ s (self_mem_nodesU e s hs))
      exact List.mem_reverse.mpr (List.mem_filter.mpr ⟨hs, by simpa using hb⟩)

/-- **A decision for a part, in the field of the sum**: `base` with its nodes among those of `e`,
the other nodes of `e` put back (`zOK`). -/
theorem part_spec {D : UE → Option Bool} (hD : UOK D) (base e : UE) (ans : Bool)
    (h : D base = some ans) (hsub : ∀ s ∈ base.nodes, s ∈ e.nodes)
    (hz : zOK base (missing base e) = true)
    (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ base) := by
  obtain ⟨hn, hn'⟩ := missing_sub base e
  have hn₁ : ∀ s ∈ (UE.add base (zsum (missing base e))).nodes, s ∈ e.nodes := fun s hs ↦ by
    rcases hn s hs with h | h
    · exact h
    · exact hsub s h
  exact zsum_spec base ans (hD base ans h) (missing base e) hz K' F' hC hconst x ρ hx
    (realizes_mono hn₁ hR) (gen_sub hG hn')

/-- **A sum with an elementary part**: the summands distributed by the mask `m`; the first part
decided "elementary" by `D₁` and the second part decided by `D`, each in the field of its own
nodes, the other nodes of the sum put back (`zOK`). The answer is that of the second part. -/
def exactSplit (D₁ D : UE → Option Bool) (m : List Bool) (e : UE) : Option Bool :=
  let r := splitM e m
  if D₁ (ovU r.1) = some true ∧ zOK (ovU r.1) (missing (ovU r.1) e) = true ∧
      zOK (ovU r.2.1) (missing (ovU r.2.1) e) = true then D (ovU r.2.1)
  else none

/-- **`exactSplit` is correct** for correct `D₁`, `D` and every mask: with `f` elementary over
the field of the sum, `f + h` is elementary iff `h` is (`HasElementaryIntegral.add`, `.sub`). -/
theorem exactSplit_ok {D₁ D : UE → Option Bool} (h₁ : UOK D₁) (h₂ : UOK D) (m : List Bool) :
    UOK (exactSplit D₁ D m) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold exactSplit at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨hf, hzf, hzh⟩ := hc
  have hnf := fun s ↦ (splitM_nodes e m s).1
  have hnh := fun s ↦ (splitM_nodes e m s).2
  have hF : HasElementaryIntegral (UE.val x ρ (ovU (splitM e m).1)) :=
    (part_spec h₁ _ e true hf hnf hzf K' F' hC hconst x ρ hx hR hG).mp rfl
  have hH := part_spec h₂ _ e ans h hnh hzh K' F' hC hconst x ρ hx hR hG
  rw [hH, ← splitM_val x ρ e m]
  constructor
  · intro hh
    exact hF.add hh
  · intro hs
    have := hs.sub hF
    rwa [add_sub_cancel_left] at this

/-- The masks tried in turn. -/
def exactSplitL (D₁ D : UE → Option Bool) (ms : List (List Bool)) (e : UE) : Option Bool :=
  ms.findSome? fun m ↦ exactSplit D₁ D m e

/-- **`exactSplitL` is correct.** -/
theorem exactSplitL_ok {D₁ D : UE → Option Bool} (h₁ : UOK D₁) (h₂ : UOK D)
    (ms : List (List Bool)) : UOK (exactSplitL D₁ D ms) := by
  intro e ans h
  obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some h
  exact exactSplit_ok h₁ h₂ m e ans hm

end ES

end Uni
