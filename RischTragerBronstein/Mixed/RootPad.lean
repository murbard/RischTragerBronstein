import RischTragerBronstein.Mixed.CompleteRoot
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedDepExpF
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# One radical over a tower: the generator of the radicand on top (a133)

`runRootNP` (`Mixed/CompleteRoot.lean`) decides `∫ ∑ eⱼ θʲ`, `θⁿ = a`, over the tower of the
exponentials and logarithms of the expression, when `a` is a polynomial of positive degree in the
**top** generator. The tower is read from the expression in the order of its nodes, the radicand
first: for `∛(x + eˣ) · log x` the tower is `ℚ(x)(eˣ)(log x)`, the radicand has degree `0` in the
top generator `log x`, and the input is outside the class (`clsNPAt` false), although the field is
also the tower `ℚ(x)(log x)(eˣ)`, in which it is inside.

* `rpPadA pre a = 0 · p₁ + (0 · p₂ + … + a)`: the same value as `a`, whose nodes in the order of the
  tower start with those of `p₁, p₂, …` (`pre`: the nodes of the expression not in `a`), so that the
  generators of the radicand come last;
* `rpRun D n a pre e`: `D` on the expression in which the node `ⁿ√a` is replaced by `ⁿ√(rpPadA pre a)`;
  **`rpRun_ok`**: correct for every correct `D` (the new node takes the value of the old one; the
  checks `rpOK`: the old node not inside other nodes, the new one not a node of `e`, the nodes of the
  padding nodes of `e`);
* `rpNP`, `rpNP_ok`: `runRootNP` after the padding; `rpCls`, **`rpNP_total`**: on the class, there
  are residues and a bound at which `rpNP` answers (`runRootNP_total`: the eventual answer);
  `rpDecideT` by `Nat.find`, **`rpDecideT_spec`**;
* `rpDecide sch`: the candidates `(n, a)` of the expression with the padding `rpPre`, the schedule
  `sch` of residues and bounds (`rpDecide_ok`);
* `rpChain sch`: `rpDecide` on the expression, then after the readings `v = exp x`, `u = log x`
  (`twBase`), `w = root(x, k)` (`uDecideRtG`) and the constant offsets of the exponentials
  (`affExpDecideG`) (`rpChain_ok`); `rpGate`: the class of `rpDecide` after the same readings (a
  Boolean test without a decision run, for the gate and the message).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `0 · p₁ + (0 · p₂ + … + a)`. -/
def rpPadA (pre : List UE) (a : UE) : UE := pre.foldr (fun p acc ↦ .add (.mul (.cst 0) p) acc) a

section Sem

variable {F : Type*} [Field F]

lemma rpPadA_val (x : F) (ρ : UE → F) (a : UE) :
    ∀ pre : List UE, UE.val x ρ (rpPadA pre a) = UE.val x ρ a
  | [] => rfl
  | p :: pre => by
    show UE.val x ρ (.add (.mul (.cst 0) p) (rpPadA pre a)) = _
    simp only [UE.val, Rat.cast_zero, zero_mul, zero_add]
    exact rpPadA_val x ρ a pre

end Sem

lemma rpPadA_nodes (a : UE) : ∀ (pre : List UE) (s : UE), s ∈ (rpPadA pre a).nodes →
    (∃ p ∈ pre, s ∈ p.nodes) ∨ s ∈ a.nodes
  | [], s, h => Or.inr h
  | p :: pre, s, h => by
    change s ∈ (UE.add (.mul (.cst 0) p) (rpPadA pre a)).nodes at h
    simp only [nodes, List.mem_append, List.nil_append] at h
    rcases h with h | h
    · exact Or.inl ⟨p, List.mem_cons_self .., h⟩
    · rcases rpPadA_nodes a pre s h with ⟨q, hq, hs⟩ | h'
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hs⟩
      · exact Or.inr h'

/-- `repl r t` does not change a term in which `r` is not a node, for `r` a node-shaped term. -/
lemma repl_fix (r t : UE) (hr : ∀ a b, r ≠ .add a b ∧ r ≠ .mul a b) (hr2 : ∀ a, r ≠ .neg a ∧
    r ≠ .inv a) (hr3 : r ≠ .x ∧ ∀ q, r ≠ .cst q) :
    ∀ m : UE, r ∉ m.nodes → repl r t m = m
  | .x, _ => by simp [repl, Ne.symm hr3.1]
  | .cst q, _ => by simp [repl, Ne.symm (hr3.2 q)]
  | .add a b, h => by
    simp only [nodes, List.mem_append, not_or] at h
    simp [repl, Ne.symm (hr a b).1, repl_fix r t hr hr2 hr3 a h.1, repl_fix r t hr hr2 hr3 b h.2]
  | .mul a b, h => by
    simp only [nodes, List.mem_append, not_or] at h
    simp [repl, Ne.symm (hr a b).2, repl_fix r t hr hr2 hr3 a h.1, repl_fix r t hr hr2 hr3 b h.2]
  | .neg a, h => by
    simp only [nodes] at h
    simp [repl, Ne.symm (hr2 a).1, repl_fix r t hr hr2 hr3 a h]
  | .inv a, h => by
    simp only [nodes] at h
    simp [repl, Ne.symm (hr2 a).2, repl_fix r t hr hr2 hr3 a h]
  | .root k a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or] at h
    simp [repl, Ne.symm h.2, repl_fix r t hr hr2 hr3 a h.1]
  | .exp a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or] at h
    simp [repl, Ne.symm h.2, repl_fix r t hr hr2 hr3 a h.1]
  | .log a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or] at h
    simp [repl, Ne.symm h.2, repl_fix r t hr hr2 hr3 a h.1]
  | .atan a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton, not_or] at h
    simp [repl, Ne.symm h.2, repl_fix r t hr hr2 hr3 a h.1]

/-- **The checks of the padding**: `ⁿ√a` is a node of `e`, and inside no other node; the new node
`ⁿ√(rpPadA pre a)` is not a node of `e` and is a node of the new expression; the nodes of the new
expression are nodes of `e` or the new node; every node of `e` other than `ⁿ√a` is a node of the
new expression. -/
def rpOK (n : ℕ) (a : UE) (pre : List UE) (e : UE) : Bool :=
  decide (UE.root n a ∈ e.nodes) && decide (UE.root n (rpPadA pre a) ∉ e.nodes) &&
    e.nodes.all (fun m ↦ decide (m = UE.root n a) || decide (UE.root n a ∉ m.nodes)) &&
    decide (UE.root n (rpPadA pre a) ∈ (repl (.root n a) (.root n (rpPadA pre a)) e).nodes) &&
    (repl (.root n a) (.root n (rpPadA pre a)) e).nodes.all
      (fun m ↦ decide (m = UE.root n (rpPadA pre a)) || decide (m ∈ e.nodes)) &&
    e.nodes.all (fun m ↦ decide (m = UE.root n a) ||
      decide (m ∈ (repl (.root n a) (.root n (rpPadA pre a)) e).nodes))

/-- **The decision after the padding**: `D` on `e` with `ⁿ√a` replaced by `ⁿ√(rpPadA pre a)`. -/
def rpRun (D : UE → Option Bool) (n : ℕ) (a : UE) (pre : List UE) (e : UE) : Option Bool :=
  if rpOK n a pre e then D (repl (.root n a) (.root n (rpPadA pre a)) e) else none

section Core

variable {F : Type*} [Field F]

/-- The values: with the new node valued as the old one, the replaced expression has the value of
the old one, for every subterm whose nodes are nodes of `e` other than the new node and contain the
old node only as themselves. -/
lemma rpRep_val (x : F) (ρ : UE → F) (n0 : ℕ) (a0 : UE) (n1 : ℕ) (a1 : UE) :
    ∀ m : UE, (∀ s ∈ m.nodes, s ≠ UE.root n1 a1 ∧ (s = UE.root n0 a0 ∨ UE.root n0 a0 ∉ s.nodes)) →
      UE.val x (fun s ↦ if s = UE.root n1 a1 then ρ (.root n0 a0) else ρ s)
        (repl (.root n0 a0) (.root n1 a1) m) = UE.val x ρ m := by
  have hfix : ∀ m : UE, UE.root n0 a0 ∉ m.nodes → repl (.root n0 a0) (.root n1 a1) m = m :=
    repl_fix _ _ (fun _ _ ↦ ⟨by simp, by simp⟩) (fun _ ↦ ⟨by simp, by simp⟩)
      ⟨by simp, fun _ ↦ by simp⟩
  intro m hm
  induction m with
  | x => rfl
  | cst q => rfl
  | add a b iha ihb =>
    simp only [repl, reduceCtorEq, ite_false, UE.val]
    rw [iha fun s hs ↦ hm s (by simp [nodes, hs]), ihb fun s hs ↦ hm s (by simp [nodes, hs])]
  | mul a b iha ihb =>
    simp only [repl, reduceCtorEq, ite_false, UE.val]
    rw [iha fun s hs ↦ hm s (by simp [nodes, hs]), ihb fun s hs ↦ hm s (by simp [nodes, hs])]
  | neg a iha =>
    simp only [repl, reduceCtorEq, ite_false, UE.val]
    rw [iha fun s hs ↦ hm s (by simp [nodes, hs])]
  | inv a iha =>
    simp only [repl, reduceCtorEq, ite_false, UE.val]
    rw [iha fun s hs ↦ hm s (by simp [nodes, hs])]
  | root k b _ =>
    obtain ⟨hne, hor⟩ := hm (.root k b) (by simp [nodes])
    by_cases hk : UE.root k b = UE.root n0 a0
    · rw [show repl (.root n0 a0) (.root n1 a1) (.root k b) = .root n1 a1 from by simp [repl, hk]]
      simp only [UE.val, if_pos rfl]
      simp only [ite_true, hk]
    · have hnot : UE.root n0 a0 ∉ (UE.root k b).nodes := hor.resolve_left hk
      rw [hfix _ hnot]
      simp [UE.val, hne]
  | exp b _ =>
    obtain ⟨hne, hor⟩ := hm (.exp b) (by simp [nodes])
    have hnot : UE.root n0 a0 ∉ (UE.exp b).nodes := hor.resolve_left (by simp)
    rw [hfix _ hnot]
    simp [UE.val, hne]
  | log b _ =>
    obtain ⟨hne, hor⟩ := hm (.log b) (by simp [nodes])
    have hnot : UE.root n0 a0 ∉ (UE.log b).nodes := hor.resolve_left (by simp)
    rw [hfix _ hnot]
    simp [UE.val, hne]
  | atan b _ =>
    obtain ⟨hne, hor⟩ := hm (.atan b) (by simp [nodes])
    have hnot : UE.root n0 a0 ∉ (UE.atan b).nodes := hor.resolve_left (by simp)
    rw [hfix _ hnot]
    simp [UE.val, hne]

end Core

set_option maxHeartbeats 1600000 in
-- the five clauses of `Realizes`
/-- **`rpRun` is correct** for every correct `D`. -/
theorem rpRun_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (a : UE) (pre : List UE) :
    UOK (rpRun D n a pre) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hconst x ρ hx hR hG
  unfold rpRun at h
  split_ifs at h with hok
  simp only [rpOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok
  obtain ⟨⟨⟨⟨⟨hr, hr'⟩, hin⟩, hr'e'⟩, hnd'⟩, hnd⟩ := hok
  set r : UE := .root n a with hrdef
  set r' : UE := .root n (rpPadA pre a) with hr'def
  set e' := repl r r' e with he'
  set ρ' : UE → F := fun s ↦ if s = r' then ρ r else ρ s with hρ'
  -- the nodes of `e` keep their values
  have hρe : ∀ s ∈ e.nodes, ρ' s = ρ s := fun s hs ↦ by
    have : s ≠ r' := fun h' ↦ hr' (h' ▸ hs)
    simp [hρ', this]
  have hval_sub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ e.nodes) → UE.val x ρ' m = UE.val x ρ m :=
    fun m hm ↦ val_congr x ρ' ρ m fun s hs ↦ hρe s (hm s hs)
  have hsubn : ∀ s ∈ e.nodes, ∀ t ∈ s.nodes, t ∈ e.nodes := fun s hs t ht ↦ nodes_sub e s hs t ht
  -- the value of `e`
  have hve : UE.val x ρ' e' = UE.val x ρ e :=
    rpRep_val x ρ n a n (rpPadA pre a) e fun s hs ↦ ⟨fun h' ↦ hr' (by rw [hr'def, ← h']; exact hs), by
      rcases hin s hs with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1⟩
  -- the radicand
  have hra : ∀ s ∈ a.nodes, s ∈ e.nodes := fun s hs ↦ hsubn r hr s (by simp [hrdef, nodes, hs])
  have hva : UE.val x ρ' (rpPadA pre a) = UE.val x ρ a := by
    rw [rpPadA_val]
    exact hval_sub a hra
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hm ↦ ?_, fun b hm ↦ ?_, fun b hm ↦ ?_, fun b hm ↦ ?_, fun c hm hc P hP ↦ ?_⟩
    · rcases hnd' _ hm with h1 | h1
      · -- the new node
        have hk : k = n ∧ b = rpPadA pre a := by simpa [hr'def] using h1
        obtain ⟨rfl, rfl⟩ := hk
        rw [show ρ' (.root k (rpPadA pre a)) = ρ r from by simp [hρ', hr'def], hva]
        exact hRr k a hr
      · rw [hρe _ h1, hval_sub b fun s hs ↦ hsubn _ h1 s (by simp [nodes, hs])]
        exact hRr k b h1
    · rcases hnd' _ hm with h1 | h1
      · simp [hr'def] at h1
      · rw [hρe _ h1, hval_sub b fun s hs ↦ hsubn _ h1 s (by simp [nodes, hs])]
        exact hRe b h1
    · rcases hnd' _ hm with h1 | h1
      · simp [hr'def] at h1
      · rw [hρe _ h1, hval_sub b fun s hs ↦ hsubn _ h1 s (by simp [nodes, hs])]
        exact hRl b h1
    · rcases hnd' _ hm with h1 | h1
      · simp [hr'def] at h1
      · rw [hρe _ h1, hval_sub b fun s hs ↦ hsubn _ h1 s (by simp [nodes, hs])]
        exact hRa b h1
    · rcases hnd' _ hm with h1 | h1
      · simp [hr'def] at h1
      · rw [hρe _ h1]
        exact hRt c h1 hc P hP
  have hG' : Gen K x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro v (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin K _ (Set.mem_insert _ _)
    · rcases hnd s hs with h1 | h1
      · have : ρ s = ρ' r' := by simp [hρ', h1]
        rw [this]
        exact subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨r', hr'e', rfl⟩)
      · rw [← hρe s hs]
        exact subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨s, h1, rfl⟩)
  rw [← hve]
  exact hD e' ans h K F hC hconst x ρ' hx hR' hG'

/-! ### `runRootNP` after the padding -/

/-- `runRootNP` in the shape `UOK`. -/
theorem runRootNP_ok (n : ℕ) (a : UE) (rls : List (List ℕ)) (N : ℕ) :
    UOK (runRootNP n a rls N) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  exact runRootNP_spec n a rls N e ans h hC x ρ hx hR hG

/-- **`runRootNP` after the padding.** -/
def rpNP (n : ℕ) (a : UE) (pre : List UE) (rls : List (List ℕ)) (N : ℕ) (e : UE) : Option Bool :=
  rpRun (runRootNP n (rpPadA pre a) rls N) n a pre e

theorem rpNP_ok (n : ℕ) (a : UE) (pre : List UE) (rls : List (List ℕ)) (N : ℕ) :
    UOK (rpNP n a pre rls N) :=
  rpRun_ok _ (runRootNP_ok n (rpPadA pre a) rls N) n a pre

/-- **The class of `rpNP`**: the checks of the padding, and the class of `runRootNP` on the padded
expression. -/
def rpCls (n : ℕ) (a : UE) (pre : List UE) (e : UE) : Bool :=
  rpOK n a pre e && clsNPAt n (rpPadA pre a) (repl (.root n a) (.root n (rpPadA pre a)) e)

/-- **The eventual answer**: on the class, there are residues and a bound at which `rpNP`
answers (`runRootNP_total`). -/
theorem rpNP_total (n : ℕ) (a : UE) (pre : List UE) (e : UE) (h : rpCls n a pre e = true) :
    ∃ rls N, (rpNP n a pre rls N e).isSome = true := by
  unfold rpCls at h
  rw [Bool.and_eq_true] at h
  obtain ⟨rls, N, hN⟩ := runRootNP_total n (rpPadA pre a) _ h.2
  exact ⟨rls, N, by unfold rpNP rpRun; rw [if_pos h.1]; exact hN⟩

/-- `rpNP` with residues and bound read from one natural number. -/
def rpNPk (n : ℕ) (a : UE) (pre : List UE) (k : ℕ) (e : UE) : Option Bool :=
  match (Encodable.decode k : Option (List (List ℕ) × ℕ)) with
  | some c => rpNP n a pre c.1 c.2 e
  | none => none

theorem rpNPk_total (n : ℕ) (a : UE) (pre : List UE) (e : UE) (h : rpCls n a pre e = true) :
    ∃ k, (rpNPk n a pre k e).isSome = true := by
  obtain ⟨rls, N, h'⟩ := rpNP_total n a pre e h
  refine ⟨Encodable.encode (rls, N), ?_⟩
  unfold rpNPk
  rw [Encodable.encodek]
  exact h'

/-- **The total decision after the padding**: the first code at which `rpNP` answers. -/
def rpDecideT (n : ℕ) (a : UE) (pre : List UE) (e : UE) (h : rpCls n a pre e = true) : Bool :=
  (rpNPk n a pre (Nat.find (rpNPk_total n a pre e h)) e).get
    (Nat.find_spec (rpNPk_total n a pre e h))

/-- **`rpDecideT` is the decision**, in every realization. -/
theorem rpDecideT_spec (n : ℕ) (a : UE) (pre : List UE) (e : UE) (h : rpCls n a pre e = true) :
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e → UE.Gen K' x ρ e →
    (rpDecideT n a pre e h = true ↔ HasElementaryIntegral (UE.val x ρ e)) := by
  intro K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  have hs : rpNPk n a pre (Nat.find (rpNPk_total n a pre e h)) e = some (rpDecideT n a pre e h) :=
    (Option.some_get _).symm
  unfold rpNPk at hs
  split at hs
  · exact rpNP_ok n a pre _ _ e _ hs K' F' hC hconst x ρ hx hR hG
  · cases hs

/-! ### The padding and the schedule chosen from the expression -/

/-- The padding: the exponentials and logarithms of `e` that are not nodes of `a`. -/
def rpPre (e a : UE) : List UE :=
  (e.nodes.filter fun m ↦ (match m with
    | .exp _ => true
    | .log _ => true
    | _ => false) && !decide (m ∈ a.nodes)).eraseDups

/-- The candidates `(n, a)` of the expression whose padded expression is in the class of
`runRootNP` (a Boolean test; no decision run). -/
def rpCands (e : UE) : List (ℕ × UE) :=
  (rtCands e).filter fun c ↦ !(rpPre e c.2).isEmpty && rpCls c.1 c.2 (rpPre e c.2) e

/-- **One radical over a tower with the generators of the radicand on top**: at each candidate in
the class, `rpNP` at the residues and bounds of the schedule, in turn. -/
def rpDecide (sch : List (List (List ℕ) × ℕ)) (e : UE) : Option Bool :=
  twFirst (fun c : ℕ × UE ↦ twFirst (fun s : List (List ℕ) × ℕ ↦
    rpNP c.1 c.2 (rpPre e c.2) s.1 s.2 e) sch) (rpCands e)

theorem rpDecide_ok (sch : List (List (List ℕ) × ℕ)) : UOK (rpDecide sch) := by
  intro e ans h
  obtain ⟨c, -, hc⟩ := twFirst_some _ ans _ h
  obtain ⟨s, -, hs⟩ := twFirst_some _ ans _ hc
  exact rpNP_ok c.1 c.2 (rpPre e c.2) s.1 s.2 e ans hs

/-- **The total decision on the class** `(rpCands e).isEmpty = false`. -/
theorem rpCands_total (e : UE) (c : ℕ × UE) (hc : c ∈ rpCands e) :
    ∃ rls N, (rpNP c.1 c.2 (rpPre e c.2) rls N e).isSome = true := by
  unfold rpCands at hc
  rw [List.mem_filter, Bool.and_eq_true] at hc
  exact rpNP_total c.1 c.2 _ e hc.2.2

/-! ### After the readings -/

/-- The orders `k` of the roots `root(x, k)` of the expression. -/
def rpRootKs (e : UE) : List ℕ :=
  (e.nodes.filterMap fun m ↦ match m with
    | .root k .x => some k
    | _ => none).eraseDups

/-- **`rpDecide` after the readings**: as it is, in `w = root(x, k)`, in `v = exp x` or
`u = log x`, `w = root(x, k)` then `v`, `u`, and with the constant offsets of the exponentials
taken out. -/
def rpChain (sch : List (List (List ℕ) × ℕ)) (e : UE) : Option Bool :=
  ((((rpDecide sch e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (rpDecide sch) k e) (rpRootKs e)).orElse fun _ ↦
    twBase (rpDecide sch) e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (twBase (rpDecide sch)) k e) (rpRootKs e)).orElse fun _ ↦
    affExpDecideG (rpDecide sch) e

lemma uDecideRtG_ok (D : UE → Option Bool) (hD : UOK D) (k : ℕ) : UOK (uDecideRtG D k) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  exact uDecideRtG_spec D (fun e₀ ans' h' _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    hD e₀ ans' h' _ _ hC' hc' x' ρ' hx' hR' hG') k e ans h hC hconst x ρ hx hR hG

/-- **`rpChain` is correct.** -/
theorem rpChain_ok (sch : List (List (List ℕ) × ℕ)) : UOK (rpChain sch) := by
  have h0 := rpDecide_ok sch
  have h1 : UOK (fun e ↦ twFirst (fun k ↦ uDecideRtG (rpDecide sch) k e) (rpRootKs e)) :=
    twFirst_ok (fun k ↦ uDecideRtG (rpDecide sch) k) (fun k ↦ uDecideRtG_ok _ h0 k) rpRootKs
  have h2 : UOK (twBase (rpDecide sch)) := twBase_ok _ h0
  have h3 : UOK (fun e ↦ twFirst (fun k ↦ uDecideRtG (twBase (rpDecide sch)) k e)
      (rpRootKs e)) :=
    twFirst_ok (fun k ↦ uDecideRtG (twBase (rpDecide sch)) k) (fun k ↦ uDecideRtG_ok _ h2 k)
      rpRootKs
  have h4 : UOK (affExpDecideG (rpDecide sch)) := affExpDecideG_ok _ h0
  exact (((h0.orElse h1).orElse h2).orElse h3).orElse h4

/-- **The gate**: the expression, or one of its readings, has a candidate in the class of
`rpDecide` (a Boolean test, no decision run). -/
def rpGate (e : UE) : Bool :=
  !(rpCands e).isEmpty ||
    (rpRootKs e).any (fun k ↦ (uDecideRtG (fun w ↦ if (rpCands w).isEmpty then none
      else some true) k e).isSome) ||
    (twBase (fun w ↦ if (rpCands w).isEmpty then none else some true) e).isSome ||
    (rpRootKs e).any (fun k ↦ (uDecideRtG (twBase (fun w ↦ if (rpCands w).isEmpty then none
      else some true)) k e).isSome) ||
    (affExpDecideG (fun w ↦ if (rpCands w).isEmpty then none else some true) e).isSome

end Uni
