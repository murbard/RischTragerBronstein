import RischTragerBronstein.Mixed.UnifiedSubst

/-!
# A square root that depends on another root of the same radicand

`√a` and `ᵏ√a` with `k = 2j` in one expression (`√x · ⁴√x`, `∛(1 + √x)/⁴√x`): the field is
generated without `√a`, which is `± (ᵏ√a)ʲ`, the sign depending on the realization.

* `repl r t`: the replacement of a subterm; `repl_core`: when the node `r` of `e` has the value
  of the term `t`, the nodes of `e' = repl r t e` — with the values of the nodes of `e` they
  come from (`ρ' n = val x ρ (repl t r n)`, the inverse replacement, `repl t r e' = e` being
  checked) — realize `e'`, generate the same field, and `e'` has the value of `e`;
* `uDecideSg`, `uDecideSg_spec`: the decisions of `uDecideS` for the two signs; when they
  agree, this is the decision for `e`, in every realization.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace UE

/-- `sᵏ`. -/
def pw (s : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (pw s k) s

/-- Replace the subterm `r` by `t` (from the top). -/
def repl (r t : UE) : UE → UE
  | .x => if UE.x = r then t else .x
  | .cst q => if UE.cst q = r then t else .cst q
  | .add a b => if UE.add a b = r then t else .add (repl r t a) (repl r t b)
  | .mul a b => if UE.mul a b = r then t else .mul (repl r t a) (repl r t b)
  | .neg a => if UE.neg a = r then t else .neg (repl r t a)
  | .inv a => if UE.inv a = r then t else .inv (repl r t a)
  | .root n a => if UE.root n a = r then t else .root n (repl r t a)
  | .exp a => if UE.exp a = r then t else .exp (repl r t a)
  | .log a => if UE.log a = r then t else .log (repl r t a)
  | .atan a => if UE.atan a = r then t else .atan (repl r t a)

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

lemma val_pw (s : UE) : ∀ k : ℕ, val x ρ (pw s k) = val x ρ s ^ k
  | 0 => by simp [pw, val]
  | k + 1 => by simp only [pw, val, val_pw s k, pow_succ]

/-- The value of a node is the value given to it. -/
lemma val_of_node : ∀ (m n : UE), n ∈ m.nodes → val x ρ n = ρ n
  | .x, n, h => by simp [nodes] at h
  | .cst q, n, h => by simp [nodes] at h
  | .add a b, n, h => by
    simp only [nodes, List.mem_append] at h
    rcases h with h | h
    · exact val_of_node a n h
    · exact val_of_node b n h
  | .mul a b, n, h => by
    simp only [nodes, List.mem_append] at h
    rcases h with h | h
    · exact val_of_node a n h
    · exact val_of_node b n h
  | .neg a, n, h => val_of_node a n (by simpa only [nodes] using h)
  | .inv a, n, h => val_of_node a n (by simpa only [nodes] using h)
  | .root k a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact val_of_node a n h
    · rfl
  | .exp a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact val_of_node a n h
    · rfl
  | .log a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact val_of_node a n h
    · rfl
  | .atan a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact val_of_node a n h
    · rfl

/-- The value depends on the values of the nodes only. -/
lemma val_congr (ρ₂ : UE → E) : ∀ m : UE, (∀ n ∈ m.nodes, ρ n = ρ₂ n) → val x ρ m = val x ρ₂ m
  | .x, _ => rfl
  | .cst q, _ => rfl
  | .add a b, h => by
    simp only [val]
    rw [val_congr ρ₂ a fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inl hn),
      val_congr ρ₂ b fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inr hn)]
  | .mul a b, h => by
    simp only [val]
    rw [val_congr ρ₂ a fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inl hn),
      val_congr ρ₂ b fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inr hn)]
  | .neg a, h => by
    simp only [val]
    rw [val_congr ρ₂ a fun n hn ↦ h n (by simpa only [nodes] using hn)]
  | .inv a, h => by
    simp only [val]
    rw [val_congr ρ₂ a fun n hn ↦ h n (by simpa only [nodes] using hn)]
  | .root k a, h => h _ (by simp [nodes])
  | .exp a, h => h _ (by simp [nodes])
  | .log a, h => h _ (by simp [nodes])
  | .atan a, h => h _ (by simp [nodes])

/-- The value lies in a field that contains `x` and the values of the nodes. -/
lemma val_mem_of_nodes {Kc : Type*} [Field Kc] [Algebra Kc E] (M : IntermediateField Kc E)
    (hx : x ∈ M) : ∀ m : UE, (∀ n ∈ m.nodes, ρ n ∈ M) → val x ρ m ∈ M
  | .x, _ => hx
  | .cst q, _ => by
    show ((q : ℚ) : E) ∈ M
    rw [← map_ratCast (algebraMap Kc E) q]
    exact M.algebraMap_mem _
  | .add a b, h => add_mem
      (val_mem_of_nodes M hx a fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inl hn))
      (val_mem_of_nodes M hx b fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inr hn))
  | .mul a b, h => mul_mem
      (val_mem_of_nodes M hx a fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inl hn))
      (val_mem_of_nodes M hx b fun n hn ↦ h n (by simp only [nodes, List.mem_append]; exact Or.inr hn))
  | .neg a, h => neg_mem (val_mem_of_nodes M hx a fun n hn ↦ h n (by simpa only [nodes] using hn))
  | .inv a, h => inv_mem (val_mem_of_nodes M hx a fun n hn ↦ h n (by simpa only [nodes] using hn))
  | .root k a, h => h _ (by simp [nodes])
  | .exp a, h => h _ (by simp [nodes])
  | .log a, h => h _ (by simp [nodes])
  | .atan a, h => h _ (by simp [nodes])

/-- The value with the nodes read back through the inverse replacement. -/
lemma val_repl (r t : UE)
    (h1 : val x (fun n ↦ val x ρ (repl t r n)) t = val x ρ r) : ∀ m : UE,
    val x (fun n ↦ val x ρ (repl t r n)) m = val x ρ (repl t r m)
  | .x => by
    by_cases hm : UE.x = t
    · rw [show repl t r .x = r from by simp [repl, hm]]
      rw [hm]
      exact h1
    · simp [repl, hm, val]
  | .cst q => by
    by_cases hm : UE.cst q = t
    · rw [show repl t r (.cst q) = r from by simp [repl, hm]]
      rw [hm]
      exact h1
    · simp [repl, hm, val]
  | .add a b => by
    by_cases hm : UE.add a b = t
    · rw [show repl t r (.add a b) = r from by simp [repl, hm]]
      rw [hm]
      exact h1
    · rw [show repl t r (.add a b) = .add (repl t r a) (repl t r b) from by simp [repl, hm]]
      simp only [val, val_repl r t h1 a, val_repl r t h1 b]
  | .mul a b => by
    by_cases hm : UE.mul a b = t
    · rw [show repl t r (.mul a b) = r from by simp [repl, hm]]
      rw [hm]
      exact h1
    · rw [show repl t r (.mul a b) = .mul (repl t r a) (repl t r b) from by simp [repl, hm]]
      simp only [val, val_repl r t h1 a, val_repl r t h1 b]
  | .neg a => by
    by_cases hm : UE.neg a = t
    · rw [show repl t r (.neg a) = r from by simp [repl, hm]]
      rw [hm]
      exact h1
    · rw [show repl t r (.neg a) = .neg (repl t r a) from by simp [repl, hm]]
      simp only [val, val_repl r t h1 a]
  | .inv a => by
    by_cases hm : UE.inv a = t
    · rw [show repl t r (.inv a) = r from by simp [repl, hm]]
      rw [hm]
      exact h1
    · rw [show repl t r (.inv a) = .inv (repl t r a) from by simp [repl, hm]]
      simp only [val, val_repl r t h1 a]
  | .root k a => rfl
  | .exp a => rfl
  | .log a => rfl
  | .atan a => rfl

end Sem

end UE

open UE

/-- **The checks of a replacement** of the node `r` of `e` by the term `t`, giving `e'`: the
inverse replacement gives `e` back; `t` is not a node of `e'`; the nodes of `e'` are read as
nodes of `e`, and every node of `e` other than `r` is read from one; the nodes of `t` are
nodes of `e'`, unchanged by the reading; `t` is not a constant. -/
def replOK (r t e' e : UE) : Bool :=
  decide (repl t r e' = e) && decide (t ∉ e'.nodes) &&
    e'.nodes.all (fun n' ↦ decide (repl t r n' ∈ e.nodes)) &&
    e.nodes.all (fun n ↦ decide (n = r) || decide (n ∈ e'.nodes.map (repl t r))) &&
    t.nodes.all (fun n ↦ decide (n ∈ e'.nodes) && decide (repl t r n = n)) &&
    (match t with
      | .cst _ => false
      | _ => true)

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the five clauses of `Realizes`
/-- **A node replaced by a term of the same value**: the new expression is realized, with the
same field and the same value. -/
theorem repl_core (r t e' e : UE) (hok : replOK r t e' e = true)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hrt : UE.val x ρ t = UE.val x ρ r) :
    Realizes x (fun n ↦ UE.val x ρ (repl t r n)) e' ∧
      Gen Kc x (fun n ↦ UE.val x ρ (repl t r n)) e' ∧
      UE.val x (fun n ↦ UE.val x ρ (repl t r n)) e' = UE.val x ρ e := by
  simp only [replOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok
  obtain ⟨⟨⟨⟨⟨hinv, hnt⟩, hfwd⟩, hback⟩, htn⟩, htc⟩ := hok
  obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
  -- the value of `t` with the new values of the nodes
  have h1 : UE.val x (fun n ↦ UE.val x ρ (repl t r n)) t = UE.val x ρ r := by
    rw [← hrt]
    refine val_congr x _ ρ t fun n hn ↦ ?_
    show UE.val x ρ (repl t r n) = ρ n
    rw [(htn n hn).2]
    exact val_of_node x ρ t n hn
  have hB := val_repl x ρ r t h1
  refine ⟨⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
    fun c hn hc P hP ↦ ?_⟩, fun z ↦ ?_, ?_⟩
  · have hne : UE.root k a ≠ t := fun h ↦ hnt (h ▸ hn)
    have e2 : repl t r (.root k a) = .root k (repl t r a) := by simp [repl, hne]
    have h := hfwd _ hn
    rw [e2] at h
    have := hRr k _ h
    show UE.val x ρ (repl t r (.root k a)) ^ k = _
    rw [e2, hB a]
    exact this
  · have hne : UE.exp a ≠ t := fun h ↦ hnt (h ▸ hn)
    have e2 : repl t r (.exp a) = .exp (repl t r a) := by simp [repl, hne]
    have h := hfwd _ hn
    rw [e2] at h
    have := hRe _ h
    show (UE.val x ρ (repl t r (.exp a)))′ =
        (UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a)′ * UE.val x ρ (repl t r (.exp a)) ∧
      UE.val x ρ (repl t r (.exp a)) ≠ 0
    rw [e2, hB a]
    exact this
  · have hne : UE.log a ≠ t := fun h ↦ hnt (h ▸ hn)
    have e2 : repl t r (.log a) = .log (repl t r a) := by simp [repl, hne]
    have h := hfwd _ hn
    rw [e2] at h
    have := hRl _ h
    show (UE.val x ρ (repl t r (.log a)))′ =
        (UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a)′ /
          UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a ∧
      UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a ≠ 0
    rw [e2, hB a]
    exact this
  · have hne : UE.atan a ≠ t := fun h ↦ hnt (h ▸ hn)
    have e2 : repl t r (.atan a) = .atan (repl t r a) := by simp [repl, hne]
    have h := hfwd _ hn
    rw [e2] at h
    have := hRa _ h
    show (UE.val x ρ (repl t r (.atan a)))′ =
        (UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a)′ /
          (1 + UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a ^ 2) ∧
      1 + UE.val x (fun n ↦ UE.val x ρ (repl t r n)) a ^ 2 ≠ 0
    rw [e2, hB a]
    exact this
  · have hne : UE.log (.cst c) ≠ t := fun h ↦ hnt (h ▸ hn)
    have hc' : UE.cst c ≠ t := fun h0 ↦ by
      rw [← h0] at htc
      simp at htc
    have e2 : repl t r (.log (.cst c)) = .log (.cst c) := by simp [repl, hne, hc']
    have h := hfwd _ hn
    rw [e2] at h
    have := hRt c h hc P hP
    show P.eval₂ (algebraMap ℚ E) (UE.val x ρ (repl t r (.log (.cst c)))) ≠ 0
    rw [e2]
    exact this
  · refine (adjoin_le_iff.mpr ?_) (hG z)
    have hxm : x ∈ adjoin Kc (insert x
        ((fun n ↦ UE.val x ρ (repl t r n)) '' {s | s ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact hxm
    · rcases hback n hn with rfl | hm
      · rw [← val_of_node x ρ e n hn, ← h1]
        refine val_mem_of_nodes x _ _ hxm t fun n' hn' ↦ ?_
        exact subset_adjoin Kc _ (Or.inr ⟨n', (htn n' hn').1, rfl⟩)
      · obtain ⟨n', hn', rfl⟩ := List.mem_map.mp hm
        refine subset_adjoin Kc _ (Or.inr ⟨n', hn', ?_⟩)
        exact val_of_node x ρ e _ hn
  · rw [hB e', hinv]

/-! ### A square root and an even root of the same radicand -/

/-- `± sᵏ`. -/
def sgnT (s : UE) (k : ℕ) (pos : Bool) : UE := .mul (.cst (if pos then 1 else -1)) (pw s k)

/-- `e` with `√a` replaced by `± (root(a, 2k))ᵏ`. -/
def sgnE (a : UE) (k : ℕ) (pos : Bool) (e : UE) : UE :=
  repl (.root 2 a) (sgnT (.root (2 * k) a) k pos) e

/-- Both roots are nodes of `e`, and the two replacements pass `replOK`. -/
def sgnOK (a : UE) (k : ℕ) (e : UE) : Bool :=
  decide (UE.root 2 a ∈ e.nodes) && decide (UE.root (2 * k) a ∈ e.nodes) &&
    replOK (.root 2 a) (sgnT (.root (2 * k) a) k true) (sgnE a k true e) e &&
    replOK (.root 2 a) (sgnT (.root (2 * k) a) k false) (sgnE a k false e) e

/-- **The decision with `√a = ± (root(a, 2k))ᵏ`**: the decisions of `uDecideS` for the two
signs, when they agree. -/
def uDecideSg (s₁ s₂ : (α : Type) → (UCert → Option α) → Option α) (a : UE) (k : ℕ) (e : UE) :
    Option Bool :=
  if sgnOK a k e then
    (uDecideS s₁ (sgnE a k true e)).bind fun b₁ ↦
      (uDecideS s₂ (sgnE a k false e)).bind fun b₂ ↦ if b₁ = b₂ then some b₁ else none
  else none

/-- **`uDecideSg` is correct**, for every search and in every realization (whatever the sign of
the square root in it). -/
theorem uDecideSg_spec (s₁ s₂ : (α : Type) → (UCert → Option α) → Option α) (a : UE) (k : ℕ)
    (e : UE) (ans : Bool) (h : uDecideSg s₁ s₂ a k e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideSg at h
  split_ifs at h with hok
  simp only [sgnOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hr, hs⟩, hok₁⟩, hok₂⟩ := hok
  obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hb
  subst hb
  obtain rfl := Option.some.inj h
  have h2 : ρ (.root 2 a) ^ 2 = UE.val x ρ a := hR.1 2 a hr
  have h2k : ρ (.root (2 * k) a) ^ (2 * k) = UE.val x ρ a := hR.1 (2 * k) a hs
  have hsq : ρ (.root 2 a) ^ 2 = (ρ (.root (2 * k) a) ^ k) ^ 2 := by
    rw [h2, ← h2k, ← pow_mul, mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₁ x ρ hR hG (by
      simp [sgnT, UE.val, val_pw, hpos])
    have key := uDecideS_spec s₁ (sgnE a k true e) _ h₁ hC hconst x _ hx hR' hG'
    rw [hval] at key
    exact key
  · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₂ x ρ hR hG (by
      simp [sgnT, UE.val, val_pw, hneg])
    have key := uDecideS_spec s₂ (sgnE a k false e) _ h₂ hC hconst x _ hx hR' hG'
    rw [hval] at key
    exact key

end Uni
