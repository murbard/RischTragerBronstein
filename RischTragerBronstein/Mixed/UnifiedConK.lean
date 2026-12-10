import RischTragerBronstein.Mixed.ConicKElem
import RischTragerBronstein.Mixed.UnifiedTrigSub
import RischTragerBronstein.Mixed.UnifiedAsin

/-!
# A square root of a quadratic, or a root of a linear polynomial, with algebraic constants

`akcDecide e` answers *elementary* for an expression `e` that is a rational expression, with
constant coefficients of any kind (expressions without `x`: `√2`, `∛2`, `√−1`, `(1 + √5)/2`,
`exp 1`, `log 3`, nested), in a variable `t` and one radical `y = root k a₀` with

* `k = 2` and `a₀` a polynomial of degree `≤ 2` in `t`, or `a₀` of degree `≤ 1` in `t`;
* `t = x`, or `t = exp u` with `u′` a constant (`u` of degree `≤ 1` in `x`); then the other
  exponentials `exp v` with `v′ = k u′` (`k ∈ ℤ`, `exp(2x)` beside `exp x`) are `C tᵏ`.

`akcDecideA` first reads `x g(x²)` as `g(w)/2` (`uDecideSqG`) when `akcDecide` does not answer:
`x/√(x⁴ + √3)`, `x ∛(x² + √2)` (**`akcDecideA_ok`**, `UOK`).

`√(x² + √2)`, `1/((x − √2)√(x² + 1))`, `∛(x + √2)`, `√(e²ˣ + √2)`, `√(e²ˣ + √2 eˣ + 1)`. The curve
has genus `0` and the theorem `ConK.conic_elem` applies, whatever the constants are
(**`akcDecide_spec`**, in the shape of `uDecideS_spec`; it never answers *not elementary*).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE ConK

/-- The nodes of a node are nodes. -/
lemma akc_nodes_trans {s t : UE} (hs : s ∈ t.nodes) : ∀ u : UE, t ∈ u.nodes → s ∈ u.nodes
  | .x, h => by cases h
  | .cst _, h => by cases h
  | .add a b, h => by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (akc_nodes_trans hs a) (akc_nodes_trans hs b)
  | .mul a b, h => by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (akc_nodes_trans hs a) (akc_nodes_trans hs b)
  | .neg a, h => akc_nodes_trans hs a h
  | .inv a, h => akc_nodes_trans hs a h
  | .root n a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (akc_nodes_trans hs a h)
    · simpa [nodes] using hs
  | .exp a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (akc_nodes_trans hs a h)
    · simpa [nodes] using hs
  | .log a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (akc_nodes_trans hs a h)
    · simpa [nodes] using hs
  | .atan a, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact Or.inl (akc_nodes_trans hs a h)
    · simpa [nodes] using hs

/-- Constant expressions: no `x` (roots of positive index). -/
def akcC : UE → Bool
  | .x => false
  | .cst _ => true
  | .add a b => akcC a && akcC b
  | .mul a b => akcC a && akcC b
  | .neg a => akcC a
  | .inv a => akcC a
  | .root n a => decide (0 < n) && akcC a
  | .exp a => akcC a
  | .log a => akcC a
  | .atan a => akcC a

/-- Degree `≤ 1` in `x` with constant coefficients: the derivative is a constant. -/
def akcLin : UE → Bool
  | .x => true
  | .cst _ => true
  | .add a b => akcLin a && akcLin b
  | .neg a => akcLin a
  | .mul a b => (akcC a && akcLin b) || (akcLin a && akcC b)
  | .inv a => akcC (.inv a)
  | .root n a => akcC (.root n a)
  | .exp a => akcC (.exp a)
  | .log a => akcC (.log a)
  | .atan a => akcC (.atan a)

/-- An integer constant. -/
def akcQ : UE → Option ℤ
  | .cst q => if q.den = 1 then some q.num else none
  | _ => none

/-- `v′ = k u′`, `k ∈ ℤ` (`v = u`, `−v`, `q v` with `q ∈ ℤ`, `v + c` with `c` constant). -/
def akcRel (u : UE) : UE → Option ℤ
  | .x => if UE.x = u then some 1 else none
  | .cst q => if UE.cst q = u then some 1 else none
  | .neg a => if UE.neg a = u then some 1 else (akcRel u a).map (- ·)
  | .mul a b => if UE.mul a b = u then some 1 else
      (akcQ a).bind fun z ↦ (akcRel u b).map (z * ·)
  | .add a c => if UE.add a c = u then some 1 else if akcC c then akcRel u a else none
  | .inv a => if UE.inv a = u then some 1 else none
  | .root n a => if UE.root n a = u then some 1 else none
  | .exp a => if UE.exp a = u then some 1 else none
  | .log a => if UE.log a = u then some 1 else none
  | .atan a => if UE.atan a = u then some 1 else none

/-- `m ∈ C(t, y)`: built from constants, `t`, `y` (and `x` when `t = x`, the exponentials
`C tᵏ` when `t = exp u`) by the field operations. -/
def akcIn (t y : UE) (m : UE) : Bool :=
  akcC m || decide (m = t) || decide (m = y) ||
  match m with
  | .x => decide (t = .x)
  | .add a b => akcIn t y a && akcIn t y b
  | .mul a b => akcIn t y a && akcIn t y b
  | .neg a => akcIn t y a
  | .inv a => akcIn t y a
  | .exp v =>
    match t with
    | .exp u => (akcRel u v).isSome
    | _ => false
  | _ => false

/-- A polynomial in `t` of degree `≤ d` with constant coefficients. -/
def akcDeg (t : UE) (m : UE) : Option ℕ :=
  if akcC m then some 0 else if m = t then some 1 else
  match m with
  | .add a b => (akcDeg t a).bind fun i ↦ (akcDeg t b).map fun j ↦ max i j
  | .mul a b => (akcDeg t a).bind fun i ↦ (akcDeg t b).map fun j ↦ i + j
  | .neg a => akcDeg t a
  | .exp v =>
    match t with
    | .exp u => (akcRel u v).bind fun k ↦ if 0 ≤ k then some k.toNat else none
    | _ => none
  | _ => none

/-- The radical `root k a₀` is a conic or a linear radical over `t`. -/
def akcOK (t : UE) (k : ℕ) (a₀ : UE) : Bool :=
  match akcDeg t a₀ with
  | some d => (decide (k = 2) && decide (d ≤ 2)) || (decide (0 < k) && decide (d ≤ 1))
  | none => false

/-- The candidates for the variable: `x` and the exponentials of non-constant linear arguments. -/
def akcVars (e : UE) : List UE :=
  .x :: e.nodes.filter fun n ↦
    match n with
    | .exp u => akcLin u && !akcC u
    | _ => false

/-- The non-constant radicals. -/
def akcRads (e : UE) : List UE :=
  e.nodes.filter fun n ↦
    match n with
    | .root _ _ => !akcC n
    | _ => false

/-- **The decision** (only *elementary*): one non-constant radical, a conic or a linear radical
over a variable `t`, the expression in `C(t, y)`. -/
def akcDecide (e : UE) : Option Bool :=
  match akcRads e with
  | [] => none
  | y :: _ =>
    match y with
    | .root k a₀ =>
      if (akcVars e).any (fun t ↦ akcIn t y e && akcOK t k a₀) then some true else none
    | _ => none

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) {e : UE}

lemma akcC_deriv (hR : Realizes x ρ e) : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e.nodes) →
    akcC m = true → (UE.val x ρ m)′ = 0
  | .x, _, h => by simp [akcC] at h
  | .cst q, _, _ => Differential.deriv_ratCast_L q
  | .add a b, hm, h => by
    simp only [akcC, Bool.and_eq_true] at h
    simp only [UE.val, map_add,
      akcC_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1,
      akcC_deriv hR b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2, add_zero]
  | .mul a b, hm, h => by
    simp only [akcC, Bool.and_eq_true] at h
    simp only [UE.val, Derivation.leibniz, smul_eq_mul,
      akcC_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1,
      akcC_deriv hR b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2, mul_zero, add_zero]
  | .neg a, hm, h => by
    simp only [UE.val, map_neg, akcC_deriv hR a hm h, neg_zero]
  | .inv a, hm, h => by
    simp only [UE.val, Derivation.leibniz_inv, akcC_deriv hR a hm h, smul_zero]
  | .root n a, hm, h => by
    simp only [akcC, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha := akcC_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.2
    have h1 := hR.1 n a (hm _ (by simp [UE.nodes]))
    show (ρ (.root n a))′ = 0
    by_cases h0 : ρ (.root n a) = 0
    · rw [h0, map_zero]
    · have h2 : (ρ (.root n a) ^ n)′ = 0 := by rw [h1]; exact ha
      rw [Derivation.leibniz_pow] at h2
      simp only [nsmul_eq_mul, smul_eq_mul] at h2
      have h3 : (n : E) * ρ (.root n a) ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr h.1.ne') (pow_ne_zero _ h0)
      have h4 : (n : E) * ρ (.root n a) ^ (n - 1) * (ρ (.root n a))′ = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp h4).resolve_left h3
  | .exp a, hm, h => by
    have ha := akcC_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h
    have h1 := (hR.2.1 a (hm _ (by simp [UE.nodes]))).1
    show (ρ (.exp a))′ = 0
    rw [h1, ha, zero_mul]
  | .log a, hm, h => by
    have ha := akcC_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h
    have h1 := (hR.2.2.1 a (hm _ (by simp [UE.nodes]))).1
    show (ρ (.log a))′ = 0
    rw [h1, ha, zero_div]
  | .atan a, hm, h => by
    have ha := akcC_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h
    have h1 := (hR.2.2.2.1 a (hm _ (by simp [UE.nodes]))).1
    show (ρ (.atan a))′ = 0
    rw [h1, ha, zero_div]

lemma akcLin_deriv (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ m : UE,
    (∀ n ∈ m.nodes, n ∈ e.nodes) → akcLin m = true → (UE.val x ρ m)′′ = 0
  | .x, _, _ => by simp only [UE.val, hx, Derivation.map_one_eq_zero]
  | .cst q, _, _ => by rw [show (UE.val x ρ (.cst q))′ = 0 from Differential.deriv_ratCast_L q,
      map_zero]
  | .add a b, hm, h => by
    simp only [akcLin, Bool.and_eq_true] at h
    simp only [UE.val, map_add,
      akcLin_deriv hR hx a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1,
      akcLin_deriv hR hx b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2, add_zero]
  | .neg a, hm, h => by
    simp only [UE.val, map_neg, akcLin_deriv hR hx a hm h, neg_zero]
  | .mul a b, hm, h => by
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    have hmb : ∀ n ∈ b.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_right _ hn)
    simp only [akcLin, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha := akcC_deriv x ρ hR a hma h1
      have hb := akcLin_deriv hR hx b hmb h2
      simp only [UE.val, Derivation.leibniz, smul_eq_mul, ha, mul_zero, add_zero, hb]
    · have hb := akcC_deriv x ρ hR b hmb h2
      have ha := akcLin_deriv hR hx a hma h1
      simp only [UE.val, Derivation.leibniz, smul_eq_mul, hb, mul_zero, zero_add, ha]
  | .inv a, hm, h => by rw [akcC_deriv x ρ hR _ hm h, map_zero]
  | .root n a, hm, h => by rw [akcC_deriv x ρ hR _ hm h, map_zero]
  | .exp a, hm, h => by rw [akcC_deriv x ρ hR _ hm h, map_zero]
  | .log a, hm, h => by rw [akcC_deriv x ρ hR _ hm h, map_zero]
  | .atan a, hm, h => by rw [akcC_deriv x ρ hR _ hm h, map_zero]

lemma akcQ_val : ∀ (a : UE) (z : ℤ), akcQ a = some z → UE.val x ρ a = (z : E)
  | .cst q, z, h => by
    simp only [akcQ] at h
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    have : (q : ℚ) = (q.num : ℚ) := by
      rw [← Rat.num_div_den q, hq]; simp
    show ((q : ℚ) : E) = _
    rw [this]; push_cast; rfl
  | .x, _, h | .add _ _, _, h | .mul _ _, _, h | .neg _, _, h | .inv _, _, h | .root _ _, _, h
  | .exp _, _, h | .log _, _, h | .atan _, _, h => by simp [akcQ] at h

lemma akcRel_deriv (hR : Realizes x ρ e) (u : UE) : ∀ (v : UE) (k : ℤ), akcRel u v = some k →
    (∀ n ∈ v.nodes, n ∈ e.nodes) → (UE.val x ρ v)′ = k * (UE.val x ρ u)′ := by
  intro v
  induction v with
  | neg a iha =>
    intro k h hm
    rw [akcRel] at h
    split_ifs at h with hvu
    · obtain rfl := Option.some.inj h
      rw [← hvu]; simp
    · obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [UE.val, map_neg, iha k' hk' hm]
      push_cast; ring
  | mul a b iha ihb =>
    intro k h hm
    rw [akcRel] at h
    split_ifs at h with hvu
    · obtain rfl := Option.some.inj h
      rw [← hvu]; simp
    · obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
      have hb := ihb k' hk' (fun n hn ↦ hm n (List.mem_append_right _ hn))
      have ha : UE.val x ρ a = (z : E) := akcQ_val x ρ a z hz
      have ha' : (UE.val x ρ a)′ = 0 := by rw [ha]; exact Derivation.map_intCast _ z
      show (UE.val x ρ a * UE.val x ρ b)′ = _
      rw [Derivation.leibniz, ha', hb, ha, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  | add a c iha ihc =>
    intro k h hm
    rw [akcRel] at h
    split_ifs at h with hvu hc
    · obtain rfl := Option.some.inj h
      rw [← hvu]; simp
    · have ha := iha k h (fun n hn ↦ hm n (List.mem_append_left _ hn))
      have hc' := akcC_deriv x ρ hR c (fun n hn ↦ hm n (List.mem_append_right _ hn)) hc
      simp only [UE.val, map_add, ha, hc', add_zero]
  | _ =>
    intro k h _
    rw [akcRel] at h
    split_ifs at h with hvu
    · obtain rfl := Option.some.inj h
      rw [← hvu]; simp

/-- `(Tᵐ)′ = m d Tᵐ` when `T′ = d T`. -/
lemma pow_deriv_of {T d : E} (hT : T′ = d * T) : ∀ m : ℕ, (T ^ m)′ = m * d * T ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Derivation.leibniz, pow_deriv_of hT m, hT, smul_eq_mul, smul_eq_mul]
    push_cast; ring

/-- `V′ = k d V`, `T′ = d T`, `T ≠ 0`: `V = C Tᵏ` with `C` constant. -/
lemma exp_rel_const {T V d : E} (hT0 : T ≠ 0) (hT : T′ = d * T) (k : ℤ)
    (hV : V′ = k * d * V) : ∃ C : E, C′ = 0 ∧ V = C * T ^ k := by
  rcases k with m | m
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hV
    refine ⟨V / T ^ m, ?_, ?_⟩
    · rw [Derivation.leibniz_div, pow_deriv_of hT, hV, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]
      field_simp
  · refine ⟨V * T ^ (m + 1), ?_, ?_⟩
    · rw [Derivation.leibniz, pow_deriv_of hT, hV, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    · rw [zpow_negSucc]
      field_simp

/-- The variable: `x`, or a realized exponential. -/
def VarOK (e t : UE) : Prop := t = .x ∨ ∃ u, t = .exp u ∧ UE.exp u ∈ e.nodes

lemma exp_mem_cl (hR : Realizes x ρ e) {t u v : UE} (htu : t = .exp u)
    (hte : UE.exp u ∈ e.nodes) (hv : UE.exp v ∈ e.nodes) (k : ℤ) (hk : akcRel u v = some k)
    (hvn : ∀ n ∈ v.nodes, n ∈ e.nodes) (hun : ∀ n ∈ u.nodes, n ∈ e.nodes) :
    ∃ C : E, C′ = 0 ∧ ρ (.exp v) = C * UE.val x ρ t ^ k := by
  subst htu
  have hT := hR.2.1 u hte
  have hV := hR.2.1 v hv
  have hrel := akcRel_deriv x ρ hR u v k hk hvn
  refine exp_rel_const hT.2 hT.1 k ?_
  rw [hV.1, hrel]

lemma akcIn_mem (hR : Realizes x ρ e) (t y : UE) (ht : VarOK e t)
    (htn : ∀ n ∈ t.nodes, n ∈ e.nodes) :
    ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e.nodes) → akcIn t y m = true →
      UE.val x ρ m ∈ CL (constants E) {UE.val x ρ t, UE.val x ρ y} := by
  intro m
  induction m with
  | x =>
    intro _ h
    simp only [akcIn, akcC, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · rw [← h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [← h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
  | add a b iha ihb =>
    intro hm h
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    have hmb : ∀ n ∈ b.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_right _ hn)
    unfold akcIn at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | ⟨h1, h2⟩
    · exact mem_cl_R (akcC_deriv x ρ hR _ hm h)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)
    · exact Subfield.add_mem _ (iha hma h1) (ihb hmb h2)
  | mul a b iha ihb =>
    intro hm h
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    have hmb : ∀ n ∈ b.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_right _ hn)
    unfold akcIn at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | ⟨h1, h2⟩
    · exact mem_cl_R (akcC_deriv x ρ hR _ hm h)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)
    · exact Subfield.mul_mem _ (iha hma h1) (ihb hmb h2)
  | neg a iha =>
    intro hm h
    unfold akcIn at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · exact mem_cl_R (akcC_deriv x ρ hR _ hm h)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)
    · exact Subfield.neg_mem _ (iha hm h)
  | inv a iha =>
    intro hm h
    unfold akcIn at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · exact mem_cl_R (akcC_deriv x ρ hR _ hm h)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)
    · exact Subfield.inv_mem _ (iha hm h)
  | exp v _ =>
    intro hm h
    unfold akcIn at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · exact mem_cl_R (akcC_deriv x ρ hR _ hm h)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)
    · rcases ht with rfl | ⟨u, rfl, hte⟩
      · simp at h
      · simp only [Option.isSome_iff_exists] at h
        obtain ⟨k, hk⟩ := h
        have hvn : ∀ n ∈ v.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
        have hun : ∀ n ∈ u.nodes, n ∈ e.nodes := fun n hn ↦ htn n (List.mem_append_left _ hn)
        obtain ⟨C, hC, hV⟩ := exp_mem_cl x ρ hR rfl hte (hm _ (by simp [UE.nodes])) k hk hvn hun
        show ρ (.exp v) ∈ _
        rw [hV]
        exact Subfield.mul_mem _ (mem_cl_R hC)
          (Subfield.zpow_mem _ (mem_cl_S (Set.mem_insert _ _)) k)
  | _ =>
    intro hm h
    unfold akcIn at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false] at h
    rcases h with (h | h) | h
    · exact mem_cl_R (akcC_deriv x ρ hR _ hm h)
    · rw [h]; exact mem_cl_S (Set.mem_insert _ _)
    · rw [h]; exact mem_cl_S (Set.mem_insert_of_mem _ rfl)

lemma akcDeg_poly (hR : Realizes x ρ e) (t : UE) (ht : VarOK e t)
    (htn : ∀ n ∈ t.nodes, n ∈ e.nodes) :
    ∀ (m : UE) (d : ℕ), (∀ n ∈ m.nodes, n ∈ e.nodes) → akcDeg t m = some d →
      ∃ p : (constants E)[X], p.natDegree ≤ d ∧ UE.val x ρ m = aeval (UE.val x ρ t) p := by
  intro m
  induction m with
  | add a b iha ihb =>
    intro d hm h
    unfold akcDeg at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      exact ⟨C ⟨_, akcC_deriv x ρ hR _ hm h1⟩, by simp, by rw [aeval_C]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨X, natDegree_X_le, by rw [h2, aeval_X]⟩
    · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨p, hp, hpv⟩ := iha i (fun n hn ↦ hm n (List.mem_append_left _ hn)) hi
      obtain ⟨q, hq, hqv⟩ := ihb j (fun n hn ↦ hm n (List.mem_append_right _ hn)) hj
      refine ⟨p + q, (natDegree_add_le _ _).trans (max_le_max hp hq), ?_⟩
      simp only [UE.val, hpv, hqv, map_add]
  | mul a b iha ihb =>
    intro d hm h
    unfold akcDeg at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      exact ⟨C ⟨_, akcC_deriv x ρ hR _ hm h1⟩, by simp, by rw [aeval_C]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨X, natDegree_X_le, by rw [h2, aeval_X]⟩
    · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨p, hp, hpv⟩ := iha i (fun n hn ↦ hm n (List.mem_append_left _ hn)) hi
      obtain ⟨q, hq, hqv⟩ := ihb j (fun n hn ↦ hm n (List.mem_append_right _ hn)) hj
      refine ⟨p * q, natDegree_mul_le.trans (add_le_add hp hq), ?_⟩
      simp only [UE.val, hpv, hqv, map_mul]
  | neg a iha =>
    intro d hm h
    unfold akcDeg at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      exact ⟨C ⟨_, akcC_deriv x ρ hR _ hm h1⟩, by simp, by rw [aeval_C]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨X, natDegree_X_le, by rw [h2, aeval_X]⟩
    · obtain ⟨p, hp, hpv⟩ := iha d hm h
      exact ⟨-p, by rwa [natDegree_neg], by simp only [UE.val, hpv, map_neg]⟩
  | exp v _ =>
    intro d hm h
    unfold akcDeg at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      exact ⟨C ⟨_, akcC_deriv x ρ hR _ hm h1⟩, by simp, by rw [aeval_C]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨X, natDegree_X_le, by rw [h2, aeval_X]⟩
    · rcases ht with rfl | ⟨u, rfl, hte⟩
      · simp at h
      · simp only at h
        obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
        split_ifs at h with hk0
        obtain rfl := Option.some.inj h
        have hvn : ∀ n ∈ v.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
        have hun : ∀ n ∈ u.nodes, n ∈ e.nodes := fun n hn ↦ htn n (List.mem_append_left _ hn)
        obtain ⟨C', hC, hV⟩ := exp_mem_cl x ρ hR rfl hte (hm _ (by simp [UE.nodes])) k hk hvn hun
        refine ⟨C ⟨C', hC⟩ * X ^ k.toNat, ?_, ?_⟩
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · show ρ (.exp v) = _
          rw [hV, map_mul, map_pow, aeval_X, aeval_C]
          congr 1
          rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
  | _ =>
    intro d hm h
    unfold akcDeg at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      exact ⟨C ⟨_, akcC_deriv x ρ hR _ hm h1⟩, by simp, by rw [aeval_C]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨X, natDegree_X_le, by rw [h2, aeval_X]⟩
    all_goals simp at h

/-- A polynomial of degree `≤ 2` over the constants. -/
lemma aeval_le2 (T : E) (p : (constants E)[X]) (hp : p.natDegree ≤ 2) :
    aeval T p = (p.coeff 2 : E) * T ^ 2 + (p.coeff 1 : E) * T + (p.coeff 0 : E) := by
  rw [aeval_eq_sum_range' (n := 3) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Algebra.smul_def]
  change (p.coeff 0 : E) * 1 + (p.coeff 1 : E) * T + (p.coeff 2 : E) * T ^ 2 = _
  ring

lemma aeval_le1 (T : E) (p : (constants E)[X]) (hp : p.natDegree ≤ 1) :
    aeval T p = (p.coeff 1 : E) * T + (p.coeff 0 : E) := by
  rw [aeval_eq_sum_range' (n := 2) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Algebra.smul_def]
  change (p.coeff 0 : E) * 1 + (p.coeff 1 : E) * T = _
  ring

end Sem

lemma akcVars_ok (e t : UE) (ht : t ∈ akcVars e) :
    VarOK e t ∧ (∀ n ∈ t.nodes, n ∈ e.nodes) ∧
      (t = .x ∨ ∃ u, t = .exp u ∧ akcLin u = true) := by
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨Or.inl rfl, by simp [UE.nodes], Or.inl rfl⟩
  · obtain ⟨hte, hf⟩ := List.mem_filter.mp ht
    cases t with
    | exp u =>
      simp only [Bool.and_eq_true] at hf
      refine ⟨Or.inr ⟨u, rfl, hte⟩, fun n hn ↦ ?_, Or.inr ⟨u, rfl, hf.1⟩⟩
      exact akc_nodes_trans hn _ hte
    | _ => simp at hf

/-- **`akcDecide` is correct**: an answer is the decision (always *elementary*) for the value
of `e` in every differential field in which the nodes of `e` are realized, whatever its
constants are. -/
theorem akcDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE)
    (ans : Bool) (h : akcDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hR : Realizes x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold akcDecide at h
  split at h
  · simp at h
  next y ys hys =>
    split at h
    next k a₀ =>
      split_ifs at h with hany
      obtain rfl := Option.some.inj h
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      obtain ⟨t, ht, hcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hin, hok⟩ := hcond
      obtain ⟨hvar, htn, htkind⟩ := akcVars_ok e t ht
      have hye : UE.root k a₀ ∈ e.nodes := by
        have : UE.root k a₀ ∈ akcRads e := by rw [hys]; exact List.mem_cons_self
        exact (List.mem_filter.mp this).1
      have ha₀n : ∀ n ∈ a₀.nodes, n ∈ e.nodes := fun n hn ↦
        akc_nodes_trans (List.mem_append_left _ hn) _ hye
      have hyk := hR.1 k a₀ hye
      -- the curve
      have hrel : ConRel (constants E) (UE.val x ρ t) (UE.val x ρ (.root k a₀)) := by
        unfold akcOK at hok
        split at hok
        next d hd =>
          obtain ⟨p, hp, hpv⟩ := akcDeg_poly x ρ hR t hvar htn a₀ d ha₀n hd
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨rfl, hd2⟩ | ⟨hk0, hd1⟩
          · refine Or.inl ⟨p.coeff 2, (p.coeff 2).2, p.coeff 1, (p.coeff 1).2, p.coeff 0,
              (p.coeff 0).2, ?_⟩
            show ρ (.root 2 a₀) ^ 2 = _
            rw [hyk, hpv, aeval_le2 _ p (hp.trans hd2)]
          · refine Or.inr ⟨k, hk0, p.coeff 1, (p.coeff 1).2, p.coeff 0, (p.coeff 0).2, ?_⟩
            show ρ (.root k a₀) ^ k = _
            rw [hyk, hpv, aeval_le1 _ p (hp.trans hd1)]
        next => simp at hok
      -- `t′ ∈ C(t, y)`
      have ht' : (UE.val x ρ t)′ ∈ CL (constants E) {UE.val x ρ t, UE.val x ρ (.root k a₀)} := by
        rcases htkind with rfl | ⟨u, rfl, hu⟩
        · show x′ ∈ _
          rw [hx]
          exact Subfield.one_mem _
        · have hte : UE.exp u ∈ e.nodes := by
            rcases hvar with h1 | ⟨u', h1, h2⟩
            · simp at h1
            · cases h1; exact h2
          have hT := hR.2.1 u hte
          have hun : ∀ n ∈ u.nodes, n ∈ e.nodes := fun n hn ↦ htn n (List.mem_append_left _ hn)
          have hu' := akcLin_deriv x ρ hR hx u hun hu
          show (ρ (.exp u))′ ∈ _
          rw [hT.1]
          exact Subfield.mul_mem _ (mem_cl_R hu') (mem_cl_S (Set.mem_insert _ _))
      exact conic_elem (constants E) (fun r hr ↦ hr) x (UE.val x ρ t)
        (UE.val x ρ (.root k a₀)) hx hrel ht' (akcIn_mem x ρ hR t _ hvar htn e (fun _ h ↦ h) hin)
    next => simp at h

/-- `akcDecide` in the shape of the deciders of the library (`UOK`). -/
theorem akcDecide_ok : UOK akcDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦ akcDecide_spec e ans h x ρ hx hR

/-- `akcDecide`, else `x g(x²)` read as `g(w)/2` first (`uDecideSqG`): `x/√(x⁴ + √3)`,
`x ∛(x² + √2)`. -/
def akcDecideA (e : UE) : Option Bool :=
  (akcDecide e).orElse fun _ ↦ uDecideSqG akcDecide e

/-- **`akcDecideA` is correct** (`akcDecide_spec`, `uDecideSqG_spec`). -/
theorem akcDecideA_ok : UOK akcDecideA := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold akcDecideA at h
  cases h1 : akcDecide e with
  | some b =>
    rw [h1] at h
    simp only [Option.orElse] at h
    obtain rfl := Option.some.inj h
    exact akcDecide_spec e b h1 x ρ hx hR
  | none =>
    rw [h1] at h
    simp only [Option.orElse] at h
    exact uDecideSqG_spec akcDecide
      (fun e₀ a₀ h₀ _ _ _ _ _ _ _ _ _ _ _ _ x₀ ρ₀ hx₀ hR₀ _ ↦ akcDecide_spec e₀ a₀ h₀ x₀ ρ₀ hx₀ hR₀)
      e ans h hC hc x ρ hx hR hG

end Uni
