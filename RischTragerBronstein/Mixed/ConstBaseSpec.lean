import RischTragerBronstein.Mixed.ConstBase

/-!
# Constant bases: the theorems

`cbNorm_spec`: under `Realizes`, `ExpHom`, `LogQ` (the exponential and logarithm nodes are values
of the exponential and logarithm functions, `ConstBase.lean`), the rewritten expression
`cbNorm e` has a realization with the same value, satisfying the equations of its nodes,
generating the same field, and with `LogLin`. `cbDecide_spec`: every answer of `cbDecide` is the
decision.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open UE CPoly Biquad

/-! ### The semantics -/

section Sem

variable {E : Type*} [Field E] [CharZero E]

/-- **The constant logarithm nodes are values of the logarithm** on positive rationals: an integer
combination `∑ kᵢ log aᵢ` of logarithm nodes of `e` of positive rational constants `cᵢ` is `0`
when `∏ cᵢ^{kᵢ} = 1` (`log(ab) = log a + log b`) and transcendental over `ℚ` otherwise
(Hermite–Lindemann). True of the real logarithm. -/
def LogQ (ρ : UE → E) (e : UE) : Prop :=
  ∀ l : List (UE × ℤ), (∀ q ∈ l, ∃ a c, q.1 = .log a ∧ q.1 ∈ e.nodes ∧ cval a = some c ∧ 0 < c) →
    (formPi l = 1 → (l.map fun q ↦ (q.2 : E) * ρ q.1).sum = 0) ∧
    (formPi l ≠ 1 → RFC.Transc (algebraMap ℚ E) (l.map fun q ↦ (q.2 : E) * ρ q.1).sum)

/-- **The exponential nodes are values of the exponential function**: an integer relation
`∑ kᵢ aᵢ = ∑ mⱼ log bⱼ` between the arguments of exponential nodes of `e` and constant logarithm
nodes of `e` (`bⱼ` positive rationals) gives `∏ exp(aᵢ)^{kᵢ} = ∏ bⱼ^{mⱼ}`. True of the
exponential function (`exp(∑ kᵢ aᵢ) = ∏ exp(aᵢ)^{kᵢ}`, `exp(log b) = b`). -/
def ExpHom (x : E) (ρ : UE → E) (e : UE) : Prop :=
  ∀ l m : List (UE × ℤ), (∀ q ∈ l, ∃ a, q.1 = .exp a ∧ q.1 ∈ e.nodes) →
    (∀ q ∈ m, ∃ a c, q.1 = .log a ∧ q.1 ∈ e.nodes ∧ cval a = some c ∧ 0 < c) →
    (l.map fun q ↦ (q.2 : E) * val x ρ (argOf q.1)).sum = (m.map fun q ↦ (q.2 : E) * ρ q.1).sum →
    wprod ρ l = (formPi m : E)

/-- `ExpHom` gives the relations `ExpRel` of the function semantics `RealizesF`. -/
theorem ExpHom.expRel {x : E} {ρ : UE → E} {e : UE} (h : ExpHom x ρ e) : ExpRel x ρ e := by
  intro a b ha hb m n hmn
  have h1 := h [(.exp a, m), (.exp b, -n)] [] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨a, rfl, ha⟩
    · exact ⟨b, rfl, hb⟩) (by simp) (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argOf]
    push_cast
    rw [hmn]; ring)
  simp only [wprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    zpow_neg, formPi, Rat.cast_one] at h1
  by_cases hb0 : ρ (.exp b) ^ n = 0
  · rw [hb0, inv_zero, mul_zero] at h1
    exact absurd h1 zero_ne_one
  · exact (mul_inv_eq_one₀ hb0).mp h1

end Sem

/-! ### Constant expressions and linear expressions -/

section Lin

variable {E : Type*} [Field E] [CharZero E] (x : E)

lemma cval_spec (ρ : UE → E) : ∀ (a : UE) (c : ℚ), cval a = some c → val x ρ a = (c : E)
  | .cst q, c, h => by simp only [cval, Option.some.injEq] at h; subst h; rfl
  | .add a b, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, cval_spec ρ a p hp, cval_spec ρ b q hq]; push_cast; rfl
  | .mul a b, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, cval_spec ρ a p hp, cval_spec ρ b q hq]; push_cast; rfl
  | .neg a, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, cval_spec ρ a p hp]; push_cast; rfl
  | .inv a, c, h => by
    simp only [cval] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, cval_spec ρ a p hp]; push_cast; rfl
  | .x, _, h => by simp [cval] at h
  | .root _ _, _, h => by simp [cval] at h
  | .exp _, _, h => by simp [cval] at h
  | .log _, _, h => by simp [cval] at h
  | .atan _, _, h => by simp [cval] at h

/-- The value of a linear expression. -/
noncomputable def ev (ρ : UE → E) (v : LV) : E := P x v.1 + (v.2.map fun q ↦ P x q.2 * ρ q.1).sum

variable (ρ : UE → E)

lemma ev_add (v w : LV) : ev x ρ (lvAdd v w) = ev x ρ v + ev x ρ w := by
  simp only [ev, lvAdd, P_add, List.map_append, List.sum_append]; ring

lemma sum_map_P_mul (p : CPoly ℚ) (l : List (UE × CPoly ℚ)) :
    ((l.map fun q ↦ (q.1, CPoly.mul p q.2)).map fun q ↦ P x q.2 * ρ q.1).sum =
      P x p * (l.map fun q ↦ P x q.2 * ρ q.1).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, P_mul]; ring

lemma ev_smul (p : CPoly ℚ) (v : LV) : ev x ρ (lvSmul p v) = P x p * ev x ρ v := by
  simp only [ev, lvSmul, P_mul]
  rw [sum_map_P_mul]; ring

lemma P_zero_of_isZero {p : CPoly ℚ} (h : isZero p = true) : P x p = 0 := by
  simp only [P, (isZero_iff p).mp h, map_zero]

lemma sum_zero_of_all {l : List (UE × CPoly ℚ)} (h : l.all (fun q ↦ isZero q.2) = true) :
    (l.map fun q ↦ P x q.2 * ρ q.1).sum = 0 := by
  rw [List.all_eq_true] at h
  exact List.sum_eq_zero fun z hz ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    rw [P_zero_of_isZero x (h q hq), zero_mul]

lemma ev_pure {v : LV} {p : CPoly ℚ} (h : lvPure v = some p) : ev x ρ v = P x p := by
  unfold lvPure at h
  split_ifs at h with hv
  cases h
  rw [ev, sum_zero_of_all x ρ hv, add_zero]

/-- **The linear expression has the value of the term.** -/
lemma lin_spec (tv : UE → Option LV) (ρ' : UE → E)
    (htv : ∀ t v, tv t = some v → ρ' t = ev x ρ v) :
    ∀ (u : UE) (w : LV), lin tv u = some w → val x ρ' u = ev x ρ w
  | .x, w, h => by
    simp only [lin, Option.some.injEq] at h; subst h
    simp [ev, UE.val, P_X]
  | .cst q, w, h => by
    simp only [lin, Option.some.injEq] at h; subst h
    simp [ev, UE.val, P_cst]
  | .add a b, w, h => by
    simp only [lin] at h
    obtain ⟨va, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, ev_add, lin_spec tv ρ' htv a va ha, lin_spec tv ρ' htv b vb hb]
  | .neg a, w, h => by
    simp only [lin] at h
    obtain ⟨va, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, ev_smul, lin_spec tv ρ' htv a va ha, P_cst]; push_cast; ring
  | .mul a b, w, h => by
    simp only [lin] at h
    obtain ⟨va, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    rw [UE.val, lin_spec tv ρ' htv a va ha, lin_spec tv ρ' htv b vb hb]
    split at h
    · rename_i p hp
      cases h
      rw [ev_smul, ev_pure x ρ hp]
    · split at h
      · rename_i p hp
        cases h
        rw [ev_smul, ev_pure x ρ hp, mul_comm]
      · cases h
  | .inv a, w, h => by
    simp only [lin] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h0
    cases h
    rw [UE.val, cval_spec x ρ' a c hc]
    simp [ev, P_cst]
  | .root n a, w, h => by simp only [lin] at h; exact htv _ _ h
  | .exp a, w, h => by simp only [lin] at h; exact htv _ _ h
  | .log a, w, h => by simp only [lin] at h; exact htv _ _ h
  | .atan a, w, h => by simp only [lin] at h; exact htv _ _ h

/-- The nodes of a linear expression come from the valuation. -/
lemma lin_keys (tv : UE → Option LV) (K : UE → Prop)
    (htk : ∀ t v, tv t = some v → ∀ q ∈ v.2, K q.1) :
    ∀ (u : UE) (w : LV), lin tv u = some w → ∀ q ∈ w.2, K q.1
  | .x, w, h => by simp only [lin, Option.some.injEq] at h; subst h; simp
  | .cst _, w, h => by simp only [lin, Option.some.injEq] at h; subst h; simp
  | .add a b, w, h => by
    simp only [lin] at h
    obtain ⟨va, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact lin_keys tv K htk a va ha q hq
    · exact lin_keys tv K htk b vb hb q hq
  | .neg a, w, h => by
    simp only [lin] at h
    obtain ⟨va, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact lin_keys tv K htk a va ha q' hq'
  | .mul a b, w, h => by
    simp only [lin] at h
    obtain ⟨va, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact lin_keys tv K htk b vb hb q' hq'
    · split at h
      · cases h
        intro q hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact lin_keys tv K htk a va ha q' hq'
      · cases h
  | .inv a, w, h => by
    simp only [lin] at h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h
    cases h
    simp
  | .root n a, w, h => by simp only [lin] at h; exact htk _ _ h
  | .exp a, w, h => by simp only [lin] at h; exact htk _ _ h
  | .log a, w, h => by simp only [lin] at h; exact htk _ _ h
  | .atan a, w, h => by simp only [lin] at h; exact htk _ _ h

/-! ### Collecting the terms -/

lemma sum_insL (s : UE × CPoly ℚ) : ∀ l : List (UE × CPoly ℚ),
    ((insL s l).map fun q ↦ P x q.2 * ρ q.1).sum =
      P x s.2 * ρ s.1 + (l.map fun q ↦ P x q.2 * ρ q.1).sum
  | [] => by simp [insL]
  | t :: l => by
    unfold insL
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, P_add, h]; ring
    · simp only [List.map_cons, List.sum_cons, sum_insL s l]; ring

lemma sum_colL : ∀ l : List (UE × CPoly ℚ),
    ((colL l).map fun q ↦ P x q.2 * ρ q.1).sum = (l.map fun q ↦ P x q.2 * ρ q.1).sum
  | [] => rfl
  | s :: l => by
    simp only [colL, sum_insL, sum_colL l, List.map_cons, List.sum_cons]

lemma keys_insL (K : UE → Prop) (s : UE × CPoly ℚ) (hs : K s.1) :
    ∀ l : List (UE × CPoly ℚ), (∀ q ∈ l, K q.1) → ∀ q ∈ insL s l, K q.1
  | [], _ => by simp [insL, hs]
  | t :: l, hl => by
    unfold insL
    split_ifs with h
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hl t List.mem_cons_self
      · exact hl q (List.mem_cons_of_mem _ hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hl _ List.mem_cons_self
      · exact keys_insL K s hs l (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)) q hq

lemma keys_colL (K : UE → Prop) : ∀ l : List (UE × CPoly ℚ), (∀ q ∈ l, K q.1) →
    ∀ q ∈ colL l, K q.1
  | [], _ => by simp [colL]
  | s :: l, hl => keys_insL K s (hl s List.mem_cons_self) (colL l)
      (keys_colL K l fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))

lemma P_of_isC {p : CPoly ℚ} (h : isC p = true) : P x p = ((p.headD 0 : ℚ) : E) := by
  rcases p with _ | ⟨c, l⟩
  · simp [P_nil]
  · have hl : P x l = 0 := P_zero_of_isZero x (by simpa [isC] using h)
    rw [P_cons, hl]; simp

lemma ev_zero {v : LV} (h : lvZero v = true) : ev x ρ v = 0 := by
  simp only [lvZero, Bool.and_eq_true] at h
  rw [ev, P_zero_of_isZero x h.1, ← sum_colL, sum_zero_of_all x ρ h.2, add_zero]

variable [Differential E]

lemma ev_const {v : LV} (h : lvConst v = true) (hk : ∀ q ∈ v.2, (ρ q.1)′ = 0) :
    (ev x ρ v)′ = 0 := by
  simp only [lvConst, Bool.and_eq_true, List.all_eq_true] at h
  have hk' := keys_colL (fun t ↦ (ρ t)′ = 0) v.2 hk
  rw [ev, ← sum_colL, P_of_isC x h.1, map_add, Differential.deriv_ratCast_L, zero_add,
    map_list_sum, List.map_map]
  refine List.sum_eq_zero fun z hz ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  simp only [Function.comp_apply]
  rw [P_of_isC x (h.2 q hq), Derivation.leibniz, Differential.deriv_ratCast_L, hk' q hq]
  simp

end Lin

/-! ### Integer combinations -/

section Form

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma lvForm_spec {v : LV} {l : List (UE × ℤ)} (h : lvForm v = some l) :
    ev x ρ v = (l.map fun q ↦ (q.2 : E) * ρ q.1).sum ∧ ∀ q ∈ l, ∃ q' ∈ v.2, q'.1 = q.1 := by
  unfold lvForm at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  refine ⟨?_, ?_⟩
  · rw [ev, P_zero_of_isZero x hc.1, zero_add, ← sum_colL, List.map_map]
    congr 1
    refine List.map_congr_left fun q hq ↦ ?_
    simp only [Function.comp_apply]
    rw [P_of_isC x (hc.2 q hq).1]
    congr 1
    rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (hc.2 q hq).2]
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact keys_colL (fun t ↦ ∃ q' ∈ v.2, q'.1 = t) v.2 (fun r hr ↦ ⟨r, hr, rfl⟩) q₀ hq₀

lemma formLV_spec (tv : UE → Option LV) (htv : ∀ t v, tv t = some v → ρ t = ev x ρ v) :
    ∀ (l : List (UE × ℤ)) (w : LV), formLV tv l = some w →
      ev x ρ w = (l.map fun q ↦ (q.2 : E) * val x ρ (argOf q.1)).sum
  | [], w, h => by simp only [formLV, Option.some.injEq] at h; subst h; simp [ev, P_nil]
  | q :: l, w, h => by
    simp only [formLV] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ev_add, ev_smul, formLV_spec tv htv l w' hw', ← lin_spec x ρ tv ρ htv _ v hv, P_cst,
      List.map_cons, List.sum_cons]
    push_cast; ring

lemma formLV_keys (tv : UE → Option LV) (K : UE → Prop)
    (htk : ∀ t v, tv t = some v → ∀ q ∈ v.2, K q.1) :
    ∀ (l : List (UE × ℤ)) (w : LV), formLV tv l = some w → ∀ q ∈ w.2, K q.1
  | [], w, h => by simp only [formLV, Option.some.injEq] at h; subst h; simp
  | q :: l, w, h => by
    simp only [formLV] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp h
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact lin_keys tv K htk _ v hv r' hr'
    · exact formLV_keys tv K htk l w' hw' r hr

lemma wprod_append (l₁ l₂ : List (UE × ℤ)) : wprod ρ (l₁ ++ l₂) = wprod ρ l₁ * wprod ρ l₂ := by
  simp [wprod, List.map_append, List.prod_append]

lemma wprod_scF (n : ℤ) : ∀ l : List (UE × ℤ), wprod ρ (scF n l) = wprod ρ l ^ n
  | [] => by simp [wprod, scF]
  | q :: l => by
    have ih := wprod_scF n l
    simp only [scF] at ih ⊢
    rw [List.map_cons, wprod_cons, wprod_cons, ih, mul_zpow, mul_comm n q.2, zpow_mul]

lemma sum_scF (n : ℤ) (f : UE → E) (l : List (UE × ℤ)) :
    ((scF n l).map fun q ↦ (q.2 : E) * f q.1).sum = (n : E) * (l.map fun q ↦ (q.2 : E) * f q.1).sum := by
  induction l with
  | nil => simp [scF]
  | cons q l ih =>
    simp only [scF, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

lemma formPi_scF (n : ℤ) : ∀ l : List (UE × ℤ), formPi (scF n l) = formPi l ^ n
  | [] => by simp [formPi, scF]
  | q :: l => by
    have ih := formPi_scF n l
    simp only [formPi, scF, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, mul_zpow, ← zpow_mul, mul_comm q.2 n]

lemma formPi_append (l₁ l₂ : List (UE × ℤ)) : formPi (l₁ ++ l₂) = formPi l₁ * formPi l₂ := by
  simp [formPi, List.map_append, List.prod_append]

lemma wprod_map_neg (l : List UE) :
    wprod ρ (l.map fun t ↦ (t, (-1 : ℤ))) = ((l.map ρ).prod)⁻¹ := by
  induction l with
  | nil => simp [wprod]
  | cons t l ih =>
    rw [List.map_cons, wprod_cons, ih, List.map_cons, List.prod_cons, mul_inv]
    simp

end Form

/-! ### The checks -/

namespace CBPlan

variable (D : CBPlan)

lemma cLogB_spec {e t : UE} (h : cLogB e t = true) :
    ∃ a c, t = .log a ∧ t ∈ e.nodes ∧ cval a = some c ∧ 0 < c ∧ logCv t = c := by
  unfold cLogB at h
  split at h
  · rename_i a
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i c hc
      exact ⟨a, c, rfl, h1, hc, by simpa using h2, by simp [logCv, hc]⟩
    · cases h2
  · cases h

/-- The checks, as propositions. -/
structure OKP (e : UE) : Prop where
  ls : ∀ t ∈ D.Ls, cLogB e t = true
  nodes : ∀ s ∈ e.nodes, isExp s = true ∨ s ∈ D.Ls
  bs : ∀ q ∈ D.bs, 0 < q.1 ∧ q.1 ≠ 1 ∧ (∀ r ∈ q.2, r.1 ∈ D.Ls) ∧ formPi q.2 = q.1
  gs : ∀ g ∈ D.gs, (∀ r ∈ g.2, r.1 ∈ e.nodes ∧ isExp r.1 = true) ∧
    ∃ wA wX, lin D.tvN g.1 = some wA ∧ formLV D.tvL g.2 = some wX ∧
      lvConst (lvAdd wA (lvSmul [-1] wX)) = true
  lg : ∀ lr ∈ D.lg, lr.1 ∈ D.Ls ∧
    ∃ w l, lin D.tvN lr.2 = some w ∧ lvForm (lvSubNode w lr.1) = some l ∧ formPi l = 1
  mt : ∀ m ∈ D.mt, (∀ t ∈ m.1, t ∈ e.nodes ∧ isExp t = true) ∧
    ∃ w l, formLV D.tvL (m.1.map (fun t ↦ (t, -1)) ++ D.wordOf m.2.1) = some w ∧
      lvForm w = some l ∧ m.2.2 * formPi l = 1
  cover : ∀ s ∈ e.nodes, isExp s = true → s ∈ D.en.map Prod.fst
  norm : ∃ e', D.norm e = some e' ∧ (∀ t ∈ e'.nodes, t ∈ D.newNodes) ∧
    ∀ tn ∈ D.en, tn.1 ∈ e.nodes ∧ isExp tn.1 = true ∧
      (∀ kg ∈ tn.2.zip D.gs, kg.1 = 0 ∨ UE.exp kg.2.1 ∈ e'.nodes) ∧
      ∃ w, formLV D.tvL ((tn.1, -1) :: D.wordOf tn.2) = some w ∧ lvConst w = true

lemma ok_spec {e : UE} (h : D.ok e = true) : D.OKP e := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hls, hnd⟩, hbs⟩, hgs⟩, hlg⟩, hmt⟩, hcov⟩, hn⟩ := h
  refine ⟨hls, hnd, fun q hq ↦ ?_, fun g hg ↦ ?_, fun lr hlr ↦ ?_, fun m hm ↦ ?_,
    fun s hs hx ↦ ?_, ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hbs q hq
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2⟩ := hgs g hg
    refine ⟨fun r hr ↦ h1 r hr, ?_⟩
    split at h2
    · rename_i wA wX hA hX
      exact ⟨wA, wX, hA, hX, h2⟩
    · cases h2
  · obtain ⟨h1, h2⟩ := hlg lr hlr
    refine ⟨h1, ?_⟩
    split at h2
    · rename_i w hw
      split at h2
      · rename_i l hl
        exact ⟨w, l, hw, hl, by simpa using h2⟩
      · cases h2
    · cases h2
  · obtain ⟨h1, h2⟩ := hmt m hm
    refine ⟨fun t ht ↦ h1 t ht, ?_⟩
    split at h2
    · rename_i w hw
      split at h2
      · rename_i l hl
        exact ⟨w, l, hw, hl, by simpa using h2⟩
      · cases h2
    · cases h2
  · rcases hcov s hs with h | h
    · simp [hx] at h
    · exact h
  · split at hn
    · rename_i e' he'
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        beq_iff_eq] at hn
      refine ⟨e', he', hn.1, fun tn htn ↦ ?_⟩
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn.2 tn htn
      refine ⟨h1, h2, h3, ?_⟩
      split at h4
      · rename_i w hw
        exact ⟨w, hw, h4⟩
      · cases h4
    · cases hn

end CBPlan

/-! ### Lookups -/

lemma lookup_mem' {α β : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hab
      cases h
      have : a = a' := eq_of_beq hab
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' l a b h)

lemma find_fst {α β : Type*} [DecidableEq α] {l : List (α × β)} {a : α} {g : α × β}
    (hg : g ∈ l) (ha : g.1 = a) :
    ∃ g' ∈ l, g'.1 = a ∧ l.find? (fun h ↦ decide (h.1 = a)) = some g' := by
  have hs : (l.find? fun h ↦ decide (h.1 = a)).isSome := List.find?_isSome.mpr ⟨g, hg, by simp [ha]⟩
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨g', List.mem_of_find?_eq_some hg', ?_, hg'⟩
  simpa using List.find?_some hg'

namespace CBPlan

variable (D : CBPlan)

lemma bForm_spec {b : ℚ} {F : List (UE × ℤ)} (h : D.bForm b = some F) :
    ∃ q ∈ D.bs, q.1 = b ∧ q.2 = F := by
  unfold bForm at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, rfl⟩

lemma bForm_exists {q : ℚ × List (UE × ℤ)} (hq : q ∈ D.bs) :
    ∃ F, D.bForm q.1 = some F := by
  obtain ⟨q', -, -, h⟩ := find_fst hq rfl
  exact ⟨q'.2, by simp [bForm, h]⟩

lemma gWord_spec {g : UE × List (UE × ℤ)} (hg : g ∈ D.gs) :
    ∃ g' ∈ D.gs, g'.1 = g.1 ∧ D.gWord g.1 = g'.2 := by
  obtain ⟨g', hg', h1, h2⟩ := find_fst hg rfl
  exact ⟨g', hg', h1, by simp [gWord, h2]⟩

lemma gWord_mem {A : UE} {q : UE × ℤ} (hq : q ∈ D.gWord A) : ∃ g ∈ D.gs, q ∈ g.2 := by
  unfold gWord at hq
  rcases h : D.gs.find? (fun g ↦ decide (g.1 = A)) with _ | g
  · rw [h] at hq; simp at hq
  · rw [h] at hq
    exact ⟨g, List.mem_of_find?_eq_some h, by simpa using hq⟩

lemma wordOf_mem {n : List ℤ} {q : UE × ℤ} (hq : q ∈ D.wordOf n) :
    ∃ g ∈ D.gs, ∃ q' ∈ g.2, q'.1 = q.1 := by
  unfold wordOf at hq
  obtain ⟨kg, -, hq⟩ := List.mem_flatMap.mp hq
  unfold scF at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  obtain ⟨g, hg, hq'⟩ := D.gWord_mem hq₀
  exact ⟨g, hg, q₀, hq', rfl⟩

lemma isExp_spec {t : UE} (h : isExp t = true) : ∃ a, t = .exp a := by
  cases t <;> simp_all [isExp]

lemma newNodes_cases {t : UE} (ht : t ∈ D.newNodes) :
    (∃ g ∈ D.gs, t = .exp g.1) ∨ ∃ q ∈ D.bs, t = .log (.cst q.1) := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨g, hg, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨q, hq, rfl⟩

section Real

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

/-- **The new realization**: a generator is its word in the exponential nodes of `e`, a new
`log b` the combination of logarithm nodes of `e` given by the word of `b`. -/
noncomputable def rho : UE → E
  | .exp A => wprod ρ (D.gWord A)
  | .log (.cst b) =>
    match D.tvN (.log (.cst b)) with
    | some v => ev x ρ v
    | none => 0
  | _ => 0

lemma rho_tvN : ∀ t v, D.tvN t = some v → D.rho x ρ t = ev x ρ v := by
  intro t v h
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | a | _ <;> try simp [tvN] at h
  rcases a with _ | b | _ | _ | _ | _ | _ | _ | _ | _ <;> try simp [tvN] at h
  have h' : D.tvN (.log (.cst b)) = some v := by simpa [tvN] using h
  simp only [rho, h']

lemma tvN_keys : D.OKP e → ∀ t v, D.tvN t = some v → ∀ q ∈ v.2, q.1 ∈ D.Ls := by
  intro hok t v h
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | a | _ <;> try simp [tvN] at h
  rcases a with _ | b | _ | _ | _ | _ | _ | _ | _ | _ <;> try simp [tvN] at h
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨q, hq, -, rfl⟩ := D.bForm_spec hF
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  exact (hok.bs q hq).2.2.1 r' hr'

lemma ev_form (F : List (UE × ℤ)) :
    ev x ρ ([], F.map fun q ↦ (q.1, [((q.2 : ℤ) : ℚ)])) = (F.map fun q ↦ (q.2 : E) * ρ q.1).sum := by
  simp only [ev, P_nil, zero_add, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ ↦ ?_
  simp [P_cst]

variable {e : UE} (hok : D.OKP e) (hR : Realizes x ρ e)
include hok hR

lemma ls_const : ∀ t ∈ D.Ls, (ρ t)′ = 0 := by
  intro t ht
  obtain ⟨a, c, rfl, hm, hc, -, -⟩ := cLogB_spec (hok.ls _ ht)
  rw [(hR.2.2.1 a hm).1, cval_spec x ρ a c hc, Differential.deriv_ratCast_L, zero_div]

lemma ls_logQ : ∀ t ∈ D.Ls, ∃ a c, t = .log a ∧ t ∈ e.nodes ∧ cval a = some c ∧ 0 < c := by
  intro t ht
  obtain ⟨a, c, h1, h2, h3, h4, -⟩ := cLogB_spec (hok.ls _ ht)
  exact ⟨a, c, h1, h2, h3, h4⟩

/-- **The replacements of the logarithm nodes have their values** (`LogQ`). -/
lemma lg_val (hL : LogQ ρ e) : ∀ lr ∈ D.lg, ∀ w, lin D.tvN lr.2 = some w → ρ lr.1 = ev x ρ w := by
  intro lr hlr w hw
  obtain ⟨hL1, w', l, hw', hl, hpi⟩ := hok.lg lr hlr
  rw [hw] at hw'
  obtain rfl := Option.some.inj hw'
  obtain ⟨hev, hkeys⟩ := lvForm_spec x ρ hl
  have hk : ∀ q ∈ l, q.1 ∈ D.Ls := by
    intro q hq
    obtain ⟨q', hq', hqq⟩ := hkeys q hq
    rw [← hqq]
    rcases List.mem_append.mp hq' with hq' | hq'
    · exact lin_keys D.tvN (· ∈ D.Ls) (D.tvN_keys hok) _ w hw q' hq'
    · simp only [List.mem_singleton] at hq'
      rw [hq']; exact hL1
  have h0 := (hL l fun q hq ↦ D.ls_logQ x ρ hok hR q.1 (hk q hq)).1 hpi
  rw [← hev] at h0
  simp only [ev, lvSubNode, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, P_cst] at h0
  simp only [ev]
  push_cast at h0
  linear_combination -h0

lemma tvL_valid (hL : LogQ ρ e) : ∀ t v, D.tvL t = some v → ρ t = ev x ρ v := by
  intro t v h
  unfold tvL at h
  obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.mp h
  exact D.lg_val x ρ hok hR hL (t, r) (lookup_mem' _ _ _ hr) v hv

lemma tvL_keys : ∀ t v, D.tvL t = some v → ∀ q ∈ v.2, q.1 ∈ D.Ls := by
  intro t v h
  unfold tvL at h
  obtain ⟨r, -, hv⟩ := Option.bind_eq_some_iff.mp h
  exact lin_keys D.tvN (· ∈ D.Ls) (D.tvN_keys hok) r v hv

/-- A word in the exponential nodes of `e`: nonzero, with the logarithmic derivative given by the
arguments. -/
lemma word_logDeriv (l : List (UE × ℤ)) (hl : ∀ q ∈ l, q.1 ∈ e.nodes ∧ isExp q.1 = true) :
    wprod ρ l ≠ 0 ∧
      logDeriv (wprod ρ l) = ((l.map fun q ↦ (q.2 : E) * val x ρ (argOf q.1)).sum)′ := by
  have hne : ∀ q ∈ l, ρ q.1 ≠ 0 := fun q hq ↦ by
    obtain ⟨a, ha⟩ := isExp_spec (hl q hq).2
    rw [ha]; exact (hR.2.1 a (ha ▸ (hl q hq).1)).2
  refine ⟨wprod_ne_zero ρ l hne, ?_⟩
  rw [logDeriv_wprod ρ l hne, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq ↦ ?_
  obtain ⟨a, ha⟩ := isExp_spec (hl q hq).2
  obtain ⟨hd, h0⟩ := hR.2.1 a (ha ▸ (hl q hq).1)
  simp only [Function.comp_apply, ha, argOf]
  rw [Differential.logDeriv, hd, mul_div_assoc, div_self h0, mul_one, Derivation.leibniz]
  simp

/-- **The equation of a generator.** -/
lemma gen_eq (hL : LogQ ρ e) {g : UE × List (UE × ℤ)} (hg : g ∈ D.gs) :
    (wprod ρ g.2)′ = (val x (D.rho x ρ) g.1)′ * wprod ρ g.2 ∧ wprod ρ g.2 ≠ 0 := by
  obtain ⟨hmem, wA, wX, hA, hX, hc⟩ := hok.gs g hg
  obtain ⟨hne, hld⟩ := D.word_logDeriv x ρ hok hR g.2 hmem
  refine ⟨?_, hne⟩
  have hX' := formLV_spec x ρ D.tvL (D.tvL_valid x ρ hok hR hL) g.2 wX hX
  have hA' := lin_spec x ρ D.tvN (D.rho x ρ) (D.rho_tvN x ρ) g.1 wA hA
  have hkeys : ∀ q ∈ (lvAdd wA (lvSmul [-1] wX)).2, (ρ q.1)′ = 0 := by
    intro q hq
    apply D.ls_const x ρ hok hR
    rcases List.mem_append.mp hq with hq | hq
    · exact lin_keys D.tvN (· ∈ D.Ls) (D.tvN_keys hok) _ wA hA q hq
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact formLV_keys D.tvL (· ∈ D.Ls) (D.tvL_keys x ρ hok hR) _ wX hX q' hq'
  have h0 := ev_const x ρ hc hkeys
  rw [ev_add, ev_smul, P_cst, map_add] at h0
  have h1 : (val x (D.rho x ρ) g.1)′ = (ev x ρ wX)′ := by
    rw [hA']
    have : (((-1 : ℚ) : E) * ev x ρ wX)′ = -(ev x ρ wX)′ := by
      rw [Derivation.leibniz, Differential.deriv_ratCast_L]; simp
    rw [this] at h0
    linear_combination h0
  rw [h1, hX', ← hld, Differential.logDeriv, div_mul_cancel₀ _ hne]

/-- **The products of exponential nodes are the words in the generators** (`ExpHom`). -/
lemma mt_val (hL : LogQ ρ e) (hE : ExpHom x ρ e) :
    ∀ m ∈ D.mt, (m.1.map ρ).prod = (m.2.2 : E) * wprod ρ (D.wordOf m.2.1) := by
  intro m hm
  obtain ⟨hmem, w, l, hw, hl, hr⟩ := hok.mt m hm
  have hΦ : ∀ q ∈ m.1.map (fun t ↦ (t, (-1 : ℤ))) ++ D.wordOf m.2.1,
      q.1 ∈ e.nodes ∧ isExp q.1 = true := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      exact hmem t ht
    · obtain ⟨g, hg, q', hq', hqq⟩ := D.wordOf_mem hq
      rw [← hqq]; exact (hok.gs g hg).1 q' hq'
  have hsum := formLV_spec x ρ D.tvL (D.tvL_valid x ρ hok hR hL) _ w hw
  obtain ⟨hev, hkeys⟩ := lvForm_spec x ρ hl
  have hlk : ∀ q ∈ l, q.1 ∈ D.Ls := by
    intro q hq
    obtain ⟨q', hq', hqq⟩ := hkeys q hq
    rw [← hqq]
    exact formLV_keys D.tvL (· ∈ D.Ls) (D.tvL_keys x ρ hok hR) _ w hw q' hq'
  have h1 := hE _ l (fun q hq ↦ by
    obtain ⟨a, ha⟩ := isExp_spec (hΦ q hq).2
    exact ⟨a, ha, ha ▸ (hΦ q hq).1⟩) (fun q hq ↦ D.ls_logQ x ρ hok hR q.1 (hlk q hq))
    (hsum.symm.trans hev)
  rw [wprod_append, wprod_map_neg] at h1
  have hne : (m.1.map ρ).prod ≠ 0 := by
    intro h0
    rw [List.prod_eq_zero_iff] at h0
    obtain ⟨t, ht, h0⟩ := List.mem_map.mp h0
    obtain ⟨a, rfl⟩ := isExp_spec (hmem t ht).2
    exact (hR.2.1 a (hmem _ ht).1).2 h0
  have hr' : (m.2.2 : E) * (formPi l : E) = 1 := by exact_mod_cast hr
  calc (m.1.map ρ).prod = (m.1.map ρ).prod * ((m.2.2 : E) * (formPi l : E)) := by
        rw [hr', mul_one]
    _ = (m.2.2 : E) * ((m.1.map ρ).prod * (formPi l : E)) := by ring
    _ = (m.2.2 : E) * wprod ρ (D.wordOf m.2.1) := by
        rw [← h1, mul_inv_cancel_left₀ hne]

end Real

/-! ### The value -/

section Val

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

lemma val_foldl_mul (ρ' : UE → E) : ∀ (fs : List UE) (acc : UE),
    val x ρ' (fs.foldl .mul acc) = val x ρ' acc * (fs.map (val x ρ')).prod
  | [], acc => by simp
  | f :: fs, acc => by
    rw [List.foldl_cons, val_foldl_mul ρ' fs, List.map_cons, List.prod_cons, UE.val]; ring

lemma val_prodT (ρ' : UE → E) (fs : List UE) :
    val x ρ' (prodT fs) = (fs.map (val x ρ')).prod := by
  rcases fs with _ | ⟨f, fs⟩
  · simp [prodT, UE.val]
  · rw [prodT, val_foldl_mul, List.map_cons, List.prod_cons]

lemma wprod_flatMap {α : Type*} (f : α → List (UE × ℤ)) :
    ∀ L : List α, wprod ρ (L.flatMap f) = (L.map fun a ↦ wprod ρ (f a)).prod
  | [] => by simp [wprod]
  | a :: L => by rw [List.flatMap_cons, wprod_append, wprod_flatMap f L, List.map_cons,
      List.prod_cons]

lemma prod_filterMap_word : ∀ L : List (ℤ × UE × List (UE × ℤ)),
    ((L.filterMap fun kg ↦ if kg.1 = 0 then none else some (depPowZU (.exp kg.2.1) kg.1)).map
      (val x (D.rho x ρ))).prod = (L.map fun kg ↦ wprod ρ (scF kg.1 (D.gWord kg.2.1))).prod
  | [] => by simp
  | kg :: L => by
    rw [List.filterMap_cons, List.map_cons, List.prod_cons, wprod_scF]
    split_ifs with hk
    · rw [prod_filterMap_word L, hk, zpow_zero, one_mul]
    · rw [List.map_cons, List.prod_cons, prod_filterMap_word L, val_depPowZU x _ _ _ hk]
      rfl

/-- **The value of a word in the generators.** -/
lemma val_mkWord (n : List ℤ) : val x (D.rho x ρ) (D.mkWord n) = wprod ρ (D.wordOf n) := by
  rw [mkWord, val_prodT, prod_filterMap_word, wordOf, wprod_flatMap]

/-- The value of an optional rest. -/
noncomputable def valO (ρ' : UE → E) : Option UE → E
  | none => 1
  | some r => val x ρ' r

lemma fin_val (hmt : ∀ m ∈ D.mt, (m.1.map ρ).prod = (m.2.2 : E) * wprod ρ (D.wordOf m.2.1)) :
    ∀ (p : Option UE × List UE) (r : UE), D.fin p = some r →
      val x (D.rho x ρ) r = valO x (D.rho x ρ) p.1 * (p.2.map ρ).prod := by
  rintro ⟨o, es⟩ r h
  rcases es with _ | ⟨t, es⟩
  · simp only [fin, Option.some.injEq] at h
    subst h
    rcases o with _ | r₀ <;> simp [valO, UE.val]
  · simp only [fin] at h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := hmt _ (lookup_mem' _ _ _ hn)
    simp only at hm ⊢
    have hv : val x (D.rho x ρ) (D.mkMono n.2 n.1) = (n.2 : E) * wprod ρ (D.wordOf n.1) := by
      unfold mkMono
      split_ifs with h1
      · rw [val_mkWord, h1]; simp
      · rw [UE.val, val_mkWord]; rfl
    rcases o with _ | r₀
    · simp only [mulO, valO, one_mul]; rw [hv, hm]
    · simp only [mulO, valO, UE.val]; rw [hv, hm]

lemma sm_val (hlg : ∀ lr ∈ D.lg, ρ lr.1 = val x (D.rho x ρ) lr.2)
    (hmt : ∀ m ∈ D.mt, (m.1.map ρ).prod = (m.2.2 : E) * wprod ρ (D.wordOf m.2.1)) :
    ∀ (u : UE) (p : Option UE × List UE), D.sm u = some p →
      val x ρ u = valO x (D.rho x ρ) p.1 * (p.2.map ρ).prod
  | .x, p, h => by simp only [sm, Option.some.injEq] at h; subst h; simp [valO, UE.val]
  | .cst q, p, h => by simp only [sm, Option.some.injEq] at h; subst h; simp [valO, UE.val]
  | .add a b, p, h => by
    simp only [sm] at h
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, sm_val hlg hmt a pa ha, sm_val hlg hmt b pb hb, ← D.fin_val x ρ hmt pa ra hra,
      ← D.fin_val x ρ hmt pb rb hrb]
    simp [valO, UE.val]
  | .mul a b, p, h => by
    simp only [sm] at h
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, sm_val hlg hmt a pa ha, sm_val hlg hmt b pb hb, List.map_append, List.prod_append]
    rcases pa.1 with _ | ra <;> rcases pb.1 with _ | rb <;> simp [valO, UE.val] <;> ring
  | .neg a, p, h => by
    simp only [sm] at h
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ra, hra, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, sm_val hlg hmt a pa ha, ← D.fin_val x ρ hmt pa ra hra]
    simp [valO, UE.val]
  | .inv a, p, h => by
    simp only [sm] at h
    obtain ⟨pa, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ra, hra, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, sm_val hlg hmt a pa ha, ← D.fin_val x ρ hmt pa ra hra]
    simp [valO, UE.val]
  | .exp a, p, h => by
    simp only [sm, Option.some.injEq] at h; subst h; simp [valO, UE.val]
  | .log a, p, h => by
    simp only [sm] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [valO, List.map_nil, List.prod_nil, mul_one, UE.val]
    exact hlg _ (lookup_mem' _ _ _ hr)
  | .root _ _, p, h => by simp [sm] at h
  | .atan _, p, h => by simp [sm] at h

end Val

section Norm

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
variable {e : UE} (hok : D.OKP e) (hR : Realizes x ρ e)
include hok hR

/-- **The value is preserved.** -/
lemma norm_val (hL : LogQ ρ e) (hE : ExpHom x ρ e) {e' : UE} (he' : D.norm e = some e') :
    val x (D.rho x ρ) e' = val x ρ e := by
  have hlg : ∀ lr ∈ D.lg, ρ lr.1 = val x (D.rho x ρ) lr.2 := by
    intro lr hlr
    obtain ⟨-, w, -, hw, -, -⟩ := hok.lg lr hlr
    rw [D.lg_val x ρ hok hR hL lr hlr w hw, lin_spec x ρ D.tvN (D.rho x ρ) (D.rho_tvN x ρ) _ w hw]
  have hmt := D.mt_val x ρ hok hR hL hE
  unfold norm sub at he'
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp he'
  obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp hr
  rw [D.sm_val x ρ hlg hmt e p hp, ← D.fin_val x ρ hmt p r hr]
  unfold pad
  split <;> simp [UE.val]

/-- The new `log b`: the combination of the word of `b`. -/
lemma rho_log {q : ℚ × List (UE × ℤ)} (hq : q ∈ D.bs) :
    ∃ F, D.bForm q.1 = some F ∧ formPi F = q.1 ∧ (∀ r ∈ F, r.1 ∈ D.Ls) ∧ 0 < q.1 ∧
      D.rho x ρ (.log (.cst q.1)) = (F.map fun r ↦ (r.2 : E) * ρ r.1).sum := by
  obtain ⟨F, hF⟩ := D.bForm_exists hq
  obtain ⟨q', hq', h1, rfl⟩ := D.bForm_spec hF
  obtain ⟨hpos, -, hk, hpi⟩ := hok.bs q' hq'
  refine ⟨q'.2, hF, by rw [hpi, h1], hk, h1 ▸ hpos, ?_⟩
  rw [D.rho_tvN x ρ (.log (.cst q.1)) ([], q'.2.map fun r ↦ (r.1, [((r.2 : ℤ) : ℚ)]))
    (by simp [tvN, hF]), ev_form]

/-- **The new expression is realized.** -/
lemma norm_realizes (hL : LogQ ρ e) {e' : UE} (hn : ∀ t ∈ e'.nodes, t ∈ D.newNodes) :
    Realizes x (D.rho x ρ) e' := by
  refine ⟨fun n a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun c hm hc ↦ ?_⟩
  · rcases D.newNodes_cases (hn _ hm) with ⟨g, -, h⟩ | ⟨q, -, h⟩ <;> cases h
  · rcases D.newNodes_cases (hn _ hm) with ⟨g, hg, h⟩ | ⟨q, -, h⟩
    · simp only [UE.exp.injEq] at h
      subst h
      obtain ⟨g', hg', h1, h2⟩ := D.gWord_spec hg
      have := D.gen_eq x ρ hok hR hL hg'
      rw [h1] at this
      simp only [rho, h2]
      exact this
    · cases h
  · rcases D.newNodes_cases (hn _ hm) with ⟨g, -, h⟩ | ⟨q, hq, h⟩
    · cases h
    · simp only [UE.log.injEq] at h
      subst h
      obtain ⟨F, -, -, hk, hpos, hv⟩ := D.rho_log x ρ hok hR hq
      refine ⟨?_, by simpa [UE.val] using hpos.ne'⟩
      rw [hv]
      simp only [UE.val, Differential.deriv_ratCast_L, zero_div, map_list_sum, List.map_map]
      refine List.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      simp only [Function.comp_apply]
      have hz : ((r.2 : ℤ) : E)′ = 0 := by
        rw [← Rat.cast_intCast]; exact Differential.deriv_ratCast_L _
      rw [Derivation.leibniz, D.ls_const x ρ hok hR _ (hk r hr), hz]
      simp
  · rcases D.newNodes_cases (hn _ hm) with ⟨g, -, h⟩ | ⟨q, -, h⟩ <;> cases h
  · rcases D.newNodes_cases (hn _ hm) with ⟨g, -, h⟩ | ⟨q, hq, h⟩
    · cases h
    · simp only [UE.log.injEq, UE.cst.injEq] at h
      subst h
      obtain ⟨F, -, hpi, hk, -, hv⟩ := D.rho_log x ρ hok hR hq
      rw [hv]
      exact (hL F fun r hr ↦ D.ls_logQ x ρ hok hR r.1 (hk r hr)).2 (by rw [hpi]; exact hc)

/-- **`LogLin` for the new expression.** -/
lemma norm_logLin (hL : LogQ ρ e) {e' : UE} (hn : ∀ t ∈ e'.nodes, t ∈ D.newNodes) :
    LogLin (D.rho x ρ) e' := by
  intro l hl hs
  have hF : ∀ p ∈ l, ∃ F, D.bForm p.1 = some F ∧ formPi F = p.1 ∧ (∀ r ∈ F, r.1 ∈ D.Ls) ∧
      D.rho x ρ (.log (.cst p.1)) = (F.map fun r ↦ (r.2 : E) * ρ r.1).sum := by
    intro p hp
    rcases D.newNodes_cases (hn _ (hl p hp).1) with ⟨g, -, h⟩ | ⟨q, hq, h⟩
    · cases h
    · simp only [UE.log.injEq, UE.cst.injEq] at h
      rw [h]
      obtain ⟨F, h1, h2, h3, -, h4⟩ := D.rho_log x ρ hok hR hq
      exact ⟨F, h1, h2, h3, h4⟩
  have key : ∀ l' : List (ℚ × ℤ), (∀ p ∈ l', ∃ F, D.bForm p.1 = some F ∧ formPi F = p.1 ∧
      (∀ r ∈ F, r.1 ∈ D.Ls) ∧
      D.rho x ρ (.log (.cst p.1)) = (F.map fun r ↦ (r.2 : E) * ρ r.1).sum) →
      (∀ r ∈ l'.flatMap (fun p ↦ scF p.2 ((D.bForm p.1).getD [])), r.1 ∈ D.Ls) ∧
      formPi (l'.flatMap fun p ↦ scF p.2 ((D.bForm p.1).getD [])) =
        (l'.map fun p ↦ p.1 ^ p.2).prod ∧
      ((l'.flatMap fun p ↦ scF p.2 ((D.bForm p.1).getD [])).map
        fun r ↦ (r.2 : E) * ρ r.1).sum =
        (l'.map fun p ↦ (p.2 : E) * D.rho x ρ (.log (.cst p.1))).sum := by
    intro l' hl'
    induction l' with
    | nil => simp [formPi]
    | cons p l' ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih fun q hq ↦ hl' q (List.mem_cons_of_mem _ hq)
      obtain ⟨F, h1, h2, h3, h4⟩ := hl' p List.mem_cons_self
      refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
      · rw [List.flatMap_cons] at hr
        rcases List.mem_append.mp hr with hr | hr
        · rw [h1, Option.getD_some] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          exact h3 r' hr'
        · exact ih1 r hr
      · rw [List.flatMap_cons, formPi_append, ih2, formPi_scF, h1, Option.getD_some, h2,
          List.map_cons, List.prod_cons]
      · rw [List.flatMap_cons, List.map_append, List.sum_append, ih3, h1, Option.getD_some,
          sum_scF, List.map_cons, List.sum_cons, h4]
  obtain ⟨hΨk, hpi, hsum⟩ := key l hF
  set Ψ := l.flatMap fun p ↦ scF p.2 ((D.bForm p.1).getD []) with hΨ
  by_contra hne
  have ht := (hL Ψ fun r hr ↦ D.ls_logQ x ρ hok hR r.1 (hΨk r hr)).2 (by rw [hpi]; exact hne)
  have := ht Polynomial.X Polynomial.X_ne_zero
  rw [Polynomial.eval₂_X, hsum] at this
  exact this hs

end Norm

/-! ### The field -/

section Gen

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (x : E) (ρ : UE → E)
variable {e : UE} (hok : D.OKP e) (hR : Realizes x ρ e)
include hok hR

/-- **The field is still generated** by `x` and the values of the new nodes. -/
lemma norm_gen (hL : LogQ ρ e) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (hG : Gen Kc x ρ e) {e' : UE}
    (hen : ∀ tn ∈ D.en, tn.1 ∈ e.nodes ∧ isExp tn.1 = true ∧
      (∀ kg ∈ tn.2.zip D.gs, kg.1 = 0 ∨ UE.exp kg.2.1 ∈ e'.nodes) ∧
      ∃ w, formLV D.tvL ((tn.1, -1) :: D.wordOf tn.2) = some w ∧ lvConst w = true) :
    Gen Kc x (D.rho x ρ) e' := by
  intro z
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField Kc E,
      F = adjoin Kc (insert x (D.rho x ρ '' {t | t ∈ e'.nodes})) := ⟨_, rfl⟩
  rw [← hF]
  have hmem : ∀ t ∈ e'.nodes, D.rho x ρ t ∈ F := fun t ht ↦ by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
  have hS : ∀ s ∈ e.nodes, ρ s ∈ (F : Set E) := by
    intro s hs
    rcases hok.nodes s hs with hx | hl
    · obtain ⟨tn, htn, rfl⟩ := List.mem_map.mp (hok.cover s hs hx)
      obtain ⟨h1, h2, hz, w, hw, hc⟩ := hen tn htn
      have hΦ : ∀ q ∈ (tn.1, (-1 : ℤ)) :: D.wordOf tn.2, q.1 ∈ e.nodes ∧ isExp q.1 = true := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨h1, h2⟩
        · obtain ⟨g, hg, q', hq', hqq⟩ := D.wordOf_mem hq
          rw [← hqq]; exact (hok.gs g hg).1 q' hq'
      obtain ⟨hne, hld⟩ := D.word_logDeriv x ρ hok hR _ hΦ
      have hsum := formLV_spec x ρ D.tvL (D.tvL_valid x ρ hok hR hL) _ w hw
      have hc0 : (ev x ρ w)′ = 0 := ev_const x ρ hc fun q hq ↦
        D.ls_const x ρ hok hR _ (formLV_keys D.tvL (· ∈ D.Ls) (D.tvL_keys x ρ hok hR) _ w hw q hq)
      have hcd : (wprod ρ ((tn.1, -1) :: D.wordOf tn.2))′ = 0 := by
        have : logDeriv (wprod ρ ((tn.1, -1) :: D.wordOf tn.2)) = 0 := by rw [hld, ← hsum, hc0]
        unfold Differential.logDeriv at this
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h hne
      obtain ⟨k, hk⟩ := hconst _ hcd
      have hW : wprod ρ (D.wordOf tn.2) ∈ F := by
        rw [wordOf, wprod_flatMap]
        refine list_prod_mem fun y hy ↦ ?_
        obtain ⟨kg, hkg, rfl⟩ := List.mem_map.mp hy
        rw [wprod_scF]
        rcases hz kg hkg with h0 | hm
        · rw [h0, zpow_zero]; exact one_mem F
        · exact zpow_mem (hmem _ hm) _
      have ht0 : ρ tn.1 ≠ 0 := by
        obtain ⟨a, ha⟩ := isExp_spec h2
        rw [ha]; exact (hR.2.1 a (ha ▸ h1)).2
      have heq : ρ tn.1 = wprod ρ (D.wordOf tn.2) / wprod ρ ((tn.1, -1) :: D.wordOf tn.2) := by
        rw [wprod_cons]
        have hW0 : wprod ρ (D.wordOf tn.2) ≠ 0 := by
          intro h0; apply hne; rw [wprod_cons, h0, mul_zero]
        simp only [zpow_neg, zpow_one]
        field_simp
      rw [heq]
      exact div_mem hW (hk ▸ F.algebraMap_mem k)
    · obtain ⟨k, hk⟩ := hconst _ (D.ls_const x ρ hok hR s hl)
      rw [← hk]; exact F.algebraMap_mem k
  have hxF : x ∈ (F : Set E) := by
    rw [hF]
    exact subset_adjoin _ _ (Set.mem_insert _ _)
  have := adjoin.mono Kc _ (F : Set E) (by
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact hxF
    · exact hS s hs) (hG z)
  exact (adjoin_le_iff.mpr le_rfl) this

end Gen

end CBPlan

/-! ### The theorems -/

section Main

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The normalization theorem**: under `Realizes`, `ExpHom` and `LogQ` (the nodes are values of
the exponential and logarithm functions), the rewritten expression `cbNorm e` has a realization
with the same value, satisfying the equations of its nodes, generating the same field, and
satisfying `LogLin`. -/
theorem cbNorm_spec (e : UE) (h : cbOK e = true)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hE : ExpHom x ρ e) (hL : LogQ ρ e)
    (hG : Gen Kc x ρ e) :
    ∃ ρ' : UE → E, Realizes x ρ' (cbNorm e) ∧ Gen Kc x ρ' (cbNorm e) ∧
      val x ρ' (cbNorm e) = val x ρ e ∧ LogLin ρ' (cbNorm e) := by
  unfold cbOK at h
  split at h
  · rename_i D hD
    have hok := D.ok_spec h
    obtain ⟨e', he', hn, hen⟩ := hok.norm
    have hc : cbNorm e = e' := by simp [cbNorm, hD, he']
    rw [hc]
    exact ⟨D.rho x ρ, D.norm_realizes x ρ hok hR hL hn, D.norm_gen x ρ hok hR hL hconst hG hen,
      D.norm_val x ρ hok hR hL hE he', D.norm_logLin x ρ hok hR hL hn⟩
  · cases h

end Main

section Dec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma cbOrElse {α : Type*} {a : Option α} {f : Unit → Option α} {v : α}
    (h : a.orElse f = some v) : a = some v ∨ f () = some v := by
  cases a with
  | none => exact Or.inr h
  | some u => exact Or.inl h

lemma cbTag {o : Option Bool} {s : String} {ans : Bool} {nm : String}
    (h : o.map (·, s) = some (ans, nm)) : o = some ans := by
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  rw [hb, he.1]

/-- **Every answer of `cbDecideT` is the decision** under `Realizes`, `ExpHom` and `LogQ`. -/
theorem cbDecideT_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (nm : String) (h : cbDecideT srch e = some (ans, nm))
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold cbDecideT at h
  split_ifs at h with hok
  obtain ⟨ρ', hR', hG', hv, hLL⟩ := cbNorm_spec e hok hconst x ρ hR hE hL hG
  rw [← hv]
  unfold cbRun at h
  rcases cbOrElse h with h | h
  · rcases cbOrElse h with h | h
    · rcases cbOrElse h with h | h
      · rcases cbOrElse h with h | h
        · rcases cbOrElse h with h | h
          · rcases cbOrElse h with h | h
            · rcases cbOrElse h with h | h
              · exact uDecideS_spec _ _ ans (cbTag h) hC hconst x ρ' hx hR' hG'
              · exact uDecide0_spec _ ans (cbTag h) hC hconst x ρ' hx hR' hG'
            · exact epDecide_spec _ ans (cbTag h) x ρ' hx hR'
          · exact logLinDecide_spec _ ans (cbTag h) hC x ρ' hx hR' hLL hG'
        · exact lpDecide_spec _ ans (cbTag h) hC x ρ' hx hR' hLL hG'
      · exact poleDecide_spec _ ans (cbTag h) hC x ρ' hx hR' hLL hG'
    · exact prodLLDecide_spec _ ans (cbTag h) hC hconst x ρ' hx hR' hLL hG'
  · exact uDecideE0_spec _ _ ans (cbTag h) hC hconst x ρ' hx hR' hG'

/-- **Every answer of `cbDecide` is the decision** under `Realizes`, `ExpHom` and `LogQ`. -/
theorem cbDecide_spec (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : cbDecide srch e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hE : ExpHom x ρ e)
    (hL : LogQ ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold cbDecide at h
  obtain ⟨⟨b, nm⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact cbDecideT_spec srch e b nm hb hC hconst x ρ hx hR hE hL hG

end Dec

end Uni
