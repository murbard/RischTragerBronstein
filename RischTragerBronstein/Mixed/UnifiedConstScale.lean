import RischTragerBronstein.Mixed.UnifiedConstSplit2

/-!
# Rescaling by a square-root constant chosen by an exponential

`e^{√2 x} √(x² + 1)`: with `κ = √2` (`κ² = d ∈ ℚ`) and `x = κ u`, the expression becomes
`κ^w e'(u)` with `e'` over `ℚ`: `e^{2u} √(2u² + 1)`. No extension is needed (`κ` is already in
the field): the derivation `κ d/dx` has `u′ = 1` (`hasElementaryIntegral_rescale_iff`), and `e'`
is decided by `D` in the same field with the rescaled derivation.

* `rsT k d` (`rsT_val`): the weighted reading, `x ↦ (u, 1)`, `κ ↦ (1, 1)`, sums of weights of
  equal parity (`κ^{w + 2j} = κ^w dʲ`), `exp`, `log`, `atan`, roots of arguments of weight `0`;
* the realization of `e'`: each node of `e'` takes the value of the node of `e` it comes from
  (`rsSrc`, a lookup checked by `rsOK`: the node map is checked node by node, so two syntactic
  forms of one node are never identified);
* **`rsDecide D`**, **`rsDecide_ok : UOK D → UOK (rsDecide D)`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE Curves.MT.Front CPoly

/-- An argument of even weight `2j` read with weight `0`: `κ^{2j} a' = dʲ a'`. -/
def rsN (d : ℚ) (r : UE × ℤ) : Option UE :=
  if r.2 % 2 = 0 then some (if r.2 = 0 then r.1 else .mul (.cst (d ^ (r.2 / 2))) r.1) else none

/-- **The weighted reading** `m = κ^w m'(u)`, `x = κ u`, `κ` the node `k` with `κ² = d`. -/
def rsT (k : UE) (d : ℚ) : UE → Option (UE × ℤ)
  | .x => some (.x, 1)
  | .cst q => some (.cst q, 0)
  | .add a b => (rsT k d a).bind fun ra ↦ (rsT k d b).bind fun rb ↦
      if ra.2 = rb.2 then some (.add ra.1 rb.1, ra.2)
      else if ra.2 + 2 * (((rb.2 - ra.2) / 2).toNat : ℤ) = rb.2 then
        some (.add ra.1 (.mul (.cst (d ^ ((rb.2 - ra.2) / 2).toNat)) rb.1), ra.2)
      else if rb.2 + 2 * (((ra.2 - rb.2) / 2).toNat : ℤ) = ra.2 then
        some (.add (.mul (.cst (d ^ ((ra.2 - rb.2) / 2).toNat)) ra.1) rb.1, rb.2)
      else none
  | .mul a b => (rsT k d a).bind fun ra ↦ (rsT k d b).map fun rb ↦
      (.mul ra.1 rb.1, ra.2 + rb.2)
  | .neg a => (rsT k d a).map fun ra ↦ (.neg ra.1, ra.2)
  | .inv a => (rsT k d a).map fun ra ↦ (.inv ra.1, -ra.2)
  | .root n a => if UE.root n a = k then some (.cst 1, 1)
      else (rsT k d a).bind fun ra ↦ (rsN d ra).map fun a' ↦ (.root n a', 0)
  | .exp a => (rsT k d a).bind fun ra ↦ (rsN d ra).map fun a' ↦ (.exp a', 0)
  | .log a => (rsT k d a).bind fun ra ↦ (rsN d ra).map fun a' ↦ (.log a', 0)
  | .atan a => (rsT k d a).bind fun ra ↦ (rsN d ra).map fun a' ↦ (.atan a', 0)

section Val

variable {E : Type*} [Field E] [CharZero E]

/-- **The value of the weighted reading.** -/
lemma rsT_val (k : UE) (d : ℚ) (x u κ : E) (ρ ρ' : UE → E) (hxu : x = κ * u) (hκ0 : κ ≠ 0)
    (hd : κ ^ 2 = (d : E)) (hk : ρ k = κ) (hkr : ∃ m b, k = UE.root m b) :
    ∀ (m m' : UE) (w : ℤ), rsT k d m = some (m', w) →
      (∀ n ∈ m.nodes, n ≠ k → ∀ n', rsT k d n = some (n', 0) → ρ' n' = ρ n) →
      UE.val x ρ m = κ ^ w * UE.val u ρ' m'
  | .x, m', w, h, _ => by
    simp only [rsT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val, hxu]
  | .cst q, m', w, h, _ => by
    simp only [rsT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val]
  | .add a b, m', w, h, hN => by
    simp only [rsT] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.bind_eq_some_iff.mp h
    have va := rsT_val k d x u κ ρ ρ' hxu hκ0 hd hk hkr a ra.1 ra.2 hra
      (fun n hn ↦ hN n (by simp [UE.nodes, hn]))
    have vb := rsT_val k d x u κ ρ ρ' hxu hκ0 hd hk hkr b rb.1 rb.2 hrb
      (fun n hn ↦ hN n (by simp [UE.nodes, hn]))
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [UE.val]
      rw [va, vb, h1]; ring
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : κ ^ rb.2 = κ ^ ra.2 * (d : E) ^ ((rb.2 - ra.2) / 2).toNat := by
        conv_lhs => rw [← h2]
        rw [zpow_add₀ hκ0, zpow_mul, zpow_natCast, zpow_ofNat, hd]
      simp only [UE.val]
      rw [va, vb, hj]
      push_cast; ring
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : κ ^ ra.2 = κ ^ rb.2 * (d : E) ^ ((ra.2 - rb.2) / 2).toNat := by
        conv_lhs => rw [← h3]
        rw [zpow_add₀ hκ0, zpow_mul, zpow_natCast, zpow_ofNat, hd]
      simp only [UE.val]
      rw [va, vb, hj]
      push_cast; ring
  | .mul a b, m', w, h, hN => by
    simp only [rsT] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have va := rsT_val k d x u κ ρ ρ' hxu hκ0 hd hk hkr a ra.1 ra.2 hra
      (fun n hn ↦ hN n (by simp [UE.nodes, hn]))
    have vb := rsT_val k d x u κ ρ ρ' hxu hκ0 hd hk hkr b rb.1 rb.2 hrb
      (fun n hn ↦ hN n (by simp [UE.nodes, hn]))
    simp only [UE.val]
    rw [va, vb, zpow_add₀ hκ0]; ring
  | .neg a, m', w, h, hN => by
    simp only [rsT] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have va := rsT_val k d x u κ ρ ρ' hxu hκ0 hd hk hkr a ra.1 ra.2 hra
      (fun n hn ↦ hN n (by simpa [UE.nodes] using hn))
    simp only [UE.val]
    rw [va]; ring
  | .inv a, m', w, h, hN => by
    simp only [rsT] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have va := rsT_val k d x u κ ρ ρ' hxu hκ0 hd hk hkr a ra.1 ra.2 hra
      (fun n hn ↦ hN n (by simpa [UE.nodes] using hn))
    simp only [UE.val]
    rw [va, mul_inv, zpow_neg]
  | .root n a, m', w, h, hN => by
    have hmem : UE.root n a ∈ (UE.root n a).nodes := by simp [UE.nodes]
    by_cases hr : UE.root n a = k
    · have h' := h
      simp only [rsT, if_pos hr, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      simp [UE.val, hr, hk]
    · have h' := h
      simp only [rsT, if_neg hr] at h'
      obtain ⟨ra, hra, h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨a', ha', h'⟩ := Option.map_eq_some_iff.mp h'
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have := hN _ hmem hr _ h
      simp [UE.val, this]
  | .exp a, m', w, h, hN => by
    have hmem : UE.exp a ∈ (UE.exp a).nodes := by simp [UE.nodes]
    have h' := h
    simp only [rsT] at h'
    obtain ⟨ra, hra, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨a', ha', h'⟩ := Option.map_eq_some_iff.mp h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have := hN _ hmem (by obtain ⟨m, b, rfl⟩ := hkr; simp) _ h
    simp [UE.val, this]
  | .log a, m', w, h, hN => by
    have hmem : UE.log a ∈ (UE.log a).nodes := by simp [UE.nodes]
    have h' := h
    simp only [rsT] at h'
    obtain ⟨ra, hra, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨a', ha', h'⟩ := Option.map_eq_some_iff.mp h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have := hN _ hmem (by obtain ⟨m, b, rfl⟩ := hkr; simp) _ h
    simp [UE.val, this]
  | .atan a, m', w, h, hN => by
    have hmem : UE.atan a ∈ (UE.atan a).nodes := by simp [UE.nodes]
    have h' := h
    simp only [rsT] at h'
    obtain ⟨ra, hra, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨a', ha', h'⟩ := Option.map_eq_some_iff.mp h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have := hN _ hmem (by obtain ⟨m, b, rfl⟩ := hkr; simp) _ h
    simp [UE.val, this]

/-- The value of an argument read with weight `0`. -/
lemma rsN_val (d : ℚ) (u κ : E) (ρ' : UE → E) (hκ0 : κ ≠ 0) (hd : κ ^ 2 = (d : E))
    (r : UE × ℤ) (a' : UE) (h : rsN d r = some a') :
    κ ^ r.2 * UE.val u ρ' r.1 = UE.val u ρ' a' := by
  unfold rsN at h
  split_ifs at h with h0 h1
  · obtain rfl := Option.some.inj h
    rw [h1, zpow_zero, one_mul]
  · obtain rfl := Option.some.inj h
    have h2 : r.2 = 2 * (r.2 / 2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h0)).symm
    have h3 : κ ^ r.2 = (d : E) ^ (r.2 / 2) := by
      conv_lhs => rw [h2]
      rw [zpow_mul, zpow_ofNat, hd]
    simp only [UE.val]
    rw [h3, Rat.cast_zpow]

end Val

/-! ### The node map, checked -/

/-- The pairs (node of `e'`, node of `e`). -/
def rsPairs (k : UE) (d : ℚ) (e : UE) : List (UE × UE) :=
  e.nodes.eraseDups.filterMap fun t ↦
    if t = k then none else (rsT k d t).map fun r ↦ (r.1, t)

/-- The node of `e` a node of `e'` comes from (a lookup; checked by `rsOK`). -/
def rsSrc (ps : List (UE × UE)) (t' : UE) : UE :=
  ((ps.find? fun p ↦ p.1 == t').map Prod.snd).getD t'

/-- A node of `e'` and its source: the same kind, the argument read with weight `0`. -/
def rsNodeOK (k : UE) (d : ℚ) (n t' : UE) : Bool :=
  match n, t' with
  | .exp a, .exp a' => (rsT k d a).bind (rsN d) == some a'
  | .log a, .log a' => (rsT k d a).bind (rsN d) == some a' &&
      (match a' with
       | .cst _ => a == a'
       | _ => true)
  | .atan a, .atan a' => (rsT k d a).bind (rsN d) == some a'
  | .root m a, .root m' a' => m == m' && !(UE.root m a == k) && (rsT k d a).bind (rsN d) == some a'
  | _, _ => false

/-- A node of `e` other than `k`: read with weight `0` as a node of `e'` whose source is it. -/
def rsIn (k : UE) (d : ℚ) (ps : List (UE × UE)) (e' t : UE) : Bool :=
  match rsT k d t with
  | some r => r.2 == 0 && decide (r.1 ∈ e'.nodes) && rsSrc ps r.1 == t
  | none => false

/-- **The checks**: every node of `e` other than `k` reads as a node of `e'` with weight `0` whose
source is that node; every node of `e'` has a source in `e` of the same kind. -/
def rsOK (k : UE) (d : ℚ) (e e' : UE) : Bool :=
  e.nodes.all (fun t ↦ t == k || rsIn k d (rsPairs k d e) e' t) &&
  e'.nodes.all (fun t' ↦ decide (rsSrc (rsPairs k d e) t' ∈ e.nodes) &&
    rsNodeOK k d (rsSrc (rsPairs k d e) t') t')

/-- The constant `d` of a node `root 2 (cst d)`, `d ≠ 0`. -/
def rsFind (e : UE) : Option ℚ :=
  e.nodes.findSome? fun t ↦ match t with
    | .root m (.cst d) => if m = 2 ∧ d ≠ 0 then some d else none
    | _ => none

/-- The gate (untrusted): `k` inside the argument of an exponential. -/
def rsGate (k e : UE) : Bool :=
  e.nodes.any fun t ↦ match t with
    | .exp a => decide (k ∈ a.nodes)
    | _ => false

/-- The gate on the rescaled expression (untrusted): its radicals are square roots of
polynomials of degree at most `2` (`e^{2u}(4u⁴ + 1)^{1/3}` ran over 20 s in `uDecideX`). -/
def rsGate2 (e' : UE) : Bool :=
  e'.nodes.all fun t ↦ match t with
    | .root n A => n == 2 && (match polyOf A with
        | some p => decide ((trim p).length ≤ 3)
        | none => false)
    | _ => true

/-- **The decision after rescaling** by `D`: a node `k = root 2 (cst d)`, `d ≠ 0`, inside the
argument of an exponential (the rescaling is for `e^{κ a(x)}`). -/
def rsDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  (rsFind e).bind fun d ↦
    if rsGate (.root 2 (.cst d)) e then
      (rsT (.root 2 (.cst d)) d e).bind fun r ↦
        if rsGate2 r.1 then
          if rsOK (.root 2 (.cst d)) d e r.1 then D r.1 else none
        else none
    else none

/-! ### Correctness -/

lemma rsNodeOK_spec (k : UE) (d : ℚ) (n t' : UE) (h : rsNodeOK k d n t' = true) :
    (∃ a a', n = .exp a ∧ t' = .exp a' ∧ (rsT k d a).bind (rsN d) = some a') ∨
    (∃ a a', n = .log a ∧ t' = .log a' ∧ (rsT k d a).bind (rsN d) = some a' ∧
      ∀ c : ℚ, a' = .cst c → a = .cst c) ∨
    (∃ a a', n = .atan a ∧ t' = .atan a' ∧ (rsT k d a).bind (rsN d) = some a') ∨
    (∃ m a a', n = .root m a ∧ t' = .root m a' ∧ UE.root m a ≠ k ∧
      (rsT k d a).bind (rsN d) = some a') := by
  cases n <;> cases t' <;> simp only [rsNodeOK, Bool.false_eq_true] at h
  · rename_i m a m' a'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨m, a, a', rfl, rfl, h1, h2⟩))
  · rename_i a a'
    simp only [beq_iff_eq] at h
    exact Or.inl ⟨a, a', rfl, rfl, h⟩
  · rename_i a a'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine Or.inr (Or.inl ⟨a, a', rfl, rfl, h.1, fun c hc ↦ ?_⟩)
    have h2 := h.2
    subst hc
    simpa using h2
  · rename_i a a'
    simp only [beq_iff_eq] at h
    exact Or.inr (Or.inr (Or.inl ⟨a, a', rfl, rfl, h⟩))

set_option maxHeartbeats 1600000 in
-- the rescaled derivation and the two realizations
/-- **`rsDecide` is correct** whenever `D` is. -/
theorem rsDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (rsDecide D) := by
  intro e ans h K F _ _ _ _ dF _ _ _ hC hc x ρ hx hR hG
  unfold rsDecide at h
  obtain ⟨d₀, hkd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hk, hd0⟩ : UE.root 2 (.cst d₀) ∈ e.nodes ∧ d₀ ≠ 0 := by
    obtain ⟨t, ht, h1⟩ := List.exists_of_findSome?_eq_some hkd
    cases t with
    | root m a =>
      cases a with
      | cst q =>
        simp only at h1
        split_ifs at h1 with hq
        obtain rfl := Option.some.inj h1
        obtain ⟨rfl, hq0⟩ := hq
        exact ⟨ht, hq0⟩
      | _ => simp at h1
    | _ => simp at h1
  split_ifs at h with hgate
  obtain ⟨⟨e', w⟩, hT, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hg2 hok
  have hDe : D e' = some ans := h
  set k := UE.root 2 (.cst d₀) with hkdef
  set κ := ρ k with hκdef
  have hκ2 : κ ^ 2 = (d₀ : F) := by
    have := hR.1 2 (.cst d₀) hk
    simpa [UE.val] using this
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hκ2
    exact hd0 (by exact_mod_cast hκ2.symm)
  have hκ' : κ′ = 0 := by
    have h1 : (κ ^ 2)′ = ((d₀ : F))′ := by rw [hκ2]
    rw [Derivation.leibniz_pow, Differential.deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h2 : (2 * κ) * κ′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hκ0)
  -- the checks
  simp only [rsOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hok
  obtain ⟨hok1, hok2⟩ := hok
  set ps := rsPairs k d₀ e
  have hsrc : ∀ t ∈ e.nodes, t ≠ k → ∃ t', rsT k d₀ t = some (t', 0) ∧ t' ∈ e'.nodes ∧
      rsSrc ps t' = t := by
    intro t ht htk
    have h1 := (hok1 t ht).resolve_left htk
    unfold rsIn at h1
    rcases hr : rsT k d₀ t with _ | ⟨t', w'⟩
    · rw [hr] at h1; cases h1
    · rw [hr] at h1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h1
      exact ⟨t', rfl, h2, h3⟩
  -- the new variable and derivation
  set u := κ⁻¹ * x with hudef
  have hxu : x = κ * u := by rw [hudef]; field_simp
  set ρ' : UE → F := fun t' ↦ ρ (rsSrc ps t') with hρ'
  have hN : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e.nodes) →
      ∀ n ∈ m.nodes, n ≠ k → ∀ n', rsT k d₀ n = some (n', 0) → ρ' n' = ρ n := by
    intro m hm n hn hnk n' hn'
    obtain ⟨t', ht', -, hs⟩ := hsrc n (hm n hn) hnk
    rw [hn'] at ht'
    obtain rfl : n' = t' := by injection ht' with h1; exact (Prod.mk.inj h1).1
    show ρ (rsSrc ps n') = ρ n
    rw [hs]
  have hvalm : ∀ m m' : UE, ∀ w : ℤ, rsT k d₀ m = some (m', w) →
      (∀ n ∈ m.nodes, n ∈ e.nodes) → UE.val x ρ m = κ ^ w * UE.val u ρ' m' :=
    fun m m' w hm hme ↦ rsT_val k d₀ x u κ ρ ρ' hxu hκ0 hκ2 rfl ⟨_, _, rfl⟩ m m' w hm (hN m hme)
  have hval := hvalm e e' w hT (fun _ h ↦ h)
  have hval0 : ∀ a₀ a', (rsT k d₀ a₀).bind (rsN d₀) = some a' → (∀ n ∈ a₀.nodes, n ∈ e.nodes) →
      UE.val x ρ a₀ = UE.val u ρ' a' := by
    intro a₀ a' h1 h2
    obtain ⟨ra, hra, hn⟩ := Option.bind_eq_some_iff.mp h1
    rw [hvalm a₀ ra.1 ra.2 hra h2]
    exact rsN_val d₀ u κ ρ' hκ0 hκ2 ra a' hn
  have hDd : ∀ z : F, (rescale dF κ).deriv z = κ * z′ := fun _ ↦ rfl
  have hu' : (rescale dF κ).deriv u = 1 := by
    rw [hDd, hudef, Derivation.leibniz, hx, Derivation.leibniz_inv, hκ']
    simp only [smul_eq_mul, mul_one, smul_zero, mul_zero, add_zero]
    field_simp
  -- the realization of `e'` for the rescaled derivation
  have hsub : ∀ t' ∈ e'.nodes, rsSrc ps t' ∈ e.nodes ∧ rsNodeOK k d₀ (rsSrc ps t') t' = true :=
    fun t' ht' ↦ hok2 t' ht'
  have hargs : ∀ n ∈ e.nodes, ∀ m ∈ n.nodes, m ∈ e.nodes := fun n hn m hm ↦
    akc_nodes_trans hm _ hn
  have hR' : @Realizes F _ _ (rescale dF κ) u ρ' e' := by
    refine ⟨fun m a hma ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun c hc' hc1 ↦ ?_⟩
    · obtain ⟨hs, hnk⟩ := hsub _ hma
      rcases rsNodeOK_spec k d₀ _ _ hnk with ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩ |
        ⟨_, _, _, h2, _⟩ | ⟨m₀, a₀, a', h1, h2, hne, hra⟩
      · cases h2
      · cases h2
      · cases h2
      · obtain ⟨rfl, rfl⟩ : m = m₀ ∧ a = a' := by injection h2 with h3 h4; exact ⟨h3, h4⟩
        have hs' : UE.root m a₀ ∈ e.nodes := by rw [← h1]; exact hs
        have hv := hval0 a₀ a hra (fun n hn ↦ hargs _ hs' n (by simp [UE.nodes, hn]))
        show ρ (rsSrc ps (.root m a)) ^ m = _
        rw [h1, hR.1 m a₀ hs', hv]
    · obtain ⟨hs, hnk⟩ := hsub _ ha
      rcases rsNodeOK_spec k d₀ _ _ hnk with ⟨a₀, a', h1, h2, hra⟩ | ⟨_, _, _, h2, _⟩ |
        ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩
      · obtain rfl : a = a' := by injection h2
        have hs' : UE.exp a₀ ∈ e.nodes := by rw [← h1]; exact hs
        have hv := hval0 a₀ a hra (fun n hn ↦ hargs _ hs' n (by simp [UE.nodes, hn]))
        have he := hR.2.1 a₀ hs'
        show (rescale dF κ).deriv (ρ (rsSrc ps (.exp a))) =
          (rescale dF κ).deriv (UE.val u ρ' a) * ρ (rsSrc ps (.exp a)) ∧
            ρ (rsSrc ps (.exp a)) ≠ 0
        rw [h1, hDd, hDd, ← hv, he.1]
        exact ⟨by ring, he.2⟩
      · cases h2
      · cases h2
      · cases h2
    · obtain ⟨hs, hnk⟩ := hsub _ ha
      rcases rsNodeOK_spec k d₀ _ _ hnk with ⟨_, _, _, h2, _⟩ | ⟨a₀, a', h1, h2, hra, -⟩ |
        ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩
      · cases h2
      · obtain rfl : a = a' := by injection h2
        have hs' : UE.log a₀ ∈ e.nodes := by rw [← h1]; exact hs
        have hv := hval0 a₀ a hra (fun n hn ↦ hargs _ hs' n (by simp [UE.nodes, hn]))
        have hl := hR.2.2.1 a₀ hs'
        show (rescale dF κ).deriv (ρ (rsSrc ps (.log a))) =
          (rescale dF κ).deriv (UE.val u ρ' a) / UE.val u ρ' a ∧ UE.val u ρ' a ≠ 0
        rw [h1, hDd, hDd, ← hv, hl.1]
        exact ⟨by ring, hl.2⟩
      · cases h2
      · cases h2
    · obtain ⟨hs, hnk⟩ := hsub _ ha
      rcases rsNodeOK_spec k d₀ _ _ hnk with ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩ |
        ⟨a₀, a', h1, h2, hra⟩ | ⟨_, _, _, _, h2, _⟩
      · cases h2
      · cases h2
      · obtain rfl : a = a' := by injection h2
        have hs' : UE.atan a₀ ∈ e.nodes := by rw [← h1]; exact hs
        have hv := hval0 a₀ a hra (fun n hn ↦ hargs _ hs' n (by simp [UE.nodes, hn]))
        have hat := hR.2.2.2.1 a₀ hs'
        show (rescale dF κ).deriv (ρ (rsSrc ps (.atan a))) =
          (rescale dF κ).deriv (UE.val u ρ' a) / (1 + UE.val u ρ' a ^ 2) ∧
            1 + UE.val u ρ' a ^ 2 ≠ 0
        rw [h1, hDd, hDd, ← hv, hat.1]
        exact ⟨by ring, hat.2⟩
      · cases h2
    · obtain ⟨hs, hnk⟩ := hsub _ hc'
      rcases rsNodeOK_spec k d₀ _ _ hnk with ⟨_, _, _, h2, _⟩ | ⟨a₀, a', h1, h2, -, hcst⟩ |
        ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩
      · cases h2
      · injection h2 with h3
        have h4 := hcst c h3.symm
        subst h4
        show ∀ P : ℚ[X], P ≠ 0 → P.eval₂ (algebraMap ℚ F) (ρ (rsSrc ps (.log (.cst c)))) ≠ 0
        have hs' : UE.log (.cst c) ∈ e.nodes := by rw [← h1]; exact hs
        rw [h1]
        exact hR.2.2.2.2 c hs' hc1
      · cases h2
      · cases h2
  -- the field is generated by `u` and the nodes of `e'`
  have hκK : κ ∈ Set.range (algebraMap K F) := hc κ hκ'
  have hG' : UE.Gen K u ρ' e' := by
    intro z
    set T := IntermediateField.adjoin K (insert u (ρ' '' {t | t ∈ e'.nodes})) with hT'
    have hκT : κ ∈ T := by
      obtain ⟨c, hc⟩ := hκK
      rw [← hc]; exact T.algebraMap_mem c
    have huT : u ∈ T := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro s (rfl | ⟨t, ht, rfl⟩)
    · rw [hxu]; exact T.mul_mem hκT huT
    · by_cases htk : t = k
      · rw [htk]; exact hκT
      · obtain ⟨t', -, ht', hs⟩ := hsrc t ht htk
        have : ρ t = ρ' t' := by show ρ t = ρ (rsSrc ps t'); rw [hs]
        rw [this]
        exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨t', ht', rfl⟩)
  -- the constants of the rescaled derivation
  have hconst' : ∀ z : F, (rescale dF κ).deriv z = 0 → z ∈ Set.range (algebraMap K F) := by
    intro z hz
    rw [hDd] at hz
    exact hc z ((mul_eq_zero.mp hz).resolve_left hκ0)
  have hDA' : @DifferentialAlgebra K F _ _ _ _ (rescale dF κ) :=
    @DifferentialAlgebra.mk _ _ _ _ _ _ (rescale dF κ) (fun r ↦ by
      change κ * (algebraMap K F r)′ = _
      simp [deriv_algebraMap, hC])
  have key := @hD e' ans hDe K F _ _ _ _ (rescale dF κ) hDA' _ _ hC hconst' u ρ' hu' hR' hG'
  rw [key, ← hasElementaryIntegral_rescale_iff dF κ _ hκ0, hval]
  set c₀ := κ * κ ^ w with hc₀
  have hc₀0 : c₀ ≠ 0 := mul_ne_zero hκ0 (zpow_ne_zero _ hκ0)
  have hc₀' : (rescale dF κ).deriv c₀ = 0 := by
    rw [hDd]
    have : c₀ ∈ constants F := (constants F).mul_mem hκ' ((constants F).zpow_mem hκ' w)
    rw [show c₀′ = 0 from this, mul_zero]
  rw [show κ * (κ ^ w * UE.val u ρ' e') = c₀ * UE.val u ρ' e' by rw [hc₀]; ring]
  constructor
  · intro h1
    exact @HasElementaryIntegral.const_mul _ _ (rescale dF κ) _ h1 c₀ hc₀'
  · intro h1
    have h2 := @HasElementaryIntegral.const_mul _ _ (rescale dF κ) _ h1 c₀⁻¹ (by
      rw [hDd, Derivation.leibniz_inv]
      have : c₀′ = 0 := by
        have := hc₀'
        rw [hDd] at this
        exact (mul_eq_zero.mp this).resolve_left hκ0
      rw [this, smul_zero, mul_zero])
    rwa [← mul_assoc, inv_mul_cancel₀ hc₀0, one_mul] at h2

/-- **The routes of a121**: `acsDecide2`, then the rescaling by a square-root constant chosen by
an exponential (`rsDecide`), the rescaled expression decided by `partD`. -/
def acsDecide3 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr (acsDecide2 search cert) (rsDecide (partD search cert))

/-- **`acsDecide3` is correct**, for every search and every certificate function. -/
theorem acsDecide3_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (acsDecide3 search cert) :=
  uOr_ok _ _ (acsDecide2_ok search cert) (rsDecide_ok _ (partD_ok search cert))

/-- **`tDecideKKN` is correct** (`sin(√2 x) cos x`): `runTrigN_spec` with `kkDecide_ok`, in every
differential field with `Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`. -/
theorem tDecideKKN_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideKKN bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec kkDecide kkDecide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
