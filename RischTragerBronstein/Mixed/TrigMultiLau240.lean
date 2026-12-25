import RischTragerBronstein.Mixed.TrigTopLau231

/-!
# Laurent polynomials in several `τ_s = exp(i u_s)` with coefficients `a + i b` (a240)

The normal form of an expression of the unified language that is a Laurent polynomial in the
nodes `τ_s = exp(κ b_s)`, `κ = root(−1, 2)`, `b_s` the entries of a list `bs` without
repetition, with coefficients `re + κ im`, `re` and `im` expressions without `κ` and the
`τ_s`: a list of terms `(m, re, im)`, `m` the vector of the exponents (`mlau`).

`mlau_val`: the value of the expression is the value of its normal form,
`∑ (re + κ im) ∏ τ_s^{m_s}` — in every field, for every value `κ` with `κ² = −1` and
`τ_s ≠ 0`. No hypothesis on the `u_s`. The reading `sin u = (τ − 1/τ)/(2κ)`,
`cos u = (τ + 1/τ)/2` of a product of sines and cosines of different arguments is of this
form. The one-argument case is `Mixed/TrigTopLau231.lean`, whose operations on the
coefficients are used.
-/

set_option linter.unusedSectionVars false

namespace Uni

namespace TM240

open TT231

/-- A Laurent polynomial in several variables: terms `(m, re, im)` for `(re + κ im) τ^m`. -/
abbrev MLP : Type := List (List ℤ × UE × UE)

/-- The sum of two exponent vectors. -/
def vAdd : List ℤ → List ℤ → List ℤ
  | [], n => n
  | j :: m, [] => j :: m
  | j :: m, i :: n => (j + i) :: vAdd m n

/-- One more term. -/
def mIns (t : List ℤ × UE × UE) : MLP → MLP
  | [] => [t]
  | s :: l =>
    if s.1 = t.1 then (s.1, sAdd s.2.1 t.2.1, sAdd s.2.2 t.2.2) :: l else s :: mIns t l

def mAdd (l₁ l₂ : MLP) : MLP := l₂.foldr mIns l₁

def mNeg (l : MLP) : MLP := l.map fun t ↦ (t.1, sNeg t.2.1, sNeg t.2.2)

/-- The product of two terms. -/
def tMulM (s t : List ℤ × UE × UE) : List ℤ × UE × UE :=
  (vAdd s.1 t.1, sAdd (sMul s.2.1 t.2.1) (sNeg (sMul s.2.2 t.2.2)),
    sAdd (sMul s.2.1 t.2.2) (sMul s.2.2 t.2.1))

def mMul (l₁ l₂ : MLP) : MLP :=
  l₁.foldr (fun s acc ↦ l₂.foldr (fun t acc' ↦ mIns (tMulM s t) acc') acc) []

/-- The inverse of a single term `re τ^m` or `κ im τ^m`. -/
def mInv : MLP → Option MLP
  | [t] =>
    if t.2.2 = .cst 0 then some [(t.1.map Neg.neg, .inv t.2.1, .cst 0)]
    else if t.2.1 = .cst 0 then some [(t.1.map Neg.neg, .cst 0, .neg (.inv t.2.2))] else none
  | _ => none

/-- The exponent vector of the node `exp a`: `1` at the `s` with `a = κ b_s`. -/
def unitV (bs : List UE) (a : UE) : List ℤ := bs.map fun b ↦ if a = .mul kap b then 1 else 0

/-- **The normal form** in the `τ_s = exp(κ b_s)`. -/
def mlau (bs : List UE) : UE → Option MLP
  | .x => some [(List.replicate bs.length 0, .x, .cst 0)]
  | .cst q => some [(List.replicate bs.length 0, .cst q, .cst 0)]
  | .add a c => (mlau bs a).bind fun l₁ ↦ (mlau bs c).bind fun l₂ ↦ some (mAdd l₁ l₂)
  | .mul a c => (mlau bs a).bind fun l₁ ↦ (mlau bs c).bind fun l₂ ↦ some (mMul l₁ l₂)
  | .neg a => (mlau bs a).bind fun l ↦ some (mNeg l)
  | .inv a => (mlau bs a).bind mInv
  | .root n a => if UE.root n a = kap then some [(List.replicate bs.length 0, .cst 0, .cst 1)]
      else some [(List.replicate bs.length 0, .root n a, .cst 0)]
  | .exp a => if bs.any (fun b ↦ decide (a = .mul kap b)) then some [(unitV bs a, .cst 1, .cst 0)]
      else some [(List.replicate bs.length 0, .exp a, .cst 0)]
  | .log a => some [(List.replicate bs.length 0, .log a, .cst 0)]
  | .atan a => some [(List.replicate bs.length 0, .atan a, .cst 0)]

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E) (κ : E) (τs : List E)

/-- The monomial `∏ τ_s^{m_s}`. -/
noncomputable def monV : List E → List ℤ → E
  | [], _ => 1
  | _ :: _, [] => 1
  | τ :: l, j :: m => τ ^ j * monV l m

lemma monV_vAdd : ∀ (τs : List E), (∀ τ ∈ τs, τ ≠ 0) → ∀ m n : List ℤ,
    monV τs (vAdd m n) = monV τs m * monV τs n
  | [], _, _, _ => by simp [monV]
  | _ :: _, _, [], n => by simp [monV, vAdd]
  | _ :: _, _, j :: m, [] => by simp [monV, vAdd]
  | τ :: l, h, j :: m, i :: n => by
    rw [vAdd, monV, monV, monV, monV_vAdd l (fun w hw ↦ h w (List.mem_cons_of_mem _ hw)) m n,
      zpow_add₀ (h τ List.mem_cons_self)]
    ring

lemma monV_neg : ∀ (τs : List E) (m : List ℤ), monV τs (m.map Neg.neg) = (monV τs m)⁻¹
  | [], _ => by simp [monV]
  | _ :: _, [] => by simp [monV]
  | τ :: l, j :: m => by
    rw [List.map_cons, monV, monV, monV_neg l m, zpow_neg, mul_inv]

lemma monV_allzero : ∀ (τs : List E) (m : List ℤ), (∀ j ∈ m, j = 0) → monV τs m = 1
  | [], _, _ => by simp [monV]
  | _ :: _, [], _ => by simp [monV]
  | τ :: l, j :: m, h => by
    rw [monV, h j List.mem_cons_self, zpow_zero, one_mul,
      monV_allzero l m fun i hi ↦ h i (List.mem_cons_of_mem _ hi)]

lemma monV_zero (n : ℕ) : monV τs (List.replicate n 0) = 1 :=
  monV_allzero τs _ fun _ hj ↦ List.eq_of_mem_replicate hj

lemma monV_unit_notMem (f : UE → E) (b : UE) : ∀ bs : List UE, b ∉ bs →
    monV (bs.map f) (unitV bs (.mul kap b)) = 1 := by
  intro bs hb
  refine monV_allzero _ _ fun j hj ↦ ?_
  unfold unitV at hj
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hj
  rw [if_neg]
  intro h
  injection h with _ h2
  exact hb (h2 ▸ hb')

lemma monV_unit (f : UE → E) (b : UE) : ∀ bs : List UE, bs.Nodup → b ∈ bs →
    monV (bs.map f) (unitV bs (.mul kap b)) = f b
  | [], _, h => absurd h List.not_mem_nil
  | b' :: l, hnd, h => by
    rw [List.nodup_cons] at hnd
    have e1 : unitV (b' :: l) (.mul kap b) =
        (if UE.mul kap b = UE.mul kap b' then 1 else 0) :: unitV l (.mul kap b) := rfl
    rw [e1, List.map_cons, monV]
    rcases List.mem_cons.mp h with rfl | hm
    · rw [if_pos rfl, zpow_one, monV_unit_notMem f b l hnd.1, mul_one]
    · have hne : b ≠ b' := fun hbb ↦ hnd.1 (hbb ▸ hm)
      rw [if_neg (fun hh ↦ hne (by injection hh)), zpow_zero, one_mul, monV_unit f b l hnd.2 hm]

/-- The value of a term. -/
noncomputable def tVm (t : List ℤ × UE × UE) : E :=
  (UE.val x ρ t.2.1 + κ * UE.val x ρ t.2.2) * monV τs t.1

/-- The value of a Laurent polynomial. -/
noncomputable def mV (l : MLP) : E := (l.map (tVm x ρ κ τs)).sum

lemma mV_nil : mV x ρ κ τs [] = 0 := rfl

lemma mV_cons (t : List ℤ × UE × UE) (l : MLP) :
    mV x ρ κ τs (t :: l) = tVm x ρ κ τs t + mV x ρ κ τs l := by
  simp [mV]

lemma mV_ins (t : List ℤ × UE × UE) : ∀ l : MLP,
    mV x ρ κ τs (mIns t l) = tVm x ρ κ τs t + mV x ρ κ τs l
  | [] => by simp [mIns, mV]
  | s :: l => by
    unfold mIns
    split_ifs with h
    · rw [mV_cons, mV_cons]
      simp only [tVm, val_sAdd]
      rw [h]
      ring
    · rw [mV_cons, mV_cons, mV_ins t l]
      ring

lemma mV_add (l₁ : MLP) : ∀ l₂ : MLP,
    mV x ρ κ τs (mAdd l₁ l₂) = mV x ρ κ τs l₁ + mV x ρ κ τs l₂
  | [] => by simp [mAdd, mV]
  | t :: l₂ => by
    have ih := mV_add l₁ l₂
    unfold mAdd at ih ⊢
    rw [List.foldr_cons, mV_ins, ih, mV_cons]
    ring

lemma mV_neg : ∀ l : MLP, mV x ρ κ τs (mNeg l) = -mV x ρ κ τs l
  | [] => by simp [mNeg, mV]
  | t :: l => by
    have ih := mV_neg l
    unfold mNeg at ih ⊢
    rw [List.map_cons, mV_cons, mV_cons, ih]
    simp only [tVm, val_sNeg]
    ring

lemma tVm_mul (hκ : κ ^ 2 = -1) (hτ : ∀ τ ∈ τs, τ ≠ 0) (s t : List ℤ × UE × UE) :
    tVm x ρ κ τs (tMulM s t) = tVm x ρ κ τs s * tVm x ρ κ τs t := by
  simp only [tVm, tMulM, val_sAdd, val_sMul, val_sNeg]
  rw [monV_vAdd τs hτ]
  linear_combination
    (-(UE.val x ρ s.2.2 * UE.val x ρ t.2.2 * monV τs s.1 * monV τs t.1)) * hκ

lemma mV_mul_aux (hκ : κ ^ 2 = -1) (hτ : ∀ τ ∈ τs, τ ≠ 0) (s : List ℤ × UE × UE) (acc : MLP) :
    ∀ l₂ : MLP, mV x ρ κ τs (l₂.foldr (fun t acc' ↦ mIns (tMulM s t) acc') acc) =
      tVm x ρ κ τs s * mV x ρ κ τs l₂ + mV x ρ κ τs acc
  | [] => by simp [mV]
  | t :: l₂ => by
    rw [List.foldr_cons, mV_ins, mV_mul_aux hκ hτ s acc l₂, tVm_mul x ρ κ τs hκ hτ, mV_cons]
    ring

lemma mV_mul (hκ : κ ^ 2 = -1) (hτ : ∀ τ ∈ τs, τ ≠ 0) (l₂ : MLP) : ∀ l₁ : MLP,
    mV x ρ κ τs (mMul l₁ l₂) = mV x ρ κ τs l₁ * mV x ρ κ τs l₂
  | [] => by simp [mMul, mV]
  | s :: l₁ => by
    have ih := mV_mul hκ hτ l₂ l₁
    unfold mMul at ih ⊢
    rw [List.foldr_cons, mV_mul_aux x ρ κ τs hκ hτ, ih, mV_cons]
    ring

lemma mV_inv (hκ : κ ^ 2 = -1) (l l' : MLP) (h : mInv l = some l') :
    mV x ρ κ τs l' = (mV x ρ κ τs l)⁻¹ := by
  have hκi : κ⁻¹ = -κ := inv_eq_of_mul_eq_one_right (by linear_combination -hκ)
  rcases l with _ | ⟨t, _ | ⟨t2, l2⟩⟩
  · simp [mInv] at h
  · simp only [mInv] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      simp only [mV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tVm,
        h1, UE.val, monV_neg, mul_inv]
      simp
    · obtain rfl := Option.some.inj h
      simp only [mV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tVm,
        h2, UE.val, monV_neg, mul_inv]
      simp only [Rat.cast_zero, zero_add, mul_inv, hκi]
      ring
  · simp [mInv] at h

/-- **The value of the normal form.** -/
theorem mlau_val (bs : List UE) (hnd : bs.Nodup) (hκ : ρ kap ^ 2 = -1)
    (hτ : ∀ b ∈ bs, ρ (tau b) ≠ 0) : ∀ (e : UE) (l : MLP),
    mlau bs e = some l → UE.val x ρ e = mV x ρ (ρ kap) (bs.map fun b ↦ ρ (tau b)) l
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    simp [mV, tVm, UE.val, monV_zero]
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    simp [mV, tVm, UE.val, monV_zero]
  | .add a c, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [mV_add, UE.val, mlau_val bs hnd hκ hτ a l₁ h₁, mlau_val bs hnd hκ hτ c l₂ h₂]
  | .mul a c, l, h => by
    have hτ' : ∀ τ ∈ bs.map (fun b ↦ ρ (tau b)), τ ≠ 0 := fun τ hτm ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτm
      exact hτ b hb
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [mV_mul x ρ _ _ hκ hτ', UE.val, mlau_val bs hnd hκ hτ a l₁ h₁,
      mlau_val bs hnd hκ hτ c l₂ h₂]
  | .neg a, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [mV_neg, UE.val, mlau_val bs hnd hκ hτ a l₁ h₁]
  | .inv a, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    rw [mV_inv x ρ _ _ hκ l₁ l h, UE.val, mlau_val bs hnd hκ hτ a l₁ h₁]
  | .root n a, l, h => by
    unfold mlau at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      simp [mV, tVm, UE.val, monV_zero, ← h1]
    · obtain rfl := Option.some.inj h
      simp [mV, tVm, UE.val, monV_zero]
  | .exp a, l, h => by
    unfold mlau at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h1
      rw [decide_eq_true_eq] at hab
      subst hab
      have := monV_unit (fun b ↦ ρ (tau b)) b bs hnd hb
      simp only [mV, tVm, UE.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        this]
      simp [tau]
    · obtain rfl := Option.some.inj h
      simp [mV, tVm, UE.val, monV_zero]
  | .log a, l, h => by
    obtain rfl := Option.some.inj h
    simp [mV, tVm, UE.val, monV_zero]
  | .atan a, l, h => by
    obtain rfl := Option.some.inj h
    simp [mV, tVm, UE.val, monV_zero]

/-- The terms without the `τ_s` and the others. -/
lemma mV_filter : ∀ l : MLP, mV x ρ κ τs l =
    mV x ρ κ τs (l.filter fun t ↦ t.1.all fun j ↦ decide (j = 0)) +
      mV x ρ κ τs (l.filter fun t ↦ !(t.1.all fun j ↦ decide (j = 0)))
  | [] => by simp [mV]
  | t :: l => by
    by_cases h : (t.1.all fun j ↦ decide (j = 0)) = true
    · simp only [List.filter_cons, h, if_true, Bool.not_true, Bool.false_eq_true, if_false,
        mV_cons]
      rw [mV_filter l]
      ring
    · have h' : (t.1.all fun j ↦ decide (j = 0)) = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, h', Bool.not_false, if_true, Bool.false_eq_true, if_false,
        mV_cons]
      rw [mV_filter l]
      ring

end Val

/-- The term without the `τ_s`: its part without `κ` and its part in `κ`. -/
def mConst (l : MLP) : Option (UE × UE) :=
  match l.filter fun t ↦ t.1.all fun j ↦ decide (j = 0) with
  | [] => some (.cst 0, .cst 0)
  | [t] => some (t.2.1, t.2.2)
  | _ => none

lemma mConst_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (κ : E) (τs : List E) (l : MLP)
    (c : UE × UE) (h : mConst l = some c) :
    mV x ρ κ τs (l.filter fun t ↦ t.1.all fun j ↦ decide (j = 0)) =
      UE.val x ρ c.1 + κ * UE.val x ρ c.2 := by
  unfold mConst at h
  split at h
  · rename_i heq
    obtain rfl := Option.some.inj h
    rw [heq]
    simp [mV, UE.val]
  · rename_i t heq
    obtain rfl := Option.some.inj h
    have ht : ∀ j ∈ t.1, j = 0 := by
      have : t ∈ l.filter fun t ↦ t.1.all fun j ↦ decide (j = 0) := by
        rw [heq]; exact List.mem_singleton_self t
      simpa using (List.mem_filter.mp this).2
    rw [heq]
    simp [mV, tVm, monV_allzero τs t.1 ht]
  · cases h

end TM240

end Uni
