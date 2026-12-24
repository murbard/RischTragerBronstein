import RischTragerBronstein.Mixed.UnifiedConK
import RischTragerBronstein.Mixed.UnifiedConst
import RischTragerBronstein.Mixed.UnifiedTrigSub
import RischTragerBronstein.Mixed.CurveRad

/-!
# (a231b) Exponentials of `k log x + c`: a rational function of `x`

`tanh(log x + 1) tanh(2 log x + 2)/x` (t018): the parser writes the hyperbolic functions with
the exponentials `exp(log x + 1)`, `exp(−(log x + 1))`, `exp(2 log x + 2)`, …, and the
reference function finds `log x` under an exponential and beside it.

`llDecide e` answers *elementary* when every node of `e` is

* a node without `x` (`akcC`: any constant expression, `exp 1`, `√2`, `log 3`, nested), or
* an exponential `exp(a)` whose argument is, syntactically, `k log x + c` with `k` an integer
  and `c` an expression without `x` (`llK a = some k`, `k.den = 1`: sums, opposites, products by
  rational numbers of `log x` and of constant expressions),

so that `log x` occurs only inside these exponentials.

**`llDecide_spec`** (the shape of `runRatK_spec`; `llDecide_ok : UOK llDecide`,
`llDecide_correct : UCorrect llDecide`): in every differential field `E` whose constants are the
image of `Kc`, with `x′ = 1` and the nodes realized (`UE.Realizes`; no hypothesis on the
exponential beyond `θ′ = a′ θ`, `θ ≠ 0`), the value of `e` has an elementary integral. Proof:
`θ = ρ(exp a)` has `θ′ = (k/x) θ`, so `(θ/xᵏ)′ = 0` and `θ = c xᵏ` with `c` a constant; a
constant node is a constant; the value of `e` lies in `Kc(x)` (`llOK_mem`), and every element
of `Kc(x)` has an elementary integral (`hei_of_mem_adjoin_x`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open UE

/-- A rational number written with the field operations. -/
def llQ : UE → Option ℚ
  | .x => none
  | .cst q => some q
  | .add a b => (llQ a).bind fun i ↦ (llQ b).map fun j ↦ i + j
  | .mul a b => (llQ a).bind fun i ↦ (llQ b).map fun j ↦ i * j
  | .neg a => (llQ a).map fun i ↦ -i
  | .inv a => (llQ a).map fun i ↦ i⁻¹
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- `some k` for an expression that is syntactically `k log x + c`, `k` a rational number and
`c` without `x`: sums, opposites, products by rational numbers (`llQ`) of `log x` and of the
expressions without `x` (`akcC`). -/
def llK : UE → Option ℚ
  | .x => none
  | .cst _ => some 0
  | .add a b => (llK a).bind fun i ↦ (llK b).map fun j ↦ i + j
  | .neg a => (llK a).map fun i ↦ -i
  | .mul a b =>
    match llQ a with
    | some c => (llK b).map fun j ↦ c * j
    | none =>
      match llQ b with
      | some c => (llK a).map fun i ↦ c * i
      | none => if akcC a && akcC b then some 0 else none
  | .inv a => if akcC a then some 0 else none
  | .root n a => if decide (0 < n) && akcC a then some 0 else none
  | .exp a => if akcC a then some 0 else none
  | .log a => if a = .x then some 1 else if akcC a then some 0 else none
  | .atan a => if akcC a then some 0 else none

/-- The class: the nodes are constant expressions, or exponentials of `k log x + c` with `k`
an integer. -/
def llOK : UE → Bool
  | .x => true
  | .cst _ => true
  | .add a b => llOK a && llOK b
  | .mul a b => llOK a && llOK b
  | .neg a => llOK a
  | .inv a => llOK a
  | .root n a => decide (0 < n) && akcC a
  | .exp a =>
    akcC a ||
      match llK a with
      | some k => decide (k.den = 1)
      | none => false
  | .log a => akcC a
  | .atan a => akcC a

/-- **Exponentials of `k log x + c`, `k` an integer, in a rational expression with constant
nodes: always elementary** (the value is a rational function of `x`). -/
def llDecide (e : UE) : Option Bool := if llOK e then some true else none

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) {e : UE}

lemma llQ_val : ∀ (a : UE) (q : ℚ), llQ a = some q → UE.val x ρ a = (q : E)
  | .x, _, h => by simp [llQ] at h
  | .cst q, _, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, q, h => by
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, llQ_val a i hi, llQ_val b j hj, Rat.cast_add]
  | .mul a b, q, h => by
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, llQ_val a i hi, llQ_val b j hj, Rat.cast_mul]
  | .neg a, q, h => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, llQ_val a i hi, Rat.cast_neg]
  | .inv a, q, h => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, llQ_val a i hi, Rat.cast_inv]
  | .root _ _, _, h => by simp [llQ] at h
  | .exp _, _, h => by simp [llQ] at h
  | .log _, _, h => by simp [llQ] at h
  | .atan _, _, h => by simp [llQ] at h

/-- The derivative of `k log x + c` is `k/x`. -/
lemma llK_deriv (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ (m : UE) (k : ℚ),
    (∀ n ∈ m.nodes, n ∈ e.nodes) → llK m = some k → (UE.val x ρ m)′ = (k : E) * x⁻¹
  | .x, _, _, h => by simp [llK] at h
  | .cst q, k, _, h => by
    obtain rfl := Option.some.inj h
    rw [show (UE.val x ρ (.cst q))′ = 0 from Differential.deriv_ratCast_L q]
    simp
  | .add a b, k, hm, h => by
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, map_add, llK_deriv hR hx a i (fun n hn ↦ hm n (List.mem_append_left _ hn)) hi,
      llK_deriv hR hx b j (fun n hn ↦ hm n (List.mem_append_right _ hn)) hj, Rat.cast_add]
    ring
  | .neg a, k, hm, h => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, map_neg, llK_deriv hR hx a i hm hi, Rat.cast_neg]
    ring
  | .mul a b, k, hm, h => by
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    have hmb : ∀ n ∈ b.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_right _ hn)
    simp only [llK] at h
    cases hqa : llQ a with
    | some c =>
      rw [hqa] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [UE.val, llQ_val x ρ a c hqa, Derivation.leibniz, Differential.deriv_ratCast_L,
        llK_deriv hR hx b j hmb hj, Rat.cast_mul]
      simp only [smul_eq_mul]
      ring
    | none =>
      rw [hqa] at h
      cases hqb : llQ b with
      | some c =>
        rw [hqb] at h
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [UE.val, llQ_val x ρ b c hqb, Derivation.leibniz, Differential.deriv_ratCast_L,
          llK_deriv hR hx a i hma hi, Rat.cast_mul]
        simp only [smul_eq_mul]
        ring
      | none =>
        rw [hqb] at h
        split_ifs at h with hc
        obtain rfl := Option.some.inj h
        rw [akcC_deriv x ρ hR (.mul a b) hm (by simpa [akcC] using hc)]
        simp
  | .inv a, k, hm, h => by
    simp only [llK] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    rw [akcC_deriv x ρ hR (.inv a) hm (by simpa [akcC] using hc)]
    simp
  | .root n a, k, hm, h => by
    simp only [llK] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    rw [akcC_deriv x ρ hR (.root n a) hm (by simpa [akcC] using hc)]
    simp
  | .exp a, k, hm, h => by
    simp only [llK] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    rw [akcC_deriv x ρ hR (.exp a) hm (by simpa [akcC] using hc)]
    simp
  | .log a, k, hm, h => by
    simp only [llK] at h
    split_ifs at h with hax hc
    · obtain rfl := Option.some.inj h
      subst hax
      have h1 := (hR.2.2.1 .x (hm _ (by simp [UE.nodes]))).1
      change (ρ (.log .x))′ = _
      rw [h1]
      simp only [UE.val, hx, Rat.cast_one]
      rw [div_eq_mul_inv]
    · obtain rfl := Option.some.inj h
      rw [akcC_deriv x ρ hR (.log a) hm (by simpa [akcC] using hc)]
      simp
  | .atan a, k, hm, h => by
    simp only [llK] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    rw [akcC_deriv x ρ hR (.atan a) hm (by simpa [akcC] using hc)]
    simp

/-- `(xᵐ)′ = (m/x) xᵐ`. -/
lemma ll_pow_deriv (hx : x′ = 1) (hx0 : x ≠ 0) : ∀ m : ℕ, (x ^ m)′ = (m : E) * x⁻¹ * x ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Derivation.leibniz, ll_pow_deriv hx hx0 m, hx]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring

end Sem

section Mem

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- A constant of `E` lies in `Kc(x)`. -/
lemma ll_const_mem (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x z : E)
    (hz : z′ = 0) : z ∈ adjoin Kc ({x} : Set E) := by
  obtain ⟨c, rfl⟩ := hconst z hz
  exact (adjoin Kc ({x} : Set E)).algebraMap_mem _

/-- **`θ′ = (k/x) θ` with `k` an integer: `θ = c xᵏ`, an element of `Kc(x)`.** -/
lemma ll_exp_mem (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x θ : E)
    (hx : x′ = 1) (k : ℚ) (hk : k.den = 1) (hθ : θ′ = (k : E) * x⁻¹ * θ) :
    θ ∈ adjoin Kc ({x} : Set E) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  have hxM : x ∈ adjoin Kc ({x} : Set E) := subset_adjoin Kc _ rfl
  have hkq : (k : E) = ((k.num : ℤ) : E) := by
    have h1 : k = (k.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den k, hk]
      simp
    conv_lhs => rw [h1]
    push_cast
    rfl
  rcases Int.eq_nat_or_neg k.num with ⟨m, hm⟩
  rcases hm with hm | hm
  · -- `k = m ≥ 0`: `(θ/xᵐ)′ = 0`
    have hkm : (k : E) = (m : E) := by rw [hkq, hm]; push_cast; rfl
    have hp : x ^ m ≠ 0 := pow_ne_zero _ hx0
    have hd : (θ / x ^ m)′ = 0 := by
      rw [Derivation.leibniz_div, ll_pow_deriv x hx hx0 m, hθ, hkm]
      simp only [smul_eq_mul]
      ring
    have hmem := ll_const_mem hconst x _ hd
    have : θ = θ / x ^ m * x ^ m := by field_simp
    rw [this]
    exact mul_mem hmem (pow_mem hxM m)
  · -- `k = −m`: `(θ xᵐ)′ = 0`
    have hkm : (k : E) = -(m : E) := by rw [hkq, hm]; push_cast; rfl
    have hp : x ^ m ≠ 0 := pow_ne_zero _ hx0
    have hd : (θ * x ^ m)′ = 0 := by
      rw [Derivation.leibniz, ll_pow_deriv x hx hx0 m, hθ, hkm]
      simp only [smul_eq_mul]
      ring
    have hmem := ll_const_mem hconst x _ hd
    have : θ = θ * x ^ m / x ^ m := by field_simp
    rw [this]
    exact div_mem hmem (pow_mem hxM m)

/-- **The value of an expression of the class lies in `Kc(x)`.** -/
lemma llOK_mem (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x : E)
    (ρ : UE → E) (hx : x′ = 1) {e : UE} (hR : Realizes x ρ e) : ∀ m : UE,
    (∀ n ∈ m.nodes, n ∈ e.nodes) → llOK m = true → UE.val x ρ m ∈ adjoin Kc ({x} : Set E)
  | .x, _, _ => subset_adjoin Kc _ rfl
  | .cst q, _, _ => by
    have : ((q : E)) = algebraMap Kc E (q : Kc) := by simp
    rw [UE.val, this]
    exact (adjoin Kc ({x} : Set E)).algebraMap_mem _
  | .add a b, hm, h => by
    simp only [llOK, Bool.and_eq_true] at h
    exact add_mem
      (llOK_mem hconst x ρ hx hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1)
      (llOK_mem hconst x ρ hx hR b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2)
  | .mul a b, hm, h => by
    simp only [llOK, Bool.and_eq_true] at h
    exact mul_mem
      (llOK_mem hconst x ρ hx hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1)
      (llOK_mem hconst x ρ hx hR b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2)
  | .neg a, hm, h => by
    simp only [llOK] at h
    exact neg_mem (llOK_mem hconst x ρ hx hR a hm h)
  | .inv a, hm, h => by
    simp only [llOK] at h
    exact inv_mem (llOK_mem hconst x ρ hx hR a hm h)
  | .root n a, hm, h =>
    ll_const_mem hconst x _ (akcC_deriv x ρ hR (.root n a) hm (by simpa [llOK, akcC] using h))
  | .log a, hm, h =>
    ll_const_mem hconst x _ (akcC_deriv x ρ hR (.log a) hm (by simpa [llOK, akcC] using h))
  | .atan a, hm, h =>
    ll_const_mem hconst x _ (akcC_deriv x ρ hR (.atan a) hm (by simpa [llOK, akcC] using h))
  | .exp a, hm, h => by
    simp only [llOK, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ll_const_mem hconst x _ (akcC_deriv x ρ hR (.exp a) hm (by simpa [akcC] using h))
    · cases hk : llK a with
      | none => rw [hk] at h; cases h
      | some k =>
        rw [hk] at h
        have hden : k.den = 1 := by simpa using h
        have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
        have h1 := (hR.2.1 a (hm _ (by simp [UE.nodes]))).1
        rw [llK_deriv x ρ hR hx a k hma hk] at h1
        exact ll_exp_mem hconst x _ hx k hden h1

/-- **`llDecide` is correct** (the statement of `runRatK_spec`): an expression whose nodes are
constant expressions and exponentials of `k log x + c`, `k` an integer, has an elementary
integral, in every differential field where its nodes are realized. -/
theorem llDecide_spec (e : UE) (ans : Bool) (h : llDecide e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold llDecide at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ hei_of_mem_adjoin_x hC x hx _
    (llOK_mem hconst x ρ hx hR e (fun _ hn ↦ hn) hk), fun _ ↦ rfl⟩

end Mem

/-- `llDecide` in the shape of `uDecideS_spec` (`UOK`). -/
theorem llDecide_ok : UOK llDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR _ ↦
    llDecide_spec e ans h hC hconst x ρ hx hR

/-- `llDecide` in the shape of `uDecideS_spec`, in every universe (`UCorrect`). -/
theorem llDecide_correct : UCorrect.{u} llDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR _ ↦
    llDecide_spec e ans h hC hconst x ρ hx hR

end Uni
