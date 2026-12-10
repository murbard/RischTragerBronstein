import RischTragerBronstein.Mixed.UnifiedConstSplit

/-!
# `c R′ R^{±1/n}` with algebraic coefficients: the power rule

`e = Q · (ⁿ√R)^{±1}` with `Q`, `R` polynomials in `x` whose coefficients involve at most two
quadratic constants `√d₁`, `√d₂` (`d₁, d₂ ∈ ℚ`), and `Q = c R′` for a rational `c`: the integral is
`c n/(n ± 1) · R · (ⁿ√R)^{±1}`, elementary (`prDecide_ok`; `R′` and the identity `Q = c R′` are
checked on the normal forms `(r₀ + r₁ κ₁ + r₂ κ₂ + r₃ κ₁κ₂)/r_d` of `Biquad.norm4`, coefficient by
coefficient). The pseudo-elliptic `(3x² + √2)/√(x³ + √2 x + 1)` is `(2 √(x³ + √2 x + 1))′`.
It only answers *elementary*.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE Curves.MT.Front Biquad CPoly

/-- `Q · Y` or `Y · Q` with `Y = root n R` (`false`) or `inv (root n R)` (`true`). -/
def prShape : UE → Option (UE × ℕ × UE × Bool)
  | .mul a b =>
    match b with
    | .root n R => some (a, n, R, false)
    | .inv (.root n R) => some (a, n, R, true)
    | _ =>
      match a with
      | .root n R => some (b, n, R, false)
      | .inv (.root n R) => some (b, n, R, true)
      | _ => none
  | _ => none

/-- The value of the shape. -/
lemma prShape_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (e Q R : UE) (n : ℕ) (s : Bool)
    (h : prShape e = some (Q, n, R, s)) :
    UE.val x ρ e = UE.val x ρ Q * (if s then (ρ (.root n R))⁻¹ else ρ (.root n R)) ∧
      UE.root n R ∈ e.nodes ∧ (∀ t ∈ Q.nodes, t ∈ e.nodes) ∧ (∀ t ∈ R.nodes, t ∈ e.nodes) := by
  unfold prShape at h
  split at h
  · next a b =>
    split at h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
      refine ⟨by simp [UE.val], by simp [nodes], fun t ht ↦ by simp [nodes, ht],
        fun t ht ↦ by simp [nodes, ht]⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
      refine ⟨by simp [UE.val], by simp [nodes], fun t ht ↦ by simp [nodes, ht],
        fun t ht ↦ by simp [nodes, ht]⟩
    · split at h
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
        refine ⟨by simp [UE.val, mul_comm], by simp [nodes], fun t ht ↦ by simp [nodes, ht],
          fun t ht ↦ by simp [nodes, ht]⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
        refine ⟨by simp [UE.val, mul_comm], by simp [nodes], fun t ht ↦ by simp [nodes, ht],
          fun t ht ↦ by simp [nodes, ht]⟩
      · cases h
  · cases h

/-- The constant square roots among the nodes (untrusted). -/
def prConsts (L : List UE) : List (UE × ℚ) :=
  (L.filterMap fun t ↦ match t with
    | .root 2 C => if akcC C then
        match polyOf C with
        | some [d] => some (C, d)
        | _ => none
      else none
    | _ => none).dedup

/-- The rational factor `c` with `Q = c R′` (untrusted). -/
def prFactor (qz rz : B4) : Option ℚ :=
  let pairs := [(qz.n0, rz.n0), (qz.n1, rz.n1), (qz.n2, rz.n2), (qz.n3, rz.n3)]
  pairs.findSome? fun qr ↦
    let a := trim (CPoly.mul qr.1 rz.d)
    let b := trim (CPoly.mul (CPoly.deriv qr.2) qz.d)
    match a.getLast?, b.getLast? with
    | some u, some v => if v = 0 then none else some (u / v)
    | _, _ => none

/-- One coefficient of the identity `Q = c R′`. -/
def prEq (c : ℚ) (qd rd q r : CPoly ℚ) : Bool :=
  isZero (CPoly.sub (CPoly.mul q rd) (CPoly.smul c (CPoly.mul (CPoly.deriv r) qd)))

/-- The checks. -/
def prOK (c : ℚ) (qz rz : B4) : Bool :=
  isZero (CPoly.deriv rz.d) && prEq c qz.d rz.d qz.n0 rz.n0 && prEq c qz.d rz.d qz.n1 rz.n1 &&
    prEq c qz.d rz.d qz.n2 rz.n2 && prEq c qz.d rz.d qz.n3 rz.n3

/-- **The power rule.** -/
def prDecide (e : UE) : Option Bool :=
  (prShape e).bind fun sh ↦
    let cs := prConsts (sh.1.nodes ++ sh.2.2.1.nodes)
    cs.head?.bind fun c₁ ↦
      let c₂ := (cs.tail.head?).getD c₁
      if decide (2 ≤ sh.2.1) && polyOf c₁.1 == some [c₁.2] && polyOf c₂.1 == some [c₂.2] &&
          decide (UE.root 2 c₁.1 ∈ e.nodes) && decide (UE.root 2 c₂.1 ∈ e.nodes) then
        (toME (.root 2 c₁.1) (.root 2 c₂.1) sh.1).bind fun mq ↦
          (toME (.root 2 c₁.1) (.root 2 c₂.1) sh.2.2.1).bind fun mr ↦
            (norm4 [c₁.2] [c₂.2] mq).bind fun qz ↦
              (norm4 [c₁.2] [c₂.2] mr).bind fun rz ↦
                (prFactor qz rz).bind fun c ↦ if prOK c qz rz then some true else none
      else none

/-- The constant factor of the antiderivative. -/
def prK (c : ℚ) (n : ℕ) (s : Bool) : ℚ := if s then c * n / (n - 1) else c * n / (n + 1)

section Spec

variable {E : Type*} [Field E] [CharZero E] [Differential E]

lemma pr_eq_val (x : E) (c : ℚ) (qd rd q r : CPoly ℚ) (h : prEq c qd rd q r = true) :
    P x q * P x rd = (c : E) * P x (CPoly.deriv r) * P x qd := by
  have h1 := (isZero_iff _).mp h
  rw [toPoly_sub, sub_eq_zero] at h1
  have h2 := congrArg (fun p ↦ aeval x p) h1
  simp only [toPoly_mul, toPoly_smul, map_mul, aeval_C, eq_ratCast] at h2
  simp only [P]
  rw [h2]; ring

/-- **The power rule, in the field.** -/
lemma pr_deriv (y r q : E) (c : ℚ) (n : ℕ) (hn : 2 ≤ n) (hy : y ^ n = r) (hq : q = c * r′)
    (s : Bool) :
    (((prK c n s : ℚ) : E) * r * (if s then y⁻¹ else y))′ = q * (if s then y⁻¹ else y) := by
  have hn0 : (n : E) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hyd : (y ^ n)′ = r′ := by rw [hy]
  rw [Derivation.leibniz_pow] at hyd
  simp only [nsmul_eq_mul, smul_eq_mul] at hyd
  have key : (n : E) * r * y′ = r′ * y := by
    rw [← hyd, ← hy]
    rcases Nat.exists_eq_add_of_le (show 1 ≤ n by omega) with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel_left, pow_succ]
    push_cast; ring
  have hK : (((prK c n s : ℚ) : E))′ = 0 := Differential.deriv_ratCast_L _
  set K : E := ((prK c n s : ℚ) : E) with hKdef
  rw [hq]
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    have hK1 : K * ((n : E) + 1) = c * n := by
      have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [hKdef, prK, if_neg (by simp)]
      push_cast
      field_simp
    have hn1 : (n : E) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    simp only [Derivation.leibniz, hK, smul_eq_mul, smul_zero, mul_zero, add_zero]
    apply mul_left_cancel₀ hn1
    linear_combination (r * y′ + r′ * y) * hK1 + (c : E) * key
  · simp only [ite_true]
    by_cases hy0 : y = 0
    · simp [hy0]
    have hn1 : (n : E) - 1 ≠ 0 := by
      have : ((n - 1 : ℕ) : E) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hK1 : K * ((n : E) - 1) = c * n := by
      rw [hKdef, prK]
      simp only [ite_true]
      push_cast
      field_simp
    have hyw : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
    simp only [Derivation.leibniz, Derivation.leibniz_inv, hK, smul_eq_mul, smul_zero, mul_zero,
      add_zero]
    apply mul_left_cancel₀ hn1
    linear_combination (-(r * y⁻¹ ^ 2 * y′) + r′ * y⁻¹) * hK1 + (-(c : E) * y⁻¹ ^ 2) * key +
      (-(c : E) * r′ * y⁻¹) * hyw

end Spec

section Main

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The derivative of a normal form with a constant denominator and constant `κ₁`, `κ₂`. -/
lemma pr_val_deriv (x κ₁ κ₂ : E) (hx : x′ = 1) (h₁ : κ₁′ = 0) (h₂ : κ₂′ = 0) (z : B4)
    (hd : isZero (CPoly.deriv z.d) = true) :
    (z.val x κ₁ κ₂)′ = (⟨CPoly.deriv z.n0, CPoly.deriv z.n1, CPoly.deriv z.n2, CPoly.deriv z.n3,
      z.d⟩ : B4).val x κ₁ κ₂ := by
  have hP : ∀ p : CPoly ℚ, (P x p)′ = P x (CPoly.deriv p) := fun p ↦ by
    simp only [P, toPoly_deriv]; exact deriv_aeval_rat x hx _
  have hd0 : (P x z.d)′ = 0 := by
    rw [hP]; simp only [P]; rw [(isZero_iff _).mp hd, map_zero]
  simp only [B4.val, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hd0, map_add,
    hP, h₁, h₂, smul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, neg_zero, zero_mul]
  ring

/-- **`prDecide` is correct** (it only answers *elementary*). -/
theorem prDecide_ok : UOK prDecide := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold prDecide at h
  obtain ⟨⟨Q, n, R, s⟩, hsh, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  obtain ⟨⟨C₁, d₁⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  generalize ((prConsts (Q.nodes ++ R.nodes)).tail.head?).getD (C₁, d₁) = c₂ at h
  obtain ⟨C₂, d₂⟩ := c₂
  simp only at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hC₁⟩, hC₂⟩, hm₁⟩, hm₂⟩ := hok
  obtain ⟨mq, hmq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mr, hmr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨qz, hqz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rz, hrz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hpr
  obtain rfl := Option.some.inj h
  simp only [prOK, Bool.and_eq_true] at hpr
  obtain ⟨⟨⟨⟨hdz, e0⟩, e1⟩, e2⟩, e3⟩ := hpr
  simp only [true_iff]
  obtain ⟨hval, hrn, -, -⟩ := prShape_val x ρ e Q R n s hsh
  set κ₁ := ρ (.root 2 C₁)
  set κ₂ := ρ (.root 2 C₂)
  have hκ₁ : κ₁ ^ 2 = P x [d₁] := by
    rw [← polyOf_val x ρ C₁ [d₁] hC₁]; exact hR.1 2 C₁ hm₁
  have hκ₂ : κ₂ ^ 2 = P x [d₂] := by
    rw [← polyOf_val x ρ C₂ [d₂] hC₂]; exact hR.1 2 C₂ hm₂
  have hcd : ∀ κ : F', ∀ d : ℚ, κ ^ 2 = P x [d] → κ′ = 0 := fun κ d hk ↦ by
    rw [P_cst] at hk
    have h1 : (κ ^ 2)′ = ((d : F'))′ := by rw [hk]
    rw [Derivation.leibniz_pow, Differential.deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h2 : κ * κ′ = 0 := by linear_combination h1 / 2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [h3, map_zero]
    · exact h3
  have hκ₁' := hcd κ₁ d₁ hκ₁
  have hκ₂' := hcd κ₂ d₂ hκ₂
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  have hQ : UE.val x ρ Q = qz.val x κ₁ κ₂ := by
    rw [← toME_val x ρ (.root 2 C₁) (.root 2 C₂)
      (fun i ↦ if i = 0 then x else if i = 1 then κ₁ else κ₂) rfl rfl rfl Q mq hmq,
      norm4_val x κ₁ κ₂ [d₁] [d₂] hκ₁ hκ₂ hP
      (fun i ↦ if i = 0 then x else if i = 1 then κ₁ else κ₂) rfl rfl rfl mq qz hqz]
  have hRv : UE.val x ρ R = rz.val x κ₁ κ₂ := by
    rw [← toME_val x ρ (.root 2 C₁) (.root 2 C₂)
      (fun i ↦ if i = 0 then x else if i = 1 then κ₁ else κ₂) rfl rfl rfl R mr hmr,
      norm4_val x κ₁ κ₂ [d₁] [d₂] hκ₁ hκ₂ hP
      (fun i ↦ if i = 0 then x else if i = 1 then κ₁ else κ₂) rfl rfl rfl mr rz hrz]
  have hder := pr_val_deriv x κ₁ κ₂ hx hκ₁' hκ₂' rz hdz
  have hqd := hP _ (norm4_den _ _ mq qz hqz)
  have hrd := hP _ (norm4_den _ _ mr rz hrz)
  have f0 := pr_eq_val x c qz.d rz.d qz.n0 rz.n0 e0
  have f1 := pr_eq_val x c qz.d rz.d qz.n1 rz.n1 e1
  have f2 := pr_eq_val x c qz.d rz.d qz.n2 rz.n2 e2
  have f3 := pr_eq_val x c qz.d rz.d qz.n3 rz.n3 e3
  have hQc : UE.val x ρ Q = (c : F') * (UE.val x ρ R)′ := by
    rw [hQ, hRv, hder]
    simp only [B4.val]
    field_simp
    linear_combination f0 + κ₁ * f1 + κ₂ * f2 + (κ₁ * κ₂) * f3
  have hy : ρ (.root n R) ^ n = UE.val x ρ R := hR.1 n R hrn
  have := hasElementaryIntegral_of_deriv (((prK c n s : ℚ) : F') * UE.val x ρ R *
    (if s then (ρ (.root n R))⁻¹ else ρ (.root n R)))
  rw [pr_deriv _ _ _ c n hn hy hQc s] at this
  rw [hval]
  exact this

end Main

end Uni
