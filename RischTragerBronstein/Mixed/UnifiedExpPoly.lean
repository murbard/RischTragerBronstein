import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# Exponential polynomials with constant coefficients are elementary

A term `a xᵏ u` with `a′ = 0`, `u′ = c u`, `c′ = 0` has an elementary integral, whatever the
constants `a`, `c` are (`hei_term`: by induction on `k`; `c = 0` and `c ≠ 0` apart). `termL`
recognizes the expressions whose value is a sum of such terms: products and sums of `x`,
constant expressions (rationals, `ⁿ√c`, `log c`), and `exp(ℓ)`, `1/exp(ℓ)` with `ℓ` of degree
`≤ 1` in `x` with constant coefficients. Then `epDecide` answers *elementary*
(`epDecide_spec`): `2ˣ 3ˣ`, `2ˣ + 3ˣ + 5ˣ`, `x 4ˣ/2ˣ`, and through `exp(i x)` (`runTrigG_spec`)
`2ˣ sin x`, `2ˣ cos 2x`. No relation between the logarithms of the bases is needed.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- Constant expressions: no `x`; nodes `ⁿ√c` (`n > 0`) and `log c`. -/
def constX : UE → Bool
  | .x => false
  | .cst _ => true
  | .add a b | .mul a b => constX a && constX b
  | .neg a | .inv a => constX a
  | .root n (.cst _) => decide (0 < n)
  | .log (.cst _) => true
  | _ => false

/-- Degree `≤ 1` in `x` with constant coefficients. -/
def linX : UE → Bool
  | .x => true
  | .add a b => linX a && linX b
  | .neg a => linX a
  | .mul a b => (constX a && linX b) || (linX a && constX b)
  | e => constX e

/-- Products of constants and exponentials of linear arguments (closed under inverse). -/
def monoL : UE → Bool
  | .cst _ => true
  | .exp a => linX a
  | .mul a b => monoL a && monoL b
  | .inv a => monoL a
  | e => constX e

/-- Sums of terms `a xᵏ u`. -/
def termL : UE → Bool
  | .x => true
  | .add a b | .mul a b => termL a && termL b
  | .neg a => termL a
  | .exp a => linX a
  | .inv a => monoL a
  | e => constX e

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

lemma constX_deriv (hR : Realizes x ρ e) : ∀ m : UE, (∀ n ∈ m.nodes, n ∈ e.nodes) →
    constX m = true → (UE.val x ρ m)′ = 0
  | .cst q, _, _ => Differential.deriv_ratCast_L q
  | .add a b, hm, h => by
    simp only [constX, Bool.and_eq_true] at h
    simp only [UE.val, map_add,
      constX_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1,
      constX_deriv hR b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2, add_zero]
  | .mul a b, hm, h => by
    simp only [constX, Bool.and_eq_true] at h
    simp only [UE.val, Derivation.leibniz, smul_eq_mul,
      constX_deriv hR a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1,
      constX_deriv hR b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2, mul_zero, add_zero]
  | .neg a, hm, h => by
    simp only [UE.val, map_neg, constX_deriv hR a hm h, neg_zero]
  | .inv a, hm, h => by
    simp only [UE.val, Derivation.leibniz_inv, constX_deriv hR a hm h, smul_zero]
  | .root n (.cst c), hm, h => by
    have hn : 0 < n := by simpa [constX] using h
    have h1 := hR.1 n (.cst c) (hm _ (by simp [UE.nodes]))
    show (ρ (.root n (.cst c)))′ = 0
    by_cases h0 : ρ (.root n (.cst c)) = 0
    · rw [h0, map_zero]
    · have h2 : (ρ (.root n (.cst c)) ^ n)′ = 0 := by
        rw [h1]
        exact Differential.deriv_ratCast_L c
      rw [Derivation.leibniz_pow] at h2
      simp only [nsmul_eq_mul, smul_eq_mul] at h2
      have h3 : (n : E) * ρ (.root n (.cst c)) ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ h0)
      have h4 : (n : E) * ρ (.root n (.cst c)) ^ (n - 1) * (ρ (.root n (.cst c)))′ = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp h4).resolve_left h3
  | .log (.cst c), hm, _ => by
    have h1 := (hR.2.2.1 (.cst c) (hm _ (by simp [UE.nodes]))).1
    show (ρ (.log (.cst c)))′ = 0
    rw [h1]
    show ((c : ℚ) : E)′ / _ = 0
    rw [Differential.deriv_ratCast_L, zero_div]
  | .x, _, h => by simp [constX] at h
  | .root _ .x, _, h => by simp [constX] at h
  | .root _ (.add _ _), _, h => by simp [constX] at h
  | .root _ (.mul _ _), _, h => by simp [constX] at h
  | .root _ (.neg _), _, h => by simp [constX] at h
  | .root _ (.inv _), _, h => by simp [constX] at h
  | .root _ (.root _ _), _, h => by simp [constX] at h
  | .root _ (.exp _), _, h => by simp [constX] at h
  | .root _ (.log _), _, h => by simp [constX] at h
  | .root _ (.atan _), _, h => by simp [constX] at h
  | .log .x, _, h => by simp [constX] at h
  | .log (.add _ _), _, h => by simp [constX] at h
  | .log (.mul _ _), _, h => by simp [constX] at h
  | .log (.neg _), _, h => by simp [constX] at h
  | .log (.inv _), _, h => by simp [constX] at h
  | .log (.root _ _), _, h => by simp [constX] at h
  | .log (.exp _), _, h => by simp [constX] at h
  | .log (.log _), _, h => by simp [constX] at h
  | .log (.atan _), _, h => by simp [constX] at h
  | .exp _, _, h => by simp [constX] at h
  | .atan _, _, h => by simp [constX] at h

lemma linX_deriv (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ m : UE,
    (∀ n ∈ m.nodes, n ∈ e.nodes) → linX m = true → ((UE.val x ρ m)′)′ = 0
  | .x, _, _ => by simp only [UE.val, hx, Derivation.map_one_eq_zero]
  | .add a b, hm, h => by
    simp only [linX, Bool.and_eq_true] at h
    simp only [UE.val, map_add,
      linX_deriv hR hx a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1,
      linX_deriv hR hx b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2, add_zero]
  | .neg a, hm, h => by
    simp only [UE.val, map_neg, linX_deriv hR hx a hm h, neg_zero]
  | .mul a b, hm, h => by
    simp only [linX, Bool.or_eq_true, Bool.and_eq_true] at h
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    have hmb : ∀ n ∈ b.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_right _ hn)
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 := constX_deriv x ρ hR a hma ha
      have h2 := linX_deriv hR hx b hmb hb
      simp only [UE.val, Derivation.leibniz, smul_eq_mul, h1, mul_zero, add_zero, h2]
    · have h1 := constX_deriv x ρ hR b hmb hb
      have h2 := linX_deriv hR hx a hma ha
      simp only [UE.val, Derivation.leibniz, smul_eq_mul, h1, mul_zero, zero_add, h2]
  | .cst q, hm, h => by rw [constX_deriv x ρ hR (.cst q) hm rfl, map_zero]
  | .inv a, hm, h => by
    rw [constX_deriv x ρ hR (.inv a) hm (by simpa [linX] using h), map_zero]
  | .root n a, hm, h => by
    rw [constX_deriv x ρ hR (.root n a) hm (by simpa [linX] using h), map_zero]
  | .exp a, hm, h => by simp [linX, constX] at h
  | .log a, hm, h => by
    rw [constX_deriv x ρ hR (.log a) hm (by simpa [linX] using h), map_zero]
  | .atan a, hm, h => by simp [linX, constX] at h

/-- Sums of terms `a xᵏ u` (`a′ = 0`, `u′ = c u`, `c′ = 0`). -/
def ExpPoly (f : E) : Prop :=
  ∃ L : List (E × ℕ × E × E), (∀ t ∈ L, t.1′ = 0 ∧ t.2.2.2′ = 0 ∧
    t.2.2.1′ = t.2.2.2 * t.2.2.1) ∧ f = (L.map fun t ↦ t.1 * x ^ t.2.1 * t.2.2.1).sum

lemma expPoly_add {f g : E} (hf : ExpPoly x f) (hg : ExpPoly x g) : ExpPoly x (f + g) := by
  obtain ⟨L₁, h₁, rfl⟩ := hf
  obtain ⟨L₂, h₂, rfl⟩ := hg
  refine ⟨L₁ ++ L₂, fun t ht ↦ ?_, by simp⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact h₁ t ht
  · exact h₂ t ht

lemma expPoly_neg {f : E} (hf : ExpPoly x f) : ExpPoly x (-f) := by
  obtain ⟨L, h, rfl⟩ := hf
  refine ⟨L.map fun t ↦ (-t.1, t.2.1, t.2.2.1, t.2.2.2), fun t ht ↦ ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨h1, h2, h3⟩ := h t' ht'
    exact ⟨by rw [map_neg, h1, neg_zero], h2, h3⟩
  · rw [List.map_map, ← neg_one_mul, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply]
    ring

lemma expPoly_mul {f g : E} (hf : ExpPoly x f) (hg : ExpPoly x g) : ExpPoly x (f * g) := by
  obtain ⟨L₁, h₁, rfl⟩ := hf
  obtain ⟨L₂, h₂, rfl⟩ := hg
  refine ⟨L₁.flatMap fun t₁ ↦ L₂.map fun t₂ ↦
    (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2.1 * t₂.2.2.1, t₁.2.2.2 + t₂.2.2.2), ?_, ?_⟩
  · intro t ht
    obtain ⟨t₁, ht₁, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a1, c1, u1⟩ := h₁ t₁ ht₁
    obtain ⟨a2, c2, u2⟩ := h₂ t₂ ht₂
    refine ⟨?_, ?_, ?_⟩
    · simp only [Derivation.leibniz, smul_eq_mul, a1, a2, mul_zero, add_zero]
    · simp only [map_add, c1, c2, add_zero]
    · simp only [Derivation.leibniz, smul_eq_mul, u1, u2]
      ring
  · clear h₁ h₂
    induction L₁ with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons, List.sum_cons, add_mul, ih, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_map, ← List.sum_map_mul_left]
      congr 1
      congr 1
      refine List.map_congr_left fun t₂ _ ↦ ?_
      simp only [Function.comp_apply]
      ring

lemma expPoly_term (a c u : E) (ha : a′ = 0) (hc : c′ = 0) (hu : u′ = c * u) :
    ExpPoly x (a * u) :=
  ⟨[(a, 0, u, c)], fun t ht ↦ by
    rw [List.mem_singleton.mp ht]
    exact ⟨ha, hc, hu⟩, by simp⟩

lemma monoL_val (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ m : UE,
    (∀ n ∈ m.nodes, n ∈ e.nodes) → monoL m = true →
      ∃ a c u : E, a′ = 0 ∧ c′ = 0 ∧ u′ = c * u ∧ UE.val x ρ m = a * u
  | .cst q, _, _ => ⟨(q : E), 0, 1, Differential.deriv_ratCast_L q, map_zero _, by simp,
      by simp [UE.val]⟩
  | .exp a, hm, h => by
    have hmem : UE.exp a ∈ e.nodes := hm _ (by simp [UE.nodes])
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    exact ⟨1, (UE.val x ρ a)′, ρ (.exp a), Derivation.map_one_eq_zero _,
      linX_deriv x ρ hR hx a hma (by simpa [monoL] using h), (hR.2.1 a hmem).1,
      by simp [UE.val]⟩
  | .mul a b, hm, h => by
    simp only [monoL, Bool.and_eq_true] at h
    obtain ⟨a1, c1, u1, ha1, hc1, hu1, hv1⟩ :=
      monoL_val hR hx a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1
    obtain ⟨a2, c2, u2, ha2, hc2, hu2, hv2⟩ :=
      monoL_val hR hx b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2
    refine ⟨a1 * a2, c1 + c2, u1 * u2, ?_, ?_, ?_, ?_⟩
    · simp only [Derivation.leibniz, smul_eq_mul, ha1, ha2, mul_zero, add_zero]
    · simp only [map_add, hc1, hc2, add_zero]
    · simp only [Derivation.leibniz, smul_eq_mul, hu1, hu2]
      ring
    · simp only [UE.val, hv1, hv2]
      ring
  | .inv a, hm, h => by
    obtain ⟨a1, c1, u1, ha1, hc1, hu1, hv1⟩ := monoL_val hR hx a hm (by simpa [monoL] using h)
    refine ⟨a1⁻¹, -c1, u1⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [Derivation.leibniz_inv, ha1, smul_zero]
    · rw [map_neg, hc1, neg_zero]
    · rw [Derivation.leibniz_inv, hu1, smul_eq_mul]
      by_cases hu0 : u1 = 0
      · simp [hu0]
      · field_simp
    · simp only [UE.val, hv1, mul_inv]
  | .x, _, h => by simp [monoL, constX] at h
  | .add a b, hm, h => ⟨UE.val x ρ (.add a b), 0, 1,
      constX_deriv x ρ hR _ hm (by simpa [monoL] using h), map_zero _, by simp, by ring⟩
  | .neg a, hm, h => ⟨UE.val x ρ (.neg a), 0, 1,
      constX_deriv x ρ hR _ hm (by simpa [monoL] using h), map_zero _, by simp, by ring⟩
  | .root n a, hm, h => ⟨UE.val x ρ (.root n a), 0, 1,
      constX_deriv x ρ hR _ hm (by simpa [monoL] using h), map_zero _, by simp, by ring⟩
  | .log a, hm, h => ⟨UE.val x ρ (.log a), 0, 1,
      constX_deriv x ρ hR _ hm (by simpa [monoL] using h), map_zero _, by simp, by ring⟩
  | .atan a, _, h => by simp [monoL, constX] at h

lemma termL_expPoly (hR : Realizes x ρ e) (hx : x′ = 1) : ∀ m : UE,
    (∀ n ∈ m.nodes, n ∈ e.nodes) → termL m = true → ExpPoly x (UE.val x ρ m)
  | .x, _, _ => ⟨[(1, 1, 1, 0)], fun t ht ↦ by
      rw [List.mem_singleton.mp ht]
      simp, by simp [UE.val]⟩
  | .add a b, hm, h => by
    simp only [termL, Bool.and_eq_true] at h
    exact expPoly_add x (termL_expPoly hR hx a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1)
      (termL_expPoly hR hx b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2)
  | .mul a b, hm, h => by
    simp only [termL, Bool.and_eq_true] at h
    exact expPoly_mul x (termL_expPoly hR hx a (fun n hn ↦ hm n (List.mem_append_left _ hn)) h.1)
      (termL_expPoly hR hx b (fun n hn ↦ hm n (List.mem_append_right _ hn)) h.2)
  | .neg a, hm, h => by
    simp only [termL] at h
    exact expPoly_neg x (termL_expPoly hR hx a hm h)
  | .exp a, hm, h => by
    simp only [termL] at h
    have hmem : UE.exp a ∈ e.nodes := hm _ (by simp [UE.nodes])
    have hma : ∀ n ∈ a.nodes, n ∈ e.nodes := fun n hn ↦ hm n (List.mem_append_left _ hn)
    have h1 := (hR.2.1 a hmem).1
    have := expPoly_term x 1 (UE.val x ρ a)′ (ρ (.exp a)) (Derivation.map_one_eq_zero _)
      (linX_deriv x ρ hR hx a hma h) h1
    simpa [UE.val] using this
  | .inv a, hm, h => by
    obtain ⟨a1, c1, u1, ha1, hc1, hu1, hv1⟩ :=
      monoL_val x ρ hR hx (.inv a) hm (by simpa [termL, monoL] using h)
    rw [hv1]
    exact expPoly_term x a1 c1 u1 ha1 hc1 hu1
  | .cst q, hm, h => by
    have := expPoly_term x (q : E) 0 1 (Differential.deriv_ratCast_L q) (map_zero _)
      (by simp)
    simpa [UE.val] using this
  | .root n a, hm, h => by
    have := expPoly_term x (UE.val x ρ (.root n a)) 0 1
      (constX_deriv x ρ hR _ hm (by simpa [termL] using h)) (map_zero _) (by simp)
    simpa using this
  | .log a, hm, h => by
    have := expPoly_term x (UE.val x ρ (.log a)) 0 1
      (constX_deriv x ρ hR _ hm (by simpa [termL] using h)) (map_zero _) (by simp)
    simpa using this
  | .atan a, _, h => by simp [termL, constX] at h

/-- **A term `a xᵏ u` has an elementary integral.** -/
lemma hei_term (hx : x′ = 1) (c u : E) (hc : c′ = 0) (hu : u′ = c * u) :
    ∀ (k : ℕ) (a : E), a′ = 0 → HasElementaryIntegral (a * x ^ k * u) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    by_cases h0 : c = 0
    · have : a * x ^ 0 * u = (a * u * x)′ := by
        rw [Derivation.leibniz, Derivation.leibniz, ha, hu, h0, hx]
        simp
      rw [this]
      exact hasElementaryIntegral_of_deriv _
    · have : a * x ^ 0 * u = (a * u / c)′ := by
        rw [Derivation.leibniz_div, Derivation.leibniz, ha, hu, hc]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact hasElementaryIntegral_of_deriv _
  | succ k ih =>
    intro a ha
    by_cases h0 : c = 0
    · have : a * x ^ (k + 1) * u = (a * u * x ^ (k + 2) / (k + 2))′ := by
        rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz, ha, hu, h0,
          Derivation.leibniz_pow, hx]
        have h2 : ((k : E) + 2)′ = 0 := by
          rw [show (k : E) + 2 = (((k + 2 : ℕ) : ℚ) : E) by push_cast; ring,
            Differential.deriv_ratCast_L]
        rw [h2]
        have hk2 : (k : E) + 2 ≠ 0 := by
          have : ((k + 2 : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast at this
          exact this
        simp only [smul_eq_mul, nsmul_eq_mul]
        field_simp
        push_cast
        ring
      rw [this]
      exact hasElementaryIntegral_of_deriv _
    · have hk1 : ((k : E) + 1 + 0) = k + 1 := by ring
      have h1 : a * x ^ (k + 1) * u =
          (a * x ^ (k + 1) * u / c)′ - (a * (k + 1) / c) * x ^ k * u := by
        rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz, ha, hu, hc,
          Derivation.leibniz_pow, hx]
        simp only [smul_eq_mul, nsmul_eq_mul]
        field_simp
        push_cast
        ring
      rw [h1]
      refine (hasElementaryIntegral_of_deriv _).sub (ih _ ?_)
      rw [Derivation.leibniz_div, Derivation.leibniz, ha, hc]
      have : ((k : E) + 1)′ = 0 := by
        rw [show (k : E) + 1 = (((k + 1 : ℕ) : ℚ) : E) by push_cast; ring,
          Differential.deriv_ratCast_L]
      rw [this]
      simp

lemma expPoly_hei (hx : x′ = 1) {f : E} (hf : ExpPoly x f) : HasElementaryIntegral f := by
  obtain ⟨L, hL, rfl⟩ := hf
  induction L with
  | nil =>
    have : ((([] : List (E × ℕ × E × E)).map fun t ↦ t.1 * x ^ t.2.1 * t.2.2.1).sum) = (0 : E)′ :=
      by simp
    rw [this]
    exact hasElementaryIntegral_of_deriv _
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨h1, h2, h3⟩ := hL t (List.mem_cons_self ..)
    exact (hei_term x hx t.2.2.2 t.2.2.1 h2 h3 t.2.1 t.1 h1).add
      (ih fun t' ht' ↦ hL t' (List.mem_cons_of_mem _ ht'))

end Sem

/-- **Exponential polynomials: elementary.** -/
def epDecide (e : UE) : Option Bool := if termL e then some true else none

theorem epDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : epDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold epDecide at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ expPoly_hei x hx (termL_expPoly x ρ hR hx e (fun _ hn ↦ hn) ht),
    fun _ ↦ rfl⟩

/-- **Exponential polynomials with sines and cosines of `b`**, read through `exp(i b)`. -/
def tDecideEP (b : UE) (e : UT) : Option Bool := runTrigG epDecide b e

theorem tDecideEP_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecideEP b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec epDecide (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ _ _ x' ρ' hx' hR' _ ↦
    epDecide_spec e₀ ans h x' ρ' hx' hR') b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
