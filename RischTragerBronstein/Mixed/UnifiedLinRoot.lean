import RischTragerBronstein.Mixed.UnifiedProdD
import RischTragerBronstein.Mixed.CurveLin

/-!
# Roots of one linear polynomial: every integrand is elementary (a164)

* **`linRoot_elem`**: in a differential field generated over its constants by `x` (`x′ = 1`)
  and `y` with `yᴺ = p₀ + p₁ x` (`p₁ ≠ 0`), every element has an elementary integral: `x` is a
  rational function of `y`, `y′ ≠ 0`, and after the change of derivation `(1/y′) d/dx` every
  element is a rational function of `y` with derivative `1` (the argument of `linCurve_elem`).
* `linRootD`: one node `root(a, N)`, `a` a polynomial of degree one: `elementary`;
  **`linRootD_ok`**.
* `r2D`, **`r2D_ok`**: `uDecideR2` (two radicals of one radicand with coprime orders read as
  powers of `root(a, j₁ j₂)`) with any correct decider; with `linRootD`:
  `1/(√x − x^(−1/3))` (`x = t⁶`), whose certificate search ran past 25 s (`linR2`,
  **`linR2_ok`**).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Elem

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma ratCast_deriv0 (hC : ∀ c : Kc, c′ = 0) (q : ℚ) : (q : E)′ = 0 := by
  rw [← map_ratCast (algebraMap Kc E) q, deriv_algebraMap, hC, map_zero]

/-- **Roots of a linear polynomial**: every element of the field has an elementary integral. -/
theorem linRoot_elem (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (p₀ p₁ : ℚ)
    (hp₁ : p₁ ≠ 0) (N : ℕ) (hy : y ^ N = (p₀ : E) + (p₁ : E) * x)
    (hgen : ∀ z : E, z ∈ adjoin Kc (insert x ({y} : Set E))) (f : E) :
    HasElementaryIntegral f := by
  have hp₁E : (p₁ : E) ≠ 0 := Rat.cast_ne_zero.mpr hp₁
  -- `y′ ≠ 0`
  have hy0 : y′ ≠ 0 := by
    intro h0
    have h1 : (y ^ N)′ = 0 := by rw [Derivation.leibniz_pow, h0, smul_zero, smul_zero]
    have h2 : ((p₀ : E) + (p₁ : E) * x)′ = (p₁ : E) := by
      rw [map_add, Derivation.leibniz, ratCast_deriv0 hC, ratCast_deriv0 hC, hx]
      simp
    rw [hy, h2] at h1
    exact hp₁E h1
  -- every element of `E` is a rational function of `y`
  have hxy : x = (y ^ N - (p₀ : E)) / (p₁ : E) := by
    field_simp
    linear_combination -hy
  have hall : ∀ z : E, z ∈ Kc⟮y⟯ := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hgen z)
    have hyM : y ∈ Kc⟮y⟯ := mem_adjoin_simple_self Kc y
    rintro w (rfl | hw)
    · rw [hxy]
      exact div_mem (sub_mem (pow_mem hyM N) (SubfieldClass.ratCast_mem _ p₀))
        (SubfieldClass.ratCast_mem _ p₁)
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact hyM
  -- the change of derivation `(1/y′) d/dx`
  obtain ⟨φ, hφ⟩ : ∃ φ : E, φ = (y′)⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero hy0
  have hd : ∀ w : E, (rescale dE φ).deriv w = φ * w′ := fun w ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hy1 : (rescale dE φ).deriv y = 1 := by rw [hd, hφ, inv_mul_cancel₀ hy0]
  rw [← hasElementaryIntegral_rescale_iff dE φ f hφ0]
  obtain ⟨r, s, hrs⟩ :=
    (IntermediateField.mem_adjoin_simple_iff (F := Kc) (α := y) (φ * f)).mp (hall (φ * f))
  by_cases hs : s = 0
  · have key := @hasElementaryIntegral_rational_in Kc E _ _ _ _ (rescale dE φ) _ hDA hC y hy1
      0 1 one_ne_zero 0
    have e0 : φ * f = 0 := by rw [hrs, hs, map_zero, div_zero]
    rw [e0]
    simpa only [map_zero, map_one, div_one, zero_div, add_zero, zero_add] using key
  · have key := @hasElementaryIntegral_rational_in Kc E _ _ _ _ (rescale dE φ) _ hDA hC y hy1
      r s hs 0
    rw [hrs]
    simpa only [map_zero, zero_add] using key

end Elem

/-- **One root of a polynomial of degree one**: `elementary`. -/
def linRootD (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root N a] =>
    match polyOf a with
    | some p =>
      match CPoly.trim p with
      | [_, p₁] =>
        if decide (p₁ ≠ 0) && decide (0 < N) && e.nodes.all (fun m ↦ decide (m = .root N a))
        then some true else none
      | _ => none
    | none => none
  | _ => none

set_option maxHeartbeats 1600000 in
-- the node, the generators
/-- **`linRootD` is correct.** -/
theorem linRootD_ok : UOK linRootD := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold linRootD at h
  split at h
  next N a hnd =>
    split at h
    next p hp =>
      split at h
      next p₀ p₁ htr =>
        split_ifs at h with hchk
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        obtain ⟨⟨hp₁, hN⟩, hall⟩ := hchk
        have hmem : UE.root N a ∈ e.nodes := by
          have : UE.root N a ∈ e.nodes.eraseDups := by rw [hnd]; exact List.mem_singleton_self _
          exact List.mem_eraseDups.mp this
        have hy : ρ (.root N a) ^ N = (p₀ : E) + (p₁ : E) * x := by
          rw [hR.1 N a hmem, polyOf_val x ρ a p hp]
          simp only [P, ← CPoly.toPoly_trim p, htr, CPoly.toPoly_cons, CPoly.toPoly_nil]
          simp
        simp only [true_iff]
        refine linRoot_elem hC x (ρ (.root N a)) hx p₀ p₁ hp₁ N hy (fun z ↦ ?_) _
        refine (adjoin_le_iff.mpr ?_) (hG z)
        rintro v (rfl | ⟨m, hm, rfl⟩)
        · exact subset_adjoin Kc _ (Or.inl rfl)
        · rw [hall m hm]
          exact subset_adjoin Kc _ (Or.inr rfl)
      all_goals exact absurd h (by simp)
    all_goals exact absurd h (by simp)
  all_goals exact absurd h (by simp)

/-- **Two radicals `root(a, j₁)`, `root(a, j₂)` with `c j₁ + d j₂ = 1`**, read as powers of
`root(a, j₁ j₂)`, decided by `D` (a164: `uDecideR2` with any correct decider). -/
def r2D (D : UE → Option Bool) (j₁ j₂ : ℕ) (c d : ℤ) (a e : UE) : Option Bool :=
  (polyOf a).bind fun p ↦
    (r2Sig j₁ j₂ a e).bind fun e' ↦
      if decide (c * j₁ + d * j₂ = 1) && decide (0 < j₁) && decide (0 < j₂) && !CPoly.isZero p &&
          e.nodes.all (fun n ↦ decide (n = .root j₁ a) || decide (n = .root j₂ a)) &&
          decide (UE.root j₁ a ∈ e.nodes) && decide (UE.root j₂ a ∈ e.nodes) &&
          e'.nodes.all (fun n ↦ decide (n = .root (j₁ * j₂) a)) &&
          decide (UE.root (j₁ * j₂) a ∈ e'.nodes) then
        D e'
      else none

set_option maxHeartbeats 1600000 in
-- the powers of the two radicals
/-- **`r2D` is correct** when `D` is. -/
theorem r2D_ok (D : UE → Option Bool) (hD : UOK D) (j₁ j₂ : ℕ) (c d : ℤ) (a : UE) :
    UOK (r2D D j₁ j₂ c d a) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold r2D at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcd, hj₁⟩, hj₂⟩, hp0⟩, hen⟩, hm₁⟩, hm₂⟩, he'n⟩, hmem⟩ := hchk
  have ha0 : a.nodes = [] := polyOf_nodes a p hp
  obtain ⟨A, hA⟩ : ∃ A : E, A = UE.val x ρ a := ⟨_, rfl⟩
  have hAP : A = P x p := by rw [hA]; exact polyOf_val x ρ a p hp
  have hA0 : A ≠ 0 := by rw [hAP]; exact P_ne_zero hC x hx p hp0
  obtain ⟨r₁, hr₁⟩ : ∃ r : E, r = ρ (.root j₁ a) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : E, r = ρ (.root j₂ a) := ⟨_, rfl⟩
  have h₁ : r₁ ^ j₁ = A := by rw [hr₁, hA]; exact hR.1 j₁ a hm₁
  have h₂ : r₂ ^ j₂ = A := by rw [hr₂, hA]; exact hR.1 j₂ a hm₂
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ hA0 (by rw [← h₁, h0, zero_pow (Nat.pos_iff_ne_zero.mp hj₁)])
  have hr₂0 : r₂ ≠ 0 := fun h0 ↦ hA0 (by rw [← h₂, h0, zero_pow (Nat.pos_iff_ne_zero.mp hj₂)])
  obtain ⟨w, hw⟩ : ∃ w : E, w = r₁ ^ d * r₂ ^ c := ⟨_, rfl⟩
  have z₁ : r₁ ^ ((j₁ : ℤ)) = A := by rw [zpow_natCast, h₁]
  have z₂ : r₂ ^ ((j₂ : ℤ)) = A := by rw [zpow_natCast, h₂]
  have hw₁ : w ^ j₂ = r₁ := by
    rw [hw, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    have e1 : d * (j₂ : ℤ) = 1 - c * j₁ := by linarith
    have e2 : r₁ ^ (1 - c * (j₁ : ℤ)) = r₁ * (A ^ c)⁻¹ := by
      rw [zpow_sub₀ hr₁0, zpow_one, mul_comm c, zpow_mul, z₁, div_eq_mul_inv]
    have e3 : r₂ ^ (c * (j₂ : ℤ)) = A ^ c := by rw [mul_comm, zpow_mul, z₂]
    rw [e1, e2, e3, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero c hA0), mul_one]
  have hw₂ : w ^ j₁ = r₂ := by
    rw [hw, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    have e1 : c * (j₁ : ℤ) = 1 - d * j₂ := by linarith
    have e2 : r₂ ^ (1 - d * (j₂ : ℤ)) = r₂ * (A ^ d)⁻¹ := by
      rw [zpow_sub₀ hr₂0, zpow_one, mul_comm d, zpow_mul, z₂, div_eq_mul_inv]
    have e3 : r₁ ^ (d * (j₁ : ℤ)) = A ^ d := by rw [mul_comm, zpow_mul, z₁]
    rw [e1, e2, e3, mul_comm (A ^ d), mul_assoc, inv_mul_cancel₀ (zpow_ne_zero d hA0), mul_one]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = fun _ ↦ w := ⟨_, rfl⟩
  have hval : UE.val x ρ' e' = UE.val x ρ e :=
    r2Sig_val x ρ ρ' j₁ j₂ a w (by rw [hw₁, hr₁]) (by rw [hw₂, hr₂]) (by rw [hρ']) e e' he'
  have hvala : UE.val x ρ' a = A := by
    rw [hA]
    exact val_congr x ρ' ρ a (by rw [ha0]; intro n hn; cases hn)
  have hR' : Realizes x ρ' e' := by
    refine ⟨fun k b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_, fun b hn ↦ ?_, fun q hn ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ : k = j₁ * j₂ ∧ b = a := by
        have := he'n _ hn
        injection this with h1 h2
        exact ⟨h1, h2⟩
      rw [hvala, hρ']
      show w ^ (j₁ * j₂) = A
      rw [pow_mul, hw₂, h₂]
    · cases he'n _ hn
    · cases he'n _ hn
    · cases he'n _ hn
    · cases he'n _ hn
  have hG' : Gen Kc x ρ' e' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hwM : w ∈ adjoin Kc (insert x (ρ' '' {t | t ∈ e'.nodes})) :=
      subset_adjoin Kc _ (Or.inr ⟨_, hmem, by rw [hρ']⟩)
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl rfl)
    · rcases hen n hn with h1 | h1
      · rw [h1, ← hr₁, ← hw₁]
        exact pow_mem hwM _
      · rw [h1, ← hr₂, ← hw₂]
        exact pow_mem hwM _
  have key := hD e' ans h Kc E hC hconst x ρ' hx hR' hG'
  rw [hval] at key
  exact key


/-- **Two roots of one polynomial of degree one with coprime orders** (`√x`, `∛x`): read as
powers of `root(a, j₁ j₂)` (`r2D`), then `elementary` (`linRootD`). -/
def linR2 (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root j₁ a₁, .root j₂ a₂] =>
    if a₁ = a₂ ∧ Nat.gcd j₁ j₂ = 1 ∧ 1 < j₁ ∧ 1 < j₂ then
      r2D linRootD j₁ j₂ (Nat.gcdA j₁ j₂) (Nat.gcdB j₁ j₂) a₁ e
    else none
  | _ => none

/-- **`linR2` is correct.** -/
theorem linR2_ok : UOK linR2 := by
  intro e ans h
  unfold linR2 at h
  split at h
  · split_ifs at h
    exact r2D_ok linRootD linRootD_ok _ _ _ _ _ e ans h
  · exact absurd h (by simp)

end Uni
