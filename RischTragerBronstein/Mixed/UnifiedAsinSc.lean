import RischTragerBronstein.Mixed.UnifiedAsin

/-!
# `u = asin L` with another square root of a multiple of `1 − L²`

The parser reads `asin(x/3)` as `atan((x/3)/√(1 − x²/9))`, and the integrand
`1/(2 √(9 − x²) √(asin(x/3)))` has the other square root `√(9 − x²)`, of `9 (1 − x²/9)`. In every
realization `√(9 − x²) = ± 3 √(1 − x²/9)`; `aDecideSg` treats two square roots of one polynomial
(`sameSq`), `rootSgnCG` two square roots of proportional polynomials, `√a = ± c √b` for
`a = c² b`, `c` rational: the decisions for the two signs, when they agree, are the decision
(`rootSgnCG_spec`). `aDecideSgC`, `aDecideSgC_spec`: with `aDecideX` after the replacement, as in
`aDecideSg`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `r = √a`, `y = √b` with `a = c² b` for a rational `c > 0` (polynomial expressions): `c`. -/
def sameSqC (r y : UE) : Option ℚ :=
  match r, y with
  | .root 2 a, .root 2 b =>
    match polyOf a, polyOf b with
    | some pa, some pb =>
      let pa := CPoly.trim pa
      let pb := CPoly.trim pb
      if pb.isEmpty then none else
      let c2 := CPoly.lead pa / CPoly.lead pb
      match Curves.MT.Front.KS.qsqrt? c2 with
      | some c => if 0 < c ∧ pa = CPoly.trim (CPoly.smul (c ^ 2) pb) then some c else none
      | none => none
    | _, _ => none
  | _, _ => none

/-- **The decision with `r = ± c y`**: the decisions of `D` for the two signs, when they agree. -/
def rootSgnCG (D : UE → Option Bool) (r y e : UE) : Option Bool :=
  match sameSqC r y with
  | some c =>
    if decide (r ∈ e.nodes) && decide (y ∈ e.nodes) &&
        replOK r (.mul (.cst c) y) (sgnRepl r y c e) e &&
        replOK r (.mul (.cst (-c)) y) (sgnRepl r y (-c) e) e then
      (D (sgnRepl r y c e)).bind fun b₁ ↦ (D (sgnRepl r y (-c) e)).bind fun b₂ ↦
        if b₁ = b₂ then some b₁ else none
    else none
  | none => none

section Sgn

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma sameSqC_val {r y : UE} {c : ℚ} (h : sameSqC r y = some c) (x : E) (ρ : UE → E) :
    ∃ a b, r = .root 2 a ∧ y = .root 2 b ∧ UE.val x ρ a = (c : E) ^ 2 * UE.val x ρ b := by
  unfold sameSqC at h
  split at h
  · rename_i a b
    split at h
    · rename_i pa pb hpa hpb
      simp only at h
      split_ifs at h with hb
      split at h
      · rename_i c' hc'
        split_ifs at h with hc
        obtain rfl := Option.some.inj h
        refine ⟨a, b, rfl, rfl, ?_⟩
        rw [polyOf_val x ρ a pa hpa, polyOf_val x ρ b pb hpb]
        have h1 : Biquad.P x pa = Biquad.P x (CPoly.trim pa) := by simp [Biquad.P]
        have h2 : Biquad.P x pb = Biquad.P x (CPoly.trim pb) := by simp [Biquad.P]
        rw [h1, h2, hc.2]
        simp [Biquad.P, CPoly.toPoly_smul]
      · cases h
    · cases h
  · cases h

/-- **`rootSgnCG` is correct** for a correct decision function `D`, in every realization
(whatever the sign of `r/(c y)` in it). -/
theorem rootSgnCG_spec (D : UE → Option Bool)
    (hDs : ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
      ∀ (K' F' : Type u) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
      ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀)))
    (r y e : UE) (ans : Bool) (h : rootSgnCG D r y e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rootSgnCG at h
  split at h
  · rename_i c hsq
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hr, hy⟩, hok₁⟩, hok₂⟩ := hok
    obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hb
    subst hb
    obtain rfl := Option.some.inj h
    obtain ⟨a, b, rfl, rfl, hab⟩ := sameSqC_val hsq x ρ
    have hsq2 : ρ (.root 2 a) ^ 2 = ((c : E) * ρ (.root 2 b)) ^ 2 := by
      rw [hR.1 2 a hr, mul_pow, hR.1 2 b hy, hab]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₁ x ρ hR hG (by
        simp [UE.val, hpos])
      have key := hDs _ _ h₁ Kc E hC hconst x _ hx hR' hG'
      rw [hval] at key
      exact key
    · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₂ x ρ hR hG (by
        simp [UE.val, hneg])
      have key := hDs _ _ h₂ Kc E hC hconst x _ hx hR' hG'
      rw [hval] at key
      exact key
  · cases h

end Sgn

/-- **The decision in `u = asin L` with another square root of a multiple of `1 − L²`**
(`1/(√(9 − x²) √(asin(x/3)))`): `aDecideX` for the two signs (`rootSgnCG`). -/
def aDecideSgC (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (findAsin e).findSome? fun (Lqp : UE × ℚ × ℚ) ↦
    e.nodes.eraseDups.findSome? fun r ↦
      if r ≠ .root 2 (omL Lqp.1) && (sameSqC r (.root 2 (omL Lqp.1))).isSome then
        rootSgnCG (aDecideX search cert) r (.root 2 (omL Lqp.1)) e
      else none

section Tool

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`aDecideSgC` is correct**, for every search and every certificate function. -/
theorem aDecideSgC_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : aDecideSgC search cert e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aDecideSgC at h
  obtain ⟨Lqp, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hc
  exact rootSgnCG_spec (aDecideX search cert)
    (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      aDecideX_spec search cert e₀ ans h hC' hc' x' ρ' hx' hR' hG') _ _ e ans h hC hconst x ρ hx
    hR hG

end Tool

end Uni
