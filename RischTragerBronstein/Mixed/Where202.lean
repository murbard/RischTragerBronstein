import RischTragerBronstein.Mixed.CurveSwap
import RischTragerBronstein.Mixed.UnifiedHermiteP
import RischTragerBronstein.Mixed.EigRed193

/-!
# (a202) Two readings of `where` curves

**A curve `Q(y) = log x` read in the variable `y`.** On a curve `c log x = Q₀(y)`, i.e.
`log x = Q(y)` with `Q ∈ ℚ[Y]` (`y³ + y = log x`, `y³ − 3y = log x`, `y⁴ + y = log x`), the field
`Kc(x, log x, y)` is `Kc(y, x)`, and `x` is an exponential over `Kc(y)`: `x = exp(Q(y))`. With
`φ = x Q′(y)` (`φ y′ = 1`: differentiate `Q(y) = log x`), the integrability of `f` for `d/dx`
is the integrability of `φ f` for the derivation `φ d/dx` (`hasElementaryIntegral_rescale_iff`),
for which `y` has derivative `1` and `x` is `exp(Q(y))`. So the integrand
`f(x, y, log x)` is the expression `f(exp(Q(u)), u, Q(u)) · exp(Q(u)) Q′(u)` of `Uni.UE` in the
variable `u`, decided by any decider correct in the shape of `uDecideS_spec` (`UCorrect`). This
covers every place of the curve at once, finite or infinite, rational or not: the residues at
the poles over a number field (`1/(x (y² − 2))`) and at places where `P(t, a)` is not linear in
`t` (`1/(x log x (y − 1))`) are those of the exponential tower over `ℚ(u)`.

* `evL`: the value of an integrand in `x`, `y` and `log x` (`EE`, the node `log x` only);
* `rd`, `lsRead`: the reading (`x ↦ exp(Q(u))`, `y ↦ u`, `log x ↦ Q(u)`, times
  `exp(Q(u)) Q′(u)`);
* `rd_val`, `rd_nodes`: its value and its nodes (only `exp(Q(u))`);
* **`lsDecideD_spec`**: a decider correct for the expressions, applied to the reading, is correct
  on the curve: in every differential field generated over its constants `Kc` by `x` (`x′ = 1`),
  `t` (`x t′ = 1`, a logarithm of `x`) and `y` with `Q(y) = t`.

**A radical curve `yⁿ = G(x)` decided by the eigenfunction deciders of a193.**
`uDecideEigRed_correct`, `uDecideEigMix_correct`: the deciders of `Mixed/EigRed193.lean` are
`UCorrect`, so `radDecideD_spec` applies to them on the reading `y = root(G, n)` of the curve
(`y³ where y⁶ = x²(x + 1)³`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Sup Curves.MT.Front GenAnti Biquad UE

/-! ### The eigenfunction deciders on a radical curve -/

/-- `uDecideEigRed` is correct in the shape of `UCorrect`. -/
theorem uDecideEigRed_correct : UCorrect.{0} uDecideEigRed :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideEigRed_ok e ans h Kc E hC hc x ρ hx hR hG

/-- `uDecideEigMix k` is correct in the shape of `UCorrect`. -/
theorem uDecideEigMix_correct (k : ℕ) : UCorrect.{0} (uDecideEigMix k) :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideEigMix_ok k e ans h Kc E hC hc x ρ hx hR hG

namespace LS202

/-! ### The reading of a curve `Q(y) = log x` in the variable `y` -/

/-- **The value of an integrand in `x`, `y` and `log x`**: the node `log x` has the value `t`;
other exponentials and logarithms the value `0` (the reading refuses them). -/
noncomputable def evL {M : Type*} [Field M] (x y t : M) : EE → M
  | .x => x
  | .y => y
  | .cst c => (c : M)
  | .add a b => evL x y t a + evL x y t b
  | .mul a b => evL x y t a * evL x y t b
  | .neg a => -evL x y t a
  | .inv a => (evL x y t a)⁻¹
  | .exp _ => 0
  | .log a => if a = EE.x then t else 0

/-- **The reading of the integrand**: `x ↦ exp(Q(u))`, `y ↦ u` (the variable), `log x ↦ Q(u)`. -/
def rd (Q : CPoly ℚ) : EE → Option UE
  | .x => some (.exp (HP.cUE Q))
  | .y => some .x
  | .cst c => some (.cst c)
  | .add a b => (rd Q a).bind fun a' ↦ (rd Q b).map fun b' ↦ .add a' b'
  | .mul a b => (rd Q a).bind fun a' ↦ (rd Q b).map fun b' ↦ .mul a' b'
  | .neg a => (rd Q a).map .neg
  | .inv a => (rd Q a).map .inv
  | .exp _ => none
  | .log a => if a = EE.x then some (HP.cUE Q) else none

/-- **The reading of the integrand times `dx/dy = exp(Q(u)) Q′(u)`.** -/
def lsRead (Q : CPoly ℚ) (e : EE) : Option UE :=
  (rd Q e).map fun u ↦ .mul u (.mul (.exp (HP.cUE Q)) (HP.cUE (CPoly.deriv Q)))

/-- **A decider on the reading.** -/
def lsDecideD (D : UE → Option Bool) (Q : CPoly ℚ) (e : EE) : Option Bool :=
  (lsRead Q e).bind D

section Val

variable {E : Type*} [Field E] [CharZero E]

/-- The nodes of the reading are `exp(Q(u))`. -/
lemma rd_nodes (Q : CPoly ℚ) : ∀ (e : EE) (u : UE), rd Q e = some u →
    ∀ s ∈ u.nodes, s = UE.exp (HP.cUE Q)
  | .x, u, h, s, hs => by
    obtain rfl := Option.some.inj h
    simp only [UE.nodes, HP.nodes_cUE, List.nil_append, List.mem_singleton] at hs
    exact hs
  | .y, u, h, s, hs => by
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hs
  | .cst _, u, h, s, hs => by
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hs
  | .add a b, u, h, s, hs => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact rd_nodes Q a a' ha s hs
    · exact rd_nodes Q b b' hb s hs
  | .mul a b, u, h, s, hs => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact rd_nodes Q a a' ha s hs
    · exact rd_nodes Q b b' hb s hs
  | .neg a, u, h, s, hs => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rd_nodes Q a a' ha s hs
  | .inv a, u, h, s, hs => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rd_nodes Q a a' ha s hs
  | .exp _, u, h, _, _ => by simp [rd] at h
  | .log a, u, h, s, hs => by
    simp only [rd] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp [HP.nodes_cUE] at hs

/-- The value of the reading: that of the integrand at `(x, y, Q(y))`, when the node
`exp(Q(u))` has the value `x`. -/
lemma rd_val (Q : CPoly ℚ) (x y : E) (ρ : UE → E) (hρ : ρ (UE.exp (HP.cUE Q)) = x) :
    ∀ (e : EE) (u : UE), rd Q e = some u → UE.val y ρ u = evL x y (P y Q) e
  | .x, u, h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val, evL, hρ]
  | .y, u, h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val, evL]
  | .cst _, u, h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val, evL]
  | .add a b, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evL, rd_val Q x y ρ hρ a a' ha, rd_val Q x y ρ hρ b b' hb]
  | .mul a b, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evL, rd_val Q x y ρ hρ a a' ha, rd_val Q x y ρ hρ b b' hb]
  | .neg a, u, h => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evL, rd_val Q x y ρ hρ a a' ha]
  | .inv a, u, h => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evL, rd_val Q x y ρ hρ a a' ha]
  | .exp _, u, h => by simp [rd] at h
  | .log a, u, h => by
    simp only [rd] at h
    split_ifs at h with ha
    obtain rfl := Option.some.inj h
    subst ha
    simp [evL, HP.val_cUE]

end Val

universe u

/-- **A decider correct for the expressions is correct on the curve `Q(y) = log x`**: in every
differential field `E` generated over its constants `Kc` by `x` (`x′ = 1`), a logarithm `t` of
`x` (`x t′ = 1`) and `y` with `Q(y) = t`, the answer of `D` on the reading is the decision for
the integrand `e(x, y, t)`. -/
theorem lsDecideD_spec (D : UE → Option Bool) (hD : UCorrect.{u} D) (Q : CPoly ℚ) (e : EE)
    (ans : Bool) (h : lsDecideD D Q e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [dE : Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y t : E) (hx : x′ = 1) (ht : x * t′ = 1) (hy : P y Q = t)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, t} : Set E)) :
    ans = true ↔ HasElementaryIntegral (evL x y t e) := by
  unfold lsDecideD at h
  obtain ⟨ue, hue, hD'⟩ := Option.bind_eq_some_iff.mp h
  unfold lsRead at hue
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.mp hue
  set Q' := CPoly.deriv Q with hQ'
  -- the chain rule: `Q(y)′ = Q′(y) y′`
  have hPd : (P y Q)′ = P y Q' * y′ := by
    simp only [P]; rw [aeval_deriv_rat, hQ', toPoly_deriv]
  set φ : E := x * P y Q' with hφ
  have hφy : φ * y′ = 1 := by
    rw [hφ, mul_assoc, ← hPd, hy]; exact ht
  have hφ0 : φ ≠ 0 := by intro h0; rw [h0, zero_mul] at hφy; exact zero_ne_one hφy
  have hx0 : x ≠ 0 := by intro h0; rw [h0, zero_mul] at ht; exact zero_ne_one ht
  have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd]; exact hz)).resolve_left hφ0)
  have hy1 : (rescale dE φ).deriv y = 1 := by rw [hd]; exact hφy
  set ρ : UE → E := fun _ ↦ x with hρdef
  have hnodes : ∀ s ∈ (UE.mul u0 (.mul (.exp (HP.cUE Q)) (HP.cUE Q'))).nodes,
      s = UE.exp (HP.cUE Q) := by
    intro s hs
    simp only [UE.nodes, HP.nodes_cUE, List.nil_append, List.append_nil, List.mem_append,
      List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact rd_nodes Q e u0 hu0 s hs
    · exact hs
  have hmem : UE.exp (HP.cUE Q) ∈ (UE.mul u0 (.mul (.exp (HP.cUE Q)) (HP.cUE Q'))).nodes := by
    simp [UE.nodes, HP.nodes_cUE]
  have hR : @Realizes E _ _ (rescale dE φ) y ρ
      (UE.mul u0 (.mul (.exp (HP.cUE Q)) (HP.cUE Q'))) := by
    refine ⟨fun k c hk ↦ ?_, fun a₀ ha ↦ ?_, fun a₀ ha ↦ ?_, fun a₀ ha ↦ ?_,
      fun q hq _ _ _ ↦ ?_⟩
    · cases hnodes _ hk
    · have ha' := hnodes _ ha
      injection ha' with h1
      subst h1
      refine ⟨?_, hx0⟩
      change φ * x′ = φ * (UE.val y ρ (HP.cUE Q))′ * x
      rw [HP.val_cUE, hPd, hx]
      linear_combination hφ - (P y Q' * x) * hφy
    · cases hnodes _ ha
    · cases hnodes _ ha
    · cases hnodes _ hq
  have hG : Gen Kc y ρ (UE.mul u0 (.mul (.exp (HP.cUE Q)) (HP.cUE Q'))) := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hgen z)
    set M := adjoin Kc (insert y (ρ '' {r | r ∈ (UE.mul u0 (.mul (.exp (HP.cUE Q))
      (HP.cUE Q'))).nodes})) with hM
    have hyM : y ∈ M := subset_adjoin Kc _ (Or.inl rfl)
    have hxM : x ∈ M := subset_adjoin Kc _ (Or.inr ⟨_, hmem, rfl⟩)
    intro v hv
    rcases hv with hv | hv | hv
    · rw [hv]; exact hxM
    · rw [hv]; exact hyM
    · rw [Set.mem_singleton_iff] at hv
      rw [hv, ← hy]
      exact P_mem M y hyM Q
  have key := @hD _ ans hD' Kc E _ _ _ _ (rescale dE φ) hDA _ _ hC hconst' y ρ hy1 hR hG
  have hv : UE.val y ρ (UE.mul u0 (.mul (.exp (HP.cUE Q)) (HP.cUE Q'))) =
      φ * evL x y t e := by
    have h1 := rd_val Q x y ρ rfl e u0 hu0
    rw [hy] at h1
    have h2 : UE.val y ρ (UE.mul u0 (.mul (.exp (HP.cUE Q)) (HP.cUE Q'))) =
        UE.val y ρ u0 * (x * P y Q') := by
      simp only [UE.val, HP.val_cUE, hρdef]
    rw [h2, h1, hφ]
    ring
  rw [key, hv]
  exact hasElementaryIntegral_rescale_iff dE φ _ hφ0

end LS202

end Uni
