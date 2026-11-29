import RischTragerBronstein.Mixed.UnifiedSub

/-!
# Two exponentials of logarithms of rationals used through their product

`cˣ` is read `exp(x · log c)`, the node `log c` being a constant transcendental over `ℚ`
(`Realizes`). With two bases the field `C(x, A, B)`, `A = exp(q₁ log c₁)`, `B = exp(q₂ log c₂)`,
has two exponential generators whose relation depends on the relation between `log c₁` and
`log c₂`, which `Realizes` does not fix. When the expression uses `A` and `B` only through their
product `U = A B` (`mergeMul`), it lies in the subfield `N = C(x, U)`, and `E = N(A)` with `A` an
exponential over `N`: the decision in `N` is the decision in `E` (`subG_spec`). In `N` the
product is one exponential, `U′ = (q₁′ log c₁ + q₂′ log c₂) U`, read as an exponential of the
class of `uDecide0` (`expL`, constants `ℚ(λ)`):

* `prodDecideG` (**no hypothesis beyond `Realizes`**): `q₁` of degree at most `1`, `q₂` of degree
  `2` (`2ˣ 3^(x²)`): with the shifted variable `x̃ = x + s`, `s = (μ log c₁ + β log c₂)/(δ log c₂)`
  (`q₁′ = μ`, `q₂′ = β + δx`), `U′ = (δ/2 · x̃² · log c₂)′ U`, the expression `c₂^((δ/2) x̃²)`
  (`prodDecideG_spec`); the expression must not contain `x` outside the exponentials.
* `prodDecideL` (**under `LogRel`**): `q₁ = q₂ = q` (`2ˣ 3ˣ/x`): `U = exp(q (log c₁ + log c₂))`,
  the expression `(c₁c₂)^q` with the node `log(c₁c₂)` valued `log c₁ + log c₂`, transcendental
  by `LogRel` (`prodDecideL_spec`).

`LogRel ρ e`: for logarithm nodes of positive rationals `cᵢ` and integers `kᵢ` with
`∏ cᵢ^kᵢ ≠ 1`, `∑ kᵢ ρ(log cᵢ)` is transcendental over `ℚ` — true for the real logarithms
(`∑ kᵢ log cᵢ = log ∏ cᵢ^kᵢ`, Hermite–Lindemann). Without it `2ˣ 3ˣ/x` has no decision that
holds in every realization: with `ρ(log 3) = −ρ(log 2)` (allowed by `Realizes`) the integrand
is `1/x`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-! ### Syntax -/

/-- Replace the products `A·B` and `B·A` by `U`. -/
def mergeMul (A B U : UE) : UE → UE
  | .mul a b =>
    if (a = A ∧ b = B) ∨ (a = B ∧ b = A) then U
    else .mul (mergeMul A B U a) (mergeMul A B U b)
  | .add a b => .add (mergeMul A B U a) (mergeMul A B U b)
  | .neg a => .neg (mergeMul A B U a)
  | .inv a => .inv (mergeMul A B U a)
  | t => t

/-- No `x` outside the nodes. -/
def noX : UE → Bool
  | .x => false
  | .add a b => noX a && noX b
  | .mul a b => noX a && noX b
  | .neg a => noX a
  | .inv a => noX a
  | _ => true

/-- The exponential nodes. -/
def expArgsU (e : UE) : List UE :=
  e.nodes.eraseDups.filterMap fun s ↦
    match s with
    | .exp a => some a
    | _ => none

/-- `LogRel`: the integer relations of the logarithms of positive rationals (Hermite–Lindemann:
`∑ kᵢ log cᵢ = log ∏ cᵢ^kᵢ` is transcendental unless `∏ cᵢ^kᵢ = 1`). -/
def LogRel {E : Type*} [Field E] [CharZero E] (ρ : UE → E) (e : UE) : Prop :=
  ∀ l : List (ℚ × ℤ), (∀ p ∈ l, UE.log (.cst p.1) ∈ e.nodes ∧ 0 < p.1) →
    (l.map fun p ↦ p.1 ^ p.2).prod ≠ 1 →
    RFC.Transc (algebraMap ℚ E) (l.map fun p ↦ (p.2 : E) * ρ (.log (.cst p.1))).sum

/-! ### Values -/

section Val

variable {E : Type*} [Field E] [CharZero E]

lemma val_congr' (x : E) (ρ₁ ρ₂ : UE → E) (w : UE) (h : ∀ s ∈ w.nodes, ρ₁ s = ρ₂ s) :
    val x ρ₁ w = val x ρ₂ w :=
  val_map (RingHom.id E) x ρ₂ ρ₁ w h

lemma val_mergeMul (A B U : UE) (x : E) (ρ : UE → E)
    (hU : val x ρ U = val x ρ A * val x ρ B) : ∀ e : UE, val x ρ (mergeMul A B U e) = val x ρ e
  | .mul a b => by
    unfold mergeMul
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hU]; rfl
      · rw [hU, mul_comm]; rfl
    · simp only [UE.val, val_mergeMul A B U x ρ hU a, val_mergeMul A B U x ρ hU b]
  | .add a b => by
    simp only [mergeMul, UE.val, val_mergeMul A B U x ρ hU a, val_mergeMul A B U x ρ hU b]
  | .neg a => by simp only [mergeMul, UE.val, val_mergeMul A B U x ρ hU a]
  | .inv a => by simp only [mergeMul, UE.val, val_mergeMul A B U x ρ hU a]
  | .x => rfl
  | .cst _ => rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

lemma val_noX (x y : E) (ρ : UE → E) : ∀ e : UE, noX e = true → val x ρ e = val y ρ e
  | .x, h => by cases h
  | .add a b, h => by
    simp only [noX, Bool.and_eq_true] at h
    simp only [UE.val, val_noX x y ρ a h.1, val_noX x y ρ b h.2]
  | .mul a b, h => by
    simp only [noX, Bool.and_eq_true] at h
    simp only [UE.val, val_noX x y ρ a h.1, val_noX x y ρ b h.2]
  | .neg a, h => by simp only [noX] at h; simp only [UE.val, val_noX x y ρ a h]
  | .inv a, h => by simp only [noX] at h; simp only [UE.val, val_noX x y ρ a h]
  | .cst _, _ => rfl
  | .root _ _, _ => rfl
  | .exp _, _ => rfl
  | .log _, _ => rfl
  | .atan _, _ => rfl

lemma polyOf_nodesL : ∀ (a : UE) (p : CPoly ℚ), polyOf a = some p → a.nodes = []
  | .x, _, _ => rfl
  | .cst _, _, _ => rfl
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, polyOf_nodesL a p₁ h₁, polyOf_nodesL b p₂ h₂]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, polyOf_nodesL a p₁ h₁, polyOf_nodesL b p₂ h₂]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, -⟩ := Option.bind_eq_some_iff.mp h
    simp [nodes, polyOf_nodesL a p₁ h₁]
  | .inv _, _, h => by cases h
  | .root _ _, _, h => by cases h
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

/-- The derivative of a polynomial expression. -/
lemma deriv_polyOf [Differential E] (x : E) (hx : x′ = 1) (ρ : UE → E) (a : UE) (p : CPoly ℚ)
    (h : polyOf a = some p) :
    (val x ρ a)′ = aeval x (CPoly.toPoly (CPoly.trim (CPoly.deriv p))) := by
  rw [polyOf_val x ρ a p h, CPoly.toPoly_trim, CPoly.toPoly_deriv]
  unfold Biquad.P
  rw [aeval_def, aeval_def]
  exact deriv_eval₂_const (algebraMap ℚ E) (fun r ↦ by
    rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) x hx _

lemma aeval_short (x : E) (d : CPoly ℚ) (h : d.length ≤ 1) :
    aeval x (CPoly.toPoly d) = ((d.getD 0 0 : ℚ) : E) := by
  match d, h with
  | [], _ => simp [CPoly.toPoly]
  | [a], _ => simp [CPoly.toPoly]

lemma aeval_two (x : E) (β δ : ℚ) : aeval x (CPoly.toPoly ([β, δ] : CPoly ℚ)) = (β : E) + (δ : E) * x := by
  simp [CPoly.toPoly]

end Val

/-! ### The decision in the field of the product -/

section Core

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- `subG_spec` with the exponential generator `A`
/-- **The core**: the field `E` is `N(A)`, `N` the field of `e₀` (realized with `x′`, `ρ₀`), `A`
an exponential of an element of `N`, `B = U/A`; the value of `e₀` is the value of `e`. -/
theorem prodCore (e e₀ : UE) (ans : Bool) (h : uDecide0 e₀ = some ans) (hk : rootsPos e₀ = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (a₁ a₂ U : UE) (x' : E) (ρ₀ : UE → E)
    (hA : UE.exp a₁ ∈ e.nodes)
    (he : ∀ n ∈ e.nodes, n = UE.exp a₁ ∨ n = UE.exp a₂ ∨ (ρ n)′ = 0)
    (ha₁ : ∀ n ∈ a₁.nodes, (ρ n)′ = 0)
    (hx' : x'′ = 1) (hxc : (x - x')′ = 0)
    (hU : U ∈ e₀.nodes) (hρU : ρ₀ U = ρ (.exp a₁) * ρ (.exp a₂))
    (hR₀ : Realizes x' ρ₀ e₀) (hval : val x' ρ₀ e₀ = val x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  have hcm : ∀ (M : IntermediateField Kc E) (z : E), z′ = 0 → z ∈ M := fun M z hz ↦ by
    obtain ⟨k, rfl⟩ := hconst z hz
    exact M.algebraMap_mem k
  have hxe : x = x' + (x - x') := by ring
  have hxS : x ∈ adjoin Kc (insert x' (ρ₀ '' {s | s ∈ e₀.nodes})) := by
    rw [hxe]
    exact add_mem (subset_adjoin Kc _ (Or.inl rfl)) (hcm _ _ hxc)
  have ha : val x ρ a₁ ∈ adjoin Kc (insert x' (ρ₀ '' {s | s ∈ e₀.nodes})) :=
    val_mem_of_nodes x ρ _ hxS a₁ fun n hn ↦ hcm _ _ (ha₁ n hn)
  have hθ := hR.2.1 a₁ hA
  have key := subG_spec e₀ ans (fun _ _ _ _ _ _ _ _ _ _ hC' hc' x'' ρ'' hx'' hR'' hG'' ↦
      uDecide0_spec e₀ ans h hC' hc' x'' ρ'' hx'' hR'' hG'') hk hC hconst x' ρ₀ hx' hR₀
    (ρ (.exp a₁)) (val x ρ a₁) ha (Or.inl hθ) (by
      intro z
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨n, hn, rfl⟩)
      · rw [hxe]
        exact add_mem (subset_adjoin Kc _ (Or.inr (Or.inl rfl))) (hcm _ _ hxc)
      · rcases he n hn with rfl | rfl | hc
        · exact subset_adjoin Kc _ (Or.inl rfl)
        · have e1 : ρ (.exp a₂) = ρ₀ U / ρ (.exp a₁) := by
            rw [hρU, mul_div_cancel_left₀ _ hθ.2]
          rw [e1]
          exact div_mem (subset_adjoin Kc _ (Or.inr (Or.inr ⟨U, hU, rfl⟩)))
            (subset_adjoin Kc _ (Or.inl rfl))
        · exact hcm _ _ hc)
  rw [← hval]
  exact key

end Core


/-! ### The two readings -/

/-- `exp(q · log c)`: `q` and `c`. -/
def expLogArg : UE → Option (UE × ℚ)
  | .mul q (.log (.cst c)) => some (q, c)
  | _ => none

/-- The exponential `c₂^((δ/2) x²)`. -/
def gaussU (δ c₂ : ℚ) : UE := .exp (.mul (.mul (.cst (δ / 2)) (.mul .x .x)) (.log (.cst c₂)))

/-- **`A = c₁^q₁`, `q₁` of degree at most `1`, `B = c₂^q₂`, `q₂` of degree `2`, used through
`A B`**: the expression in `U = c₂^((δ/2) x̃²)`, `x̃ = x + s`, decided by `uDecide0`. -/
def prodG1 (q₁ : UE) (c₁ : ℚ) (q₂ : UE) (c₂ : ℚ) (e : UE) : Option Bool :=
  match polyOf q₁, polyOf q₂ with
  | some p₁, some p₂ =>
    match CPoly.trim (CPoly.deriv p₂) with
    | [_, δ] =>
      if decide ((CPoly.trim (CPoly.deriv p₁)).length ≤ 1) && decide (δ ≠ 0) && decide (c₂ ≠ 1) &&
          nodesIn e [.log (.cst c₁), .exp (.mul q₁ (.log (.cst c₁))), .log (.cst c₂),
            .exp (.mul q₂ (.log (.cst c₂)))] &&
          decide (gaussU δ c₂ ∉ e.nodes) &&
          nodesIn (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
            (gaussU δ c₂) e) [.log (.cst c₂), gaussU δ c₂] &&
          noX (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
            (gaussU δ c₂) e) &&
          rootsPos (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
            (gaussU δ c₂) e) then
        uDecide0 (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
          (gaussU δ c₂) e)
      else none
    | _ => none
  | _, _ => none

/-- **`cₐ^(linear) · c_b^(quadratic)`, without a hypothesis on the logarithms.** -/
def prodDecideG (e : UE) : Option Bool :=
  match expArgsU e with
  | [a₁, a₂] =>
    match expLogArg a₁, expLogArg a₂ with
    | some (q₁, c₁), some (q₂, c₂) =>
      (prodG1 q₁ c₁ q₂ c₂ e).orElse fun _ ↦ prodG1 q₂ c₂ q₁ c₁ e
    | _, _ => none
  | _ => none

/-- **`c₁^q · c₂^q` used through the product**: the expression in `U = (c₁c₂)^q`, the node
`log(c₁c₂)` for `log c₁ + log c₂`, decided by `uDecide0` (correct under `LogRel`). -/
def prodL (q₁ : UE) (c₁ : ℚ) (q₂ : UE) (c₂ : ℚ) (e : UE) : Option Bool :=
  if (polyOf q₁).isSome && decide (q₁ = q₂) && decide (0 < c₁) && decide (0 < c₂) &&
      decide (c₁ * c₂ ≠ 1) &&
      nodesIn e [.log (.cst c₁), .exp (.mul q₁ (.log (.cst c₁))), .log (.cst c₂),
        .exp (.mul q₂ (.log (.cst c₂)))] &&
      decide (UE.log (.cst (c₁ * c₂)) ∉ e.nodes) &&
      decide (UE.exp (.mul q₁ (.log (.cst (c₁ * c₂)))) ∉ e.nodes) &&
      nodesIn (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
        (.exp (.mul q₁ (.log (.cst (c₁ * c₂))))) e)
        [.log (.cst (c₁ * c₂)), .exp (.mul q₁ (.log (.cst (c₁ * c₂))))] &&
      rootsPos (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
        (.exp (.mul q₁ (.log (.cst (c₁ * c₂))))) e) then
    uDecide0 (mergeMul (.exp (.mul q₁ (.log (.cst c₁)))) (.exp (.mul q₂ (.log (.cst c₂))))
      (.exp (.mul q₁ (.log (.cst (c₁ * c₂))))) e)
  else none

/-- **`c₁^q c₂^q` used through the product, under `LogRel`.** -/
def prodDecideL (e : UE) : Option Bool :=
  match expArgsU e with
  | [a₁, a₂] =>
    match expLogArg a₁, expLogArg a₂ with
    | some (q₁, c₁), some (q₂, c₂) => prodL q₁ c₁ q₂ c₂ e
    | _, _ => none
  | _ => none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma logCst_deriv (x : E) (ρ : UE → E) (e : UE) (hR : Realizes x ρ e) (c : ℚ)
    (h : UE.log (.cst c) ∈ e.nodes) : (ρ (.log (.cst c)))′ = 0 := by
  rw [(hR.2.2.1 (.cst c) h).1]
  change ((c : E))′ / (c : E) = 0
  rw [Differential.deriv_ratCast_L, zero_div]

set_option maxHeartbeats 3200000 in
-- the shifted variable and the product
/-- **`prodG1` is correct** (no hypothesis beyond `Realizes`). -/
theorem prodG1_spec (q₁ : UE) (c₁ : ℚ) (q₂ : UE) (c₂ : ℚ) (e : UE) (ans : Bool)
    (h : prodG1 q₁ c₁ q₂ c₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold prodG1 at h
  split at h
  · rename_i p₁ p₂ hp₁ hp₂
    split at h
    · rename_i β δ hd₂
      split_ifs at h with hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨hd₁, hδ⟩, hc₂⟩, hN⟩, hUn⟩, hN₀⟩, hnx⟩, hk⟩ := hchk
      set A : UE := .exp (.mul q₁ (.log (.cst c₁))) with hA
      set B : UE := .exp (.mul q₂ (.log (.cst c₂))) with hB
      set U : UE := gaussU δ c₂ with hU
      set e₀ : UE := mergeMul A B U e with he₀
      obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
      obtain ⟨hsub₀, hmem₀⟩ := nodesIn_iff hN₀
      set L₁ := ρ (.log (.cst c₁)) with hL₁
      set L₂ := ρ (.log (.cst c₂)) with hL₂
      have hm₁ : UE.log (.cst c₁) ∈ e.nodes := hmem _ (by simp)
      have hm₂ : UE.log (.cst c₂) ∈ e.nodes := hmem _ (by simp)
      have hmA : A ∈ e.nodes := hmem _ (by simp)
      have hmB : B ∈ e.nodes := hmem _ (by simp)
      have hl₁' : L₁′ = 0 := logCst_deriv x ρ e hR c₁ hm₁
      have hl₂' : L₂′ = 0 := logCst_deriv x ρ e hR c₂ hm₂
      have hL₂0 : L₂ ≠ 0 := by
        have := hR.2.2.2.2 c₂ hm₂ hc₂ X X_ne_zero
        rwa [eval₂_X] at this
      have hτA := hR.2.1 _ hmA
      have hτB := hR.2.1 _ hmB
      have hc0 : ∀ r : ℚ, ((r : ℚ) : E)′ = 0 := Differential.deriv_ratCast_L
      set μ : ℚ := (CPoly.trim (CPoly.deriv p₁)).getD 0 0 with hμ
      have hq₁' : (val x ρ q₁)′ = (μ : E) := by
        rw [deriv_polyOf x hx ρ q₁ p₁ hp₁, aeval_short x _ hd₁]
      have hq₂' : (val x ρ q₂)′ = (β : E) + (δ : E) * x := by
        rw [deriv_polyOf x hx ρ q₂ p₂ hp₂, hd₂, aeval_two]
      set s : E := ((μ : E) * L₁ + (β : E) * L₂) / ((δ : E) * L₂) with hs
      have hδE : (δ : E) ≠ 0 := Rat.cast_ne_zero.mpr hδ
      have hsδ : (δ : E) * s * L₂ = (μ : E) * L₁ + (β : E) * L₂ := by
        rw [hs]; field_simp
      have hs' : s′ = 0 := by
        have hnum : ((μ : E) * L₁ + (β : E) * L₂)′ = 0 := by
          rw [map_add, Derivation.leibniz, Derivation.leibniz, hl₁', hl₂', hc0, hc0]; simp
        have hden : ((δ : E) * L₂)′ = 0 := by
          rw [Derivation.leibniz, hl₂', hc0]; simp
        rw [hs, Derivation.leibniz_div, hnum, hden]; simp
      set x' : E := x + s with hx'def
      have hx' : x'′ = 1 := by rw [hx'def, map_add, hx, hs', add_zero]
      have hxc : (x - x')′ = 0 := by
        rw [hx'def, show x - (x + s) = -s by ring, map_neg, hs', neg_zero]
      set ρ₀ : UE → E := fun n ↦ if n = U then ρ A * ρ B else ρ n with hρ₀
      have hρU : ρ₀ U = ρ A * ρ B := if_pos rfl
      have hρe : ∀ n ∈ e.nodes, ρ₀ n = ρ n := fun n hn ↦
        if_neg fun h' : n = U ↦ hUn (h' ▸ hn)
      have hρL₂ : ρ₀ (.log (.cst c₂)) = L₂ := hρe _ hm₂
      have hne : ∀ n ∈ e₀.nodes, n = UE.log (.cst c₂) ∨ n = U := fun n hn ↦ by
        simpa using hsub₀ n hn
      -- the derivative of the product
      have hUd : (ρ₀ U)′ = (val x' ρ₀ (.mul (.mul (.cst (δ / 2)) (.mul .x .x))
          (.log (.cst c₂))))′ * ρ₀ U := by
        rw [hρU]
        have e1 : val x' ρ₀ (.mul (.mul (.cst (δ / 2)) (.mul .x .x)) (.log (.cst c₂))) =
            (((δ / 2 : ℚ)) : E) * (x' * x') * L₂ := by
          simp only [UE.val]; rw [hρL₂]
        have hA' : (ρ A)′ = (μ : E) * L₁ * ρ A := by
          rw [hτA.1]
          simp only [UE.val]
          rw [Derivation.leibniz, hl₁', hq₁']
          simp only [smul_zero, zero_add, smul_eq_mul]
          ring
        have hB' : (ρ B)′ = ((β : E) + (δ : E) * x) * L₂ * ρ B := by
          rw [hτB.1]
          simp only [UE.val]
          rw [Derivation.leibniz, hl₂', hq₂']
          simp only [smul_zero, zero_add, smul_eq_mul]
          ring
        have hd : ((((δ / 2 : ℚ)) : E) * (x' * x') * L₂)′ = (δ : E) * x' * L₂ := by
          simp only [Derivation.leibniz, hl₂', hc0, hx', smul_eq_mul]
          push_cast
          ring
        have hprod : (ρ A * ρ B)′ = ρ A * (((β : E) + (δ : E) * x) * L₂ * ρ B) +
            ρ B * ((μ : E) * L₁ * ρ A) := by
          rw [Derivation.leibniz, hA', hB']
          simp only [smul_eq_mul]
        rw [e1, hd, hprod, hx'def]
        linear_combination (-(ρ A * ρ B)) * hsδ
      have hU0 : ρ₀ U ≠ 0 := by rw [hρU]; exact mul_ne_zero hτA.2 hτB.2
      have hR₀ : Realizes x' ρ₀ e₀ := by
        refine ⟨fun n a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
          fun c hn hc P hP ↦ ?_⟩
        · rcases hne _ hn with h' | h' <;> simp [hU, gaussU] at h'
        · rcases hne _ hn with h' | h'
          · cases h'
          · rw [hU, gaussU, UE.exp.injEq] at h'
            subst h'
            exact ⟨hUd, hU0⟩
        · rcases hne _ hn with h' | h'
          · rw [UE.log.injEq] at h'
            subst h'
            rw [hρL₂]
            exact hR.2.2.1 (.cst c₂) hm₂
          · simp [hU, gaussU] at h'
        · rcases hne _ hn with h' | h' <;> simp [hU, gaussU] at h'
        · rcases hne _ hn with h' | h'
          · rw [UE.log.injEq, UE.cst.injEq] at h'
            subst h'
            rw [hρL₂]
            exact hR.2.2.2.2 c hm₂ hc P hP
          · simp [hU, gaussU] at h'
      have hval : val x' ρ₀ e₀ = val x ρ e := by
        rw [val_noX x' x ρ₀ e₀ hnx, he₀, val_mergeMul A B U x ρ₀ (by
            show ρ₀ U = ρ₀ A * ρ₀ B
            rw [hρU, hρe A hmA, hρe B hmB]),
          val_congr' x ρ₀ ρ e hρe]
      have he : ∀ n ∈ e.nodes, n = UE.exp (.mul q₁ (.log (.cst c₁))) ∨
          n = UE.exp (.mul q₂ (.log (.cst c₂))) ∨ (ρ n)′ = 0 := fun n hn ↦ by
        have := hsub n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr hl₁')
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hl₂')
        · exact Or.inr (Or.inl rfl)
      have ha₁ : ∀ n ∈ (UE.mul q₁ (.log (.cst c₁))).nodes, (ρ n)′ = 0 := fun n hn ↦ by
        simp only [UE.nodes, polyOf_nodesL q₁ p₁ hp₁, List.nil_append, List.mem_singleton] at hn
        rw [hn]; exact hl₁'
      exact prodCore e e₀ ans h hk hC hconst x ρ hR hG _ _ U x' ρ₀ hmA he ha₁ hx' hxc
        (hmem₀ _ (by simp)) hρU hR₀ hval
    · cases h
  · cases h

/-- **`prodDecideG` is correct** (no hypothesis beyond `Realizes`). -/
theorem prodDecideG_spec (e : UE) (ans : Bool) (h : prodDecideG e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold prodDecideG at h
  split at h
  · split at h
    · rcases h1 : prodG1 _ _ _ _ e with _ | b
      · rw [h1] at h
        exact prodG1_spec _ _ _ _ e ans h hC hconst x ρ hx hR hG
      · rw [h1] at h
        cases h
        exact prodG1_spec _ _ _ _ e _ h1 hC hconst x ρ hx hR hG
    · cases h
  · cases h

set_option maxHeartbeats 3200000 in
-- the node `log(c₁c₂)` and the product
/-- **`prodL` is correct under `LogRel`.** -/
theorem prodL_spec (q₁ : UE) (c₁ : ℚ) (q₂ : UE) (c₂ : ℚ) (e : UE) (ans : Bool)
    (h : prodL q₁ c₁ q₂ c₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hL : LogRel ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold prodL at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p₁, hp₁⟩, rfl⟩, hc₁⟩, hc₂⟩, hc12⟩, hN⟩, hLn⟩, hUn⟩, hN₀⟩, hk⟩ := hchk
  set A : UE := .exp (.mul q₁ (.log (.cst c₁))) with hA
  set B : UE := .exp (.mul q₁ (.log (.cst c₂))) with hB
  set Ln : UE := .log (.cst (c₁ * c₂)) with hLndef
  set U : UE := .exp (.mul q₁ Ln) with hU
  set e₀ : UE := mergeMul A B U e with he₀
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨hsub₀, hmem₀⟩ := nodesIn_iff hN₀
  set L₁ := ρ (.log (.cst c₁)) with hL₁
  set L₂ := ρ (.log (.cst c₂)) with hL₂
  have hm₁ : UE.log (.cst c₁) ∈ e.nodes := hmem _ (by simp)
  have hm₂ : UE.log (.cst c₂) ∈ e.nodes := hmem _ (by simp)
  have hmA : A ∈ e.nodes := hmem _ (by simp)
  have hmB : B ∈ e.nodes := hmem _ (by simp)
  have hl₁' : L₁′ = 0 := logCst_deriv x ρ e hR c₁ hm₁
  have hl₂' : L₂′ = 0 := logCst_deriv x ρ e hR c₂ hm₂
  have hτA := hR.2.1 _ hmA
  have hτB := hR.2.1 _ hmB
  set ρ₀ : UE → E := fun n ↦ if n = U then ρ A * ρ B else if n = Ln then L₁ + L₂ else ρ n
    with hρ₀
  have hρU : ρ₀ U = ρ A * ρ B := if_pos rfl
  have hρLn : ρ₀ Ln = L₁ + L₂ := by simp [hρ₀, hU, hLndef]
  have hρe : ∀ n ∈ e.nodes, ρ₀ n = ρ n := fun n hn ↦ by
    have h1 : n ≠ U := fun h' : n = U ↦ hUn (h' ▸ hn)
    have h2 : n ≠ Ln := fun h' : n = Ln ↦ hLn (h' ▸ hn)
    simp [hρ₀, h1, h2]
  have hne : ∀ n ∈ e₀.nodes, n = Ln ∨ n = U := fun n hn ↦ by
    simpa using hsub₀ n hn
  have hq : ∀ y : E, ∀ σ : UE → E, val y σ q₁ = val y ρ q₁ := fun y σ ↦ by
    rw [polyOf_val y σ q₁ p₁ hp₁, polyOf_val y ρ q₁ p₁ hp₁]
  have hUd : (ρ₀ U)′ = (val x ρ₀ (.mul q₁ Ln))′ * ρ₀ U := by
    rw [hρU]
    have e1 : val x ρ₀ (.mul q₁ Ln) = val x ρ q₁ * (L₁ + L₂) := by
      change UE.val x ρ₀ q₁ * ρ₀ Ln = _
      rw [hq x ρ₀, hρLn]
    have hA' : (ρ A)′ = (val x ρ q₁)′ * L₁ * ρ A := by
      rw [hτA.1]
      simp only [UE.val]
      rw [Derivation.leibniz, hl₁']
      simp only [smul_zero, zero_add, smul_eq_mul]
      ring
    have hB' : (ρ B)′ = (val x ρ q₁)′ * L₂ * ρ B := by
      rw [hτB.1]
      simp only [UE.val]
      rw [Derivation.leibniz, hl₂']
      simp only [smul_zero, zero_add, smul_eq_mul]
      ring
    rw [e1, Derivation.leibniz, Derivation.leibniz, hA', hB', map_add, hl₁', hl₂']
    simp only [smul_eq_mul, add_zero, mul_zero]
    ring
  have hU0 : ρ₀ U ≠ 0 := by rw [hρU]; exact mul_ne_zero hτA.2 hτB.2
  have hc12E : ((c₁ * c₂ : ℚ) : E) ≠ 0 := Rat.cast_ne_zero.mpr (mul_pos hc₁ hc₂).ne'
  have hR₀ : Realizes x ρ₀ e₀ := by
    refine ⟨fun n a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc P hP ↦ ?_⟩
    · rcases hne _ hn with h' | h' <;> simp [hU, hLndef] at h'
    · rcases hne _ hn with h' | h'
      · simp [hLndef] at h'
      · rw [hU, UE.exp.injEq] at h'
        subst h'
        exact ⟨hUd, hU0⟩
    · rcases hne _ hn with h' | h'
      · rw [hLndef, UE.log.injEq] at h'
        subst h'
        refine ⟨?_, hc12E⟩
        rw [← hLndef, hρLn, map_add, hl₁', hl₂', add_zero]
        change (0 : E) = (((c₁ * c₂ : ℚ) : E))′ / ((c₁ * c₂ : ℚ) : E)
        rw [Differential.deriv_ratCast_L, zero_div]
      · simp [hU] at h'
    · rcases hne _ hn with h' | h' <;> simp [hU, hLndef] at h'
    · rcases hne _ hn with h' | h'
      · rw [hLndef, UE.log.injEq, UE.cst.injEq] at h'
        subst h'
        rw [← hLndef, hρLn]
        have key := hL [(c₁, 1), (c₂, 1)] (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨hm₁, hc₁⟩
          · exact ⟨hm₂, hc₂⟩) (by simpa using hc12)
        have e2 : ([(c₁, (1 : ℤ)), (c₂, 1)].map fun p ↦ (p.2 : E) * ρ (.log (.cst p.1))).sum =
            L₁ + L₂ := by simp [hL₁, hL₂]
        rw [e2] at key
        exact key P hP
      · simp [hU] at h'
  have hval : val x ρ₀ e₀ = val x ρ e := by
    rw [he₀, val_mergeMul A B U x ρ₀ (by
        show ρ₀ U = ρ₀ A * ρ₀ B
        rw [hρU, hρe A hmA, hρe B hmB]),
      val_congr' x ρ₀ ρ e hρe]
  have he : ∀ n ∈ e.nodes, n = UE.exp (.mul q₁ (.log (.cst c₁))) ∨
      n = UE.exp (.mul q₁ (.log (.cst c₂))) ∨ (ρ n)′ = 0 := fun n hn ↦ by
    have := hsub n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr hl₁')
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hl₂')
    · exact Or.inr (Or.inl rfl)
  have ha₁ : ∀ n ∈ (UE.mul q₁ (.log (.cst c₁))).nodes, (ρ n)′ = 0 := fun n hn ↦ by
    simp only [UE.nodes, polyOf_nodesL q₁ p₁ hp₁, List.nil_append, List.mem_singleton] at hn
    rw [hn]; exact hl₁'
  exact prodCore e e₀ ans h hk hC hconst x ρ hR hG _ _ U x ρ₀ hmA he ha₁ hx
    (by rw [sub_self, map_zero]) (hmem₀ _ (by simp)) hρU hR₀ hval

/-- **`prodDecideL` is correct under `LogRel`.** -/
theorem prodDecideL_spec (e : UE) (ans : Bool) (h : prodDecideL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hL : LogRel ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold prodDecideL at h
  split at h
  · split at h
    · exact prodL_spec _ _ _ _ e ans h hC hconst x ρ hx hR hL hG
    · cases h
  · cases h

end Spec

end Uni
