import RischTragerBronstein.Mixed.UnifiedTrigRtN
import RischTragerBronstein.Mixed.UnifiedTrigSub

/-!
# A radical of a Möbius transformation of `x` as the variable

`w = root((αx + β)/(γx + δ), k)` with `αδ − βγ ≠ 0` (`√x`, `∛(x − 1)`, `⁴√(1/x)`,
`root(x, 12)`): then `x = (δ wᵏ − β)/(α − γ wᵏ)` is a rational function of `w`, and the field
`C(x, w, θ₁, …)` of an expression in `x`, `w` and other nodes (exponentials, logarithms,
arctangents, other radicals) is `C(w, θ₁, …)`. With `w` as the variable (`mobSig`: `x ↦ X(w)`,
`w ↦ x`, the other nodes carried along, their values those of the original nodes; an
injectivity check on the nodes makes this well defined) and the derivation `c d/dx`,
`c = dx/dw = k Δ wᵏ⁻¹/(α − γ wᵏ)²` (`Δ = αδ − βγ`), the integrand is `c · e(X(w), w)`: a tower
over `ℚ(w)` without the radical (`exp(root(x, 12))`, `atan(√x)`, `log(√x + 1)`, `2ˣ √(x − 1)`,
`√(1/x) log(x + 2)/(x² − x)`), decided over the line in milliseconds, where the integrator over
the curve `wᵏ = (αx + β)/(γx + δ)` takes long.

* `uDecideMobG_spec`: for **any** decision function `D` correct in the shape of
  `uDecideS_spec` (`UOK D`), `D (c · mobSig e)` is the decision for `e`
  (`hasElementaryIntegral_rescale_iff`; the field is the same, the derivation rescaled);
* `uDecideMob`, `uDecideMob_spec`: with `D = chainU` (`uDecideX`, `uDecide0`, `hexpDecide`,
  `epDecide`, `ldDecide`, `exDecide`), for the radicals of `e` in turn.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-- **The reading in `w`**: `x ↦ X`, the node `root(a₀, k) ↦ x` (the new variable), the other
nodes carried along. -/
def mobSig (k : ℕ) (a₀ X : UE) : UE → UE
  | .x => X
  | .cst q => .cst q
  | .add a b => .add (mobSig k a₀ X a) (mobSig k a₀ X b)
  | .mul a b => .mul (mobSig k a₀ X a) (mobSig k a₀ X b)
  | .neg a => .neg (mobSig k a₀ X a)
  | .inv a => .inv (mobSig k a₀ X a)
  | .root j a => if UE.root j a = UE.root k a₀ then .x else .root j (mobSig k a₀ X a)
  | .exp a => .exp (mobSig k a₀ X a)
  | .log a => .log (mobSig k a₀ X a)
  | .atan a => .atan (mobSig k a₀ X a)

section Sig

variable {k : ℕ} {a₀ X : UE}

lemma mobSig_root_ne {j : ℕ} {a : UE} (hj : UE.root j a ≠ UE.root k a₀) :
    mobSig k a₀ X (.root j a) = .root j (mobSig k a₀ X a) := by
  simp [mobSig, hj]

lemma mobSig_root_eq : mobSig k a₀ X (.root k a₀) = .x := by
  simp [mobSig]

/-- The nodes of the image are images of nodes other than `root(a₀, k)`. -/
lemma mobSig_nodes (hX : X.nodes = []) : ∀ (m : UE),
    ∀ n' ∈ (mobSig k a₀ X m).nodes, ∃ n ∈ m.nodes, n ≠ .root k a₀ ∧ mobSig k a₀ X n = n'
  | .x, n', hn => by simp [mobSig, hX] at hn
  | .cst q, n', hn => by simp [mobSig, UE.nodes] at hn
  | .add a b, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX b n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a b, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX b n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .neg a, n', hn => mobSig_nodes hX a n' hn
  | .inv a, n', hn => mobSig_nodes hX a n' hn
  | .root j a, n', hn => by
    by_cases hj : UE.root j a = UE.root k a₀
    · simp [mobSig, hj, UE.nodes] at hn
    · rw [mobSig_root_ne hj] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX a n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), hj, mobSig_root_ne hj⟩
  | .exp a, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp, rfl⟩
  | .log a, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp, rfl⟩
  | .atan a, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := mobSig_nodes hX a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp, rfl⟩

/-- The nodes other than `root(a₀, k)` have images among the nodes of the image (`a₀` without
nodes). -/
lemma mobSig_fwd (ha₀ : a₀.nodes = []) : ∀ (m : UE),
    ∀ n ∈ m.nodes, n = .root k a₀ ∨ mobSig k a₀ X n ∈ (mobSig k a₀ X m).nodes
  | .x, n, hn => by cases hn
  | .cst q, n, hn => by cases hn
  | .add a b, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (mobSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · exact (mobSig_fwd ha₀ b n hn).imp id fun h ↦ List.mem_append_right _ h
  | .mul a b, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (mobSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · exact (mobSig_fwd ha₀ b n hn).imp id fun h ↦ List.mem_append_right _ h
  | .neg a, n, hn => mobSig_fwd ha₀ a n hn
  | .inv a, n, hn => mobSig_fwd ha₀ a n hn
  | .root j a, n, hn => by
    by_cases hj : UE.root j a = UE.root k a₀
    · obtain ⟨rfl, rfl⟩ := UE.root.inj hj
      left
      simpa [UE.nodes, ha₀] using hn
    · rw [mobSig_root_ne hj]
      rcases List.mem_append.mp hn with hn | hn
      · exact (mobSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
      · rw [List.mem_singleton.mp hn, mobSig_root_ne hj]
        exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp a, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (mobSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · rw [List.mem_singleton.mp hn]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log a, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (mobSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · rw [List.mem_singleton.mp hn]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan a, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (mobSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · rw [List.mem_singleton.mp hn]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-! The shape of a preimage (`X` a product). -/

lemma mobSig_root (hXm : ∃ u v, X = .mul u v) {j : ℕ} {m a' : UE}
    (h : mobSig k a₀ X m = .root j a') :
    ∃ a, m = .root j a ∧ mobSig k a₀ X a = a' ∧ UE.root j a ≠ UE.root k a₀ := by
  obtain ⟨u, v, rfl⟩ := hXm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root k a₀
    · rw [hi, mobSig_root_eq] at h; cases h
    · rw [mobSig_root_ne hi] at h
      obtain ⟨rfl, rfl⟩ := UE.root.inj h
      exact ⟨a, rfl, rfl, hi⟩
  | _ => simp [mobSig] at h

lemma mobSig_exp (hXm : ∃ u v, X = .mul u v) {m a' : UE} (h : mobSig k a₀ X m = .exp a') :
    ∃ a, m = .exp a ∧ mobSig k a₀ X a = a' := by
  obtain ⟨u, v, rfl⟩ := hXm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root k a₀
    · rw [hi, mobSig_root_eq] at h; cases h
    · rw [mobSig_root_ne hi] at h; cases h
  | exp a =>
    simp only [mobSig, UE.exp.injEq] at h
    exact ⟨a, rfl, h⟩
  | _ => simp [mobSig] at h

lemma mobSig_log (hXm : ∃ u v, X = .mul u v) {m a' : UE} (h : mobSig k a₀ X m = .log a') :
    ∃ a, m = .log a ∧ mobSig k a₀ X a = a' := by
  obtain ⟨u, v, rfl⟩ := hXm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root k a₀
    · rw [hi, mobSig_root_eq] at h; cases h
    · rw [mobSig_root_ne hi] at h; cases h
  | log a =>
    simp only [mobSig, UE.log.injEq] at h
    exact ⟨a, rfl, h⟩
  | _ => simp [mobSig] at h

lemma mobSig_atan (hXm : ∃ u v, X = .mul u v) {m a' : UE} (h : mobSig k a₀ X m = .atan a') :
    ∃ a, m = .atan a ∧ mobSig k a₀ X a = a' := by
  obtain ⟨u, v, rfl⟩ := hXm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root k a₀
    · rw [hi, mobSig_root_eq] at h; cases h
    · rw [mobSig_root_ne hi] at h; cases h
  | atan a =>
    simp only [mobSig, UE.atan.injEq] at h
    exact ⟨a, rfl, h⟩
  | _ => simp [mobSig] at h

lemma mobSig_cst (hXm : ∃ u v, X = .mul u v) {m : UE} {q : ℚ} (h : mobSig k a₀ X m = .cst q) :
    m = .cst q := by
  obtain ⟨u, v, rfl⟩ := hXm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root k a₀
    · rw [hi, mobSig_root_eq] at h; cases h
    · rw [mobSig_root_ne hi] at h; cases h
  | cst r =>
    simp only [mobSig, UE.cst.injEq] at h
    rw [h]
  | _ => simp [mobSig] at h

end Sig

section Val

variable {E : Type*} [Field E] (k : ℕ) (a₀ X : UE) (x w : E) (ρ ρ' : UE → E)

/-- **The value of the reading**: with `X(w) = x` and `w` the value of the radical. -/
lemma mobSig_val (hX : UE.val w ρ' X = x) (hρ : ρ (.root k a₀) = w) :
    ∀ (m : UE), (∀ n ∈ m.nodes, n ≠ .root k a₀ → ρ' (mobSig k a₀ X n) = ρ n) →
      UE.val w ρ' (mobSig k a₀ X m) = UE.val x ρ m
  | .x, _ => hX
  | .cst q, _ => rfl
  | .add a b, hn => by
    simp only [mobSig, UE.val,
      mobSig_val hX hρ a fun n h1 ↦ hn n (List.mem_append_left _ h1),
      mobSig_val hX hρ b fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, hn => by
    simp only [mobSig, UE.val,
      mobSig_val hX hρ a fun n h1 ↦ hn n (List.mem_append_left _ h1),
      mobSig_val hX hρ b fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, hn => by simp only [mobSig, UE.val, mobSig_val hX hρ a hn]
  | .inv a, hn => by simp only [mobSig, UE.val, mobSig_val hX hρ a hn]
  | .root j a, hn => by
    by_cases hj : UE.root j a = UE.root k a₀
    · rw [hj, mobSig_root_eq]
      exact hρ.symm
    · rw [mobSig_root_ne hj]
      have := hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hj
      rw [mobSig_root_ne hj] at this
      exact this
  | .exp a, hn => hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp)
  | .log a, hn => hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp)
  | .atan a, hn => hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp)

end Val

/-- The values of the new nodes: those of their (unique) preimage among the nodes `ns`. -/
noncomputable def mobRho {E : Type*} [Field E] (k : ℕ) (a₀ X : UE) (ns : List UE) (ρ : UE → E)
    (n' : UE) : E :=
  match ns.find? (fun n ↦ decide (n ≠ .root k a₀ ∧ mobSig k a₀ X n = n')) with
  | some n => ρ n
  | none => 0

lemma mobRho_spec {E : Type*} [Field E] (k : ℕ) (a₀ X : UE) (ns : List UE) (ρ : UE → E)
    (hinj : ∀ n ∈ ns, ∀ m ∈ ns, n ≠ .root k a₀ → m ≠ .root k a₀ →
      mobSig k a₀ X n = mobSig k a₀ X m → n = m) :
    ∀ n ∈ ns, n ≠ .root k a₀ → mobRho k a₀ X ns ρ (mobSig k a₀ X n) = ρ n := by
  intro n hn hnr
  unfold mobRho
  have hfind : (ns.find? fun m ↦
      decide (m ≠ .root k a₀ ∧ mobSig k a₀ X m = mobSig k a₀ X n)).isSome := by
    rw [List.find?_isSome]
    exact ⟨n, hn, by simp [hnr]⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
  rw [hm]
  have hmm := List.mem_of_find?_eq_some hm
  have hsm := List.find?_some hm
  simp only [decide_eq_true_eq] at hsm
  rw [hinj m hmm n hn hsm.1 hnr hsm.2]

/-! ### The Möbius transformation -/

/-- `α − γ xᵏ`. -/
def mobA (α γ : ℚ) (k : ℕ) : UE := .add (.cst α) (.mul (.cst (-γ)) (pw .x k))

/-- `X = (δ xᵏ − β)/(α − γ xᵏ)`: the old variable in the new one. -/
def mobX (α β γ δ : ℚ) (k : ℕ) : UE :=
  .mul (.add (.mul (.cst δ) (pw .x k)) (.cst (-β))) (.inv (mobA α γ k))

/-- `dX/dx = k Δ xᵏ⁻¹/(α − γ xᵏ)²`, `Δ = αδ − βγ`. -/
def mobF (α β γ δ : ℚ) (k : ℕ) : UE :=
  .mul (.mul (.cst (k * (α * δ - β * γ))) (pw .x (k - 1))) (.inv (.mul (mobA α γ k) (mobA α γ k)))

lemma pw_nodes : ∀ (j : ℕ), (pw UE.x j).nodes = []
  | 0 => rfl
  | j + 1 => by simp [pw, UE.nodes, pw_nodes j]

lemma mobX_nodes (α β γ δ : ℚ) (k : ℕ) : (mobX α β γ δ k).nodes = [] := by
  simp [mobX, mobA, UE.nodes, pw_nodes]

lemma mobF_nodes (α β γ δ : ℚ) (k : ℕ) : (mobF α β γ δ k).nodes = [] := by
  simp [mobF, mobA, UE.nodes, pw_nodes]

/-- The coefficients of a radicand `(αx + β)/(γx + δ)`: `(α, β, γ, δ)`. -/
def mobCoef (a : UE) : Option (ℚ × ℚ × ℚ × ℚ) :=
  match ratOf a with
  | some ND =>
    if (trim ND.1).length ≤ 2 ∧ (trim ND.2).length ≤ 2 then
      some ((trim ND.1).getD 1 0, (trim ND.1).getD 0 0, (trim ND.2).getD 1 0, (trim ND.2).getD 0 0)
    else none
  | none => none

/-- The checks: `0 < k`, the radical is a node, its radicand has no node, the reading is
injective on the other nodes. -/
def mobOK (k : ℕ) (a₀ X : UE) (ns : List UE) : Bool :=
  decide (0 < k) && decide (UE.root k a₀ ∈ ns) && decide (a₀.nodes = []) &&
    ns.all fun n ↦ ns.all fun m ↦
      decide (n ≠ .root k a₀ → m ≠ .root k a₀ → mobSig k a₀ X n = mobSig k a₀ X m → n = m)

/-- **The decision with `w = root(a₀, k)` as the variable**, `a₀ = (αx + β)/(γx + δ)`,
`αδ − βγ ≠ 0`, by a decision function `D`. -/
def uDecideMobG (D : UE → Option Bool) (k : ℕ) (a₀ e : UE) : Option Bool :=
  match mobCoef a₀ with
  | some (α, β, γ, δ) =>
    if α * δ - β * γ ≠ 0 ∧ mobOK k a₀ (mobX α β γ δ k) e.nodes = true then
      D (.mul (mobF α β γ δ k) (mobSig k a₀ (mobX α β γ δ k) e))
    else none
  | none => none

/-! ### Correctness -/

lemma P_len2 {M : Type*} [Field M] [CharZero M] (x : M) (l : CPoly ℚ) (h : l.length ≤ 2) :
    P x l = ((l.getD 0 0 : ℚ) : M) + ((l.getD 1 0 : ℚ) : M) * x := by
  rcases l with _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩
  · simp [P, CPoly.toPoly]
  · simp [P, CPoly.toPoly]
  · simp [P, CPoly.toPoly]
  · simp at h

private lemma deriv_ratCast_M {M : Type*} [Field M] [CharZero M] [Differential M] (q : ℚ) :
    ((q : M))′ = 0 := by
  have hd : ((q.den : ℤ) : M) ≠ 0 := by exact_mod_cast q.den_nz
  have e : (q : M) * ((q.den : ℤ) : M) = ((q.num : ℤ) : M) := by
    rw [← Rat.cast_intCast, ← Rat.cast_intCast, ← Rat.cast_mul]
    exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun z : M ↦ z′) e
  simp only [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left hd

/-- **The algebra of the Möbius radical**: from `wᵏ (γx + δ) = αx + β`, `x′ = 1`, `Δ ≠ 0`:
`α − γ wᵏ ≠ 0`, `x = (δ wᵏ − β)/(α − γ wᵏ)`, and `c = k Δ wᵏ⁻¹/(α − γ wᵏ)²` is nonzero with
`c w′ = 1`. -/
lemma mob_alg {M : Type*} [Field M] [CharZero M] [Differential M] (k : ℕ) (hk : 0 < k)
    (α β γ δ : ℚ) (hΔ : α * δ - β * γ ≠ 0) (x w : M) (hx : x′ = 1)
    (hw : w ^ k * ((γ : M) * x + δ) = (α : M) * x + β) :
    ((α : M) - γ * w ^ k ≠ 0) ∧ x = ((δ : M) * w ^ k - β) / ((α : M) - γ * w ^ k) ∧
      ((k : M) * ((α * δ - β * γ : ℚ) : M) * w ^ (k - 1) / ((α : M) - γ * w ^ k) ^ 2 ≠ 0) ∧
      (k : M) * ((α * δ - β * γ : ℚ) : M) * w ^ (k - 1) / ((α : M) - γ * w ^ k) ^ 2 * w′ = 1 := by
  have hΔM : ((α * δ - β * γ : ℚ) : M) ≠ 0 := by exact_mod_cast hΔ
  have hkey : ((γ : M) * x + δ) * ((α : M) - γ * w ^ k) = ((α * δ - β * γ : ℚ) : M) := by
    push_cast
    linear_combination (-(γ : M)) * hw
  have hA : (α : M) - γ * w ^ k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    exact hΔM hkey.symm
  -- `w ≠ 0`: otherwise `αx + β = 0`, so `α = 0` (derivative) and `β = 0`
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne', zero_mul] at hw
    have hd := congrArg (fun z : M ↦ z′) hw
    simp only [Derivation.map_zero, map_add, Derivation.leibniz, deriv_ratCast_M, hx,
      smul_eq_mul, mul_zero, add_zero, mul_one] at hd
    have hα : (α : M) = 0 := hd.symm
    have hβ : (β : M) = 0 := by rw [hα, zero_mul, zero_add] at hw; exact hw.symm
    apply hΔM
    push_cast
    rw [hα, hβ]
    ring
  refine ⟨hA, ?_, ?_, ?_⟩
  · rw [eq_div_iff hA]
    linear_combination (-1 : M) * hw
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ hΔM) (pow_ne_zero _ hw0)) (pow_ne_zero _ hA)
    exact_mod_cast hk.ne'
  · -- the derivative of `wᵏ (γx + δ) = αx + β`
    have hd := congrArg (fun z : M ↦ z′) hw
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, deriv_ratCast_M, hx,
      smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one] at hd
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hd ⊢
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero _ hA)]
    rw [← hkey]
    push_cast at hd ⊢
    linear_combination ((α : M) - γ * w ^ (j + 1)) * hd

universe u

set_option maxHeartbeats 3200000 in
-- the same field, the derivation rescaled
/-- **`uDecideMobG` is correct** for a decision function `D` correct in the shape of
`uDecideS_spec`. -/
theorem uDecideMobG_spec (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (a₀ e : UE) (ans : Bool) (h : uDecideMobG D k a₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideMobG at h
  rcases hco : mobCoef a₀ with _ | ⟨α, β, γ, δ⟩
  · rw [hco] at h; cases h
  rw [hco] at h
  dsimp only at h
  split_ifs at h with hchk
  obtain ⟨hΔ, hok⟩ := hchk
  simp only [mobOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hk, hroot⟩, ha₀⟩, hinj⟩ := hok
  set Xe := mobX α β γ δ k with hXe
  have hXm : ∃ u v, Xe = .mul u v := ⟨_, _, rfl⟩
  have hX0 : Xe.nodes = [] := mobX_nodes α β γ δ k
  -- the radicand
  unfold mobCoef at hco
  rcases hND : ratOf a₀ with _ | ND
  · rw [hND] at hco; cases hco
  rw [hND] at hco
  dsimp only at hco
  split_ifs at hco with hlen
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hco
    exact ⟨hco.1, hco.2.1, hco.2.2.1, hco.2.2.2⟩
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦
    Curves.MT.Front.P_ne_zero hC x hx q hq
  have hA0 : UE.val x ρ a₀ = P x ND.1 / P x ND.2 := ratOf_val x ρ hP a₀ ND hND
  have hD0 : P x ND.2 ≠ 0 := hP _ (ratOf_den a₀ ND hND)
  have hN : P x ND.1 = P x (trim ND.1) := by simp [P, toPoly_trim]
  have hDn : P x ND.2 = P x (trim ND.2) := by simp [P, toPoly_trim]
  rw [hN, P_len2 x _ hlen.1] at hA0
  rw [hDn, P_len2 x _ hlen.2] at hD0 hA0
  -- the value of the radical
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k a₀) := ⟨_, rfl⟩
  have hwk : w ^ k = UE.val x ρ a₀ := by rw [hwd]; exact hR.1 k a₀ hroot
  rw [hA0] at hwk
  have hw : w ^ k * ((((trim ND.2).getD 1 0 : ℚ) : E) * x + (((trim ND.2).getD 0 0 : ℚ) : E)) =
      (((trim ND.1).getD 1 0 : ℚ) : E) * x + (((trim ND.1).getD 0 0 : ℚ) : E) := by
    rw [hwk, show (((trim ND.2).getD 1 0 : ℚ) : E) * x + (((trim ND.2).getD 0 0 : ℚ) : E) =
      (((trim ND.2).getD 0 0 : ℚ) : E) + (((trim ND.2).getD 1 0 : ℚ) : E) * x by ring,
      div_mul_cancel₀ _ hD0]
    ring
  obtain ⟨hA, hxw, hc0, hcw⟩ := mob_alg k hk _ _ _ _ hΔ x w hx hw
  set α := (trim ND.1).getD 1 0
  set β := (trim ND.1).getD 0 0
  set γ := (trim ND.2).getD 1 0
  set δ := (trim ND.2).getD 0 0
  obtain ⟨c, hc⟩ : ∃ c : E,
      c = (k : E) * ((α * δ - β * γ : ℚ) : E) * w ^ (k - 1) / ((α : E) - γ * w ^ k) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hc] at hc0 hcw
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd]; exact hz)).resolve_left hc0)
  have hw1 : (rescale dE c).deriv w = 1 := by rw [hd]; exact hcw
  -- the values of the new nodes
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = mobRho k a₀ Xe e.nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ e.nodes, n ≠ .root k a₀ → ρ' (mobSig k a₀ Xe n) = ρ n := by
    rw [hρ']
    exact mobRho_spec k a₀ Xe _ ρ hinj
  have hXv : ∀ ρ'' : UE → E, UE.val w ρ'' Xe = x := fun ρ'' ↦ by
    rw [hxw, hXe]
    simp only [mobX, mobA, UE.val, val_pw]
    push_cast
    rw [div_eq_mul_inv]
    ring
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ e.nodes) →
      UE.val w ρ' (mobSig k a₀ Xe m) = UE.val x ρ m := fun m hm ↦
    mobSig_val k a₀ Xe x w ρ ρ' (hXv ρ') hwd.symm m fun n hn ↦ hρn n (hm n hn)
  have hve : UE.val w ρ' (mobSig k a₀ Xe e) = UE.val x ρ e := hvsub e fun s hs ↦ hs
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ e.nodes → ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  obtain ⟨e'', he''⟩ : ∃ e'' : UE, e'' = .mul (mobF α β γ δ k) (mobSig k a₀ Xe e) := ⟨_, rfl⟩
  rw [← he''] at h
  have hsh : e''.nodes = (mobSig k a₀ Xe e).nodes := by
    rw [he'']
    simp [UE.nodes, mobF_nodes]
  have hback : ∀ n' ∈ e''.nodes, ∃ n ∈ e.nodes, n ≠ .root k a₀ ∧ mobSig k a₀ Xe n = n' :=
    fun n' hn' ↦ by
      rw [hsh] at hn'
      exact mobSig_nodes hX0 e n' hn'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' e'' := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀', -⟩ := mobSig_root hXm hsn
      rw [← hsn, hρn _ hn hnr, ← ha₀', hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn)]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := mobSig_exp hXm hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn)
      rw [ha₀'] at hv
      rw [← hsn, hρn _ hn hnr, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := mobSig_log hXm hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn)
      rw [ha₀'] at hv
      rw [← hsn, hρn _ hn hnr, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := mobSig_atan hXm hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn)
      rw [ha₀'] at hv
      rw [← hsn, hρn _ hn hnr, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := mobSig_log hXm hsn
      obtain rfl := mobSig_cst hXm ha₀'
      rw [← hsn, hρn _ hn hnr]
      exact hRt q hn hq P hP
  have hG' : Gen Kc w ρ' e'' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set M := adjoin Kc (insert w (ρ' '' {t | t ∈ e''.nodes}))
    have hwM : w ∈ M := subset_adjoin Kc _ (Set.mem_insert _ _)
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · rw [hxw]
      have hq : ∀ q : ℚ, (q : E) ∈ M := fun q ↦ SubfieldClass.ratCast_mem M q
      exact div_mem (sub_mem (mul_mem (hq _) (pow_mem hwM k)) (hq _))
        (sub_mem (hq _) (mul_mem (hq _) (pow_mem hwM k)))
    · by_cases hnr : n = .root k a₀
      · rw [hnr, ← hwd]
        exact hwM
      · have hf := (mobSig_fwd (X := Xe) ha₀ e n hn).resolve_left hnr
        rw [← hρn n hn hnr]
        exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨_, by rw [hsh]; exact hf, rfl⟩)
  have key := @hD e'' ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' w ρ' hw1 hR' hG'
  have hval : UE.val w ρ' e'' = c * UE.val x ρ e := by
    rw [he'']
    simp only [UE.val, mobF, mobA, val_pw, hve, hc]
    push_cast
    ring
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

/-- **The decision with a radical of a Möbius transformation of `x` as the variable**: the
radicals of `e` in turn, then `chainU` (`uDecideX`, `uDecide0`, `hexpDecide`, `epDecide`,
`ldDecide`, `exDecide`) on the reading. -/
def uDecideMob (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun nd ↦
    match nd with
    | .root k a₀ => uDecideMobG (chainU search cert) k a₀ e
    | _ => none

/-- **`uDecideMob` is correct**, for every search and every certificate function. -/
theorem uDecideMob_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideMob search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideMob at h
  obtain ⟨nd, -, hnd⟩ := List.exists_of_findSome?_eq_some h
  cases nd with
  | root k a₀ =>
    exact uDecideMobG_spec _ (chainU_ok search cert) k a₀ e ans hnd hC hconst x ρ hx hR hG
  | _ => cases hnd

/-- A radical of a non-constant rational function. -/
def rootNC : UE → Bool
  | .root _ a =>
    match ratOf a with
    | some ND => decide (2 ≤ (trim ND.1).length) || decide (2 ≤ (trim ND.2).length)
    | none => true
  | _ => false

/-- **When to read in the radical first** (the tool's order, no part of the theorem): an
exponential, a logarithm or an arctangent, and one radical of a non-constant rational function,
of a Möbius transformation of `x` (other radicals of constants allowed). -/
def mobEarly (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  ns.any (fun n ↦ match n with
    | .exp _ | .log _ | .atan _ => true
    | _ => false) &&
  match ns.filter rootNC with
  | [.root _ a] =>
    match mobCoef a with
    | some (α, β, γ, δ) => decide (α * δ - β * γ ≠ 0)
    | none => false
  | _ => false

end Uni
