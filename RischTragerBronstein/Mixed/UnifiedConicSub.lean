import RischTragerBronstein.Mixed.UnifiedMobRad
import RischTragerBronstein.Computable.RatRoots

/-!
# A square root of a quadratic polynomial with a rational root: the conic as a line

`y = √(c₂ x² + c₁ x + c₀)` with `c₂ ≠ 0` and two distinct roots `r`, `s` of the radicand, `r`
rational (`√(1 − x²)`, `√(4 − x²)`, `√(1 − (2x + 1)²)`, `√(x² − 1)`): with `u = y/(x − r)`,
`u² = c₂ (x − s)/(x − r)`, so

  `x = (c₂ s − r u²)/(c₂ − u²)`,  `y = c₂ (s − r) u/(c₂ − u²)`,

and the field `C(x, y, θ₁, …)` of an expression in `x`, `y` and other nodes (exponentials,
logarithms, arctangents — `asin x = atan(x/y)`, `acos x = atan(y/x)` — other radicals) is
`C(u, θ₁, …)`. With `u` as the variable (`cSig`: `x ↦ X(u)`, `y ↦ Y(u)`, the other nodes carried
along with the values of the original nodes; an injectivity check on the nodes makes this well
defined) and the derivation `c d/dx`, `c = dx/du = 2 c₂ (s − r) u/(c₂ − u²)²`, the integrand is
`c · e(X(u), Y(u))`: a tower over `ℚ(u)` without the radical. `exp(x) acos(x)` becomes an
expression in `exp(X(u))` and `atan(Y(u)/X(u))`, the shape `hexpPrim` (`hexpDecideR`).

* `uDecideConG_spec`: for **any** decision function `D` correct in the shape of
  `uDecideS_spec` (`UOK D`), `D (c · cSig e)` is the decision for `e`
  (`hasElementaryIntegral_rescale_iff`; the field is the same, the derivation rescaled);
* `uDecideCon`, `uDecideCon_spec`: the square roots of `e` in turn.

The rational root `r` is found by the library (`CPoly.ratRootsQ`) and checked.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-- **The reading in `u`**: `x ↦ X`, the node `root(a₀, 2) ↦ Y`, the other nodes carried
along. -/
def cSig (a₀ X Y : UE) : UE → UE
  | .x => X
  | .cst q => .cst q
  | .add a b => .add (cSig a₀ X Y a) (cSig a₀ X Y b)
  | .mul a b => .mul (cSig a₀ X Y a) (cSig a₀ X Y b)
  | .neg a => .neg (cSig a₀ X Y a)
  | .inv a => .inv (cSig a₀ X Y a)
  | .root j a => if UE.root j a = UE.root 2 a₀ then Y else .root j (cSig a₀ X Y a)
  | .exp a => .exp (cSig a₀ X Y a)
  | .log a => .log (cSig a₀ X Y a)
  | .atan a => .atan (cSig a₀ X Y a)

section Sig

variable {a₀ X Y : UE}

lemma cSig_root_ne {j : ℕ} {a : UE} (hj : UE.root j a ≠ UE.root 2 a₀) :
    cSig a₀ X Y (.root j a) = .root j (cSig a₀ X Y a) := by
  simp [cSig, hj]

lemma cSig_root_eq : cSig a₀ X Y (.root 2 a₀) = Y := by
  simp [cSig]

/-- The nodes of the image are images of nodes other than `root(a₀, 2)`. -/
lemma cSig_nodes (hX : X.nodes = []) (hY : Y.nodes = []) : ∀ (m : UE),
    ∀ n' ∈ (cSig a₀ X Y m).nodes, ∃ n ∈ m.nodes, n ≠ .root 2 a₀ ∧ cSig a₀ X Y n = n'
  | .x, n', hn => by simp [cSig, hX] at hn
  | .cst q, n', hn => by simp [cSig, UE.nodes] at hn
  | .add a b, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY b n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a b, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY b n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .neg a, n', hn => cSig_nodes hX hY a n' hn
  | .inv a, n', hn => cSig_nodes hX hY a n' hn
  | .root j a, n', hn => by
    by_cases hj : UE.root j a = UE.root 2 a₀
    · rw [hj, cSig_root_eq, hY] at hn
      cases hn
    · rw [cSig_root_ne hj] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY a n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), hj, cSig_root_ne hj⟩
  | .exp a, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp, rfl⟩
  | .log a, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp, rfl⟩
  | .atan a, n', hn => by
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := cSig_nodes hX hY a n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp, rfl⟩

/-- The nodes other than `root(a₀, 2)` have images among the nodes of the image (`a₀` without
nodes). -/
lemma cSig_fwd (ha₀ : a₀.nodes = []) : ∀ (m : UE),
    ∀ n ∈ m.nodes, n = .root 2 a₀ ∨ cSig a₀ X Y n ∈ (cSig a₀ X Y m).nodes
  | .x, n, hn => by cases hn
  | .cst q, n, hn => by cases hn
  | .add a b, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (cSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · exact (cSig_fwd ha₀ b n hn).imp id fun h ↦ List.mem_append_right _ h
  | .mul a b, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (cSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · exact (cSig_fwd ha₀ b n hn).imp id fun h ↦ List.mem_append_right _ h
  | .neg a, n, hn => cSig_fwd ha₀ a n hn
  | .inv a, n, hn => cSig_fwd ha₀ a n hn
  | .root j a, n, hn => by
    by_cases hj : UE.root j a = UE.root 2 a₀
    · obtain ⟨rfl, rfl⟩ := UE.root.inj hj
      left
      simpa [UE.nodes, ha₀] using hn
    · rw [cSig_root_ne hj]
      rcases List.mem_append.mp hn with hn | hn
      · exact (cSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
      · rw [List.mem_singleton.mp hn, cSig_root_ne hj]
        exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp a, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (cSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · rw [List.mem_singleton.mp hn]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log a, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (cSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · rw [List.mem_singleton.mp hn]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan a, n, hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact (cSig_fwd ha₀ a n hn).imp id fun h ↦ List.mem_append_left _ h
    · rw [List.mem_singleton.mp hn]
      exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-! The shape of a preimage (`X` and `Y` products). -/

lemma cSig_root (hXm : ∃ u v, X = .mul u v) (hYm : ∃ u v, Y = .mul u v) {j : ℕ} {m a' : UE}
    (h : cSig a₀ X Y m = .root j a') :
    ∃ a, m = .root j a ∧ cSig a₀ X Y a = a' ∧ UE.root j a ≠ UE.root 2 a₀ := by
  obtain ⟨u, v, rfl⟩ := hXm
  obtain ⟨u', v', rfl⟩ := hYm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root 2 a₀
    · rw [hi, cSig_root_eq] at h; cases h
    · rw [cSig_root_ne hi] at h
      obtain ⟨rfl, rfl⟩ := UE.root.inj h
      exact ⟨a, rfl, rfl, hi⟩
  | _ => simp [cSig] at h

lemma cSig_exp (hXm : ∃ u v, X = .mul u v) (hYm : ∃ u v, Y = .mul u v) {m a' : UE}
    (h : cSig a₀ X Y m = .exp a') : ∃ a, m = .exp a ∧ cSig a₀ X Y a = a' := by
  obtain ⟨u, v, rfl⟩ := hXm
  obtain ⟨u', v', rfl⟩ := hYm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root 2 a₀
    · rw [hi, cSig_root_eq] at h; cases h
    · rw [cSig_root_ne hi] at h; cases h
  | exp a =>
    simp only [cSig, UE.exp.injEq] at h
    exact ⟨a, rfl, h⟩
  | _ => simp [cSig] at h

lemma cSig_log (hXm : ∃ u v, X = .mul u v) (hYm : ∃ u v, Y = .mul u v) {m a' : UE}
    (h : cSig a₀ X Y m = .log a') : ∃ a, m = .log a ∧ cSig a₀ X Y a = a' := by
  obtain ⟨u, v, rfl⟩ := hXm
  obtain ⟨u', v', rfl⟩ := hYm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root 2 a₀
    · rw [hi, cSig_root_eq] at h; cases h
    · rw [cSig_root_ne hi] at h; cases h
  | log a =>
    simp only [cSig, UE.log.injEq] at h
    exact ⟨a, rfl, h⟩
  | _ => simp [cSig] at h

lemma cSig_atan (hXm : ∃ u v, X = .mul u v) (hYm : ∃ u v, Y = .mul u v) {m a' : UE}
    (h : cSig a₀ X Y m = .atan a') : ∃ a, m = .atan a ∧ cSig a₀ X Y a = a' := by
  obtain ⟨u, v, rfl⟩ := hXm
  obtain ⟨u', v', rfl⟩ := hYm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root 2 a₀
    · rw [hi, cSig_root_eq] at h; cases h
    · rw [cSig_root_ne hi] at h; cases h
  | atan a =>
    simp only [cSig, UE.atan.injEq] at h
    exact ⟨a, rfl, h⟩
  | _ => simp [cSig] at h

lemma cSig_cst (hXm : ∃ u v, X = .mul u v) (hYm : ∃ u v, Y = .mul u v) {m : UE} {q : ℚ}
    (h : cSig a₀ X Y m = .cst q) : m = .cst q := by
  obtain ⟨u, v, rfl⟩ := hXm
  obtain ⟨u', v', rfl⟩ := hYm
  cases m with
  | root i a =>
    by_cases hi : UE.root i a = UE.root 2 a₀
    · rw [hi, cSig_root_eq] at h; cases h
    · rw [cSig_root_ne hi] at h; cases h
  | cst r =>
    simp only [cSig, UE.cst.injEq] at h
    rw [h]
  | _ => simp [cSig] at h

end Sig

section Val

variable {E : Type*} [Field E] (a₀ X Y : UE) (x w : E) (ρ ρ' : UE → E)

/-- **The value of the reading**: with `X(w) = x` and `Y(w)` the value of the radical. -/
lemma cSig_val (hX : UE.val w ρ' X = x) (hY : UE.val w ρ' Y = ρ (.root 2 a₀)) :
    ∀ (m : UE), (∀ n ∈ m.nodes, n ≠ .root 2 a₀ → ρ' (cSig a₀ X Y n) = ρ n) →
      UE.val w ρ' (cSig a₀ X Y m) = UE.val x ρ m
  | .x, _ => hX
  | .cst q, _ => rfl
  | .add a b, hn => by
    simp only [cSig, UE.val,
      cSig_val hX hY a fun n h1 ↦ hn n (List.mem_append_left _ h1),
      cSig_val hX hY b fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, hn => by
    simp only [cSig, UE.val,
      cSig_val hX hY a fun n h1 ↦ hn n (List.mem_append_left _ h1),
      cSig_val hX hY b fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, hn => by simp only [cSig, UE.val, cSig_val hX hY a hn]
  | .inv a, hn => by simp only [cSig, UE.val, cSig_val hX hY a hn]
  | .root j a, hn => by
    by_cases hj : UE.root j a = UE.root 2 a₀
    · rw [hj, cSig_root_eq]
      exact hY
    · rw [cSig_root_ne hj]
      have := hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hj
      rw [cSig_root_ne hj] at this
      exact this
  | .exp a, hn => hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp)
  | .log a, hn => hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp)
  | .atan a, hn => hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp)

end Val

/-- The values of the new nodes: those of their (unique) preimage among the nodes `ns`. -/
noncomputable def cRho {E : Type*} [Field E] (a₀ X Y : UE) (ns : List UE) (ρ : UE → E)
    (n' : UE) : E :=
  match ns.find? (fun n ↦ decide (n ≠ .root 2 a₀ ∧ cSig a₀ X Y n = n')) with
  | some n => ρ n
  | none => 0

lemma cRho_spec {E : Type*} [Field E] (a₀ X Y : UE) (ns : List UE) (ρ : UE → E)
    (hinj : ∀ n ∈ ns, ∀ m ∈ ns, n ≠ .root 2 a₀ → m ≠ .root 2 a₀ →
      cSig a₀ X Y n = cSig a₀ X Y m → n = m) :
    ∀ n ∈ ns, n ≠ .root 2 a₀ → cRho a₀ X Y ns ρ (cSig a₀ X Y n) = ρ n := by
  intro n hn hnr
  unfold cRho
  have hfind : (ns.find? fun m ↦
      decide (m ≠ .root 2 a₀ ∧ cSig a₀ X Y m = cSig a₀ X Y n)).isSome := by
    rw [List.find?_isSome]
    exact ⟨n, hn, by simp [hnr]⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
  rw [hm]
  have hmm := List.mem_of_find?_eq_some hm
  have hsm := List.find?_some hm
  simp only [decide_eq_true_eq] at hsm
  rw [hinj m hmm n hn hsm.1 hnr hsm.2]

/-! ### The conic -/

/-- `c₂ − u²`. -/
def conA (c₂ : ℚ) : UE := .add (.cst c₂) (.neg (.mul .x .x))

/-- `X = (c₂ s − r u²)/(c₂ − u²)`: the old variable in the new one. -/
def conXr (c₂ r s : ℚ) : UE :=
  .mul (.add (.cst (c₂ * s)) (.mul (.cst (-r)) (.mul .x .x))) (.inv (conA c₂))

/-- `Y = c₂ (s − r) u/(c₂ − u²)`: the radical in the new variable. -/
def conYr (c₂ r s : ℚ) : UE := .mul (.mul (.cst (c₂ * (s - r))) .x) (.inv (conA c₂))

/-- `dX/du = 2 c₂ (s − r) u/(c₂ − u²)²`. -/
def conFr (c₂ r s : ℚ) : UE :=
  .mul (.mul (.cst (2 * c₂ * (s - r))) .x) (.inv (.mul (conA c₂) (conA c₂)))

lemma conXr_nodes (c₂ r s : ℚ) : (conXr c₂ r s).nodes = [] := by
  simp [conXr, conA, UE.nodes]

lemma conYr_nodes (c₂ r s : ℚ) : (conYr c₂ r s).nodes = [] := by
  simp [conYr, conA, UE.nodes]

lemma conFr_nodes (c₂ r s : ℚ) : (conFr c₂ r s).nodes = [] := by
  simp [conFr, conA, UE.nodes]

/-- The checks: the radical is a node, its radicand has no node, the reading is injective on
the other nodes. -/
def conOK (a₀ X Y : UE) (ns : List UE) : Bool :=
  decide (UE.root 2 a₀ ∈ ns) && decide (a₀.nodes = []) &&
    ns.all fun n ↦ ns.all fun m ↦
      decide (n ≠ .root 2 a₀ → m ≠ .root 2 a₀ → cSig a₀ X Y n = cSig a₀ X Y m → n = m)

/-- The reading for the root `r`, when it passes the checks. -/
def conTry (D : UE → Option Bool) (a₀ e : UE) (c₀ c₁ c₂ r : ℚ) : Option Bool :=
  let s := -c₁ / c₂ - r
  if c₂ * r * r + c₁ * r + c₀ = 0 ∧ s ≠ r ∧
      conOK a₀ (conXr c₂ r s) (conYr c₂ r s) e.nodes = true then
    D (.mul (conFr c₂ r s) (cSig a₀ (conXr c₂ r s) (conYr c₂ r s) e))
  else none

/-- A rational expression with a constant denominator as a polynomial (`1 − (x/2)²`). -/
def radPoly? (a₀ : UE) : Option (CPoly ℚ) :=
  match ratOf a₀ with
  | some ND =>
    match trim ND.2 with
    | [d] => if d ≠ 0 then some (trim (CPoly.smul d⁻¹ ND.1)) else none
    | _ => none
  | none => none

lemma radPoly?_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
    (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0) (a₀ : UE) (p : CPoly ℚ)
    (h : radPoly? a₀ = some p) : UE.val x ρ a₀ = P x p := by
  unfold radPoly? at h
  split at h
  · rename_i ND hND
    split at h
    · rename_i d hd
      split_ifs at h with hd0
      obtain rfl := Option.some.inj h
      rw [ratOf_val x ρ hP a₀ ND hND]
      have h1 : P x ND.2 = P x (CPoly.trim ND.2) := by unfold P; rw [toPoly_trim]
      have h2 : P x (CPoly.trim (CPoly.smul d⁻¹ ND.1)) = P x (CPoly.smul d⁻¹ ND.1) := by
        unfold P; rw [toPoly_trim]
      rw [h1, hd, h2, P_smul, P_cst]
      have hdE : (d : E) ≠ 0 := by exact_mod_cast hd0
      push_cast
      field_simp
    · cases h
  · cases h

/-- **The decision with `u = √a₀/(x − r)` as the variable**, `a₀ = c₂ x² + c₁ x + c₀`, `c₂ ≠ 0`,
`r` a rational root (found by `ratRootsQ`), by a decision function `D`. -/
def uDecideConG (D : UE → Option Bool) (a₀ e : UE) : Option Bool :=
  match radPoly? a₀ with
  | some [c₀, c₁, c₂] =>
    if c₂ ≠ 0 then (ratRootsQ [c₀, c₁, c₂]).findSome? fun r ↦ conTry D a₀ e c₀ c₁ c₂ r
    else none
  | _ => none

/-! ### Correctness -/

private lemma deriv_ratCast_C {M : Type*} [Field M] [CharZero M] [Differential M] (q : ℚ) :
    ((q : M))′ = 0 := by
  have hd : ((q.den : ℤ) : M) ≠ 0 := by exact_mod_cast q.den_nz
  have e : (q : M) * ((q.den : ℤ) : M) = ((q.num : ℤ) : M) := by
    rw [← Rat.cast_intCast, ← Rat.cast_intCast, ← Rat.cast_mul]
    exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun z : M ↦ z′) e
  simp only [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left hd

private lemma sub_ne_of_deriv {M : Type*} [Field M] [CharZero M] [Differential M] (x : M)
    (hx : x′ = 1) (r : ℚ) : x - (r : M) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun z : M ↦ z′) h0
  simp only [map_sub, hx, deriv_ratCast_C, sub_zero, Derivation.map_zero] at h1
  exact one_ne_zero h1

lemma con_alg {M : Type*} [Field M] [CharZero M] [Differential M] (c₂ r s : ℚ) (hc₂ : c₂ ≠ 0)
    (hrs : s ≠ r) (x y : M) (hx : x′ = 1)
    (hy : y ^ 2 = (c₂ : M) * (x - r) * (x - s)) :
    (∀ ρ' : UE → M, UE.val (y / (x - r)) ρ' (conXr c₂ r s) = x) ∧
      (∀ ρ' : UE → M, UE.val (y / (x - r)) ρ' (conYr c₂ r s) = y) ∧
      (∀ ρ' : UE → M, UE.val (y / (x - r)) ρ' (conFr c₂ r s) ≠ 0) ∧
      (∀ ρ' : UE → M, UE.val (y / (x - r)) ρ' (conFr c₂ r s) * (y / (x - r))′ = 1) := by
  have hD := sub_ne_of_deriv x hx r
  have hS := sub_ne_of_deriv x hx s
  have hc₂M : (c₂ : M) ≠ 0 := by exact_mod_cast hc₂
  have hsrM : (s : M) - r ≠ 0 := by
    rw [← Rat.cast_sub]; exact_mod_cast sub_ne_zero.mpr hrs
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    have : (c₂ : M) * (x - r) * (x - s) ≠ 0 := mul_ne_zero (mul_ne_zero hc₂M hD) hS
    exact this (by rw [← hy]; ring)
  have hA : (c₂ : M) + -(y / (x - r) * (y / (x - r))) = (c₂ : M) * (s - r) / (x - r) := by
    rw [eq_div_iff hD]
    field_simp
    linear_combination -hy
  have hA0 : (c₂ : M) + -(y / (x - r) * (y / (x - r))) ≠ 0 := by
    rw [hA]; exact div_ne_zero (mul_ne_zero hc₂M hsrM) hD
  have hy' : y′ = (c₂ : M) * (2 * x - r - s) / (2 * y) := by
    have h1 := congrArg (fun z : M ↦ z′) hy
    simp only [Derivation.leibniz_pow, Derivation.leibniz, map_sub, hx, deriv_ratCast_C,
      smul_eq_mul, nsmul_eq_mul, sub_zero, mul_zero, add_zero, zero_add, mul_one] at h1
    rw [eq_div_iff (mul_ne_zero two_ne_zero hy0)]
    push_cast at h1
    linear_combination h1
  have hw' : (y / (x - r))′ = (y′ * (x - r) - y) / ((x - r) * (x - r)) := by
    rw [Derivation.leibniz_div, map_sub, hx, deriv_ratCast_C, sub_zero]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨fun ρ' ↦ ?_, fun ρ' ↦ ?_, fun ρ' ↦ ?_, fun ρ' ↦ ?_⟩
  · simp only [conXr, conA, UE.val]
    rw [← div_eq_mul_inv, div_eq_iff hA0]
    push_cast
    field_simp
    linear_combination (x - r) * hy
  · simp only [conYr, conA, UE.val]
    rw [← div_eq_mul_inv, div_eq_iff hA0]
    push_cast
    field_simp
    linear_combination hy
  · simp only [conFr, conA, UE.val]
    refine mul_ne_zero (mul_ne_zero ?_ (div_ne_zero hy0 hD)) (inv_ne_zero (mul_ne_zero hA0 hA0))
    exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero hc₂) (sub_ne_zero.mpr hrs)
  · simp only [conFr, conA, UE.val]
    have key : 2 * (c₂ : M) * (s - r) * (y / (x - r)) * (y / (x - r))′ =
        ((c₂ : M) + -(y / (x - r) * (y / (x - r)))) * ((c₂ : M) + -(y / (x - r) * (y / (x - r)))) := by
      rw [hw', hy']
      field_simp
      linear_combination ((c₂ : M) * r * s - c₂ * r * x - c₂ * s * x + c₂ * x ^ 2 - y ^ 2) * hy
    set w := y / (x - r) with hw
    set A := (c₂ : M) + -(w * w) with hAd
    rw [show ((2 * c₂ * (s - r) : ℚ) : M) * w * (A * A)⁻¹ * w′ =
        (2 * (c₂ : M) * (s - r) * w * w′) / (A * A) by push_cast; ring, key,
      div_self (mul_ne_zero hA0 hA0)]

/-- The value of an expression without nodes lies in every intermediate field containing the
variable. -/
lemma val_mem_nil {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] (w : E) (ρ' : UE → E)
    (M : IntermediateField Kc E) (hw : w ∈ M) : ∀ m : UE, m.nodes = [] → UE.val w ρ' m ∈ M
  | .x, _ => hw
  | .cst q, _ => SubfieldClass.ratCast_mem M q
  | .add a b, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    exact add_mem (val_mem_nil w ρ' M hw a h.1) (val_mem_nil w ρ' M hw b h.2)
  | .mul a b, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    exact mul_mem (val_mem_nil w ρ' M hw a h.1) (val_mem_nil w ρ' M hw b h.2)
  | .neg a, h => neg_mem (val_mem_nil w ρ' M hw a h)
  | .inv a, h => inv_mem (val_mem_nil w ρ' M hw a h)
  | .root _ _, h => by simp [UE.nodes] at h
  | .exp _, h => by simp [UE.nodes] at h
  | .log _, h => by simp [UE.nodes] at h
  | .atan _, h => by simp [UE.nodes] at h

/-- The value of an expression without nodes does not depend on the values of the nodes. -/
lemma val_nil_indep {E : Type*} [Field E] (w : E) (ρ₁ ρ₂ : UE → E) :
    ∀ m : UE, m.nodes = [] → UE.val w ρ₁ m = UE.val w ρ₂ m
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [UE.val, val_nil_indep w ρ₁ ρ₂ a h.1, val_nil_indep w ρ₁ ρ₂ b h.2]
  | .mul a b, h => by
    simp only [UE.nodes, List.append_eq_nil_iff] at h
    simp only [UE.val, val_nil_indep w ρ₁ ρ₂ a h.1, val_nil_indep w ρ₁ ρ₂ b h.2]
  | .neg a, h => by simp only [UE.val, val_nil_indep w ρ₁ ρ₂ a h]
  | .inv a, h => by simp only [UE.val, val_nil_indep w ρ₁ ρ₂ a h]
  | .root _ _, h => by simp [UE.nodes] at h
  | .exp _, h => by simp [UE.nodes] at h
  | .log _, h => by simp [UE.nodes] at h
  | .atan _, h => by simp [UE.nodes] at h

set_option maxHeartbeats 3200000 in
-- the same field, the derivation rescaled
/-- **`uDecideConG` is correct** for a decision function `D` correct in the shape of
`uDecideS_spec`. -/
theorem uDecideConG_spec (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (a₀ e : UE) (ans : Bool) (h : uDecideConG D a₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideConG at h
  split at h
  swap
  · cases h
  rename_i c₀ c₁ c₂ heq
  split_ifs at h with hc₂
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  unfold conTry at hr
  dsimp only at hr
  split_ifs at hr with hchk
  obtain ⟨hroot, hsr, hok⟩ := hchk
  set s := -c₁ / c₂ - r with hs
  set Xe := conXr c₂ r s with hXe
  set Ye := conYr c₂ r s with hYe
  have hXm : ∃ u v, Xe = .mul u v := ⟨_, _, rfl⟩
  have hYm : ∃ u v, Ye = .mul u v := ⟨_, _, rfl⟩
  have hX0 : Xe.nodes = [] := conXr_nodes c₂ r s
  have hY0 : Ye.nodes = [] := conYr_nodes c₂ r s
  simp only [conOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hroot', ha₀⟩, hinj⟩ := hok
  -- the radicand
  obtain ⟨y, hyd⟩ : ∃ y : E, y = ρ (.root 2 a₀) := ⟨_, rfl⟩
  have hcc : c₂ * (c₁ / c₂) = c₁ := mul_div_cancel₀ _ hc₂
  have hc1q : c₁ = -c₂ * (r + s) := by
    rw [hs]; linear_combination -hcc
  have hc0q : c₀ = c₂ * r * s := by
    rw [hs]; linear_combination hroot + r * hcc
  have hy : y ^ 2 = (c₂ : E) * (x - r) * (x - s) := by
    have h1 := hR.1 2 a₀ hroot'
    rw [radPoly?_val x ρ (fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq) a₀ _ heq] at h1
    rw [hyd, h1]
    simp only [P, CPoly.toPoly, hc1q, hc0q]
    simp
    push_cast
    ring
  obtain ⟨hXv, hYv, hc0, hcw⟩ := con_alg c₂ r s hc₂ hsr x y hx hy
  set w := y / (x - r) with hw
  -- the values of the new nodes
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = cRho a₀ Xe Ye e.nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ e.nodes, n ≠ .root 2 a₀ → ρ' (cSig a₀ Xe Ye n) = ρ n := by
    rw [hρ']
    exact cRho_spec a₀ Xe Ye _ ρ hinj
  obtain ⟨c, hc⟩ : ∃ c : E, c = UE.val w ρ' (conFr c₂ r s) := ⟨_, rfl⟩
  have hc0' : c ≠ 0 := by rw [hc]; exact hc0 ρ'
  have hcw' : c * w′ = 1 := by rw [hc]; exact hcw ρ'
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp (by rw [← hd]; exact hz)).resolve_left hc0')
  have hw1 : (rescale dE c).deriv w = 1 := by rw [hd]; exact hcw'
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ e.nodes) →
      UE.val w ρ' (cSig a₀ Xe Ye m) = UE.val x ρ m := fun m hm ↦
    cSig_val a₀ Xe Ye x w ρ ρ' (hXv ρ') (by rw [hYv ρ', hyd]) m fun n hn ↦ hρn n (hm n hn)
  have hve : UE.val w ρ' (cSig a₀ Xe Ye e) = UE.val x ρ e := hvsub e fun s hs ↦ hs
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ e.nodes → ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  obtain ⟨e'', he''⟩ : ∃ e'' : UE, e'' = .mul (conFr c₂ r s) (cSig a₀ Xe Ye e) := ⟨_, rfl⟩
  rw [← he''] at hr
  have hsh : e''.nodes = (cSig a₀ Xe Ye e).nodes := by
    rw [he'']
    simp [UE.nodes, conFr_nodes]
  have hback : ∀ n' ∈ e''.nodes, ∃ n ∈ e.nodes, n ≠ .root 2 a₀ ∧ cSig a₀ Xe Ye n = n' :=
    fun n' hn' ↦ by
      rw [hsh] at hn'
      exact cSig_nodes hX0 hY0 e n' hn'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' e'' := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀', -⟩ := cSig_root hXm hYm hsn
      rw [← hsn, hρn _ hn hnr, ← ha₀', hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn)]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := cSig_exp hXm hYm hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn)
      rw [ha₀'] at hv
      rw [← hsn, hρn _ hn hnr, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := cSig_log hXm hYm hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn)
      rw [ha₀'] at hv
      rw [← hsn, hρn _ hn hnr, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := cSig_atan hXm hYm hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn)
      rw [ha₀'] at hv
      rw [← hsn, hρn _ hn hnr, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀'⟩ := cSig_log hXm hYm hsn
      obtain rfl := cSig_cst hXm hYm ha₀'
      rw [← hsn, hρn _ hn hnr]
      exact hRt q hn hq P hP
  have hG' : Gen Kc w ρ' e'' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    set M := adjoin Kc (insert w (ρ' '' {t | t ∈ e''.nodes}))
    have hwM : w ∈ M := subset_adjoin Kc _ (Set.mem_insert _ _)
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · rw [← hXv ρ']
      exact val_mem_nil w ρ' M hwM Xe hX0
    · by_cases hnr : n = .root 2 a₀
      · rw [hnr, ← hyd, ← hYv ρ']
        exact val_mem_nil w ρ' M hwM Ye hY0
      · have hf := (cSig_fwd (X := Xe) (Y := Ye) ha₀ e n hn).resolve_left hnr
        rw [← hρn n hn hnr]
        exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨_, by rw [hsh]; exact hf, rfl⟩)
  have key := @hD e'' ans hr Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' w ρ' hw1 hR' hG'
  have hval : UE.val w ρ' e'' = c * UE.val x ρ e := by
    rw [he'', UE.val, hve, hc]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0'

/-- **The decision with a square root of a quadratic polynomial with a rational root as the
variable**: the square roots of `e` in turn, `D` on the reading. -/
def uDecideCon (D : UE → Option Bool) (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun nd ↦
    match nd with
    | .root 2 a₀ => uDecideConG D a₀ e
    | _ => none

/-- **`uDecideCon` is correct.** -/
theorem uDecideCon_spec (D : UE → Option Bool) (hD : UOK D) (e : UE) (ans : Bool)
    (h : uDecideCon D e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideCon at h
  obtain ⟨nd, -, hnd⟩ := List.exists_of_findSome?_eq_some h
  split at hnd
  next a₀ => exact uDecideConG_spec D hD a₀ e ans hnd hC hconst x ρ hx hR hG
  next => cases hnd

/-- `uDecideCon` is correct in the shape `UOK`. -/
lemma uDecideCon_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideCon D) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideCon_spec D hD e ans h hC hc x ρ hx hR hG

end Uni
