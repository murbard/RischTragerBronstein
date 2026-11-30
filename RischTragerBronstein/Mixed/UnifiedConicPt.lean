import RischTragerBronstein.Mixed.UnifiedConicTrig

/-!
# A square root of a quadratic polynomial with a rational point: the conic as a line

`y = √q(x)`, `q = c₂ x² + c₁ x + c₀`, `c₂ ≠ 0`, `c₁² − 4 c₂ c₀ ≠ 0`. The conic `y² = q(x)` is
rational over `ℚ` as soon as it has a rational point, and the lines through the point give the
parametrisation:

* **the point at infinity**, `c₂ = s²` a square (`√(x² + 1)`, `√(x² + x + 4)`, Euler's first
  substitution): `w = y + s x`, `x = (w² − c₀)/(2 s w + c₁)`, `y = (s w² + c₁ w + s c₀)/(2 s w + c₁)`,
  `dx/dw = 2 y/(2 s w + c₁)`;
* **a finite point** `(x₀, y₀)`, `y₀² = q(x₀)` (`√(1 − x²)` at `(0, 1)`, `√(3 x² + 1)`, a rational
  root `y₀ = 0`): `w = (y − y₀)/(x − x₀)`, `d = q′(x₀)`, `x = x₀ + (2 y₀ w − d)/(c₂ − w²)`,
  `y = (y₀ w² − d w + y₀ c₂)/(c₂ − w²)`, `dx/dw = 2 y/(c₂ − w²)`.

With `w` as the variable (`cSig` of `UnifiedConicSub`: `x ↦ X(w)`, `y ↦ Y(w)`, the other nodes
carried along with the values of the original nodes) and the derivation `c d/dx`, `c = dx/dw`,
the integrand is `c · e(X(w), Y(w))`, a tower over `ℚ(w)` without the radical:
`x log(x + √(x² + 1))` becomes `(w² − 1)(w² + 1) log(w)/(8 w³)` up to the reading, decided over
the line in milliseconds where the integrator over the conic computes a logarithmic part in
number fields for minutes.

* `cSigRun_spec`: the reading is correct for **any** `X`, `Y`, `F` without nodes and any `w`
  with `X(w) = x`, `Y(w) = y`, `F(w) w′ = 1` (the core of `uDecideConG_spec`, abstracted);
* `uDecideConPG_spec`: for any decision function `D` correct in the shape of `uDecideS_spec`
  (`UOK D`), the two parametrisations, the point found by the library (`conPts`) and checked;
* `uDecideConP`, `uDecideConP_ok`: the square roots of `e` in turn;
* `uDecideMobConP`, `uDecideMobConP_ok`: first a radical of a Möbius transformation of `x` as the
  variable (`uDecideMobG`), then `uDecideConP` (`log(√x + √(x + 1))`: `w = √x`, then
  `√(w² + 1)` read on its conic).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad

/-- `a₂ w² + a₁ w + a₀`. -/
def qW (a₂ a₁ a₀ : ℚ) : UE := .add (.add (.mul (.cst a₂) (.mul .x .x)) (.mul (.cst a₁) .x)) (.cst a₀)

lemma qW_nodes (a₂ a₁ a₀ : ℚ) : (qW a₂ a₁ a₀).nodes = [] := by
  simp [qW, UE.nodes]

lemma qW_val {M : Type*} [Field M] (w : M) (ρ' : UE → M) (a₂ a₁ a₀ : ℚ) :
    UE.val w ρ' (qW a₂ a₁ a₀) = (a₂ : M) * w ^ 2 + (a₁ : M) * w + (a₀ : M) := by
  simp only [qW, UE.val]
  ring

/-! ### The point at infinity -/

/-- `2 s w + c₁`. -/
def infL (s c₁ : ℚ) : UE := .add (.mul (.cst (2 * s)) .x) (.cst c₁)

/-- `X = (w² − c₀)/(2 s w + c₁)`. -/
def infX (s c₁ c₀ : ℚ) : UE := .mul (qW 1 0 (-c₀)) (.inv (infL s c₁))

/-- `Y = (s w² + c₁ w + s c₀)/(2 s w + c₁)`. -/
def infY (s c₁ c₀ : ℚ) : UE := .mul (qW s c₁ (s * c₀)) (.inv (infL s c₁))

/-- `dX/dw = 2 (s w² + c₁ w + s c₀)/(2 s w + c₁)²`. -/
def infF (s c₁ c₀ : ℚ) : UE :=
  .mul (qW (2 * s) (2 * c₁) (2 * (s * c₀))) (.inv (.mul (infL s c₁) (infL s c₁)))

lemma infL_nodes (s c₁ : ℚ) : (infL s c₁).nodes = [] := by simp [infL, UE.nodes]

lemma infX_nodes (s c₁ c₀ : ℚ) : (infX s c₁ c₀).nodes = [] := by
  simp [infX, UE.nodes, qW_nodes, infL_nodes]

lemma infY_nodes (s c₁ c₀ : ℚ) : (infY s c₁ c₀).nodes = [] := by
  simp [infY, UE.nodes, qW_nodes, infL_nodes]

lemma infF_nodes (s c₁ c₀ : ℚ) : (infF s c₁ c₀).nodes = [] := by
  simp [infF, UE.nodes, qW_nodes, infL_nodes]

/-! ### A finite point -/

/-- `c₂ − w²`. -/
def ptA (c₂ : ℚ) : UE := qW (-1) 0 c₂

/-- `X = (−x₀ w² + 2 y₀ w + x₀ c₂ − d)/(c₂ − w²)`. -/
def ptX (c₂ d x₀ y₀ : ℚ) : UE := .mul (qW (-x₀) (2 * y₀) (x₀ * c₂ - d)) (.inv (ptA c₂))

/-- `Y = (y₀ w² − d w + y₀ c₂)/(c₂ − w²)`. -/
def ptY (c₂ d y₀ : ℚ) : UE := .mul (qW y₀ (-d) (y₀ * c₂)) (.inv (ptA c₂))

/-- `dX/dw = 2 (y₀ w² − d w + y₀ c₂)/(c₂ − w²)²`. -/
def ptF (c₂ d y₀ : ℚ) : UE :=
  .mul (qW (2 * y₀) (2 * -d) (2 * (y₀ * c₂))) (.inv (.mul (ptA c₂) (ptA c₂)))

lemma ptX_nodes (c₂ d x₀ y₀ : ℚ) : (ptX c₂ d x₀ y₀).nodes = [] := by
  simp [ptX, ptA, UE.nodes, qW_nodes]

lemma ptY_nodes (c₂ d y₀ : ℚ) : (ptY c₂ d y₀).nodes = [] := by
  simp [ptY, ptA, UE.nodes, qW_nodes]

lemma ptF_nodes (c₂ d y₀ : ℚ) : (ptF c₂ d y₀).nodes = [] := by
  simp [ptF, ptA, UE.nodes, qW_nodes]

/-! ### The decision -/

/-- The reading with `X`, `Y`, `F`, when the checks pass. -/
def conPTry (D : UE → Option Bool) (a₀ e X Y F : UE) : Option Bool :=
  if conOK a₀ X Y e.nodes = true then D (.mul F (cSig a₀ X Y e)) else none

/-- The candidate points `(x₀, y₀)` of `y² = q(x)` (the library's own list, each checked by the
decision): the rational roots, then small abscissas with a rational square root of `q(x₀)`. -/
def conPts (q : CPoly ℚ) : List (ℚ × ℚ) :=
  let xs : List ℚ := ratRootsQ q ++
    [0, 1, -1, 2, -2, 3, -3, 1/2, -1/2, 4, -4, 5, -5, 1/3, -1/3, 6, -6, 3/2, -3/2, 7, -7, 8, -8,
      10, -10]
  xs.filterMap fun x₀ ↦ (qSqrt? (P0 q x₀)).map fun y₀ ↦ (x₀, y₀)
where
  /-- The value of a polynomial at a rational. -/
  P0 (q : CPoly ℚ) (t : ℚ) : ℚ := q.foldr (fun c acc ↦ c + t * acc) 0

/-- The point at infinity, `c₂ = s²`. -/
def conInf (D : UE → Option Bool) (a₀ e : UE) (c₀ c₁ c₂ : ℚ) : Option Bool :=
  match qSqrt? c₂ with
  | some s =>
    if s * s = c₂ ∧ s ≠ 0 then conPTry D a₀ e (infX s c₁ c₀) (infY s c₁ c₀) (infF s c₁ c₀)
    else none
  | none => none

/-- The finite points of `conPts`, each checked. -/
def conFin (D : UE → Option Bool) (a₀ e : UE) (c₀ c₁ c₂ : ℚ) : Option Bool :=
  (conPts [c₀, c₁, c₂]).findSome? fun pt ↦
    if pt.2 * pt.2 = c₂ * pt.1 * pt.1 + c₁ * pt.1 + c₀ then
      conPTry D a₀ e (ptX c₂ (2 * c₂ * pt.1 + c₁) pt.1 pt.2)
        (ptY c₂ (2 * c₂ * pt.1 + c₁) pt.2) (ptF c₂ (2 * c₂ * pt.1 + c₁) pt.2)
    else none

/-- **The decision with a line through a rational point of the conic as the variable**,
`a₀ = c₂ x² + c₁ x + c₀` with `c₂ ≠ 0` and a nonzero discriminant, by a decision function `D`:
the point at infinity when `c₂` is a square, then the points of `conPts`. -/
def uDecideConPG (D : UE → Option Bool) (a₀ e : UE) : Option Bool :=
  match radPoly? a₀ with
  | some [c₀, c₁, c₂] =>
    if c₂ ≠ 0 ∧ c₁ * c₁ - 4 * c₂ * c₀ ≠ 0 then
      (conInf D a₀ e c₀ c₁ c₂).orElse fun _ ↦ conFin D a₀ e c₀ c₁ c₂
    else none
  | _ => none

/-- **The decision with a line of a conic as the variable**: the square roots of `e` in turn,
`D` on the reading. -/
def uDecideConP (D : UE → Option Bool) (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun nd ↦
    match nd with
    | .root 2 a₀ => uDecideConPG D a₀ e
    | _ => none

/-- **A radical of a Möbius transformation as the variable, then a conic**: the radicals of `e`
in turn (`uDecideMobG`), `uDecideConP D` on the reading. -/
def uDecideMobConP (D : UE → Option Bool) (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun nd ↦
    match nd with
    | .root k a₀ => uDecideMobG (uDecideConP D) k a₀ e
    | _ => none

/-! ### Correctness -/

private lemma deriv_ratCast_P {M : Type*} [Field M] [CharZero M] [Differential M] (q : ℚ) :
    ((q : M))′ = 0 := by
  have hd : ((q.den : ℤ) : M) ≠ 0 := by exact_mod_cast q.den_nz
  have e : (q : M) * ((q.den : ℤ) : M) = ((q.num : ℤ) : M) := by
    rw [← Rat.cast_intCast, ← Rat.cast_intCast, ← Rat.cast_mul]
    exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun z : M ↦ z′) e
  simp only [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left hd

private lemma sub_ne_of_deriv_P {M : Type*} [Field M] [CharZero M] [Differential M] (x : M)
    (hx : x′ = 1) (r : ℚ) : x - (r : M) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun z : M ↦ z′) h0
  simp only [map_sub, hx, deriv_ratCast_P, sub_zero, Derivation.map_zero] at h1
  exact one_ne_zero h1

/-- `2 y y′ = 2 c₂ x + c₁` and `y ≠ 0` on `y² = c₂ x² + c₁ x + c₀`, `c₂ ≠ 0`. -/
lemma quad_deriv {M : Type*} [Field M] [CharZero M] [Differential M] (c₂ c₁ c₀ : ℚ)
    (hc₂ : c₂ ≠ 0) (x y : M) (hx : x′ = 1)
    (hy : y ^ 2 = (c₂ : M) * x ^ 2 + (c₁ : M) * x + (c₀ : M)) :
    2 * y * y′ = 2 * (c₂ : M) * x + (c₁ : M) ∧ y ≠ 0 := by
  have h1 := congrArg (fun z : M ↦ z′) hy
  simp only [Derivation.leibniz_pow, Derivation.leibniz, map_add, hx, deriv_ratCast_P,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h1
  have hyy : 2 * y * y′ = 2 * (c₂ : M) * x + (c₁ : M) := by
    push_cast at h1
    linear_combination h1
  refine ⟨hyy, fun h0 ↦ ?_⟩
  have h2 : ((2 * c₂ : ℚ) : M) * x + (c₁ : M) = 0 := by
    push_cast
    linear_combination -hyy + 2 * y′ * h0
  have h3 := congrArg (fun z : M ↦ z′) h2
  simp only [map_add, Derivation.leibniz, hx, deriv_ratCast_P, smul_eq_mul, mul_one, mul_zero,
    add_zero, Derivation.map_zero] at h3
  have : (2 * c₂ : ℚ) = 0 := by exact_mod_cast h3
  exact hc₂ (by linarith)

/-- The algebra of the point at infinity. -/
lemma inf_alg {M : Type*} [Field M] [CharZero M] [Differential M] (s c₁ c₀ : ℚ) (hs : s ≠ 0)
    (hd : c₁ * c₁ - 4 * (s * s) * c₀ ≠ 0) (x y : M) (hx : x′ = 1)
    (hy : y ^ 2 = ((s * s : ℚ) : M) * x ^ 2 + (c₁ : M) * x + (c₀ : M)) :
    (∀ ρ' : UE → M, UE.val (y + (s : M) * x) ρ' (infX s c₁ c₀) = x) ∧
      (∀ ρ' : UE → M, UE.val (y + (s : M) * x) ρ' (infY s c₁ c₀) = y) ∧
      (∀ ρ' : UE → M, UE.val (y + (s : M) * x) ρ' (infF s c₁ c₀) ≠ 0) ∧
      (∀ ρ' : UE → M, UE.val (y + (s : M) * x) ρ' (infF s c₁ c₀) * (y + (s : M) * x)′ = 1) := by
  have hss : s * s ≠ 0 := mul_ne_zero hs hs
  obtain ⟨hyy, hy0⟩ := quad_deriv (s * s) c₁ c₀ hss x y hx hy
  push_cast at hyy hy
  set w := y + (s : M) * x with hw
  have hLv : ∀ ρ' : UE → M, UE.val w ρ' (infL s c₁) = 2 * (s : M) * w + c₁ := fun ρ' ↦ by
    simp only [infL, UE.val]; push_cast; ring
  have hL0 : 2 * (s : M) * w + c₁ ≠ 0 := by
    intro h0
    have : ((c₁ * c₁ - 4 * (s * s) * c₀ : ℚ) : M) = 0 := by
      push_cast
      rw [hw] at h0
      linear_combination (2 * (s : M) ^ 2 * x + c₁ - 2 * s * y) * h0 + 4 * (s : M) ^ 2 * hy
    exact hd (by exact_mod_cast this)
  have hYn : (s : M) * w ^ 2 + c₁ * w + s * c₀ = y * (2 * s * w + c₁) := by
    rw [hw]; linear_combination (-(s : M)) * hy
  have hw' : w′ = y′ + s := by
    rw [hw, map_add, Derivation.leibniz, hx, deriv_ratCast_P]; simp
  have key : 2 * y * w′ = 2 * (s : M) * w + c₁ := by
    rw [hw', hw]; linear_combination hyy
  have hFv : ∀ ρ' : UE → M, UE.val w ρ' (infF s c₁ c₀) = 2 * y / (2 * s * w + c₁) := fun ρ' ↦ by
    simp only [infF, UE.val, qW_val, hLv]
    push_cast
    rw [div_eq_mul_inv, show (2 * (s : M)) * w ^ 2 + 2 * c₁ * w + 2 * (s * c₀) =
      2 * (y * (2 * s * w + c₁)) by linear_combination 2 * hYn]
    field_simp
  refine ⟨fun ρ' ↦ ?_, fun ρ' ↦ ?_, fun ρ' ↦ ?_, fun ρ' ↦ ?_⟩
  · simp only [infX, UE.val, qW_val, hLv]
    rw [← div_eq_mul_inv, div_eq_iff hL0]
    push_cast
    rw [hw]
    linear_combination hy
  · simp only [infY, UE.val, qW_val, hLv]
    rw [← div_eq_mul_inv, div_eq_iff hL0]
    push_cast
    linear_combination hYn
  · rw [hFv]
    exact div_ne_zero (mul_ne_zero two_ne_zero hy0) hL0
  · rw [hFv, div_mul_eq_mul_div, key, div_self hL0]

/-- The algebra of a finite point. -/
lemma pt_alg {M : Type*} [Field M] [CharZero M] [Differential M] (c₂ c₁ c₀ x₀ y₀ : ℚ)
    (hc₂ : c₂ ≠ 0) (hd : c₁ * c₁ - 4 * c₂ * c₀ ≠ 0)
    (hpt : y₀ * y₀ = c₂ * x₀ * x₀ + c₁ * x₀ + c₀) (x y : M) (hx : x′ = 1)
    (hy : y ^ 2 = (c₂ : M) * x ^ 2 + (c₁ : M) * x + (c₀ : M)) :
    (∀ ρ' : UE → M, UE.val ((y - y₀) / (x - x₀)) ρ' (ptX c₂ (2 * c₂ * x₀ + c₁) x₀ y₀) = x) ∧
      (∀ ρ' : UE → M, UE.val ((y - y₀) / (x - x₀)) ρ' (ptY c₂ (2 * c₂ * x₀ + c₁) y₀) = y) ∧
      (∀ ρ' : UE → M, UE.val ((y - y₀) / (x - x₀)) ρ' (ptF c₂ (2 * c₂ * x₀ + c₁) y₀) ≠ 0) ∧
      (∀ ρ' : UE → M, UE.val ((y - y₀) / (x - x₀)) ρ' (ptF c₂ (2 * c₂ * x₀ + c₁) y₀) *
        ((y - y₀) / (x - x₀))′ = 1) := by
  obtain ⟨hyy, hy0⟩ := quad_deriv c₂ c₁ c₀ hc₂ x y hx hy
  have hu := sub_ne_of_deriv_P x hx x₀
  have hptM : (y₀ : M) ^ 2 = (c₂ : M) * x₀ ^ 2 + c₁ * x₀ + c₀ := by
    have : ((y₀ * y₀ : ℚ) : M) = ((c₂ * x₀ * x₀ + c₁ * x₀ + c₀ : ℚ) : M) := by rw [hpt]
    push_cast at this
    linear_combination this
  set w := (y - y₀) / (x - x₀) with hw
  have hwu : w * (x - x₀) = y - y₀ := by rw [hw]; field_simp
  have hAv : ∀ ρ' : UE → M, UE.val w ρ' (ptA c₂) = (c₂ : M) - w ^ 2 := fun ρ' ↦ by
    simp only [ptA, qW_val]; push_cast; ring
  have hA0 : (c₂ : M) - w ^ 2 ≠ 0 := by
    intro hA
    have h1 : (2 * y₀ * w - (2 * c₂ * x₀ + c₁)) * (x - x₀) = 0 := by
      linear_combination (w * (x - x₀) + y + y₀) * hwu + hy - hptM + (x - x₀) ^ 2 * hA
    have hB : 2 * (y₀ : M) * w - (2 * c₂ * x₀ + c₁) = 0 := (mul_eq_zero.mp h1).resolve_right hu
    have : ((c₁ * c₁ - 4 * c₂ * c₀ : ℚ) : M) = 0 := by
      push_cast
      linear_combination (-4 * (y₀ : M) ^ 2) * hA +
        (-(4 * (y₀ : M) * w) + (2 * y₀ * w - (2 * c₂ * x₀ + c₁))) * hB + 4 * (c₂ : M) * hptM
    exact hd (by exact_mod_cast this)
  have hYn : (y₀ : M) * w ^ 2 + (-(2 * c₂ * x₀ + c₁)) * w + y₀ * c₂ = y * (c₂ - w ^ 2) := by
    apply mul_left_cancel₀ hu
    linear_combination (w * (w * (x - x₀) + y + y₀) - (x - x₀) * (w ^ 2 - c₂)) * hwu + w * hy -
      w * hptM
  have hw' : w′ * (x - x₀) ^ 2 = y′ * (x - x₀) - (y - y₀) := by
    rw [hw, Derivation.leibniz_div]
    simp only [map_sub, hx, deriv_ratCast_P, sub_zero, smul_eq_mul, mul_one]
    field_simp
  have key : 2 * y * w′ = (c₂ : M) - w ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    linear_combination 2 * y * hw' + (x - x₀) * hyy + (w * (x - x₀) + y - y₀) * hwu - hy + hptM
  have hFv : ∀ ρ' : UE → M, UE.val w ρ' (ptF c₂ (2 * c₂ * x₀ + c₁) y₀) =
      2 * y / ((c₂ : M) - w ^ 2) := fun ρ' ↦ by
    simp only [ptF, UE.val, qW_val, hAv]
    push_cast
    rw [div_eq_mul_inv, show (2 * (y₀ : M)) * w ^ 2 + 2 * -(2 * c₂ * x₀ + c₁) * w +
      2 * (y₀ * c₂) = 2 * (y * (c₂ - w ^ 2)) by linear_combination 2 * hYn]
    field_simp
  refine ⟨fun ρ' ↦ ?_, fun ρ' ↦ ?_, fun ρ' ↦ ?_, fun ρ' ↦ ?_⟩
  · simp only [ptX, UE.val, qW_val, hAv]
    rw [← div_eq_mul_inv, div_eq_iff hA0]
    push_cast
    apply mul_left_cancel₀ hu
    linear_combination (w * (x - x₀) + y + y₀) * hwu + hy - hptM
  · simp only [ptY, UE.val, qW_val, hAv]
    rw [← div_eq_mul_inv, div_eq_iff hA0]
    push_cast
    linear_combination hYn
  · rw [hFv]
    exact div_ne_zero (mul_ne_zero two_ne_zero hy0) hA0
  · rw [hFv, div_mul_eq_mul_div, key, div_self hA0]

set_option maxHeartbeats 3200000 in
-- the same field, the derivation rescaled
/-- **The reading in a new variable `w`** (the core of `uDecideConG_spec`): for `X`, `Y`, `F`
without nodes and `w` with `X(w) = x`, `Y(w) = √a₀`, `F(w) ≠ 0`, `F(w) w′ = 1`, a decision of
`F · cSig e` by a decision function correct in the shape of `uDecideS_spec` is a decision of
`e`. -/
theorem cSigRun_spec (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (a₀ X Y F e : UE) (ans : Bool) (hr : D (.mul F (cSig a₀ X Y e)) = some ans)
    (hXm : ∃ u v, X = .mul u v) (hYm : ∃ u v, Y = .mul u v)
    (hX0 : X.nodes = []) (hY0 : Y.nodes = []) (hF0 : F.nodes = [])
    (hok : conOK a₀ X Y e.nodes = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) (w : E)
    (hXv : ∀ ρ' : UE → E, UE.val w ρ' X = x)
    (hYv : ∀ ρ' : UE → E, UE.val w ρ' Y = ρ (.root 2 a₀))
    (hc0 : ∀ ρ' : UE → E, UE.val w ρ' F ≠ 0)
    (hcw : ∀ ρ' : UE → E, UE.val w ρ' F * w′ = 1) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  simp only [conOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨_, ha₀⟩, hinj⟩ := hok
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = cRho a₀ X Y e.nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ e.nodes, n ≠ .root 2 a₀ → ρ' (cSig a₀ X Y n) = ρ n := by
    rw [hρ']
    exact cRho_spec a₀ X Y _ ρ hinj
  obtain ⟨c, hc⟩ : ∃ c : E, c = UE.val w ρ' F := ⟨_, rfl⟩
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
      UE.val w ρ' (cSig a₀ X Y m) = UE.val x ρ m := fun m hm ↦
    cSig_val a₀ X Y x w ρ ρ' (hXv ρ') (hYv ρ') m fun n hn ↦ hρn n (hm n hn)
  have hve : UE.val w ρ' (cSig a₀ X Y e) = UE.val x ρ e := hvsub e fun s hs ↦ hs
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ e.nodes → ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  obtain ⟨e'', he''⟩ : ∃ e'' : UE, e'' = .mul F (cSig a₀ X Y e) := ⟨_, rfl⟩
  rw [← he''] at hr
  have hsh : e''.nodes = (cSig a₀ X Y e).nodes := by
    rw [he'']
    simp [UE.nodes, hF0]
  have hback : ∀ n' ∈ e''.nodes, ∃ n ∈ e.nodes, n ≠ .root 2 a₀ ∧ cSig a₀ X Y n = n' :=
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
      exact val_mem_nil w ρ' M hwM X hX0
    · by_cases hnr : n = .root 2 a₀
      · rw [hnr, ← hYv ρ']
        exact val_mem_nil w ρ' M hwM Y hY0
      · have hf := (cSig_fwd (X := X) (Y := Y) ha₀ e n hn).resolve_left hnr
        rw [← hρn n hn hnr]
        exact subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨_, by rw [hsh]; exact hf, rfl⟩)
  have key := @hD e'' ans hr Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' w ρ' hw1 hR' hG'
  have hval : UE.val w ρ' e'' = c * UE.val x ρ e := by
    rw [he'', UE.val, hve, hc]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0'

set_option maxHeartbeats 1600000 in
-- the two parametrisations
/-- **`uDecideConPG` is correct** for a decision function `D` correct in the shape of
`uDecideS_spec`. -/
theorem uDecideConPG_spec (D : UE → Option Bool) (hD : UOK D)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (a₀ e : UE) (ans : Bool) (h : uDecideConPG D a₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideConPG at h
  split at h
  swap
  · cases h
  rename_i c₀ c₁ c₂ heq
  split_ifs at h with hcd
  obtain ⟨hc₂, hdisc⟩ := hcd
  -- the radicand, when the reading applies
  have hy : ∀ hroot : UE.root 2 a₀ ∈ e.nodes, ρ (.root 2 a₀) ^ 2 =
      (c₂ : E) * x ^ 2 + (c₁ : E) * x + (c₀ : E) := fun hroot ↦ by
    have h1 := hR.1 2 a₀ hroot
    rw [radPoly?_val x ρ (fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq) a₀ _ heq] at h1
    rw [h1]
    simp only [P, CPoly.toPoly]
    simp
    ring
  have hroot_of : ∀ X Y : UE, conOK a₀ X Y e.nodes = true → UE.root 2 a₀ ∈ e.nodes :=
    fun X Y hok ↦ by
      simp only [conOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1
  rcases hi : conInf D a₀ e c₀ c₁ c₂ with _ | b
  · rw [hi, Option.orElse_none] at h
    unfold conFin at h
    obtain ⟨pt, -, hpt⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hpt with hpq
    unfold conPTry at hpt
    split_ifs at hpt with hok
    have hroot := hroot_of _ _ hok
    obtain ⟨hXv, hYv, hc0, hcw⟩ := pt_alg c₂ c₁ c₀ pt.1 pt.2 hc₂ hdisc hpq x
      (ρ (.root 2 a₀)) hx (hy hroot)
    exact cSigRun_spec D hD a₀ _ _ _ e ans hpt ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (ptX_nodes _ _ _ _)
      (ptY_nodes _ _ _) (ptF_nodes _ _ _) hok hC hconst x ρ hR hG _ hXv hYv hc0 hcw
  · rw [hi, Option.orElse_some] at h
    obtain rfl := Option.some.inj h
    unfold conInf at hi
    split at hi
    · rename_i s _
      split_ifs at hi with hs
      obtain ⟨hss, hs0⟩ := hs
      unfold conPTry at hi
      split_ifs at hi with hok
      have hroot := hroot_of _ _ hok
      have hy' : ρ (.root 2 a₀) ^ 2 = ((s * s : ℚ) : E) * x ^ 2 + (c₁ : E) * x + (c₀ : E) := by
        rw [hss]; exact hy hroot
      have hd' : c₁ * c₁ - 4 * (s * s) * c₀ ≠ 0 := by rw [hss]; exact hdisc
      obtain ⟨hXv, hYv, hc0, hcw⟩ := inf_alg s c₁ c₀ hs0 hd' x (ρ (.root 2 a₀)) hx hy'
      exact cSigRun_spec D hD a₀ _ _ _ e b hi ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (infX_nodes _ _ _)
        (infY_nodes _ _ _) (infF_nodes _ _ _) hok hC hconst x ρ hR hG _ hXv hYv hc0 hcw
    · cases hi

/-- **`uDecideConP` is correct.** -/
lemma uDecideConP_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideConP D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideConP at h
  obtain ⟨nd, -, hnd⟩ := List.exists_of_findSome?_eq_some h
  split at hnd
  next a₀ => exact uDecideConPG_spec D hD a₀ e ans hnd hC hconst x ρ hx hR hG
  next => cases hnd

/-- **`uDecideMobConP` is correct.** -/
lemma uDecideMobConP_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideMobConP D) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideMobConP at h
  obtain ⟨nd, -, hnd⟩ := List.exists_of_findSome?_eq_some h
  split at hnd
  next k a₀ =>
    exact uDecideMobG_spec _ (uDecideConP_ok D hD) k a₀ e ans hnd hC hconst x ρ hx hR hG
  next => cases hnd

/-! ### The tool's deciders -/

/-- **A conic read on a line**, then `chainK` (`hexpDecideR`, `hexpKDecide`, `conDecide`,
`chainU`). -/
def conPDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideConP (chainK search cert) e

/-- **A Möbius radical as the variable, then a conic on a line**, then `chainK`. -/
def mobConPDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  uDecideMobConP (chainK search cert) e

/-- **`conPDecide` is correct**, for every search and every certificate function. -/
theorem conPDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : conPDecide search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideConP_ok _ (chainK_ok search cert) e ans h Kc E hC hconst x ρ hx hR hG

/-- **`mobConPDecide` is correct**, for every search and every certificate function. -/
theorem mobConPDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : mobConPDecide search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideMobConP_ok _ (chainK_ok search cert) e ans h Kc E hC hconst x ρ hx hR hG

/-- A square root of a quadratic polynomial with a nonzero discriminant. -/
def conRoot : UE → Bool
  | .root 2 a =>
    match radPoly? a with
    | some [c₀, c₁, c₂] => decide (c₂ ≠ 0) && decide (c₁ * c₁ - 4 * c₂ * c₀ ≠ 0)
    | _ => false
  | _ => false

/-- A square root of a linear polynomial. -/
def linRoot : UE → Bool
  | .root 2 a =>
    match radPoly? a with
    | some [_, c₁] => decide (c₁ ≠ 0)
    | _ => false
  | _ => false

/-- A logarithm among the nodes, every other node a radical, an exponential or a logarithm (no
arctangent: `exp(asin(x)²)/√(1 − x²)` is left to the arcsine routes). -/
def hasLogOnly (ns : List UE) : Bool :=
  ns.any (fun n ↦ match n with
    | .log _ => true
    | _ => false) &&
  ns.all fun n ↦ match n with
    | .atan _ => false
    | _ => true

/-- **When to read the conic on a line first** (the tool's order, no part of the theorem): a
logarithm, no arctangent, and one radical of a non-constant rational function, a square root of
a quadratic polynomial (other radicals of constants allowed). -/
def conPEarly (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  hasLogOnly ns &&
  match ns.filter rootNC with
  | [r] => conRoot r
  | _ => false

/-- **When to read a Möbius radical, then a conic, first** (the tool's order): a logarithm, no
arctangent, and two radicals of non-constant rational functions, square roots of linear
polynomials (`log(√x + √(x + 1))`). -/
def mobConEarly (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  hasLogOnly ns &&
  match ns.filter rootNC with
  | [r₁, r₂] => linRoot r₁ && linRoot r₂
  | _ => false

end Uni
