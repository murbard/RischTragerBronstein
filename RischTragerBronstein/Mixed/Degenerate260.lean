import RischTragerBronstein.Mixed.Unified

/-!
# Expressions without a model (a260)

`Uni.Realizes x ρ e` asks, for every node `log a` of `e`, that the value of `a` is not zero
(and for every node `atan a` that `1 + a²` is not zero). An expression with a node `log a`
whose argument is identically zero (`log 0`, `log(x − x)`, `0^x = exp(x log 0)`) therefore has
**no** realization, and every theorem of the form `Realizes x ρ e → …` (`uRun_spec`,
`uDecide0_spec`, …) says nothing about it. `val` reads `(.inv a)` as the inverse of the field,
with `0⁻¹ = 0`: an expression that divides by an identically zero expression has a value, but
not the one a reader means.

This file gives the test the command-line tool runs before any route, and its theorems:

* `Deg.zero a`: a sufficient test for "the value of `a` is zero in every field, for every
  assignment of the nodes": `a` is the zero polynomial in `x` and its atoms (the nodes and the
  inverses, taken as indeterminates; `pol`, a normal form computed with a size cap), or `a` is
  a rational function of `x` whose numerator is zero (`ratOf`).
  `zero_val : zero a = true → val x ρ a = 0`.
* `Deg.logZero e`: some node `log a` of `e` has `zero a`.
  `logZero_no_model : logZero e = true → ¬ Realizes x ρ e`.
* `Deg.atanBad e`: some node `atan a` of `e` has `zero (1 + a·a)`.
  `atanBad_no_model : atanBad e = true → ¬ Realizes x ρ e`.
* `Deg.invZero e`: some subterm `inv a` of `e` has `zero a`.
  `invZero_spec : invZero e = true → ∃ a, inv a ∈ subs e ∧ val x ρ a = 0`
  (so the value of `e` uses the convention `0⁻¹ = 0` at that subterm).

The tests are sufficient, not necessary (`log(exp(x) exp(−x) − 1)` passes them): the tool adds
a numerical refusal, which needs no theorem since a refusal claims nothing.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad

namespace Deg

/-- A monomial: the list of its atoms (expressions taken as indeterminates). -/
abbrev Mon := List UE

/-- A polynomial in the atoms: coefficients and monomials. -/
abbrev Pol := List (ℚ × Mon)

/-- Add the term `c · m`. -/
def ins (c : ℚ) (m : Mon) : Pol → Pol
  | [] => [(c, m)]
  | t :: r => if m.isPerm t.2 then (c + t.1, t.2) :: r else t :: ins c m r

/-- The sum. -/
def add (p q : Pol) : Pol := p.foldr (fun t acc ↦ ins t.1 t.2 acc) q

/-- The product by the term `c · m`. -/
def mulM (c : ℚ) (m : Mon) (q : Pol) : Pol :=
  q.foldr (fun t acc ↦ ins (c * t.1) (m ++ t.2) acc) []

/-- The product. -/
def mul (p q : Pol) : Pol := p.foldr (fun t acc ↦ add (mulM t.1 t.2 q) acc) []

/-- The opposite. -/
def neg (p : Pol) : Pol := p.map fun t ↦ (-t.1, t.2)

/-- All coefficients are zero. -/
def isZ (p : Pol) : Bool := p.all fun t ↦ decide (t.1 = 0)

/-- The size cap of the normal form (number of terms of a sum, of the pairs of a product). -/
def cap : ℕ := 256

/-- `some p` when `b`. -/
def capd (b : Bool) (p : Pol) : Option Pol := if b then some p else none

lemma capd_some {b : Bool} {p q : Pol} (h : capd b p = some q) : p = q := by
  unfold capd at h
  split at h
  · exact Option.some.inj h
  · cases h

/-- The expression as a polynomial in `x` and its atoms (nodes and inverses); `none` beyond the
size cap. -/
def pol : UE → Option Pol
  | .x => some [(1, [.x])]
  | .cst q => some [(q, [])]
  | .add a b => (pol a).bind fun p ↦ (pol b).bind fun q ↦
      capd (decide (p.length + q.length ≤ cap)) (add p q)
  | .mul a b => (pol a).bind fun p ↦ (pol b).bind fun q ↦
      capd (decide (p.length * q.length ≤ cap)) (mul p q)
  | .neg a => (pol a).bind fun p ↦ some (neg p)
  | .inv a => some [(1, [.inv a])]
  | .root n a => some [(1, [.root n a])]
  | .exp a => some [(1, [.exp a])]
  | .log a => some [(1, [.log a])]
  | .atan a => some [(1, [.atan a])]

/-- **The zero test**: the zero polynomial in `x` and the atoms, or a rational function of `x`
with numerator zero. -/
def zero (a : UE) : Bool :=
  (match pol a with
    | some p => isZ p
    | none => false) ||
  (match UE.ratOf a with
    | some p => isZero p.1
    | none => false)

/-- All subterms. -/
def subs : UE → List UE
  | .x => [.x]
  | .cst q => [.cst q]
  | .add a b => .add a b :: (subs a ++ subs b)
  | .mul a b => .mul a b :: (subs a ++ subs b)
  | .neg a => .neg a :: subs a
  | .inv a => .inv a :: subs a
  | .root n a => .root n a :: subs a
  | .exp a => .exp a :: subs a
  | .log a => .log a :: subs a
  | .atan a => .atan a :: subs a

/-- Some node `log a` has an argument that is zero by the test. -/
def logZero (e : UE) : Bool :=
  e.nodes.any fun s ↦ match s with
    | .log a => zero a
    | _ => false

/-- Some node `atan a` has `1 + a·a` zero by the test. -/
def atanBad (e : UE) : Bool :=
  e.nodes.any fun s ↦ match s with
    | .atan a => zero (.add (.cst 1) (.mul a a))
    | _ => false

/-- Some subterm `inv a` has `a` zero by the test. -/
def invZero (e : UE) : Bool :=
  (subs e).any fun s ↦ match s with
    | .inv a => zero a
    | _ => false

section Sem

variable {E : Type*} [Field E] (x : E) (ρ : UE → E)

/-- The value of a monomial. -/
noncomputable def evM (m : Mon) : E := (m.map (UE.val x ρ)).prod

/-- The value of a polynomial in the atoms. -/
noncomputable def ev (p : Pol) : E := (p.map fun t ↦ (t.1 : E) * evM x ρ t.2).sum

lemma evM_perm {m m' : Mon} (h : m.Perm m') : evM x ρ m = evM x ρ m' :=
  (h.map _).prod_eq

lemma evM_append (m m' : Mon) : evM x ρ (m ++ m') = evM x ρ m * evM x ρ m' := by
  simp [evM]

@[simp] lemma ev_nil : ev x ρ [] = 0 := by simp [ev]

lemma ev_cons (t : ℚ × Mon) (p : Pol) :
    ev x ρ (t :: p) = (t.1 : E) * evM x ρ t.2 + ev x ρ p := by
  simp [ev]

lemma ev_atom (a : UE) : ev x ρ [(1, [a])] = UE.val x ρ a := by
  simp [ev, evM]

variable [CharZero E]

lemma ev_ins (c : ℚ) (m : Mon) (p : Pol) :
    ev x ρ (ins c m p) = (c : E) * evM x ρ m + ev x ρ p := by
  induction p with
  | nil => simp [ins, ev_cons]
  | cons t r ih =>
    by_cases h : m.isPerm t.2 = true
    · have h1 : ins c m (t :: r) = (c + t.1, t.2) :: r := by simp [ins, h]
      have h2 : evM x ρ m = evM x ρ t.2 := evM_perm x ρ (List.isPerm_iff.mp h)
      rw [h1, ev_cons, ev_cons, h2]
      push_cast
      ring
    · have h1 : ins c m (t :: r) = t :: ins c m r := by simp [ins, h]
      rw [h1, ev_cons, ev_cons, ih]
      ring

lemma ev_add (p q : Pol) : ev x ρ (add p q) = ev x ρ p + ev x ρ q := by
  induction p with
  | nil => simp [add]
  | cons t r ih =>
    have h1 : add (t :: r) q = ins t.1 t.2 (add r q) := rfl
    rw [h1, ev_ins, ih, ev_cons]
    ring

lemma ev_mulM (c : ℚ) (m : Mon) (q : Pol) :
    ev x ρ (mulM c m q) = (c : E) * evM x ρ m * ev x ρ q := by
  induction q with
  | nil => simp [mulM]
  | cons t r ih =>
    have h1 : mulM c m (t :: r) = ins (c * t.1) (m ++ t.2) (mulM c m r) := rfl
    rw [h1, ev_ins, ih, ev_cons, evM_append]
    push_cast
    ring

lemma ev_mul (p q : Pol) : ev x ρ (mul p q) = ev x ρ p * ev x ρ q := by
  induction p with
  | nil => simp [mul]
  | cons t r ih =>
    have h1 : mul (t :: r) q = add (mulM t.1 t.2 q) (mul r q) := rfl
    rw [h1, ev_add, ev_mulM, ih, ev_cons]
    ring

omit [CharZero E] in
lemma ev_neg (p : Pol) : ev x ρ (neg p) = -ev x ρ p := by
  induction p with
  | nil => simp [neg]
  | cons t r ih =>
    have h1 : neg (t :: r) = (-t.1, t.2) :: neg r := rfl
    rw [h1, ev_cons, ih, ev_cons]
    push_cast
    ring

omit [CharZero E] in
lemma ev_isZ (p : Pol) (h : isZ p = true) : ev x ρ p = 0 := by
  induction p with
  | nil => simp
  | cons t r ih =>
    have h' : t.1 = 0 ∧ isZ r = true := by
      simpa [isZ] using h
    rw [ev_cons, h'.1, ih h'.2]
    simp

/-- **The normal form has the value of the expression**, in every field of characteristic
zero and for every assignment of the nodes. -/
lemma pol_val : ∀ (a : UE) (p : Pol), pol a = some p → UE.val x ρ a = ev x ρ p
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    rw [ev_atom]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [ev, evM, UE.val]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := capd_some h
    rw [UE.val, pol_val a p₁ h₁, pol_val b p₂ h₂, ev_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := capd_some h
    rw [UE.val, pol_val a p₁ h₁, pol_val b p₂ h₂, ev_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, pol_val a p₁ h₁, ev_neg]
  | .inv a, p, h => by
    obtain rfl := Option.some.inj h
    rw [ev_atom]
  | .root n a, p, h => by
    obtain rfl := Option.some.inj h
    rw [ev_atom]
  | .exp a, p, h => by
    obtain rfl := Option.some.inj h
    rw [ev_atom]
  | .log a, p, h => by
    obtain rfl := Option.some.inj h
    rw [ev_atom]
  | .atan a, p, h => by
    obtain rfl := Option.some.inj h
    rw [ev_atom]

/-- An expression whose normal form is zero has the value zero: no hypothesis on the field, on
`x` or on the nodes. -/
theorem pol_zero_val (a : UE) (p : Pol) (hp : pol a = some p) (hz : isZ p = true) :
    UE.val x ρ a = 0 := by
  rw [pol_val x ρ a p hp, ev_isZ x ρ p hz]

end Sem

section Diff

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The zero test is sound**: in a differential field `E ⊇ Kc` (constants `Kc`, `x′ = 1`), an
expression accepted by `zero` has the value `0`, whatever the values of its nodes. -/
theorem zero_val (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (ρ : UE → E) (a : UE)
    (h : zero a = true) : UE.val x ρ a = 0 := by
  unfold zero at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases hp : pol a with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      exact pol_zero_val x ρ a p hp h
  · cases hp : UE.ratOf a with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 :=
        fun q hq ↦ P_ne_zero hC x hx q hq
      have h0 : toPoly p.1 = 0 := (isZero_iff _).mp h
      rw [UE.ratOf_val x ρ hP a p hp]
      simp [P, h0]

/-- **A logarithm of zero has no model**: when some node `log a` of `e` has an argument that
is zero by the test, no assignment of the nodes realizes `e`; the theorems
`Realizes x ρ e → …` say nothing about `e`. -/
theorem logZero_no_model (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (ρ : UE → E) (e : UE)
    (h : logZero e = true) : ¬ UE.Realizes x ρ e := by
  intro hR
  obtain ⟨s, hs, hz⟩ := List.any_eq_true.mp h
  cases s with
  | log a => exact (hR.2.2.1 a hs).2 (zero_val hC x hx ρ a hz)
  | _ => cases hz

/-- **An arctangent of a square root of `−1` has no model.** -/
theorem atanBad_no_model (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (ρ : UE → E) (e : UE)
    (h : atanBad e = true) : ¬ UE.Realizes x ρ e := by
  intro hR
  obtain ⟨s, hs, hz⟩ := List.any_eq_true.mp h
  cases s with
  | atan a =>
    have h0 := zero_val hC x hx ρ _ hz
    refine (hR.2.2.2.1 a hs).2 ?_
    rw [← h0]
    simp [UE.val, pow_two]
  | _ => cases hz

/-- **A division by zero is read with `0⁻¹ = 0`**: when the test finds a subterm `inv a` with
`a` zero, the value of that `a` is `0` for every assignment, so the value of `e` is computed
with the convention `0⁻¹ = 0` of the field. -/
theorem invZero_spec (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (ρ : UE → E) (e : UE)
    (h : invZero e = true) :
    ∃ a, UE.inv a ∈ subs e ∧ UE.val x ρ a = 0 ∧ UE.val x ρ (.inv a) = 0 := by
  obtain ⟨s, hs, hz⟩ := List.any_eq_true.mp h
  cases s with
  | inv a =>
    have h0 := zero_val hC x hx ρ a hz
    exact ⟨a, hs, h0, by rw [UE.val, h0, inv_zero]⟩
  | _ => cases hz

end Diff

end Deg

end Uni
