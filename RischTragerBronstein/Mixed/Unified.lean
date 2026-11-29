import RischTragerBronstein.Mixed.KumBiquad
import RischTragerBronstein.Mixed.KumRatRad
import RischTragerBronstein.Mixed.KumSearch
import RischTragerBronstein.Rational.IntegrableIn
import RischTragerBronstein.Mixed.FrontNatural
import RischTragerBronstein.Mixed.NatCurve
import RischTragerBronstein.Mixed.KumGen
import RischTragerBronstein.Mixed.KumRatSplit
import RischTragerBronstein.Mixed.MultiQuad
import RischTragerBronstein.Mixed.FrontRootAuto
import RischTragerBronstein.Mixed.KumPowRad
import RischTragerBronstein.Mixed.FrontRootAutoX
import RischTragerBronstein.Mixed.FrontRootAutoP
import RischTragerBronstein.Mixed.FrontSqrtSumP
import RischTragerBronstein.Mixed.KRIrr
import RischTragerBronstein.Mixed.KYField

/-!
# One statement for the decisions on expressions

`UE` is the type of expressions in `x`: rational numbers, field operations, `n`-th roots, `exp`
and `log`. Its semantics is the natural one: in a differential field `E` with an element `x`,
`x′ = 1`, a function `ρ` gives a value to each node (a subterm `root n a`, `exp a`, `log a`),

* `ρ (root n a) ^ n = ⟦a⟧`,
* `(ρ (exp a))′ = ⟦a⟧′ ρ (exp a)`, `ρ (exp a) ≠ 0`,
* `(ρ (log a))′ = ⟦a⟧′/⟦a⟧`, `⟦a⟧ ≠ 0`

(`UE.Realizes`), and `E` is generated over its constants by `x` and the values of the nodes of the
expression (`UE.Gen`).

`uRun c e` runs the certificate `c` on the expression `e` itself: the translation to the trees
of the decision procedures is a part of the function, and is proved. **`uRun_spec`**: an answer
of `uRun c e` is the decision for `⟦e⟧`, in every such field. **`uRun_total`**: for the
certificates `line`, `rat`, `radT`, `biquadT` (which need no search: their lists of certificates
only change the running time), `uRun c e` answers on the decidable class `c.cls e`.

**`uDecide e`** is a function of the expression alone: `uAuto` reads the total certificate from
the nodes of `e` (no search). `uDecide_spec`: its answer is the decision; `uDecide_total`: it
answers on the decidable class `uClass e`.

The classes of this file: towers of exponentials and logarithms over `ℚ(x)` (`UCert.line`, the
total integrator `integrateTF`: `line_none`, `line_some`) and over one root of a squarefree
polynomial (`UCert.radTower`, the total integrator `integrateKum`), rational functions
(`UCert.rat`), one root of a squarefree polynomial
(`UCert.rad`, `KumCert.sound_raw`), one root of a rational function (`UCert.ratRad`,
`ratRad_spec`), a root of a linear polynomial and a root of a polynomial in `x` and that root
(`UCert.linRad`, `linRad_spec`), two square roots (`UCert.biquad`, `biquad_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad

/-- Expressions in `x`. -/
inductive UE : Type
  | x : UE
  | cst (q : ℚ) : UE
  | add (a b : UE) : UE
  | mul (a b : UE) : UE
  | neg (a : UE) : UE
  | inv (a : UE) : UE
  | root (n : ℕ) (a : UE) : UE
  | exp (a : UE) : UE
  | log (a : UE) : UE
  | atan (a : UE) : UE
  deriving DecidableEq, Repr, Inhabited

namespace UE

/-- The nodes: the subterms `root n a`, `exp a`, `log a`. -/
def nodes : UE → List UE
  | .x => []
  | .cst _ => []
  | .add a b => a.nodes ++ b.nodes
  | .mul a b => a.nodes ++ b.nodes
  | .neg a => a.nodes
  | .inv a => a.nodes
  | .root n a => a.nodes ++ [.root n a]
  | .exp a => a.nodes ++ [.exp a]
  | .log a => a.nodes ++ [.log a]
  | .atan a => a.nodes ++ [.atan a]

/-- The nodes of `e` are those of the list `L`. -/
def nodesIn (e : UE) (L : List UE) : Bool :=
  e.nodes.all (fun s ↦ decide (s ∈ L)) && L.all (fun s ↦ decide (s ∈ e.nodes))

lemma nodesIn_iff {e : UE} {L : List UE} (h : nodesIn e L = true) :
    (∀ s ∈ e.nodes, s ∈ L) ∧ ∀ s ∈ L, s ∈ e.nodes := by
  simpa [nodesIn, List.all_eq_true] using h

/-- A polynomial expression. -/
def polyOf : UE → Option (CPoly ℚ)
  | .x => some [0, 1]
  | .cst q => some [q]
  | .add a b => (polyOf a).bind fun p ↦ (polyOf b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyOf a).bind fun p ↦ (polyOf b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyOf a).bind fun p ↦ some (CPoly.neg p)
  | .inv _ => none
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- A rational expression, as a numerator and a nonzero denominator. -/
def ratOf : UE → Option (CPoly ℚ × CPoly ℚ)
  | .x => some ([0, 1], [1])
  | .cst q => some ([q], [1])
  | .add a b => (ratOf a).bind fun p ↦ (ratOf b).bind fun q ↦
      some (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .mul a b => (ratOf a).bind fun p ↦ (ratOf b).bind fun q ↦
      some (CPoly.mul p.1 q.1, CPoly.mul p.2 q.2)
  | .neg a => (ratOf a).bind fun p ↦ some (CPoly.neg p.1, p.2)
  | .inv a => (ratOf a).bind fun p ↦ some (if isZero p.1 then ([], [1]) else (p.2, p.1))
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The expression in `x` and `y`, `y` being the node `r`. -/
def toEE (r : UE) : UE → Option EE
  | .x => some EE.x
  | .cst q => some (EE.cst q)
  | .add a b => (toEE r a).bind fun a' ↦ (toEE r b).bind fun b' ↦ some (EE.add a' b')
  | .mul a b => (toEE r a).bind fun a' ↦ (toEE r b).bind fun b' ↦ some (EE.mul a' b')
  | .neg a => (toEE r a).bind fun a' ↦ some (EE.neg a')
  | .inv a => (toEE r a).bind fun a' ↦ some (EE.inv a')
  | .root n a => if UE.root n a = r then some EE.y else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The expression over the atoms `0 ↦ x`, `1 ↦ r₁`, `2 ↦ r₂`. -/
def toME (r₁ r₂ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toME r₁ r₂ a).bind fun a' ↦ (toME r₁ r₂ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toME r₁ r₂ a).bind fun a' ↦ (toME r₁ r₂ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toME r₁ r₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toME r₁ r₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a =>
    if UE.root n a = r₁ then some (ME.atom 1)
    else if UE.root n a = r₂ then some (ME.atom 2) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

section Sem

variable {E : Type*} [Field E]

/-- **The value of an expression**, from `x` and the values of its nodes. -/
noncomputable def val (x : E) (ρ : UE → E) : UE → E
  | .x => x
  | .cst q => (q : E)
  | .add a b => val x ρ a + val x ρ b
  | .mul a b => val x ρ a * val x ρ b
  | .neg a => -val x ρ a
  | .inv a => (val x ρ a)⁻¹
  | .root n a => ρ (.root n a)
  | .exp a => ρ (.exp a)
  | .log a => ρ (.log a)
  | .atan a => ρ (.atan a)

/-- **`ρ` realizes the nodes of `e`**: a root, an exponential, a logarithm, an arctangent of the
value of the argument; the logarithm of a rational constant other than `1` is transcendental
over `ℚ` (the theorem of Lindemann, part of the meaning of the node: without it `2ˣ/x`, which
is `exp(x log 2)/x`, would have no decision that holds for every value of the constant). -/
def Realizes [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE) : Prop :=
  (∀ n a, UE.root n a ∈ e.nodes → ρ (.root n a) ^ n = val x ρ a) ∧
  (∀ a, UE.exp a ∈ e.nodes → (ρ (.exp a))′ = (val x ρ a)′ * ρ (.exp a) ∧ ρ (.exp a) ≠ 0) ∧
  (∀ a, UE.log a ∈ e.nodes → (ρ (.log a))′ = (val x ρ a)′ / val x ρ a ∧ val x ρ a ≠ 0) ∧
  (∀ a, UE.atan a ∈ e.nodes →
    (ρ (.atan a))′ = (val x ρ a)′ / (1 + val x ρ a ^ 2) ∧ 1 + val x ρ a ^ 2 ≠ 0) ∧
  (∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → c ≠ 1 →
    ∀ P : ℚ[X], P ≠ 0 → P.eval₂ (algebraMap ℚ E) (ρ (.log (.cst c))) ≠ 0)

/-- **The field is generated** over `Kc` by `x` and the values of the nodes of `e`. -/
def Gen (Kc : Type*) [Field Kc] [Algebra Kc E] (x : E) (ρ : UE → E) (e : UE) : Prop :=
  ∀ z : E, z ∈ adjoin Kc (insert x (ρ '' {t | t ∈ e.nodes}))

variable [CharZero E] (x : E) (ρ : UE → E)

lemma polyOf_val : ∀ (a : UE) (p : CPoly ℚ), polyOf a = some p → val x ρ a = P x p
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, P_X]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, P_cst]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyOf_val a p₁ h₁, polyOf_val b p₂ h₂, P_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyOf_val a p₁ h₁, polyOf_val b p₂ h₂, P_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyOf_val a p₁ h₁, P_neg]
  | .inv _, p, h => by cases h
  | .root _ _, p, h => by cases h
  | .exp _, p, h => by cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

/-- The denominator is a nonzero polynomial. -/
lemma ratOf_den : ∀ (a : UE) (p : CPoly ℚ × CPoly ℚ), ratOf a = some p → isZero p.2 = false
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    exact isZero_one
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    exact isZero_one
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact isZero_mul_false (ratOf_den a p₁ h₁) (ratOf_den b p₂ h₂)
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact isZero_mul_false (ratOf_den a p₁ h₁) (ratOf_den b p₂ h₂)
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact ratOf_den a p₁ h₁
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    by_cases hz : isZero p₁.1 = true
    · rw [if_pos hz]; exact isZero_one
    · rw [if_neg hz]; simpa using hz
  | .root _ _, p, h => by cases h
  | .exp _, p, h => by cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

/-- The value of a rational expression. -/
lemma ratOf_val (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0) :
    ∀ (a : UE) (p : CPoly ℚ × CPoly ℚ), ratOf a = some p → val x ρ a = P x p.1 / P x p.2
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, P_X, P_one]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, P_cst, P_one]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, ratOf_val hP a p₁ h₁, ratOf_val hP b p₂ h₂,
      div_add_div _ _ (hP _ (ratOf_den a p₁ h₁)) (hP _ (ratOf_den b p₂ h₂))]
    simp only [P_add, P_mul]
    ring
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, ratOf_val hP a p₁ h₁, ratOf_val hP b p₂ h₂, div_mul_div_comm]
    simp only [P_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, ratOf_val hP a p₁ h₁]
    simp only [P_neg]
    ring
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, ratOf_val hP a p₁ h₁]
    by_cases hz : isZero p₁.1 = true
    · rw [if_pos hz]
      have h0 : P x p₁.1 = 0 := by
        unfold P
        rw [(isZero_iff _).mp hz, map_zero]
      simp [h0, P_nil]
    · rw [if_neg hz, inv_div]
  | .root _ _, p, h => by cases h
  | .exp _, p, h => by cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma toEE_val (r : UE) : ∀ (e : UE) (t : EE), toEE r e = some t → evRaw x (ρ r) t = val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [evRaw, val, toEE_val r a a' h₁, toEE_val r b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [evRaw, val, toEE_val r a a' h₁, toEE_val r b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [evRaw, val, toEE_val r a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [evRaw, val, toEE_val r a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = r
    · rw [toEE, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [evRaw, val, hr]
    · rw [toEE, if_neg hr] at h
      cases h
  | .exp _, t, h => by cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

lemma toME_val (r₁ r₂ : UE) (g : ℕ → E) (h0 : g 0 = x) (h1 : g 1 = ρ r₁) (h2 : g 2 = ρ r₂) :
    ∀ (e : UE) (t : ME), toME r₁ r₂ e = some t → t.ev g = val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toME_val r₁ r₂ g h0 h1 h2 a a' h₁, toME_val r₁ r₂ g h0 h1 h2 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toME_val r₁ r₂ g h0 h1 h2 a a' h₁, toME_val r₁ r₂ g h0 h1 h2 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toME_val r₁ r₂ g h0 h1 h2 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toME_val r₁ r₂ g h0 h1 h2 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = r₁
    · rw [toME, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h1]
    · rw [toME, if_neg hr] at h
      by_cases hr' : UE.root n a = r₂
      · rw [if_pos hr'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, val, hr', h2]
      · rw [if_neg hr'] at h
        cases h
  | .exp _, t, h => by cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

end Sem

/-- The expression over the atoms `0 ↦ x`, `1 ↦ u`, `2 ↦ Y`, the node `r` being `Y/u`
(`u/Y` when `flip`). -/
def toMEq (r : UE) (flip : Bool) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEq r flip a).bind fun a' ↦ (toMEq r flip b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEq r flip a).bind fun a' ↦ (toMEq r flip b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEq r flip a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEq r flip a).bind fun a' ↦ some (ME.inv a')
  | .root n a =>
    if UE.root n a = r then
      some (if flip then ME.mul (ME.atom 1) (ME.inv (ME.atom 2))
        else ME.mul (ME.atom 2) (ME.inv (ME.atom 1)))
    else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The value of that tree in a field that contains `u`, `Y`: the image of the value of the
expression. -/
lemma toMEq_val {E M : Type*} [Field E] [Field M] (x : E) (ρ : UE → E) (r : UE) (flip : Bool)
    (φ : E →+* M) (g : ℕ → M) (h0 : g 0 = φ x)
    (hr : (if flip then g 1 * (g 2)⁻¹ else g 2 * (g 1)⁻¹) = φ (ρ r)) :
    ∀ (e : UE) (t : ME), toMEq r flip e = some t → t.ev g = φ (val x ρ e)
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, map_ratCast]
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, map_add, toMEq_val x ρ r flip φ g h0 hr a a' h₁,
      toMEq_val x ρ r flip φ g h0 hr b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, map_mul, toMEq_val x ρ r flip φ g h0 hr a a' h₁,
      toMEq_val x ρ r flip φ g h0 hr b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, map_neg, toMEq_val x ρ r flip φ g h0 hr a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, map_inv₀, toMEq_val x ρ r flip φ g h0 hr a a' h₁]
  | .root n a, t, h => by
    by_cases hra : UE.root n a = r
    · rw [toMEq, if_pos hra] at h
      obtain rfl := Option.some.inj h
      rw [val, hra, ← hr]
      cases flip <;> simp [ME.ev]
    · rw [toMEq, if_neg hra] at h
      cases h
  | .exp _, t, h => by cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

end UE

open UE

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The generation by `x` and the nodes, as the generation by a set that contains them. -/
lemma gen_mono {x : E} {ρ : UE → E} {e : UE} (hG : Gen Kc x ρ e) (L : List UE)
    (hL : ∀ s ∈ e.nodes, s ∈ L) (S : Set E) (hx : x ∈ S) (hS : ∀ s ∈ L, ρ s ∈ S) (z : E) :
    z ∈ adjoin Kc S := by
  refine adjoin.mono Kc _ _ ?_ (hG z)
  rintro w (rfl | ⟨s, hs, rfl⟩)
  · exact hx
  · exact hS s (hL s hs)

/-! ### Rational functions -/

/-- A rational function: always elementary. -/
def runRat (e : UE) : Option Bool := (ratOf e).map fun _ ↦ true

theorem runRat_spec (e : UE) (ans : Bool) (h : runRat e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRat at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
  rw [ratOf_val x ρ hP e p hp]
  have hD0 : (toPoly p.2).map (algebraMap ℚ Kc) ≠ 0 := by
    intro h0
    have h1 : toPoly p.2 = 0 :=
      Polynomial.map_injective _ (algebraMap ℚ Kc).injective (by rw [h0, Polynomial.map_zero])
    have h2 := ratOf_den e p hp
    rw [(isZero_iff _).mpr h1] at h2
    cases h2
  have key := hasElementaryIntegral_rational_in hC x hx ((toPoly p.1).map (algebraMap ℚ Kc))
    ((toPoly p.2).map (algebraMap ℚ Kc)) hD0 (0 : E)
  rw [map_zero, zero_add, aeval_map_algebraMap, aeval_map_algebraMap] at key
  exact key

/-! ### Two square roots -/

/-- Certificates for the three parts of an expression in `x`, `√a₁`, `√a₂`. -/
def runBiquad (a₁ a₂ : UE) (cc g : CPoly ℚ) (c₁ c₂ c₃ : Option KumCert) (e : UE) :
    Option Bool :=
  if nodesIn e [.root 2 a₁, .root 2 a₂] then
    (polyOf a₁).bind fun a ↦ (polyOf a₂).bind fun b ↦
      (toME (.root 2 a₁) (.root 2 a₂) e).bind fun t ↦
        biquadRun c₁ c₂ c₃ (trim a) (trim b) cc g t
  else none

theorem runBiquad_spec (a₁ a₂ : UE) (cc g : CPoly ℚ) (c₁ c₂ c₃ : Option KumCert) (e : UE)
    (ans : Bool) (h : runBiquad a₁ a₂ cc g c₁ c₂ c₃ e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runBiquad at h
  split_ifs at h with hN
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hy₁ : ρ (.root 2 a₁) ^ 2 = aeval x (toPoly (trim a)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₁ (hmem _ (by simp))).trans (polyOf_val x ρ a₁ a ha)
  have hy₂ : ρ (.root 2 a₂) ^ 2 = aeval x (toPoly (trim b)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₂ (hmem _ (by simp))).trans (polyOf_val x ρ a₂ b hb)
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root 2 a₁), ρ (.root 2 a₂)} : Set E) :=
    gen_mono hG [.root 2 a₁, .root 2 a₂] hsub _ (Or.inl rfl) (fun s hs ↦ by
      rcases List.mem_pair.mp hs with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  have hv := toME_val x ρ (.root 2 a₁) (.root 2 a₂)
    (fun i ↦ if i = 0 then x else if i = 1 then ρ (.root 2 a₁) else ρ (.root 2 a₂))
    rfl rfl rfl e t ht
  rw [← hv]
  exact biquad_spec c₁ c₂ c₃ (trim a) (trim b) cc g t ans h hC hconst x _ _ hx hy₁ hy₂ hgen _
    rfl rfl rfl

/-! ### Reductions to one tree on one radical curve -/

/-- **The reductions** of an expression with radicals to one tree on one curve `yⁿ = p`:
`rad`, one root of a polynomial; `powRad`, one root of `c qᵏ` with `k` prime to the exponent
(`v = wᵃ/qᵇ`, `vⁿ = cᵃ q`); `ratRad`, one root of a rational function `N/D`
(`vⁿ = N D^{n-1}`, `p' = N D^{n-1}`); `linRad`, a root `u` of a linear polynomial and a root of a
polynomial in `x` and `u` (the curve in `u`); `ratSplit`, one root of `N/D` with `D` linear
(`N` linear when `flip`): the curve in `u = ⁿ√D` of `Y = y u`, in a finite extension of the
field (`ratSplit_spec`). -/
inductive Prep
  | rad (n : ℕ) (a : UE)
  | ratRad (n : ℕ) (a : UE) (p' : CPoly ℚ)
  | linRad (k : ℕ) (a₁ : UE) (n : ℕ) (rad : UE)
  | ratSplit (n : ℕ) (a : UE) (flip : Bool)
  | powRad (n : ℕ) (a : UE) (k a' b : ℕ) (c : ℚ) (q : CPoly ℚ)

/-- The run for a root `r` of a quotient with the linear polynomial `lin = αx + β` (the
denominator, or the numerator when `flip`) and the other polynomial `other`. -/
def splitRun (R : ℕ → CPoly ℚ → EE → Option Bool) (n : ℕ) (r : UE) (flip : Bool)
    (lin other : CPoly ℚ) (e : UE) : Option Bool :=
  match lin with
  | [β, α] =>
    if α = 0 then none
    else (toMEq r flip e).bind fun t ↦ linRadRunG R n n α β (polyME other) t
  | _ => none

lemma splitRun_mono (R₁ R₂ : ℕ → CPoly ℚ → EE → Option Bool)
    (hmono : ∀ n p t, (R₁ n p t).isSome = true → (R₂ n p t).isSome = true) (n : ℕ) (r : UE)
    (flip : Bool) (lin other : CPoly ℚ) (e : UE)
    (h : (splitRun R₁ n r flip lin other e).isSome = true) :
    (splitRun R₂ n r flip lin other e).isSome = true := by
  obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp h
  unfold splitRun at h ⊢
  split at h
  · rename_i β α
    split_ifs at h with hα
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [if_neg hα, ht, Option.bind_some]
    exact linRadRunG_mono R₁ R₂ hmono _ _ _ _ _ _ (by rw [h]; rfl)
  · cases h

/-- **A root of a quotient with a linear numerator or denominator** (`ratSplit_spec`, applied
to the root, or to its inverse when `flip`). -/
theorem splitRun_spec (R : ℕ → CPoly ℚ → EE → Option Bool) (hRS : RawSoundN.{u} R) (n : ℕ)
    (hn : 0 < n) (a : UE) (flip : Bool) (lin other : CPoly ℚ) (e : UE) (ans : Bool)
    (h : splitRun R n (.root n a) flip lin other e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hgen : ∀ z : E, z ∈ Subfield.closure
      (Set.range (algebraMap Kc E) ∪ {x, ρ (.root n a)}))
    (hy : ρ (.root n a) ^ n =
      bif flip then P x lin / P x other else P x other / P x lin) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold splitRun at h
  split at h
  · rename_i β α
    split_ifs at h with hα
    obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h
    have hlin : P x [β, α] = (α : E) * x + (β : E) := by
      simp [P, CPoly.toPoly]
      ring
    have hc0 : (α : E) * x + (β : E) ≠ 0 := by
      rw [← hlin]
      refine P_ne_zero hC x hx [β, α] ?_
      simp [isZero, hα]
    rw [hlin] at hy
    cases flip with
    | false =>
      rw [cond_false] at hy
      have hy' : ρ (.root n a) ^ n * ((α : E) * x + (β : E)) = P x other := by
        rw [hy, div_mul_cancel₀ _ hc0]
      exact ratSplit_spec R hRS n hn α β hα other t ans h2 hC hconst x _ hx hy' hgen
        (val x ρ e) (fun φ g h0 h1 ↦
          toMEq_val x ρ (.root n a) false φ g h0 (by simpa using h1) e t ht)
    | true =>
      rw [cond_true] at hy
      have hy' : (ρ (.root n a))⁻¹ ^ n * ((α : E) * x + (β : E)) = P x other := by
        rw [inv_pow, hy, inv_div, div_mul_cancel₀ _ hc0]
      have hgen' : ∀ z : E, z ∈ Subfield.closure
          (Set.range (algebraMap Kc E) ∪ {x, (ρ (.root n a))⁻¹}) := fun z ↦ by
        refine Subfield.closure_le.mpr ?_ (hgen z)
        rintro w (hw | hw | hw)
        · exact Subfield.subset_closure (Or.inl hw)
        · exact Subfield.subset_closure (Or.inr (Or.inl hw))
        · rw [Set.mem_singleton_iff.mp hw]
          have h3 : (ρ (.root n a))⁻¹ ∈ Subfield.closure
              (Set.range (algebraMap Kc E) ∪ {x, (ρ (.root n a))⁻¹}) :=
            Subfield.subset_closure (Or.inr (Or.inr rfl))
          have h4 := inv_mem h3
          rwa [inv_inv] at h4
      exact ratSplit_spec R hRS n hn α β hα other t ans h2 hC hconst x _ hx hy' hgen'
        (val x ρ e) (fun φ g h0 h1 ↦
          toMEq_val x ρ (.root n a) true φ g h0 (by
            rw [map_inv₀] at h1
            rw [if_pos rfl, ← inv_inv (φ (ρ (.root n a))), ← h1, mul_inv, inv_inv, mul_comm])
            e t ht)
  · cases h

/-- **The run of a decision `R` on the curve, after the reduction.** -/
def Prep.run (R : ℕ → CPoly ℚ → EE → Option Bool) : Prep → UE → Option Bool
  | .rad n a, e =>
    if nodesIn e [.root n a] then
      (polyOf a).bind fun p ↦ (toEE (.root n a) e).bind fun t ↦ R n (trim p) t
    else none
  | .ratRad n a p', e =>
    if nodesIn e [.root n a] then
      (ratOf a).bind fun ND ↦ (toEE (.root n a) e).bind fun t ↦
        ratRadRunG R n (trim ND.1) (trim ND.2) p' t
    else none
  | .linRad k a₁ n rd, e =>
    if nodesIn e [.root k a₁, .root n rd] then
      (polyOf a₁).bind fun l ↦
        match trim l with
        | [β, α] =>
          if α = 0 then none
          else
            (toME (.root k a₁) (.root n rd) rd).bind fun radM ↦
              (toME (.root k a₁) (.root n rd) e).bind fun t ↦ linRadRunG R k n α β radM t
        | _ => none
    else none
  | .ratSplit n a flip, e =>
    if nodesIn e [.root n a] && decide (0 < n) then
      (ratOf a).bind fun ND ↦
        if flip then splitRun R n (.root n a) true (trim ND.1) (trim ND.2) e
        else splitRun R n (.root n a) false (trim ND.2) (trim ND.1) e
    else none
  | .powRad n a k a' b c q, e =>
    if nodesIn e [.root n a] then
      (polyOf a).bind fun p ↦ (toEE (.root n a) e).bind fun t ↦
        powRadRunG R n k a' b c q (trim p) t
    else none

/-- **Every reduction is correct, for every sound decision on the curve.** -/
theorem Prep.run_spec (R : ℕ → CPoly ℚ → EE → Option Bool) (hRS : RawSoundN.{u} R) (pk : Prep)
    (e : UE) (ans : Bool) (h : pk.run R e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  cases pk with
  | rad n a =>
    simp only [Prep.run] at h
    split_ifs at h with hN
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hy : ρ (.root n a) ^ n = aeval x ((toPoly (trim p)).map (algebraMap ℚ Kc)) := by
      rw [aeval_map_algebraMap, toPoly_trim]
      exact (hR.1 n a (hmem _ (List.mem_singleton.mpr rfl))).trans (polyOf_val x ρ a p hp)
    have hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮ρ (.root n a)⟯ := fun z ↦ by
      have hz : z ∈ adjoin Kc ({x} ∪ {ρ (.root n a)} : Set E) :=
        gen_mono hG [.root n a] hsub _ (Or.inl rfl)
          (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
      rw [← adjoin_adjoin_left] at hz
      exact hz
    rw [← toEE_val x ρ (.root n a) e t ht]
    exact hRS n (trim p) t ans h hC hconst x _ hx hy hgen
  | ratRad n a p' =>
    simp only [Prep.run] at h
    split_ifs at h with hN
    obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
    have hD0 : P x ND.2 ≠ 0 := hP _ (ratOf_den a ND hND)
    have hy : ρ (.root n a) ^ n * aeval x ((toPoly (trim ND.2)).map (algebraMap ℚ Kc)) =
        aeval x ((toPoly (trim ND.1)).map (algebraMap ℚ Kc)) := by
      rw [aeval_map_algebraMap, aeval_map_algebraMap, toPoly_trim, toPoly_trim,
        hR.1 n a (hmem _ (List.mem_singleton.mpr rfl)), ratOf_val x ρ hP a ND hND]
      exact div_mul_cancel₀ _ hD0
    have hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮ρ (.root n a)⟯ := fun z ↦ by
      have hz : z ∈ adjoin Kc ({x} ∪ {ρ (.root n a)} : Set E) :=
        gen_mono hG [.root n a] hsub _ (Or.inl rfl)
          (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
      rw [← adjoin_adjoin_left] at hz
      exact hz
    rw [← toEE_val x ρ (.root n a) e t ht]
    exact ratRad_specG R hRS n (trim ND.1) (trim ND.2) p' t ans h hC hconst x _ hx hy hgen
  | powRad n a k a' b c q =>
    simp only [Prep.run] at h
    split_ifs at h with hN
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    have hy : ρ (.root n a) ^ n = aeval x ((toPoly (trim p)).map (algebraMap ℚ Kc)) := by
      rw [aeval_map_algebraMap, toPoly_trim]
      exact (hR.1 n a (hmem _ (List.mem_singleton.mpr rfl))).trans (polyOf_val x ρ a p hp)
    have hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮ρ (.root n a)⟯ := fun z ↦ by
      have hz : z ∈ adjoin Kc ({x} ∪ {ρ (.root n a)} : Set E) :=
        gen_mono hG [.root n a] hsub _ (Or.inl rfl)
          (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
      rw [← adjoin_adjoin_left] at hz
      exact hz
    rw [← toEE_val x ρ (.root n a) e t ht]
    exact powRad_specG R hRS n k a' b c q (trim p) t ans h hC hconst x _ hx hy hgen
  | linRad k a₁ n rd =>
    simp only [Prep.run] at h
    split_ifs at h with hN
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
    split at h
    · rename_i β α hβα
      split_ifs at h with hα
      obtain ⟨radM, hradM, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨gg, hgg⟩ : ∃ gg : ℕ → E, gg = fun i ↦
          if i = 0 then x else if i = 1 then ρ (.root k a₁) else ρ (.root n rd) := ⟨_, rfl⟩
      have g0 : gg 0 = x := by rw [hgg]; rfl
      have g1 : gg 1 = ρ (.root k a₁) := by rw [hgg]; rfl
      have g2 : gg 2 = ρ (.root n rd) := by rw [hgg]; rfl
      have hu : gg 1 ^ k = (α : E) * gg 0 + (β : E) := by
        rw [g1, g0, hR.1 k a₁ (hmem _ (by simp)), polyOf_val x ρ a₁ l hl]
        have h1 : P x l = P x (trim l) := by unfold P; rw [toPoly_trim]
        rw [h1, hβα]
        simp [P, CPoly.toPoly]
        ring
      have hy : gg 2 ^ n = radM.ev gg := by
        rw [g2, hR.1 n rd (hmem _ (by simp)),
          toME_val x ρ (.root k a₁) (.root n rd) gg g0 g1 g2 rd radM hradM]
      have hαE : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
      have hgen : ∀ z : E, z ∈ Kc⟮gg 1⟯⟮gg 2⟯ := fun z ↦ by
        have hx' : x ∈ adjoin Kc ({gg 1} ∪ {gg 2} : Set E) := by
          have hxe : x = (gg 1 ^ k - (β : E)) / (α : E) := by
            rw [hu, g0, add_sub_cancel_right, mul_div_cancel_left₀ _ hαE]
          rw [hxe]
          have hβ : (β : E) ∈ adjoin Kc ({gg 1} ∪ {gg 2} : Set E) := by
            simpa using (adjoin Kc ({gg 1} ∪ {gg 2} : Set E)).algebraMap_mem (β : Kc)
          have hα' : (α : E) ∈ adjoin Kc ({gg 1} ∪ {gg 2} : Set E) := by
            simpa using (adjoin Kc ({gg 1} ∪ {gg 2} : Set E)).algebraMap_mem (α : Kc)
          have hg1 : gg 1 ∈ adjoin Kc ({gg 1} ∪ {gg 2} : Set E) :=
            subset_adjoin Kc _ (Or.inl rfl)
          exact div_mem (sub_mem (pow_mem hg1 k) hβ) hα'
        have hz : z ∈ adjoin Kc ({gg 1} ∪ {gg 2} : Set E) := by
          have hz0 := gen_mono hG [.root k a₁, .root n rd] hsub
            ((adjoin Kc ({gg 1} ∪ {gg 2} : Set E) : IntermediateField Kc E) : Set E) hx'
            (fun s hs ↦ by
              rcases List.mem_pair.mp hs with rfl | rfl
              · rw [← g1]; exact subset_adjoin Kc _ (Or.inl rfl)
              · rw [← g2]; exact subset_adjoin Kc _ (Or.inr rfl)) z
          rwa [adjoin_self] at hz0
        rw [← adjoin_adjoin_left] at hz
        exact hz
      rw [← toME_val x ρ (.root k a₁) (.root n rd) gg g0 g1 g2 e t ht]
      exact linRad_specG R hRS k n α β radM t ans h hC hconst gg (by rw [g0]; exact hx) hu hy
        hgen
    · cases h

  | ratSplit n a flip =>
    simp only [Prep.run] at h
    by_cases hN : (nodesIn e [.root n a] && decide (0 < n)) = true
    · rw [if_pos hN] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
      obtain ⟨hN, hn⟩ := hN
      obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
      have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦
        P_ne_zero hC x hx q hq
      have hyr : ρ (.root n a) ^ n = P x ND.1 / P x ND.2 :=
        (hR.1 n a (hmem _ (List.mem_singleton.mpr rfl))).trans (ratOf_val x ρ hP a ND hND)
      have hgen : ∀ z : E, z ∈ Subfield.closure
          (Set.range (algebraMap Kc E) ∪ {x, ρ (.root n a)}) := fun z ↦ by
        have hz : z ∈ adjoin Kc ({x, ρ (.root n a)} : Set E) :=
          gen_mono hG [.root n a] hsub _ (Or.inl rfl)
            (fun s hs ↦ Or.inr (by rw [List.mem_singleton.mp hs]; rfl)) z
        exact hz
      have hPt : ∀ q : CPoly ℚ, P x (trim q) = P x q := fun q ↦ by unfold P; rw [toPoly_trim]
      cases flip with
      | false =>
        rw [if_neg Bool.false_ne_true] at h
        exact splitRun_spec R hRS n hn a false (trim ND.2) (trim ND.1) e ans h hC hconst x ρ hx
          hgen (by rw [cond_false, hPt, hPt]; exact hyr)
      | true =>
        rw [if_pos rfl] at h
        exact splitRun_spec R hRS n hn a true (trim ND.1) (trim ND.2) e ans h hC hconst x ρ hx
          hgen (by rw [cond_true, hPt, hPt]; exact hyr)
    · rw [if_neg hN] at h
      cases h

/-- The reductions keep "there is an answer" along a decision that answers more. -/
lemma Prep.run_isSome_mono (R₁ R₂ : ℕ → CPoly ℚ → EE → Option Bool)
    (hmono : ∀ n p t, (R₁ n p t).isSome = true → (R₂ n p t).isSome = true) (pk : Prep) (e : UE)
    (h : (pk.run R₁ e).isSome = true) : (pk.run R₂ e).isSome = true := by
  obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp h
  cases pk with
  | rad n a =>
    simp only [Prep.run] at h ⊢
    split_ifs at h with hN
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [if_pos hN, hp, Option.bind_some, ht, Option.bind_some]
    exact hmono _ _ _ (by rw [h]; rfl)
  | ratRad n a p' =>
    simp only [Prep.run] at h ⊢
    split_ifs at h with hN
    obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [if_pos hN, hND, Option.bind_some, ht, Option.bind_some]
    exact ratRadRunG_mono R₁ R₂ hmono _ _ _ _ _ (by rw [h]; rfl)
  | powRad n a k a' b c q =>
    simp only [Prep.run] at h ⊢
    split_ifs at h with hN
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [if_pos hN, hp, Option.bind_some, ht, Option.bind_some]
    exact powRadRunG_mono R₁ R₂ hmono _ _ _ _ _ _ _ _ (by rw [h]; rfl)
  | linRad k a₁ n rd =>
    simp only [Prep.run] at h ⊢
    split_ifs at h with hN
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    rw [if_pos hN, hl, Option.bind_some]
    split at h
    · rename_i β α hβα
      split_ifs at h with hα
      obtain ⟨radM, hradM, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [if_neg hα, hradM, ht, Option.bind_some]
      exact linRadRunG_mono R₁ R₂ hmono _ _ _ _ _ _ (by rw [h]; rfl)
    · cases h
  | ratSplit n a flip =>
    simp only [Prep.run] at h ⊢
    by_cases hN : (nodesIn e [.root n a] && decide (0 < n)) = true
    · rw [if_pos hN] at h ⊢
      obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hND, Option.bind_some]
      cases flip with
      | false =>
        rw [if_neg Bool.false_ne_true] at h ⊢
        exact splitRun_mono R₁ R₂ hmono _ _ _ _ _ _ (by rw [h]; rfl)
      | true =>
        rw [if_pos rfl] at h ⊢
        exact splitRun_mono R₁ R₂ hmono _ _ _ _ _ _ (by rw [h]; rfl)
    · rw [if_neg hN] at h
      cases h

/-- **The decisions on the curve**: the run of a certificate, or the total decision with its
list of certificates. -/
inductive Dec
  | cert (c : KumCert)
  | total (cs : List KumCert)

/-- The decision. -/
def Dec.R : Dec → ℕ → CPoly ℚ → EE → Option Bool
  | .cert c => certRN c
  | .total cs => totalRN cs

lemma Dec.sound (d : Dec) : RawSoundN.{u} d.R := by
  cases d with
  | cert c => exact rawSoundN_cert c
  | total cs => exact rawSoundN_total cs

/-- The check `partOKN` as a decision: an answer exactly where the total decision answers. -/
def dryRN (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if partOKN n p t then some true else none

lemma dryRN_total (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (t : EE)
    (h : (dryRN n p t).isSome = true) : (totalRN cs n p t).isSome = true := by
  unfold dryRN at h
  split_ifs at h with hok
  · exact totalRN_isSome cs n p t hok
  · cases h

/-! ### Towers of exponentials and logarithms over `ℚ(x)` -/

namespace UE

/-- The tree of an expression without roots. -/
def toEEt : UE → Option EE
  | .x => some EE.x
  | .cst q => some (EE.cst q)
  | .add a b => (toEEt a).bind fun a' ↦ (toEEt b).bind fun b' ↦ some (EE.add a' b')
  | .mul a b => (toEEt a).bind fun a' ↦ (toEEt b).bind fun b' ↦ some (EE.mul a' b')
  | .neg a => (toEEt a).bind fun a' ↦ some (EE.neg a')
  | .inv a => (toEEt a).bind fun a' ↦ some (EE.inv a')
  | .root _ _ => none
  | .exp a => (toEEt a).bind fun a' ↦ some (EE.exp a')
  | .log a => (toEEt a).bind fun a' ↦ some (EE.log a')
  | .atan _ => none

/-- The expression of a tree over the line `y = x`. -/
def ofEE : EE → UE
  | EE.x => .x
  | EE.y => .x
  | EE.cst c => .cst c
  | EE.add a b => .add (ofEE a) (ofEE b)
  | EE.mul a b => .mul (ofEE a) (ofEE b)
  | EE.neg a => .neg (ofEE a)
  | EE.inv a => .inv (ofEE a)
  | EE.exp a => .exp (ofEE a)
  | EE.log a => .log (ofEE a)

lemma ofEE_toEEt : ∀ (e : UE) (t : EE), toEEt e = some t → ofEE t = e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEE, ofEE_toEEt a a' h₁, ofEE_toEEt b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEE, ofEE_toEEt a a' h₁, ofEE_toEEt b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEE, ofEE_toEEt a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEE, ofEE_toEEt a a' h₁]
  | .root _ _, t, h => by cases h
  | .exp a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEE, ofEE_toEEt a a' h₁]
  | .log a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEE, ofEE_toEEt a a' h₁]
  | .atan _, t, h => by cases h

/-- The value of a tree whose nodes have the values given by `ρ` is the value of its
expression. -/
lemma evN_eq_val {E : Type*} [Field E] [Differential E] [CharZero E] (x : E) (ρ : UE → E)
    (nodes : List EE) (ts : ℕ → E)
    (hts : ∀ i nd, nodes[i]? = some nd → ts i = ρ (ofEE nd)) (k : ℕ) :
    ∀ a : EE, belowE nodes k a = true → evN [0, -1] x ts nodes a = val x ρ (ofEE a)
  | EE.x, _ => rfl
  | EE.y, _ => by simp [evN, ofEE, val, CPoly.toPoly]
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    rw [evN, ofEE, val, evN_eq_val x ρ nodes ts hts k a h.1, evN_eq_val x ρ nodes ts hts k b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    rw [evN, ofEE, val, evN_eq_val x ρ nodes ts hts k a h.1, evN_eq_val x ρ nodes ts hts k b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    rw [evN, ofEE, val, evN_eq_val x ρ nodes ts hts k a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    rw [evN, ofEE, val, evN_eq_val x ρ nodes ts hts k a h]
  | EE.exp a, h => by
    simp only [belowE] at h
    simp only [evN]
    cases hi : nodes.idxOf? (EE.exp a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      exact hts i _ (by rw [List.getElem?_eq_getElem hlt, hget])
  | EE.log a, h => by
    simp only [belowE] at h
    simp only [evN]
    cases hi : nodes.idxOf? (EE.log a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      exact hts i _ (by rw [List.getElem?_eq_getElem hlt, hget])

/-- **The check of the nodes** of a tree `t` read from `e`: the check `nodesOK` of the tree, and
the nodes of the tree are those of the expression. -/
def lineOK (e : UE) (t : EE) : Bool :=
  nodesOK [0, -1] t && t.nodesOf.all (fun nd ↦ decide (ofEE nd ∈ e.nodes)) &&
    e.nodes.all (fun s ↦ decide (s ∈ t.nodesOf.map ofEE))

end UE

/-- The natural data of the tree `t`, from the data of the expression `e`. -/
theorem line_nat (e : UE) (t : EE) (ht : toEEt e = some t) (hok : lineOK e t = true)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ∃ ts : ℕ → E, evN [0, -1] x ts t.nodesOf t = val x ρ e ∧
      (∀ i a, t.nodesOf[i]? = some (EE.exp a) →
        (ts i)′ = (evN [0, -1] x ts t.nodesOf a)′ * ts i ∧ ts i ≠ 0) ∧
      (∀ i a, t.nodesOf[i]? = some (EE.log a) →
        (ts i)′ = (evN [0, -1] x ts t.nodesOf a)′ / evN [0, -1] x ts t.nodesOf a) ∧
      ∀ z : E, z ∈ IntermediateField.adjoin (constants E)
        (insert x (ts '' Set.Iio t.nodesOf.length)) := by
  simp only [lineOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hno, hsub1⟩, hsub2⟩ := hok
  have hofe : ofEE t = e := ofEE_toEEt e t ht
  obtain ⟨ts, htsdef⟩ : ∃ ts : ℕ → E, ts = fun i ↦ (t.nodesOf[i]?.map fun nd ↦ ρ (ofEE nd)).getD 0 :=
    ⟨_, rfl⟩
  have hts : ∀ i nd, t.nodesOf[i]? = some nd → ts i = ρ (ofEE nd) := fun i nd hi ↦ by
    rw [htsdef]
    simp only [hi, Option.map_some, Option.getD_some]
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · rw [evN_eq_val x ρ t.nodesOf ts hts _ t hbe, hofe]
  · intro i a hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (true, a) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evN_eq_val x ρ t.nodesOf ts hts i a h1.2, hts i _ hi]
    exact hR.2.1 (ofEE a) (hsub1 (EE.exp a) (List.mem_of_getElem? hi))
  · intro i a hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (false, a) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evN_eq_val x ρ t.nodesOf ts hts i a h1.2, hts i _ hi]
    exact (hR.2.2.1 (ofEE a) (hsub1 (EE.log a) (List.mem_of_getElem? hi))).1
  · intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    have hz' : z ∈ Subfield.closure (Set.range (algebraMap (constants E) E) ∪
        insert x (ts '' Set.Iio t.nodesOf.length)) := by
      refine Subfield.closure_le.mpr ?_ hz
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · refine Subfield.subset_closure (Or.inl ⟨⟨algebraMap Kc E k, ?_⟩, rfl⟩)
        rw [mem_constants, deriv_algebraMap, hC, map_zero]
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp (hsub2 s hs)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
        refine Subfield.subset_closure (Or.inr (Or.inr ⟨i, hi, ?_⟩))
        exact hts i _ (List.getElem?_eq_getElem hi)
    exact hz'

/-- **`none` of the total integrator: not elementary**, for the expression. -/
theorem line_none (e : UE) (t : EE) (ht : toEEt e = some t) (hF : frontOK [0, -1] t = true)
    (hok : lineOK e t = true) (hw : integrateTF [0, -1] t hF = none)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ¬HasElementaryIntegral (val x ρ e) := by
  obtain ⟨ts, hval, hexp, hlog, hgen⟩ := line_nat e t ht hok hC x ρ hR hG
  have hno : nodesOK [0, -1] t = true := by
    simp only [lineOK, Bool.and_eq_true] at hok
    exact hok.1.1
  rw [← hval]
  exact integrateTF_none_nat [0, -1] t x ts hx hF hno hexp hlog hgen hw

/-- **`some` of the total integrator: elementary**, for the expression. -/
theorem line_some (e : UE) (t : EE) (ht : toEEt e = some t) (hF : frontOK [0, -1] t = true)
    (hok : lineOK e t = true) (w : ADW t.nodesOf.length)
    (hw : integrateTF [0, -1] t hF = some w)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : HasElementaryIntegral (val x ρ e) := by
  obtain ⟨ts, hval, hexp, hlog, hgen⟩ := line_nat e t ht hok hC x ρ hR hG
  have hno : nodesOK [0, -1] t = true := by
    simp only [lineOK, Bool.and_eq_true] at hok
    exact hok.1.1
  rw [← hval]
  exact (integrateTF_some_nat [0, -1] t x ts hx hF hno hexp hlog hgen w hw).1

/-- **A tower of exponentials and logarithms over `ℚ(x)`**: the total integrator. No
certificate. -/
def runLine (e : UE) : Option Bool :=
  (toEEt e).bind fun t ↦
    if h : frontOK [0, -1] t = true then
      if lineOK e t then some (integrateTF [0, -1] t h).isSome else none
    else none

theorem runLine_spec (e : UE) (ans : Bool) (h : runLine e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runLine at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hF hok
  obtain rfl := Option.some.inj h
  cases hw : integrateTF [0, -1] t hF with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact line_none e t ht hF hok hw hC x ρ hx hR hG
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact line_some e t ht hF hok w hw hC x ρ hx hR hG

/-! ### A root over a tower of exponentials and logarithms -/

namespace UE

/-- The expression with the root `r` as `θ`; its exponentials and logarithms, which do not
contain a root, are the nodes of the tower. -/
def toSEr (r : UE) : UE → Option SE
  | .x => some SE.x
  | .cst q => some (SE.cst q)
  | .add a b => (toSEr r a).bind fun a' ↦ (toSEr r b).bind fun b' ↦ some (SE.add a' b')
  | .mul a b => (toSEr r a).bind fun a' ↦ (toSEr r b).bind fun b' ↦ some (SE.mul a' b')
  | .neg a => (toSEr r a).bind fun a' ↦ some (SE.neg a')
  | .inv a => (toSEr r a).bind fun a' ↦ some (SE.inv a')
  | .root n a => if UE.root n a = r then some SE.th else none
  | .exp a => (toEEt a).map SE.exp
  | .log a => (toEEt a).map SE.log
  | .atan _ => none

/-- Every exponential and logarithm of the expression is a node of the list. -/
def seBelow (nodes : List EE) : SE → Bool
  | SE.add a b => seBelow nodes a && seBelow nodes b
  | SE.mul a b => seBelow nodes a && seBelow nodes b
  | SE.neg a => seBelow nodes a
  | SE.inv a => seBelow nodes a
  | SE.exp a => belowE nodes nodes.length (EE.exp a)
  | SE.log a => belowE nodes nodes.length (EE.log a)
  | _ => true

end UE

instance lineIrr : Fact (Irreducible (toPoly (fKc (lineC [0, -1])))) :=
  ⟨fKc_irr_linear [0, -1]⟩

/-- The value of the expression with `θ = ρ r` in a tower whose nodes have their natural
values. -/
lemma evS_eq_val {ks : (m : ℕ) → KindC m} (x : E) (ρ : UE → E)
    (T : MTower (lineC [0, -1]) ks (constants E) E) (nodes : List EE) (hSx : T.S.x = x)
    (hev : ∀ b : EE, belowE nodes nodes.length b = true →
      evE (lineC [0, -1]) T nodes b = val x ρ (ofEE b)) (r : UE) :
    ∀ (e : UE) (s : SE), toSEr r e = some s → seBelow nodes s = true →
      evS T nodes (ρ r) s = val x ρ e
  | .x, s, h, _ => by
    obtain rfl := Option.some.inj h
    exact hSx
  | .cst q, s, h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, s, h, hb => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [seBelow, Bool.and_eq_true] at hb
    rw [evS, UE.val, evS_eq_val x ρ T nodes hSx hev r a a' h₁ hb.1,
      evS_eq_val x ρ T nodes hSx hev r b b' h₂ hb.2]
  | .mul a b, s, h, hb => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [seBelow, Bool.and_eq_true] at hb
    rw [evS, UE.val, evS_eq_val x ρ T nodes hSx hev r a a' h₁ hb.1,
      evS_eq_val x ρ T nodes hSx hev r b b' h₂ hb.2]
  | .neg a, s, h, hb => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [seBelow] at hb
    rw [evS, UE.val, evS_eq_val x ρ T nodes hSx hev r a a' h₁ hb]
  | .inv a, s, h, hb => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [seBelow] at hb
    rw [evS, UE.val, evS_eq_val x ρ T nodes hSx hev r a a' h₁ hb]
  | .root n a, s, h, _ => by
    simp only [toSEr] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [evS, UE.val, heq]
  | .exp a, s, h, hb => by
    obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [seBelow] at hb
    rw [evS, hev _ hb]
    simp only [ofEE, ofEE_toEEt a b hb']
  | .log a, s, h, hb => by
    obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [seBelow] at hb
    rw [evS, hev _ hb]
    simp only [ofEE, ofEE_toEEt a b hb']
  | .atan _, s, h, _ => by cases h

/-- The checks for a root over a tower: the tower `t` of the exponentials and logarithms of the
radicand and of the coefficients is certified independent, and its nodes are those of the
expression. -/
def towerOK (n : ℕ) (a e : UE) (ae : EE) (s : SE) (t : EE) : Bool :=
  certC (lineC [0, -1]) (ksOf (lineC [0, -1]) t) (lvOf (lineC [0, -1]) t)
      t.nodesOf.length &&
    nodesOK [0, -1] t &&
    belowE t.nodesOf t.nodesOf.length ae &&
    seBelow t.nodesOf s &&
    t.nodesOf.all (fun nd ↦ decide (ofEE nd ∈ e.nodes)) &&
    e.nodes.all (fun u ↦ decide (u = .root n a ∨ u ∈ t.nodesOf.map ofEE)) &&
    decide (UE.root n a ∈ e.nodes)

set_option maxHeartbeats 800000 in
-- a tower in the field of the expression
/-- **The tower of a root over exponentials and logarithms**, from the natural data: a
realization of the tower of `t` in the field of the expression, over which the value of the
root node generates the field. -/
theorem tower_core (n : ℕ) (a e : UE) (ae : EE) (s : SE) (t : EE)
    (hae : toEEt a = some ae) (hs : toSEr (.root n a) e = some s)
    (hok : towerOK n a e ae s t = true) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ∃ T : MTower (lineC [0, -1]) (ksOf (lineC [0, -1]) t) (constants E) E,
      T.n = t.nodesOf.length ∧ ρ (.root n a) ^ n = evE (lineC [0, -1]) T t.nodesOf ae ∧
      evS T t.nodesOf (ρ (.root n a)) s = val x ρ e ∧
      ∀ z : E, z ∈ IntermediateField.adjoin (T.F t.nodesOf.length) {ρ (.root n a)} := by
  simp only [towerOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hc, hno⟩, hbA⟩, hbS⟩, hsub1⟩, hsub2⟩, hroot⟩ := hok
  obtain ⟨ts, htsdef⟩ :
      ∃ ts : ℕ → E, ts = fun i ↦ (t.nodesOf[i]?.map fun nd ↦ ρ (ofEE nd)).getD 0 := ⟨_, rfl⟩
  have hts : ∀ i nd, t.nodesOf[i]? = some nd → ts i = ρ (ofEE nd) := fun i nd hi ↦ by
    rw [htsdef]
    simp only [hi, Option.map_some, Option.getD_some]
  simp only [nodesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  have hnodes : ∀ i < t.nodesOf.length, ∃ ba : Bool × EE, nodeArg t.nodesOf i = some ba ∧
      (comp (lineC [0, -1]) t.nodesOf (ksOf (lineC [0, -1]) t) i ba.2).isSome = true ∧
      belowE t.nodesOf i ba.2 = true := by
    intro i hi
    have := hall i hi
    rcases hna : nodeArg t.nodesOf i with _ | ⟨b, a'⟩
    · rw [hna] at this; cases this
    · rw [hna] at this
      simp only [Bool.and_eq_true] at this
      exact ⟨(b, a'), rfl, this.1, this.2⟩
  have hexp : ∀ i b, t.nodesOf[i]? = some (EE.exp b) →
      (ts i)′ = (evN [0, -1] x ts t.nodesOf b)′ * ts i ∧ ts i ≠ 0 := by
    intro i b hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (true, b) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evN_eq_val x ρ t.nodesOf ts hts i b h1.2, hts i _ hi]
    exact hR.2.1 (ofEE b) (hsub1 (EE.exp b) (List.mem_of_getElem? hi))
  have hlog : ∀ i b, t.nodesOf[i]? = some (EE.log b) →
      (ts i)′ = (evN [0, -1] x ts t.nodesOf b)′ / evN [0, -1] x ts t.nodesOf b := by
    intro i b hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (false, b) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evN_eq_val x ρ t.nodesOf ts hts i b h1.2, hts i _ hi]
    exact (hR.2.2.1 (ofEE b) (hsub1 (EE.log b) (List.mem_of_getElem? hi))).1
  obtain ⟨T, hTn, hSx, hSy, hTts⟩ :=
    natTower_aux [0, -1] t x ts hx hc hnodes hexp hlog t.nodesOf.length le_rfl
  have hev : ∀ b : EE, belowE t.nodesOf t.nodesOf.length b = true →
      evE (lineC [0, -1]) T t.nodesOf b = val x ρ (ofEE b) := fun b hb ↦ by
    rw [evE_eq_evN [0, -1] t x ts T t.nodesOf.length hSx hSy
      (fun i hi ↦ by rw [hTts i, if_pos hi]) b hb, evN_eq_val x ρ t.nodesOf ts hts _ b hb]
  have hθ : ρ (.root n a) ^ n = evE (lineC [0, -1]) T t.nodesOf ae := by
    rw [hev ae hbA, ofEE_toEEt a ae hae]
    exact hR.1 n a hroot
  have hval : evS T t.nodesOf (ρ (.root n a)) s = val x ρ e :=
    evS_eq_val x ρ T t.nodesOf hSx hev (.root n a) e s hs hbS
  have hgen : ∀ z : E,
      z ∈ IntermediateField.adjoin (T.F t.nodesOf.length) {ρ (.root n a)} := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {u | u ∈ e.nodes})) := hG z
    have hF : ∀ w : E, w ∈ T.F t.nodesOf.length →
        w ∈ (IntermediateField.adjoin (T.F t.nodesOf.length) {ρ (.root n a)}).toSubfield :=
      fun w hw ↦ (IntermediateField.adjoin (T.F t.nodesOf.length)
        {ρ (.root n a)}).algebraMap_mem ⟨w, hw⟩
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | hwx | ⟨u, hu, rfl⟩)
    · apply hF
      have hk : (algebraMap Kc E k)′ = 0 := by rw [deriv_algebraMap, hC, map_zero]
      exact (T.F t.nodesOf.length).algebraMap_mem (⟨algebraMap Kc E k, hk⟩ : constants E)
    · apply hF
      rw [hwx, ← hSx]
      exact T.F_mono (Nat.zero_le _)
        ((((constants E)⟮T.S.x⟯⟮T.S.y⟯)).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩)
    · rcases hsub2 u hu with rfl | hmem
      · exact IntermediateField.subset_adjoin _ _ rfl
      · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
        apply hF
        have := T.F_mono (show i + 1 ≤ t.nodesOf.length by omega) (T.ts_mem i)
        rwa [hTts i, if_pos hi, hts i _ (List.getElem?_eq_getElem hi)] at this
  exact ⟨T, hTn, hθ, hval, hgen⟩

/-- **A root over a tower of exponentials and logarithms over `ℚ(x)`** (`√(log x)`,
`∛(log x)/x`): the node `root n a`, whose radicand and whose coefficients are expressions in
`x`, exponentials and logarithms without a root; the decision `frontRootAuto` at the bound
`N`. -/
def runRootTower (n : ℕ) (a : UE) (N : ℕ) (e : UE) : Option Bool :=
  (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
    if towerOK n a e ae s (raE n ae s) then frontRootAuto (lineC [0, -1]) n ae s N else none

theorem runRootTower_spec (n : ℕ) (a : UE) (N : ℕ) (e : UE) (ans : Bool)
    (h : runRootTower n a N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootTower at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontRootAuto_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s N ans h T hTn
    (ρ (.root n a)) hθ hgen
  rw [← hval]
  exact key.symm.trans ⟨fun h' ↦ h', fun h' ↦ h'⟩

/-- **A square root over a tower of exponentials and logarithms** (`x √(eˣ + 1)`): the
decision `frontSqrtAuto` with the primes `ps`, the bounds `bound`, `r`, `N`. -/
def runSqrtTower (a : UE) (ps : List ℕ) (bound r N : ℕ) (e : UE) : Option Bool :=
  (toEEt a).bind fun ae ↦ (toSEr (.root 2 a) e).bind fun s ↦
    if towerOK 2 a e ae s (saE ae s) then
      frontSqrtAuto (lineC [0, -1]) ae s ps bound (fun _ ↦ r) N
    else none

theorem runSqrtTower_spec (a : UE) (ps : List ℕ) (bound r N : ℕ) (e : UE) (ans : Bool)
    (h : runSqrtTower a ps bound r N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtTower at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 a e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtAuto_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae s ps bound
    (fun _ ↦ r) N ans h T hTn (ρ (.root 2 a)) hθ hgen
  rw [← hval]
  exact key.symm.trans ⟨fun h' ↦ h', fun h' ↦ h'⟩

/-! ### A root over a tower, with poles; cube, fourth and sixth roots over `ℚ(ζₙ)` -/

instance lineLit : Fact (Irreducible (toPoly (fKc ([[0, -1], [1]] : Sup.BPoly ℚ)))) :=
  ⟨fKc_irr_linear [0, -1]⟩

lemma monic_of_last_one (M : CPoly ℚ) (h : M.getD (M.length - 1) 0 = 1) :
    (toPoly M).Monic := by
  have hne : M.getD (M.length - 1) 0 ≠ 0 := by rw [h]; exact one_ne_zero
  rw [Polynomial.Monic, Polynomial.leadingCoeff, Sup.natDegree_of_last hne, coeff_toPoly, h]

lemma liftIrrLine (M : CPoly ℚ) (h1 : M.getD (M.length - 1) 0 = 1)
    (hi : Kron.irredQ M = true) (m : ℕ) :
    Irreducible (toPoly (liftQ (lineC [0, -1]) m M)) :=
  liftQ_irr_linear [0, -1] M (monic_of_last_one M h1) (Kron.irredQ_sound M hi) m

instance lineM3 (m : ℕ) : Fact (Irreducible (toPoly (liftQ (lineC [0, -1]) m [1, 1, 1]))) :=
  ⟨liftIrrLine [1, 1, 1] rfl (by decide +kernel) m⟩
instance lineM4 (m : ℕ) : Fact (Irreducible (toPoly (liftQ (lineC [0, -1]) m [1, 0, 1]))) :=
  ⟨liftIrrLine [1, 0, 1] rfl (by decide +kernel) m⟩
instance lineM6 (m : ℕ) : Fact (Irreducible (toPoly (liftQ (lineC [0, -1]) m [1, -1, 1]))) :=
  ⟨liftIrrLine [1, -1, 1] rfl (by decide +kernel) m⟩
instance lineC3 (m : ℕ) : Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m 3))) :=
  ⟨cycK_irr_linear [0, -1] m 3 (by norm_num)⟩
instance lineC4 (m : ℕ) : Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m 4))) :=
  ⟨cycK_irr_linear [0, -1] m 4 (by norm_num)⟩
instance lineC6 (m : ℕ) : Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m 6))) :=
  ⟨cycK_irr_linear [0, -1] m 6 (by norm_num)⟩

/-- **A square root over a tower, with poles** (`1/(1 + √(log x))`): the decision
`frontSqrtAutoP` with the poles `cs` of the coefficient of the root. -/
def runSqrtTowerP (a : UE) (cs : List EE) (ps : List ℕ) (bound r N : ℕ) (e : UE) :
    Option Bool :=
  (toEEt a).bind fun ae ↦ (toSEr (.root 2 a) e).bind fun s ↦
    if towerOK 2 a e ae s (sapE ae s cs) then
      frontSqrtAutoP (lineC [0, -1]) ae s cs ps bound (fun _ ↦ r) N
    else none

theorem runSqrtTowerP_spec (a : UE) (cs : List EE) (ps : List ℕ) (bound r N : ℕ) (e : UE)
    (ans : Bool) (h : runSqrtTowerP a cs ps bound r N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtTowerP at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 a e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtAutoP_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae s cs ps bound
    (fun _ ↦ r) N ans h T hTn (ρ (.root 2 a)) hθ hgen
  rw [← hval]
  exact key.symm.trans ⟨fun h' ↦ h', fun h' ↦ h'⟩

/-- The decision `frontRootAutoX` over `ℚ(ζₙ)`, `n = 3, 4, 6`. -/
def rootXrun (n : ℕ) (ae : EE) (s : SE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (N : ℕ) : Option Bool :=
  if n = 3 then
    frontRootAutoX (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s pls gss [7, 13, 19, 31, 37, 43] 30
      (fun _ ↦ 2) N
  else if n = 4 then
    frontRootAutoX (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s pls gss [5, 13, 17, 29, 37, 41] 30
      (fun _ ↦ 2) N
  else if n = 6 then
    frontRootAutoX (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s pls gss [7, 13, 19, 31, 37, 43] 30
      (fun _ ↦ 2) N
  else none

/-- The decision `frontRootAutoP` over `ℚ(ζₙ)`, `n = 3, 4, 6`. -/
def rootPrun (n : ℕ) (ae : EE) (s : SE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (N : ℕ) : Option Bool :=
  if n = 3 then
    frontRootAutoP (lineC [0, -1]) [1, 1, 1] 3 [0, 1] ae s pls gss [7, 13, 19, 31, 37, 43] 30
      (fun _ ↦ 2) N
  else if n = 4 then
    frontRootAutoP (lineC [0, -1]) [1, 0, 1] 4 [0, 1] ae s pls gss [5, 13, 17, 29, 37, 41] 30
      (fun _ ↦ 2) N
  else if n = 6 then
    frontRootAutoP (lineC [0, -1]) [1, -1, 1] 6 [0, 1] ae s pls gss [7, 13, 19, 31, 37, 43] 30
      (fun _ ↦ 2) N
  else none

/-- **A cube, fourth or sixth root over a tower** (`∛(eˣ + 1)`, `1/(1 + ∛(log x))`): the
decisions over `ℚ(ζₙ)`, with the poles `pls` and the residue data `gss`; `useP`: the decision
`frontRootAutoP` (the top generator a logarithm), otherwise `frontRootAutoX`. -/
def runRootTowerX (useP : Bool) (n : ℕ) (a : UE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (N : ℕ) (e : UE) : Option Bool :=
  (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
    if towerOK n a e ae s (rapE n ae s pls) then
      if useP then rootPrun n ae s pls gss N else rootXrun n ae s pls gss N
    else none

theorem runRootTowerX_spec (useP : Bool) (n : ℕ) (a : UE) (pls : List (List EE))
    (gss : List (List (CPoly ℚ))) (N : ℕ) (e : UE)
    (ans : Bool) (h : runRootTowerX useP n a pls gss N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootTowerX at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok hP
  · obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
    rw [← hval]
    unfold rootPrun at h
    split_ifs at h with h3 h4 h6
    · have hrun := h
      subst h3
      exact (frontRootAutoP_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
        ae s pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 3 a)) hθ hgen).symm
    · have hrun := h
      subst h4
      exact (frontRootAutoP_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
        ae s pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 4 a)) hθ hgen).symm
    · have hrun := h
      subst h6
      exact (frontRootAutoP_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
        ae s pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 6 a)) hθ hgen).symm
  · obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
    rw [← hval]
    unfold rootXrun at h
    split_ifs at h with h3 h4 h6
    · have hrun := h
      subst h3
      exact (frontRootAutoX_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 1, 1] 3 [0, 1]
        ae s pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 3 a)) hθ hgen).symm
    · have hrun := h
      subst h4
      exact (frontRootAutoX_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, 0, 1] 4 [0, 1]
        ae s pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 4 a)) hθ hgen).symm
    · have hrun := h
      subst h6
      exact (frontRootAutoX_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) [1, -1, 1] 6 [0, 1]
        ae s pls gss _ 30 (fun _ ↦ 2) N ans hrun T hTn (ρ (.root 6 a)) hθ hgen).symm

/-! ### The total decision for two square roots -/

/-- **The total decision for two square roots** (`biquadTotal`). -/
def runBiquadT (a₁ a₂ : UE) (cc g : CPoly ℚ) (cs₁ cs₂ cs₃ : List KumCert) (e : UE) :
    Option Bool :=
  if nodesIn e [.root 2 a₁, .root 2 a₂] then
    (polyOf a₁).bind fun a ↦ (polyOf a₂).bind fun b ↦
      (toME (.root 2 a₁) (.root 2 a₂) e).bind fun t ↦
        biquadTotal cs₁ cs₂ cs₃ (trim a) (trim b) cc g t
  else none

theorem runBiquadT_spec (a₁ a₂ : UE) (cc g : CPoly ℚ) (cs₁ cs₂ cs₃ : List KumCert) (e : UE)
    (ans : Bool) (h : runBiquadT a₁ a₂ cc g cs₁ cs₂ cs₃ e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runBiquadT at h
  split_ifs at h with hN
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hy₁ : ρ (.root 2 a₁) ^ 2 = aeval x (toPoly (trim a)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₁ (hmem _ (by simp))).trans (polyOf_val x ρ a₁ a ha)
  have hy₂ : ρ (.root 2 a₂) ^ 2 = aeval x (toPoly (trim b)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₂ (hmem _ (by simp))).trans (polyOf_val x ρ a₂ b hb)
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root 2 a₁), ρ (.root 2 a₂)} : Set E) :=
    gen_mono hG [.root 2 a₁, .root 2 a₂] hsub _ (Or.inl rfl) (fun s hs ↦ by
      rcases List.mem_pair.mp hs with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  have hv := toME_val x ρ (.root 2 a₁) (.root 2 a₂)
    (fun i ↦ if i = 0 then x else if i = 1 then ρ (.root 2 a₁) else ρ (.root 2 a₂))
    rfl rfl rfl e t ht
  rw [← hv]
  exact biquadTotal_spec cs₁ cs₂ cs₃ (trim a) (trim b) cc g t ans h hC hconst x _ _ hx hy₁ hy₂
    hgen _ rfl rfl rfl

/-! ### Exponentials and logarithms over one root of a squarefree polynomial -/

namespace UE

/-- The tree in `x`, `y` (the node `r`), `exp`, `log`. -/
def toEEr (r : UE) : UE → Option EE
  | .x => some EE.x
  | .cst q => some (EE.cst q)
  | .add a b => (toEEr r a).bind fun a' ↦ (toEEr r b).bind fun b' ↦ some (EE.add a' b')
  | .mul a b => (toEEr r a).bind fun a' ↦ (toEEr r b).bind fun b' ↦ some (EE.mul a' b')
  | .neg a => (toEEr r a).bind fun a' ↦ some (EE.neg a')
  | .inv a => (toEEr r a).bind fun a' ↦ some (EE.inv a')
  | .root n a => if UE.root n a = r then some EE.y else none
  | .exp a => (toEEr r a).bind fun a' ↦ some (EE.exp a')
  | .log a => (toEEr r a).bind fun a' ↦ some (EE.log a')
  | .atan _ => none

/-- The expression of a tree in `x`, `y`, `exp`, `log`, `y` being the node `r`. -/
def ofEEr (r : UE) : EE → UE
  | EE.x => .x
  | EE.y => r
  | EE.cst c => .cst c
  | EE.add a b => .add (ofEEr r a) (ofEEr r b)
  | EE.mul a b => .mul (ofEEr r a) (ofEEr r b)
  | EE.neg a => .neg (ofEEr r a)
  | EE.inv a => .inv (ofEEr r a)
  | EE.exp a => .exp (ofEEr r a)
  | EE.log a => .log (ofEEr r a)

lemma ofEEr_toEEr (r : UE) : ∀ (e : UE) (t : EE), toEEr r e = some t → ofEEr r t = e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEEr, ofEEr_toEEr r a a' h₁, ofEEr_toEEr r b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEEr, ofEEr_toEEr r a a' h₁, ofEEr_toEEr r b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEEr, ofEEr_toEEr r a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEEr, ofEEr_toEEr r a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = r
    · rw [toEEr, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ofEEr, hr]
    · rw [toEEr, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEEr, ofEEr_toEEr r a a' h₁]
  | .log a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ofEEr, ofEEr_toEEr r a a' h₁]
  | .atan _, t, h => by cases h

/-- The value of a tree in `x`, `y`, `exp`, `log` whose nodes have the values given by `ρ` is
the value of its expression. -/
lemma evNy_eq_val {E : Type*} [Field E] [Differential E] [CharZero E] (x : E) (ρ : UE → E)
    (n : ℕ) (a₀ : UE) (nodes : List EE) (ts : ℕ → E)
    (hts : ∀ i nd, nodes[i]? = some nd → ts i = ρ (ofEEr (.root n a₀) nd)) (k : ℕ) :
    ∀ a : EE, belowE nodes k a = true →
      evNy x (ρ (.root n a₀)) ts nodes a = val x ρ (ofEEr (.root n a₀) a)
  | EE.x, _ => rfl
  | EE.y, _ => rfl
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    rw [evNy, ofEEr, val, evNy_eq_val x ρ n a₀ nodes ts hts k a h.1,
      evNy_eq_val x ρ n a₀ nodes ts hts k b h.2]
  | EE.mul a b, h => by
    simp only [belowE, Bool.and_eq_true] at h
    rw [evNy, ofEEr, val, evNy_eq_val x ρ n a₀ nodes ts hts k a h.1,
      evNy_eq_val x ρ n a₀ nodes ts hts k b h.2]
  | EE.neg a, h => by
    simp only [belowE] at h
    rw [evNy, ofEEr, val, evNy_eq_val x ρ n a₀ nodes ts hts k a h]
  | EE.inv a, h => by
    simp only [belowE] at h
    rw [evNy, ofEEr, val, evNy_eq_val x ρ n a₀ nodes ts hts k a h]
  | EE.exp a, h => by
    simp only [belowE] at h
    simp only [evNy]
    cases hi : nodes.idxOf? (EE.exp a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      exact hts i _ (by rw [List.getElem?_eq_getElem hlt, hget])
  | EE.log a, h => by
    simp only [belowE] at h
    simp only [evNy]
    cases hi : nodes.idxOf? (EE.log a) with
    | none => rw [hi] at h; cases h
    | some i =>
      obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
      exact hts i _ (by rw [List.getElem?_eq_getElem hlt, hget])

/-- **The check of the nodes** of a tree `t` over `yⁿ = p` read from `e`: the check `nodesOKc`
of the tree; the nodes of the tree are nodes of the expression; the nodes of the expression are
the root and the nodes of the tree. -/
def radTowerOK (n : ℕ) (a : UE) (p : CPoly ℚ) (e : UE) (t : EE) : Bool :=
  nodesOKc (kumC n p) t && t.nodesOf.all (fun nd ↦ decide (ofEEr (.root n a) nd ∈ e.nodes)) &&
    e.nodes.all (fun s ↦ decide (s = .root n a ∨ s ∈ t.nodesOf.map (ofEEr (.root n a)))) &&
    decide (UE.root n a ∈ e.nodes)

end UE

/-- The natural data of the tree `t` over `yⁿ = p`, from the data of the expression `e`. -/
theorem radTower_nat (n : ℕ) (a : UE) (p : CPoly ℚ) (e : UE) (t : EE)
    (ht : toEEr (.root n a) e = some t) (hok : radTowerOK n a p e t = true)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ∃ ts : ℕ → E, evNy x (ρ (.root n a)) ts t.nodesOf t = val x ρ e ∧
      (∀ i b, t.nodesOf[i]? = some (EE.exp b) →
        (ts i)′ = (evNy x (ρ (.root n a)) ts t.nodesOf b)′ * ts i ∧ ts i ≠ 0) ∧
      (∀ i b, t.nodesOf[i]? = some (EE.log b) →
        (ts i)′ = (evNy x (ρ (.root n a)) ts t.nodesOf b)′ /
          evNy x (ρ (.root n a)) ts t.nodesOf b) ∧
      ∀ z : E, z ∈ IntermediateField.adjoin Kc
        (insert x (insert (ρ (.root n a)) (ts '' Set.Iio t.nodesOf.length))) := by
  simp only [radTowerOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hno, hsub1⟩, hsub2⟩, -⟩ := hok
  have hofe : ofEEr (.root n a) t = e := ofEEr_toEEr _ e t ht
  obtain ⟨ts, htsdef⟩ : ∃ ts : ℕ → E,
      ts = fun i ↦ (t.nodesOf[i]?.map fun nd ↦ ρ (ofEEr (.root n a) nd)).getD 0 := ⟨_, rfl⟩
  have hts : ∀ i nd, t.nodesOf[i]? = some nd → ts i = ρ (ofEEr (.root n a) nd) :=
    fun i nd hi ↦ by
      rw [htsdef]
      simp only [hi, Option.map_some, Option.getD_some]
  simp only [nodesOKc, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hno
  obtain ⟨hbe, hall⟩ := hno
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · rw [evNy_eq_val x ρ n a t.nodesOf ts hts _ t hbe, hofe]
  · intro i b hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (true, b) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evNy_eq_val x ρ n a t.nodesOf ts hts i b h1.2, hts i _ hi]
    exact hR.2.1 (ofEEr (.root n a) b) (hsub1 (EE.exp b) (List.mem_of_getElem? hi))
  · intro i b hi
    have hlt : i < t.nodesOf.length := (List.getElem?_eq_some_iff.mp hi).1
    have hna : nodeArg t.nodesOf i = some (false, b) := by simp only [nodeArg, hi]
    have h1 := hall i hlt
    rw [hna] at h1
    simp only [Bool.and_eq_true] at h1
    rw [evNy_eq_val x ρ n a t.nodesOf ts hts i b h1.2, hts i _ hi]
    exact (hR.2.2.1 (ofEEr (.root n a) b) (hsub1 (EE.log b) (List.mem_of_getElem? hi))).1
  · intro z
    refine adjoin.mono Kc _ _ ?_ (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl rfl
    · rcases hsub2 s hs with rfl | hmem
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
        exact Or.inr (Or.inr ⟨i, hi, hts i _ (List.getElem?_eq_getElem hi)⟩)

/-- **Exponentials and logarithms over `yⁿ = p(x)`**: the total integrator `integrateKum`. No
certificate. -/
def runRadTower (n : ℕ) (a : UE) (e : UE) : Option Bool :=
  (polyOf a).bind fun p ↦ (toEEr (.root n a) e).bind fun t ↦
    if hk : kumOK n (trim p) = true then
      if h : frontOKc (kumC n (trim p)) t = true then
        if radTowerOK n a (trim p) e t then some (integrateKum n (trim p) hk t h).isSome
        else none
      else none
    else none

theorem runRadTower_spec (n : ℕ) (a : UE) (e : UE) (ans : Bool)
    (h : runRadTower n a e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRadTower at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hk hF hok
  obtain rfl := Option.some.inj h
  obtain ⟨ts, hval, hexp, hlog, hgen⟩ := radTower_nat n a (trim p) e t ht hok x ρ hR hG
  have hok' := hok
  simp only [radTowerOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨hno, -⟩, -⟩, hmem⟩ := hok'
  have hy : ρ (.root n a) ^ n = aeval x ((toPoly (trim p)).map (algebraMap ℚ Kc)) := by
    rw [aeval_map_algebraMap, toPoly_trim]
    exact (hR.1 n a hmem).trans (polyOf_val x ρ a p hp)
  rw [← hval]
  cases hw : integrateKum n (trim p) hk t hF with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact integrateKum_none_nat n (trim p) t x (ρ (.root n a)) ts hk hF hno hC hconst hx hy hexp
      hlog hgen hw
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact integrateKum_some_nat n (trim p) t x (ρ (.root n a)) ts hk hF hno hC hconst hx hy hexp
      hlog hgen w hw

/-! ### Any number of square roots -/

namespace UE

/-- The radicand of a square root, as a polynomial. -/
def radPoly : UE → Option (CPoly ℚ)
  | .root 2 a => (polyOf a).map trim
  | _ => none

/-- The radicands of a list of square roots. -/
def radPolys : List UE → Option (List (CPoly ℚ))
  | [] => some []
  | r :: rs => (radPoly r).bind fun p ↦ (radPolys rs).bind fun ps ↦ some (p :: ps)

/-- The expression over the atoms `0 ↦ x`, `i + 1 ↦` the `i`-th node of `rs`. -/
def toMEn (rs : List UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEn rs a).bind fun a' ↦ (toMEn rs b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEn rs a).bind fun a' ↦ (toMEn rs b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEn rs a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEn rs a).bind fun a' ↦ some (ME.inv a')
  | .root n a => (rs.idxOf? (.root n a)).map fun i ↦ ME.atom (i + 1)
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma radPolys_spec {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (rs : List UE) (as : List (CPoly ℚ)), radPolys rs = some as →
      (∀ n a, UE.root n a ∈ rs → ρ (.root n a) ^ n = val x ρ a) →
      ∀ i < rs.length, ρ (rs.getD i (.cst 0)) ^ 2 = P x (as.getD i [1])
  | [], as, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r :: rs, as, h, hr, i, hi => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      -- `r` is a square root of a polynomial
      cases r with
      | root n a =>
        by_cases hn : n = 2
        · subst hn
          simp only [radPoly] at hp
          obtain ⟨p0, hp0, rfl⟩ := Option.map_eq_some_iff.mp hp
          have h1 := hr 2 a (List.mem_cons_self ..)
          rw [h1, polyOf_val x ρ a p0 hp0]
          unfold P
          rw [toPoly_trim]
        · exfalso
          unfold radPoly at hp
          split at hp
          · rename_i a' heq
            exact hn (UE.root.inj heq).1
          · cases hp
      | x => cases hp
      | cst q => cases hp
      | add a b => cases hp
      | mul a b => cases hp
      | neg a => cases hp
      | inv a => cases hp
      | exp a => cases hp
      | log a => cases hp
      | atan a => cases hp
    | succ i =>
      simp only [List.getD_cons_succ]
      exact radPolys_spec x ρ rs ps hps (fun n a ha ↦ hr n a (List.mem_cons_of_mem _ ha)) i
        (by simpa using hi)

lemma toMEn_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rs : List UE) (g : ℕ → E)
    (h0 : g 0 = x) (hg : ∀ i < rs.length, g (i + 1) = ρ (rs.getD i (.cst 0))) :
    ∀ (e : UE) (t : ME), toMEn rs e = some t → t.ev g = val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEn_val x ρ rs g h0 hg a a' h₁, toMEn_val x ρ rs g h0 hg b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEn_val x ρ rs g h0 hg a a' h₁, toMEn_val x ρ rs g h0 hg b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEn_val x ρ rs g h0 hg a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEn_val x ρ rs g h0 hg a a' h₁]
  | .root n a, t, h => by
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
    rw [ME.ev, val, hg i hlt]
    congr 1
    rw [List.getD_eq_getElem _ _ hlt, hget]
  | .exp _, t, h => by cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

end UE

/-- **Any number of square roots**: the nodes are the square roots `rs` of polynomials; `tbl`
gives, for a list `S` of indices, `(g, c)` with `g² c = ∏_{i∈S} a_i`, `c` squarefree; `Rs S`
decides the component of `S` on `y² = c`. -/
def runMulti (Rs : List ℕ → CPoly ℚ → EE → Option Bool) (rs : List UE)
    (tbl : List (List ℕ × CPoly ℚ × CPoly ℚ)) (e : UE) : Option Bool :=
  if nodesIn e rs then
    (radPolys rs).bind fun as ↦ (toMEn rs e).bind fun t ↦ multiRun Rs as rs.length tbl t
  else none

theorem runMulti_spec (Rs : List ℕ → CPoly ℚ → EE → Option Bool)
    (hRs : ∀ S, RawSound.{u} (Rs S)) (rs : List UE)
    (tbl : List (List ℕ × CPoly ℚ × CPoly ℚ)) (e : UE) (ans : Bool)
    (h : runMulti Rs rs tbl e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runMulti at h
  split_ifs at h with hN
  obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ys, hys⟩ : ∃ ys : ℕ → E, ys = fun i ↦ ρ (rs.getD i (.cst 0)) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → E, g = fun i ↦ if i = 0 then x else ys (i - 1) := ⟨_, rfl⟩
  have g0 : g 0 = x := by rw [hgdef]; rfl
  have gi : ∀ i, g (i + 1) = ys i := fun i ↦ by rw [hgdef]; simp
  have hy : ∀ i < rs.length, ys i ^ 2 = aeval x (toPoly (as.getD i [1])) := fun i hi ↦ by
    rw [hys]
    exact radPolys_spec x ρ rs as has (fun n a ha ↦ hR.1 n a (hmem _ ha)) i hi
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x} ∪ ys '' {i | i < rs.length}) :=
    gen_mono hG rs hsub _ (Or.inl rfl) (fun s hs ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      refine Or.inr ⟨i, hi, ?_⟩
      rw [hys]
      simp only
      rw [List.getD_eq_getElem _ _ hi])
  rw [← toMEn_val x ρ rs g g0 (fun i _ ↦ by rw [gi, hys]) e t ht]
  exact multi_spec Rs hRs as rs.length tbl t ans h hC hconst x ys hx hy hgen g g0
    (fun i _ ↦ gi i)

/-! ### The certificates and the one statement -/

/-- **Certificates** for an expression: `line`, `rat`, `radTower` need none; `single` is a
reduction to one curve with a decision on it; `biquad`, `biquadT` are for two square roots.
`line`, `rat`, `radTower`, `single _ (.total _)`, `biquadT`, `multiT` are total on their classes
(`UCert.cls`, `uRun_total`): their lists of certificates change the running time only. -/
inductive UCert
  | line
  | rat
  | radTower (n : ℕ) (a : UE)
  | single (pk : Prep) (d : Dec)
  | biquad (a₁ a₂ : UE) (cc g : CPoly ℚ) (c₁ c₂ c₃ : Option KumCert)
  | biquadT (a₁ a₂ : UE) (cc g : CPoly ℚ) (cs₁ cs₂ cs₃ : List KumCert)
  | multi (rs : List UE) (tbl : List (List ℕ × CPoly ℚ × CPoly ℚ))
      (cs : List (List ℕ × KumCert))
  | multiT (rs : List UE) (tbl : List (List ℕ × CPoly ℚ × CPoly ℚ))
      (css : List (List ℕ × List KumCert))
  | rootTower (n : ℕ) (a : UE) (N : ℕ)
  | sqrtTower (a : UE) (ps : List ℕ) (bound r N : ℕ)
  | sqrtTowerP (a : UE) (cs : List EE) (ps : List ℕ) (bound r N : ℕ)
  | rootTowerX (useP : Bool) (n : ℕ) (a : UE) (pls : List (List EE))
      (gss : List (List (CPoly ℚ))) (N : ℕ)

/-- **The run of a certificate on an expression.** -/
def uRun : UCert → UE → Option Bool
  | .line, e => runLine e
  | .rat, e => runRat e
  | .radTower n a, e => runRadTower n a e
  | .single pk d, e => pk.run d.R e
  | .biquad a₁ a₂ cc g c₁ c₂ c₃, e => runBiquad a₁ a₂ cc g c₁ c₂ c₃ e
  | .biquadT a₁ a₂ cc g cs₁ cs₂ cs₃, e => runBiquadT a₁ a₂ cc g cs₁ cs₂ cs₃ e
  | .multi rs tbl cs, e => runMulti (fun S ↦ certR (cs.lookup S)) rs tbl e
  | .multiT rs tbl css, e => runMulti (fun S ↦ totalR ((css.lookup S).getD [])) rs tbl e
  | .rootTower n a N, e => runRootTower n a N e
  | .sqrtTower a ps bound r N, e => runSqrtTower a ps bound r N e
  | .sqrtTowerP a cs ps bound r N, e => runSqrtTowerP a cs ps bound r N e
  | .rootTowerX useP n a pls gss N, e => runRootTowerX useP n a pls gss N e

/-- **One statement.** An answer of `uRun c e` is the decision for the value of `e`: in every
differential field `E` with constants `Kc`, `x′ = 1`, in which `ρ` realizes the nodes of `e` and
which is generated over `Kc` by `x` and the values of these nodes, `⟦e⟧` has an elementary
integral iff the answer is `true`. -/
theorem uRun_spec (c : UCert) (e : UE) (ans : Bool) (h : uRun c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  cases c with
  | line => exact runLine_spec e ans h hC x ρ hx hR hG
  | rat => exact runRat_spec e ans h hC x ρ hx
  | radTower n a => exact runRadTower_spec n a e ans h hC hconst x ρ hx hR hG
  | single pk d => exact Prep.run_spec d.R d.sound pk e ans h hC hconst x ρ hx hR hG
  | biquad a₁ a₂ cc g c₁ c₂ c₃ =>
    exact runBiquad_spec a₁ a₂ cc g c₁ c₂ c₃ e ans h hC hconst x ρ hx hR hG
  | biquadT a₁ a₂ cc g cs₁ cs₂ cs₃ =>
    exact runBiquadT_spec a₁ a₂ cc g cs₁ cs₂ cs₃ e ans h hC hconst x ρ hx hR hG
  | multi rs tbl cs =>
    exact runMulti_spec _ (fun S ↦ rawSound_cert (cs.lookup S)) rs tbl e ans h hC hconst x ρ hx
      hR hG
  | multiT rs tbl css =>
    exact runMulti_spec _ (fun S ↦ rawSound_total ((css.lookup S).getD [])) rs tbl e ans h hC
      hconst x ρ hx hR hG
  | rootTower n a N =>
    exact runRootTower_spec n a N e ans h hC x ρ hx hR hG
  | sqrtTower a ps bound r N =>
    exact runSqrtTower_spec a ps bound r N e ans h hC x ρ hx hR hG
  | sqrtTowerP a cs ps bound r N =>
    exact runSqrtTowerP_spec a cs ps bound r N e ans h hC x ρ hx hR hG
  | rootTowerX useP n a pls gss N =>
    exact runRootTowerX_spec useP n a pls gss N e ans h hC x ρ hx hR hG

/-! ### The classes on which the decision is total -/

/-- **The class of a total certificate**: a decidable check on the expression (`false` for the
certificates that may give no answer). -/
def UCert.cls : UCert → UE → Bool
  | .line, e =>
    match toEEt e with
    | some t => frontOK [0, -1] t && lineOK e t
    | none => false
  | .rat, e => (ratOf e).isSome
  | .radTower n a, e =>
    match polyOf a, toEEr (.root n a) e with
    | some p, some t =>
      kumOK n (trim p) && frontOKc (kumC n (trim p)) t && radTowerOK n a (trim p) e t
    | _, _ => false
  | .single pk (.total _), e => (pk.run dryRN e).isSome
  | .single _ (.cert _), _ => false
  | .biquadT a₁ a₂ cc g _ _ _, e =>
    nodesIn e [.root 2 a₁, .root 2 a₂] &&
      match polyOf a₁, polyOf a₂, toME (.root 2 a₁) (.root 2 a₂) e with
      | some a, some b, some t => biquadClass (trim a) (trim b) cc g t
      | _, _, _ => false
  | .biquad _ _ _ _ _ _ _, _ => false
  | .multi _ _ _, _ => false
  | .multiT rs tbl _, e =>
    nodesIn e rs &&
      match radPolys rs, toMEn rs e with
      | some as, some t => multiClass as rs.length tbl t
      | _, _ => false
  | .rootTower _ _ _, _ => false
  | .sqrtTower _ _ _ _ _, _ => false
  | .sqrtTowerP _ _ _ _ _ _, _ => false
  | .rootTowerX _ _ _ _ _ _, _ => false

/-- **Totality**: on its class, a total certificate gives an answer — a terminating program
whose answer is the decision (`uRun_spec`). -/
theorem uRun_total (c : UCert) (e : UE) (h : c.cls e = true) : (uRun c e).isSome = true := by
  cases c with
  | line =>
    simp only [UCert.cls] at h
    rcases ht : toEEt e with _ | t
    · rw [ht] at h; cases h
    · rw [ht] at h
      simp only [Bool.and_eq_true] at h
      simp only [uRun, runLine, ht, Option.bind_some, dif_pos h.1, if_pos h.2, Option.isSome_some]
  | rat =>
    simp only [UCert.cls] at h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    simp only [uRun, runRat, hp, Option.map_some, Option.isSome_some]
  | radTower n a =>
    simp only [UCert.cls] at h
    rcases hp : polyOf a with _ | p
    · rw [hp] at h; cases h
    rcases ht : toEEr (.root n a) e with _ | t
    · rw [hp, ht] at h; cases h
    rw [hp, ht] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hk, hF⟩, hok⟩ := h
    simp only [uRun, runRadTower, hp, ht, Option.bind_some, dif_pos hk, dif_pos hF, if_pos hok,
      Option.isSome_some]
  | single pk d =>
    cases d with
    | cert c => cases h
    | total cs =>
      exact Prep.run_isSome_mono dryRN (totalRN cs) (dryRN_total cs) pk e h
  | biquadT a₁ a₂ cc g cs₁ cs₂ cs₃ =>
    simp only [UCert.cls, Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rcases ha : polyOf a₁ with _ | a
    · rw [ha] at h; cases h
    rcases hb : polyOf a₂ with _ | b
    · rw [ha, hb] at h; cases h
    rcases ht : toME (.root 2 a₁) (.root 2 a₂) e with _ | t
    · rw [ha, hb, ht] at h; cases h
    rw [ha, hb, ht] at h
    simp only [uRun, runBiquadT, if_pos hN, ha, hb, ht, Option.bind_some]
    exact biquadTotal_isSome cs₁ cs₂ cs₃ (trim a) (trim b) cc g t h
  | biquad a₁ a₂ cc g c₁ c₂ c₃ => cases h
  | multi rs tbl cs => cases h
  | multiT rs tbl css =>
    simp only [UCert.cls, Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rcases has : radPolys rs with _ | as
    · rw [has] at h; cases h
    rcases ht : toMEn rs e with _ | t
    · rw [has, ht] at h; cases h
    rw [has, ht] at h
    simp only [uRun, runMulti, if_pos hN, has, ht, Option.bind_some]
    exact multiRun_total (fun S ↦ (css.lookup S).getD []) as rs.length tbl t h
  | rootTower n a N => cases h
  | sqrtTower a ps bound r N => cases h
  | sqrtTowerP a cs ps bound r N => cases h
  | rootTowerX useP n a pls gss N => cases h

/-! ### One function on expressions -/

/-- A node `exp a` or `log a`. -/
def UE.isExpLog : UE → Bool
  | .exp _ => true
  | .log _ => true
  | _ => false

/-- The certificates that need no search: the residue-free class and, for a square root of a
quadratic polynomial, the conics. -/
def baseCerts (n : ℕ) (p : CPoly ℚ) : List KumCert :=
  [KumCert.fast] ++
    (if n = 2 ∧ p.length = 3 then [KumCert.genus0 (p.getD 2 0) (p.getD 1 0) (p.getD 0 0)]
      else []) ++
    (if n = 2 then [KumCert.conic] else [])

namespace UE

/-- The expression over the atoms `0 ↦ x`, `1 ↦ atan u`. -/
def toMEat (u : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEat u a).bind fun a' ↦ (toMEat u b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEat u a).bind fun a' ↦ (toMEat u b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEat u a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEat u a).bind fun a' ↦ some (ME.inv a')
  | .atan a => if a = u then some (ME.atom 1) else none
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none

lemma toMEat_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (u : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ (.atan u)) :
    ∀ (e : UE) (t : ME), toMEat u e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEat_val x ρ u g h0 h1 a a' h₁, toMEat_val x ρ u g h0 h1 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEat_val x ρ u g h0 h1 a a' h₁, toMEat_val x ρ u g h0 h1 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEat_val x ρ u g h0 h1 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEat_val x ρ u g h0 h1 a a' h₁]
  | .atan a, t, h => by
    simp only [toMEat] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, heq, h1]
  | .root _ _, t, h => by cases h
  | .exp _, t, h => by cases h
  | .log _, t, h => by cases h

end UE

/-- A monic greatest common divisor (not verified: used to propose data that the runs check). -/
def gcdM (p q : CPoly ℚ) : CPoly ℚ :=
  let g := trim (egcd p q).1
  CPoly.smul (lead g)⁻¹ g

/-- Yun's loop: the factors `a₁, a₂, …` with `f = c ∏ aᵢⁱ` (not verified). -/
def yunAux : ℕ → CPoly ℚ → CPoly ℚ → List (CPoly ℚ)
  | 0, _, _ => []
  | fuel + 1, b, d =>
    if (trim b).length ≤ 1 then []
    else
      let a := gcdM b d
      let b' := trim (divMod b a).1
      a :: yunAux fuel b' (trim (CPoly.sub (trim (divMod d a).1) (CPoly.deriv b')))

/-- `(g, c)` with `g² c = f` and `c` squarefree (not verified; `sqCheck` checks it). -/
def sqSplit (f : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let f' := CPoly.deriv f
  let a0 := gcdM f f'
  let b := trim (divMod f a0).1
  let fs := yunAux f.length b (trim (CPoly.sub (trim (divMod f' a0).1) (CPoly.deriv b)))
  let g := (fs.zipIdx.foldl (fun (acc : CPoly ℚ) (ai : CPoly ℚ × ℕ) ↦
    (List.range ((ai.2 + 1) / 2)).foldl (fun acc' _ ↦ trim (CPoly.mul acc' ai.1)) acc) [1])
  (g, trim (divMod f (CPoly.mul g g)).1)

/-- The certificate for three or more square roots: the table of the squarefree parts of the
products of radicands, in the orders in which the run reads them. -/
def autoMulti (rs : List UE) : Option UCert :=
  (radPolys rs).map fun as ↦
    let k := rs.length
    let keys : List (List ℕ) :=
      ((List.range k).sublists.filter fun S ↦ !S.isEmpty) ++
        (List.range k).flatMap fun i ↦ ((List.range k).erase i).sublists.map fun S ↦ i :: S
    let tbl := keys.map fun S ↦ (S, sqSplit (prodP as S))
    .multiT rs tbl (tbl.map fun t ↦ (t.1, baseCerts 2 t.2.2))

/-- The certificate for two roots, one of a linear polynomial `αx + β` (the node `root k a₁`). -/
def autoLin (k : ℕ) (a₁ : UE) (n : ℕ) (rad : UE) : Option UCert :=
  (polyOf a₁).bind fun l ↦
    match trim l with
    | [β, α] =>
      (toME (.root k a₁) (.root n rad) rad).bind fun radM ↦
        (linRadP k α β radM).map fun P ↦
          .single (.linRad k a₁ n rad) (.total (baseCerts n P))
    | _ => none

/-- **The total certificate of an expression**, read from its nodes: no node, a rational
function; exponentials and logarithms only, the tower over `ℚ(x)`; one root of a polynomial or
of a rational function, the reductions `rad`, `ratRad`; one root with exponentials and
logarithms, `radTower`; two roots, one of a linear polynomial, the reduction `linRad`; two
square roots, `biquadT` with `g = gcd(a, b)` and `c = (a/g)(b/g)`; one root of `c qᵏ`, the
reduction `powRad` with `q` the squarefree part; three or more square roots,
`multiT` with the table of squarefree parts (`sqSplit`, Yun's algorithm, checked by the run). No search: the lists of
certificates are the fixed ones of `baseCerts`. -/
def uAuto (e : UE) : Option UCert :=
  match e.nodes.eraseDups with
  | [] => some .rat
  | [.root n a] =>
    match polyOf a with
    | some p =>
      if squarefreeCheck (trim p) then some (.single (.rad n a) (.total (baseCerts n (trim p))))
      else
        -- a radicand `c qᵏ` with `k` prime to `n`: the reduction `powRad` (checked by the run)
        let g := gcdM (trim p) (CPoly.deriv (trim p))
        let q0 := trim (divMod (trim p) g).1
        let q := CPoly.smul (lead q0)⁻¹ q0
        let k := ((trim p).length - 1) / (q.length - 1)
        let c := lead (trim p)
        match (List.range n).find? fun a' ↦ a' * k % n = 1 with
        | some a' =>
          some (.single (.powRad n a k a' ((a' * k - 1) / n) c q)
            (.total (baseCerts n (CPoly.smul (c ^ a') q))))
        | none => some (.single (.rad n a) (.total (baseCerts n (trim p))))
    | none =>
      (ratOf a).map fun ND ↦
        if 3 ≤ n ∧ (trim ND.2).length = 2 then
          .single (.ratSplit n a false) (.total [KumCert.fast])
        else if 3 ≤ n ∧ (trim ND.1).length = 2 then
          .single (.ratSplit n a true) (.total [KumCert.fast])
        else
          let p' := CPoly.mul (trim ND.1)
            ((List.range (n - 1)).foldl (fun acc _ ↦ CPoly.mul acc (trim ND.2)) [1])
          .single (.ratRad n a p') (.total (baseCerts n (trim p')))
  | [.root k a₁, .root n a₂] =>
    ((autoLin k a₁ n a₂).orElse fun _ ↦ autoLin n a₂ k a₁).orElse fun _ ↦
      if k = 2 ∧ n = 2 then
        (polyOf a₁).bind fun a ↦ (polyOf a₂).bind fun b ↦
          let g := trim (egcd (trim a) (trim b)).1
          let cc := trim (CPoly.mul (trim (divMod (trim a) g).1) (trim (divMod (trim b) g).1))
          some (.biquadT a₁ a₂ cc g (baseCerts 2 (trim a)) (baseCerts 2 (trim b))
            (baseCerts 2 cc))
      else none
  | ns =>
    if ns.all UE.isExpLog then some .line
    else if 3 ≤ ns.length ∧ (ns.all fun s ↦ (radPoly s).isSome) then autoMulti ns
    else match ns.filter fun s ↦ !s.isExpLog with
      | [.root n a] => some (.radTower n a)
      | _ => none

/-- **The decision of an expression**: a function of the expression alone. -/
def uDecide (e : UE) : Option Bool := (uAuto e).bind fun c ↦ uRun c e

/-- **`uDecide` is correct**: its answer is the decision for the value of `e`, in every
differential field generated over its constants by `x` and the values of the nodes of `e`. -/
theorem uDecide_spec (e : UE) (ans : Bool) (h : uDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecide at h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact uRun_spec c e ans h hC hconst x ρ hx hR hG

/-- **The class of `uDecide`**: the class of the total certificate that `uAuto` reads from the
expression. -/
def uClass (e : UE) : Bool :=
  match uAuto e with
  | some c => c.cls e
  | none => false

/-- **`uDecide` is total on its class**: a decidable class of expressions on which the function
terminates with "elementary" or "not elementary", correctly (`uDecide_spec`). -/
theorem uDecide_total (e : UE) (h : uClass e = true) : (uDecide e).isSome = true := by
  unfold uClass at h
  unfold uDecide
  rcases hc : uAuto e with _ | c
  · rw [hc] at h; cases h
  · rw [hc] at h
    rw [Option.bind_some]
    exact uRun_total c e h

/-! ### The decision with a search for certificates -/

/-- **The decision with a search.** `search` is any function that proposes certificates to a
continuation (of any result type) and returns one of its results; the first answer of a run of
`uRun` is the answer, and without one the answer is that of `uDecide`. The search changes the
running time only: `uDecideS_spec` and `uDecideS_total` hold for every `search`. -/
def uDecideS (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  match search {b : Bool // ∃ c, uRun c e = some b}
      (fun c ↦
        match h : uRun c e with
        | some b => some ⟨b, c, h⟩
        | none => none) with
  | some b => some b.1
  | none => uDecide e

/-- **`uDecideS` is correct, whatever the search.** -/
theorem uDecideS_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uDecideS search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideS at h
  split at h
  · next b _ =>
    obtain rfl := Option.some.inj h
    obtain ⟨c, hc⟩ := b.2
    exact uRun_spec c e _ hc hC hconst x ρ hx hR hG
  · exact uDecide_spec e ans h hC hconst x ρ hx hR hG

/-- **`uDecideS` is total on the class of `uDecide`, whatever the search.** -/
theorem uDecideS_total (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (h : uClass e = true) : (uDecideS search e).isSome = true := by
  unfold uDecideS
  split
  · rfl
  · exact uDecide_total e h

end Uni
