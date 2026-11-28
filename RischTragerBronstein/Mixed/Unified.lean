import RischTragerBronstein.Mixed.KumBiquad
import RischTragerBronstein.Mixed.KumRatRad
import RischTragerBronstein.Rational.IntegrableIn
import RischTragerBronstein.Mixed.FrontNatural
import RischTragerBronstein.Mixed.NatCurve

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

/-- **`ρ` realizes the nodes of `e`**: a root, an exponential, a logarithm of the value of the
argument. -/
def Realizes [Differential E] (x : E) (ρ : UE → E) (e : UE) : Prop :=
  (∀ n a, UE.root n a ∈ e.nodes → ρ (.root n a) ^ n = val x ρ a) ∧
  (∀ a, UE.exp a ∈ e.nodes → (ρ (.exp a))′ = (val x ρ a)′ * ρ (.exp a) ∧ ρ (.exp a) ≠ 0) ∧
  (∀ a, UE.log a ∈ e.nodes → (ρ (.log a))′ = (val x ρ a)′ / val x ρ a ∧ val x ρ a ≠ 0)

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

end Sem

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

/-! ### One root of a squarefree polynomial -/

/-- A certificate on `yⁿ = p(x)`, `y` the node `root n a`, `a` a polynomial expression. -/
def runRad (n : ℕ) (a : UE) (c : KumCert) (e : UE) : Option Bool :=
  if nodesIn e [.root n a] then
    (polyOf a).bind fun p ↦ (toEE (.root n a) e).bind fun t ↦
      if decide (0 < n) && squarefreeCheck (trim p) && decide (1 < (trim (trim p)).length) &&
          t.nf then
        c.run n (trim p) t
      else none
  else none

theorem runRad_spec (n : ℕ) (a : UE) (c : KumCert) (e : UE) (ans : Bool)
    (h : runRad n a c e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRad at h
  split_ifs at h with hN
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsq⟩, hlen⟩, hnf⟩ := hok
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
  exact KumCert.sound_raw c n (trim p) t ans hn hsq hlen hnf h hC hconst x _ hx hy hgen

/-! ### One root of a rational function -/

/-- A certificate on `vⁿ = N D^{n-1}` for `y = ⁿ√(N/D)`, `y` the node `root n a`. -/
def runRatRad (n : ℕ) (a : UE) (p' : CPoly ℚ) (c : KumCert) (e : UE) : Option Bool :=
  if nodesIn e [.root n a] then
    (ratOf a).bind fun ND ↦ (toEE (.root n a) e).bind fun t ↦
      ratRadRun c n (trim ND.1) (trim ND.2) p' t
  else none

theorem runRatRad_spec (n : ℕ) (a : UE) (p' : CPoly ℚ) (c : KumCert) (e : UE) (ans : Bool)
    (h : runRatRad n a p' c e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRatRad at h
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
  exact ratRad_spec c n (trim ND.1) (trim ND.2) p' t ans h hC hconst x _ hx hy hgen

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

/-! ### A root of a linear polynomial and a root of a polynomial in `x` and that root -/

/-- A certificate in the variable `u = ᵏ√(αx + β)` (the node `root k a₁`), for `y` the node
`root n rad`, `rad` an expression in `x` and `u`. -/
def runLinRad (k : ℕ) (a₁ : UE) (n : ℕ) (rad : UE) (c : KumCert) (e : UE) : Option Bool :=
  if nodesIn e [.root k a₁, .root n rad] then
    (polyOf a₁).bind fun l ↦
      match trim l with
      | [β, α] =>
        if α = 0 then none
        else
          (toME (.root k a₁) (.root n rad) rad).bind fun radM ↦
            (toME (.root k a₁) (.root n rad) e).bind fun t ↦ linRadRun c k n α β radM t
      | _ => none
  else none

theorem runLinRad_spec (k : ℕ) (a₁ : UE) (n : ℕ) (rad : UE) (c : KumCert) (e : UE)
    (ans : Bool) (h : runLinRad k a₁ n rad c e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runLinRad at h
  split_ifs at h with hN
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  split at h
  · rename_i β α hβα
    split_ifs at h with hα
    obtain ⟨radM, hradM, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gg, hgg⟩ : ∃ gg : ℕ → E, gg = fun i ↦
        if i = 0 then x else if i = 1 then ρ (.root k a₁) else ρ (.root n rad) := ⟨_, rfl⟩
    have g0 : gg 0 = x := by rw [hgg]; rfl
    have g1 : gg 1 = ρ (.root k a₁) := by rw [hgg]; rfl
    have g2 : gg 2 = ρ (.root n rad) := by rw [hgg]; rfl
    have hu : gg 1 ^ k = (α : E) * gg 0 + (β : E) := by
      rw [g1, g0, hR.1 k a₁ (hmem _ (by simp)), polyOf_val x ρ a₁ l hl]
      have h1 : P x l = P x (trim l) := by unfold P; rw [toPoly_trim]
      rw [h1, hβα]
      simp [P, CPoly.toPoly]
      ring
    have hy : gg 2 ^ n = radM.ev gg := by
      rw [g2, hR.1 n rad (hmem _ (by simp)),
        toME_val x ρ (.root k a₁) (.root n rad) gg g0 g1 g2 rad radM hradM]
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
        have hz0 := gen_mono hG [.root k a₁, .root n rad] hsub
          ((adjoin Kc ({gg 1} ∪ {gg 2} : Set E) : IntermediateField Kc E) : Set E) hx'
          (fun s hs ↦ by
            rcases List.mem_pair.mp hs with rfl | rfl
            · rw [← g1]; exact subset_adjoin Kc _ (Or.inl rfl)
            · rw [← g2]; exact subset_adjoin Kc _ (Or.inr rfl)) z
        rwa [adjoin_self] at hz0
      rw [← adjoin_adjoin_left] at hz
      exact hz
    rw [← toME_val x ρ (.root k a₁) (.root n rad) gg g0 g1 g2 e t ht]
    exact linRad_spec c k n α β radM t ans h hC hconst gg (by rw [g0]; exact hx) hu hy hgen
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
    exact (hR.2.2 (ofEE a) (hsub1 (EE.log a) (List.mem_of_getElem? hi))).1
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

/-! ### Total decisions: one root of a squarefree polynomial, two square roots -/

/-- **The total decision on `yⁿ = p(x)`** (a tree that is zero on the curve, by `zeroE`; then
`kumDecideTotal`: the certificates `cs`, then the total integrator `integrateKum`), `y` the node
`root n a`. -/
def runRadT (n : ℕ) (a : UE) (cs : List KumCert) (e : UE) : Option Bool :=
  if nodesIn e [.root n a] then
    (polyOf a).bind fun p ↦ (toEE (.root n a) e).bind fun t ↦
      if hk : kumOK n (trim p) = true then
        if h : frontOKc (kumC n (trim p)) t = true then
          if t.nf && t.nodesOf.isEmpty then
            some (zeroE n (trim p) (ksOf (kumC n (trim p)) t) t ||
              kumDecideTotal cs n (trim p) hk t h)
          else none
        else none
      else none
  else none

theorem runRadT_spec (n : ℕ) (a : UE) (cs : List KumCert) (e : UE) (ans : Bool)
    (h : runRadT n a cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRadT at h
  split_ifs at h with hN
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hk hF hok
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨hnf, hnil⟩ := hok
  have hk' := hk
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hn, hsqc⟩, hlen⟩ := hk'
  have hsq : Squarefree (toPoly (trim p)) := squarefreeCheck_sound hsqc
  have htr' : trim (trim p) ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly (trim p)).natDegree := by
    have hL := length_trim htr'
    omega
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
  refine raw_of_tree n hn (trim p) hsq hdeg t hnf _ (fun T hn' hg ↦ ?_) hC hconst x _ hx hy hgen
  by_cases hz : zeroE n (trim p) (ksOf (kumC n (trim p)) t) t = true
  · have hz0 := zeroE_spec n (trim p) t hz T t.nodesOf
    have h0 := hasElementaryIntegral_of_deriv (evE (kumC n (trim p)) T t.nodesOf t)
    rw [hz0, map_zero] at h0
    rw [hz, Bool.true_or, hz0]
    exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · rw [Bool.not_eq_true] at hz
    rw [hz, Bool.false_or]
    exact kumDecideTotal_spec cs n (trim p) hk t hF T (by rw [hnil]; exact hn')
      (by rw [hnil]; exact hg)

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
    exact (hR.2.2 (ofEEr (.root n a) b) (hsub1 (EE.log b) (List.mem_of_getElem? hi))).1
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

/-! ### The certificates and the one statement -/

/-- **Certificates** for an expression. `line`, `rat`, `radT`, `radTower`, `biquadT` are total on their
classes (`UCert.cls`, `uRun_total`): the lists of certificates of `radT`, `biquadT` change the
running time only. -/
inductive UCert
  | line
  | rat
  | rad (n : ℕ) (a : UE) (c : KumCert)
  | radT (n : ℕ) (a : UE) (cs : List KumCert)
  | radTower (n : ℕ) (a : UE)
  | ratRad (n : ℕ) (a : UE) (p' : CPoly ℚ) (c : KumCert)
  | linRad (k : ℕ) (a₁ : UE) (n : ℕ) (rad : UE) (c : KumCert)
  | biquad (a₁ a₂ : UE) (cc g : CPoly ℚ) (c₁ c₂ c₃ : Option KumCert)
  | biquadT (a₁ a₂ : UE) (cc g : CPoly ℚ) (cs₁ cs₂ cs₃ : List KumCert)

/-- **The run of a certificate on an expression.** -/
def uRun : UCert → UE → Option Bool
  | .line, e => runLine e
  | .rat, e => runRat e
  | .rad n a c, e => runRad n a c e
  | .radT n a cs, e => runRadT n a cs e
  | .radTower n a, e => runRadTower n a e
  | .ratRad n a p' c, e => runRatRad n a p' c e
  | .linRad k a₁ n rad c, e => runLinRad k a₁ n rad c e
  | .biquad a₁ a₂ cc g c₁ c₂ c₃, e => runBiquad a₁ a₂ cc g c₁ c₂ c₃ e
  | .biquadT a₁ a₂ cc g cs₁ cs₂ cs₃, e => runBiquadT a₁ a₂ cc g cs₁ cs₂ cs₃ e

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
  | rad n a c => exact runRad_spec n a c e ans h hC hconst x ρ hx hR hG
  | radT n a cs => exact runRadT_spec n a cs e ans h hC hconst x ρ hx hR hG
  | radTower n a => exact runRadTower_spec n a e ans h hC hconst x ρ hx hR hG
  | ratRad n a p' c => exact runRatRad_spec n a p' c e ans h hC hconst x ρ hx hR hG
  | linRad k a₁ n rad c => exact runLinRad_spec k a₁ n rad c e ans h hC hconst x ρ hx hR hG
  | biquad a₁ a₂ cc g c₁ c₂ c₃ =>
    exact runBiquad_spec a₁ a₂ cc g c₁ c₂ c₃ e ans h hC hconst x ρ hx hR hG
  | biquadT a₁ a₂ cc g cs₁ cs₂ cs₃ =>
    exact runBiquadT_spec a₁ a₂ cc g cs₁ cs₂ cs₃ e ans h hC hconst x ρ hx hR hG

/-! ### The classes on which the decision is total -/

/-- **The class of a total certificate**: a decidable check on the expression (`false` for the
certificates that may give no answer). -/
def UCert.cls : UCert → UE → Bool
  | .line, e =>
    match toEEt e with
    | some t => frontOK [0, -1] t && lineOK e t
    | none => false
  | .rat, e => (ratOf e).isSome
  | .radT n a _, e =>
    nodesIn e [.root n a] &&
      match polyOf a, toEE (.root n a) e with
      | some p, some t =>
        kumOK n (trim p) && frontOKc (kumC n (trim p)) t && t.nf && t.nodesOf.isEmpty
      | _, _ => false
  | .radTower n a, e =>
    match polyOf a, toEEr (.root n a) e with
    | some p, some t =>
      kumOK n (trim p) && frontOKc (kumC n (trim p)) t && radTowerOK n a (trim p) e t
    | _, _ => false
  | .biquadT a₁ a₂ cc g _ _ _, e =>
    nodesIn e [.root 2 a₁, .root 2 a₂] &&
      match polyOf a₁, polyOf a₂, toME (.root 2 a₁) (.root 2 a₂) e with
      | some a, some b, some t => biquadClass (trim a) (trim b) cc g t
      | _, _, _ => false
  | _, _ => false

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
  | radT n a cs =>
    simp only [UCert.cls, Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rcases hp : polyOf a with _ | p
    · rw [hp] at h; cases h
    rcases ht : toEE (.root n a) e with _ | t
    · rw [hp, ht] at h; cases h
    rw [hp, ht] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hk, hF⟩, hnf⟩, hno⟩ := h
    simp only [uRun, runRadT, if_pos hN, hp, ht, Option.bind_some, dif_pos hk, dif_pos hF]
    rw [if_pos (by rw [hnf, hno]; rfl)]
    rfl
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
  | rad n a c => cases h
  | ratRad n a p' c => cases h
  | linRad k a₁ n rad c => cases h
  | biquad a₁ a₂ cc g c₁ c₂ c₃ => cases h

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

/-- **The total certificate of an expression**, read from its nodes: no node, a rational
function; exponentials and logarithms only, the tower over `ℚ(x)`; one root, `radT`; one root
with exponentials and logarithms, `radTower`; two square roots, `biquadT` with `g = gcd(a, b)`
and `c = (a/g)(b/g)`. No search: the lists of
certificates are the fixed ones of `baseCerts`. -/
def uAuto (e : UE) : Option UCert :=
  match e.nodes.eraseDups with
  | [] => some .rat
  | [.root n a] =>
    some (.radT n a (match polyOf a with
      | some p => baseCerts n (trim p)
      | none => []))
  | [.root 2 a₁, .root 2 a₂] =>
    (polyOf a₁).bind fun a ↦ (polyOf a₂).bind fun b ↦
      let g := trim (egcd (trim a) (trim b)).1
      let cc := trim (CPoly.mul (trim (divMod (trim a) g).1) (trim (divMod (trim b) g).1))
      some (.biquadT a₁ a₂ cc g (baseCerts 2 (trim a)) (baseCerts 2 (trim b)) (baseCerts 2 cc))
  | ns =>
    if ns.all UE.isExpLog then some .line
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

end Uni
