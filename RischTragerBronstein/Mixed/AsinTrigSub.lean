import RischTragerBronstein.Mixed.UnifiedAsin
import RischTragerBronstein.Mixed.UnifiedTrigN
import RischTragerBronstein.Mixed.TrigNest
import RischTragerBronstein.Mixed.RealBranch

/-!
# Arcsines and arccosines beside sines, cosines and exponentials: `x = (sin u − q)/p` (a140)

`cos(2x − 1) asin(x/2)`, `sin x asin x`, `x cos x asin x`, `sinh(2x + 1) asin x`,
`cos x acos x`: the parser reads `asin L` as the node `atan(L/√(1 − L²))` and `acos L` as
`2 atan(√(1 − L²)/(1 + L))`. For a linear argument `L = q + p x` (`p ≠ 0`, read by `linOf`, which
also takes `x/2`), put `S = L`, `C = √(1 − L²)`; with the derivation `D = (C/p) d/dx`,
`D S = C`, `D C = −S`, `S² + C² = 1`, and `u = asin L` (resp. `u = −2 atan(√(1 − L²)/(1 + L))`,
i.e. `acos L` up to the sign) has `D u = 1`. The expression is read in `u`
(`sgA`: `L ↦ sin u`, `√(1 − L²) ↦ cos u`, `x ↦ (sin u − q)/p`, the arc node `↦ u` resp.
`−u/2`), times `dx/du = C/p` (`aReadA`); the reading back `tauA` gives every node of the reading
the value of the node it comes from (checked: `tauA (sgA n) = n`). `aCoreA_spec`: any correct
decision function of trigonometric expressions in `u` (`TDOK`) decides the integrand
(`aDecA_ok : TDOK DT → UOK (aDecA DT)`). This is `aCore_spec` of `UnifiedAsin` with a linear
argument read more generally, the node `x` read back from its image (so that other nodes may
contain `x`: `exp(i(2x − 1))`), and the arccosine.

The trigonometric expression in `u` has the sines and the cosines of `u` also inside its nodes
(`exp(i(4 sin u − 1))`). `teRd` reads it as a unified expression: `sin u = (T − 1/T)/(2i)`,
`cos u = (T + 1/T)/2`, `T = exp(i u)`, `i = root(−1, 2)` (the same node `i` as the expression's
own, when it has one). `teExp_tdok : UOK D → TDOK (teExp D)`: realized in `E(i)` as in
`runTrigN_spec` (`T = C + i S`).

`asTq = aDecA (teExp tqChain)` (`asTq_ok : UOK asTq`): the a133 decider of exponentials of
`i u` and of rational functions of `T` over `ℚ(i)(T)` decides the integrand.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace AT

open UE Curves.LT

/-! ### A linear argument -/

/-- `L = q + p x` read from the tree (`x`, constants, sums, products by a constant, `1/c`). -/
def linOf : UE → Option (ℚ × ℚ)
  | .x => some (0, 1)
  | .cst c => some (c, 0)
  | .add a b =>
    match linOf a, linOf b with
    | some (q₁, p₁), some (q₂, p₂) => some (q₁ + q₂, p₁ + p₂)
    | _, _ => none
  | .neg a =>
    match linOf a with
    | some (q, p) => some (-q, -p)
    | none => none
  | .mul a b =>
    match linOf a, linOf b with
    | some (q₁, p₁), some (q₂, p₂) =>
      if p₁ = 0 then some (q₁ * q₂, q₁ * p₂)
      else if p₂ = 0 then some (q₁ * q₂, p₁ * q₂) else none
    | _, _ => none
  | .inv a =>
    match linOf a with
    | some (q, p) => if p = 0 ∧ q ≠ 0 then some (q⁻¹, 0) else none
    | none => none
  | _ => none

lemma linOf_nodes : ∀ (L : UE) (q p : ℚ), linOf L = some (q, p) → L.nodes = []
  | .x, _, _, _ => rfl
  | .cst _, _, _, _ => rfl
  | .add a b, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> rcases hb : linOf b with _ | ⟨q₂, p₂⟩ <;>
      simp only [linOf, ha, hb, reduceCtorEq] at h
    simp [UE.nodes, linOf_nodes a q₁ p₁ ha, linOf_nodes b q₂ p₂ hb]
  | .neg a, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> simp only [linOf, ha, reduceCtorEq] at h
    simp [UE.nodes, linOf_nodes a q₁ p₁ ha]
  | .mul a b, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> rcases hb : linOf b with _ | ⟨q₂, p₂⟩ <;>
      simp only [linOf, ha, hb, reduceCtorEq] at h
    simp [UE.nodes, linOf_nodes a q₁ p₁ ha, linOf_nodes b q₂ p₂ hb]
  | .inv a, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> simp only [linOf, ha, reduceCtorEq] at h
    simp [UE.nodes, linOf_nodes a q₁ p₁ ha]
  | .root _ _, _, _, h => by simp [linOf] at h
  | .exp _, _, _, h => by simp [linOf] at h
  | .log _, _, _, h => by simp [linOf] at h
  | .atan _, _, _, h => by simp [linOf] at h

lemma linOf_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (L : UE) (q p : ℚ), linOf L = some (q, p) → UE.val x ρ L = (q : E) + (p : E) * x
  | .x, q, p, h => by
    simp only [linOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val]
  | .cst c, q, p, h => by
    simp only [linOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UE.val]
  | .add a b, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> rcases hb : linOf b with _ | ⟨q₂, p₂⟩ <;>
      simp only [linOf, ha, hb, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [UE.val, linOf_val x ρ a q₁ p₁ ha, linOf_val x ρ b q₂ p₂ hb]
    push_cast; ring
  | .neg a, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> simp only [linOf, ha, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [UE.val, linOf_val x ρ a q₁ p₁ ha]
    push_cast; ring
  | .mul a b, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> rcases hb : linOf b with _ | ⟨q₂, p₂⟩ <;>
      simp only [linOf, ha, hb, reduceCtorEq] at h
    rw [UE.val, linOf_val x ρ a q₁ p₁ ha, linOf_val x ρ b q₂ p₂ hb]
    split_ifs at h with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [h1]; push_cast; ring
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [h2]; push_cast; ring
  | .inv a, q, p, h => by
    rcases ha : linOf a with _ | ⟨q₁, p₁⟩ <;> simp only [linOf, ha, reduceCtorEq] at h
    split_ifs at h with h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [UE.val, linOf_val x ρ a q₁ p₁ ha, h1.1]
      push_cast; ring
  | .root _ _, _, _, h => by simp [linOf] at h
  | .exp _, _, _, h => by simp [linOf] at h
  | .log _, _, _, h => by simp [linOf] at h
  | .atan _, _, _, h => by simp [linOf] at h

/-! ### The arc nodes and the reading in `u` -/

/-- The parser's `acos L` is `2 · acosN L`: `acosN L = atan(√(1 − L²)/(1 + L))`. -/
def acosN (L : UE) : UE := .atan (.mul (.root 2 (omL L)) (.inv (.add (.cst 1) L)))

/-- The arc node: `asin L` (`ac = false`) or `atan(√(1 − L²)/(1 + L))` (`ac = true`). -/
def arcN (ac : Bool) (L : UE) : UE := if ac then acosN L else asinN L

/-- Its image in `u`: `u`, resp. `−u/2`. -/
def arcX (ac : Bool) : TE := if ac then .mul (.cst (-1/2)) .x else .x

/-- The value of `u` read back: `asin L`, resp. `−2 atan(√(1 − L²)/(1 + L))`. -/
def arcU (ac : Bool) (L : UE) : UE := if ac then .mul (.cst (-2)) (acosN L) else asinN L

/-- The image of `x`: `(sin u − q)/p`. -/
def xImg (p q : ℚ) : TE := .mul (.cst p⁻¹) (.add .sin (.cst (-q)))

/-- **The reading in `u`**: `L ↦ sin u`, `√(1 − L²) ↦ cos u`, `x ↦ (sin u − q)/p`, the arc node
`↦ arcX`. -/
def sgA (ac : Bool) (L : UE) (p q : ℚ) : UE → TE
  | .x => if UE.x = L then .sin else xImg p q
  | .cst c => if UE.cst c = L then .sin else .cst c
  | .add a b => if UE.add a b = L then .sin else .add (sgA ac L p q a) (sgA ac L p q b)
  | .mul a b => if UE.mul a b = L then .sin else .mul (sgA ac L p q a) (sgA ac L p q b)
  | .neg a => if UE.neg a = L then .sin else .neg (sgA ac L p q a)
  | .inv a => if UE.inv a = L then .sin else .inv (sgA ac L p q a)
  | .root n a => if UE.root n a = .root 2 (omL L) then .cos else .root n (sgA ac L p q a)
  | .exp a => .exp (sgA ac L p q a)
  | .log a => .log (sgA ac L p q a)
  | .atan a => if UE.atan a = arcN ac L then arcX ac else .atan (sgA ac L p q a)

/-- **The reading back**: `xImg ↦ x`, `arcX ↦` the arc node, `u ↦ arcU`, `sin u ↦ L`,
`cos u ↦ √(1 − L²)`, the rest structurally. -/
def tauA (ac : Bool) (L : UE) (p q : ℚ) : TE → UE
  | .x => if TE.x = arcX ac then arcN ac L else arcU ac L
  | .cst c => .cst c
  | .add a b => .add (tauA ac L p q a) (tauA ac L p q b)
  | .mul a b =>
    if TE.mul a b = xImg p q then .x
    else if TE.mul a b = arcX ac then arcN ac L
    else .mul (tauA ac L p q a) (tauA ac L p q b)
  | .neg a => .neg (tauA ac L p q a)
  | .inv a => .inv (tauA ac L p q a)
  | .sin => L
  | .cos => .root 2 (omL L)
  | .root n a => .root n (tauA ac L p q a)
  | .exp a => .exp (tauA ac L p q a)
  | .log a => .log (tauA ac L p q a)
  | .atan a => .atan (tauA ac L p q a)

section Read

variable (ac : Bool) (L : UE) (p q : ℚ)

lemma arcX_nodes : (arcX ac).nodes = [] := by
  cases ac <;> simp [arcX, TE.nodes]

lemma xImg_nodes : (xImg p q).nodes = [] := by simp [xImg, TE.nodes]

lemma sgA_nodes : ∀ (m : UE) (t : TE), t ∈ (sgA ac L p q m).nodes →
    ∃ n ∈ m.nodes, sgA ac L p q n = t
  | .x, t, h => by
    simp only [sgA] at h
    split_ifs at h <;> simp [TE.nodes, xImg] at h
  | .cst c, t, h => by
    simp only [sgA] at h
    split_ifs at h <;> simp [TE.nodes] at h
  | .add a b, t, h => by
    simp only [sgA] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · obtain ⟨n, hn, e⟩ := sgA_nodes b t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .mul a b, t, h => by
    simp only [sgA] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · obtain ⟨n, hn, e⟩ := sgA_nodes b t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .neg a, t, h => by
    simp only [sgA] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .inv a, t, h => by
    simp only [sgA] at h
    split_ifs at h
    · simp [TE.nodes] at h
    · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
  | .root k a, t, h => by
    simp only [sgA] at h
    split_ifs at h with h1
    · simp [TE.nodes] at h
    · simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · exact ⟨.root k a, by simp [UE.nodes], by simp [sgA, h1]⟩
  | .exp a, t, h => by
    simp only [sgA, TE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
    · exact ⟨.exp a, by simp [UE.nodes], by simp [sgA]⟩
  | .log a, t, h => by
    simp only [sgA, TE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
      exact ⟨n, by simp [UE.nodes, hn], e⟩
    · exact ⟨.log a, by simp [UE.nodes], by simp [sgA]⟩
  | .atan a, t, h => by
    simp only [sgA] at h
    split_ifs at h with h1
    · rw [arcX_nodes] at h; cases h
    · simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨n, hn, e⟩ := sgA_nodes a t h
        exact ⟨n, by simp [UE.nodes, hn], e⟩
      · exact ⟨.atan a, by simp [UE.nodes], by simp [sgA, h1]⟩

lemma arcN_nodes (hL0 : L.nodes = []) : ∀ n ∈ (arcN ac L).nodes,
    n = arcN ac L ∨ n = .root 2 (omL L) := by
  intro n hn
  cases ac
  · simp [arcN, asinN, omL, UE.nodes, hL0] at hn
    rcases hn with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [arcN, asinN, omL, h])
  · simp [arcN, acosN, omL, UE.nodes, hL0] at hn
    rcases hn with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [arcN, acosN, omL, h])

lemma sgA_nodes_fwd (hL0 : L.nodes = []) : ∀ (m n : UE), n ∈ m.nodes →
    n = arcN ac L ∨ n = .root 2 (omL L) ∨ sgA ac L p q n ∈ (sgA ac L p q m).nodes
  | .x, n, h => by simp [UE.nodes] at h
  | .cst c, n, h => by simp [UE.nodes] at h
  | .add a b, n, h => by
    by_cases h1 : UE.add a b = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgA, if_neg h1, TE.nodes, List.mem_append]
      simp only [UE.nodes, List.mem_append] at h
      rcases h with h | h
      · rcases sgA_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases sgA_nodes_fwd hL0 b n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h2))
  | .mul a b, n, h => by
    by_cases h1 : UE.mul a b = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgA, if_neg h1, TE.nodes, List.mem_append]
      simp only [UE.nodes, List.mem_append] at h
      rcases h with h | h
      · rcases sgA_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases sgA_nodes_fwd hL0 b n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h2))
  | .neg a, n, h => by
    by_cases h1 : UE.neg a = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgA, if_neg h1, TE.nodes]
      exact sgA_nodes_fwd hL0 a n h
  | .inv a, n, h => by
    by_cases h1 : UE.inv a = L
    · rw [h1, hL0] at h; cases h
    · simp only [sgA, if_neg h1, TE.nodes]
      exact sgA_nodes_fwd hL0 a n h
  | .root k a, n, h => by
    by_cases h1 : UE.root k a = .root 2 (omL L)
    · rw [h1] at h
      simp [UE.nodes, omL, hL0] at h
      exact Or.inr (Or.inl h)
    · simp only [sgA, if_neg h1, TE.nodes, List.mem_append, List.mem_singleton]
      simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases sgA_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (by simp [sgA, h1])))
  | .exp a, n, h => by
    simp only [sgA, TE.nodes, List.mem_append, List.mem_singleton]
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases sgA_nodes_fwd hL0 a n h with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (by simp [sgA])))
  | .log a, n, h => by
    simp only [sgA, TE.nodes, List.mem_append, List.mem_singleton]
    simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases sgA_nodes_fwd hL0 a n h with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (by simp [sgA])))
  | .atan a, n, h => by
    by_cases h1 : UE.atan a = arcN ac L
    · rw [h1] at h
      rcases arcN_nodes ac L hL0 n h with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · simp only [sgA, if_neg h1, TE.nodes, List.mem_append, List.mem_singleton]
      simp only [UE.nodes, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · rcases sgA_nodes_fwd hL0 a n h with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (by simp [sgA, h1])))

lemma arcX_ne_root (k : ℕ) (a : TE) : arcX ac ≠ .root k a := by cases ac <;> simp [arcX]
lemma arcX_ne_exp (a : TE) : arcX ac ≠ .exp a := by cases ac <;> simp [arcX]
lemma arcX_ne_log (a : TE) : arcX ac ≠ .log a := by cases ac <;> simp [arcX]
lemma arcX_ne_atan (a : TE) : arcX ac ≠ .atan a := by cases ac <;> simp [arcX]
lemma arcX_ne_cst (c : ℚ) : arcX ac ≠ .cst c := by cases ac <;> simp [arcX]

lemma sgA_root {n : UE} {k : ℕ} {a' : TE} (h : sgA ac L p q n = .root k a') :
    ∃ a, n = .root k a ∧ sgA ac L p q a = a' := by
  cases n with
  | root k0 a0 =>
    simp only [sgA] at h
    split_ifs at h
    injection h with h1 h2
    exact ⟨a0, by rw [h1], h2⟩
  | x => simp only [sgA, xImg] at h; split_ifs at h
  | cst c => simp only [sgA] at h; split_ifs at h
  | add a b => simp only [sgA] at h; split_ifs at h
  | mul a b => simp only [sgA] at h; split_ifs at h
  | neg a => simp only [sgA] at h; split_ifs at h
  | inv a => simp only [sgA] at h; split_ifs at h
  | exp a => simp [sgA] at h
  | log a => simp [sgA] at h
  | atan a =>
    simp only [sgA] at h; split_ifs at h
    exact absurd h (arcX_ne_root ac k a')

lemma sgA_exp {n : UE} {a' : TE} (h : sgA ac L p q n = .exp a') :
    ∃ a, n = .exp a ∧ sgA ac L p q a = a' := by
  cases n with
  | exp a0 =>
    simp only [sgA] at h
    injection h with h2
    exact ⟨a0, rfl, h2⟩
  | x => simp only [sgA, xImg] at h; split_ifs at h
  | cst c => simp only [sgA] at h; split_ifs at h
  | add a b => simp only [sgA] at h; split_ifs at h
  | mul a b => simp only [sgA] at h; split_ifs at h
  | neg a => simp only [sgA] at h; split_ifs at h
  | inv a => simp only [sgA] at h; split_ifs at h
  | root k a => simp only [sgA] at h; split_ifs at h
  | log a => simp [sgA] at h
  | atan a =>
    simp only [sgA] at h; split_ifs at h
    exact absurd h (arcX_ne_exp ac a')

lemma sgA_log {n : UE} {a' : TE} (h : sgA ac L p q n = .log a') :
    ∃ a, n = .log a ∧ sgA ac L p q a = a' := by
  cases n with
  | log a0 =>
    simp only [sgA] at h
    injection h with h2
    exact ⟨a0, rfl, h2⟩
  | x => simp only [sgA, xImg] at h; split_ifs at h
  | cst c => simp only [sgA] at h; split_ifs at h
  | add a b => simp only [sgA] at h; split_ifs at h
  | mul a b => simp only [sgA] at h; split_ifs at h
  | neg a => simp only [sgA] at h; split_ifs at h
  | inv a => simp only [sgA] at h; split_ifs at h
  | root k a => simp only [sgA] at h; split_ifs at h
  | exp a => simp [sgA] at h
  | atan a =>
    simp only [sgA] at h; split_ifs at h
    exact absurd h (arcX_ne_log ac a')

lemma sgA_atan {n : UE} {a' : TE} (h : sgA ac L p q n = .atan a') :
    ∃ a, n = .atan a ∧ sgA ac L p q a = a' := by
  cases n with
  | atan a0 =>
    simp only [sgA] at h
    split_ifs at h
    · exact absurd h (arcX_ne_atan ac a')
    · injection h with h2
      exact ⟨a0, rfl, h2⟩
  | x => simp only [sgA, xImg] at h; split_ifs at h
  | cst c => simp only [sgA] at h; split_ifs at h
  | add a b => simp only [sgA] at h; split_ifs at h
  | mul a b => simp only [sgA] at h; split_ifs at h
  | neg a => simp only [sgA] at h; split_ifs at h
  | inv a => simp only [sgA] at h; split_ifs at h
  | root k a => simp only [sgA] at h; split_ifs at h
  | exp a => simp [sgA] at h
  | log a => simp [sgA] at h

lemma sgA_cst {n : UE} {c : ℚ} (h : sgA ac L p q n = .cst c) : n = .cst c := by
  cases n with
  | cst c0 =>
    simp only [sgA] at h
    split_ifs at h
    injection h with h2
    rw [h2]
  | x => simp only [sgA, xImg] at h; split_ifs at h
  | add a b => simp only [sgA] at h; split_ifs at h
  | mul a b => simp only [sgA] at h; split_ifs at h
  | neg a => simp only [sgA] at h; split_ifs at h
  | inv a => simp only [sgA] at h; split_ifs at h
  | root k a => simp only [sgA] at h; split_ifs at h
  | exp a => simp [sgA] at h
  | log a => simp [sgA] at h
  | atan a =>
    simp only [sgA] at h; split_ifs at h
    exact absurd h (arcX_ne_cst ac c)

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma sgA_val (u S C : E) (hL : UE.val x ρ L = S) (hxS : x = (p : E)⁻¹ * (S + -(q : E)))
    (ρT : TE → E) (hu : ρ (arcN ac L) = TE.val u S C ρT (arcX ac))
    (hCv : ρ (.root 2 (omL L)) = C)
    (hρT : ∀ t, ρT t = ρ (tauA ac L p q t)) :
    ∀ m : UE, (∀ n ∈ m.nodes, tauA ac L p q (sgA ac L p q n) = n) →
      TE.val u S C ρT (sgA ac L p q m) = UE.val x ρ m
  | .x, _ => by
    simp only [sgA]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [xImg, TE.val, UE.val]; rw [hxS]; push_cast; ring
  | .cst c, _ => by
    simp only [sgA]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · rfl
  | .add a b, hn => by
    simp only [sgA]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val,
        sgA_val u S C hL hxS ρT hu hCv hρT a fun n h1 ↦ hn n (by simp [UE.nodes, h1]),
        sgA_val u S C hL hxS ρT hu hCv hρT b fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .mul a b, hn => by
    simp only [sgA]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val,
        sgA_val u S C hL hxS ρT hu hCv hρT a fun n h1 ↦ hn n (by simp [UE.nodes, h1]),
        sgA_val u S C hL hxS ρT hu hCv hρT b fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .neg a, hn => by
    simp only [sgA]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val,
        sgA_val u S C hL hxS ρT hu hCv hρT a fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .inv a, hn => by
    simp only [sgA]
    split_ifs with h1
    · simp only [TE.val]; rw [← hL, ← h1]
    · simp only [TE.val, UE.val,
        sgA_val u S C hL hxS ρT hu hCv hρT a fun n h1 ↦ hn n (by simp [UE.nodes, h1])]
  | .root k a, hn => by
    have h0 := hn (.root k a) (by simp [UE.nodes])
    simp only [sgA] at h0 ⊢
    split_ifs with h1
    · simp only [TE.val, UE.val]; rw [h1, hCv]
    · rw [if_neg h1] at h0
      show ρT (.root k (sgA ac L p q a)) = ρ (.root k a)
      rw [hρT, h0]
  | .exp a, hn => by
    have h0 := hn (.exp a) (by simp [UE.nodes])
    simp only [sgA] at h0 ⊢
    show ρT (.exp (sgA ac L p q a)) = ρ (.exp a)
    rw [hρT, h0]
  | .log a, hn => by
    have h0 := hn (.log a) (by simp [UE.nodes])
    simp only [sgA] at h0 ⊢
    show ρT (.log (sgA ac L p q a)) = ρ (.log a)
    rw [hρT, h0]
  | .atan a, hn => by
    have h0 := hn (.atan a) (by simp [UE.nodes])
    simp only [sgA] at h0 ⊢
    split_ifs with h1
    · simp only [UE.val]; rw [h1, hu]
    · rw [if_neg h1] at h0
      show ρT (.atan (sgA ac L p q a)) = ρ (.atan a)
      rw [hρT, h0]

end Read


/-- The arc nodes of `e` with a linear argument `L = q + p x`: `(ac, L, q, p)`. -/
def findArc (e : UE) : List (Bool × UE × ℚ × ℚ) :=
  e.nodes.eraseDups.filterMap fun n ↦
    match n with
    | .atan (.mul L (.inv (.root 2 R))) =>
      if R = omL L then
        match linOf L with
        | some (q, p) => if p ≠ 0 then some (false, L, q, p) else none
        | none => none
      else none
    | .atan (.mul (.root 2 R) (.inv (.add (.cst o) L))) =>
      if R = omL L ∧ o = 1 then
        match linOf L with
        | some (q, p) => if p ≠ 0 then some (true, L, q, p) else none
        | none => none
      else none
    | _ => none

/-- The expression `g` (the integrand divided by `√(1 − L²)` when that factor is found) and the
expression in `u` to decide, `(dx/du) ×` the integrand read in `u`. -/
def aReadA (ac : Bool) (L : UE) (p q : ℚ) (e : UE) : UE × TE :=
  match divBy (fun r ↦ decide (r = .root 2 (omL L))) e with
  | some g => (g, .mul (.cst p⁻¹) (sgA ac L p q g))
  | none => (e, .mul (.mul (.cst p⁻¹) .cos) (sgA ac L p q e))

/-- The checks of the reading. -/
def aOKA (ac : Bool) (L : UE) (p q : ℚ) (e g : UE) : Bool :=
  decide (linOf L = some (q, p)) && decide (p ≠ 0) &&
    decide (arcN ac L ∈ e.nodes) && decide (UE.root 2 (omL L) ∈ e.nodes) &&
    g.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    e.nodes.all (fun n ↦ decide (n ∈ g.nodes) || decide (n = arcN ac L) ||
      decide (n = UE.root 2 (omL L))) &&
    g.nodes.all (fun n ↦ decide (tauA ac L p q (sgA ac L p q n) = n))

/-- **The decision of `e` in `u = asin L` (or `u = −acos L` up to a constant)** by a decision
function `DT` of trigonometric expressions. -/
def aDecA (DT : TE → Option Bool) (e : UE) : Option Bool :=
  (findArc e).findSome? fun (r : Bool × UE × ℚ × ℚ) ↦
    let rd := aReadA r.1 r.2.1 r.2.2.2 r.2.2.1 e
    if aOKA r.1 r.2.1 r.2.2.2 r.2.2.1 e rd.1 then DT rd.2 else none

section ArcSpec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation, the sine and the cosine of `u`
/-- **The reading in `u`, with a factor `w` (no nodes) in front.** -/
theorem aCoreA_spec (DT : TE → Option Bool) (hDT : TDOK DT)
    (ac : Bool) (L : UE) (p q : ℚ) (e g : UE) (w : TE) (ans : Bool)
    (hlin : linOf L = some (q, p)) (hp : p ≠ 0)
    (hasin : arcN ac L ∈ e.nodes) (hroot : UE.root 2 (omL L) ∈ e.nodes)
    (hge : ∀ n ∈ g.nodes, n ∈ e.nodes)
    (heg : ∀ n ∈ e.nodes, (n ∈ g.nodes ∨ n = arcN ac L) ∨ n = UE.root 2 (omL L))
    (htau : ∀ n ∈ g.nodes, tauA ac L p q (sgA ac L p q n) = n)
    (hw : w.nodes = [])
    (h : DT (.mul w (sgA ac L p q g)) = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hwv : ρ (.root 2 (omL L)) ≠ 0 → ∀ (u S : E) (ρT : TE → E),
      TE.val u S (ρ (.root 2 (omL L))) ρT w * UE.val x ρ g =
        ρ (.root 2 (omL L)) / (p : E) * UE.val x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  have hL0 : L.nodes = [] := linOf_nodes L q p hlin
  have hQ : ∀ (r : ℚ) (M : IntermediateField Kc E), (r : E) ∈ M := fun r M ↦ by
    rw [← map_ratCast (algebraMap Kc E) r]
    exact IntermediateField.algebraMap_mem _ _
  have hQ' : ∀ r : ℚ, (r : E)′ = 0 := fun r ↦ by
    rw [← map_ratCast (algebraMap Kc E) r, deriv_algebraMap, hC, map_zero]
  have hpE : (p : E) ≠ 0 := Rat.cast_ne_zero.mpr hp
  obtain ⟨S, hSdef⟩ : ∃ S : E, S = UE.val x ρ L := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : E, C = ρ (.root 2 (omL L)) := ⟨_, rfl⟩
  obtain ⟨u0, hudef⟩ : ∃ u0 : E, u0 = UE.val x ρ (arcU ac L) := ⟨_, rfl⟩
  rw [← hCdef] at hwv
  have hSx : S = q + p * x := by
    rw [hSdef, linOf_val x ρ L q p hlin]
  have hxS : x = (p : E)⁻¹ * (S + -(q : E)) := by
    rw [hSx]
    field_simp
    ring
  have hS' : S′ = p := by
    rw [hSx, map_add, hQ' q, zero_add, Derivation.leibniz, hQ' p, hx]
    simp
  have hCsq : C ^ 2 = 1 + -(S * S) := by
    have := hR.1 2 (omL L) hroot
    rw [← hCdef] at this
    rw [this, hSdef]
    simp [omL, UE.val]
  have hCne : C ≠ 0 := by
    intro h0
    have h1 : S * S = 1 := by rw [h0] at hCsq; linear_combination hCsq
    have h2 : (S * S)′ = 0 := by rw [h1, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hS'] at h2
    simp only [smul_eq_mul] at h2
    have h3 : S = 0 := by
      have : (2 * (p : E)) * S = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 (mul_ne_zero two_ne_zero hpE)
      · exact h4
    rw [h3] at h1
    norm_num at h1
  have hC' : C′ = -(S * p) / C := by
    have h2 := congrArg (fun z ↦ z′) hCsq
    simp only [pow_two, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, map_neg,
      hS', smul_eq_mul] at h2
    field_simp
    linear_combination h2 / 2
  have hSC : S ^ 2 + C ^ 2 = 1 := by linear_combination hCsq
  have hu' : u0′ = p / C := by
    cases ac
    · have hatan : u0′ = (S * C⁻¹)′ / (1 + (S * C⁻¹) ^ 2) := by
        have := (hR.2.2.2.1 (.mul L (.inv (.root 2 (omL L)))) hasin).1
        rw [hudef]
        rw [hSdef, hCdef]
        exact this
      have h1w : 1 + (S * C⁻¹) ^ 2 = (C ^ 2)⁻¹ := by
        field_simp
        linear_combination hCsq
      have hw' : (S * C⁻¹)′ = p / C ^ 3 := by
        rw [Derivation.leibniz, Derivation.leibniz_inv, hS', hC']
        simp only [smul_eq_mul]
        field_simp
        linear_combination hCsq
      rw [hatan, hw', h1w]
      field_simp
    · have hS1 : 1 + S ≠ 0 := by
        intro h0
        have h2 : (1 + S)′ = 0 := by rw [h0, map_zero]
        rw [map_add, Derivation.map_one_eq_zero, zero_add, hS'] at h2
        exact hpE h2
      obtain ⟨N0, hN0⟩ : ∃ N0 : E, N0 = ρ (acosN L) := ⟨_, rfl⟩
      have hu0 : u0 = -2 * N0 := by
        rw [hudef, hN0]
        simp [arcU, UE.val, acosN]
      have hatan : N0′ = (C * (1 + S)⁻¹)′ / (1 + (C * (1 + S)⁻¹) ^ 2) := by
        have := (hR.2.2.2.1 (.mul (.root 2 (omL L)) (.inv (.add (.cst 1) L))) hasin).1
        rw [hN0, hSdef, hCdef]
        simpa [UE.val, acosN] using this
      have h1w : 1 + (C * (1 + S)⁻¹) ^ 2 = 2 * (1 + S)⁻¹ := by
        field_simp
        linear_combination hCsq
      have hw' : (C * (1 + S)⁻¹)′ = -(p / (C * (1 + S))) := by
        rw [Derivation.leibniz, Derivation.leibniz_inv, hC', map_add, Derivation.map_one_eq_zero,
          zero_add, hS']
        simp only [smul_eq_mul]
        field_simp
        linear_combination (-1 : E) * hCsq
      rw [hu0, Derivation.leibniz, hatan, hw', h1w]
      have : (-2 : E)′ = 0 := by
        have := hQ' (-2)
        simpa using this
      rw [this]
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp
  -- the rescaled derivation `D = (C/p) d/dx`
  obtain ⟨c, hc⟩ : ∃ c : E, c = C / p := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero hCne hpE
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun k ↦ by
      change c * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hDu : (rescale dE c).deriv u0 = 1 := by
    rw [hd, hu', hc]
    field_simp
  have hDS : (rescale dE c).deriv S = C := by
    rw [hd, hS', hc]
    field_simp
  have hDC : (rescale dE c).deriv C = -S := by
    rw [hd, hC', hc]
    field_simp
  -- the values of the nodes of the reading
  obtain ⟨ρT, hρT⟩ : ∃ ρT : TE → E, ρT = fun t ↦ ρ (tauA ac L p q t) := ⟨_, rfl⟩
  have hNv : ρ (arcN ac L) = TE.val u0 S C ρT (arcX ac) := by
    cases ac
    · rw [hudef]; simp [arcN, arcX, arcU, TE.val, UE.val, asinN]
    · rw [hudef]; simp only [arcN, arcX, arcU, TE.val, UE.val, acosN, if_true]; push_cast; ring
  have hRg : Realizes x ρ g := realizes_mono hge hR
  have hvsub : ∀ a : UE, (∀ s ∈ a.nodes, s ∈ g.nodes) →
      TE.val u0 S C ρT (sgA ac L p q a) = UE.val x ρ a := fun a ha ↦
    sgA_val ac L p q x ρ u0 S C hSdef.symm hxS ρT hNv hCdef.symm (fun t ↦ by rw [hρT]) a
      fun n hn ↦ htau n (ha n hn)
  have hnode : ∀ n ∈ g.nodes, ρT (sgA ac L p q n) = ρ n := fun n hn ↦ by
    rw [hρT]
    show ρ (tauA ac L p q (sgA ac L p q n)) = ρ n
    rw [htau n hn]
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ g.nodes →
      ∀ s ∈ a.nodes, s ∈ g.nodes := fun f a hf hn s hs ↦ nodes_sub g _ hn s (hf s hs)
  have htn : ∀ t ∈ (TE.mul w (sgA ac L p q g)).nodes, ∃ n ∈ g.nodes, sgA ac L p q n = t := by
    intro t ht
    simp only [TE.nodes, hw, List.nil_append] at ht
    exact sgA_nodes ac L p q g t ht
  -- the realization for `D`
  have hRT : @TE.Realizes E _ _ (rescale dE c) u0 S C ρT (.mul w (sgA ac L p q g)) := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hRg
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q' hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgA_root ac L p q hsn
      rw [← hsn, hnode _ hng, hvsub a (harg (UE.root k) a
        (fun s hs ↦ List.mem_append_left _ hs) hng)]
      exact hRr k a hng
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgA_exp ac L p q hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hng)
      rw [← hsn, hnode _ hng, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hng
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgA_log ac L p q hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hng)
      rw [hv, hd, hd]
      rw [← hsn, hnode _ hng]
      obtain ⟨h1, h2⟩ := hRl a hng
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, rfl⟩ := sgA_atan ac L p q hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hng)
      rw [hv, hd, hd]
      rw [← hsn, hnode _ hng]
      obtain ⟨h1, h2⟩ := hRa a hng
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hng, hsn⟩ := htn _ hn
      obtain ⟨a, rfl, ha⟩ := sgA_log ac L p q hsn
      obtain rfl := sgA_cst ac L p q ha
      rw [← hsn, hnode _ hng]
      exact hRt q' hng hq P hP
  -- the field
  have hGT : TE.Gen Kc u0 S C ρT (.mul w (sgA ac L p q g)) := fun z ↦ by
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hSM : S ∈ adjoin Kc (insert u0 (insert S (insert C
        (ρT '' {t | t ∈ (TE.mul w (sgA ac L p q g)).nodes})))) :=
      subset_adjoin Kc _ (Or.inr (Or.inl rfl))
    have huM : u0 ∈ adjoin Kc (insert u0 (insert S (insert C
        (ρT '' {t | t ∈ (TE.mul w (sgA ac L p q g)).nodes})))) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hNM : ρ (arcN ac L) ∈ adjoin Kc (insert u0 (insert S (insert C
        (ρT '' {t | t ∈ (TE.mul w (sgA ac L p q g)).nodes})))) := by
      rw [hNv]
      cases ac
      · simpa [arcX, TE.val] using huM
      · simp only [arcX, TE.val]
        exact mul_mem (hQ _ _) huM
    intro v hv
    rcases hv with hv | ⟨n, hn, rfl⟩
    · rw [hv, hxS]
      exact mul_mem (inv_mem (hQ p _)) (add_mem hSM (neg_mem (hQ q _)))
    · rcases heg n hn with (hn' | hn') | hn'
      · rcases sgA_nodes_fwd ac L p q hL0 g n hn' with h1 | h1 | h1
        · rw [h1]
          exact hNM
        · rw [h1, ← hCdef]
          exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
        · rw [← hnode n hn']
          refine subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr ⟨_, ?_, rfl⟩)))
          show sgA ac L p q n ∈ (TE.mul w (sgA ac L p q g)).nodes
          simp only [TE.nodes, hw, List.nil_append]
          exact h1
      · rw [hn']
        exact hNM
      · rw [hn', ← hCdef]
        exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
  have key := @hDT _ ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' u0 S C ρT hDu hDS hDC
    hSC hRT hGT
  have hval : TE.val u0 S C ρT (.mul w (sgA ac L p q g)) = c * UE.val x ρ e := by
    show TE.val u0 S C ρT w * TE.val u0 S C ρT (sgA ac L p q g) = _
    rw [hvsub g (fun _ hs ↦ hs), hwv hCne u0 S ρT, hc]
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE c _ hc0)

/-- **One reading in `u` is correct** (`aCoreA_spec` with the factor `1/√(1 − L²)`
cancelled, or with the factor `dx/du = √(1 − L²)/p`). -/
theorem aReadA_spec (DT : TE → Option Bool) (hDT : TDOK DT)
    (ac : Bool) (L : UE) (p q : ℚ) (e : UE) (ans : Bool)
    (hok : aOKA ac L p q e (aReadA ac L p q e).1 = true)
    (h : DT (aReadA ac L p q e).2 = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [aOKA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hok
  obtain ⟨⟨⟨⟨⟨⟨hpl, hp⟩, hasin⟩, hroot⟩, hge⟩, heg⟩, htau⟩ := hok
  unfold aReadA at hge heg htau h
  rcases hdb : divBy (fun r ↦ decide (r = .root 2 (omL L))) e with _ | g
  · rw [hdb] at hge heg htau h
    exact aCoreA_spec DT hDT ac L p q e e _ ans hpl hp hasin hroot hge heg htau rfl h hC hconst
      x ρ hx hR hG fun hC0 u S ρT ↦ by
        simp only [TE.val]
        push_cast
        ring
  · rw [hdb] at hge heg htau h
    exact aCoreA_spec DT hDT ac L p q e g _ ans hpl hp hasin hroot hge heg htau rfl h hC hconst
      x ρ hx hR hG fun hC0 u S ρT ↦ by
        rw [divBy_val x ρ _ (ρ (.root 2 (omL L))) (fun r hr ↦ by
          simp only [decide_eq_true_eq] at hr
          rw [hr]; rfl) e g hdb]
        simp only [TE.val]
        push_cast
        field_simp

end ArcSpec

/-- **`aDecA` is correct** for a correct decision function `DT` of trigonometric
expressions. -/
theorem aDecA_ok (DT : TE → Option Bool) (hDT : TDOK DT) : UOK (aDecA DT) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold aDecA at h
  obtain ⟨r, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split_ifs at h with hok
  exact aReadA_spec DT hDT r.1 r.2.1 r.2.2.2 r.2.2.1 e ans hok h hC hconst x ρ hx hR hG

/-! ### Trigonometric expressions in `u` read through `T = exp(i u)` -/

/-- `i = root(−1, 2)`. -/
def kapU : UE := .root 2 (.cst (-1))

/-- `T = exp(i u)`. -/
def tU : UE := .exp (.mul kapU .x)

/-- `sin u = (T − 1/T)/(2i)`. -/
def sinU : UE := .mul (.add tU (.neg (.inv tU))) (.inv (.mul (.cst 2) kapU))

/-- `cos u = (T + 1/T)/2`. -/
def cosU : UE := .mul (.add tU (.inv tU)) (.cst (1 / 2))

/-- The node `i` of a trigonometric expression. -/
def kapT : TE := .root 2 (.cst (-1))

/-- **The reading through `T = exp(i u)`**, at every depth. -/
def teRd : TE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (teRd a) (teRd b)
  | .mul a b => .mul (teRd a) (teRd b)
  | .neg a => .neg (teRd a)
  | .inv a => .inv (teRd a)
  | .sin => sinU
  | .cos => cosU
  | .root n a => .root n (teRd a)
  | .exp a => .exp (teRd a)
  | .log a => .log (teRd a)
  | .atan a => .atan (teRd a)

/-- The reading back (used for the values of the nodes; checked on the nodes). -/
def bkT : UE → TE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (bkT a) (bkT b)
  | .mul a b =>
    if UE.mul a b = sinU then .sin else if UE.mul a b = cosU then .cos else .mul (bkT a) (bkT b)
  | .neg a => .neg (bkT a)
  | .inv a => .inv (bkT a)
  | .root n a => .root n (bkT a)
  | .exp a => .exp (bkT a)
  | .log a => .log (bkT a)
  | .atan a => .atan (bkT a)

/-- The checks: every node read back; no node read as `T`, none as `i` but `i` itself; `T` and
`i` occur in the reading. -/
def teOK (t : TE) : Bool :=
  t.nodes.all (fun n ↦ decide (bkT (teRd n) = n) && decide (teRd n ≠ tU) &&
    (decide (teRd n ≠ kapU) || decide (n = kapT))) &&
  decide (tU ∈ (teRd t).nodes) && decide (kapU ∈ (teRd t).nodes)

/-- **A decision function of unified expressions on the reading through `T = exp(i u)`.** -/
def teExp (D : UE → Option Bool) (t : TE) : Option Bool :=
  if teOK t then D (teRd t) else none

lemma teRd_nodes : ∀ (m : TE) (s : UE), s ∈ (teRd m).nodes →
    s = kapU ∨ s = tU ∨ ∃ n ∈ m.nodes, s = teRd n
  | .x, s, h => by simp [teRd, UE.nodes] at h
  | .cst _, s, h => by simp [teRd, UE.nodes] at h
  | .sin, s, h => by
    have h2 : s = kapU ∨ s = tU := by
      simp only [teRd, sinU, tU, kapU, UE.nodes, List.mem_append, List.mem_singleton,
        List.nil_append, List.append_nil] at h
      tauto
    rcases h2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  | .cos, s, h => by
    have h2 : s = kapU ∨ s = tU := by
      simp only [teRd, cosU, tU, kapU, UE.nodes, List.mem_append, List.mem_singleton,
        List.nil_append, List.append_nil] at h
      tauto
    rcases h2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  | .add a b, s, h => by
    simp only [teRd, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
    · rcases teRd_nodes b s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
  | .mul a b, s, h => by
    simp only [teRd, UE.nodes, List.mem_append] at h
    rcases h with h | h
    · rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
    · rcases teRd_nodes b s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
  | .neg a, s, h => by
    simp only [teRd, UE.nodes] at h
    rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
  | .inv a, s, h => by
    simp only [teRd, UE.nodes] at h
    rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
  | .root k a, s, h => by
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
    · exact Or.inr (Or.inr ⟨.root k a, by simp [TE.nodes], by rw [h]; rfl⟩)
  | .exp a, s, h => by
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
    · exact Or.inr (Or.inr ⟨.exp a, by simp [TE.nodes], by rw [h]; rfl⟩)
  | .log a, s, h => by
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
    · exact Or.inr (Or.inr ⟨.log a, by simp [TE.nodes], by rw [h]; rfl⟩)
  | .atan a, s, h => by
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rcases teRd_nodes a s h with h1 | h1 | ⟨n, hn, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨n, by simp [TE.nodes, hn], h1⟩)
    · exact Or.inr (Or.inr ⟨.atan a, by simp [TE.nodes], by rw [h]; rfl⟩)

lemma teRd_mem : ∀ (m n : TE), n ∈ m.nodes → teRd n ∈ (teRd m).nodes
  | .x, _, h => by simp [TE.nodes] at h
  | .cst _, _, h => by simp [TE.nodes] at h
  | .sin, _, h => by simp [TE.nodes] at h
  | .cos, _, h => by simp [TE.nodes] at h
  | .add a b, n, h => by
    simp only [TE.nodes, List.mem_append] at h
    simp only [teRd, UE.nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (teRd_mem a n h)
    · exact Or.inr (teRd_mem b n h)
  | .mul a b, n, h => by
    simp only [TE.nodes, List.mem_append] at h
    simp only [teRd, UE.nodes, List.mem_append]
    rcases h with h | h
    · exact Or.inl (teRd_mem a n h)
    · exact Or.inr (teRd_mem b n h)
  | .neg a, n, h => by
    simp only [TE.nodes] at h
    simpa only [teRd, UE.nodes] using teRd_mem a n h
  | .inv a, n, h => by
    simp only [TE.nodes] at h
    simpa only [teRd, UE.nodes] using teRd_mem a n h
  | .root k a, n, h => by
    simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (teRd_mem a n h)
    · exact Or.inr rfl
  | .exp a, n, h => by
    simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (teRd_mem a n h)
    · exact Or.inr rfl
  | .log a, n, h => by
    simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (teRd_mem a n h)
    · exact Or.inr rfl
  | .atan a, n, h => by
    simp only [TE.nodes, List.mem_append, List.mem_singleton] at h
    simp only [teRd, UE.nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (teRd_mem a n h)
    · exact Or.inr rfl

lemma teRd_root {n : TE} {k : ℕ} {a' : UE} (h : teRd n = .root k a') :
    ∃ a, n = .root k a ∧ teRd a = a' := by
  cases n <;> simp [teRd, sinU, cosU] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

lemma teRd_exp {n : TE} {a' : UE} (h : teRd n = .exp a') : ∃ a, n = .exp a ∧ teRd a = a' := by
  cases n <;> simp [teRd, sinU, cosU] at h
  exact ⟨_, rfl, h⟩

lemma teRd_log {n : TE} {a' : UE} (h : teRd n = .log a') : ∃ a, n = .log a ∧ teRd a = a' := by
  cases n <;> simp [teRd, sinU, cosU] at h
  exact ⟨_, rfl, h⟩

lemma teRd_atan {n : TE} {a' : UE} (h : teRd n = .atan a') :
    ∃ a, n = .atan a ∧ teRd a = a' := by
  cases n <;> simp [teRd, sinU, cosU] at h
  exact ⟨_, rfl, h⟩

lemma teRd_cst {n : TE} {c : ℚ} (h : teRd n = .cst c) : n = .cst c := by
  cases n <;> simp [teRd, sinU, cosU] at h
  rw [h]

set_option maxHeartbeats 6400000 in
-- the finite extension E(i), as in `runTrigN_spec`
/-- **`teExp D` is correct** for every correct `D`: the reading through `T = exp(i u)` is
realized in `E(i)` with `T = C + i S`. -/
theorem teExp_tdok (D : UE → Option Bool) (hD : UOK D) : TDOK (teExp D) := by
  intro t ans h Kc E _ _ _ _ _ _ _ _ hC _ x S C ρ hx hS hCd hSC hR hG
  classical
  unfold teExp at h
  split_ifs at h with hchk
  simp only [teOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    ne_eq] at hchk
  obtain ⟨⟨hnodes, htU⟩, hkU⟩ := hchk
  -- `i` in the algebraic closure, the node `i` of `t` when there is one
  obtain ⟨i, hi, hiκ⟩ : ∃ i : AlgebraicClosure E, i ^ 2 = -1 ∧
      (kapT ∈ t.nodes → i = algebraMap E (AlgebraicClosure E) (ρ kapT)) := by
    by_cases hk : kapT ∈ t.nodes
    · refine ⟨algebraMap E _ (ρ kapT), ?_, fun _ ↦ rfl⟩
      have h2 := hR.1 2 (.cst (-1)) hk
      rw [← map_pow]
      change algebraMap E _ (ρ (.root 2 (.cst (-1))) ^ 2) = -1
      rw [h2]
      simp [TE.val]
    · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure E)
        (by norm_num : 0 < 2)
      exact ⟨i, hi, fun h ↦ absurd h hk⟩
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    norm_num at hi
  have hi' : i′ = 0 := by
    have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  have hMc : DerivClosed (adjoin E ({i} : Set (AlgebraicClosure E))) := by
    have h := (derivClosed_bot (F := E) (K := AlgebraicClosure E)).adjoin_set {i} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hi']
      exact zero_mem _)
    rwa [bot_sup_eq] at h
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField E (AlgebraicClosure E),
      M = adjoin E ({i} : Set (AlgebraicClosure E)) := ⟨_, rfl⟩
  have hiM : i ∈ M := by rw [hMdef]; exact mem_adjoin_simple_self E i
  rw [← hMdef] at hMc
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M (AlgebraicClosure E) := differentialAlgebra_of_derivClosed hMc
  haveI : DifferentialAlgebra E M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure E) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  haveI : FiniteDimensional E M := by
    rw [hMdef]
    exact adjoin.finiteDimensional (IsIntegral.of_pow (by norm_num : 0 < 2)
      (by rw [hi]; exact isIntegral_one.neg))
  obtain ⟨iM, hiMdef⟩ : ∃ iM : M, iM = ⟨i, hiM⟩ := ⟨_, rfl⟩
  have hiM2 : iM ^ 2 = -1 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [hiMdef, map_pow, map_neg, map_one]
    exact hi
  have hiM' : iM′ = 0 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [map_zero, ← deriv_algebraMap, hiMdef]
    exact hi'
  have hiM0 : iM ≠ 0 := by
    intro h0
    rw [h0] at hiM2
    norm_num at hiM2
  -- the images
  obtain ⟨φ, hφ⟩ : ∃ φ : E →+* M, φ = algebraMap E M := ⟨_, rfl⟩
  have hφd : ∀ z : E, (φ z)′ = φ (z′) := fun z ↦ by rw [hφ, deriv_algebraMap]
  have hiκM : kapT ∈ t.nodes → iM = φ (ρ kapT) := fun hk ↦ by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [hiMdef, hφ]
    change i = algebraMap E (AlgebraicClosure E) (ρ kapT)
    exact hiκ hk
  obtain ⟨tM, htMdef⟩ : ∃ tM : M, tM = φ C + iM * φ S := ⟨_, rfl⟩
  have htM1 : tM * (φ C - iM * φ S) = 1 := by
    have hSCM : φ S ^ 2 + φ C ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hSC, map_one]
    rw [htMdef]
    linear_combination hSCM - φ S ^ 2 * hiM2
  have htM0 : tM ≠ 0 := left_ne_zero_of_mul_eq_one htM1
  have htinv : tM⁻¹ = φ C - iM * φ S := (eq_inv_of_mul_eq_one_right htM1).symm
  have htM' : tM′ = iM * tM := by
    rw [htMdef, map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hS, hCd, map_neg]
    linear_combination (-(φ S)) * hiM2
  -- the values of the nodes in `M`
  have hkt : kapU ≠ tU := by simp [kapU, tU]
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : UE → M, ρ' = fun s ↦
      if s = kapU then iM else if s = tU then tM else φ (ρ (bkT s)) := ⟨_, rfl⟩
  have hρ'κ : ρ' kapU = iM := by rw [hρ'def]; exact if_pos rfl
  have hρ'τ : ρ' tU = tM := by
    rw [hρ'def]
    show (if tU = kapU then iM else if tU = tU then tM else φ (ρ (bkT tU))) = tM
    rw [if_neg hkt.symm, if_pos rfl]
  have hρ'n : ∀ n ∈ t.nodes, ρ' (teRd n) = φ (ρ n) := fun n hn ↦ by
    obtain ⟨⟨hbk, hnt⟩, hnk⟩ := hnodes n hn
    rw [hρ'def]
    simp only
    by_cases h1 : teRd n = kapU
    · rw [if_pos h1]
      rcases hnk with h2 | h2
      · exact absurd h1 h2
      · rw [h2]; exact hiκM (h2 ▸ hn)
    · rw [if_neg h1, if_neg hnt, hbk]
  have hsub : ∀ m ∈ t.nodes, ∀ r ∈ m.nodes, r ∈ t.nodes := fun m hm r hr ↦
    TE.nodes_sub t m hm r hr
  -- the values of the reading
  have hv : ∀ m : TE, (∀ n ∈ m.nodes, n ∈ t.nodes) →
      UE.val (φ x) ρ' (teRd m) = φ (TE.val x S C ρ m) := by
    intro m
    induction m with
    | x => intro _; rfl
    | cst q => intro _; exact (map_ratCast φ q).symm
    | add a b iha ihb =>
      intro hm
      simp only [teRd, UE.val, TE.val, map_add]
      rw [iha (fun n hn ↦ hm n (by simp [TE.nodes, hn])),
        ihb (fun n hn ↦ hm n (by simp [TE.nodes, hn]))]
    | mul a b iha ihb =>
      intro hm
      simp only [teRd, UE.val, TE.val, map_mul]
      rw [iha (fun n hn ↦ hm n (by simp [TE.nodes, hn])),
        ihb (fun n hn ↦ hm n (by simp [TE.nodes, hn]))]
    | neg a iha =>
      intro hm
      simp only [teRd, UE.val, TE.val, map_neg]
      rw [iha (fun n hn ↦ hm n (by simpa [TE.nodes] using hn))]
    | inv a iha =>
      intro hm
      simp only [teRd, UE.val, TE.val, map_inv₀]
      rw [iha (fun n hn ↦ hm n (by simpa [TE.nodes] using hn))]
    | sin =>
      intro _
      have e1 : UE.val (φ x) ρ' tU = tM := hρ'τ
      have e2 : UE.val (φ x) ρ' kapU = iM := hρ'κ
      simp only [teRd, sinU, UE.val, TE.val]
      rw [e1, e2, htinv]
      have h2 : ((2 : ℚ) : M) * iM ≠ 0 := mul_ne_zero (by norm_num) hiM0
      rw [mul_inv_eq_iff_eq_mul₀ h2, htMdef]
      push_cast
      ring
    | cos =>
      intro _
      have e1 : UE.val (φ x) ρ' tU = tM := hρ'τ
      simp only [teRd, cosU, UE.val, TE.val]
      rw [e1, htinv, htMdef]
      push_cast
      ring
    | root k a _ =>
      intro hm
      exact hρ'n _ (hm (.root k a) (by simp [TE.nodes]))
    | exp a _ =>
      intro hm
      exact hρ'n _ (hm (.exp a) (by simp [TE.nodes]))
    | log a _ =>
      intro hm
      exact hρ'n _ (hm (.log a) (by simp [TE.nodes]))
    | atan a _ =>
      intro hm
      exact hρ'n _ (hm (.atan a) (by simp [TE.nodes]))
  have hvn : ∀ n ∈ t.nodes, ∀ (a : TE), (∀ r ∈ a.nodes, r ∈ n.nodes) →
      UE.val (φ x) ρ' (teRd a) = φ (TE.val x S C ρ a) := fun n hn a ha ↦
    hv a fun r hr ↦ hsub n hn r (ha r hr)
  -- the reading is realized in `M`
  have hR' : Realizes (φ x) ρ' (teRd t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k a' hmem
      rcases teRd_nodes t _ hmem with h1 | h1 | ⟨n, hn, h1⟩
      · obtain ⟨rfl, rfl⟩ : k = 2 ∧ a' = .cst (-1) := by simpa [kapU] using h1
        rw [show UE.root 2 (.cst (-1)) = kapU from rfl, hρ'κ, hiM2]
        simp [UE.val]
      · simp [tU] at h1
      · obtain ⟨a, rfl, rfl⟩ := teRd_root h1.symm
        have h3 : ρ' (UE.root k (teRd a)) = φ (ρ (TE.root k a)) := hρ'n _ hn
        rw [h3, hvn _ hn a (fun r hr ↦ by simp [TE.nodes, hr]), ← map_pow,
          hR.1 k a hn]
    · intro a' hmem
      rcases teRd_nodes t _ hmem with h1 | h1 | ⟨n, hn, h1⟩
      · simp [kapU] at h1
      · obtain rfl : a' = .mul kapU .x := by simpa [tU] using h1
        rw [show UE.exp (.mul kapU .x) = tU from rfl, hρ'τ]
        refine ⟨?_, htM0⟩
        have e2 : UE.val (φ x) ρ' kapU = iM := hρ'κ
        simp only [UE.val]
        rw [e2, htM', Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hx,
          map_one, mul_one]
      · obtain ⟨a, rfl, rfl⟩ := teRd_exp h1.symm
        have h3 : ρ' (UE.exp (teRd a)) = φ (ρ (TE.exp a)) := hρ'n _ hn
        rw [h3, hvn _ hn a (fun r hr ↦ by simp [TE.nodes, hr])]
        obtain ⟨hd, hne⟩ := hR.2.1 a hn
        exact ⟨by rw [hφd, hφd, hd, map_mul],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a' hmem
      rcases teRd_nodes t _ hmem with h1 | h1 | ⟨n, hn, h1⟩
      · simp [kapU] at h1
      · simp [tU] at h1
      · obtain ⟨a, rfl, rfl⟩ := teRd_log h1.symm
        have h3 : ρ' (UE.log (teRd a)) = φ (ρ (TE.log a)) := hρ'n _ hn
        rw [h3, hvn _ hn a (fun r hr ↦ by simp [TE.nodes, hr])]
        obtain ⟨hd, hne⟩ := hR.2.2.1 a hn
        exact ⟨by rw [hφd, hφd, hd, map_div₀],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a' hmem
      rcases teRd_nodes t _ hmem with h1 | h1 | ⟨n, hn, h1⟩
      · simp [kapU] at h1
      · simp [tU] at h1
      · obtain ⟨a, rfl, rfl⟩ := teRd_atan h1.symm
        have h3 : ρ' (UE.atan (teRd a)) = φ (ρ (TE.atan a)) := hρ'n _ hn
        rw [h3, hvn _ hn a (fun r hr ↦ by simp [TE.nodes, hr])]
        obtain ⟨hd, hne⟩ := hR.2.2.2.1 a hn
        refine ⟨by rw [hφd, hφd, hd, map_div₀, map_add, map_one, map_pow], fun h0 ↦ hne ?_⟩
        apply φ.injective
        rw [map_zero, map_add, map_one, map_pow]
        exact h0
    · intro c hmem hc1 P hP
      rcases teRd_nodes t _ hmem with h1 | h1 | ⟨n, hn, h1⟩
      · simp [kapU] at h1
      · simp [tU] at h1
      · obtain ⟨a, rfl, ha⟩ := teRd_log h1.symm
        obtain rfl := teRd_cst ha
        have h2 := hR.2.2.2.2 c hn hc1 P hP
        have h3 : ρ' (UE.log (.cst c)) = φ (ρ (TE.log (.cst c))) := hρ'n _ hn
        rw [h3]
        intro h0
        apply h2
        apply φ.injective
        rw [map_zero, ← h0, Polynomial.hom_eval₂,
          Subsingleton.elim (φ.comp (algebraMap ℚ E)) (algebraMap ℚ M)]
  have hC' : ∀ c : constants M, c′ = 0 := fun _ ↦ rfl
  have hconst' : ∀ z : M, z′ = 0 → z ∈ Set.range (algebraMap (constants M) M) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hx' : (φ x)′ = 1 := by rw [hφd, hx, map_one]
  -- generation
  have hG' : Gen (constants M) (φ x) ρ' (teRd t) := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (insert (φ x) (ρ' '' {s | s ∈ (teRd t).nodes}))).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert _ _)
    have hnT : ∀ s ∈ (teRd t).nodes, ρ' s ∈ Ts := fun s hs ↦ by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    have hiT : iM ∈ Ts := hcT _ hiM'
    have htT : tM ∈ Ts := by
      have := hnT _ htU
      rwa [hρ'τ] at this
    have hSM : φ S ∈ Ts := by
      have hne : iM + iM ≠ 0 := by
        intro h0
        have : (2 : M) * iM = 0 := by linear_combination h0
        exact hiM0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
      have hSe : φ S = (tM - tM⁻¹) / (iM + iM) := by
        rw [eq_div_iff hne, htinv, htMdef]
        ring
      rw [hSe]
      exact div_mem (sub_mem htT (inv_mem htT)) (add_mem hiT hiT)
    have hCM : φ C ∈ Ts := by
      have hCe : φ C = tM - iM * φ S := by rw [htMdef]; ring
      rw [hCe]
      exact sub_mem htT (mul_mem hiT hSM)
    have hET : ∀ z : E, φ z ∈ Ts := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          (insert x (insert S (insert C (ρ '' {s | s ∈ t.nodes}))))) := hG z
      have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪
          (insert x (insert S (insert C (ρ '' {s | s ∈ t.nodes}))))) ≤ Ts.comap φ := by
        rw [Subfield.closure_le]
        rintro w (⟨k, rfl⟩ | hw)
        · exact hcT _ (by rw [hφd, deriv_algebraMap, hC, map_zero, map_zero])
        · rcases hw with hw | hw | hw | ⟨s, hs, rfl⟩
          · rw [hw]; exact hxT
          · rw [hw]; exact hSM
          · rw [hw]; exact hCM
          · change φ (ρ s) ∈ Ts
            rw [← hρ'n s hs]
            exact hnT _ (teRd_mem t s hs)
      exact hle hz
    rintro ⟨zv, hzv⟩
    have hzM : zv ∈
        Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) := by
      have h2 : zv ∈ adjoin E ({i} : Set (AlgebraicClosure E)) := by rw [← hMdef]; exact hzv
      exact h2
    have hle : Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) ≤
        Ts.map (algebraMap M (AlgebraicClosure E)) := by
      rw [Subfield.closure_le]
      rintro w (⟨k, rfl⟩ | hw)
      · exact ⟨φ k, hET k, by rw [hφ]; rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨iM, hiT, by rw [hiMdef]; rfl⟩
    obtain ⟨z', hz'T, hz'⟩ := hle hzM
    have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
    rw [hzz, hTs] at hz'T
    exact hz'T
  have key := hD (teRd t) ans h _ _ hC' hconst' (φ x) ρ' hx' hR' hG'
  rw [hv t (fun _ h ↦ h), hφ] at key
  exact key.trans
    (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional _)

/-! ### The decider -/

/-- **Arcsines and arccosines of linear arguments beside sines, cosines and exponentials**: the
reading in `u` (`aDecA`), then the reading through `T = exp(i u)` (`teExp`), then `D`. -/
def asTrig (D : UE → Option Bool) (e : UE) : Option Bool := aDecA (teExp D) e

theorem asTrig_ok (D : UE → Option Bool) (hD : UOK D) : UOK (asTrig D) :=
  aDecA_ok _ (teExp_tdok D hD)

/-- With a133's `tqChain`. -/
def asTq (e : UE) : Option Bool := asTrig tqChain e

theorem asTq_ok : UOK asTq := asTrig_ok tqChain tqChain_ok

/-! ### Another square root of a multiple of `1 − L²` -/

/-- A quadratic polynomial `c₀ + c₁ x + c₂ x²` read from the tree. -/
def quadOf : UE → Option (ℚ × ℚ × ℚ)
  | .x => some (0, 1, 0)
  | .cst c => some (c, 0, 0)
  | .add a b =>
    match quadOf a, quadOf b with
    | some (a₀, a₁, a₂), some (b₀, b₁, b₂) => some (a₀ + b₀, a₁ + b₁, a₂ + b₂)
    | _, _ => none
  | .neg a =>
    match quadOf a with
    | some (a₀, a₁, a₂) => some (-a₀, -a₁, -a₂)
    | none => none
  | .mul a b =>
    match quadOf a, quadOf b with
    | some (a₀, a₁, a₂), some (b₀, b₁, b₂) =>
      if a₁ * b₂ + a₂ * b₁ = 0 ∧ a₂ * b₂ = 0 then
        some (a₀ * b₀, a₀ * b₁ + a₁ * b₀, a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
      else none
    | _, _ => none
  | .inv a =>
    match quadOf a with
    | some (a₀, a₁, a₂) => if a₁ = 0 ∧ a₂ = 0 ∧ a₀ ≠ 0 then some (a₀⁻¹, 0, 0) else none
    | none => none
  | _ => none

lemma quadOf_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (a : UE) (c₀ c₁ c₂ : ℚ), quadOf a = some (c₀, c₁, c₂) →
      UE.val x ρ a = (c₀ : E) + (c₁ : E) * x + (c₂ : E) * x ^ 2
  | .x, c₀, c₁, c₂, h => by
    simp only [quadOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [UE.val]
  | .cst c, c₀, c₁, c₂, h => by
    simp only [quadOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [UE.val]
  | .add a b, c₀, c₁, c₂, h => by
    rcases ha : quadOf a with _ | ⟨a₀, a₁, a₂⟩ <;> rcases hb : quadOf b with _ | ⟨b₀, b₁, b₂⟩ <;>
      simp only [quadOf, ha, hb, reduceCtorEq] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, quadOf_val x ρ a a₀ a₁ a₂ ha, quadOf_val x ρ b b₀ b₁ b₂ hb]
    push_cast; ring
  | .neg a, c₀, c₁, c₂, h => by
    rcases ha : quadOf a with _ | ⟨a₀, a₁, a₂⟩ <;> simp only [quadOf, ha, reduceCtorEq] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, quadOf_val x ρ a a₀ a₁ a₂ ha]
    push_cast; ring
  | .mul a b, c₀, c₁, c₂, h => by
    rcases ha : quadOf a with _ | ⟨a₀, a₁, a₂⟩ <;> rcases hb : quadOf b with _ | ⟨b₀, b₁, b₂⟩ <;>
      simp only [quadOf, ha, hb, reduceCtorEq] at h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, quadOf_val x ρ a a₀ a₁ a₂ ha, quadOf_val x ρ b b₀ b₁ b₂ hb]
    have e1 : ((a₁ * b₂ + a₂ * b₁ : ℚ) : E) = 0 := by rw [h1.1]; simp
    have e2 : ((a₂ * b₂ : ℚ) : E) = 0 := by rw [h1.2]; simp
    push_cast at e1 e2 ⊢
    linear_combination x ^ 3 * e1 + x ^ 4 * e2
  | .inv a, c₀, c₁, c₂, h => by
    rcases ha : quadOf a with _ | ⟨a₀, a₁, a₂⟩ <;> simp only [quadOf, ha, reduceCtorEq] at h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [UE.val, quadOf_val x ρ a a₀ a₁ a₂ ha, h1.1, h1.2.1]
    push_cast; ring
  | .root _ _, _, _, _, h => by simp [quadOf] at h
  | .exp _, _, _, _, h => by simp [quadOf] at h
  | .log _, _, _, _, h => by simp [quadOf] at h
  | .atan _, _, _, _, h => by simp [quadOf] at h

/-- The ratio `a/b` of two proportional quadratics (from the first nonzero coefficient of `b`). -/
def ratK (a₀ a₁ a₂ b₀ b₁ b₂ : ℚ) : ℚ :=
  if b₀ ≠ 0 then a₀ / b₀ else if b₁ ≠ 0 then a₁ / b₁ else a₂ / b₂

/-- `c` with `a = c² b` (rational `c > 0`), for `r = √a`, `y = √b` quadratic. -/
def sqRatio (r y : UE) : Option ℚ :=
  match r, y with
  | .root 2 a, .root 2 b =>
    match quadOf a, quadOf b with
    | some (a₀, a₁, a₂), some (b₀, b₁, b₂) =>
      if a₀ = ratK a₀ a₁ a₂ b₀ b₁ b₂ * b₀ ∧ a₁ = ratK a₀ a₁ a₂ b₀ b₁ b₂ * b₁ ∧
          a₂ = ratK a₀ a₁ a₂ b₀ b₁ b₂ * b₂ ∧
          Rat.sqrt (ratK a₀ a₁ a₂ b₀ b₁ b₂) * Rat.sqrt (ratK a₀ a₁ a₂ b₀ b₁ b₂) =
            ratK a₀ a₁ a₂ b₀ b₁ b₂ ∧ 0 < Rat.sqrt (ratK a₀ a₁ a₂ b₀ b₁ b₂)
      then some (Rat.sqrt (ratK a₀ a₁ a₂ b₀ b₁ b₂)) else none
    | _, _ => none
  | _, _ => none

lemma sqRatio_val {r y : UE} {c : ℚ} (h : sqRatio r y = some c) {E : Type*} [Field E]
    [CharZero E] (x : E) (ρ : UE → E) :
    ∃ a b, r = .root 2 a ∧ y = .root 2 b ∧ UE.val x ρ a = (c : E) ^ 2 * UE.val x ρ b := by
  unfold sqRatio at h
  split at h
  · rename_i a b
    split at h
    · rename_i a₀ a₁ a₂ b₀ b₁ b₂ hqa hqb
      split_ifs at h with h1
      obtain rfl := Option.some.inj h
      refine ⟨a, b, rfl, rfl, ?_⟩
      rw [quadOf_val x ρ a a₀ a₁ a₂ hqa, quadOf_val x ρ b b₀ b₁ b₂ hqb]
      obtain ⟨h0, h1', h2, hc, -⟩ := h1
      have hc' : ((Rat.sqrt (ratK a₀ a₁ a₂ b₀ b₁ b₂) : ℚ) : E) ^ 2 =
          ((ratK a₀ a₁ a₂ b₀ b₁ b₂ : ℚ) : E) := by
        rw [← Rat.cast_pow, pow_two, hc]
      rw [hc']
      have e0 : (a₀ : E) = (ratK a₀ a₁ a₂ b₀ b₁ b₂ : E) * b₀ := by exact_mod_cast h0
      have e1 : (a₁ : E) = (ratK a₀ a₁ a₂ b₀ b₁ b₂ : E) * b₁ := by exact_mod_cast h1'
      have e2 : (a₂ : E) = (ratK a₀ a₁ a₂ b₀ b₁ b₂ : E) * b₂ := by exact_mod_cast h2
      linear_combination e0 + x * e1 + x ^ 2 * e2
    · cases h
  · cases h

/-- `e` with the node `r` replaced by `s · y`. -/
def sgnReplK (r y : UE) (s : ℚ) (e : UE) : UE := UE.repl r (.mul (.cst s) y) e

/-- **The decision with `r = ± c y`** (`r² = c² y²`): the decisions of `D` for the two signs,
when they agree. -/
def rootSgnK (D : UE → Option Bool) (r y e : UE) : Option Bool :=
  match sqRatio r y with
  | some c =>
    if decide (r ∈ e.nodes) && decide (y ∈ e.nodes) &&
        replOK r (.mul (.cst c) y) (sgnReplK r y c e) e &&
        replOK r (.mul (.cst (-c)) y) (sgnReplK r y (-c) e) e then
      (D (sgnReplK r y c e)).bind fun b₁ ↦ (D (sgnReplK r y (-c) e)).bind fun b₂ ↦
        if b₁ = b₂ then some b₁ else none
    else none
  | none => none

/-- **`rootSgnK` is correct** for a correct `D`, in every realization (whatever the sign of
`r/(c y)` in it). -/
theorem rootSgnK_ok (D : UE → Option Bool) (hD : UOK D) (r y : UE) :
    UOK (fun e ↦ rootSgnK D r y e) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  simp only [rootSgnK] at h
  split at h
  · rename_i c hc
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hr, hy⟩, hok₁⟩, hok₂⟩ := hok
    obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hb
    subst hb
    obtain rfl := Option.some.inj h
    obtain ⟨a, b, rfl, rfl, hab⟩ := sqRatio_val hc x ρ
    have hsq2 : ρ (.root 2 a) ^ 2 = ((c : F) * ρ (.root 2 b)) ^ 2 := by
      rw [hR.1 2 a hr, mul_pow, hR.1 2 b hy, hab]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₁ x ρ hR hG (by
        simp [UE.val, hpos])
      have key := hD _ _ h₁ K F hC hconst x _ hx hR' hG'
      rw [hval] at key
      exact key
    · obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hok₂ x ρ hR hG (by
        simp [UE.val, hneg])
      have key := hD _ _ h₂ K F hC hconst x _ hx hR' hG'
      rw [hval] at key
      exact key
  · cases h

/-- The square roots of `e` other than `√(1 − L²)` with a radicand `c²(1 − L²)`. -/
def sgnCands (e : UE) : List (UE × UE) :=
  (findArc e).flatMap fun (r : Bool × UE × ℚ × ℚ) ↦
    (e.nodes.eraseDups.filter fun n ↦
      decide (n ≠ .root 2 (omL r.2.1)) && (sqRatio n (.root 2 (omL r.2.1))).isSome).map
      fun n ↦ (n, .root 2 (omL r.2.1))

/-- `D` as it is, else after one or two other square roots of a multiple of `1 − L²` are
written `± c √(1 − L²)`. -/
def sgnTry (D : UE → Option Bool) (e : UE) : Option Bool :=
  (D e).orElse fun _ ↦ (sgnCands e).findSome? fun (ry : UE × UE) ↦
    rootSgnK (fun e' ↦ (D e').orElse fun _ ↦ (sgnCands e').findSome? fun (ry' : UE × UE) ↦
      rootSgnK D ry'.1 ry'.2 e') ry.1 ry.2 e

theorem sgnTry_ok (D : UE → Option Bool) (hD : UOK D) : UOK (sgnTry D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  have h2 : UOK (fun e' ↦ (D e').orElse fun _ ↦ (sgnCands e').findSome? fun (ry' : UE × UE) ↦
      rootSgnK D ry'.1 ry'.2 e') := by
    intro e' ans' h' K' F' _ _ _ _ _ _ _ _ hC' hconst' x' ρ' hx' hR' hG'
    dsimp only at h'
    cases h1 : D e' with
    | none =>
      rw [h1] at h'
      obtain ⟨a, -, h'⟩ := List.exists_of_findSome?_eq_some h'
      exact rootSgnK_ok D hD a.1 a.2 e' ans' h' K' F' hC' hconst' x' ρ' hx' hR' hG'
    | some b =>
      rw [h1] at h'
      obtain rfl := Option.some.inj h'
      exact hD e' b h1 K' F' hC' hconst' x' ρ' hx' hR' hG'
  unfold sgnTry at h
  cases h1 : D e with
  | none =>
    rw [h1] at h
    obtain ⟨a, -, h⟩ := List.exists_of_findSome?_eq_some h
    exact rootSgnK_ok _ h2 a.1 a.2 e ans h K F hC hconst x ρ hx hR hG
  | some b =>
    rw [h1] at h
    obtain rfl := Option.some.inj h
    exact hD e b h1 K F hC hconst x ρ hx hR hG

/-- **The decider of the tool**: `asTq`, also after other square roots of a multiple of
`1 − L²` are written `± c √(1 − L²)` (both signs agreeing). -/
def asTqS (e : UE) : Option Bool := sgnTry asTq e

theorem asTqS_ok : UOK asTqS := sgnTry_ok asTq asTq_ok

/-! ### Another square root of a multiple of `1 − L²` on its real branch -/

/-- A plan of `RealBranch` (untrusted `brCands`, checked by `BRPlan.ok`) for a square root whose
radicand is a multiple of `1 − L²`, `L` the argument of an arc node: `√(9 − x²) = 3√(1 − x²/9)`. -/
def asBrFind (e : UE) : Option BRPlan :=
  (brCands e).find? fun pl ↦ pl.ok e && (findArc e).any fun r ↦ decide (pl.s = omL r.2.1)

/-- **`asTq` with that root read on its real branch.** -/
def asBr (e : UE) : Option Bool :=
  match asBrFind e with
  | some pl => brRun asTq pl e
  | none => none

/-- **`asBr` is correct** under `RealBranch` for the plan of `asBrFind` (true of the real
principal roots, `realBranch_real`). -/
theorem asBr_spec (e : UE) (ans : Bool) (h : asBr e = some ans) {K' F' : Type} [Field K']
    [Field F'] [Algebra K' F'] [Differential K'] [Differential F'] [DifferentialAlgebra K' F']
    [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, asBrFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold asBr at h
  split at h
  next pl hpl => exact brRun_spec _ asTq_ok pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

end AT

end Uni
