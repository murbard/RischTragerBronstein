import RischTragerBronstein.Mixed.UnifiedResTrig
import RischTragerBronstein.Mixed.ResAlgPrim

/-!
# The arctangent of `x` over a radical curve: not elementary by a non-constant residue

`g(x, y) · R(atan x)` with `yⁿ = p(x)` of any genus. `θ = atan x` is a primitive with
`θ′ = η = 1/(x² + 1)`, not a logarithm over `ℚ`, so it is not a level of the mixed towers of the
library (`tests/slow.txt`: `√(x³+1)/(x atan²x)`). As in `Mixed/UnifiedResTrig.lean`:
the expression is a product `g · r` (`resSplitQ`), `r = a₂/(θ − α)² + a₁/(θ − α) + P/Q` at a
rational `α` with `Q(α) ≠ 0` (`resPoleChkP`), and with `h = g/η` the element
`(a₁ h η + a₂ h′)/η` of the function field of the curve is not a constant (zero test of the code
of its derivative).

**`resAtanD_spec`**: an answer of `resAtanD` (always *not elementary*) is the decision in every
differential field realizing the nodes (`not_elementary_prim_curve`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace UE

/-- The fraction of polynomials in `θ` over `ℚ` of an expression in the node `rθ`. -/
def resToFrQ (rθ : UE) : UE → Option (CPoly ℚ × CPoly ℚ)
  | .x => none
  | .cst q => some ([q], [1])
  | .add a b => (resToFrQ rθ a).bind fun u ↦ (resToFrQ rθ b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (resToFrQ rθ a).bind fun u ↦ (resToFrQ rθ b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (resToFrQ rθ a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (resToFrQ rθ a).bind fun u ↦ if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan a => if UE.atan a = rθ then some ([0, 1], [1]) else none

lemma resToFrQ_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (rθ : UE)
    (hinj : ∀ P : ℚ[X], eval₂ (algebraMap ℚ E) (ρ rθ) P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly ℚ × CPoly ℚ), resToFrQ rθ e = some w →
      toPoly w.2 ≠ 0 ∧ val x ρ e = eval₂ (algebraMap ℚ E) (ρ rθ) (toPoly w.1) /
        eval₂ (algebraMap ℚ E) (ρ rθ) (toPoly w.2)
  | .x, w, h => by cases h
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, CPoly.toPoly]
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFrQ_val x ρ rθ hinj a u hu
    obtain ⟨hv0, hvb⟩ := resToFrQ_val x ρ rθ hinj b v hv
    have hu1 : eval₂ (algebraMap ℚ E) (ρ rθ) (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ (algebraMap ℚ E) (ρ rθ) (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [val, hua, hvb, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFrQ_val x ρ rθ hinj a u hu
    obtain ⟨hv0, hvb⟩ := resToFrQ_val x ρ rθ hinj b v hv
    have hu1 : eval₂ (algebraMap ℚ E) (ρ rθ) (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ (algebraMap ℚ E) (ρ rθ) (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFrQ_val x ρ rθ hinj a u hu
    refine ⟨hu0, ?_⟩
    rw [val, hua, toPoly_neg, eval₂_neg, neg_div]
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFrQ_val x ρ rθ hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    refine ⟨hn0, ?_⟩
    rw [val, hua, inv_div]
  | .root _ _, w, h => by cases h
  | .exp _, w, h => by cases h
  | .log _, w, h => by cases h
  | .atan a, w, h => by
    unfold resToFrQ at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [val, hr]
    simp [CPoly.toPoly]

/-- A leaf of the product: an expression in `θ` (the second factor) or in `x`, `y`. -/
def resLeafQ (O : COps (LC 0)) (ry rθ : UE) (e : UE) : Option (UE × UE) :=
  if (resToFrQ rθ e).isSome then some (.cst 1, e)
  else if (resGComp O ry e).isSome then some (e, .cst 1) else none

/-- **The expression as a product** `g · r`, `g` in `x`, `y` and `r` in `θ`. -/
def resSplitQ (O : COps (LC 0)) (ry rθ : UE) : UE → Option (UE × UE)
  | .mul a b => (resLeafQ O ry rθ (.mul a b)).orElse fun _ ↦
      (resSplitQ O ry rθ a).bind fun u ↦ (resSplitQ O ry rθ b).bind fun v ↦
        some (.mul u.1 v.1, .mul u.2 v.2)
  | .inv a => (resLeafQ O ry rθ (.inv a)).orElse fun _ ↦
      (resSplitQ O ry rθ a).bind fun u ↦ some (.inv u.1, .inv u.2)
  | .neg a => (resLeafQ O ry rθ (.neg a)).orElse fun _ ↦
      (resSplitQ O ry rθ a).bind fun u ↦ some (.neg u.1, u.2)
  | .x => resLeafQ O ry rθ .x
  | .cst q => resLeafQ O ry rθ (.cst q)
  | .add a b => resLeafQ O ry rθ (.add a b)
  | .root n a => resLeafQ O ry rθ (.root n a)
  | .exp a => resLeafQ O ry rθ (.exp a)
  | .log a => resLeafQ O ry rθ (.log a)
  | .atan a => resLeafQ O ry rθ (.atan a)

lemma resLeafQ_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps (LC 0)) (ry rθ : UE)
    (e : UE) (w : UE × UE) (h : resLeafQ O ry rθ e = some w) :
    val x ρ e = val x ρ w.1 * val x ρ w.2 := by
  unfold resLeafQ at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    simp [UE.val]
  · obtain rfl := Option.some.inj h
    simp [UE.val]

lemma resSplitQ_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps (LC 0)) (ry rθ : UE) :
    ∀ (e : UE) (w : UE × UE), resSplitQ O ry rθ e = some w →
      val x ρ e = val x ρ w.1 * val x ρ w.2
  | .mul a b, w, h => by
    unfold resSplitQ at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact resLeafQ_val x ρ O ry rθ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val]
      rw [resSplitQ_val x ρ O ry rθ a u hu, resSplitQ_val x ρ O ry rθ b v hv]
      ring
  | .inv a, w, h => by
    unfold resSplitQ at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact resLeafQ_val x ρ O ry rθ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val]
      rw [resSplitQ_val x ρ O ry rθ a u hu, mul_inv]
  | .neg a, w, h => by
    unfold resSplitQ at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact resLeafQ_val x ρ O ry rθ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val]
      rw [resSplitQ_val x ρ O ry rθ a u hu, neg_mul]
  | .x, w, h => resLeafQ_val x ρ O ry rθ _ w h
  | .cst q, w, h => resLeafQ_val x ρ O ry rθ _ w h
  | .add a b, w, h => resLeafQ_val x ρ O ry rθ _ w h
  | .root n a, w, h => resLeafQ_val x ρ O ry rθ _ w h
  | .exp a, w, h => resLeafQ_val x ρ O ry rθ _ w h
  | .log a, w, h => resLeafQ_val x ρ O ry rθ _ w h
  | .atan a, w, h => resLeafQ_val x ρ O ry rθ _ w h

end UE

/-- The check of the data at `α`, without a condition on `α`. -/
def resPoleChkP (N D : CPoly ℚ) (α a₁ a₂ : ℚ) (P Q : CPoly ℚ) : Bool :=
  CPoly.beq (CPoly.mul N (CPoly.mul (CPoly.mul [-α, 1] [-α, 1]) Q))
      (CPoly.mul (CPoly.add (CPoly.add (CPoly.mul [a₂] Q) (CPoly.mul [a₁] (CPoly.mul [-α, 1] Q)))
        (CPoly.mul P (CPoly.mul [-α, 1] [-α, 1]))) D) &&
    decide (resHorner α Q ≠ 0)

lemma resPoleChkP_eval {E : Type*} [Field E] (ι : ℚ →+* E) (θ : E) (N D : CPoly ℚ) (α a₁ a₂ : ℚ)
    (P Q : CPoly ℚ) (h : resPoleChkP N D α a₁ a₂ P Q = true)
    (hinj : ∀ W : ℚ[X], eval₂ ι θ W = 0 → W = 0) (hD : toPoly D ≠ 0) :
    (toPoly Q).eval α ≠ 0 ∧
      eval₂ ι θ (toPoly N) / eval₂ ι θ (toPoly D) =
        ι a₂ / (θ - ι α) ^ 2 + ι a₁ / (θ - ι α) +
          eval₂ ι θ (toPoly P) / eval₂ ι θ (toPoly Q) := by
  simp only [resPoleChkP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hid, hQα⟩ := h
  rw [resHorner_eq] at hQα
  refine ⟨hQα, ?_⟩
  have hid' := congrArg (eval₂ ι θ) ((CPoly.beq_iff _ _).mp hid)
  simp only [toPoly_mul, toPoly_add, toPoly_cons, toPoly_nil, eval₂_mul, eval₂_add, eval₂_C,
    eval₂_X, mul_zero, add_zero, mul_one, map_neg, eval₂_neg, map_one] at hid'
  have hQ0 : toPoly Q ≠ 0 := fun h0 ↦ hQα (by rw [h0, eval_zero])
  have hQθ : eval₂ ι θ (toPoly Q) ≠ 0 := fun h0 ↦ hQ0 (hinj _ h0)
  have hDθ : eval₂ ι θ (toPoly D) ≠ 0 := fun h0 ↦ hD (hinj _ h0)
  have hθα : θ - ι α ≠ 0 := by
    intro h0
    have h1 : eval₂ ι θ (X - C α : ℚ[X]) = 0 := by rw [eval₂_sub, eval₂_X, eval₂_C, h0]
    exact X_sub_C_ne_zero α (hinj _ h1)
  rw [div_add_div _ _ (pow_ne_zero 2 hθα) hθα,
    div_add_div _ _ (mul_ne_zero (pow_ne_zero 2 hθα) hθα) hQθ,
    div_eq_div_iff hDθ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hθα) hθα) hQθ)]
  linear_combination (θ - ι α) * hid'

/-- The code of `η = 1/(x² + 1)`. -/
def resEtaC (O : COps (LC 0)) : LC 0 :=
  O.inv (O.add (O.mul xCode xCode) (cCode 1))

/-- The run at `α` with a pole of order `2` or `1`. -/
def resAtanAt (n : ℕ) (p : CPoly ℚ) (a : UE) (α : ℚ) (two : Bool) (e : UE) : Option Bool :=
  let O := MO (kumC n p) resKs0 0
  (UE.resSplitQ O (.root n a) (.atan .x) e).bind fun gr ↦
    (UE.resGComp O (.root n a) gr.1).bind fun q ↦
      (UE.resToFrQ (.atan .x) gr.2).bind fun ND ↦
        let d := resPoleData ND.1 ND.2 α two
        let ηc := resEtaC O
        let hc := O.mul q (O.inv ηc)
        let wc := O.mul (O.add (O.mul (cCode d.1) (O.mul hc ηc)) (O.mul (cCode d.2.1) (O.deriv hc)))
          (O.inv ηc)
        if resPoleChkP ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 ∧ O.isZero (O.deriv wc) = false then
          some false
        else none

/-- **The arctangent of `x` over a radical curve, non-constant residue.** The radical
`root n a`, `a` a polynomial; the expression is `g(x, y) · r(atan x)`, and at one of the
rational points `αs` the residue coefficient divided by `η` is not a constant. The only answer
is *not elementary*. -/
def resAtanD (n : ℕ) (a : UE) (αs : List ℚ) (e : UE) : Option Bool :=
  (polyOf a).bind fun p ↦
    if kumOK n (trim p) && squarefreeCheck ([1, 0, 1] : CPoly ℚ) &&
        decide (UE.atan .x ∈ e.nodes) && decide (UE.root n a ∈ e.nodes) &&
        e.nodes.all (fun s ↦ decide (s = .atan .x ∨ s = .root n a)) then
      αs.findSome? fun α ↦
        (resAtanAt n (trim p) a α true e).orElse fun _ ↦ resAtanAt n (trim p) a α false e
    else none

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the assembly of the data for `not_elementary_prim_curve`
theorem resAtanAt_spec (n : ℕ) (p : CPoly ℚ) (a : UE) (α : ℚ) (two : Bool) (e : UE)
    (ans : Bool) (h : resAtanAt n p a α two e = some ans) (hk : kumOK n p = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hy : ρ (.root n a) ^ n = aeval x (toPoly p))
    (hθ : (ρ (.atan .x))′ = 1 / (1 + x ^ 2)) (hx2 : 1 + x ^ 2 ≠ 0)
    (hs1 : squarefreeCheck ([1, 0, 1] : CPoly ℚ) = true)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root n a), ρ (.atan .x)} : Set E)) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  unfold resAtanAt at h
  obtain ⟨gr, hgr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split_ifs at h with hchk
  obtain rfl := Option.some.inj h
  simp only [Bool.false_eq_true, false_iff]
  obtain ⟨hchk, hwz⟩ := hchk
  have hk' := hk
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hn, hsqc⟩, hlen⟩ := hk'
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  have hyC : ρ (.root n a) ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc)) := by
    rw [aeval_map_algebraMap]; exact hy
  obtain ⟨T, hT0, hSx, hSy⟩ :=
    exists_kumBase hC hconst x (ρ (.root n a)) hx n hn p hsq hdeg hyC resKs0
  have hTr : T.Tr 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  set O := MO (kumC n p) resKs0 0 with hO
  have evMul : ∀ u v : LC 0, T.ev 0 (O.mul u v) = T.ev 0 u * T.ev 0 v := fun u v ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP]
  have evAdd : ∀ u v : LC 0, T.ev 0 (O.add u v) = T.ev 0 u + T.ev 0 v := fun u v ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_add, IntermediateField.coe_add, T.sem_MP, T.sem_MP]
  have evInv : ∀ u : LC 0, T.ev 0 (O.inv u) = (T.ev 0 u)⁻¹ := fun u ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_inv, IntermediateField.coe_inv, T.sem_MP]
  have evDer : ∀ u : LC 0, T.ev 0 (O.deriv u) = (T.ev 0 u)′ := fun u ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_deriv, MTower.coe_deriv, T.sem_MP]
  have hgv : T.ev 0 q = val x ρ gr.1 := resGComp_val T hTr x ρ _ hSx hSy gr.1 q hq
  -- `η`
  have hηv : T.ev 0 (resEtaC O) = (aeval x (1 : ℚ[X]) / aeval x (X ^ 2 + C 1 : ℚ[X]) : E) := by
    have keyη : ∀ c1 c2 : LC 0, T.ev 0 (O.inv (O.add (O.mul c1 c1) c2)) =
        (T.ev 0 c1 * T.ev 0 c1 + T.ev 0 c2)⁻¹ := fun c1 c2 ↦ by rw [evInv, evAdd, evMul]
    have h1 : T.ev 0 (resEtaC O) = (T.ev 0 xCode * T.ev 0 xCode + T.ev 0 (cCode 1))⁻¹ :=
      keyη xCode (cCode 1)
    rw [h1, ev0_x, ev0_c, hSx]
    simp only [map_one, map_add, map_pow, aeval_X, aeval_C, Rat.cast_one]
    rw [one_div, pow_two]
  set η : E := aeval x (1 : ℚ[X]) / aeval x (X ^ 2 + C 1 : ℚ[X]) with hη
  have hη1 : η = 1 / (1 + x ^ 2) := by
    rw [hη]
    simp only [map_one, map_add, map_pow, aeval_X, aeval_C]
    rw [add_comm]
  have hη0 : η ≠ 0 := by rw [hη1]; exact one_div_ne_zero hx2
  -- `h = g/η`
  have hhv : T.ev 0 (O.mul q (O.inv (resEtaC O))) = val x ρ gr.1 / η := by
    rw [evMul, evInv, hgv, hηv, div_eq_mul_inv]
  have hhm : val x ρ gr.1 / η ∈ adjoin Kc ({x, ρ (.root n a)} : Set E) := by
    have h0 := T.ev_mem 0 (O.mul q (O.inv (resEtaC O)))
    rw [hhv] at h0
    have h1 : val x ρ gr.1 / η ∈ (Kc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Kc := h0
    rw [IntermediateField.adjoin_simple_adjoin_simple, hSx, hSy] at h1
    exact h1
  -- `θ` is transcendental over `ℚ`
  have hθd : (ρ (.atan .x))′ ≠ 0 := by rw [hθ]; exact one_div_ne_zero hx2
  have hinj : ∀ W : ℚ[X], eval₂ (algebraMap ℚ E) (ρ (.atan .x)) W = 0 → W = 0 := by
    intro W hW
    by_contra hW0
    apply hθd
    have hWm : W.map (algebraMap ℚ Kc) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hW0
    have htr : Transcendental Kc (ρ (.atan .x)) := transcendental_of_deriv_ne_zero hC hθd
    exact absurd (transcendental_iff_injective.mp htr (by
      rw [map_zero, aeval_map_algebraMap]; exact hW)) hWm
  obtain ⟨hD0, hrv⟩ := resToFrQ_val x ρ (.atan .x) hinj gr.2 ND hND
  obtain ⟨hQα, hfr⟩ :=
    resPoleChkP_eval (algebraMap ℚ E) (ρ (.atan .x)) ND.1 ND.2 α _ _ _ _ hchk hinj hD0
  have hval : val x ρ e = val x ρ gr.1 * val x ρ gr.2 := resSplitQ_val x ρ _ _ _ e gr hgr
  have hgη : val x ρ gr.1 = val x ρ gr.1 / η * η := by field_simp
  rw [hval, hrv, hfr, hgη]
  have hjc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact deriv_ratCast_L r
  have hsqS : Squarefree (X ^ 2 + C 1 : ℚ[X]) := by
    have h1 : (X ^ 2 + C 1 : ℚ[X]) = toPoly ([1, 0, 1] : CPoly ℚ) := by
      simp [CPoly.toPoly]; ring
    rw [h1]
    exact squarefreeCheck_sound hs1
  have hdS : (1 : ℚ[X]).degree < (X ^ 2 + C 1 : ℚ[X]).degree := by
    rw [degree_one, degree_X_pow_add_C (by norm_num) (1 : ℚ)]
    norm_num
  refine not_elementary_prim_curve hC x (ρ (.root n a)) (ρ (.atan .x)) hx n hn p hsq hdeg hy
    (1 : ℚ[X]) (X ^ 2 + C 1) hsqS hdS one_ne_zero (by rw [hθ, ← hη1]) (algebraMap ℚ E) hjc α _ _
    hgen (val x ρ gr.1 / η) hhm _ _ hQα ?_
  -- the zero test
  have hwv : T.ev 0 (O.mul (O.add (O.mul (cCode (resPoleData ND.1 ND.2 α two).1)
      (O.mul (O.mul q (O.inv (resEtaC O))) (resEtaC O)))
      (O.mul (cCode (resPoleData ND.1 ND.2 α two).2.1) (O.deriv (O.mul q (O.inv (resEtaC O))))))
      (O.inv (resEtaC O))) =
      (algebraMap ℚ E (resPoleData ND.1 ND.2 α two).1 * (val x ρ gr.1 / η * η) +
        algebraMap ℚ E (resPoleData ND.1 ND.2 α two).2.1 * (val x ρ gr.1 / η)′) / η := by
    have key : ∀ c1 c2 hh ee : LC 0, T.ev 0 (O.mul (O.add (O.mul c1 (O.mul hh ee))
        (O.mul c2 (O.deriv hh))) (O.inv ee)) =
        (T.ev 0 c1 * (T.ev 0 hh * T.ev 0 ee) + T.ev 0 c2 * (T.ev 0 hh)′) * (T.ev 0 ee)⁻¹ :=
      fun c1 c2 hh ee ↦ by rw [evMul, evAdd, evMul, evMul, evMul, evInv, evDer]
    have h1 := key (cCode (resPoleData ND.1 ND.2 α two).1) (cCode (resPoleData ND.1 ND.2 α two).2.1)
      (O.mul q (O.inv (resEtaC O))) (resEtaC O)
    rw [hhv, hηv, ev0_c, ev0_c] at h1
    rw [h1, eq_ratCast, eq_ratCast]
    simp only [div_eq_mul_inv]
  rw [← hwv, ← evDer]
  intro h0
  have h1 : (T.MP 0 hTr).sem (O.deriv (O.mul (O.add (O.mul (cCode (resPoleData ND.1 ND.2 α two).1)
      (O.mul (O.mul q (O.inv (resEtaC O))) (resEtaC O)))
      (O.mul (cCode (resPoleData ND.1 ND.2 α two).2.1) (O.deriv (O.mul q (O.inv (resEtaC O))))))
      (O.inv (resEtaC O)))) = 0 := Subtype.ext (by rw [T.sem_MP]; exact h0)
  rw [← (T.MP 0 hTr).isZero_iff, hwz] at h1
  exact Bool.noConfusion h1

/-- **`resAtanD` is correct**: its answer is the decision for the value of the expression, in
every differential field generated over its constants by `x` and the values of the nodes. -/
theorem resAtanD_spec (n : ℕ) (a : UE) (αs : List ℚ) (e : UE) (ans : Bool)
    (h : resAtanD n a αs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  unfold resAtanD at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hk, hs1⟩, hθm⟩, hym⟩, hsub⟩ := hok
  obtain ⟨α, -, hα⟩ := List.exists_of_findSome?_eq_some h
  have hat := hR.2.2.2.1 .x hθm
  have hx2 : 1 + x ^ 2 ≠ 0 := hat.2
  have hθ : (ρ (.atan .x))′ = 1 / (1 + x ^ 2) := by
    have h1 := hat.1
    simp only [UE.val] at h1
    rw [h1, hx]
  have hy : ρ (.root n a) ^ n = aeval x (toPoly (trim p)) := by
    rw [toPoly_trim]
    exact (hR.1 n a hym).trans (polyOf_val x ρ a p hp)
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root n a), ρ (.atan .x)} : Set E) := by
    intro z
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hsub s hs with rfl | rfl
      · exact subset_adjoin Kc _ (by simp)
      · exact subset_adjoin Kc _ (by simp)
  rcases res_orElse_some _ _ _ hα with h1 | h2
  · exact resAtanAt_spec n (trim p) a α true e ans h1 hk hC hconst x ρ hx hy hθ hx2 hs1 hgen
  · exact resAtanAt_spec n (trim p) a α false e ans h2 hk hC hconst x ρ hx hy hθ hx2 hs1 hgen

end Uni
