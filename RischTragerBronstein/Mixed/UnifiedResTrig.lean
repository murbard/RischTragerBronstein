import RischTragerBronstein.Mixed.ResAlg
import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# Sines and cosines over a radical curve: not elementary by a non-constant residue

`g(x, y) · R(sin b, cos b)` with `yⁿ = p(x)` of any genus and `b = d + q x`: the reading through
`τ = exp(i b)` (`runTrigG_spec`) gives an expression over `ℚ(i)(x, y)(τ)`. The mixed towers of the
library have their tower data over `ℚ`, so `exp(i x)` over a curve of positive genus is outside
them (`tests/slow.txt`: `√(x³+1)/(x sin²x)`). This file decides the case of a **non-constant
residue**, which needs no integration on the curve:

* `resSplit`: the expression as a product `g · r`, `g` in `x` and the radical `y` (a code of the
  function field of the curve, `resGComp`), `r` in `i` and `τ` (a fraction of polynomials over
  `ℚ(i)`, `resToFr`);
* `resPoleData`: at a constant `α ≠ 0`, `r = a₂/(τ − α)² + a₁/(τ − α) + P/Q` with `Q(α) ≠ 0`, checked
  by one polynomial identity (`resPoleChk`);
* the residue coefficient `w = a₁ g + a₂ (g′ − c g)/(c α)`, `c = i q`, is not a constant: in the
  cases `a₂ = a₁ α ≠ 0` (then `w = a₂ g′/(c α)`, e.g. `1/sin²`, `1/cos²`) and `a₂ = 0 ≠ a₁`
  (`w = a₁ g`, e.g. `1/sin`, `cot`), by the zero test of the code of `g″`, `g′` on the curve.

**`resD_spec`**: an answer of `resD` (always *not elementary*) is the decision in every
differential field realizing the nodes (`not_elementary_exp_curve`).
**`resTrig_spec`**: the same for sines and cosines (`runTrigG_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

lemma res_orElse_some {α : Type*} (o : Option α) (f : Unit → Option α) (w : α)
    (h : o.orElse f = some w) : o = some w ∨ f () = some w := by
  cases o with
  | some v => left; simpa [Option.orElse] using h
  | none => right; simpa [Option.orElse] using h

namespace UE

/-- The code of an expression in `x` and the radical `r`, in the function field of a curve. -/
def resGComp (O : COps (LC 0)) (r : UE) : UE → Option (LC 0)
  | .x => some xCode
  | .cst q => some (cCode q)
  | .add a b => (resGComp O r a).bind fun u ↦ (resGComp O r b).bind fun v ↦ some (O.add u v)
  | .mul a b => (resGComp O r a).bind fun u ↦ (resGComp O r b).bind fun v ↦ some (O.mul u v)
  | .neg a => (resGComp O r a).bind fun u ↦ some (O.neg u)
  | .inv a => (resGComp O r a).bind fun u ↦ some (O.inv u)
  | .root n a => if UE.root n a = r then some yCode else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

lemma resGComp_val {Fc : Sup.BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
    [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
    [CharZero L] (T : MTower Fc ks Cc L) (h : T.Tr 0) (x : L) (ρ : UE → L) (r : UE)
    (hSx : T.S.x = x) (hSy : T.S.y = ρ r) :
    ∀ (g : UE) (q : LC 0), resGComp (MO Fc ks 0) r g = some q → T.ev 0 q = val x ρ g
  | .x, q, hq => by
    obtain rfl := Option.some.inj hq
    rw [ev0_x, hSx]; rfl
  | .cst c, q, hq => by
    obtain rfl := Option.some.inj hq
    rw [ev0_c]; rfl
  | .add a b, q, hq => by
    obtain ⟨u, hu, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨v, hv, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain rfl := Option.some.inj hq
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_add, IntermediateField.coe_add, T.sem_MP, T.sem_MP,
      resGComp_val T h x ρ r hSx hSy a u hu, resGComp_val T h x ρ r hSx hSy b v hv]
    rfl
  | .mul a b, q, hq => by
    obtain ⟨u, hu, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨v, hv, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain rfl := Option.some.inj hq
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP,
      resGComp_val T h x ρ r hSx hSy a u hu, resGComp_val T h x ρ r hSx hSy b v hv]
    rfl
  | .neg a, q, hq => by
    obtain ⟨u, hu, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain rfl := Option.some.inj hq
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_neg, IntermediateField.coe_neg, T.sem_MP,
      resGComp_val T h x ρ r hSx hSy a u hu]
    rfl
  | .inv a, q, hq => by
    obtain ⟨u, hu, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain rfl := Option.some.inj hq
    rw [← T.sem_MP 0 h, (T.MP 0 h).sem_inv, IntermediateField.coe_inv, T.sem_MP,
      resGComp_val T h x ρ r hSx hSy a u hu]
    rfl
  | .root n a, q, hq => by
    unfold resGComp at hq
    split_ifs at hq with hr
    obtain rfl := Option.some.inj hq
    rw [ev0_y, hSy, ← hr]; rfl
  | .exp _, q, hq => by cases hq
  | .log _, q, hq => by cases hq
  | .atan _, q, hq => by cases hq

section Frac

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The fraction of polynomials in `τ` over `ℚ(κ)` of an expression in `κ`, `τ`. -/
def resToFr (rκ rτ : UE) : UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => none
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b => (resToFr rκ rτ a).bind fun u ↦ (resToFr rκ rτ b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (resToFr rκ rτ a).bind fun u ↦ (resToFr rκ rτ b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (resToFr rκ rτ a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (resToFr rκ rτ a).bind fun u ↦ if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .root n a => if UE.root n a = rκ then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp a => if UE.exp a = rτ then some ([0, 1], [1]) else none
  | .log _ => none
  | .atan _ => none

lemma resToFr_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rκ rτ : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ rκ)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι (ρ rτ) P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly (NFC.NF f) × CPoly (NFC.NF f)), resToFr f rκ rτ e = some w →
      toPoly w.2 ≠ 0 ∧ val x ρ e = eval₂ ι (ρ rτ) (toPoly w.1) / eval₂ ι (ρ rτ) (toPoly w.2)
  | .x, w, h => by cases h
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    simp [UE.val, CPoly.toPoly]
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFr_val x ρ rκ rτ ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := resToFr_val x ρ rκ rτ ι hι hinj b v hv
    have hu1 : eval₂ ι (ρ rτ) (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι (ρ rτ) (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [val, hua, hvb, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFr_val x ρ rκ rτ ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := resToFr_val x ρ rκ rτ ι hι hinj b v hv
    have hu1 : eval₂ ι (ρ rτ) (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι (ρ rτ) (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFr_val x ρ rκ rτ ι hι hinj a u hu
    refine ⟨hu0, ?_⟩
    rw [val, hua, toPoly_neg, eval₂_neg, neg_div]
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := resToFr_val x ρ rκ rτ ι hι hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    refine ⟨hn0, ?_⟩
    rw [val, hua, inv_div]
  | .root n a, w, h => by
    unfold resToFr at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [val, hr, ← hι]
    simp [CPoly.toPoly]
  | .exp a, w, h => by
    unfold resToFr at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [val, hr]
    simp [CPoly.toPoly]
  | .log _, w, h => by cases h
  | .atan _, w, h => by cases h

/-- A leaf of the product: an expression in `κ`, `τ` (the second factor) or in `x`, `y` (the
first). -/
def resLeaf (O : COps (LC 0)) (ry rκ rτ : UE) (e : UE) : Option (UE × UE) :=
  if (resToFr f rκ rτ e).isSome then some (.cst 1, e)
  else if (resGComp O ry e).isSome then some (e, .cst 1) else none

/-- **The expression as a product** `g · r`, `g` in `x`, `y` and `r` in `κ`, `τ`. -/
def resSplit (O : COps (LC 0)) (ry rκ rτ : UE) : UE → Option (UE × UE)
  | .mul a b => (resLeaf f O ry rκ rτ (.mul a b)).orElse fun _ ↦
      (resSplit O ry rκ rτ a).bind fun u ↦ (resSplit O ry rκ rτ b).bind fun v ↦
        some (.mul u.1 v.1, .mul u.2 v.2)
  | .inv a => (resLeaf f O ry rκ rτ (.inv a)).orElse fun _ ↦
      (resSplit O ry rκ rτ a).bind fun u ↦ some (.inv u.1, .inv u.2)
  | .neg a => (resLeaf f O ry rκ rτ (.neg a)).orElse fun _ ↦
      (resSplit O ry rκ rτ a).bind fun u ↦ some (.neg u.1, u.2)
  | .x => resLeaf f O ry rκ rτ .x
  | .cst q => resLeaf f O ry rκ rτ (.cst q)
  | .add a b => resLeaf f O ry rκ rτ (.add a b)
  | .root n a => resLeaf f O ry rκ rτ (.root n a)
  | .exp a => resLeaf f O ry rκ rτ (.exp a)
  | .log a => resLeaf f O ry rκ rτ (.log a)
  | .atan a => resLeaf f O ry rκ rτ (.atan a)

lemma resLeaf_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps (LC 0)) (ry rκ rτ : UE)
    (e : UE) (w : UE × UE) (h : resLeaf f O ry rκ rτ e = some w) :
    val x ρ e = val x ρ w.1 * val x ρ w.2 := by
  unfold resLeaf at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    simp [UE.val]
  · obtain rfl := Option.some.inj h
    simp [UE.val]

lemma resSplit_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (O : COps (LC 0)) (ry rκ rτ : UE) :
    ∀ (e : UE) (w : UE × UE), resSplit f O ry rκ rτ e = some w →
      val x ρ e = val x ρ w.1 * val x ρ w.2
  | .mul a b, w, h => by
    unfold resSplit at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact resLeaf_val f x ρ O ry rκ rτ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val]
      rw [resSplit_val x ρ O ry rκ rτ a u hu, resSplit_val x ρ O ry rκ rτ b v hv]
      ring
  | .inv a, w, h => by
    unfold resSplit at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact resLeaf_val f x ρ O ry rκ rτ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val]
      rw [resSplit_val x ρ O ry rκ rτ a u hu, mul_inv]
  | .neg a, w, h => by
    unfold resSplit at h
    rcases res_orElse_some _ _ _ h with h1 | h2
    · exact resLeaf_val f x ρ O ry rκ rτ _ w h1
    · obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain rfl := Option.some.inj h2
      simp only [UE.val]
      rw [resSplit_val x ρ O ry rκ rτ a u hu, neg_mul]
  | .x, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h
  | .cst q, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h
  | .add a b, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h
  | .root n a, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h
  | .exp a, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h
  | .log a, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h
  | .atan a, w, h => resLeaf_val f x ρ O ry rκ rτ _ w h

end Frac

end UE

/-! ### The data at a pole -/

section Pole

variable {R : Type*} [Field R] [DecidableEq R]

/-- The value at `α`, by Horner's rule. -/
def resHorner (α : R) : CPoly R → R
  | [] => 0
  | a :: p => a + α * resHorner α p

lemma resHorner_eq (α : R) : ∀ p : CPoly R, resHorner α p = (toPoly p).eval α
  | [] => by simp [resHorner]
  | a :: p => by simp [resHorner, resHorner_eq α p]

/-- The quotient by `X − α` (synthetic division; not trusted). -/
def resDivLin (α : R) (p : CPoly R) : CPoly R :=
  (p.foldr (fun a (acc : R × CPoly R) ↦ (a + α * acc.1, acc.1 :: acc.2)) (0, [])).2

/-- The check of the data `(a₁, a₂, P, Q)` at `α` for the fraction `N/D`:
`N (X − α)² Q = (a₂ Q + a₁ (X − α) Q + P (X − α)²) D`, `Q(α) ≠ 0`, `α ≠ 0`. -/
def resPoleChk (N D : CPoly R) (α a₁ a₂ : R) (P Q : CPoly R) : Bool :=
  CPoly.beq (CPoly.mul N (CPoly.mul (CPoly.mul [-α, 1] [-α, 1]) Q))
      (CPoly.mul (CPoly.add (CPoly.add (CPoly.mul [a₂] Q) (CPoly.mul [a₁] (CPoly.mul [-α, 1] Q)))
        (CPoly.mul P (CPoly.mul [-α, 1] [-α, 1]))) D) &&
    decide (resHorner α Q ≠ 0) && decide (α ≠ 0)

/-- The data at `α` for `N/D` with a pole of order `m ≤ 2` (`m = 2` when `two`). -/
def resPoleData (N D : CPoly R) (α : R) (two : Bool) : R × R × CPoly R × CPoly R :=
  let Q := if two then resDivLin α (resDivLin α D) else resDivLin α D
  let N₂ := if two then N else CPoly.mul N [-α, 1]
  let q0 := resHorner α Q
  let a₂ := resHorner α N₂ / q0
  let P₁ := resDivLin α (CPoly.sub N₂ (CPoly.mul [a₂] Q))
  let a₁ := resHorner α P₁ / q0
  (a₁, a₂, resDivLin α (CPoly.sub P₁ (CPoly.mul [a₁] Q)), Q)

lemma resPoleChk_eval {E : Type*} [Field E] (ι : R →+* E) (θ : E) (N D : CPoly R) (α a₁ a₂ : R)
    (P Q : CPoly R) (h : resPoleChk N D α a₁ a₂ P Q = true)
    (hinj : ∀ W : R[X], eval₂ ι θ W = 0 → W = 0) (hD : toPoly D ≠ 0) :
    α ≠ 0 ∧ (toPoly Q).eval α ≠ 0 ∧
      eval₂ ι θ (toPoly N) / eval₂ ι θ (toPoly D) =
        ι a₂ / (θ - ι α) ^ 2 + ι a₁ / (θ - ι α) +
          eval₂ ι θ (toPoly P) / eval₂ ι θ (toPoly Q) := by
  simp only [resPoleChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hid, hQα⟩, hα⟩ := h
  rw [resHorner_eq] at hQα
  refine ⟨hα, hQα, ?_⟩
  have hid' := congrArg (eval₂ ι θ) ((CPoly.beq_iff _ _).mp hid)
  simp only [toPoly_mul, toPoly_add, toPoly_cons, toPoly_nil, eval₂_mul, eval₂_add, eval₂_C,
    eval₂_X, mul_zero, add_zero, mul_one, map_neg, eval₂_neg, map_one] at hid'
  have hQ0 : toPoly Q ≠ 0 := fun h0 ↦ hQα (by rw [h0, eval_zero])
  have hQθ : eval₂ ι θ (toPoly Q) ≠ 0 := fun h0 ↦ hQ0 (hinj _ h0)
  have hDθ : eval₂ ι θ (toPoly D) ≠ 0 := fun h0 ↦ hD (hinj _ h0)
  have hθα : θ - ι α ≠ 0 := by
    intro h0
    have h1 : eval₂ ι θ (X - C α : R[X]) = 0 := by rw [eval₂_sub, eval₂_X, eval₂_C, h0]
    exact X_sub_C_ne_zero α (hinj _ h1)
  rw [div_add_div _ _ (pow_ne_zero 2 hθα) hθα,
    div_add_div _ _ (mul_ne_zero (pow_ne_zero 2 hθα) hθα) hQθ,
    div_eq_div_iff hDθ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hθα) hθα) hQθ)]
  linear_combination (θ - ι α) * hid'

end Pole

/-! ### The decision -/

/-- The polynomial `k² + 1`. -/
def resFI : CPoly ℚ := [1, 0, 1]

/-- The kinds of a curve without tower. -/
def resKs0 : (m : ℕ) → KindC m := fun m ↦ KindC.prim (zeroL m)

/-- The run at `α` with a pole of order `2` or `1`, for `κ` a root of `f = k² + 1`. -/
def resAt (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (n : ℕ) (p : CPoly ℚ) (a b : UE)
    (qb : ℚ) (α : NFC.NF f) (two : Bool) (e : UE) : Option Bool :=
  let O := MO (kumC n p) resKs0 0
  (UE.resSplit f O (.root n a) UT.kap (UT.tau b) e).bind fun gr ↦
    (UE.resGComp O (.root n a) gr.1).bind fun q ↦
      (UE.resToFr f UT.kap (UT.tau b) gr.2).bind fun ND ↦
        let d := resPoleData ND.1 ND.2 α two
        if resPoleChk ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 then
          if d.2.1 = 0 then
            if d.1 ≠ 0 ∧ O.isZero (O.deriv q) = false then some false else none
          else if d.1 * α = d.2.1 ∧ O.isZero (O.deriv (O.deriv q)) = false then some false
          else none
        else none

/-- **Sines and cosines over a radical curve, non-constant residue.** For the reading
`τ = exp(i b)`, `b = d + qb x`, `i = root(−1, 2)`, the radical `root n a`, `a` a polynomial: the
expression is `g(x, y) · r(i, τ)`, and at one of the points `αs` the residue coefficient is not
a constant. The only answer is *not elementary*. -/
def resD (n : ℕ) (a b : UE) (αs : List (CPoly ℚ)) (e : UE) : Option Bool :=
  if hf : Kron.irredQ resFI = true then
    haveI : Fact (Irreducible (toPoly resFI)) := ⟨Kron.irredQ_sound resFI hf⟩
    (polyOf a).bind fun p ↦ (polyOf b).bind fun pb ↦
      match trim pb with
      | [_, qb] =>
        if kumOK n (trim p) && decide (qb ≠ 0) && decide (UT.tau b ∈ e.nodes) &&
            decide (UE.root n a ∈ e.nodes) &&
            e.nodes.all (fun s ↦ decide (s = UT.kap ∨ s = UT.tau b ∨ s = .root n a)) then
          αs.findSome? fun αc ↦
            (resAt resFI n (trim p) a b qb (NFC.mk resFI αc) true e).orElse fun _ ↦
              resAt resFI n (trim p) a b qb (NFC.mk resFI αc) false e
        else none
      | _ => none
  else none

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the assembly of the data for `not_elementary_exp_curve`
theorem resAt_spec (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (n : ℕ) (p : CPoly ℚ)
    (a b : UE) (qb : ℚ) (α : NFC.NF f) (two : Bool) (e : UE) (ans : Bool)
    (h : resAt f n p a b qb α two e = some ans) (hk : kumOK n p = true) (hqb : qb ≠ 0)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hy : ρ (.root n a) ^ n = aeval x (toPoly p))
    (hκ' : (ρ UT.kap)′ = 0) (hroot : aeval (ρ UT.kap) (toPoly f) = 0)
    (hτ : (ρ (UT.tau b))′ = ρ UT.kap * (qb : E) * ρ (UT.tau b)) (hτ0 : ρ (UT.tau b) ≠ 0)
    (hκ0 : ρ UT.kap ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root n a), ρ (UT.tau b)} : Set E)) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  unfold resAt at h
  obtain ⟨gr, hgr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split_ifs at h with hchk ha2 hm1 hm2
  all_goals obtain rfl := Option.some.inj h
  all_goals simp only [Bool.false_eq_true, false_iff]
  all_goals
    -- common data
    obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ UT.kap) hroot := ⟨_, rfl⟩
    have hιg : ι (NFC.mk f [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen f _ hroot
    have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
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
    have hgv : T.ev 0 q = val x ρ gr.1 := resGComp_val T hTr x ρ _ hSx hSy gr.1 q hq
    have hgm : val x ρ gr.1 ∈ adjoin Kc ({x, ρ (.root n a)} : Set E) := by
      have h0 := T.ev_mem 0 q
      rw [hgv] at h0
      have h1 : val x ρ gr.1 ∈ (Kc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Kc := h0
      rw [IntermediateField.adjoin_simple_adjoin_simple, hSx, hSy] at h1
      exact h1
    have hd1 : (val x ρ gr.1)′ = T.ev 0 ((MO (kumC n p) resKs0 0).deriv q) := by
      rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_deriv, MTower.coe_deriv, T.sem_MP, hgv]
    have hd2 : (val x ρ gr.1)′′ = T.ev 0 ((MO (kumC n p) resKs0 0).deriv
        ((MO (kumC n p) resKs0 0).deriv q)) := by
      rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_deriv, MTower.coe_deriv, T.sem_MP, hd1]
    have hnz : ∀ w : LC 0, (MO (kumC n p) resKs0 0).isZero w = false → T.ev 0 w ≠ 0 := by
      intro w hw h0
      have h1 : (T.MP 0 hTr).sem w = 0 := Subtype.ext (by rw [T.sem_MP]; exact h0)
      rw [← (T.MP 0 hTr).isZero_iff, hw] at h1
      exact Bool.noConfusion h1
    -- `τ` is transcendental over the constants
    have hτd : (ρ (UT.tau b))′ ≠ 0 := by
      rw [hτ]
      exact mul_ne_zero (mul_ne_zero hκ0 (Rat.cast_ne_zero.mpr hqb)) hτ0
    have hinj : ∀ W : (NFC.NF f)[X], eval₂ ι (ρ (UT.tau b)) W = 0 → W = 0 := by
      intro W hW
      by_contra hW0
      have hWm : W.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hW0
      apply hτd
      have hroot' : aeval (ρ (UT.tau b)) (W.map ι) = 0 := by
        rw [aeval_def, eval₂_map]; exact hW
      letI : Differential (NFC.NF f) := ⟨0⟩
      letI : Algebra (NFC.NF f) E := ι.toAlgebra
      haveI : DifferentialAlgebra (NFC.NF f) E := ⟨fun r ↦ by
        change (ι r)′ = ι 0
        rw [map_zero]
        exact hιc r⟩
      have htr : Transcendental (NFC.NF f) (ρ (UT.tau b)) :=
        transcendental_of_deriv_ne_zero (fun _ ↦ rfl) hτd
      exact absurd (transcendental_iff_injective.mp htr (by
        rw [map_zero, aeval_def]; exact hW)) hW0
    obtain ⟨hD0, hrv⟩ := resToFr_val f x ρ UT.kap (UT.tau b) ι hιg hinj gr.2 ND hND
    obtain ⟨hα0, hQα, hfr⟩ := resPoleChk_eval ι (ρ (UT.tau b)) ND.1 ND.2 α _ _ _ _ hchk hinj hD0
    have hval : val x ρ e = val x ρ gr.1 * val x ρ gr.2 :=
      resSplit_val f x ρ _ _ _ _ e gr hgr
    have hc0 : NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f) ≠ 0 := by
      intro h0
      have := congrArg ι h0
      rw [map_mul, hιg, map_ratCast, map_zero] at this
      exact mul_ne_zero hκ0 (Rat.cast_ne_zero.mpr hqb) this
    have hτc : (ρ (UT.tau b))′ = ι (NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f)) * ρ (UT.tau b) := by
      rw [map_mul, hιg, map_ratCast]; exact hτ
    rw [hval, hrv, hfr]
    refine not_elementary_exp_curve hC x (ρ (.root n a)) (ρ (UT.tau b)) hx n hn p hsq hdeg hy ι
      hιc _ α _ _ hc0 hα0 hτc hτ0 hgen (val x ρ gr.1) hgm _ _ hQα ?_
  -- the pole of order one: `w = a₁ g`
  · rw [ha2, map_zero, zero_mul, zero_div, add_zero, Derivation.leibniz, hιc]
    simp only [smul_eq_mul, mul_zero, add_zero]
    refine mul_ne_zero (fun h0 ↦ hm1.1 ((map_eq_zero ι).mp h0)) ?_
    rw [hd1]
    exact hnz _ hm1.2
  -- the pole of order two with `a₁ α = a₂`: `w = a₂ g′/(c α)`
  · have hιa : ι (resPoleData ND.1 ND.2 α two).1 * ι α = ι (resPoleData ND.1 ND.2 α two).2.1 := by
      rw [← map_mul, hm2.1]
    have hια : ι α ≠ 0 := (map_ne_zero ι).mpr hα0
    have hιcc : ι (NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f)) ≠ 0 := (map_ne_zero ι).mpr hc0
    have hw : ι (resPoleData ND.1 ND.2 α two).1 * val x ρ gr.1 +
        ι (resPoleData ND.1 ND.2 α two).2.1 * ((val x ρ gr.1)′ -
          ι (NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f)) * val x ρ gr.1) /
          (ι (NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f)) * ι α) =
        ι (resPoleData ND.1 ND.2 α two).2.1 /
          (ι (NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f)) * ι α) * (val x ρ gr.1)′ := by
      rw [← hιa]
      field_simp
      ring
    have hk0 : (ι (resPoleData ND.1 ND.2 α two).2.1 /
        (ι (NFC.mk f [0, 1] * ((qb : ℚ) : NFC.NF f)) * ι α))′ = 0 := by
      rw [← map_mul, ← map_div₀]
      exact hιc _
    rw [hw, Derivation.leibniz, hk0]
    simp only [smul_eq_mul, mul_zero, add_zero]
    refine mul_ne_zero (div_ne_zero ((map_ne_zero ι).mpr ha2) (mul_ne_zero hιcc hια)) ?_
    rw [hd2]
    exact hnz _ hm2.2

/-- **`resD` is correct**: its answer is the decision for the value of the expression, in every
differential field generated over its constants by `x` and the values of the nodes. -/
theorem resD_spec (n : ℕ) (a b : UE) (αs : List (CPoly ℚ)) (e : UE) (ans : Bool)
    (h : resD n a b αs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  unfold resD at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly resFI)) := ⟨Kron.irredQ_sound resFI hf⟩
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pb, hpb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i d0 qb htrim
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨hk, hqb⟩, hτm⟩, hym⟩, hsub⟩ := hok
    obtain ⟨αc, -, hα⟩ := List.exists_of_findSome?_eq_some h
    -- the nodes
    have hκm : UT.kap ∈ e.nodes := nodes_sub e _ hτm UT.kap (by
      simp [UT.tau, UT.kap, UE.nodes])
    have hκ2 : ρ UT.kap ^ 2 = -1 := by
      have h2 : ρ UT.kap ^ 2 = UE.val x ρ (.cst (-1)) := hR.1 2 (.cst (-1)) hκm
      rw [h2]
      simp [UE.val]
    have hκ0 : ρ UT.kap ≠ 0 := by
      intro h0
      rw [h0] at hκ2
      norm_num at hκ2
    have hκ' : (ρ UT.kap)′ = 0 := by
      have h1 : (ρ UT.kap ^ 2)′ = 0 := by rw [hκ2]; simp
      rw [Derivation.leibniz_pow] at h1
      simp only [smul_eq_mul, nsmul_eq_mul] at h1
      rcases mul_eq_zero.mp h1 with h4 | h4
      · exact absurd h4 (by norm_num)
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 (pow_ne_zero _ hκ0)
        · exact h5
    have hroot : aeval (ρ UT.kap) (toPoly resFI) = 0 := by
      simp only [resFI, toPoly_cons, toPoly_nil, map_add, map_mul, aeval_C, aeval_X, map_zero,
        mul_zero, add_zero, map_one]
      linear_combination hκ2
    have hbv : val x ρ b = P x pb := polyOf_val x ρ b pb hpb
    have hbd : (val x ρ b)′ = (qb : E) := by
      rw [hbv]
      unfold P
      rw [← toPoly_trim, htrim]
      simp only [toPoly_cons, toPoly_nil, map_add, map_mul, aeval_C, aeval_X, mul_zero, add_zero,
        eq_ratCast]
      rw [Derivation.leibniz, hx, deriv_ratCast_L, deriv_ratCast_L]
      simp
    have hτ := hR.2.1 (.mul UT.kap b) hτm
    have hτ1 : (ρ (UT.tau b))′ = ρ UT.kap * (qb : E) * ρ (UT.tau b) := by
      have h1 : (val x ρ (.mul UT.kap b))′ = ρ UT.kap * (qb : E) := by
        simp only [UE.val]
        rw [Derivation.leibniz, hbd]
        change ρ UT.kap • (qb : E) + val x ρ b • (ρ UT.kap)′ = _
        rw [hκ']
        simp
      rw [← h1]
      exact hτ.1
    have hy : ρ (.root n a) ^ n = aeval x (toPoly (trim p)) := by
      rw [toPoly_trim]
      exact (hR.1 n a hym).trans (polyOf_val x ρ a p hp)
    have hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root n a), ρ (UT.tau b)} : Set E) := by
      intro z
      refine adjoin_le_iff.mpr ?_ (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · exact subset_adjoin Kc _ (by simp)
      · rcases hsub s hs with rfl | rfl | rfl
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact (adjoin Kc _).algebraMap_mem k
        · exact subset_adjoin Kc _ (by simp)
        · exact subset_adjoin Kc _ (by simp)
    rcases res_orElse_some _ _ _ hα with h1 | h2
    · exact resAt_spec resFI n (trim p) a b qb _ true e ans h1 hk hqb hC hconst x ρ hx hy hκ' hroot
        hτ1 hτ.2 hκ0 hgen
    · exact resAt_spec resFI n (trim p) a b qb _ false e ans h2 hk hqb hC hconst x ρ hx hy hκ' hroot
        hτ1 hτ.2 hκ0 hgen
  · cases h

/-- The points `1, −1, i, −i`. -/
def resAlphas : List (CPoly ℚ) := [[1], [-1], [0, 1], [0, -1]]

/-- **Sines and cosines of `b = d + q x` over a radical curve `yⁿ = a(x)`**, by a non-constant
residue at `exp(i b) ∈ {1, −1, i, −i}`: the only answer is *not elementary*. -/
def resTrig (n : ℕ) (a b : UE) (e : UT) : Option Bool :=
  runTrigG (resD n a b resAlphas) b e

/-- **`resTrig` is correct**, in every differential field generated over its constants by `x`,
the values `S`, `C` of the sine and of the cosine of `b` and the values of the nodes. -/
theorem resTrig_spec (n : ℕ) (a b : UE) (e : UT) (ans : Bool)
    (h : resTrig n a b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec (resD n a b resAlphas)
    (fun e₀ ans₀ h₀ K' F' _ _ _ _ _ _ _ _ hC' hconst' x' ρ' hx' hR' hG' ↦
      resD_spec n a b resAlphas e₀ ans₀ h₀ hC' hconst' x' ρ' hx' hR' hG')
    b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
