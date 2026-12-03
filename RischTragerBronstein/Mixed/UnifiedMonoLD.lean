import RischTragerBronstein.Mixed.Unified

/-!
# The logarithmic derivative of a monomial in rational functions and their roots

`monoLD m = some (N, D)` for `m` a product, quotient, negative of rational expressions and roots
`root(n, a)` of rational expressions `a`: then `val m ≠ 0`, `D(x) ≠ 0` and
`(val m)′ = (N/D)(x) · val m` (`monoLD_spec`). A nonzero `N` makes `(val m)′ ≠ 0` without a normal
form: the residue `g/θ′` of a103's `acCore` (#581: `(3x − 1)^{-3/4}` after the conic read on a
line), once regrouped (`LG.monoG`, `UnifiedAsinLogM`), is such a monomial.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

namespace ML

open UE CPoly

/-- The logarithmic derivative `N/D` (unnormalized). -/
def monoLD : UE → Option (CPoly ℚ × CPoly ℚ)
  | .mul a b => do
    let p ← monoLD a
    let q ← monoLD b
    pure (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .inv a => (monoLD a).map fun p ↦ (CPoly.neg p.1, p.2)
  | .neg a => monoLD a
  | .root n a => if 0 < n then (ratOf a).bind fun ND ↦
      if isZero ND.1 || isZero ND.2 then none else
      some (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2) (CPoly.mul ND.1 (CPoly.deriv ND.2)),
        CPoly.mul (CPoly.smul (n : ℚ) ND.1) ND.2) else none
  | e => (ratOf e).bind fun ND ↦ if isZero ND.1 || isZero ND.2 then none else
      some (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2) (CPoly.mul ND.1 (CPoly.deriv ND.2)),
        CPoly.mul ND.1 ND.2)

section Spec

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

/-- The quotient rule for a rational expression. -/
lemma rat_ld (hx : x′ = 1) (hP : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0)
    (m : UE) (ND : CPoly ℚ × CPoly ℚ) (hND : ratOf m = some ND) (h1 : isZero ND.1 = false)
    (h2 : isZero ND.2 = false) :
    UE.val x ρ m ≠ 0 ∧ aeval x (toPoly (CPoly.mul ND.1 ND.2)) ≠ 0 ∧
      (UE.val x ρ m)′ = aeval x (toPoly (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
        (CPoly.mul ND.1 (CPoly.deriv ND.2)))) / aeval x (toPoly (CPoly.mul ND.1 ND.2)) *
        UE.val x ρ m := by
  have hv := ratOf_val x ρ hP m ND hND
  have hN := hP _ h1
  have hD := hP _ h2
  have hv' : UE.val x ρ m = aeval x (toPoly ND.1) / aeval x (toPoly ND.2) := hv
  have hdN : (aeval x (toPoly ND.1))′ = aeval x (toPoly (CPoly.deriv ND.1)) := by
    rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have hdD : (aeval x (toPoly ND.2))′ = aeval x (toPoly (CPoly.deriv ND.2)) := by
    rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  refine ⟨by rw [hv']; exact div_ne_zero hN hD, by
    rw [toPoly_mul, map_mul]; exact mul_ne_zero hN hD, ?_⟩
  rw [hv', Derivation.leibniz_div, hdN, hdD]
  simp only [toPoly_mul, toPoly_sub, map_mul, map_sub, smul_eq_mul]
  field_simp

/-- **The logarithmic derivative of a monomial**: `val m ≠ 0`, `D ≠ 0`, `(val m)′ = (N/D) val m`. -/
theorem monoLD_spec (ctx : UE) (hR : Realizes x ρ ctx) (hx : x′ = 1)
    (hP : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0) :
    ∀ (m : UE) (N D : CPoly ℚ), monoLD m = some (N, D) → (∀ n ∈ m.nodes, n ∈ ctx.nodes) →
      UE.val x ρ m ≠ 0 ∧ aeval x (toPoly D) ≠ 0 ∧
        (UE.val x ρ m)′ = aeval x (toPoly N) / aeval x (toPoly D) * UE.val x ρ m := by
  intro m
  induction m with
  | mul a b iha ihb =>
    intro N D h hn
    simp only [monoLD] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨ha0, hDa, hda⟩ := iha p.1 p.2 hp fun s hs ↦ hn s (by simp [UE.nodes, hs])
    obtain ⟨hb0, hDb, hdb⟩ := ihb q.1 q.2 hq fun s hs ↦ hn s (by simp [UE.nodes, hs])
    refine ⟨by simp only [UE.val]; exact mul_ne_zero ha0 hb0, by
      rw [toPoly_mul, map_mul]; exact mul_ne_zero hDa hDb, ?_⟩
    simp only [UE.val, Derivation.leibniz, smul_eq_mul, toPoly_add, toPoly_mul, map_add,
      map_mul]
    rw [hda, hdb]
    field_simp
    ring
  | inv a iha =>
    intro N D h hn
    simp only [monoLD] at h
    obtain ⟨p, hp, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨ha0, hDa, hda⟩ := iha p.1 p.2 hp fun s hs ↦ hn s (by simpa [UE.nodes] using hs)
    refine ⟨by simp only [UE.val]; exact inv_ne_zero ha0, hDa, ?_⟩
    simp only [UE.val, Derivation.leibniz_inv, smul_eq_mul, toPoly_neg, map_neg]
    rw [hda]
    field_simp
  | neg a iha =>
    intro N D h hn
    simp only [monoLD] at h
    obtain ⟨ha0, hDa, hda⟩ := iha N D h fun s hs ↦ hn s (by simpa [UE.nodes] using hs)
    refine ⟨by simp only [UE.val]; exact neg_ne_zero.mpr ha0, hDa, ?_⟩
    simp only [UE.val, Derivation.map_neg]
    rw [hda]
    ring
  | root n a _ =>
    intro N D h hn
    simp only [monoLD] at h
    split_ifs at h with hn0
    obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hz
    obtain ⟨ha0, -, hda⟩ := rat_ld x ρ hx hP a ND hND hz.1 hz.2
    have hmem : UE.root n a ∈ ctx.nodes := hn _ (by simp [UE.nodes])
    have hpow : ρ (UE.root n a) ^ n = UE.val x ρ a := hR.1 n a hmem
    have hr0 : ρ (UE.root n a) ≠ 0 := fun h0 ↦ ha0 (by rw [← hpow, h0, zero_pow hn0.ne'])
    have hN := hP _ hz.1
    have hD := hP _ hz.2
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    have hv : UE.val x ρ a = aeval x (toPoly ND.1) / aeval x (toPoly ND.2) :=
      ratOf_val x ρ hP a ND hND
    refine ⟨hr0, by
      simp only [toPoly_mul, toPoly_smul, map_mul, aeval_C, eq_ratCast, Rat.cast_natCast]
      exact mul_ne_zero (mul_ne_zero hn' hN) hD, ?_⟩
    change (ρ (UE.root n a))′ = _ * ρ (UE.root n a)
    -- `n rⁿ⁻¹ r′ = a′`
    have key : (n : E) * ρ (UE.root n a) ^ (n - 1) * (ρ (UE.root n a))′ = (UE.val x ρ a)′ := by
      rw [← hpow, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      ring
    have hda' : (UE.val x ρ a)′ = aeval x (toPoly (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
        (CPoly.mul ND.1 (CPoly.deriv ND.2)))) / (aeval x (toPoly ND.1) * aeval x (toPoly ND.2)) *
        UE.val x ρ a := by
      rw [hda, toPoly_mul, map_mul]
    have hDn : aeval x (toPoly (CPoly.mul (CPoly.smul (n : ℚ) ND.1) ND.2)) =
        (n : E) * aeval x (toPoly ND.1) * aeval x (toPoly ND.2) := by
      simp only [toPoly_mul, toPoly_smul, map_mul, aeval_C, eq_ratCast, Rat.cast_natCast]
    rw [hDn]
    have hpow' : ρ (UE.root n a) ^ (n - 1) * ρ (UE.root n a) = UE.val x ρ a := by
      rw [pow_sub_one_mul hn0.ne', hpow]
    rw [hda', ← hpow'] at key
    have hpn : ρ (UE.root n a) ^ (n - 1) ≠ 0 := pow_ne_zero _ hr0
    set Nx := aeval x (toPoly (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
        (CPoly.mul ND.1 (CPoly.deriv ND.2)))) with hNx
    set A := aeval x (toPoly ND.1) with hA
    set B := aeval x (toPoly ND.2) with hB
    set r := ρ (UE.root n a) with hr
    have h3 : (n : E) * r′ = Nx / (A * B) * r := by
      apply mul_left_cancel₀ hpn
      linear_combination key
    calc r′ = ((n : E) * r′) / n := by field_simp
      _ = Nx / (A * B) * r / n := by rw [h3]
      _ = Nx / (n * A * B) * r := by field_simp
  | x =>
    intro N D h hn
    simp only [monoLD] at h
    obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hz
    exact rat_ld x ρ hx hP _ ND hND hz.1 hz.2
  | cst q =>
    intro N D h hn
    simp only [monoLD] at h
    obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hz
    exact rat_ld x ρ hx hP _ ND hND hz.1 hz.2
  | add a b _ _ =>
    intro N D h hn
    simp only [monoLD] at h
    obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hz
    exact rat_ld x ρ hx hP _ ND hND hz.1 hz.2
  | exp a _ =>
    intro N D h _
    simp [monoLD, ratOf] at h
  | log a _ =>
    intro N D h _
    simp [monoLD, ratOf] at h
  | atan a _ =>
    intro N D h _
    simp [monoLD, ratOf] at h

end Spec

end ML

end Uni
