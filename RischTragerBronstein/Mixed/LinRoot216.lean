import RischTragerBronstein.Mixed.PowVar206
import RischTragerBronstein.Mixed.AffineVar

/-!
# A root of a linear polynomial as the variable (a216)

`√(x+1) ∛(x−1)/(x²+1)` has two radicals of different radicands; its field is the function field
of `s² = c³ + 2` (`s = √(x+1)`, `c = ∛(x−1)`), a curve of genus 1 with **one** radical over
`ℚ(c)`. In general, with `ℓ = αx + β` (`α ≠ 0`) and `x = k t^L + σ` (`k = 1/α`, `σ = −β/α`),
`ℓ = t^L`, and every root `ℓ^{1/n}` (`n ∣ L`) is `t^{L/n}` near a positive real `t`:
`∫ f(x) dx = k ∫ f(k t^L + σ) L t^{L−1} dt`, and the read integrand has one radicand fewer.
(a206's `Uni.PW.powRead` is the case `ℓ = x`.)

* `linOf a`: the pair `(α, β)` when the expression `a` (no nodes; sums, negations, products
  with a constant factor, inverses of constants) is `αx + β`; `linOf_fv`: then the function of
  `a` with any `r` substituted for `x` is `α r + β`;
* `linSub L k σ e`: `e` with `x` replaced by `k x^L + σ` and `root(a, n)` by `x^{L/n}` when
  `a` is `αx + β` with `αk = 1`, `ασ + β = 0`, `n ∣ L`; `fv_linSub_pt`: the same function as
  `substX (x^L) (substX (k x + σ) e)` near a positive real point;
* **`hei_linRead`**: `∫ f(x) dx` is elementary at `k t^L + σ` iff `∫ L x^{L−1} · linSub L k σ e`
  is at `t` (`t > 0` rational, both readings good at `t`), each over the differential field of
  the germs of its own node functions. The affine change is `Uni.RM.hei_affR` (a162), the power
  `Uni.PW.hei_powX` (a206), the roots `Uni.GE.hei_germ_eq'` (a183).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni.LR216

open Uni.RM Uni.GE Uni.PW

/-- **`a = αx + β`**: the pair `(α, β)`, for an expression without nodes built from `x` and
constants by sums, negations, products with a constant factor and inverses of constants. -/
def linOf : UE → Option (ℚ × ℚ)
  | .x => some (1, 0)
  | .cst q => some (0, q)
  | .add a b =>
    match linOf a, linOf b with
    | some p, some q => some (p.1 + q.1, p.2 + q.2)
    | _, _ => none
  | .neg a =>
    match linOf a with
    | some p => some (-p.1, -p.2)
    | none => none
  | .mul a b =>
    match linOf a, linOf b with
    | some p, some q =>
      if p.1 = 0 then some (p.2 * q.1, p.2 * q.2)
      else if q.1 = 0 then some (q.2 * p.1, q.2 * p.2) else none
    | _, _ => none
  | .inv a =>
    match linOf a with
    | some p => if p.1 = 0 then some (0, p.2⁻¹) else none
    | none => none
  | .root _ _ => none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The function of `a = αx + β` with `r` substituted for `x` is `α r + β`. -/
lemma linOf_fv (o : UE → Option ℂ) (r : UE) (y : ℂ) :
    ∀ (a : UE) (p : ℚ × ℚ), linOf a = some p →
      fv o (substX r a) y = (p.1 : ℂ) * fv o r y + (p.2 : ℂ)
  | .x, p, h => by
    simp only [linOf, Option.some.injEq] at h
    subst h
    change fv o r y = ((1 : ℚ) : ℂ) * fv o r y + ((0 : ℚ) : ℂ)
    push_cast; ring
  | .cst q, p, h => by
    simp only [linOf, Option.some.injEq] at h
    subst h
    change (q : ℂ) = ((0 : ℚ) : ℂ) * fv o r y + (q : ℂ)
    push_cast; ring
  | .add a b, p, h => by
    simp only [linOf] at h
    cases ha : linOf a with
    | none => rw [ha] at h; simp at h
    | some pa =>
      cases hb : linOf b with
      | none => rw [ha, hb] at h; simp at h
      | some pb =>
        rw [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        change fv o (substX r a) y + fv o (substX r b) y = _
        rw [linOf_fv o r y a pa ha, linOf_fv o r y b pb hb]
        push_cast; ring
  | .neg a, p, h => by
    simp only [linOf] at h
    cases ha : linOf a with
    | none => rw [ha] at h; simp at h
    | some pa =>
      rw [ha] at h
      simp only [Option.some.injEq] at h
      subst h
      change -fv o (substX r a) y = _
      rw [linOf_fv o r y a pa ha]
      push_cast; ring
  | .mul a b, p, h => by
    simp only [linOf] at h
    cases ha : linOf a with
    | none => rw [ha] at h; simp at h
    | some pa =>
      cases hb : linOf b with
      | none => rw [ha, hb] at h; simp at h
      | some pb =>
        rw [ha, hb] at h
        change fv o (substX r a) y * fv o (substX r b) y = _
        rw [linOf_fv o r y a pa ha, linOf_fv o r y b pb hb]
        by_cases h1 : pa.1 = 0
        · simp only [h1, if_true, Option.some.injEq] at h
          subst h
          rw [h1]
          push_cast; ring
        · by_cases h2 : pb.1 = 0
          · simp only [h1, h2, if_false, if_true, Option.some.injEq] at h
            subst h
            rw [h2]
            push_cast; ring
          · simp [h1, h2] at h
  | .inv a, p, h => by
    simp only [linOf] at h
    cases ha : linOf a with
    | none => rw [ha] at h; simp at h
    | some pa =>
      rw [ha] at h
      change (fv o (substX r a) y)⁻¹ = _
      rw [linOf_fv o r y a pa ha]
      by_cases h1 : pa.1 = 0
      · simp only [h1, if_true, Option.some.injEq] at h
        subst h
        rw [h1]
        push_cast; simp
      · simp [h1] at h
  | .root _ _, p, h => by simp [linOf] at h
  | .exp _, p, h => by simp [linOf] at h
  | .log _, p, h => by simp [linOf] at h
  | .atan _, p, h => by simp [linOf] at h

/-- The radicand `a` is `αx + β` with `α k = 1` and `α σ + β = 0`: `a(k y + σ) = y`. -/
def isTarget (k σ : ℚ) (a : UE) : Bool :=
  match linOf a with
  | some p => decide (p.1 * k = 1) && decide (p.1 * σ + p.2 = 0)
  | none => false

/-- `e` with `x` replaced by `k x^L + σ` and `root(a, n)` by `x^{L/n}` for the radicands
`a = αx + β` with `αk = 1`, `ασ + β = 0` (`n ∣ L`). -/
def linSub (L : ℕ) (k σ : ℚ) : UE → UE
  | .x => .add (.mul (.cst k) (mkNat .x L)) (.cst σ)
  | .cst q => .cst q
  | .add a b => .add (linSub L k σ a) (linSub L k σ b)
  | .mul a b => .mul (linSub L k σ a) (linSub L k σ b)
  | .neg a => .neg (linSub L k σ a)
  | .inv a => .inv (linSub L k σ a)
  | .root n a =>
    if isTarget k σ a = true ∧ n ≠ 0 ∧ n ∣ L then mkNat .x (L / n)
    else .root n (linSub L k σ a)
  | .exp a => .exp (linSub L k σ a)
  | .log a => .log (linSub L k σ a)
  | .atan a => .atan (linSub L k σ a)

/-- **The read integrand** `L x^{L−1} · linSub L k σ e` (in the variable `t`, written `x`):
`∫ f(x) dx = k ∫ linRead dt`. -/
def linRead (L : ℕ) (k σ : ℚ) (e : UE) : UE := .mul (kapE L) (linSub L k σ e)

/-- The two substitutions as one. -/
def twoSub (L : ℕ) (k σ : ℚ) (e : UE) : UE := substX (mkNat .x L) (substX (affR k σ) e)

lemma substX_comp (s r : UE) : ∀ e : UE, substX s (substX r e) = substX (substX s r) e
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by
    change UE.add (substX s (substX r a)) (substX s (substX r b)) = UE.add _ _
    rw [substX_comp s r a, substX_comp s r b]
  | .mul a b => by
    change UE.mul (substX s (substX r a)) (substX s (substX r b)) = UE.mul _ _
    rw [substX_comp s r a, substX_comp s r b]
  | .neg a => by
    change UE.neg (substX s (substX r a)) = UE.neg _
    rw [substX_comp s r a]
  | .inv a => by
    change UE.inv (substX s (substX r a)) = UE.inv _
    rw [substX_comp s r a]
  | .root n a => by
    change UE.root n (substX s (substX r a)) = UE.root n _
    rw [substX_comp s r a]
  | .exp a => by
    change UE.exp (substX s (substX r a)) = UE.exp _
    rw [substX_comp s r a]
  | .log a => by
    change UE.log (substX s (substX r a)) = UE.log _
    rw [substX_comp s r a]
  | .atan a => by
    change UE.atan (substX s (substX r a)) = UE.atan _
    rw [substX_comp s r a]

/-- A target radicand after the two substitutions is `y^L`. -/
lemma fv_target (L : ℕ) (k σ : ℚ) (y : ℂ) {a : UE} (h : isTarget k σ a = true) :
    fv ov0 (twoSub L k σ a) y = y ^ L := by
  unfold isTarget at h
  cases ha : linOf a with
  | none => rw [ha] at h; simp at h
  | some p =>
    rw [ha] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    unfold twoSub
    rw [substX_comp, linOf_fv ov0 _ y a p ha]
    have hr : fv ov0 (substX (mkNat .x L) (affR k σ)) y = (k : ℂ) * y ^ L + (σ : ℂ) := by
      change (k : ℂ) * fv ov0 (mkNat .x L) y + (σ : ℂ) = _
      rw [fv_mkNat_x]; rfl
    rw [hr]
    have h1' : (p.1 : ℂ) * (k : ℂ) = 1 := by exact_mod_cast h1
    have h2' : (p.1 : ℂ) * (σ : ℂ) + (p.2 : ℂ) = 0 := by exact_mod_cast h2
    linear_combination (y ^ L) * h1' + h2'

/-- At a point where `(y^L)^{1/n} = y^{L/n}` for every `n ∣ L`, `linSub L k σ e` and the
substituted expression have the same value. -/
lemma fv_linSub_pt (L : ℕ) (k σ : ℚ) (y : ℂ)
    (hy : ∀ n : ℕ, n ≠ 0 → n ∣ L → (y ^ L) ^ ((n : ℂ)⁻¹) = y ^ (L / n)) :
    ∀ e : UE, fv ov0 (linSub L k σ e) y = fv ov0 (twoSub L k σ e) y
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by
    change fv ov0 (linSub L k σ a) y + fv ov0 (linSub L k σ b) y =
      fv ov0 (twoSub L k σ a) y + fv ov0 (twoSub L k σ b) y
    rw [fv_linSub_pt L k σ y hy a, fv_linSub_pt L k σ y hy b]
  | .mul a b => by
    change fv ov0 (linSub L k σ a) y * fv ov0 (linSub L k σ b) y =
      fv ov0 (twoSub L k σ a) y * fv ov0 (twoSub L k σ b) y
    rw [fv_linSub_pt L k σ y hy a, fv_linSub_pt L k σ y hy b]
  | .neg a => by
    change -fv ov0 (linSub L k σ a) y = -fv ov0 (twoSub L k σ a) y
    rw [fv_linSub_pt L k σ y hy a]
  | .inv a => by
    change (fv ov0 (linSub L k σ a) y)⁻¹ = (fv ov0 (twoSub L k σ a) y)⁻¹
    rw [fv_linSub_pt L k σ y hy a]
  | .root n a => by
    by_cases hc : isTarget k σ a = true ∧ n ≠ 0 ∧ n ∣ L
    · simp only [linSub]
      rw [if_pos hc]
      obtain ⟨ht, hn, hd⟩ := hc
      change fv ov0 (mkNat .x (L / n)) y = fv ov0 (twoSub L k σ a) y ^ ((n : ℂ)⁻¹)
      rw [fv_mkNat_x, fv_target L k σ y ht]
      exact (hy n hn hd).symm
    · simp only [linSub]
      rw [if_neg hc]
      change fv ov0 (linSub L k σ a) y ^ ((n : ℂ)⁻¹) = fv ov0 (twoSub L k σ a) y ^ ((n : ℂ)⁻¹)
      rw [fv_linSub_pt L k σ y hy a]
  | .exp a => by
    change Complex.exp (fv ov0 (linSub L k σ a) y) = Complex.exp (fv ov0 (twoSub L k σ a) y)
    rw [fv_linSub_pt L k σ y hy a]
  | .log a => by
    change Complex.log (fv ov0 (linSub L k σ a) y) = Complex.log (fv ov0 (twoSub L k σ a) y)
    rw [fv_linSub_pt L k σ y hy a]
  | .atan a => by
    change Complex.arctan (fv ov0 (linSub L k σ a) y) =
      Complex.arctan (fv ov0 (twoSub L k σ a) y)
    rw [fv_linSub_pt L k σ y hy a]

/-- **`x = k t^L + σ` with the roots of `ℓ = (x − σ)/k` read as powers of `t`**: at a positive
rational `t` where the substituted expression and the reading are good, `∫ f(x) dx` is
elementary at `k t^L + σ` iff `∫ linRead L k σ e` is elementary at `t`, each over the
differential field of the germs of its own node functions. -/
theorem hei_linRead {L : ℕ} (hL : 0 < L) {t : ℚ} (ht : 0 < t) {k : ℚ} (σ : ℚ) (hk : k ≠ 0)
    (e : UE) (hg₁ : Good (t : ℂ) ov0 (twoSub L k σ e))
    (hg₂ : Good (t : ℂ) ov0 (linSub L k σ e)) :
    HasElementaryIntegral (gR ((k : ℂ) * (t : ℂ) ^ L + σ) ov0 e) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 (linRead L k σ e)) := by
  have hz : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine (hei_affR σ hk ((t : ℂ) ^ L) e).symm.trans ?_
  refine (hei_powX hL hz (substX (affR k σ) e) hg₁).trans ?_
  refine hei_germ_eq' ⟨good_kapE _ _ L, hg₁⟩ ⟨good_kapE _ _ L, hg₂⟩ ?_
  filter_upwards [ev_root_id ht L] with y hy
  change fv ov0 (kapE L) y * fv ov0 (twoSub L k σ e) y =
    fv ov0 (kapE L) y * fv ov0 (linSub L k σ e) y
  rw [fv_linSub_pt L k σ y hy e]

end Uni.LR216
