import RischTragerBronstein.Mixed.CurveRad
import RischTragerBronstein.Mixed.MTBaseLine

/-!
# A curve of degree one in `x`: every integrand is elementary

If `F(x, y) = a(y) x + b(y)` with `a`, `b` coprime in `ℚ[y]` (`y³ − 3y = x`, `y³ + x y = 1`), the
curve is rational with the parameter `y`: in every differential field `E` generated over its
constants `Kc` by `x` (`x′ = 1`) and a root `y` of `F(x, ·)`, `a(y) ≠ 0` (Bézout), so
`x = −b(y)/a(y)` and `E = Kc(y)`; `y′ ≠ 0` (differentiate `a(y) x + b(y) = 0`), and after the change
of derivation `(1/y′) d/dx` (`hasElementaryIntegral_rescale_iff`) every element of `E` is a rational
function of `y` with `y` of derivative `1`, which has an elementary integral
(`hasElementaryIntegral_rational_in`). No irreducibility of the curve is needed.

* `linChk Fq u v`: every coefficient of `F` (a polynomial in `x`) has degree `≤ 1`, and
  `u a + v b = 1` by the zero test; `linFind`: `u`, `v` by the extended Euclidean algorithm
  (unverified, checked by `linChk`).
* **`linCurve_elem`**: every element of such a field has an elementary integral;
  `linDecide`, **`linDecide_spec`**: the decision (always `elementary`) in the shape of
  `algDecide_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Sup Curves.MT.Front GenAnti Biquad UE

/-- The coefficients of `xᵏ` in the coefficients of `F`: a polynomial in `y`. -/
def coefY (Fq : BPoly ℚ) (k : ℕ) : CPoly ℚ := Fq.map (fun c ↦ c.getD k 0)

/-- **The check of a curve of degree one in `x`**: `F = a(y) x + b(y)` with `u a + v b = 1`. -/
def linChk (Fq : BPoly ℚ) (u v : CPoly ℚ) : Bool :=
  Fq.all (fun c ↦ decide (c.length ≤ 2)) &&
    isZero (CPoly.add (CPoly.add (CPoly.mul u (coefY Fq 1)) (CPoly.mul v (coefY Fq 0))) [-1])

/-- The Bézout coefficients (unverified: checked by `linChk`). -/
def linFind (Fq : BPoly ℚ) : Option (CPoly ℚ × CPoly ℚ) :=
  let a := coefY Fq 1
  let b := coefY Fq 0
  let g := egcd a b
  match CPoly.trim g.1 with
  | [c] =>
    let u := g.2.1.map (· / c)
    let v := g.2.2.map (· / c)
    if linChk Fq u v then some (u, v) else none
  | _ => none

universe u

section Curve

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma ev_lin (x y : E) : ∀ Fq : BPoly ℚ, Fq.all (fun c ↦ decide (c.length ≤ 2)) = true →
    (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y =
      P y (coefY Fq 0) + x * P y (coefY Fq 1)
  | [], _ => by simp [coefY, P_nil]
  | c :: W, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ev_lin x y W h.2
    have hc : aeval x (toPoly c) = (c.getD 0 0 : E) + x * (c.getD 1 0 : E) := by
      match c, h.1 with
      | [], _ => simp
      | [b], _ => simp [toPoly_cons]
      | [b, a], _ => simp [toPoly_cons]; ring
    have e1 : P y (coefY (c :: W) 0) = (c.getD 0 0 : E) + y * P y (coefY W 0) := by
      simp [coefY, P, toPoly_cons]
    have e2 : P y (coefY (c :: W) 1) = (c.getD 1 0 : E) + y * P y (coefY W 1) := by
      simp [coefY, P, toPoly_cons]
    rw [e1, e2]
    simp only [toB_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_X, eval_C, coe_mapRingHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_map_algebraMap] at ih ⊢
    rw [ih, hc]
    ring

/-- **On a curve of degree one in `x`, every element of the field has an elementary
integral.** -/
theorem linCurve_elem (Fq : BPoly ℚ) (u v : CPoly ℚ) (hchk : linChk Fq u v = true)
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (f : E) : HasElementaryIntegral f := by
  simp only [linChk, Bool.and_eq_true] at hchk
  obtain ⟨hlen, hbz⟩ := hchk
  set A := P y (coefY Fq 1) with hAdef
  set B := P y (coefY Fq 0) with hBdef
  have hrel : B + x * A = 0 := by rw [← ev_lin (Kc := Kc) x y Fq hlen]; exact hy
  -- Bézout: `u(y) a(y) + v(y) b(y) = 1`
  have hbez : P y u * A + P y v * B = 1 := by
    have h0 := (CPoly.isZero_iff _).mp hbz
    simp only [toPoly_add, toPoly_mul, toPoly_cons, toPoly_nil, mul_zero, add_zero] at h0
    have h1 := congrArg (aeval y) h0
    simp only [map_add, map_mul, aeval_C, map_zero, eq_ratCast] at h1
    simp only [hAdef, hBdef, P]
    push_cast at h1
    linear_combination h1
  have hA : A ≠ 0 := by
    intro h0
    have hB : B = 0 := by rw [h0, mul_zero, add_zero] at hrel; exact hrel
    rw [h0, hB, mul_zero, mul_zero, add_zero] at hbez
    exact zero_ne_one hbez
  -- `y′ ≠ 0`
  have hy0 : y′ ≠ 0 := by
    intro h0
    have hd := congrArg (fun w : E ↦ w′) hrel
    simp only [Derivation.leibniz, map_add, map_zero, smul_eq_mul] at hd
    have hA' : A′ = 0 := by
      rw [hAdef, P, aeval_deriv_rat, h0, mul_zero]
    have hB' : B′ = 0 := by
      rw [hBdef, P, aeval_deriv_rat, h0, mul_zero]
    rw [hA', hB', hx] at hd
    exact hA (by linear_combination hd)
  -- every element of `E` is a rational function of `y`
  have hxy : x = -B / A := by field_simp; linear_combination hrel
  have hall : ∀ z : E, z ∈ Kc⟮y⟯ := by
    intro z
    have hz : z ∈ (Kc⟮x⟯⟮y⟯).restrictScalars Kc := hgen z
    rw [IntermediateField.adjoin_simple_adjoin_simple] at hz
    refine (adjoin_le_iff.mpr ?_) hz
    have hyM : y ∈ Kc⟮y⟯ := mem_adjoin_simple_self Kc y
    intro w hw
    rcases hw with rfl | hw
    · rw [hxy]
      exact div_mem (neg_mem (P_mem _ y hyM _)) (P_mem _ y hyM _)
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact hyM
  -- the change of derivation `(1/y′) d/dx`
  obtain ⟨φ, hφ⟩ : ∃ φ : E, φ = (y′)⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero hy0
  have hd : ∀ w : E, (rescale dE φ).deriv w = φ * w′ := fun w ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
        hC k, map_zero, mul_zero])
  have hy1 : (rescale dE φ).deriv y = 1 := by rw [hd, hφ, inv_mul_cancel₀ hy0]
  rw [← hasElementaryIntegral_rescale_iff dE φ f hφ0]
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := Kc) (α := y) (φ * f)).mp (hall (φ * f))
  by_cases hs : s = 0
  · have key := @hasElementaryIntegral_rational_in Kc E _ _ _ _ (rescale dE φ) _ hDA hC y hy1
      0 1 one_ne_zero 0
    have e0 : φ * f = 0 := by rw [hrs, hs, map_zero, div_zero]
    rw [e0]
    simpa only [map_zero, map_one, div_one, zero_div, add_zero, zero_add] using key
  · have key := @hasElementaryIntegral_rational_in Kc E _ _ _ _ (rescale dE φ) _ hDA hC y hy1
      r s hs 0
    rw [hrs]
    simpa only [map_zero, zero_add] using key

end Curve

/-- **The decision on a curve of degree one in `x`**: `elementary`, when `linFind` gives
Bézout coefficients. -/
def linDecide (Fq : BPoly ℚ) : Option Bool :=
  match linFind Fq with
  | some (u, v) => if linChk Fq u v then some true else none
  | none => none

/-- **`linDecide` is correct**, in the shape of `algDecide_spec`. -/
theorem linDecide_spec (Fq : BPoly ℚ) (e : EE) (ans : Bool) (h : linDecide Fq = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold linDecide at h
  split at h
  · next u v _ =>
    split_ifs at h with hchk
    obtain rfl := Option.some.inj h
    simp only [true_iff]
    exact linCurve_elem Fq u v hchk hC x y hx hy hgen _
  · simp at h

end Uni
