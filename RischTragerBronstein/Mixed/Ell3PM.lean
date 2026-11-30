import RischTragerBronstein.Mixed.Ell3CM
import RischTragerBronstein.Algebraic.SupLogAbel
import RischTragerBronstein.Algebraic.SupPrincipalMul
import RischTragerBronstein.Algebraic.SupBridge

/-!
# Principal divisors on `y³ = a₂x² + a₁x + a₀` with points over `ℚ(ζ₃)` (rational data)

Data over a field `F` of characteristic zero containing a primitive cube root of unity `ζ`:
rational coefficients `a₂ ≠ 0, a₁, a₀` with `B = a₂²(a₁² − 4a₂a₀)/4 ≠ 0`, and points
`(tᵢ, rᵢ ζ^{jᵢ})` (`tᵢ, rᵢ ∈ ℚ`, `rᵢ³ = p(tᵢ)`, `rᵢ ≠ 0`). The point `(tᵢ, rᵢ)` is the rational
point `P₀ᵢ = (a₂rᵢ, a₂²tᵢ + a₂a₁/2)` of `W : Y² = X³ + B` (`p0`), and `(tᵢ, rᵢζʲ)` is `[ζ]ʲ P₀ᵢ`.
With `[ζ]ʲ = u_j + v_j [ζ]` (`cUV`), the divisor `∑ mᵢ (tᵢ, rᵢζ^{jᵢ}) − (∑ mᵢ)∞` corresponds to
`U + [ζ]V`, `U = ∑ mᵢ u_{jᵢ} P₀ᵢ`, `V = ∑ mᵢ v_{jᵢ} P₀ᵢ` in `W(ℚ)` (`uQ`, `vQ`).

* **`pm3_sound`**: if the divisor is principal (`PrincipalMulN` over `F`), then `3U = 3V = 0`;
* **`pm3_complete`**: if `U = V = 0`, the divisor is principal.

(Abel's theorem `abel3_sum` / `exists_h3` on the base change to `F̄`, and `cm_key`.)
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Differential Differential.SuperData

namespace Ell3

open scoped Classical

/-- `[ζ]ʲ = u_j + v_j [ζ]`: `(u, v)` from `[ζ]² = −1 − [ζ]`. -/
def cUV : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (-(cUV j).2, (cUV j).1 - (cUV j).2)

section Gen

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] {B : K} {ζ : K}
  (hζ : ζ ^ 2 + ζ + 1 = 0)

lemma mulZ_iter (hB : B ≠ 0) (P : (WS B).Point) (j : ℕ) :
    (mulZ hζ)^[j] P = (cUV j).1 • P + (cUV j).2 • mulZ hζ P := by
  induction j with
  | zero => simp [cUV]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_zsmul, map_zsmul, mulZ_mulZ hζ hB]
    simp only [cUV, smul_sub, smul_neg, neg_smul, sub_smul]
    abel

lemma mulZ_iter_some {x y : K} (h : (WS B).Nonsingular x y) (j : ℕ) :
    ∃ h', (mulZ hζ)^[j] (Point.some x y h) = Point.some (ζ ^ j * x) y h' := by
  induction j with
  | zero => exact ⟨by simpa using h, by simp⟩
  | succ j ih =>
    obtain ⟨h', e⟩ := ih
    refine ⟨?_, ?_⟩
    · have := ns_mulZ hζ h'; rwa [← mul_assoc, ← pow_succ'] at this
    · rw [Function.iterate_succ_apply', e, mulZ_some]
      simp only [Point.some.injEq, and_true]; ring

end Gen

lemma quad_separable {K : Type*} [Field K] [CharZero K] (a2 a1 a0 : K)
    (hB : SuperData.B3 a2 a1 a0 ≠ 0) :
    (Polynomial.C a2 * X ^ 2 + Polynomial.C a1 * X + Polynomial.C a0).Separable := by
  set D := 4 * a2 * a0 - a1 ^ 2 with hD
  have hD0 : D ≠ 0 := by
    intro h0; apply hB; simp only [SuperData.B3]
    have : a1 ^ 2 - 4 * a2 * a0 = 0 := by linear_combination -h0
    rw [this]; ring
  rw [Polynomial.separable_def]
  refine ⟨Polynomial.C (4 * a2 / D), -(Polynomial.C (1 / D) * (Polynomial.C (2 * a2) * X +
    Polynomial.C a1)), ?_⟩
  have hd : derivative (Polynomial.C a2 * X ^ 2 + Polynomial.C a1 * X + Polynomial.C a0) =
      Polynomial.C (2 * a2) * X + Polynomial.C a1 := by
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      zero_mul, zero_add, mul_one, add_zero, map_mul, map_ofNat]
    norm_num
    simp only [map_ofNat]
    ring
  rw [hd]
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_X, eval_one]
  field_simp
  ring

variable {F : Type*} [Field F] [CharZero F]

/-- The rational point `(a₂r, a₂²t + a₂a₁/2)` of `Y² = X³ + B`. -/
lemma p0_eq (a2 a1 a0 t r : ℚ) (hon : r ^ 3 = a2 * t ^ 2 + a1 * t + a0) :
    (a2 ^ 2 * t + SuperData.hC3 a2 a1) ^ 2 = (a2 * r) ^ 3 + SuperData.B3 a2 a1 a0 := by
  have := SuperData.key3 a2 a1 a0 t r
  rw [← hon, sub_self, mul_zero] at this
  linear_combination this

/-- **The rational point `P₀`.** -/
noncomputable def p0 (a2 a1 a0 : ℚ) (hB : SuperData.B3 a2 a1 a0 ≠ 0) (t r : ℚ)
    (hon : r ^ 3 = a2 * t ^ 2 + a1 * t + a0) : (WS (SuperData.B3 a2 a1 a0)).Point :=
  Point.some (a2 * r) (a2 ^ 2 * t + SuperData.hC3 a2 a1) (ws_ns hB (p0_eq a2 a1 a0 t r hon))

section Data

variable (a2 a1 a0 : ℚ) (hB : SuperData.B3 a2 a1 a0 ≠ 0) {R : ℕ} (t r : Fin R → ℚ) (j : Fin R → ℕ)
  (hon : ∀ i, r i ^ 3 = a2 * t i ^ 2 + a1 * t i + a0)

/-- `U = ∑ mᵢ u_{jᵢ} P₀ᵢ`. -/
noncomputable def uQ (m : Fin R → ℕ) : (WS (SuperData.B3 a2 a1 a0)).Point :=
  ∑ i, ((m i : ℤ) * (cUV (j i)).1) • p0 a2 a1 a0 hB (t i) (r i) (hon i)

/-- `V = ∑ mᵢ v_{jᵢ} P₀ᵢ`. -/
noncomputable def vQ (m : Fin R → ℕ) : (WS (SuperData.B3 a2 a1 a0)).Point :=
  ∑ i, ((m i : ℤ) * (cUV (j i)).2) • p0 a2 a1 a0 hB (t i) (r i) (hon i)

/-- The quadratic over `F`. -/
noncomputable def quadF (F : Type*) [Field F] (a2 a1 a0 : ℚ) : F[X] :=
  Polynomial.C (a2 : F) * X ^ 2 + Polynomial.C (a1 : F) * X + Polynomial.C (a0 : F)

end Data

/-! ### The divisor of a list on the base change -/

section Lists

variable {C : Type*} [Field C] [CharZero C] [IsAlgClosed C] {a2 a1 a0 : C}

lemma divL3_ofFn {R : ℕ} (f : Fin R → ℤ × (SuperData.W3 a2 a1 a0).Point) :
    SuperData.divL3 a2 a1 a0 (List.ofFn f) = ∑ i, (f i).1 • SuperData.δ3 a2 a1 a0 (f i).2 := by
  induction R with
  | zero => simp [SuperData.divL3]
  | succ R ih =>
    rw [List.ofFn_succ, SuperData.divL3, ih, Fin.sum_univ_succ]

lemma sumL3_ofFn {R : ℕ} (f : Fin R → ℤ × (SuperData.W3 a2 a1 a0).Point) :
    SuperData.sumL3 a2 a1 a0 (List.ofFn f) = ∑ i, (f i).1 • (f i).2 := by
  induction R with
  | zero => simp [SuperData.sumL3]
  | succ R ih =>
    rw [List.ofFn_succ, SuperData.sumL3, ih, Fin.sum_univ_succ]

end Lists

section Main

variable (ζF : F) (hζF : ζF ^ 2 + ζF + 1 = 0) (a2 a1 a0 : ℚ) (ha2 : a2 ≠ 0)
  (hB : SuperData.B3 a2 a1 a0 ≠ 0) {R : ℕ} (t r : Fin R → ℚ) (j : Fin R → ℕ)
  (hr0 : ∀ i, r i ≠ 0) (hon : ∀ i, r i ^ 3 = a2 * t i ^ 2 + a1 * t i + a0)
  (hinj : Function.Injective fun i ↦ ((t i : F), (r i : F) * ζF ^ j i))

local notation "Kb" => AlgebraicClosure F

include ha2 hB in
/-- The base change data. -/
private lemma setup :
    let φ := algebraMap F Kb
    let fK := Polynomial.C (a2 : Kb) * X ^ 2 + Polynomial.C (a1 : Kb) * X + Polynomial.C (a0 : Kb)
    (quadF F a2 a1 a0).map φ = fK ∧ Squarefree fK ∧ 0 < fK.natDegree ∧ fK.natDegree = 2 := by
  intro φ fK
  have hB' : SuperData.B3 (a2 : Kb) (a1 : Kb) (a0 : Kb) ≠ 0 := by
    have : SuperData.B3 (a2 : Kb) (a1 : Kb) (a0 : Kb) = ((SuperData.B3 a2 a1 a0 : ℚ) : Kb) := by
      simp only [SuperData.B3]; push_cast; ring
    rw [this]; exact_mod_cast hB
  have ha2' : (a2 : Kb) ≠ 0 := by exact_mod_cast ha2
  have hdeg : fK.natDegree = 2 := by
    simp only [fK]; compute_degree!
  refine ⟨?_, (quad_separable _ _ _ hB').squarefree, by omega, hdeg⟩
  simp only [quadF, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, φ, fK, map_ratCast]

include hζF ha2 hB hr0 hon hinj

/-- **A principal divisor gives `3U = 3V = 0`.** -/
theorem pm3_sound (m : Fin R → ℕ)
    (h : Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 (fun i ↦ (t i : F))
      (fun i ↦ (r i : F) * ζF ^ j i) m 1) :
    (3 : ℤ) • uQ a2 a1 a0 hB t r j hon m = 0 ∧ (3 : ℤ) • vQ a2 a1 a0 hB t r j hon m = 0 := by
  set φ := algebraMap F Kb with hφ
  obtain ⟨hmap, hsqK, hpK, hdegK⟩ := setup (F := F) a2 a1 a0 ha2 hB
  set fK := Polynomial.C (a2 : Kb) * X ^ 2 + Polynomial.C (a1 : Kb) * X + Polynomial.C (a0 : Kb)
    with hfK
  have hPK := h.map φ
  rw [hmap] at hPK
  set S := stdSuper Kb fK 3 (by norm_num) hsqK hpK (by norm_num) with hS
  have hn3 : S.n = 3 := rfl
  have hpE : S.p = fK := rfl
  set ζK := φ ζF with hζK
  have hζK2 : ζK ^ 2 + ζK + 1 = 0 := by
    rw [hζK, ← map_pow, ← map_add, ← map_one φ, ← map_add, hζF, map_zero]
  have hζ3 : ζK ^ 3 = 1 := zeta_cube hζK2
  set αK : Fin R → Kb := fun i ↦ (t i : Kb) with hαK
  set βK : Fin R → Kb := fun i ↦ (r i : Kb) * ζK ^ j i with hβK
  have hα : (fun i ↦ φ ((t i : F))) = αK := by funext i; simp [hαK, φ]
  have hβ : (fun i ↦ φ ((r i : F) * ζF ^ j i)) = βK := by funext i; simp [hβK, hζK, φ]
  rw [hα, hβ] at hPK
  obtain ⟨W, hW0, hWs, hWv⟩ := hPK
  have hinjK : Function.Injective fun i ↦ (αK i, βK i) := by
    intro i i' e
    apply hinj
    simp only [Prod.mk.injEq] at e ⊢
    refine ⟨φ.injective ?_, φ.injective ?_⟩
    · have := e.1; simpa [hαK, φ] using this
    · have := e.2; simpa [hβK, hζK, φ] using this
  have hζK0 : ζK ≠ 0 := zeta_ne hζK2
  have hβ0 : ∀ i, βK i ≠ 0 := fun i ↦
    mul_ne_zero (by exact_mod_cast hr0 i) (pow_ne_zero _ hζK0)
  have hβf : ∀ i, βK i ^ S.n = S.p.eval (αK i) := fun i ↦ by
    rw [hn3, hpE, hβK, hαK]
    simp only [hfK, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hz : ζK ^ (3 * j i) = 1 := by rw [pow_mul, hζ3, one_pow]
    have := congrArg (fun q : ℚ ↦ (q : Kb)) (hon i)
    push_cast at this
    rw [mul_pow, ← pow_mul, mul_comm (j i) 3, hz, mul_one, this]
  have hcop : Nat.Coprime S.n S.p.natDegree := by rw [hn3, hpE, hdegK]; norm_num
  obtain ⟨hw0, -, hwo, hwoff, -⟩ := S.divisor_of_vanish (K := Kb) hcop αK βK m hinjK hβ0 hβf W hW0
    (fun a b hab ↦ by
      have := hWs a b hab
      rw [hn3, hpE, hdegK]; simpa using this)
    (fun q ↦ by rw [hn3, hpE]; simpa using hWv q)
  -- the points on Mathlib's model
  have ha2K : (a2 : Kb) ≠ 0 := by exact_mod_cast ha2
  have hBK : SuperData.B3 (a2 : Kb) (a1 : Kb) (a0 : Kb) = algebraMap ℚ Kb (SuperData.B3 a2 a1 a0) := by
    simp only [SuperData.B3, eq_ratCast]; push_cast; ring
  have hB' : SuperData.B3 (a2 : Kb) (a1 : Kb) (a0 : Kb) ≠ 0 := by
    rw [hBK]; exact (map_ne_zero_iff _ (algebraMap ℚ Kb).injective).mpr hB
  have hψeq : ∀ i, (SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb)).Nonsingular ((a2 : Kb) * βK i)
      ((a2 : Kb) ^ 2 * αK i + SuperData.hC3 (a2 : Kb) (a1 : Kb)) := fun i ↦ by
    refine ws_ns hB' ?_
    have := SuperData.key3 (a2 : Kb) (a1 : Kb) (a0 : Kb) (αK i) (βK i)
    have hc : βK i ^ 3 = (a2 : Kb) * αK i ^ 2 + (a1 : Kb) * αK i + (a0 : Kb) := by
      have := hβf i; rw [hn3, hpE] at this; rw [this]; simp [hfK]
    rw [← hc, sub_self, mul_zero] at this
    linear_combination this
  set ψ : Fin R → (SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb)).Point :=
    fun i ↦ Point.some _ _ (hψeq i) with hψ
  set l := List.ofFn fun i ↦ ((m i : ℤ), ψ i) with hl
  have hδ : ∀ i z, SuperData.δ3 (a2 : Kb) (a1 : Kb) (a0 : Kb) (ψ i) z =
      if z = (αK i, βK i) then 1 else 0 := fun i z ↦ by
    simp only [hψ, SuperData.δ3]
    have e : (((a2 : Kb) ^ 2 * αK i + SuperData.hC3 (a2 : Kb) (a1 : Kb) -
        SuperData.hC3 (a2 : Kb) (a1 : Kb)) / (a2 : Kb) ^ 2, (a2 : Kb) * βK i / (a2 : Kb)) =
        (αK i, βK i) := by
      simp only [Prod.mk.injEq, add_sub_cancel_right]; constructor <;> field_simp
    rw [e]
  have hdiv : S.DivIs (S.elemW W) (SuperData.divL3 (a2 : Kb) (a1 : Kb) (a0 : Kb) l) := by
    intro α' β' hv
    rw [hl, divL3_ofFn]
    simp only [Finset.sum_apply, Pi.smul_apply, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hpt : ∃ q, (α', β') = (αK q, βK q)
    · obtain ⟨q, hq⟩ := hpt
      rw [Finset.sum_eq_single q (fun q' _ hq' ↦ if_neg fun h' ↦ hq' (hinjK (h'.symm.trans hq)))
        (fun h' ↦ absurd (Finset.mem_univ q) h'), if_pos hq]
      simp only [Prod.mk.injEq] at hq
      rw [hq.1, hq.2]
      have := hwo q
      simpa using this
    · push_neg at hpt
      rw [Finset.sum_eq_zero fun q _ ↦ if_neg (hpt q)]
      exact hwoff α' β' (by simpa using hv) (fun q ↦ by simpa using hpt q)
  have hsum := SuperData.abel3_sum (S := S) hn3 ha2K (by rw [hpE]) hB' l (S.elemW W) hw0 hdiv
  rw [hl, sumL3_ofFn] at hsum
  -- transport to `W(F̄) ⊇ W(ℚ)` and decompose along `[ζ]`
  have hW : SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb) = WS (algebraMap ℚ Kb (SuperData.B3 a2 a1 a0)) := by
    simp only [SuperData.W3, SuperData.WA, WS, hBK]
  have hcast := congrArg (FFHeight.castHom hW) hsum
  rw [map_sum, map_zero] at hcast
  simp only [map_zsmul] at hcast
  have hBQ : algebraMap ℚ Kb (SuperData.B3 a2 a1 a0) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ Kb).injective).mpr hB
  have hψι : ∀ i, FFHeight.castHom hW (ψ i) =
      (mulZ hζK2)^[j i] (iotaQ Kb _ (p0 a2 a1 a0 hB (t i) (r i) (hon i))) := fun i ↦ by
    obtain ⟨h1, e1⟩ := iotaQ_some (K := Kb) (SuperData.B3 a2 a1 a0)
      (ws_ns hB (p0_eq a2 a1 a0 (t i) (r i) (hon i)))
    rw [p0, e1]
    obtain ⟨h2, e2⟩ := mulZ_iter_some hζK2 h1 (j i)
    rw [e2, hψ, FFHeight.castHom_some]
    simp only [Point.some.injEq, hβK, hαK, SuperData.hC3]
    constructor
    · simp only [map_mul, eq_ratCast]; ring
    · simp only [map_add, map_mul, map_pow, map_div₀, eq_ratCast]; push_cast; ring
  simp only [hψι, mulZ_iter hζK2 hBQ, smul_add, smul_smul] at hcast
  rw [Finset.sum_add_distrib] at hcast
  have key : iotaQ Kb _ (uQ a2 a1 a0 hB t r j hon m) +
      mulZ hζK2 (iotaQ Kb _ (vQ a2 a1 a0 hB t r j hon m)) = 0 := by
    rw [← hcast, uQ, vQ, map_sum, map_sum, map_sum]
    simp only [map_zsmul]
  exact cm_key hζK2 hB _ _ key

/-- **`U = V = 0` gives a principal divisor.** -/
theorem pm3_complete (m : Fin R → ℕ) (hU : uQ a2 a1 a0 hB t r j hon m = 0)
    (hV : vQ a2 a1 a0 hB t r j hon m = 0) :
    Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 (fun i ↦ (t i : F))
      (fun i ↦ (r i : F) * ζF ^ j i) m 1 := by
  set φ := algebraMap F Kb with hφ
  obtain ⟨hmap, hsqK, hpK, hdegK⟩ := setup (F := F) a2 a1 a0 ha2 hB
  set fK := Polynomial.C (a2 : Kb) * X ^ 2 + Polynomial.C (a1 : Kb) * X + Polynomial.C (a0 : Kb)
    with hfK
  set S := stdSuper Kb fK 3 (by norm_num) hsqK hpK (by norm_num) with hS
  have hn3 : S.n = 3 := rfl
  have hpE : S.p = fK := rfl
  set ζK := φ ζF with hζK
  have hζK2 : ζK ^ 2 + ζK + 1 = 0 := by
    rw [hζK, ← map_pow, ← map_add, ← map_one φ, ← map_add, hζF, map_zero]
  have hζ3 : ζK ^ 3 = 1 := zeta_cube hζK2
  set αK : Fin R → Kb := fun i ↦ (t i : Kb) with hαK
  set βK : Fin R → Kb := fun i ↦ (r i : Kb) * ζK ^ j i with hβK
  have hinjK : Function.Injective fun i ↦ (αK i, βK i) := by
    intro i i' e
    apply hinj
    simp only [Prod.mk.injEq] at e ⊢
    refine ⟨φ.injective ?_, φ.injective ?_⟩
    · have := e.1; simpa [hαK, φ] using this
    · have := e.2; simpa [hβK, hζK, φ] using this
  have hζK0 : ζK ≠ 0 := zeta_ne hζK2
  have hβ0 : ∀ i, βK i ≠ 0 := fun i ↦
    mul_ne_zero (by exact_mod_cast hr0 i) (pow_ne_zero _ hζK0)
  have hβf : ∀ i, βK i ^ S.n = S.p.eval (αK i) := fun i ↦ by
    rw [hn3, hpE, hβK, hαK]
    simp only [hfK, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hz : ζK ^ (3 * j i) = 1 := by rw [pow_mul, hζ3, one_pow]
    have := congrArg (fun q : ℚ ↦ (q : Kb)) (hon i)
    push_cast at this
    rw [mul_pow, ← pow_mul, mul_comm (j i) 3, hz, mul_one, this]
  have hcop : Nat.Coprime S.n S.p.natDegree := by rw [hn3, hpE, hdegK]; norm_num
  have ha2K : (a2 : Kb) ≠ 0 := by exact_mod_cast ha2
  have hBK : SuperData.B3 (a2 : Kb) (a1 : Kb) (a0 : Kb) = algebraMap ℚ Kb (SuperData.B3 a2 a1 a0) := by
    simp only [SuperData.B3, eq_ratCast]; push_cast; ring
  have hB' : SuperData.B3 (a2 : Kb) (a1 : Kb) (a0 : Kb) ≠ 0 := by
    rw [hBK]; exact (map_ne_zero_iff _ (algebraMap ℚ Kb).injective).mpr hB
  have hψeq : ∀ i, (SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb)).Nonsingular ((a2 : Kb) * βK i)
      ((a2 : Kb) ^ 2 * αK i + SuperData.hC3 (a2 : Kb) (a1 : Kb)) := fun i ↦ by
    refine ws_ns hB' ?_
    have := SuperData.key3 (a2 : Kb) (a1 : Kb) (a0 : Kb) (αK i) (βK i)
    have hc : βK i ^ 3 = (a2 : Kb) * αK i ^ 2 + (a1 : Kb) * αK i + (a0 : Kb) := by
      have := hβf i; rw [hn3, hpE] at this; rw [this]; simp [hfK]
    rw [← hc, sub_self, mul_zero] at this
    linear_combination this
  set ψ : Fin R → (SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb)).Point :=
    fun i ↦ Point.some _ _ (hψeq i) with hψ
  set l := List.ofFn fun i ↦ ((m i : ℤ), ψ i) with hl
  have hδ : ∀ i z, SuperData.δ3 (a2 : Kb) (a1 : Kb) (a0 : Kb) (ψ i) z =
      if z = (αK i, βK i) then 1 else 0 := fun i z ↦ by
    simp only [hψ, SuperData.δ3]
    have e : (((a2 : Kb) ^ 2 * αK i + SuperData.hC3 (a2 : Kb) (a1 : Kb) -
        SuperData.hC3 (a2 : Kb) (a1 : Kb)) / (a2 : Kb) ^ 2, (a2 : Kb) * βK i / (a2 : Kb)) =
        (αK i, βK i) := by
      simp only [Prod.mk.injEq, add_sub_cancel_right]; constructor <;> field_simp
    rw [e]
  -- the group sum vanishes
  have hW : SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb) = WS (algebraMap ℚ Kb (SuperData.B3 a2 a1 a0)) := by
    simp only [SuperData.W3, SuperData.WA, WS, hBK]
  have hBQ : algebraMap ℚ Kb (SuperData.B3 a2 a1 a0) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ Kb).injective).mpr hB
  have hψι : ∀ i, FFHeight.castHom hW (ψ i) =
      (mulZ hζK2)^[j i] (iotaQ Kb _ (p0 a2 a1 a0 hB (t i) (r i) (hon i))) := fun i ↦ by
    obtain ⟨h1, e1⟩ := iotaQ_some (K := Kb) (SuperData.B3 a2 a1 a0)
      (ws_ns hB (p0_eq a2 a1 a0 (t i) (r i) (hon i)))
    rw [p0, e1]
    obtain ⟨h2, e2⟩ := mulZ_iter_some hζK2 h1 (j i)
    rw [e2, hψ, FFHeight.castHom_some]
    simp only [Point.some.injEq, hβK, hαK, SuperData.hC3]
    constructor
    · simp only [map_mul, eq_ratCast]; ring
    · simp only [map_add, map_mul, map_pow, map_div₀, eq_ratCast]; push_cast; ring
  have hsum : SuperData.sumL3 (a2 : Kb) (a1 : Kb) (a0 : Kb) l = 0 := by
    rw [hl, sumL3_ofFn]
    apply FFHeight.castHom_injective hW
    rw [map_sum, map_zero]
    simp only [map_zsmul, hψι, mulZ_iter hζK2 hBQ, smul_add, smul_smul]
    rw [Finset.sum_add_distrib]
    have e1 : ∑ i, ((m i : ℤ) * (cUV (j i)).1) • iotaQ Kb _ (p0 a2 a1 a0 hB (t i) (r i) (hon i)) =
        iotaQ Kb _ (uQ a2 a1 a0 hB t r j hon m) := by
      rw [uQ, map_sum]; simp only [map_zsmul]
    have e2 : ∑ i, ((m i : ℤ) * (cUV (j i)).2) • mulZ hζK2
        (iotaQ Kb _ (p0 a2 a1 a0 hB (t i) (r i) (hon i))) =
        mulZ hζK2 (iotaQ Kb _ (vQ a2 a1 a0 hB t r j hon m)) := by
      rw [vQ, map_sum, map_sum]; simp only [map_zsmul]
    rw [e1, e2, hU, hV, map_zero, map_zero, add_zero]
  obtain ⟨w, hw0, hwd⟩ := SuperData.exists_h3 (S := S) hn3 ha2K (by rw [hpE]) hB' l
  rw [hsum] at hwd
  have hwd' : S.DivIs w (SuperData.divL3 (a2 : Kb) (a1 : Kb) (a0 : Kb) l) := by
    intro α' β' hv; rw [hwd α' β' hv]; simp [SuperData.δ3]
  set Γ : Kb × Kb → ℕ := fun Q ↦ ∑ q, if Q = (algebraMap Kb Kb (αK q), algebraMap Kb Kb (βK q))
    then m q else 0 with hΓ
  have hord : ∀ α' β' : Kb, β' ^ S.n = (S.p.map (algebraMap Kb Kb)).eval α' →
      S.ordAt Kb w α' β' = Γ (α', β') := by
    intro α' β' hv
    rw [hwd' α' β' hv, hl, divL3_ofFn, hΓ]
    simp only [Finset.sum_apply, Pi.smul_apply, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Algebra.algebraMap_self, RingHom.id_apply]
    push_cast
    rfl
  have hIP : S.IsPrincipalS Kb Γ 1 := by
    refine ⟨w, hw0, fun α' β' hv ↦ by rw [hord α' β' hv]; positivity, fun Q hv ↦ ?_⟩
    rw [hord Q.1 Q.2 hv]; simp
  have hPK := S.principalMulN_of_isPrincipalS (K := Kb) hcop αK βK m hinjK hβ0 hβf Γ
    (fun Q _ ↦ rfl) 1 hIP
  rw [hn3, hpE, hdegK, ← hmap] at hPK
  refine Sup.principalMulN_descend φ (quadF F a2 a1 a0) (by norm_num) 2 _ _ m (fun q ↦ ?_) 1 ?_
  · refine ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hr0 q)
      (pow_ne_zero _ (zeta_ne hζF)))), ?_⟩
    have hz : ζF ^ (3 * j q) = 1 := by rw [pow_mul, zeta_cube hζF, one_pow]
    have := congrArg (fun q : ℚ ↦ (q : F)) (hon q)
    push_cast at this
    simp only [quadF, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [mul_pow, ← pow_mul, mul_comm (j q) 3, hz, mul_one, this]
  · have hα : (fun i ↦ φ ((t i : F))) = αK := by funext i; simp [hαK, φ]
    have hβ : (fun i ↦ φ ((r i : F) * ζF ^ j i)) = βK := by funext i; simp [hβK, hζK, φ]
    rw [hα, hβ]; exact hPK

end Main

end Ell3
