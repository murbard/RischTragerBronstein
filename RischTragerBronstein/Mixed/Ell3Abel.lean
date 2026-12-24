import RischTragerBronstein.Mixed.Ell3PM

/-!
# Abel's theorem on `y³ = a₂x² + a₁x + a₀` for points with any coordinates

`Ell3PM.pm3_sound` reads a principal divisor `∑ mᵢ (tᵢ, rᵢ ζ^{jᵢ}) − (∑ mᵢ) ∞` whose points have
rational abscissae and ordinates in `ℚ · ζʲ`. Its first half does not use that:

* **`abel3_points`**: rational coefficients `a₂ ≠ 0, a₁, a₀` with `B ≠ 0`, distinct points
  `(αᵢ, βᵢ)` of the curve over a field `F` with `βᵢ ≠ 0`. If the divisor
  `∑ mᵢ (αᵢ, βᵢ) − (∑ mᵢ) ∞` is principal (`PrincipalMulN` over `F`), then
  `∑ mᵢ ψᵢ = 0` in `W_B(F̄)`, `ψᵢ = (a₂ βᵢ, a₂² αᵢ + a₂a₁/2)`.

With `Ell3Twist.twist_indep` this is what the independence certificate of a pole with an
irrational ordinate needs from the curve; see that file for what is left.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Differential Differential.SuperData

namespace Ell3

open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

local notation "Kb" => AlgebraicClosure F

/-- The base change data (`Ell3PM`'s private `setup`). -/
lemma setupA (a2 a1 a0 : ℚ) (ha2 : a2 ≠ 0) (hB : SuperData.B3 a2 a1 a0 ≠ 0) :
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

set_option maxHeartbeats 1600000 in
-- the proof of `pm3_sound` up to Abel's theorem, on the base change to `F̄`
/-- **A principal divisor gives a vanishing sum on `W_B(F̄)`**, for points with any
coordinates in `F`. -/
theorem abel3_points (a2 a1 a0 : ℚ) (ha2 : a2 ≠ 0) (hB : SuperData.B3 a2 a1 a0 ≠ 0) {R : ℕ}
    (α β : Fin R → F) (hβ0 : ∀ i, β i ≠ 0)
    (hon : ∀ i, β i ^ 3 = (a2 : F) * α i ^ 2 + (a1 : F) * α i + (a0 : F))
    (hinj : Function.Injective fun i ↦ (α i, β i)) (m : Fin R → ℕ)
    (h : Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 α β m 1) :
    ∃ ψ : Fin R → (WS (algebraMap ℚ Kb (SuperData.B3 a2 a1 a0))).Point,
      (∀ i, ∃ hns, ψ i = Point.some ((a2 : Kb) * algebraMap F Kb (β i))
        ((a2 : Kb) ^ 2 * algebraMap F Kb (α i) + SuperData.hC3 (a2 : Kb) (a1 : Kb)) hns) ∧
      ∑ i, (m i : ℤ) • ψ i = 0 := by
  set φ := algebraMap F Kb with hφ
  obtain ⟨hmap, hsqK, hpK, hdegK⟩ := setupA (F := F) a2 a1 a0 ha2 hB
  set fK := Polynomial.C (a2 : Kb) * X ^ 2 + Polynomial.C (a1 : Kb) * X + Polynomial.C (a0 : Kb)
    with hfK
  have hPK := h.map φ
  rw [hmap] at hPK
  set S := stdSuper Kb fK 3 (by norm_num) hsqK hpK (by norm_num) with hS
  have hn3 : S.n = 3 := rfl
  have hpE : S.p = fK := rfl
  set αK : Fin R → Kb := fun i ↦ φ (α i) with hαK
  set βK : Fin R → Kb := fun i ↦ φ (β i) with hβK
  obtain ⟨W, hW0, hWs, hWv⟩ := hPK
  have hinjK : Function.Injective fun i ↦ (αK i, βK i) := by
    intro i i' e
    apply hinj
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨φ.injective e.1, φ.injective e.2⟩
  have hβ0K : ∀ i, βK i ≠ 0 := fun i ↦ (map_ne_zero_iff _ φ.injective).mpr (hβ0 i)
  have hβ3 : ∀ i, βK i ^ 3 = (a2 : Kb) * αK i ^ 2 + (a1 : Kb) * αK i + (a0 : Kb) := fun i ↦ by
    have e := congrArg φ (hon i)
    simp only [map_add, map_mul, map_pow, map_ratCast] at e
    exact e
  have hβf : ∀ i, βK i ^ S.n = S.p.eval (αK i) := fun i ↦ by
    rw [hn3, hpE]
    simp only [hfK, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact hβ3 i
  have hcop : Nat.Coprime S.n S.p.natDegree := by rw [hn3, hpE, hdegK]; norm_num
  obtain ⟨hw0, -, hwo, hwoff, -⟩ := S.divisor_of_vanish (K := Kb) hcop αK βK m hinjK hβ0K hβf W hW0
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
    rw [← hβ3 i, sub_self, mul_zero] at this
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
  have hW : SuperData.W3 (a2 : Kb) (a1 : Kb) (a0 : Kb) = WS (algebraMap ℚ Kb (SuperData.B3 a2 a1 a0)) := by
    simp only [SuperData.W3, SuperData.WA, WS, hBK]
  have hcast := congrArg (FFHeight.castHom hW) hsum
  rw [map_sum, map_zero] at hcast
  simp only [map_zsmul] at hcast
  exact ⟨fun i ↦ FFHeight.castHom hW (ψ i), fun i ↦ ⟨_, FFHeight.castHom_some hW (hψeq i)⟩, hcast⟩

end Ell3
