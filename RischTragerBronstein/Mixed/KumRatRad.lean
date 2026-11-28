import RischTragerBronstein.Mixed.KumCert

/-!
# A radical of a rational function

`y` with `yⁿ D(x) = N(x)` is not on a curve `yⁿ = p(x)`, but `v = y D(x)` is:
`vⁿ = N D^{n-1}`. When that radicand is squarefree of positive degree (`n = 2` with `N`, `D`
coprime and squarefree, or `D` constant), a certificate for the expression `e(x, v/D)` on
`vⁿ = N D^{n-1}` decides `e(x, y)`.

`ratRad_spec` is stated for a differential field generated over its constants by `x`, `y`
(`evRaw x y e` is the value of `e`): the realization of the curve is built from `x`, `v`
(`exists_mtower_of_raw`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

universe u

/-- The expression `e(x, y)` written with `v = y D`: `y ↦ v/D(x)`. -/
def ratRadTree (D : CPoly ℚ) (e : EE) : EE :=
  subst2 EE.x (EE.mul EE.y (EE.inv (polyE D))) e

/-- The checks: `n ≥ 1`, `D ≠ 0`, the new radicand `p'` is `N D^{n-1}`, squarefree of positive
degree. -/
def ratRadOK (n : ℕ) (N D p' : CPoly ℚ) : Bool :=
  decide (0 < n) && !isZero D && squarefreeCheck p' && decide (1 < (trim p').length) &&
    isZero (CPoly.sub p' (CPoly.mul N ((List.range (n - 1)).foldl
      (fun acc _ ↦ CPoly.mul acc D) [1])))

/-- The run of a certificate for a radical of `N/D`. -/
def ratRadRun (c : KumCert) (n : ℕ) (N D p' : CPoly ℚ) (e : EE) : Option Bool :=
  if ratRadOK n N D p' then c.run n p' (ratRadTree D e) else none

lemma toPoly_foldl_mul (D : CPoly ℚ) : ∀ (k : ℕ) (acc : CPoly ℚ),
    toPoly ((List.range k).foldl (fun acc _ ↦ CPoly.mul acc D) acc) = toPoly acc * toPoly D ^ k
  | 0, acc => by simp
  | k + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toPoly_mul,
      toPoly_foldl_mul D k acc, pow_succ, mul_assoc]

/-- **A certificate on `vⁿ = N D^{n-1}` decides the expression in `x` and `y = ⁿ√(N/D)`.** -/
theorem ratRad_spec (c : KumCert) (n : ℕ) (N D p' : CPoly ℚ) (e : EE) (ans : Bool)
    (h : ratRadRun c n N D p' e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1)
    (hy : y ^ n * aeval x ((toPoly D).map (algebraMap ℚ Kc)) =
      aeval x ((toPoly N).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold ratRadRun at h
  split_ifs at h with hok
  simp only [ratRadOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hn, hDz⟩, hsqc⟩, hlen⟩, hp'⟩ := hok
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hsq : Squarefree (toPoly p') := squarefreeCheck_sound hsqc
  have htr' : trim p' ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p').natDegree := by
    have hL := length_trim htr'
    omega
  have hp'e : toPoly p' = toPoly N * toPoly D ^ (n - 1) := by
    have h0 := (isZero_iff _).mp hp'
    rw [toPoly_sub, toPoly_mul, toPoly_foldl_mul, sub_eq_zero] at h0
    rw [h0]
    simp [CPoly.toPoly]
  have htrx : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set Dx := aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hDx
  have hDx0 : Dx ≠ 0 := fun h0 ↦ htrx ⟨_,
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD, h0⟩
  set v := y * Dx with hv
  have hvn : v ^ n = aeval x ((toPoly p').map (algebraMap ℚ Kc)) := by
    rw [hp'e, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, ← hDx, ← hy, hv, mul_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hDmem : Dx ∈ Kc⟮x⟯ := by
    rw [hDx]
    exact IntermediateField.algebra_adjoin_le_adjoin Kc {x}
      (Polynomial.aeval_mem_adjoin_singleton Kc x)
  have hgen' : ∀ z : E, z ∈ Kc⟮x⟯⟮v⟯ := by
    have hle : Kc⟮x⟯⟮y⟯ ≤ Kc⟮x⟯⟮v⟯ := by
      rw [adjoin_simple_le_iff]
      have hyv : y = v * Dx⁻¹ := by rw [hv, mul_assoc, mul_inv_cancel₀ hDx0, mul_one]
      rw [hyv]
      exact mul_mem (mem_adjoin_simple_self _ v)
        (inv_mem ((Kc⟮x⟯⟮v⟯).algebraMap_mem ⟨Dx, hDmem⟩))
    exact fun z ↦ hle (hgen z)
  obtain ⟨T, hTn, hTx, hTy, hTg⟩ := exists_mtower_of_raw hC hconst x v hx n hn p' hsq hdeg hvn
    hgen' (ksOf (kumC n p') (ratRadTree D e))
  have key := c.sound n p' (ratRadTree D e) ans h T hTn hTg
  have hval : evE (kumC n p') T (ratRadTree D e).nodesOf (ratRadTree D e) = evRaw x y e := by
    have h1 := evE_subst2 T (ratRadTree D e).nodesOf EE.x (EE.mul EE.y (EE.inv (polyE D))) e
    have h2 : ratRadTree D e = subst2 EE.x (EE.mul EE.y (EE.inv (polyE D))) e := rfl
    rw [← h2] at h1
    rw [h1]
    simp only [evE, evE_polyE, hTx, hTy]
    congr 1
    rw [aeval_map_algebraMap] at hDx
    rw [← hDx, hv, mul_assoc, mul_inv_cancel₀ hDx0, mul_one]
  rwa [hval] at key

end Curves.MT.Front
