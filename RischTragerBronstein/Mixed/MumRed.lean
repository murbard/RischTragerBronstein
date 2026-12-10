import RischTragerBronstein.Mixed.TorsFast
import RischTragerBronstein.Algebraic.SupBranchR

/-!
# Principality under reduction, twists, and the Mumford test (a109)

* **`principal_reduce`**: a principal multiple over `ℚ_p` of a divisor with `p`-integral points
  (unit ordinates, `n` a unit) reduces to a principal multiple over the residue field: the
  function, divided by its coefficient of largest norm, has `ℤ_p` coefficients and a coefficient
  `1`; its branch jets over `ℤ_p` exist (`exists_branchN`), vanishing descends from `ℚ_p` to
  `ℤ_p` (`vanishAtN_of_map`) and goes down to the residue field (`VanishAtN.mapR`). (The library
  had the other direction, `principal_of_reduction_N`; the oracles over a computable field did
  not need this one: they test the multiple over the field itself, `prinTestK`.)
* `PrincipalMulN.twist` (`y ↦ c y` on `y² = f`: the points `(α, c β)` on `y² = c² f`),
  `PrincipalMulN.restrict` (drop points of multiplicity `0`), `PrincipalMulN.unscale`;
* **`principal_of_mum`**: the Mumford form of the principality test over a field: `U = ∏ (x −
  αᵢ)^{s mᵢ}`, `V(αᵢ) = βᵢ`, `U ∣ V² − f`, `U ∣ A + B V` with the pole bounds give `s Γ`
  principal (`W = A + B y`). No roots of anything beyond the points, no linear system: the
  proposal `(A, B)` comes from the extended Euclidean algorithm on `(U, V)` (untrusted).
-/

open Polynomial

namespace Sup.MR

section Reduce

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ιp" => algebraMap ℤ_[p] ℚ_[p]
local notation "ρp" => IsLocalRing.residue ℤ_[p]

/-- A bivariate polynomial over `ℚ_p` with integral coefficients is the image of one over
`ℤ_p`. -/
lemma exists_lift_bivar (W : ℚ_[p][X][X]) (h : ∀ j a, ‖(W.coeff j).coeff a‖ ≤ 1) :
    ∃ W' : ℤ_[p][X][X], W'.map (mapRingHom ιp) = W := by
  have hW : W ∈ (mapRingHom (mapRingHom ιp)).range := by
    rw [mem_map_range]
    intro j
    rw [mem_map_range]
    intro a
    exact ⟨⟨_, h j a⟩, rfl⟩
  obtain ⟨W', hW'⟩ := hW
  exact ⟨W', hW'⟩

/-- Divided by its coefficient of largest norm, a non-zero bivariate polynomial over `ℚ_p` has
integral coefficients and a coefficient `1`. -/
lemma exists_normalize (W : ℚ_[p][X][X]) (hW : W ≠ 0) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ j a, ‖((C (C c) * W).coeff j).coeff a‖ ≤ 1) ∧
      ∃ j a, ((C (C c) * W).coeff j).coeff a = 1 := by
  classical
  set s : Finset (Σ _ : ℕ, ℕ) := W.support.sigma fun j ↦ (W.coeff j).support with hs
  have hne : s.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, W.coeff j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hW (Polynomial.ext fun j ↦ by rw [h j, coeff_zero])
    obtain ⟨a, ha⟩ : ∃ a, (W.coeff j).coeff a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hj (Polynomial.ext fun a ↦ by rw [h a, coeff_zero])
    exact ⟨⟨j, a⟩, Finset.mem_sigma.mpr ⟨mem_support_iff.mpr hj, mem_support_iff.mpr ha⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (fun x ↦ ‖(W.coeff x.1).coeff x.2‖) hne
  have hx0 : (W.coeff x.1).coeff x.2 ≠ 0 := mem_support_iff.mp (Finset.mem_sigma.mp hx).2
  set c0 := (W.coeff x.1).coeff x.2 with hc0
  have hco : ∀ j a, ((C (C c0⁻¹) * W).coeff j).coeff a = c0⁻¹ * (W.coeff j).coeff a := by
    intro j a
    rw [coeff_C_mul, coeff_C_mul]
  refine ⟨c0⁻¹, inv_ne_zero hx0, fun j a ↦ ?_, x.1, x.2, by rw [hco, ← hc0, inv_mul_cancel₀ hx0]⟩
  rw [hco, norm_mul, norm_inv]
  by_cases h0 : (W.coeff j).coeff a = 0
  · rw [h0, norm_zero, mul_zero]
    exact zero_le_one
  · have hmem : (⟨j, a⟩ : Σ _ : ℕ, ℕ) ∈ s :=
      Finset.mem_sigma.mpr ⟨mem_support_iff.mpr (fun h ↦ h0 (by rw [h, coeff_zero])),
        mem_support_iff.mpr h0⟩
    have := hmax _ hmem
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact this

set_option maxHeartbeats 800000 in
/-- **A principal multiple over `ℚ_p` reduces to a principal multiple modulo `p`** (integral
points with unit ordinates, `n` a unit). -/
theorem principal_reduce (f : ℤ_[p][X]) {n : ℕ} (hn : 0 < n) (hnu : IsUnit (n : ℤ_[p]))
    {d r : ℕ} (α β : Fin r → ℤ_[p]) (mq : Fin r → ℕ) (hβu : ∀ q, IsUnit (β q))
    (hβf : ∀ q, β q ^ n = f.eval (α q)) {s : ℕ}
    (h : PrincipalMulN (f.map ιp) n d (fun q ↦ ιp (α q)) (fun q ↦ ιp (β q)) mq s) :
    PrincipalMulN (f.map ρp) n d (fun q ↦ ρp (α q)) (fun q ↦ ρp (β q)) mq s := by
  classical
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  obtain ⟨c, hc0, hcle, j₀, a₀, hc1⟩ := exists_normalize W hW0
  obtain ⟨W', hW'⟩ := exists_lift_bivar _ hcle
  have hιi : Function.Injective ιp := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hcoef : ∀ j a, ιp ((W'.coeff j).coeff a) = ((C (C c) * W).coeff j).coeff a := by
    intro j a
    rw [← hW', coeff_map, coe_mapRingHom, coeff_map]
  refine ⟨W'.map (mapRingHom ρp), ?_, ?_, fun q ↦ ?_⟩
  · intro h0
    have h1 : ((W'.map (mapRingHom ρp)).coeff j₀).coeff a₀ = 0 := by rw [h0]; simp
    have h2 : (W'.coeff j₀).coeff a₀ = 1 := hιi (by rw [hcoef, hc1, map_one])
    rw [coeff_map, coe_mapRingHom, coeff_map, h2, map_one] at h1
    exact one_ne_zero h1
  · intro j a hja
    apply hWs j a
    intro h0
    apply hja
    have h3 : (W'.coeff j).coeff a = 0 :=
      hιi (by rw [hcoef, coeff_C_mul, coeff_C_mul, h0, mul_zero, map_zero])
    rw [coeff_map, coe_mapRingHom, coeff_map, h3, map_zero]
  · have hv1 := (hWv q).C_mul c
    rw [← hW'] at hv1
    have hu : IsUnit ((n : ℤ_[p]) * β q ^ (n - 1)) := hnu.mul ((hβu q).pow _)
    have hV : ∃ V, IsBranchN f n (α q) (β q) (s * mq q) V := by
      rcases Nat.eq_zero_or_pos (s * mq q) with h0 | h0
      · refine ⟨C (β q), by rw [coeff_C_zero], ?_⟩
        rw [h0, pow_zero]
        exact one_dvd _
      · obtain ⟨V, hV⟩ := exists_branchN f hn hu (hβf q) (s * mq q - 1)
        exact ⟨V, by rwa [Nat.sub_add_cancel h0] at hV⟩
    obtain ⟨V, hV⟩ := hV
    have hu' : IsUnit ((n : ℚ_[p]) * ιp (β q) ^ (n - 1)) := by
      have := hu.map ιp
      rwa [map_mul, map_pow, map_natCast] at this
    have hv2 := vanishAtN_of_map ιp hιi hn hV hu' hv1
    exact hv2.mapR ρp

end Reduce

section Field

variable {F : Type*} [Field F]

/-- **The twist** `y ↦ c y`: `s Γ` principal on `y² = f` gives `s Γ'` principal on `y² = c² f`,
`Γ'` the points `(α, c β)`. -/
lemma PrincipalMulN.twist {f : F[X]} {d r s : ℕ} {α β : Fin r → F} {mq : Fin r → ℕ}
    (c : F) (hc : c ≠ 0) (h : PrincipalMulN f 2 d α β mq s) :
    PrincipalMulN (C (c ^ 2) * f) 2 d α (fun q ↦ c * β q) mq s := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  set Q : F[X][X] := C (C c⁻¹) * X with hQ
  have hCne : ∀ j : ℕ, (C c⁻¹ : F[X]) ^ j ≠ 0 := fun j ↦
    pow_ne_zero j (C_ne_zero.mpr (inv_ne_zero hc))
  have hco : ∀ j, (W.comp Q).coeff j = W.coeff j * C c⁻¹ ^ j := fun j ↦ by
    rw [hQ, comp_C_mul_X_coeff]
  have hco2 : ∀ j a, ((W.comp Q).coeff j).coeff a = (W.coeff j).coeff a * c⁻¹ ^ j := by
    intro j a
    rw [hco, ← C_pow, coeff_mul_C]
  refine ⟨W.comp Q, ?_, ?_, fun q ↦ ?_⟩
  · intro h0
    apply hW0
    ext1 j
    have := congrArg (fun P ↦ P.coeff j) h0
    simp only [hco, coeff_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · rw [h, coeff_zero]
    · exact absurd h (hCne j)
  · intro j a hja
    rw [hco2] at hja
    exact hWs j a (left_ne_zero_of_mul hja)
  · obtain ⟨V, ⟨hV0, hVd⟩, hjd⟩ := hWv q
    refine ⟨C c * V, ⟨?_, ?_⟩, ?_⟩
    · rw [coeff_C_mul, hV0]
    · have e : (C c * V) ^ 2 - (C (c ^ 2) * f).comp (X + C (α q)) =
          C (c ^ 2) * (V ^ 2 - f.comp (X + C (α q))) := by
        rw [mul_comp, C_comp, C_pow]; ring
      rw [e]
      exact dvd_mul_of_dvd_right hVd _
    · have e : jetN (W.comp Q) (α q) (C c * V) = jetN W (α q) V := by
        simp only [jetN, Polynomial.map_comp, eval_comp, hQ, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, eval_mul, eval_C, eval_X, coe_compRingHom, C_comp]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      rw [e]
      exact hjd

end Field

section Ring

variable {R : Type*} [CommRing R]

/-- **Points of multiplicity `0` can be dropped.** -/
lemma PrincipalMulN.restrict {f : R[X]} {n d r r' s : ℕ} {α β : Fin r → R} {mq : Fin r → ℕ}
    (e : Fin r' → Fin r) (he : Function.Injective e) (hz : ∀ q, (∀ q', e q' ≠ q) → mq q = 0)
    (h : PrincipalMulN f n d α β mq s) :
    PrincipalMulN f n d (fun q' ↦ α (e q')) (fun q' ↦ β (e q')) (fun q' ↦ mq (e q')) s := by
  classical
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  have hsum : ∑ q', mq (e q') = ∑ q, mq q := by
    rw [← Finset.sum_image (fun x _ y _ h ↦ he h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    apply hz q
    intro q' hq'
    exact hq (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hq'⟩)
  exact ⟨W, hW0, fun j a h ↦ by rw [hsum]; exact hWs j a h, fun q' ↦ hWv (e q')⟩

/-- **Common factors of the multiplicities.** -/
lemma PrincipalMulN.unscale {f : R[X]} {n d r s : ℕ} {α β : Fin r → R} {mu : Fin r → ℕ} (g : ℕ)
    (h : PrincipalMulN f n d α β (fun q ↦ g * mu q) s) : PrincipalMulN f n d α β mu (s * g) := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  refine ⟨W, hW0, fun j a h ↦ ?_, fun q ↦ ?_⟩
  · have := hWs j a h
    rw [← Finset.mul_sum, ← mul_assoc] at this
    exact this
  · have := hWv q
    rwa [← mul_assoc] at this

end Ring

section Mum

variable {k : Type*} [Field k]

/-- **Vanishing from a Mumford congruence**: `(x − a)^ℓ ∣ U`, `U ∣ V² − f`, `V(a) = b`,
`U ∣ A + B V`: `A + B y` vanishes to order `ℓ` at `(a, b)` (the branch is `V(a + s)`). -/
theorem vanish_of_mum (f : k[X]) (a b : k) (ℓ : ℕ) (U V A B : k[X]) (hU : (X - C a) ^ ℓ ∣ U)
    (hV : U ∣ V ^ 2 - f) (hVb : V.eval a = b) (hAB : U ∣ A + B * V) :
    VanishAtN f 2 (C A + C B * X) a b ℓ := by
  have hsh : ∀ P : k[X], (X - C a) ^ ℓ ∣ P → X ^ ℓ ∣ P.comp (X + C a) := by
    rintro P ⟨G, hG⟩
    refine ⟨G.comp (X + C a), ?_⟩
    rw [hG, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  refine ⟨V.comp (X + C a), ⟨?_, ?_⟩, ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hVb]
  · have := hsh _ (hU.trans hV)
    rwa [sub_comp, pow_comp] at this
  · have := hsh _ (hU.trans hAB)
    convert this using 1
    simp only [jetN, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      coe_compRingHom, eval_add, eval_mul, eval_C, eval_X, add_comp, mul_comp]

/-- **The Mumford form of the principality test.** -/
theorem principal_of_mum (f : k[X]) {r : ℕ} (α β : Fin r → k) (mq : Fin r → ℕ) (s d : ℕ)
    (V A B : k[X]) (hV : (∏ q, (X - C (α q)) ^ (s * mq q)) ∣ V ^ 2 - f)
    (hVb : ∀ q, V.eval (α q) = β q) (hAB : (∏ q, (X - C (α q)) ^ (s * mq q)) ∣ A + B * V)
    (h0 : A ≠ 0 ∨ B ≠ 0)
    (hA : ∀ a, A.coeff a ≠ 0 → 2 * a ≤ s * ∑ q, mq q)
    (hB : ∀ a, B.coeff a ≠ 0 → 2 * a + d ≤ s * ∑ q, mq q) :
    PrincipalMulN f 2 d α β mq s := by
  refine ⟨C A + C B * X, ?_, ?_, fun q ↦ ?_⟩
  rotate_left 2
  · exact vanish_of_mum f (α q) (β q) (s * mq q) (∏ q, (X - C (α q)) ^ (s * mq q)) V A B
      (Finset.dvd_prod_of_mem (fun q ↦ (X - C (α q)) ^ (s * mq q)) (Finset.mem_univ q)) hV
      (hVb q) hAB
  · intro hW
    have h0' := congrArg (fun P ↦ P.coeff 0) hW
    have h1' := congrArg (fun P ↦ P.coeff 1) hW
    simp at h0' h1'
    rcases h0 with h | h
    · exact h h0'
    · exact h h1'
  · intro j a hja
    rcases j with _ | _ | j
    · have hA' : A.coeff a ≠ 0 := by simpa [coeff_add, coeff_C_mul_X] using hja
      exact ⟨by norm_num, by simpa using hA a hA'⟩
    · have hB' : B.coeff a ≠ 0 := by simpa [coeff_add, coeff_C_mul_X, coeff_C] using hja
      exact ⟨by norm_num, by simpa using hB a hB'⟩
    · exfalso
      apply hja
      simp [coeff_add, coeff_C]

end Mum

end Sup.MR
