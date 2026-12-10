import RischTragerBronstein.Mixed.MumSound
import RischTragerBronstein.Mixed.ConstTrace

/-!
# Residues in `γ ℚ(α)`: the divisor is a sum of Mumford pairs over `ℚ` (a109): auxiliary facts

* **`comp_partition`**: poles `a₁, …, a_m` (all the roots of `S`) and pairwise coprime factors
  `U₀, …, U_{n−1}` with `∏ Uₖ = κ S`: each pole is a root of exactly one `Uₖ`, and `Uₖ` has exactly
  `deg Uₖ` of them (a counting argument: `∑ #{i : κ i = k} = m = ∑ deg Uₖ`, each term bounded).
* **`mum_nonprinc`**: the divisor `∑ᵢ 2 eₖ₍ᵢ₎ (aᵢ, γ wₖ₍ᵢ₎(aᵢ))` (the `mqZ` of the values `±eₖ` of
  the functional on the residues) has no principal multiple on `y² = f` when `mumCheck` passed on
  the twist `y² = f/q₀`, `γ² = q₀` (`MR.PrincipalMulN.restrict`, `unscale`, `twist`,
  `MO.mumCheck_sound`).
-/

open Polynomial CPoly

namespace Sup

/-- The component `k` over `ℚ`. -/
def mcompQ (cs : List MO.MComp) (k : ℕ) : CPoly ℚ := (MO.compU cs k).map fun a : ℤ ↦ (a : ℚ)

section Partition

variable {F : Type*} [Field F] [CharZero F]

/-- **The partition of the poles among pairwise coprime factors.** -/
theorem comp_partition {m n : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ0 : F)
    (S : ℚ[X]) (hS0 : S ≠ 0)
    (hSa : S.map (algebraMap ℚ F) = Polynomial.C κ0 * ∏ i, (X - Polynomial.C (a i)))
    (U : ℕ → ℚ[X]) (κF : ℚ) (hκF : κF ≠ 0)
    (hprod : ∏ k ∈ Finset.range n, U k = Polynomial.C κF * S)
    (hdisj : ∀ j k, j < n → k < n → j ≠ k → ∀ z : F, aeval z (U j) = 0 → aeval z (U k) ≠ 0) :
    ∃ κ : Fin m → ℕ, (∀ i, κ i < n) ∧ (∀ i, aeval (a i) (U (κ i)) = 0) ∧
      ∀ k < n, (Finset.univ.filter fun i ↦ κ i = k).card = (U k).natDegree := by
  classical
  have hκ00 : κ0 ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_mul, Polynomial.map_eq_zero_iff (algebraMap ℚ F).injective] at hSa
    exact hS0 hSa
  have hroot : ∀ i, aeval (a i) S = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, hSa, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hprod0 : ∏ k ∈ Finset.range n, U k ≠ 0 := by
    rw [hprod]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hκF) hS0
  have hU0 : ∀ k < n, U k ≠ 0 := fun k hk h0 ↦
    hprod0 (Finset.prod_eq_zero (Finset.mem_range.mpr hk) h0)
  have hex : ∀ i, ∃ k, k < n ∧ aeval (a i) (U k) = 0 := by
    intro i
    have h1 : aeval (a i) (∏ k ∈ Finset.range n, U k) = 0 := by
      rw [hprod, map_mul, hroot, mul_zero]
    rw [map_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨k, hk, hk0⟩ := h1
    exact ⟨k, Finset.mem_range.mp hk, hk0⟩
  set κ : Fin m → ℕ := fun i ↦ Nat.find (hex i) with hκ
  have hκs : ∀ i, κ i < n ∧ aeval (a i) (U (κ i)) = 0 := fun i ↦ Nat.find_spec (hex i)
  have huniq : ∀ i k, k < n → aeval (a i) (U k) = 0 → κ i = k := by
    intro i k hk h0
    by_contra hne
    exact hdisj (κ i) k (hκs i).1 hk hne (a i) (hκs i).2 h0
  -- the counts
  have hfil : ∀ k < n, (Finset.univ.filter fun i ↦ κ i = k) =
      Finset.univ.filter fun i ↦ aeval (a i) (U k) = 0 := by
    intro k hk
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact (hκs i).2
    · exact huniq i k hk
  have hle : ∀ k ∈ Finset.range n, (Finset.univ.filter fun i ↦ κ i = k).card ≤
      (U k).natDegree := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hfil k hk', ← Finset.card_image_of_injective _ ha]
    have hmap0 : (U k).map (algebraMap ℚ F) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ F).injective).mpr (hU0 k hk')
    calc _ ≤ ((U k).map (algebraMap ℚ F)).roots.toFinset.card := by
          refine Finset.card_le_card fun z hz ↦ ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, mem_roots hmap0, IsRoot.def, eval_map, ← aeval_def]
          exact (Finset.mem_filter.mp hi).2
      _ ≤ ((U k).map (algebraMap ℚ F)).roots.card := Multiset.toFinset_card_le _
      _ ≤ ((U k).map (algebraMap ℚ F)).natDegree := card_roots' _
      _ = (U k).natDegree := natDegree_map _
  have hsum1 : ∑ k ∈ Finset.range n, (Finset.univ.filter fun i ↦ κ i = k).card = m := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_range.mpr (hκs i).1)]
    simp
  have hsum2 : ∑ k ∈ Finset.range n, (U k).natDegree = m := by
    rw [← natDegree_prod _ _ fun k hk ↦ hU0 k (Finset.mem_range.mp hk), hprod,
      natDegree_C_mul hκF, ← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκ00,
      natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    simp
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsum1, hsum2])
  exact ⟨κ, fun i ↦ (hκs i).1, fun i ↦ (hκs i).2, fun k hk ↦ heq k (Finset.mem_range.mpr hk)⟩

end Partition

section NonPrinc

variable {F : Type*} [Field F] [CharZero F]

/-- **No principal multiple of the divisor of the functional**, from `mumCheck` on the twist. -/
theorem mum_nonprinc (f : CPoly ℚ) (q0 : ℚ) (cs : List MO.MComp) (Pp Pq : MO.MPrime)
    (Vt : List ℕ) (hmc : MO.mumCheck (smul q0⁻¹ f) cs Pp Pq Vt = true) {m : ℕ} (a : Fin m → F)
    (ha : Function.Injective a) (κ : Fin m → ℕ) (hκ : ∀ i, κ i < cs.length)
    (hu : ∀ i, aeval (a i) (toPoly (mcompQ cs (κ i))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun i ↦ κ i = k).card = (MO.compU cs k).length - 1)
    (γ : F) (hγ : γ * γ = (q0 : F)) (hγ0 : γ ≠ 0) (zz : Fin m → ℕ → ℤ)
    (hzz : ∀ i, zz i 0 = (MO.compM cs (κ i) : ℤ) ∧ zz i 1 = -(MO.compM cs (κ i) : ℤ))
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ PrincipalMulN ((toPoly f).map (algebraMap ℚ F)) 2 (f.length - 1) (ptA 2 a)
      (ptB 2 (-1) fun i ↦ γ * aeval (a i) (toPoly (MO.compW cs (κ i)))) (mqZ 2 zz) N := by
  classical
  intro hP
  set w : Fin m → F := fun i ↦ aeval (a i) (toPoly (MO.compW cs (κ i))) with hw
  set emb : Fin m → Fin (m * 2) := fun i ↦ finProdFinEquiv (i, (0 : Fin 2)) with hemb
  have hemb_inj : Function.Injective emb := fun i j h ↦ by
    have := finProdFinEquiv.injective h
    simpa using this
  have hneg : ∀ i, negZ 2 zz i = MO.compM cs (κ i) := by
    intro i
    simp only [negZ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, (hzz i).1, (hzz i).2, neg_neg]
    simp
  have hmq0 : ∀ i, mqZ 2 zz (emb i) = 2 * MO.compM cs (κ i) := by
    intro i
    simp only [mqZ, hemb, fibI, fibK, Equiv.symm_apply_apply, hneg, Fin.val_zero, (hzz i).1]
    omega
  have hmq1 : ∀ q, (∀ q', emb q' ≠ q) → mqZ 2 zz q = 0 := by
    intro q hq
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
    have hk : k = 1 := by
      fin_cases k
      · exact absurd rfl (hq i)
      · rfl
    subst hk
    simp only [mqZ, fibI, fibK, Equiv.symm_apply_apply, hneg, Fin.val_one, (hzz i).2]
    omega
  have h1 := MR.PrincipalMulN.restrict emb hemb_inj hmq1 hP
  have h2 : PrincipalMulN ((toPoly f).map (algebraMap ℚ F)) 2 (f.length - 1) a
      (fun i ↦ γ * w i) (fun i ↦ 2 * MO.compM cs (κ i)) N := by
    have ea : (fun q' ↦ ptA 2 a (emb q')) = a := funext fun i ↦ by
      simp [ptA, hemb, fibI]
    have eb : (fun q' ↦ ptB 2 (-1) (fun i ↦ γ * w i) (emb q')) = fun i ↦ γ * w i :=
      funext fun i ↦ by simp [ptB, hemb, fibI, fibK]
    have em : (fun q' ↦ mqZ 2 zz (emb q')) = fun i ↦ 2 * MO.compM cs (κ i) :=
      funext hmq0
    rw [ea, eb, em] at h1
    exact h1
  have h3 := MR.PrincipalMulN.unscale 2 h2
  have h4 := MR.PrincipalMulN.twist γ⁻¹ (inv_ne_zero hγ0) h3
  have hcurve : Polynomial.C (γ⁻¹ ^ 2) * (toPoly f).map (algebraMap ℚ F) =
      (toPoly (smul q0⁻¹ f)).map (algebraMap ℚ F) := by
    rw [toPoly_smul, Polynomial.map_mul, Polynomial.map_C, inv_pow, sq, hγ]
    simp
  have hpt : (fun i ↦ γ⁻¹ * (γ * w i)) = w := funext fun i ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hγ0, one_mul]
  have hlen : (smul q0⁻¹ f).length = f.length := by simp [smul]
  rw [hcurve, hpt, ← hlen] at h4
  have hu' : ∀ i, aeval (a i) (toPoly (MO.compU cs (κ i))) = 0 := fun i ↦ by
    rw [← MO.aeval_castQ]; exact hu i
  exact MO.mumCheck_sound (smul q0⁻¹ f) cs Pp Pq Vt hmc a κ hκ ha hu' hcard (N * 2)
    (by omega) h4

end NonPrinc

end Sup
