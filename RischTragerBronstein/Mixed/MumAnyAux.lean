import RischTragerBronstein.Mixed.ConstMumAux
import RischTragerBronstein.Mixed.MumChainSound

/-!
# No principal multiple of the divisor of the functional, either certificate (a111)

a109's `mum_nonprinc` with `MO.mumAny` (a109's certificate or a Cantor chain) in place of
`MO.mumCheck`: **`mum_nonprincA`**.
-/

open Polynomial CPoly

namespace Sup

section NonPrinc

variable {F : Type*} [Field F] [CharZero F]

/-- **No principal multiple of the divisor of the functional**, from either certificate on the twist
(a109's `mum_nonprinc` with `mumAny`). -/
theorem mum_nonprincA (f : CPoly ℚ) (q0 : ℚ) (cs : List MO.MComp) (mc : MO.MCert)
    (hmc : MO.mumAny (smul q0⁻¹ f) cs mc = true) {m : ℕ} (a : Fin m → F)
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
  exact MO.mumAny_sound (smul q0⁻¹ f) cs mc hmc a κ hκ ha hu' hcard (N * 2)
    (by omega) h4

end NonPrinc

end Sup
