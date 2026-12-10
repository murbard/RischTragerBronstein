import RischTragerBronstein.Mixed.ConstPointAbel

/-!
# Abel's direction with the residues given (a118)

a104's `abel_componentL` computes the residues of the concrete integrand `hInt` (`res_integrand`).
Here the integrand is any `fI ∈ C⟮x⟯⟮y⟯` whose residue at the non-branch point over `(aᵢ, ζᵏ bᵢ)` is
a given `ρ i k ∈ F` and which has no residue at the other non-branch points; the rest of the proof
is a104's (`super_abel`, `principalMulN_of_isPrincipalS`, the descent). This serves integrands
read on a model of the curve (a118: the quintic model of a sextic at a root, with the images of
the points at infinity among the `aᵢ` and their residues of value `0` under `ℓ`).

* **`abel_componentR`**.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac Differential IntermediateField

namespace Sup

section AbelR

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]
variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
  [Differential C] [Differential L] [DifferentialAlgebra C L]

open EllQuad.QCoords Differential.SuperData

open Classical in
set_option maxHeartbeats 1600000 in
/-- **Abel's direction for one functional, the residues given.** -/
theorem abel_componentR (S : SuperData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (ψ : F →+* C) (f : CPoly F) {n : ℕ} (hSn : S.n = n) (hSp : S.p = (toPoly f).map ψ)
    (hdeg : (toPoly f).natDegree = f.length - 1) (hcop : Nat.Coprime n (f.length - 1)) {m : ℕ}
    {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (a b : Fin m → F) (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0)
    (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i)) (fI : C⟮S.x⟯⟮S.y⟯)
    {ιI : Type*} (s : Finset ιI) (c : ιI → C) (u : ιI → L)
    (hu : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : (fI : L) = v′ + ∑ i ∈ s, algebraMap C L (c i) * ((u i)′ / u i))
    (ρ : Fin m → ℕ → F)
    (hres : ∀ (α β : AlgebraicClosure C) (hβ : β ≠ 0)
      (hβp : β ^ S.n = (S.p.map (algebraMap C (AlgebraicClosure C))).eval α),
      LaurentSeries.res (S.embXY α β hβ hβp fI) = ∑ q : Fin (m * n),
        if (α, β) = (algebraMap C (AlgebraicClosure C) (ψ (ptA n a q)),
          algebraMap C (AlgebraicClosure C) (ψ (ptB n ζ b q)))
        then algebraMap C (AlgebraicClosure C) (ψ (ρ (fibI q) (fibK q))) else 0)
    (ℓ : F →ₗ[ℚ] ℚ) (zv : Fin m → ℕ → ℤ)
    (hz : ∀ i k, k < n → ℓ (ρ i k) = zv i k) :
    ∃ N, 1 ≤ N ∧ PrincipalMulN (toPoly f) n (f.length - 1) (ptA n a) (ptB n ζ b)
      (mqZ n zv) N := by
  classical
  set K := AlgebraicClosure C
  set ψ' : F →+* K := (algebraMap C K).comp ψ with hψ'
  have hψi : Function.Injective ψ' := ψ'.injective
  have hn : 0 < n := hSn ▸ S.hn
  have hζ' : IsPrimitiveRoot (ψ' ζ) n := hζ.map_of_injective hψi
  set P : Fin (m * n) → K × K := fun q ↦ (ψ' (ptA n a q), ψ' (ptB n ζ b q)) with hP_def
  have hPinj : Function.Injective P := by
    intro q q' h
    simp only [hP_def, Prod.mk.injEq] at h
    exact pt_injective hζ a b ha hb (Prod.ext (hψi h.1) (hψi h.2))
  have hpK : S.p.map (algebraMap C K) = (toPoly f).map ψ' := by
    rw [hSp, Polynomial.map_map]
  have hval : ∀ q, (P q).2 ^ S.n = (S.p.map (algebraMap C K)).eval (P q).1 := by
    intro q
    rw [hpK, eval_map, eval₂_hom, hSn, ← map_pow, pt_valid _ hζ a b hbf q]
  have hP0 : ∀ q, (P q).2 ≠ 0 := fun q ↦
    (map_ne_zero_iff _ hψi).mpr (pt_ne_zero hn hζ b hb q)
  set Pts := Finset.univ.image P with hPts_def
  have hPts : ∀ Q ∈ Pts, Q.2 ≠ 0 ∧ Q.2 ^ S.n = (S.p.map (algebraMap C K)).eval Q.1 := by
    intro Q hQ
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨hP0 q, hval q⟩
  set r : K × K → K := fun Q ↦ ∑ q, if Q = P q then ψ' (ρ (fibI q) (fibK q)) else 0
    with hr_def
  have hres' : ∀ (α β : K) (hβ : β ≠ 0) (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α),
      LaurentSeries.res (S.embXY α β hβ hβp fI) =
        if (α, β) ∈ Pts then r (α, β) else 0 := by
    intro α β hβ hβp
    rw [hres α β hβ hβp]
    split_ifs with hmem
    · rfl
    · refine Finset.sum_eq_zero fun q _ ↦ if_neg fun h ↦ hmem ?_
      have h' : (α, β) = P q := h
      rw [h']; exact Finset.mem_image_of_mem P (Finset.mem_univ q)
  obtain ⟨Λ, hΛ⟩ := Jac.exists_extend_functional ψ' ℓ
  set D : ℕ := 1 with hD_def
  have hD : D ≠ 0 := one_ne_zero
  set zq : Fin (m * n) → ℤ := fun q ↦ zv (fibI q) (fibK q) with hzq
  set z : K × K → ℤ := fun Q ↦ ∑ q, if Q = P q then zq q else 0 with hz_def
  have hΛz : ∀ Q ∈ Pts, Λ (r Q) = z Q / D := by
    intro Q hQ
    obtain ⟨q0, -, rfl⟩ := Finset.mem_image.mp hQ
    simp only [hr_def, hz_def]
    rw [Finset.sum_eq_single q0 (fun q _ hq ↦ if_neg fun h ↦ hq (hPinj h).symm)
      (fun h ↦ absurd (Finset.mem_univ q0) h), if_pos rfl]
    rw [Finset.sum_eq_single q0 (fun q _ hq ↦ if_neg fun h ↦ hq (hPinj h).symm)
      (fun h ↦ absurd (Finset.mem_univ q0) h), if_pos rfl]
    rw [hΛ, hz _ _ (fibK q0).2, hD_def, Nat.cast_one, div_one]
  obtain ⟨M, hM1, hprin⟩ := S.super_abel hC hx s c u hu hu0 v _ hv fI.2 heq Pts hPts r hres' Λ z D
    hD hΛz
  -- in `ψ`-form over the algebraic closure
  have hcopB : Nat.Coprime (S.base K).n (S.base K).p.natDegree := by
    rw [base_n, base_p, hpK, natDegree_map_eq_of_injective hψi, hdeg, hSn]; exact hcop
  have hkey := (S.base K).principalMulN_of_isPrincipalS (K := K) hcopB (fun q ↦ (P q).1)
    (fun q ↦ (P q).2) (fun q ↦ M * mqZ n zv q) hPinj hP0
    (fun q ↦ by rw [base_n, base_p, hval q]) _ ?_ S.n hprin
  swap
  · intro Q hQv
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Prod.mk.eta]
    by_cases hQ2 : Q.2 = 0
    · rw [if_pos hQ2]
      refine (Finset.sum_eq_zero fun q _ ↦ if_neg fun h ↦ hP0 q ?_).symm
      rw [← h]; exact hQ2
    rw [if_neg hQ2]
    have hfib : ∀ i, Q.1 = ψ' (a i) → Q ∈ Pts := by
      intro i hi
      have hβn : Q.2 ^ n = ψ' (b i) ^ n := by
        rw [base_n, base_p, Polynomial.map_map, Algebra.algebraMap_self, RingHom.id_comp] at hQv
        calc Q.2 ^ n = Q.2 ^ S.n := by rw [hSn]
          _ = ((toPoly f).map ψ').eval Q.1 := by rw [hQv, hpK]
          _ = ψ' (b i) ^ n := by rw [hi, eval_map, eval₂_hom, ← hbf, map_pow]
      obtain ⟨k, hk, hke⟩ := exists_fibre hn hζ' _ _ ((map_ne_zero_iff _ hψi).mpr (hb i)) hβn
      refine Finset.mem_image.mpr ⟨finProdFinEquiv (i, ⟨k, hk⟩), Finset.mem_univ _, ?_⟩
      simp only [hP_def, ptA, ptB, fibI_equiv, fibK_equiv]
      refine Prod.ext hi.symm ?_
      rw [hke]; simp
    have hg := gammaAbel P hPinj (fun i ↦ ψ' (a i)) (fun q ↦ rfl) (fun i i' h ↦ ha (hψi h)) zq M Q
      hfib
    refine hg.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    split_ifs
    · rw [negZ_cast]; rfl
    · rfl
  -- descend to `F`
  have hkey' : PrincipalMulN ((toPoly f).map ψ') n (f.length - 1) (fun q ↦ ψ' (ptA n a q))
      (fun q ↦ ψ' (ptB n ζ b q)) (fun q ↦ M * mqZ n zv q) n := by
    have e1 : (S.base K).p = (toPoly f).map ψ' := by rw [base_p, hpK]
    have e2 : (S.base K).p.natDegree = f.length - 1 := by
      rw [e1, natDegree_map_eq_of_injective hψi, hdeg]
    rw [e2, e1, base_n, hSn] at hkey
    exact hkey
  have hΓF : ∀ q, (n : F) * ptB n ζ b q ^ (n - 1) ≠ 0 ∧ ptB n ζ b q ^ n = (toPoly f).eval (ptA n a q) :=
    fun q ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (pt_ne_zero hn hζ b hb q)),
      pt_valid _ hζ a b hbf q⟩
  obtain ⟨W, hW0, hWs, hWv⟩ := principalMulN_descend ψ' (toPoly f) hn (f.length - 1) (ptA n a)
    (ptB n ζ b) (fun q ↦ M * mqZ n zv q) hΓF n hkey'
  refine ⟨n * M, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn.ne' (by omega)), W, hW0, ?_, ?_⟩
  · intro i a' h
    have := hWs i a' h
    rw [← Finset.mul_sum, ← mul_assoc] at this
    exact this
  · intro q
    have := hWv q
    rwa [← mul_assoc] at this

end AbelR

end Sup
