import RischTragerBronstein.Mixed.ConstPointDef

/-!
# Abel's direction for one functional (a104)

`abel_component` (`Algebraic/SupLogAbelPart.lean`) with the coordinate functional `coord j` of a
`QCoords` basis replaced by **any** `ℚ`-linear functional `ℓ` on `F` taking integer values `zᵢₖ`
on the residues: the divisor `∑ zᵢₖ Pᵢₖ` (shifted to be effective, `mqZ`) has a principal
multiple. The proof is the one of `abel_component` (`super_abel` with the extension of `ℓ`,
`gammaAbel`, descent). Then `superLogP_sound`: the proof of `superLogN_sound` with it — if
that divisor has no principal multiple, the integrand is not elementary.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac Differential IntermediateField

namespace Sup

section AbelL

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]
variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
  [Differential C] [Differential L] [DifferentialAlgebra C L]

open EllQuad.QCoords Differential.SuperData

/-- `∑_{z < 0} |z|` on the fibre `i`. -/
def negZ {m : ℕ} (n : ℕ) (z : Fin m → ℕ → ℤ) (i : Fin m) : ℕ := ∑ k : Fin n, (-(z i k)).toNat

/-- The multiplicities of the divisor `∑ zᵢₖ Pᵢₖ`, made effective on each fibre. -/
def mqZ {m : ℕ} (n : ℕ) (z : Fin m → ℕ → ℤ) (q : Fin (m * n)) : ℕ :=
  (z (fibI q) (fibK q) + negZ n z (fibI q)).toNat

lemma negZ_cast {m : ℕ} (n : ℕ) (z : Fin m → ℕ → ℤ) (q : Fin (m * n)) :
    ∑ q' ∈ Finset.univ.filter (fun q' : Fin (m * n) ↦ fibI q' = fibI q),
      ((-(z (fibI q') (fibK q'))).toNat : ℤ) = (negZ n z (fibI q) : ℤ) := by
  rw [sum_fibre, negZ, Nat.cast_sum]
  simp

set_option maxHeartbeats 1600000 in
/-- **Abel's direction for one functional**: if the concrete integrand is a Liouville form, the
divisor of the values of `ℓ` on the residues has a principal multiple. -/
theorem abel_componentL (S : SuperData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (ψ : F →+* C) (f : CPoly F) {n : ℕ} (hSn : S.n = n) (hSp : S.p = (toPoly f).map ψ)
    (hdeg : (toPoly f).natDegree = f.length - 1) (hcop : Nat.Coprime n (f.length - 1)) {m : ℕ}
    {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (a b : Fin m → F) (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0)
    (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i)) (B B₁ : BPoly F) (G : Fin m → BPoly F)
    (hGn : ∀ i, (G i).length ≤ n) {ιI : Type*} (s : Finset ιI) (c : ιI → C) (u : ιI → L)
    (hu : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : ((S.hInt (mapB ψ B) (mapB ψ B₁) (fun i ↦ ψ (a i)) fun i ↦ mapB ψ (G i) :
      C⟮S.x⟯⟮S.y⟯) : L) = v′ + ∑ i ∈ s, algebraMap C L (c i) * ((u i)′ / u i))
    (ℓ : F →ₗ[ℚ] ℚ) (zv : Fin m → ℕ → ℤ)
    (hz : ∀ i k, k < n → ℓ (resK ζ a b G i k) = zv i k) :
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
  set r : K × K → K := fun Q ↦ ∑ q, if Q = P q then ψ' (resK ζ a b G (fibI q) (fibK q)) else 0
    with hr_def
  set hT := S.hInt (mapB ψ B) (mapB ψ B₁) (fun i ↦ ψ (a i)) fun i ↦ mapB ψ (G i)
  have hres : ∀ (α β : K) (hβ : β ≠ 0) (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α),
      LaurentSeries.res (S.embXY α β hβ hβp ⟨(hT : L), hT.2⟩) =
        if (α, β) ∈ Pts then r (α, β) else 0 := by
    intro α β hβ hβp
    rw [show (⟨(hT : L), hT.2⟩ : C⟮S.x⟯⟮S.y⟯) = hT from rfl,
      res_integrand S ψ f hSn hSp hζ a b ha hb hbf B B₁ G hGn α β hβ hβp]
    split_ifs with hmem
    · rfl
    · refine Finset.sum_eq_zero fun q _ ↦ if_neg fun h ↦ hmem ?_
      rw [h]; exact Finset.mem_image_of_mem P (Finset.mem_univ q)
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
  obtain ⟨M, hM1, hprin⟩ := S.super_abel hC hx s c u hu hu0 v _ hv hT.2 heq Pts hPts r hres Λ z D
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

end AbelL

section LogP

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4000000 in
/-- **No principal multiple of the divisor of `ℓ`: not elementary** (the proof of
`superLogN_sound` with `abel_componentL`). -/
theorem superLogP_sound (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly F) {n : ℕ} (hn : 0 < n) (hsq : Squarefree (toPoly f))
    (hdeg : (toPoly f).natDegree = f.length - 1) (hpd : 0 < f.length - 1)
    (hcop : Nat.Coprime n (f.length - 1)) (hy : y ^ n = aeval x ((toPoly f).map ι))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (B B₁ : BPoly F) (hBn : B.length ≤ n) (hB₁n : B₁.length ≤ n)
    {m : ℕ} (a b : Fin m → F) (G : Fin m → BPoly F) (hGn : ∀ i, (G i).length ≤ n)
    (ha : Function.Injective a) (hb : ∀ i, b i ≠ 0) (hbf : ∀ i, b i ^ n = (toPoly f).eval (a i))
    (ℓ : F →ₗ[ℚ] ℚ) (z : Fin m → ℕ → ℤ)
    (hz : ∀ i k, k < n → ℓ (resK ζ a b G i k) = z i k)
    (hnt : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly f) n (f.length - 1) (ptA n a) (ptB n ζ b)
      (mqZ n z) N) :
    ¬ HasElementaryIntegral (integrandE ι x y f B B₁ a G) := by
  have hpd' : 0 < (toPoly f).natDegree := hdeg ▸ hpd
  have hsqK : Squarefree ((toPoly f).map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree
  have hpK : 0 < ((toPoly f).map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective]; exact hpd'
  intro hel
  refine super_lift hC x y hx n hn ((toPoly f).map ι) hsqK hpK hy hgen _ hel ?_
  intro Cc L _ _ _ _ _ _ _ _ φ jE SL hCc hxL hconst hSx hSy hSn hSp hjd hjc hEs v hv ιI sI d w
    hd hw heqL
  set ψ : F →+* Cc := φ.comp ι with hψ
  have hSp' : SL.p = (toPoly f).map ψ := by rw [hSp, Polynomial.map_map]
  classical
  set c : ιI → Cc := fun i ↦ if hi : (d i)′ = 0 then Classical.choose (hconst _ hi) else 0
    with hc_def
  have hc : ∀ i ∈ sI, algebraMap Cc L (c i) = d i := by
    intro i hi
    simp only [hc_def, dif_pos (hd i hi)]
    exact Classical.choose_spec (hconst _ (hd i hi))
  set u' : ιI → L := fun i ↦ if i ∈ sI then w i else 1 with hu'_def
  have hu : ∀ i, u' i ∈ Cc⟮SL.x⟯⟮SL.y⟯ := by
    intro i; simp only [hu'_def]; split_ifs with hi
    · exact (hw i hi).2
    · exact one_mem _
  have hu0 : ∀ i, u' i ≠ 0 := by
    intro i; simp only [hu'_def]; split_ifs with hi
    · exact (hw i hi).1
    · exact one_ne_zero
  have heqA : ((SL.hInt (mapB ψ B) (mapB ψ B₁) (fun i ↦ ψ (a i)) fun i ↦ mapB ψ (G i) :
      Cc⟮SL.x⟯⟮SL.y⟯) : L) = v′ + ∑ i ∈ sI, algebraMap Cc L (c i) * ((u' i)′ / u' i) := by
    rw [hInt_coe SL ψ f hSn hSp' a B B₁ G hBn hB₁n hGn, hSx, hSy, ← integrandE_hom ι φ jE hjc,
      heqL]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hu'_def, if_pos hi, hc i hi]
    rfl
  obtain ⟨N, hN1, hP⟩ := abel_componentL SL hCc hxL ψ f hSn hSp' hdeg hcop hζ a b ha hb hbf B
    B₁ G hGn sI c u' hu hu0 v hv heqA ℓ z hz
  exact hnt N hN1 hP

end LogP

end Sup
