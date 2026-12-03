import RischTragerBronstein.Mixed.QuartPointDef

/-!
# Quartics one pole at a time (a105): soundness over a field that is never built

* `field_of_padic`: a104's prime certificate (`pCert_sound`) gives a field `L′` containing all the
  poles `αⱼ` of the quartic and all their ordinates but `β_{j₀}`, without `β_{j₀}` (the proof of
  `indep_of_padic`, stopped at the field);
* `pair_mem`: every residue `cᵢ bᵢ` of the model other than the pair lies in `L′` (`rev_point`);
* **`supPtsQC_soundF`**: over any `F` containing the poles of the model and of the quartic, their
  ordinates and a root of `M₁`, a `true` of `supPtsQC` means *not elementary* (the proof of
  `supPtsPC_soundF` with the functional `1` on the pair).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

open QP

section Glue

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

lemma qEv_eq (c : CPoly ℚ) (z : K) : qEv c z = aeval z (toPoly c) := aeval_liftK_evalC c z

lemma map_qEv {F : Type*} [Field F] [CharZero F] (φ : K →+* F) (c : CPoly ℚ) (z : K) :
    φ (qEv c z) = aeval (φ z) (toPoly c) := by
  rw [qEv_eq, map_aeval_rat]

lemma map_qX {F : Type*} [Field F] [CharZero F] (φ : K →+* F) (d : QD) (z w : K) :
    φ (qX d z w) = (aeval (φ z) (toPoly d.X0) + aeval (φ z) (toPoly d.X1) * φ w) /
      aeval (φ z) (toPoly d.Xd) := by
  rw [qX, map_div₀, map_add, map_mul, map_qEv, map_qEv, map_qEv]

lemma map_qW {F : Type*} [Field F] [CharZero F] (φ : K →+* F) (d : QD) (z w : K) :
    φ (qW d z w) = (aeval (φ z) (toPoly d.W0) + aeval (φ z) (toPoly d.W1) * φ w) /
      aeval (φ z) (toPoly d.Wd) := by
  rw [qW, map_div₀, map_add, map_mul, map_qEv, map_qEv, map_qEv]

end Glue

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- **The field of a104's certificate**: all the `aᵢ`, all the `bᵢ` but `b_{i₀}`, and not
`b_{i₀}`. -/
theorem field_of_padic (S ST f : ℚ[X]) (hS0 : S ≠ 0) {m : ℕ} (a : Fin m → F)
    (ha : Function.Injective a) (hSa : ∀ i, aeval (a i) S = 0) (b : Fin m → F)
    (hb : ∀ i, b i * b i = aeval (a i) f) (i₀ : Fin m) (hT : aeval (a i₀) ST = 0)
    (hirr : Irreducible ST) (p : ℕ) [Fact p.Prime] (z0 : ℚ_[p]) (hz0 : aeval z0 ST = 0)
    (hns : ∀ s : ℚ_[p], s * s ≠ aeval z0 f)
    (hsq : ∀ w : ℚ_[p], aeval w S = 0 → w ≠ z0 → ∃ s, s * s = aeval w f)
    (hsplit : (S.map (algebraMap ℚ ℚ_[p])).Splits) :
    ∃ L' : IntermediateField ℚ F, (∀ i, a i ∈ L') ∧ (∀ i, i ≠ i₀ → b i ∈ L') ∧ b i₀ ∉ L' := by
  classical
  set K₁ := adjoin ℚ (Set.range a) with hK₁
  have hamem : ∀ i, a i ∈ K₁ := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  have hint : ∀ i, IsIntegral ℚ (a i) := fun i ↦
    (IsAlgebraic.isIntegral ⟨S, hS0, hSa i⟩)
  have hK : ∀ s ∈ Set.range a, IsIntegral ℚ s ∧
      ((minpoly ℚ s).map (algebraMap ℚ ℚ_[p])).Splits := by
    rintro s ⟨i, rfl⟩
    refine ⟨hint i, Splits.of_dvd hsplit ?_ (Polynomial.map_dvd _ (minpoly.dvd ℚ (a i) (hSa i)))⟩
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p]).injective).mpr hS0
  have hy : aeval z0 (minpoly ℚ (a i₀)) = 0 := by
    rw [← minpoly.eq_of_irreducible hirr hT, map_mul, hz0, zero_mul]
  obtain ⟨φ₁, hφ₁⟩ := exists_algHom_adjoin_of_splits_of_aeval hK (hamem i₀) hy
  set Sb : Set F := {t | ∃ i, i ≠ i₀ ∧ t = b i} with hSb
  have hfa : ∀ i, ((aeval (⟨a i, hamem i⟩ : K₁) f : K₁) : F) = aeval (a i) f := fun i ↦ by
    show K₁.val (aeval _ f) = _
    rw [← aeval_algHom_apply]; rfl
  have hK2 : ∀ s ∈ Sb, IsIntegral K₁ s ∧ ((minpoly K₁ s).map φ₁.toRingHom).Splits := by
    rintro s ⟨i, hi, rfl⟩
    set Q : K₁[X] := X ^ 2 - Polynomial.C (aeval (⟨a i, hamem i⟩ : K₁) f) with hQ
    have hQm : Q.Monic := monic_X_pow_sub_C _ (by norm_num)
    have hQb : aeval (b i) Q = 0 := by
      rw [hQ, map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply, hfa, sq,
        hb, sub_self]
    have hbi : IsIntegral K₁ (b i) := ⟨Q, hQm, by rwa [← aeval_def]⟩
    refine ⟨hbi, ?_⟩
    have hdvd := minpoly.dvd K₁ (b i) hQb
    have hQ0 : Q.map φ₁.toRingHom ≠ 0 := (hQm.map _).ne_zero
    refine Splits.of_dvd ?_ hQ0 (Polynomial.map_dvd _ hdvd)
    set w : ℚ_[p] := φ₁ ⟨a i, hamem i⟩ with hw
    have hfw : φ₁ (aeval (⟨a i, hamem i⟩ : K₁) f) = aeval w f := by
      rw [hw, aeval_algHom_apply]
    have hSw : aeval w S = 0 := by
      rw [hw, aeval_algHom_apply]
      have : aeval (⟨a i, hamem i⟩ : K₁) S = 0 := by
        apply Subtype.ext
        show K₁.val (aeval _ S) = K₁.val 0
        rw [← aeval_algHom_apply, map_zero]
        exact hSa i
      rw [this, map_zero]
    have hwz : w ≠ z0 := by
      intro hwz
      rw [← hφ₁, hw] at hwz
      have := φ₁.injective hwz
      exact hi (ha (congrArg Subtype.val this))
    obtain ⟨s, hs⟩ := hsq w hSw hwz
    have : Q.map φ₁.toRingHom = (X - Polynomial.C s) * (X - Polynomial.C (-s)) := by
      rw [hQ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfw, ← hs, map_neg, sub_neg_eq_add]
      rw [Polynomial.C_mul]; ring
    rw [this]
    exact (Splits.X_sub_C s).mul (Splits.X_sub_C (-s))
  obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits' φ₁ hK2
  have hK₁E : ∀ t : K₁, (t : F) ∈ (adjoin K₁ Sb) := fun t ↦ by
    have := ((adjoin K₁ Sb).algebraMap_mem t)
    simpa using this
  refine ⟨(adjoin K₁ Sb).restrictScalars ℚ, fun i ↦ hK₁E ⟨a i, hamem i⟩,
    fun i hi ↦ subset_adjoin K₁ Sb ⟨i, hi, rfl⟩, fun hb0 ↦ ?_⟩
  have hb0 : b i₀ ∈ adjoin K₁ Sb := hb0
  apply hns (φ ⟨b i₀, hb0⟩)
  rw [← map_mul]
  have hsqE : (⟨b i₀, hb0⟩ : (adjoin K₁ Sb)) * ⟨b i₀, hb0⟩ =
      algebraMap K₁ (adjoin K₁ Sb) (aeval (⟨a i₀, hamem i₀⟩ : K₁) f) := by
    apply Subtype.ext
    simp only [MulMemClass.mk_mul_mk]
    rw [hb, ← hfa]
    rfl
  rw [hsqE]
  have := congrArg (fun g : K₁ →ₐ[ℚ] ℚ_[p] ↦ g (aeval (⟨a i₀, hamem i₀⟩ : K₁) f)) hφ
  rw [show φ (algebraMap K₁ (adjoin K₁ Sb) (aeval (⟨a i₀, hamem i₀⟩ : K₁) f)) =
    (φ.domRestrict K₁) (aeval (⟨a i₀, hamem i₀⟩ : K₁) f) from rfl, this, ← aeval_algHom_apply,
    hφ₁]

/-- The values of rational polynomials at a point of `L′` lie in `L′`. -/
lemma aeval_memL (L' : IntermediateField ℚ F) {z : F} (hz : z ∈ L') (c : ℚ[X]) :
    aeval z c ∈ L' := by
  have h5 : aeval z c = L'.val (aeval (⟨z, hz⟩ : L') c) := by
    rw [← aeval_algHom_apply]; rfl
  rw [h5]; exact (aeval (⟨z, hz⟩ : L') c).2

/-- **Every residue of the model but the pair lies in `L′`.** -/
theorem pair_mem {P S L : CPoly ℚ} {d : QD} (hrev : revOK P S L d = true)
    (L' : IntermediateField ℚ F) {m : ℕ} (a b : Fin m → F)
    (hb : ∀ i, b i * b i = aeval (a i) (toPoly P)) (hS : ∀ i, aeval (a i) (toPoly S) = 0)
    {m' : ℕ} (α β : Fin m' → F) (hSq : ∀ z, aeval z (toPoly d.Sq) = 0 → ∃ j, z = α j)
    (hβ : ∀ j, β j * β j = aeval (α j) (toPoly d.q)) (j₀ : Fin m')
    (hαL : ∀ j, α j ∈ L') (hβL : ∀ j, j ≠ j₀ → β j ∈ L')
    (hXd : ∀ j, aeval (α j) (toPoly d.Xd) ≠ 0) (hWd : ∀ j, aeval (α j) (toPoly d.Wd) ≠ 0)
    (i : Fin m) (hpair : ∀ t : F, (t = β j₀ ∨ t = -β j₀) →
      a i * aeval (α j₀) (toPoly d.Xd) ≠
        aeval (α j₀) (toPoly d.X0) + aeval (α j₀) (toPoly d.X1) * t) :
    aeval (a i) (toPoly L) / aeval (a i) (derivative (toPoly S)) * b i ∈ L' := by
  by_cases hL0 : aeval (a i) (toPoly L) = 0
  · rw [hL0, zero_div, zero_mul]; exact L'.zero_mem
  obtain ⟨s, α', β', hs, hα', hβ', hX, hW⟩ := rev_point hrev (a i) (b i) (hb i) (hS i) hL0
  obtain ⟨j, rfl⟩ := hSq α' hα'
  have hββ : β' = β j ∨ β' = -β j := by
    rw [← mul_self_eq_mul_self_iff, hβ', hβ]
  by_cases hj : j = j₀
  · subst hj
    exact absurd hX (hpair β' hββ)
  have hβ'L : β' ∈ L' := by
    rcases hββ with rfl | rfl
    · exact hβL j hj
    · exact L'.neg_mem (hβL j hj)
  have hev : ∀ c : CPoly ℚ, aeval (α j) (toPoly c) ∈ L' := fun c ↦ aeval_memL L' (hαL j) _
  have haL : a i ∈ L' := by
    rw [← eq_div_iff (hXd j)] at hX
    rw [hX]
    exact L'.div_mem (L'.add_mem (hev _) (L'.mul_mem (hev _) hβ'L)) (hev _)
  have hsL : s ∈ L' := by
    rw [← eq_div_iff (hWd j)] at hW
    rw [hW]
    exact L'.div_mem (L'.add_mem (hev _) (L'.mul_mem (hev _) hβ'L)) (hev _)
  have hbL : b i ∈ L' := by
    rcases hs with rfl | hs
    · exact hsL
    · rw [show b i = -s by rw [hs, neg_neg]]; exact L'.neg_mem hsL
  exact L'.mul_mem (L'.div_mem (aeval_memL L' haL _) (aeval_memL L' haL _)) hbL

end Field

section FrontQ

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 16000000 in
/-- **The check is sound over any field containing the poles of the model and of the quartic,
their ordinates and a root of `M₁`.** -/
theorem supPtsQC_soundF (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (d : QD) (t : QT)
    (B np maxOrd : ℕ)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly (nbPartK f D)).map (algebraMap ℚ F) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    {m' : ℕ} (α : Fin m' → F) (hαi : Function.Injective α) (κq : F)
    (hSqa : (toPoly d.Sq).map (algebraMap ℚ F) = Polynomial.C κq * ∏ j, (X - Polynomial.C (α j)))
    (β : Fin m' → F) (hβ : ∀ j, β j * β j = aeval (α j) (toPoly d.q))
    (hδ : ∃ δ : F, aeval δ (toPoly t.M1) = 0)
    (h : supPtsQC f A D d t B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  classical
  unfold supPtsQC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hsqS⟩, hLlen⟩, hcopS⟩, hsqq⟩,
    hSTirr⟩, hSTdvd⟩, hκS⟩, hκT⟩, hd0⟩, hSZ⟩, hSTZ⟩, hfZ⟩, hpc⟩, hrev⟩ := hchk
  split at h
  swap
  · cases h
  rename_i W T hWT
  split at h
  swap
  · cases h
  rename_i hLz
  split at h
  swap
  · cases h
  rename_i hM
  haveI : Fact (Irreducible (toPoly t.M1)) := ⟨Kron.irredQ_sound t.M1 hM⟩
  unfold tgtOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hαT, hβf⟩, hβ0⟩, hXdα⟩, hWdα⟩, hSX1⟩, hSX2⟩, hX12⟩, hW1⟩, hW2⟩, hrel⟩,
    hdec⟩, hVt⟩, hnt⟩ := h
  -- notation and facts over `ℚ`
  set S := nbPartK f D with hS_def
  set A1 := A.getD 1 [] with hA1
  set α₀ : NF t.M1 := NFC.mk t.M1 t.αr with hα₀
  set β₀ : NF t.M1 := NFC.mk t.M1 t.βr with hβ₀
  set X₁ := qX d α₀ β₀ with hX₁
  set X₂ := qX d α₀ (-β₀) with hX₂
  set W₁ := qW d α₀ β₀ with hW₁
  set W₂ := qW d α₀ (-β₀) with hW₂
  have hφι : ∀ P : ℚ[X], (P.map (algebraMap ℚ F)).map ι = P.map (algebraMap ℚ Kc) := fun P ↦ by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have hsqf : Squarefree (toPoly f) := squarefreeCheck_sound hsqc
  have hS0 : toPoly S ≠ 0 := (squarefreeCheck_sound hsqS).ne_zero
  have hD0 : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  -- the Hermite reduction over `ℚ`
  unfold hermQ at hWT
  simp only at hWT
  obtain ⟨cs, hcs, hWTe⟩ := Option.map_eq_some_iff.mp hWT
  simp only [Prod.mk.injEq] at hWTe
  obtain ⟨rfl, rfl⟩ := hWTe
  have hH := hermiteS_of_linSolve halfQ f (mul f A1) D S D.length _ cs hcs
  rw [toPoly_mul] at hH
  have hL1 := divMod_spec (sub (cs.drop D.length) (mul f t.L)) S
  rw [(isZero_iff _).mp hLz, add_zero, toPoly_sub, toPoly_mul] at hL1
  have hQ := divMod_spec (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 f
  set Q' := (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 with hQ'
  set Bq := (divMod Q' f).1 with hBq
  set B₁q := (divMod Q' f).2 with hB₁q
  set Wq := cs.take D.length with hWq
  set Tq := cs.drop D.length with hTq
  -- the poles over `F`
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_mul, Polynomial.map_eq_zero_iff (algebraMap ℚ F).injective] at hSa
    exact hS0 hSa
  set Si : Fin m → F[X] := fun i ↦
    Polynomial.C κ * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j)) with hSi
  have h2 : ∀ i, (toPoly S).map (algebraMap ℚ F) = (X - Polynomial.C (a i)) * Si i := fun i ↦ by
    rw [hSa, hSi, ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - Polynomial.C (a j))
      (Finset.mem_univ i)]
    ring
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, h2 i, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hSii : ∀ i, (Si i).eval (a i) ≠ 0 := by
    intro i
    rw [hSi, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hder : ∀ i, aeval (a i) (derivative (toPoly S)) = (Si i).eval (a i) := by
    intro i
    rw [aeval_def, ← eval_map, ← derivative_map, h2 i, derivative_mul]
    simp
  have hSmem : ∀ z : F, aeval z (toPoly S) = 0 → ∃ i, a i = z := by
    intro z hz
    have h0 : ((toPoly S).map (algebraMap ℚ F)).eval z = 0 := by
      rw [eval_map, ← aeval_def, hz]
    rw [hSa, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨i, -, hi⟩
    · exact absurd h0 hκ0
    · refine ⟨i, ?_⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact hi.symm
  -- the pair `(X₁, W₁)`, `(X₂, −W₂)` of `ℚ[θ]/(M₁)` among the poles
  obtain ⟨δ, hδ⟩ := hδ
  set e := embG t.M1 hδ with he
  obtain ⟨i₁, hi₁⟩ := hSmem (e X₁) (by rw [← map_qEv, hSX1, map_zero])
  obtain ⟨i₂, hi₂⟩ := hSmem (e X₂) (by rw [← map_qEv, hSX2, map_zero])
  have hi12 : i₁ ≠ i₂ := fun h0 ↦ hX12 (e.injective (by rw [← hi₁, ← hi₂, h0]))
  have hm : 0 < m := Fin.pos i₁
  -- `L` and the residues `cᵢ`
  have hLdeg : ((toPoly t.L).map (algebraMap ℚ F)).natDegree < m := by
    rw [natDegree_map]
    have hdegS : (toPoly S).natDegree = m := by
      rw [← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκ0,
        natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
      simp
    have h1 : (toPoly t.L).natDegree ≤ t.L.length - 1 := natDegree_toPoly_le_length t.L
    have htr : trim S ≠ [] := fun h0 ↦ hS0 (by rw [← toPoly_trim, h0]; rfl)
    have h3 := length_trim htr
    omega
  set c : Fin m → F := fun i ↦ ((toPoly t.L).map (algebraMap ℚ F)).eval (a i) / (Si i).eval (a i)
    with hc
  have hcd : ∀ i, c i = aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) := by
    intro i
    rw [hder]
    simp only [hc, eval_map, aeval_def]
  have hLag : (toPoly t.L).map (algebraMap ℚ F) = ∑ i, Polynomial.C (c i) * Si i :=
    lagrange_split a ha κ hκ0 _ hLdeg
  -- the three identities of `component_identity` over `F`
  have h1 : (toPoly f).map (algebraMap ℚ F) * (toPoly A1).map (algebraMap ℚ F) *
      (toPoly D).map (algebraMap ℚ F) * (toPoly S).map (algebraMap ℚ F) =
      (toPoly S).map (algebraMap ℚ F) * LDS (((1 : ℕ) : F) / ((2 : ℕ) : F))
        ((toPoly f).map (algebraMap ℚ F)) ((toPoly D).map (algebraMap ℚ F))
        ((toPoly Wq).map (algebraMap ℚ F)) +
      ((toPoly D).map (algebraMap ℚ F)) ^ 2 * (toPoly Tq).map (algebraMap ℚ F) := by
    have e := congrArg (Polynomial.map (algebraMap ℚ F)) hH
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, LDS_map] at e
    rw [show (algebraMap ℚ F) halfQ = ((1 : ℕ) : F) / ((2 : ℕ) : F) by simp [halfQ]] at e
    exact e
  have h3 : (toPoly Tq).map (algebraMap ℚ F) = (toPoly f).map (algebraMap ℚ F) *
      ∑ i, Polynomial.C (c i) * Si i + (toPoly S).map (algebraMap ℚ F) *
        ((toPoly f).map (algebraMap ℚ F) * (toPoly Bq).map (algebraMap ℚ F) +
          (toPoly B₁q).map (algebraMap ℚ F)) := by
    rw [← hLag]
    have e1 := congrArg (Polynomial.map (algebraMap ℚ F)) hL1
    have e2 := congrArg (Polynomial.map (algebraMap ℚ F)) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add] at e1 e2
    linear_combination e1 + (toPoly S).map (algebraMap ℚ F) * e2
  -- transcendence of `x`
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hev0 : ∀ P : F[X], P ≠ 0 → aeval x (P.map ι) ≠ 0 := fun P hP h0 ↦
    htr ⟨_, (Polynomial.map_ne_zero_iff ι.injective).mpr hP, h0⟩
  have hmap0 : ∀ P : ℚ[X], P ≠ 0 → P.map (algebraMap ℚ F) ≠ 0 := fun P hP ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ F).injective).mpr hP
  have hyF : y ^ 2 = aeval x (((toPoly f).map (algebraMap ℚ F)).map ι) := by rw [hφι]; exact hy
  have hy0 : y ≠ 0 := by
    intro h0; apply hev0 _ (hmap0 _ hsqf.ne_zero)
    rw [← hyF, h0, zero_pow two_ne_zero]
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hk := component_identity hC x y hx ι ((toPoly f).map (algebraMap ℚ F)) (n := 2)
    (by norm_num) hy0 hyF 1 _ _ _ _ _ _ _ a c Si (hev0 _ (hmap0 _ hD0)) (hev0 _ (hmap0 _ hS0))
    (hev0 _ (hmap0 _ hsqf.ne_zero)) hxa h1 h2 h3
  simp only [hφι] at hk
  -- `f` does not vanish at the poles (`gcd(S, f) = 1`)
  have hfa0 : ∀ i, aeval (a i) (toPoly f) ≠ 0 := fun i ↦ gcdOne_root hcopS (a i) (hroot i)
  set b' : Fin m → F := Function.update (Function.update b i₁ (e W₁)) i₂ (-e W₂) with hb'
  have hb'1 : b' i₁ = e W₁ := by
    rw [hb', Function.update_of_ne hi12, Function.update_self]
  have hb'2 : b' i₂ = -e W₂ := by rw [hb', Function.update_self]
  have hb'o : ∀ i, i ≠ i₁ → i ≠ i₂ → b' i = b i := fun i h1 h2 ↦ by
    rw [hb', Function.update_of_ne h2, Function.update_of_ne h1]
  have hb'sq : ∀ i, b' i * b' i = aeval (a i) (toPoly f) := by
    intro i
    by_cases hi2 : i = i₂
    · rw [hi2, hb'2, neg_mul_neg, ← map_mul, hW2, map_qEv, hi₂]
    by_cases hi1 : i = i₁
    · rw [hi1, hb'1, ← map_mul, hW1, map_qEv, hi₁]
    rw [hb'o i hi1 hi2]; exact hb i
  have hb'0 : ∀ i, b' i ≠ 0 := fun i h0 ↦ hfa0 i (by rw [← hb'sq i, h0, mul_zero])
  -- the quartic: its poles `αⱼ`, the target `j₀`, the field `L′`
  have hSq0 : toPoly d.Sq ≠ 0 := (squarefreeCheck_sound hsqq).ne_zero
  have hκq0 : κq ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_mul, Polynomial.map_eq_zero_iff (algebraMap ℚ F).injective] at hSqa
    exact hSq0 hSqa
  have hqroot : ∀ j, aeval (α j) (toPoly d.Sq) = 0 := fun j ↦ by
    rw [aeval_def, ← eval_map, hSqa, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_sub, eval_X, eval_C, sub_self]),
      mul_zero]
  have hqmem : ∀ z : F, aeval z (toPoly d.Sq) = 0 → ∃ j, z = α j := by
    intro z hz
    have h0 : ((toPoly d.Sq).map (algebraMap ℚ F)).eval z = 0 := by
      rw [eval_map, ← aeval_def, hz]
    rw [hSqa, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨j, -, hj⟩
    · exact absurd h0 hκq0
    · refine ⟨j, ?_⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      exact hj
  have hSTS := divMod_spec d.Sq t.ST
  rw [(isZero_iff _).mp hSTdvd, add_zero] at hSTS
  have heαT : aeval (e α₀) (toPoly t.ST) = 0 := by rw [← map_qEv, hαT, map_zero]
  obtain ⟨j₀, hj₀⟩ := hqmem (e α₀) (by rw [hSTS, map_mul, heαT, mul_zero])
  set β' : Fin m' → F := Function.update β j₀ (e β₀) with hβ'
  have hβ'0 : β' j₀ = e β₀ := by rw [hβ', Function.update_self]
  have hβ'sq : ∀ j, β' j * β' j = aeval (α j) (toPoly d.q) := by
    intro j
    by_cases hj : j = j₀
    · rw [hj, hβ'0, ← map_mul, hβf, map_qEv, hj₀]
    · rw [hβ', Function.update_of_ne hj]; exact hβ j
  -- the prime certificate, in `ℚ_p`
  have hp := PC.pCert_prime hpc
  haveI : Fact t.p.Prime := ⟨hp⟩
  have hdivZ : ∀ w : ℚ_[t.p], aeval w (toPoly t.STZ) = 0 → aeval w (toPoly t.SZ) = 0 := by
    intro w hw
    rw [aeval_scale t.STZ t.ST t.κT hSTZ] at hw
    rw [aeval_scale t.SZ d.Sq t.κS hSZ, hSTS, map_mul,
      (mul_eq_zero.mp hw).resolve_left (by exact_mod_cast hκT), mul_zero, mul_zero]
  obtain ⟨z0, hz0, hns, hsq, hspl⟩ := PC.pCert_sound t.SZ t.STZ t.fZ t.rs t.r0 hpc hdivZ
  have hz0' : aeval z0 (toPoly t.ST) = 0 := by
    rw [aeval_scale t.STZ t.ST t.κT hSTZ] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left (by exact_mod_cast hκT)
  have hns' : ∀ s : ℚ_[t.p], s * s ≠ aeval z0 (toPoly d.q) := by
    intro s hs
    apply hns ((t.dd : ℚ_[t.p]) * s)
    rw [aeval_scale t.fZ d.q (t.dd * t.dd) hfZ, ← hs]
    push_cast; ring
  have hsq' : ∀ w : ℚ_[t.p], aeval w (toPoly d.Sq) = 0 → w ≠ z0 →
      ∃ s, s * s = aeval w (toPoly d.q) := by
    intro w hw hne
    obtain ⟨s, hs⟩ := hsq w (by rw [aeval_scale t.SZ d.Sq t.κS hSZ, hw, mul_zero]) hne
    refine ⟨s / t.dd, ?_⟩
    rw [aeval_scale t.fZ d.q (t.dd * t.dd) hfZ] at hs
    rw [show s / t.dd * (s / t.dd) = (s * s) / ((t.dd : ℚ_[t.p]) * t.dd) by ring, hs]
    push_cast
    field_simp
  have hspl' : ((toPoly d.Sq).map (algebraMap ℚ ℚ_[t.p])).Splits := by
    rw [map_scale t.SZ d.Sq t.κS hSZ (A := ℚ_[t.p])] at hspl
    have e7 : (toPoly d.Sq).map (algebraMap ℚ ℚ_[t.p]) = Polynomial.C ((t.κS : ℚ_[t.p]))⁻¹ *
        (Polynomial.C (t.κS : ℚ_[t.p]) * (toPoly d.Sq).map (algebraMap ℚ ℚ_[t.p])) := by
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (by exact_mod_cast hκS),
        Polynomial.C_1, one_mul]
    rw [e7]; exact hspl.C_mul _
  obtain ⟨L', hαL, hβL, hβ0L⟩ := field_of_padic (toPoly d.Sq) (toPoly t.ST) (toPoly d.q) hSq0 α
    hαi hqroot β' hβ'sq j₀ (by rw [← hj₀]; exact heαT) (Kron.irredQ_sound t.ST hSTirr) t.p z0
    hz0' hns' hsq' hspl'
  -- the denominators of the forward map at the poles of the quartic
  have hrev' := hrev
  unfold revOK at hrev'
  simp only [Bool.and_eq_true] at hrev'
  obtain ⟨⟨-, gX⟩, gW⟩ := hrev'
  have hXd : ∀ j, aeval (α j) (toPoly d.Xd) ≠ 0 := fun j ↦ gcdOne_root gX (α j) (hqroot j)
  have hWd : ∀ j, aeval (α j) (toPoly d.Wd) ≠ 0 := fun j ↦ gcdOne_root gW (α j) (hqroot j)
  -- the residues outside the pair lie in `L′`
  have hother : ∀ i, i ≠ i₁ → i ≠ i₂ → c i * b' i ∈ L' := by
    intro i h1 h2
    rw [hcd i, hb'o i h1 h2]
    refine pair_mem hrev L' a b hb hroot α β' hqmem hβ'sq j₀ hαL hβL hXd hWd i ?_
    intro s hs hX
    have hXa : a i = (aeval (α j₀) (toPoly d.X0) + aeval (α j₀) (toPoly d.X1) * s) /
        aeval (α j₀) (toPoly d.Xd) := by
      rw [eq_div_iff (hXd j₀)]; exact hX
    rw [hβ'0] at hs
    rcases hs with rfl | rfl
    · apply h1; apply ha
      rw [hi₁, hX₁, map_qX, hXa, hj₀]
    · apply h2; apply ha
      rw [hi₂, hX₂, map_qX, hXa, hj₀, map_neg]
  -- the residue `ρ` of the pair
  have hS'1 : aeval (a i₁) (derivative (toPoly S)) ≠ 0 := by rw [hder]; exact hSii i₁
  have hS'2 : aeval (a i₂) (derivative (toPoly S)) ≠ 0 := by rw [hder]; exact hSii i₂
  have hd1 : e (qEv (CPoly.deriv S) X₁) = aeval (a i₁) (derivative (toPoly S)) := by
    rw [map_qEv, toPoly_deriv, hi₁]
  have hd2 : e (qEv (CPoly.deriv S) X₂) = aeval (a i₂) (derivative (toPoly S)) := by
    rw [map_qEv, toPoly_deriv, hi₂]
  have hS'X1 : qEv (CPoly.deriv S) X₁ ≠ 0 := fun h0 ↦ hS'1 (by rw [← hd1, h0, map_zero])
  have hS'X2 : qEv (CPoly.deriv S) X₂ ≠ 0 := fun h0 ↦ hS'2 (by rw [← hd2, h0, map_zero])
  have hc1 : c i₁ = e (qEv t.L X₁ / qEv (CPoly.deriv S) X₁) := by
    rw [hcd, map_div₀, map_qEv, hd1, hi₁]
  have hc2 : c i₂ = e (qEv t.L X₂ / qEv (CPoly.deriv S) X₂) := by
    rw [hcd, map_div₀, map_qEv, hd2, hi₂]
  have key1 : qEv t.L X₁ / qEv (CPoly.deriv S) X₁ * W₁ = qEv t.Ut α₀ + qEv t.Vt α₀ * β₀ := by
    rw [div_mul_eq_mul_div, div_eq_iff hS'X1, hdec]; ring
  have key2 : qEv t.L X₂ / qEv (CPoly.deriv S) X₂ * (-W₂) =
      qEv t.L X₁ / qEv (CPoly.deriv S) X₁ * W₁ := by
    field_simp
    linear_combination -hrel
  have hρ1 : c i₁ * b' i₁ =
      aeval (e α₀) (toPoly t.Ut) + aeval (e α₀) (toPoly t.Vt) * e β₀ := by
    rw [hc1, hb'1, ← map_mul, key1, map_add, map_mul, map_qEv, map_qEv]
  have hρ2 : c i₂ * b' i₂ = c i₁ * b' i₁ := by
    rw [hc1, hc2, hb'1, hb'2, ← map_neg, ← map_mul, ← map_mul, key2]
  set ρ := c i₁ * b' i₁ with hρ
  -- `ρ` outside the span of the other residues
  have hVt0 : aeval (e α₀) (toPoly t.Vt) ≠ 0 := by
    rw [← map_qEv]; exact (map_ne_zero e).mpr hVt
  have hindep : ρ ∉ Submodule.span ℚ
      (Set.range fun i : {i // i ≠ i₁ ∧ i ≠ i₂} ↦ c i * b' i) := by
    intro hmem
    have hρL : ρ ∈ L' := by
      have hsub : ∀ s ∈ Submodule.span ℚ
          (Set.range fun i : {i // i ≠ i₁ ∧ i ≠ i₂} ↦ c i * b' i), s ∈ L' := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem s hs =>
          obtain ⟨⟨i, hi⟩, rfl⟩ := hs
          exact hother i hi.1 hi.2
        | zero => exact L'.zero_mem
        | add s u _ _ hs hu => exact L'.add_mem hs hu
        | smul r s _ hs =>
          rw [Rat.smul_def]
          exact L'.mul_mem (L'.algebraMap_mem r) hs
      exact hsub ρ hmem
    apply hβ0L
    rw [hβ'0]
    have hαL0 : e α₀ ∈ L' := by rw [hj₀]; exact hαL j₀
    have h6 : e β₀ = (ρ - aeval (e α₀) (toPoly t.Ut)) / aeval (e α₀) (toPoly t.Vt) := by
      rw [hρ1]; field_simp; ring
    rw [h6]
    exact L'.div_mem (L'.sub_mem hρL (aeval_memL L' hαL0 _)) (aeval_memL L' hαL0 _)
  -- the functional
  obtain ⟨ℓ₀, hℓ₀x, hℓ₀p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hindep inferInstance
  set ℓ : F →ₗ[ℚ] ℚ := (ℓ₀ ρ)⁻¹ • ℓ₀ with hℓ
  have hℓx : ℓ ρ = 1 := by
    rw [hℓ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓ₀x]
  have hℓo : ∀ i, i ≠ i₁ → i ≠ i₂ → ℓ (c i * b' i) = 0 := by
    intro i h1 h2
    have hmem : c i * b' i ∈ Submodule.span ℚ
        (Set.range fun i : {i // i ≠ i₁ ∧ i ≠ i₂} ↦ c i * b' i) :=
      Submodule.subset_span ⟨⟨i, h1, h2⟩, rfl⟩
    have h6 := Submodule.mem_map_of_mem (f := ℓ₀) hmem
    rw [hℓ₀p, Submodule.mem_bot] at h6
    rw [hℓ, LinearMap.smul_apply, h6, smul_zero]
  have hℓc : ∀ i, ℓ (c i * b' i) = if i = i₁ ∨ i = i₂ then 1 else 0 := by
    intro i
    by_cases h1 : i = i₁
    · rw [h1, if_pos (Or.inl rfl)]; exact hℓx
    by_cases h2 : i = i₂
    · rw [h2, if_pos (Or.inr rfl), hρ2]; exact hℓx
    rw [if_neg (fun h ↦ h.elim h1 h2)]; exact hℓo i h1 h2
  -- the divisor `(X₁, W₁) − (X₁, −W₁) + (X₂, −W₂) − (X₂, W₂)` (on the model)
  set zz : Fin m → ℕ → ℤ := fun i k ↦
    if i = i₁ ∨ i = i₂ then (if k = 0 then 1 else -1) else 0 with hzz
  set G : Fin m → BPoly F := fun i ↦ [[], [c i]] with hG
  have hz : ∀ i k, k < 2 → ℓ (resK (-1 : F) a b' G i k) = zz i k := by
    intro i k hk
    rw [hG, resK_two]
    interval_cases k
    · rw [pow_zero, one_mul, hℓc i]
      by_cases hi : i = i₁ ∨ i = i₂
      · simp [hzz, hi]
      · simp [hzz, hi]
    · rw [show c i * ((-1 : F) ^ 1 * b' i) = -(c i * b' i) by ring, map_neg, hℓc i]
      by_cases hi : i = i₁ ∨ i = i₂
      · simp [hzz, hi]
      · simp [hzz, hi]
  -- the curve over `F`
  set fL := liftK (K := F) f with hfL
  have hfLp : toPoly fL = (toPoly f).map (algebraMap ℚ F) := toPoly_liftK f
  have hlenL : fL.length = f.length := by simp [hfL, liftK]
  -- no principal multiple: descend to `ℚ[θ]/(M₁)`, where the oracle answered
  have hnt' : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly fL) 2 (fL.length - 1) (ptA 2 a)
      (ptB 2 (-1) b') (mqZ 2 zz) N := by
    intro N hN hP
    set q₁ : Fin (m * 2) := finProdFinEquiv (i₁, 0) with hq₁
    set q₂ : Fin (m * 2) := finProdFinEquiv (i₂, 0) with hq₂
    have hq12 : q₁ ≠ q₂ := fun h0 ↦ hi12 (by
      have := finProdFinEquiv.injective h0
      exact (Prod.mk.inj this).1)
    have hmq : ∀ q, mqZ 2 zz q = (if q = q₁ then 2 else 0) + (if q = q₂ then 2 else 0) := by
      intro q
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [mqZ, negZ, fibI_equiv, fibK_equiv, Fin.sum_univ_two, hzz, hq₁, hq₂,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hi1 : i = i₁
      · rw [hi1]
        fin_cases k <;> simp [hi12]
      by_cases hi2 : i = i₂
      · rw [hi2]
        fin_cases k <;> simp [Ne.symm hi12]
      simp [hi1, hi2]
    have hsum : ∑ q, mqZ 2 zz q = 4 := by
      rw [Finset.sum_congr rfl fun q _ ↦ hmq q, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    have hP1 : PrincipalMulN (toPoly fL) 2 (fL.length - 1) ![a i₁, a i₂] ![b' i₁, b' i₂]
        (fun _ ↦ 2) N := by
      obtain ⟨W, hW0, hWs, hWv⟩ := hP
      refine ⟨W, hW0, fun j a' ha' ↦ ?_, fun k ↦ ?_⟩
      · have h8 := hWs j a' ha'
        rw [hsum] at h8
        simpa using h8
      · fin_cases k
        · have h8 := hWv q₁
          rw [hmq q₁, if_pos rfl, if_neg hq12] at h8
          simpa [ptA, ptB, hq₁] using h8
        · have h8 := hWv q₂
          rw [hmq q₂, if_neg hq12.symm, if_pos rfl] at h8
          simpa [ptA, ptB, hq₂] using h8
    set f1 := liftK (K := NF t.M1) f with hf1
    have hfe : (toPoly f1).map e = toPoly fL := embG_liftK t.M1 hδ f
    have hlen1 : fL.length = f1.length := by simp [hfL, hf1, liftK]
    set αv : Fin 2 → NF t.M1 := ![X₁, X₂] with hαv
    set βv : Fin 2 → NF t.M1 := ![W₁, -W₂] with hβv
    have hP2 : PrincipalMulN ((toPoly f1).map e) 2 (f1.length - 1) (fun k ↦ e (αv k))
        (fun k ↦ e (βv k)) (fun _ ↦ 2) N := by
      have hA : (fun k ↦ e (αv k)) = ![a i₁, a i₂] := by
        funext k; fin_cases k <;> simp [hαv, hi₁, hi₂]
      have hB : (fun k ↦ e (βv k)) = ![b' i₁, b' i₂] := by
        funext k; fin_cases k <;> simp [hβv, hb'1, hb'2]
      rw [hfe, ← hlen1, hA, hB]; exact hP1
    have hf1ev : ∀ z : NF t.M1, (toPoly f1).eval z = qEv f z := fun z ↦ by
      rw [qEv, evalC_eq]
    have hW10 : W₁ ≠ 0 := fun h0 ↦ hb'0 i₁ (by rw [hb'1, h0, map_zero])
    have hW20 : W₂ ≠ 0 := fun h0 ↦ hb'0 i₂ (by rw [hb'2, h0, map_zero, neg_zero])
    have hΓ : ∀ k, βv k ≠ 0 ∧ βv k ^ 2 = (toPoly f1).eval (αv k) := by
      intro k
      fin_cases k
      · exact ⟨hW10, by simp [hβv, hαv, hf1ev, sq, hW1]⟩
      · exact ⟨by simpa [hβv] using hW20, by simp [hβv, hαv, hf1ev, sq, hW2]⟩
    have hP3 := principalMulN_descend e (toPoly f1) (by norm_num : 0 < 2) (f1.length - 1)
      αv βv (fun _ ↦ 2)
      (fun k ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr two_ne_zero) (by simpa using (hΓ k).1),
        (hΓ k).2⟩) N hP2
    unfold pairNonTors at hnt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnt
    obtain ⟨⟨hsq1, hcop1⟩, hor⟩ := hnt
    split at hor
    · rename_i hin
      have hmZ : toPoly t.M1 = (toPoly (t.M1.map Rat.num)).map (Int.castRingHom ℚ) :=
        (Kron.polyZ_map t.M1 (int_of_irredQ hM)).symm
      have hT := torsOracleF_spec (nfRedAt (M := t.M1) (t.M1.map Rat.num)) (searchCert f1 2)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
        (ptHint t.M1 f B np maxOrd) (squarefreeCheck_sound hsq1) hcop1
      have hinj : Function.Injective fun k ↦ (αv k, βv k) := by
        intro k k' hkk
        fin_cases k <;> fin_cases k'
        · rfl
        · exact absurd (Prod.mk.inj hkk).1 (by simpa [hαv] using hX12)
        · exact absurd (Prod.mk.inj hkk).1 (by simpa [hαv] using fun h ↦ hX12 h.symm)
        · rfl
      have h9 := (hT 2 αv βv (fun _ ↦ 2) hΓ hinj).2
      have hgl : gammaL αv βv (fun _ : Fin 2 ↦ 2) 1 = [(X₁, W₁, 2), (X₂, -W₂, 2)] := by
        simp [gammaL, List.ofFn_succ, hαv, hβv]
      rw [hgl] at h9
      exact h9 hin N hN hP3
    · cases hor
  -- not elementary: the integrand of the logarithmic part
  have hsqL : Squarefree (toPoly fL) := by
    rw [hfLp]; exact ((PerfectField.separable_iff_squarefree.mpr hsqf).map).squarefree
  have hdegL : (toPoly fL).natDegree = fL.length - 1 := by
    rw [hfLp, natDegree_map, hlenL]; exact natDegree_of_last hlc
  have hyL : y ^ 2 = aeval x ((toPoly fL).map ι) := by rw [hfL, map_liftK_comp]; exact hy
  have hbf' : ∀ i, b' i ^ 2 = (toPoly fL).eval (a i) := fun i ↦ by
    rw [sq, hb'sq, hfLp, eval_map, aeval_def]
  have hlog := superLogP_sound hC x y hx ι fL (n := 2) (by norm_num) hsqL hdegL
    (by rw [hlenL]; exact hpd) (by rw [hlenL]; exact hcop) hyL hgen (ζ := (-1 : F))
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q]
    (by simp) (by simp) a b' G (fun i ↦ by simp [hG]) ha hb'0 hbf' ℓ zz hz hnt'
  -- the decomposition
  have hint : integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G =
      (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
        aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
        ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y := by
    unfold integrandE exC
    simp only [evalE_two, hG, map_liftK_comp, hfL]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_C, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [add_mul, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  set v : E := aeval x ((toPoly Wq).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ 1 with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hr
  have hdecomp : (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) =
      integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G + (v′ + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, ← hA1, hk, hint]
    simp only [pow_one]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD0) v
  rw [hdecomp]
  intro hh
  have h10 := hh.sub_in hin
  rw [add_sub_cancel_right] at h10
  exact hlog h10

end FrontQ

end Sup
