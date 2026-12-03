import RischTragerBronstein.Mixed.ConstPointAbel

/-!
# One pole at a time (a104): the front end over a field that is never built

`supPtsPC_soundF`: over any field `F` (of characteristic zero, with `QCoords`) that contains all
the roots `aᵢ` of `S` (the part of `D` prime to `f`), square roots `bᵢ` of `f(aᵢ)` and a root of
`M₁`, a `true` of `supPtsPC` means *not elementary*. Nothing is computed over `F`:

* the Hermite reduction is computed over `ℚ` and mapped (`hermiteS_of_linSolve`, `LDS_map`);
* the partial fractions `L/S = ∑ (L(aᵢ)/Sᵢ(aᵢ))/(x − aᵢ)` by Lagrange's interpolation
  (`eq_of_degree_sub_lt_of_eval_finset_eq`), not by a computation;
* the point `(α, β)` of `ℚ[θ]/(M₁)` is one of the `(aᵢ, ±bᵢ)` through `embG`;
* the functional `ℓ` with `ℓ(c_{i₀} b_{i₀}) = 1` vanishing on the other residues exists because
  `c_{i₀} b_{i₀}` is outside their span (`indep_of_padic`, from `pCert_sound`);
* `superLogP_sound` with it; the class `2 (aᵢ₀, bᵢ₀)` descends to `ℚ[θ]/(M₁)`
  (`principalMulN_descend`), where the oracle certified it of infinite order.

Then `supPtsPC_sound` (over `ℚ̄`: `NFC.exists_nf` gives a number field with all of them),
`kumSupPtsP`, `certRNPP`, `Uni.uDecideSHP`, `Uni.uDecideCP` and their specifications.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

section Glue

variable {F : Type*} [Field F] [CharZero F]

lemma aeval_liftK_evalC {K : Type*} [Field K] [CharZero K] [DecidableEq K] (q : CPoly ℚ) (z : K) :
    evalC (liftK (K := K) q) z = aeval z (toPoly q) := by
  rw [evalC_eq, toPoly_liftK, eval_map, ← aeval_def]

lemma toPoly_intCast (l : List ℤ) :
    toPoly (l.map fun z : ℤ ↦ (z : ℚ)) = (toPoly l).map (Int.castRingHom ℚ) := by
  rw [← CPoly.toPoly_map' (Int.castRingHom ℚ) l]
  rfl

/-- The value of an integer list scaled from a rational one. -/
lemma aeval_scale {A : Type*} [Field A] [CharZero A] (l : List ℤ) (q : CPoly ℚ) (κ : ℚ)
    (h : trim (l.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κ q)) (w : A) :
    aeval w (toPoly l) = (κ : A) * aeval w (toPoly q) := by
  have h1 := congrArg toPoly h
  rw [toPoly_trim, toPoly_trim, toPoly_intCast, toPoly_smul] at h1
  have h2 : aeval w (toPoly l) = aeval w ((toPoly l).map (Int.castRingHom ℚ)) := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h2, h1, map_mul, aeval_C, eq_ratCast]

lemma map_scale (l : List ℤ) (q : CPoly ℚ) (κ : ℚ)
    (h : trim (l.map fun z : ℤ ↦ (z : ℚ)) = trim (smul κ q)) {A : Type*} [Field A] [CharZero A] :
    (toPoly l).map (algebraMap ℤ A) = Polynomial.C (κ : A) * (toPoly q).map (algebraMap ℚ A) := by
  have h1 := congrArg toPoly h
  rw [toPoly_trim, toPoly_trim, toPoly_intCast, toPoly_smul] at h1
  rw [show algebraMap ℤ A = (algebraMap ℚ A).comp (Int.castRingHom ℚ) from
    RingHom.ext_int _ _, ← Polynomial.map_map, h1, Polynomial.map_mul, Polynomial.map_C,
    eq_ratCast]

/-- `resK` of `[[], [c]]`. -/
lemma resK_two [DecidableEq F] [EllQuad.QCoords F] {m : ℕ} (ζ : F) (a b : Fin m → F)
    (c : Fin m → F) (i : Fin m) (k : ℕ) :
    resK ζ a b (fun i ↦ [[], [c i]]) i k = c i * (ζ ^ k * b i) := by
  simp [resK, evalB, evalC]
  ring

/-- **Lagrange**: a polynomial of degree less than `m` is its interpolation at `m` points. -/
lemma lagrange_split {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F) (hκ : κ ≠ 0)
    (P : F[X]) (hP : P.natDegree < m) :
    P = ∑ i, Polynomial.C (P.eval (a i) /
        (Polynomial.C κ * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j))).eval (a i)) *
      (Polynomial.C κ * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j))) := by
  classical
  set Si : Fin m → F[X] := fun i ↦ Polynomial.C κ * ∏ j ∈ Finset.univ.erase i,
    (X - Polynomial.C (a j)) with hSi
  have hSik : ∀ i k, i ≠ k → (Si i).eval (a k) = 0 := by
    intro i k hik
    rw [hSi, eval_mul, eval_prod, Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hik.symm,
      Finset.mem_univ k⟩) (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero]
  have hSii : ∀ i, (Si i).eval (a i) ≠ 0 := by
    intro i
    rw [hSi, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hdegS : ∀ i, (Si i).natDegree ≤ m - 1 := by
    intro i
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans (le_of_eq ?_))
    rw [Finset.sum_congr rfl fun j _ ↦ natDegree_X_sub_C (a j), Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; omega
  apply eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image a)
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
    refine (degree_le_of_natDegree_le (p := P - _) (n := m - 1) ?_).trans_lt ?_
    · refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      exact (natDegree_C_mul_le _ _).trans (hdegS i)
    · exact_mod_cast (show m - 1 < m by omega)
  · intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
    rw [eval_finset_sum, Finset.sum_eq_single k]
    · rw [eval_mul, eval_C, div_mul_cancel₀ _ (hSii k)]
    · intro i _ hik
      rw [eval_mul, hSik i k hik, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h

end Glue

section FrontP

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma evalE_two (ι : F →+* Kc) (x y : E) (P : CPoly F) :
    evalE ι x y (toB [[], P]) = aeval x ((toPoly P).map ι) * y := by
  rw [evalE_toB_sum]
  simp [Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
/-- **The check is sound over any field containing the poles, their ordinates and a root of
`M₁`.** -/
theorem supPtsPC_soundF (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D L ST M1 αr βr : CPoly ℚ)
    (SZ STZ fZ : List ℤ) (κS κT d : ℚ) (p : ℕ) (rs : List ℕ) (r0 B np maxOrd : ℕ)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly (nbPartK f D)).map (algebraMap ℚ F) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    (hδ : ∃ δ : F, aeval δ (toPoly M1) = 0)
    (h : supPtsPC f A D L ST M1 αr βr SZ STZ fZ κS κT d p rs r0 B np maxOrd = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  classical
  unfold supPtsPC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hsqS⟩, hLlen⟩, hSTirr⟩, hSTdvd⟩,
    hκS⟩, hκT⟩, hd0⟩, hSZ⟩, hSTZ⟩, hfZ⟩, hpc⟩, hcopS⟩ := hchk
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
  haveI : Fact (Irreducible (toPoly M1)) := ⟨Kron.irredQ_sound M1 hM⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hαT, hβf⟩, hβ0⟩, hLα⟩, hnt⟩ := h
  -- notation and facts over `ℚ`
  set S := nbPartK f D with hS_def
  set A1 := A.getD 1 [] with hA1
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
  -- `T − f L = Q' S`, `Q' = B f + B₁`
  have hL1 := divMod_spec (sub (cs.drop D.length) (mul f L)) S
  rw [(isZero_iff _).mp hLz, add_zero, toPoly_sub, toPoly_mul] at hL1
  have hQ := divMod_spec (divMod (sub (cs.drop D.length) (mul f L)) S).1 f
  set Q' := (divMod (sub (cs.drop D.length) (mul f L)) S).1 with hQ'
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
  have hdegS : (toPoly S).natDegree = m := by
    rw [← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκ0,
      natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
    simp
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, h2 i, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hSii : ∀ i, (Si i).eval (a i) ≠ 0 := by
    intro i
    rw [hSi, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  -- the point `(α, β)` of `ℚ[θ]/(M₁)` is a pole
  obtain ⟨δ, hδ⟩ := hδ
  set e := embG M1 hδ with he
  set α : NF M1 := NFC.mk M1 αr with hα
  set β : NF M1 := NFC.mk M1 βr with hβ
  have hαT' : aeval α (toPoly ST) = 0 := by rw [← aeval_liftK_evalC]; exact hαT
  have heα : aeval (e α) (toPoly ST) = 0 := by rw [← map_aeval_rat, hαT', map_zero]
  have hSTS := divMod_spec S ST
  rw [(isZero_iff _).mp hSTdvd, add_zero] at hSTS
  have heαS : aeval (e α) (toPoly S) = 0 := by rw [hSTS, map_mul, heα, mul_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ = e α := by
    have h0 : ((toPoly S).map (algebraMap ℚ F)).eval (e α) = 0 := by
      rw [eval_map, ← aeval_def, heαS]
    rw [hSa, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨i, -, hi⟩
    · exact absurd h0 hκ0
    · refine ⟨i, ?_⟩
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact hi.symm
  have hm : 0 < m := Fin.pos i₀
  -- `L` and the residues `cᵢ`
  have hLdeg : ((toPoly L).map (algebraMap ℚ F)).natDegree < m := by
    rw [natDegree_map]
    have h1 : (toPoly L).natDegree ≤ L.length - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_toPoly, List.getD_eq_default _ _ (by omega)]
    have htr : trim S ≠ [] := fun h0 ↦ hS0 (by rw [← toPoly_trim, h0]; rfl)
    have h3 := length_trim htr
    omega
  set c : Fin m → F := fun i ↦ ((toPoly L).map (algebraMap ℚ F)).eval (a i) / (Si i).eval (a i)
    with hc
  have hLag : (toPoly L).map (algebraMap ℚ F) = ∑ i, Polynomial.C (c i) * Si i :=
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
  -- the ordinates, with `b_{i₀}` the image of `β`
  have hβf' : β * β = aeval α (toPoly f) := by rw [← aeval_liftK_evalC]; exact hβf
  set b' : Fin m → F := Function.update b i₀ (e β) with hb'
  have hb'i₀ : b' i₀ = e β := by rw [hb', Function.update_self]
  have hb'sq : ∀ i, b' i * b' i = aeval (a i) (toPoly f) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hb'i₀, ← map_mul, hβf', map_aeval_rat, hi₀]
    · rw [hb', Function.update_of_ne hi]; exact hb i
  -- `f` does not vanish at the poles (`gcd(S, f) = 1`)
  have hfa0 : ∀ i, aeval (a i) (toPoly f) ≠ 0 := by
    intro i h0
    have hg := egcd_spec S f
    have htr : trim (egcd S f).1 ≠ [] := fun h ↦ by rw [h] at hcopS; simp at hcopS
    obtain ⟨hgd, hgc, hgc0⟩ := natDegree_toPoly_of_trim_ne_nil htr
    rw [hcopS] at hgd hgc
    have hgC := eq_C_of_natDegree_eq_zero hgd
    have h4 := congrArg (aeval (a i)) hg
    rw [map_add, map_mul, map_mul, hroot i, h0, mul_zero, mul_zero, add_zero, hgC, aeval_C,
      hgc] at h4
    exact hgc0 ((algebraMap ℚ F).injective (by rw [← h4, map_zero]))
  have hb'0 : ∀ i, b' i ≠ 0 := fun i h0 ↦ hfa0 i (by rw [← hb'sq i, h0, mul_zero])
  -- the residues `cᵢ bᵢ`: `c_{i₀} ≠ 0`, `cᵢ ∈ ℚ(a₁, …, a_m)`
  have hc0 : c i₀ ≠ 0 := by
    show _ / _ ≠ 0
    refine div_ne_zero ?_ (hSii i₀)
    rw [eval_map, ← aeval_def, hi₀, ← map_aeval_rat]
    exact (_root_.map_ne_zero _).mpr (by rw [← aeval_liftK_evalC]; exact hLα)
  set K₁ := IntermediateField.adjoin ℚ (Set.range a) with hK₁
  have hamem : ∀ i, a i ∈ K₁ := fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  have haev : ∀ (i) (P : ℚ[X]), aeval (a i) P ∈ K₁ := fun i P ↦ by
    have h5 : aeval (a i) P = K₁.val (aeval (⟨a i, hamem i⟩ : K₁) P) := by
      rw [← aeval_algHom_apply]; rfl
    rw [h5]; exact (aeval (⟨a i, hamem i⟩ : K₁) P).2
  have hκmem : κ ∈ K₁ := by
    have hl := congrArg leadingCoeff hSa
    rw [leadingCoeff_map, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_prod] at hl
    simp only [leadingCoeff_X_sub_C, Finset.prod_const_one, mul_one] at hl
    rw [← hl]; exact K₁.algebraMap_mem _
  have hcmem : ∀ i, c i ∈ K₁ := fun i ↦ by
    show _ / _ ∈ K₁
    refine K₁.div_mem ?_ ?_
    · rw [eval_map, ← aeval_def]; exact haev i _
    · rw [hSi, eval_mul, eval_C, eval_prod]
      exact K₁.mul_mem hκmem (K₁.prod_mem fun j _ ↦ by
        rw [eval_sub, eval_X, eval_C]; exact K₁.sub_mem (hamem i) (hamem j))
  -- the prime certificate, in `ℚ_p`
  have hp := PC.pCert_prime hpc
  haveI : Fact p.Prime := ⟨hp⟩
  have hdivZ : ∀ w : ℚ_[p], aeval w (toPoly STZ) = 0 → aeval w (toPoly SZ) = 0 := by
    intro w hw
    rw [aeval_scale STZ ST κT hSTZ] at hw
    rw [aeval_scale SZ S κS hSZ, hSTS, map_mul,
      (mul_eq_zero.mp hw).resolve_left (by exact_mod_cast hκT), mul_zero, mul_zero]
  obtain ⟨z0, hz0, hns, hsq, hspl⟩ := PC.pCert_sound SZ STZ fZ rs r0 hpc hdivZ
  have hz0' : aeval z0 (toPoly ST) = 0 := by
    rw [aeval_scale STZ ST κT hSTZ] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left (by exact_mod_cast hκT)
  have hd' : ((d : ℚ_[p])) ≠ 0 := by exact_mod_cast hd0
  have hns' : ∀ s : ℚ_[p], s * s ≠ aeval z0 (toPoly f) := by
    intro s hs
    apply hns ((d : ℚ_[p]) * s)
    rw [aeval_scale fZ f (d * d) hfZ, ← hs]
    push_cast; ring
  have hsq' : ∀ w : ℚ_[p], aeval w (toPoly S) = 0 → w ≠ z0 →
      ∃ s, s * s = aeval w (toPoly f) := by
    intro w hw hne
    obtain ⟨s, hs⟩ := hsq w (by rw [aeval_scale SZ S κS hSZ, hw, mul_zero]) hne
    refine ⟨s / d, ?_⟩
    rw [aeval_scale fZ f (d * d) hfZ] at hs
    rw [show s / d * (s / d) = (s * s) / ((d : ℚ_[p]) * d) by ring, hs]
    push_cast
    field_simp
  have hspl' : ((toPoly S).map (algebraMap ℚ ℚ_[p])).Splits := by
    rw [map_scale SZ S κS hSZ (A := ℚ_[p])] at hspl
    have e7 : (toPoly S).map (algebraMap ℚ ℚ_[p]) = Polynomial.C ((κS : ℚ_[p]))⁻¹ *
        (Polynomial.C (κS : ℚ_[p]) * (toPoly S).map (algebraMap ℚ ℚ_[p])) := by
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (by exact_mod_cast hκS),
        Polynomial.C_1, one_mul]
    rw [e7]; exact hspl.C_mul _
  have hindep := PC.indep_of_padic (toPoly S) (toPoly ST) (toPoly f) hS0 a ha hroot b' hb'sq i₀
    (by rw [hi₀]; exact heα) (Kron.irredQ_sound ST hSTirr) p z0 hz0' hns' hsq' hspl' c hcmem hc0
  -- the functional
  obtain ⟨ℓ₀, hℓ₀x, hℓ₀p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hindep inferInstance
  set ℓ : F →ₗ[ℚ] ℚ := (ℓ₀ (c i₀ * b' i₀))⁻¹ • ℓ₀ with hℓ
  have hℓx : ℓ (c i₀ * b' i₀) = 1 := by
    rw [hℓ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓ₀x]
  have hℓo : ∀ i, i ≠ i₀ → ℓ (c i * b' i) = 0 := by
    intro i hi
    have hmem : c i * b' i ∈ Submodule.span ℚ (Set.range fun i : {i // i ≠ i₀} ↦ c i * b' i) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have h6 := Submodule.mem_map_of_mem (f := ℓ₀) hmem
    rw [hℓ₀p, Submodule.mem_bot] at h6
    rw [hℓ, LinearMap.smul_apply, h6, smul_zero]
  -- the divisor `(a_{i₀}, b_{i₀}) − (a_{i₀}, −b_{i₀})`
  set zz : Fin m → ℕ → ℤ := fun i k ↦ if i = i₀ then (if k = 0 then 1 else -1) else 0 with hzz
  set G : Fin m → BPoly F := fun i ↦ [[], [c i]] with hG
  have hz : ∀ i k, k < 2 → ℓ (resK (-1 : F) a b' G i k) = zz i k := by
    intro i k hk
    rw [hG, resK_two]
    interval_cases k
    · rw [pow_zero, one_mul]
      by_cases hi : i = i₀
      · subst hi; simp [hzz, hℓx]
      · simp [hzz, hi, hℓo i hi]
    · rw [show c i * ((-1 : F) ^ 1 * b' i) = -(c i * b' i) by ring, map_neg]
      by_cases hi : i = i₀
      · subst hi; simp [hzz, hℓx]
      · simp [hzz, hi, hℓo i hi]
  -- the curve over `F`
  set fL := liftK (K := F) f with hfL
  have hfLp : toPoly fL = (toPoly f).map (algebraMap ℚ F) := toPoly_liftK f
  have hlenL : fL.length = f.length := by simp [hfL, liftK]
  -- no principal multiple: descend to `ℚ[θ]/(M₁)`, where the oracle answered
  have hnt' : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly fL) 2 (fL.length - 1) (ptA 2 a)
      (ptB 2 (-1) b') (mqZ 2 zz) N := by
    intro N hN hP
    set q₀ : Fin (m * 2) := finProdFinEquiv (i₀, 0) with hq₀
    have hmq : ∀ q, mqZ 2 zz q = if q = q₀ then 2 else 0 := by
      intro q
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [mqZ, negZ, fibI_equiv, fibK_equiv, Fin.sum_univ_two, hzz, hq₀,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hi : i = i₀
      · subst hi
        fin_cases k <;> simp
      · simp [hi]
    have hP1 : PrincipalMulN (toPoly fL) 2 (fL.length - 1) (fun _ : Fin 1 ↦ a i₀)
        (fun _ ↦ b' i₀) (fun _ ↦ 2) N := by
      obtain ⟨W, hW0, hWs, hWv⟩ := hP
      have hsum : ∑ q, mqZ 2 zz q = 2 := by
        rw [Finset.sum_congr rfl fun q _ ↦ hmq q, Finset.sum_ite_eq']
        simp
      refine ⟨W, hW0, fun j a' ha' ↦ ?_, fun _ ↦ ?_⟩
      · have h8 := hWs j a' ha'
        rw [hsum] at h8
        simpa using h8
      · have h8 := hWv q₀
        rw [hmq q₀, if_pos rfl] at h8
        simpa [ptA, ptB, hq₀] using h8
    set f1 := liftK (K := NF M1) f with hf1
    have hfe : (toPoly f1).map e = toPoly fL := embG_liftK M1 hδ f
    have hlen1 : fL.length = f1.length := by simp [hfL, hf1, liftK]
    have hP2 : PrincipalMulN ((toPoly f1).map e) 2 (f1.length - 1) (fun _ : Fin 1 ↦ e α)
        (fun _ ↦ e β) (fun _ ↦ 2) N := by
      rw [hfe, ← hlen1, ← hi₀, ← hb'i₀]; exact hP1
    have hβev : β ^ 2 = (toPoly f1).eval α := by
      rw [sq, hβf', hf1, toPoly_liftK, eval_map, aeval_def]
    have hΓ : ∀ _ : Fin 1, ((2 : ℕ) : NF M1) * β ^ (2 - 1) ≠ 0 ∧ β ^ 2 = (toPoly f1).eval α :=
      fun _ ↦ ⟨mul_ne_zero (Nat.cast_ne_zero.mpr two_ne_zero) (by simpa using hβ0), hβev⟩
    have hP3 := principalMulN_descend e (toPoly f1) (by norm_num : 0 < 2) (f1.length - 1)
      (fun _ : Fin 1 ↦ α) (fun _ ↦ β) (fun _ ↦ 2) hΓ N hP2
    unfold pointNonTors at hnt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnt
    obtain ⟨⟨hsq1, hcop1⟩, hor⟩ := hnt
    split at hor
    · rename_i hin
      have hmZ : toPoly M1 = (toPoly (M1.map Rat.num)).map (Int.castRingHom ℚ) :=
        (Kron.polyZ_map M1 (int_of_irredQ hM)).symm
      have hT := torsOracleF_spec (nfRedAt (M := M1) (M1.map Rat.num)) (searchCert f1 2)
        (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR)
        (ptHint M1 f B np maxOrd) (squarefreeCheck_sound hsq1) hcop1
      have h9 := (hT 1 (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 2) (fun _ ↦ ⟨hβ0, hβev⟩)
        (fun _ _ _ ↦ Subsingleton.elim _ _)).2
      have hgl : gammaL (fun _ : Fin 1 ↦ α) (fun _ ↦ β) (fun _ ↦ 2) 1 = [(α, β, 2)] := by
        simp [gammaL]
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

end FrontP

end Sup
