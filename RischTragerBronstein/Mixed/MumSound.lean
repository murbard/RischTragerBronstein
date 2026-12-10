import RischTragerBronstein.Mixed.MumTors

/-!
# Soundness of the Mumford torsion check (a109)

* `pOKF_facts`: at a prime that passes `pOKF`, for any embedding `φ : K → ℚ_p` of a field
  containing the points, the good-reduction data `SupGoodData` (through `supCheckR_spec` with the
  reduction `phiFns φ`), the reduced abscissae of each component are exactly its roots modulo `p`,
  the reduced ordinates are `wₖ(r)`;
* `pOKF_split`: every component splits over `ℚ_p` (the embedding exists);
* **`mumCheck_sound`**: no multiple of the divisor is principal.
-/

open Polynomial CPoly CPoly.Kron EllQuad

namespace Sup.MO

section Aux

lemma map_aevalZ {K S : Type*} [CommRing K] [CommRing S] (φ : K →+* S) (x : K) (P : ℤ[X]) :
    φ (aeval x P) = aeval (φ x) P := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

lemma map_aevalQ {K S : Type*} [Field K] [CharZero K] [Field S] [CharZero S] (φ : K →+* S) (x : K)
    (P : ℚ[X]) : φ (aeval x P) = aeval (φ x) P := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

lemma toPoly_castQ (l : List ℤ) :
    toPoly (l.map fun a : ℤ ↦ (a : ℚ)) = (toPoly l).map (Int.castRingHom ℚ) := by
  induction l with
  | nil => simp [toPoly_nil]
  | cons a l ih => simp [toPoly_cons, ih]

lemma aeval_castQ {K : Type*} [Field K] [CharZero K] (x : K) (l : List ℤ) :
    aeval x (toPoly (l.map fun a : ℤ ↦ (a : ℚ))) = aeval x (toPoly l) := by
  rw [toPoly_castQ, show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]

variable {p : ℕ} [hp : Fact p.Prime]

lemma two_ne_zero_of {hp2 : p ≠ 2} : ((2 : ℕ) : ZMod p) ≠ 0 := by
  intro h0
  have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

local notation "ρp" => IsLocalRing.residue ℤ_[p]

lemma zmod_to_res {r : ℕ} (fZ : ℤ_[p][X]) (fp : CPoly (ZMod p))
    (hf : fZ.map PadicInt.toZMod = toPoly fp) (α β : Fin r → ℤ_[p]) (mu : Fin r → ℕ) (d s : ℕ)
    (h : PrincipalMulN (toPoly fp) 2 d (fun q ↦ PadicInt.toZMod (α q))
      (fun q ↦ PadicInt.toZMod (β q)) mu s) :
    PrincipalMulN (fZ.map ρp) 2 d (fun q ↦ ρp (α q)) (fun q ↦ ρp (β q)) mu s := by
  have hP' := h.map (PadicInt.residueField (p := p)).symm.toRingHom
  have e0 : ∀ z : ℤ_[p], (PadicInt.residueField (p := p)).symm.toRingHom (PadicInt.toZMod z) =
      ρp z := fun z ↦ by
    rw [PadicInt.toZMod_eq_residueField_comp_residue]
    simp
  have e1 : (toPoly fp).map (PadicInt.residueField (p := p)).symm.toRingHom = fZ.map ρp := by
    rw [← hf, Polynomial.map_map]
    congr 1
    ext z
    exact e0 z
  rw [e1] at hP'
  simp only [e0] at hP'
  exact hP'

lemma res_to_zmod {r : ℕ} (fZ : ℤ_[p][X]) (fp : CPoly (ZMod p))
    (hf : fZ.map PadicInt.toZMod = toPoly fp) (α β : Fin r → ℤ_[p]) (mu : Fin r → ℕ) (d s : ℕ)
    (h : PrincipalMulN (fZ.map ρp) 2 d (fun q ↦ ρp (α q)) (fun q ↦ ρp (β q)) mu s) :
    PrincipalMulN (toPoly fp) 2 d (fun q ↦ PadicInt.toZMod (α q))
      (fun q ↦ PadicInt.toZMod (β q)) mu s := by
  have hP' := h.map (PadicInt.residueField (p := p)).toRingHom
  have e0 : ∀ z : ℤ_[p], (PadicInt.residueField (p := p)).toRingHom (ρp z) =
      PadicInt.toZMod z := fun z ↦ by
    rw [PadicInt.toZMod_eq_residueField_comp_residue]
    rfl
  have e1 : (fZ.map ρp).map (PadicInt.residueField (p := p)).toRingHom = toPoly fp := by
    rw [← hf, Polynomial.map_map]
    congr 1
  rw [e1] at hP'
  simp only [e0] at hP'
  exact hP'

end Aux

lemma disj_of_pair {α : Type*} {n : ℕ} {g : ℕ → List α}
    (h : (List.range n).Pairwise (Function.onFun List.Disjoint g)) {a b : ℕ} (ha : a < n)
    (hb : b < n) (hab : a ≠ b) : List.Disjoint (g a) (g b) := by
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · have := List.pairwise_iff_getElem.mp h a b (by simpa) (by simpa) hlt
    simpa [Function.onFun] using this
  · have := List.pairwise_iff_getElem.mp h b a (by simpa) (by simpa) hlt
    simp only [Function.onFun, List.getElem_range] at this
    exact this.symm

section Facts

variable {p : ℕ} [hp : Fact p.Prime]

/-- What `pOKF` says about one component. -/
lemma pOKF_comp {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pOKF p f cs P = true) (k : ℕ)
    (hk : k < cs.length) :
    ((((compU cs k).getD ((compU cs k).length - 1) 0 : ℤ) : ZMod p) ≠ 0) ∧
      (P.rts.getD k []).length + 1 = (compU cs k).length ∧ Jac.pIntL p (compW cs k) = true ∧
      ∀ r ∈ rzP p P.rts k, evalC (uP p cs k) r = 0 ∧ evalC (CPoly.deriv (uP p cs k)) r ≠ 0 ∧
        evalC (wP p cs k) r ≠ 0 ∧ r ∉ castN p P.xs := by
  unfold pOKF at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h12 := h.1.1.1.1.2 k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, Bool.not_eq_true'] at h12
  obtain ⟨⟨⟨hlc, hlen⟩, hint⟩, hr⟩ := h12
  refine ⟨hlc, hlen, hint, fun r hr' ↦ ?_⟩
  have := hr r hr'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, h3, fun hm ↦ ?_⟩
  rw [List.contains_iff_mem.mpr hm] at h4
  cases h4

lemma pOKF_nodup {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pOKF p f cs P = true) :
    ((List.range cs.length).flatMap (rzP p P.rts)).Nodup := by
  unfold pOKF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

lemma pOKF_base {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pOKF p f cs P = true) :
    p ≠ 2 ∧ Jac.pIntL p f = true ∧ Jac.ratMod p (f.getD (f.length - 1) 0) ≠ 0 ∧
      squarefreeCheck (f.map (Jac.ratMod p)) = true ∧ f.length - 1 - 1 ≤ 2 * P.xs.length ∧
      (P.z0 : ZMod p) ^ 2 = 1 ∧ (P.z0 : ZMod p) ≠ 1 ∧ P.ys.length = P.xs.length ∧
      (∀ i < P.xs.length, (castN p P.ys).getD i 0 ^ 2 =
        evalC (f.map (Jac.ratMod p)) ((castN p P.xs).getD i 0) ∧ (castN p P.ys).getD i 0 ≠ 0) ∧
      (castN p P.xs).Nodup ∧
      nsCheckZ p (f.length - 1) 2 P.xs.length (castN p P.xs) (castN p P.ys) (P.z0 : ZMod p)
        (P.lam.map (castN p)) = true ∧ 1 ≤ P.m ∧
      branchOK p cs P.rts (castN p P.V) = true ∧
      posTest (f.map (Jac.ratMod p)) (UP p cs P.rts P.m) (castN p P.V) (castN p P.A)
        (castN p P.B) (castN p P.Q1) (castN p P.Q2) (P.m * totM cs P.rts) (f.length - 1) =
        true := by
  unfold pOKF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, -⟩, -⟩, h14⟩,
    h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i hi ↦ h9 i hi, h10, h11, h14, h15, h16⟩

/-- **Every component splits over `ℚ_p`.** -/
lemma pOKF_split {f : CPoly ℚ} {cs : List MComp} {P : MPrime} (h : pOKF p f cs P = true) (k : ℕ)
    (hk : k < cs.length) : ((toPoly (compU cs k)).map (algebraMap ℤ ℚ_[p])).Splits := by
  obtain ⟨hlc, hlen, -, hr⟩ := pOKF_comp h k hk
  have hnd := (List.nodup_flatMap.mp (pOKF_nodup h)).1 k (List.mem_range.mpr hk)
  exact (comp_lifts (compU cs k) (P.rts.getD k []) hlc hlen hnd
    (fun r hr' ↦ ⟨(hr _ (List.mem_map_of_mem hr')).1, (hr _ (List.mem_map_of_mem hr')).2.1⟩)).2.2

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxHeartbeats 8000000 in
/-- **The good-reduction data at a prime that passes `pOKF`.** -/
theorem pOKF_facts (f : CPoly ℚ) (cs : List MComp) (P : MPrime) (h : pOKF p f cs P = true)
    (hf1 : 1 < f.length)
    (hmum : ∀ k < cs.length, toPoly ((compU cs k).map fun a : ℤ ↦ (a : ℚ)) ∣
      toPoly (compW cs k) ^ 2 - toPoly f)
    (φ : K →+* ℚ_[p]) {r : ℕ} (αK : Fin r → K) (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length)
    (hα : Function.Injective αK) (hu : ∀ q, aeval (αK q) (toPoly (compU cs (κ q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ q = k).card = (compU cs k).length - 1) :
    ∃ D : SupGoodData p φ (toPoly (liftK (K := K) f)) 2 αK
        (fun q ↦ aeval (αK q) (toPoly (compW cs (κ q)))),
      D.f.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod p)) ∧
      (∀ q, PadicInt.toZMod (D.β q) = evalC (wP p cs (κ q)) (PadicInt.toZMod (D.α q))) ∧
      (Function.Injective fun q ↦ PadicInt.toZMod (D.α q)) ∧
      (∀ k < cs.length, (rzP p P.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image
        (fun q ↦ PadicInt.toZMod (D.α q)) = (rzP p P.rts k).toFinset) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -⟩ := pOKF_base h
  have hnodup := List.nodup_flatMap.mp (pOKF_nodup h)
  have hnd : ∀ k < cs.length, (rzP p P.rts k).Nodup := fun k hk ↦
    hnodup.1 k (List.mem_range.mpr hk)
  have hlifts := fun k (hk : k < cs.length) ↦
    comp_lifts (compU cs k) (P.rts.getD k []) (pOKF_comp h k hk).1 (pOKF_comp h k hk).2.1
      (hnd k hk) (fun r hr' ↦ ⟨((pOKF_comp h k hk).2.2.2 _ (List.mem_map_of_mem hr')).1,
        ((pOKF_comp h k hk).2.2.2 _ (List.mem_map_of_mem hr')).2.1⟩)
  -- the lifts of the abscissae
  have hroot : ∀ q, aeval (φ (αK q)) (toPoly (compU cs (κ q))) = 0 := fun q ↦ by
    rw [← map_aevalZ, hu q, map_zero]
  have hz : ∀ q, ∃ z : ℤ_[p], φ (αK q) = z ∧ PadicInt.toZMod z ∈ rzP p P.rts (κ q) :=
    fun q ↦ (hlifts (κ q) (hκ q)).1 _ (hroot q)
  choose z hzφ hzr using hz
  have hzroot : ∀ q, aeval ((z q : ℤ_[p]) : ℚ_[p]) (toPoly (compU cs (κ q))) = 0 := fun q ↦ by
    rw [← hzφ]; exact hroot q
  -- the ordinates
  have hW : ∀ q, ∃ w : ℤ_[p], aeval ((z q : ℤ_[p]) : ℚ_[p]) (toPoly (compW cs (κ q))) = w ∧
      PadicInt.toZMod w = evalC (wP p cs (κ q)) (PadicInt.toZMod (z q)) := fun q ↦
    lift_eval _ (pOKF_comp h (κ q) (hκ q)).2.2.1 (z q)
  choose W hWe hWr using hW
  set βK : Fin r → K := fun q ↦ aeval (αK q) (toPoly (compW cs (κ q))) with hβK
  have hβφ : ∀ q, φ (βK q) = W q := fun q ↦ by
    rw [hβK]; simp only; rw [map_aevalQ, hzφ, hWe]
  set R := phiFns (p := p) φ with hR
  have hRα : ∀ q, R.ok (αK q) = true ∧ R.red (αK q) = PadicInt.toZMod (z q) := fun q ↦
    phiFns_of φ (hzφ q)
  have hRβ : ∀ q, R.ok (βK q) = true ∧ R.red (βK q) = PadicInt.toZMod (W q) := fun q ↦
    phiFns_of φ (hβφ q)
  -- rational coefficients
  have hpint : ∀ a ∈ f, a.den % p ≠ 0 := by simpa [Jac.pIntL] using h2
  have hrat : ∀ a : ℚ, a.den % p ≠ 0 → R.ok (a : K) = true ∧ R.red (a : K) = Jac.ratMod p a := by
    intro a ha
    obtain ⟨w, hw, hwr⟩ := Jac.exists_lift_rat (p := p) ha
    have : φ (a : K) = w := by rw [map_ratCast, hw]
    rw [← hwr]
    exact phiFns_of φ this
  have hfmap : (liftK (K := K) f).map R.red = f.map (Jac.ratMod p) := by
    rw [liftK, List.map_map]
    apply List.map_congr_left
    intro a ha
    exact (hrat a (hpint a ha)).2
  have hlenK : (liftK (K := K) f).length = f.length := by simp [liftK]
  -- the residues are injective
  have hinj : Function.Injective fun q ↦ PadicInt.toZMod (z q) := by
    intro q q' hqq
    simp only at hqq
    by_cases hk : κ q = κ q'
    · have hz' : aeval ((z q' : ℤ_[p]) : ℚ_[p]) (toPoly (compU cs (κ q))) = 0 := by
        rw [hk]; exact hzroot q'
      have : z q = z q' := (hlifts (κ q) (hκ q)).2.1 _ _ (hzroot q) hz' hqq
      apply hα
      apply φ.injective
      rw [hzφ, hzφ, this]
    · exfalso
      have hdis := disj_of_pair hnodup.2 (hκ q) (hκ q') hk
      exact hdis (hzr q) (by rw [hqq]; exact hzr q')
  -- the good-reduction conditions
  have hsc : supCheckR p R (liftK (K := K) f) 2 P.xs.length αK βK (castN p P.xs) (castN p P.ys)
      (P.z0 : ZMod p) (P.lam.map (castN p)) := by
    refine ⟨le_refl 2, two_ne_zero_of (hp2 := h1), by omega, ?_, ?_, ?_, ?_, h6, ?_, ?_, ?_, ?_,
      h10, fun q ↦ ?_, fun q q' ↦ ?_, fun q q' hne he ↦ absurd (hα he) hne, ?_⟩
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact (hrat a (hpint a ha)).1
    · have e : (liftK (K := K) f).getD ((liftK (K := K) f).length - 1) 0 =
          ((f.getD (f.length - 1) 0 : ℚ) : K) := by
        rw [hlenK, List.getD_eq_getElem _ _ (by rw [hlenK]; omega),
          List.getD_eq_getElem _ _ (by omega)]
        simp [liftK]
      have hmem : f.getD (f.length - 1) 0 ∈ f := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rw [e, (hrat _ (hpint _ hmem)).2]
      exact h3
    · rw [hlenK]; omega
    · rw [hfmap]; exact h4
    · intro l hl hl0
      have : l = 1 := by simp at hl; omega
      subst this
      rw [pow_one]; exact h7
    · simp [castN]
    · simp [castN, h8]
    · intro i hi
      rw [hfmap]
      exact h9 i (List.mem_range.mp hi)
    · obtain ⟨-, -, -, hr⟩ := pOKF_comp h (κ q) (hκ q)
      obtain ⟨-, -, hw0, hxs⟩ := hr _ (hzr q)
      refine ⟨(hRα q).1, (hRβ q).1, by rw [(hRβ q).2, hWr]; exact hw0, ?_, fun x hx ↦ ?_⟩
      · rw [aeval_liftK_evalC]
        obtain ⟨G, hG⟩ := hmum (κ q) (hκ q)
        have := congrArg (aeval (αK q)) hG
        rw [map_sub, map_pow, map_mul, aeval_castQ, hu q, zero_mul, sub_eq_zero] at this
        exact this
      · rw [(hRα q).2]
        intro he
        exact hxs (he ▸ hx)
    · by_cases hqq : q = q'
      · left; rw [hqq]
      · right
        rw [(hRα q).2, (hRα q').2]
        exact fun he ↦ hqq (hinj he)
    · rw [hlenK]; exact h11
  obtain ⟨D, hDf, hDα, hDβ⟩ := supCheckR_spec R φ (phiFns_valid φ) hsc
  have hDα' : ∀ q, PadicInt.toZMod (D.α q) = PadicInt.toZMod (z q) := fun q ↦ by
    rw [hDα, (hRα q).2]
  refine ⟨D, by rw [hDf, hfmap], fun q ↦ ?_, ?_, hnd, fun k hk ↦ ?_⟩
  · rw [hDβ, (hRβ q).2, hWr, hDα']
  · intro q q' hqq
    simp only [hDα'] at hqq
    exact hinj hqq
  · have hinjD : Function.Injective fun q ↦ PadicInt.toZMod (D.α q) := by
      intro q q' hqq
      simp only [hDα'] at hqq
      exact hinj hqq
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset, hDα', ← (Finset.mem_filter.mp hq).2]
      exact hzr q
    · rw [Finset.card_image_of_injective _ hinjD, hcard k hk, List.toFinset_card_of_nodup (hnd k hk)]
      have := (pOKF_comp h k hk).2.1
      simp only [rzP, castN, List.length_map]
      omega

end Facts

section Main

/-- The family over `ℤ_p` reduced: the Mumford product and the sum of the multiplicities. -/
lemma fam_U {p : ℕ} [Fact p.Prime] {r : ℕ} (cs : List MComp) (rts : List (List ℕ))
    (a : Fin r → ZMod p) (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length)
    (hnd : ∀ k < cs.length, (rzP p rts k).Nodup)
    (himg : ∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image a = (rzP p rts k).toFinset)
    (hinj : Function.Injective a) (e : ℕ) :
    ∏ q, (X - C (a q)) ^ (e * compM cs (κ q)) = toPoly (UP p cs rts e) ∧
      ∑ q, compM cs (κ q) = totM cs rts := by
  classical
  refine ⟨?_, ?_⟩
  · rw [UP, toPoly_umod]
    exact prod_fibres a κ hκ (rzP p rts) hnd himg hinj
      (fun k x ↦ (X - C x) ^ (e * compM cs k))
  · rw [sum_fibres a κ hκ (rzP p rts) hnd himg hinj (compM cs), totM]
    simp [rzP, castN]

lemma branch_eval {p : ℕ} [Fact p.Prime] {cs : List MComp} {rts : List (List ℕ)}
    {V : CPoly (ZMod p)} (h : branchOK p cs rts V = true) {k : ℕ} (hk : k < cs.length)
    {x : ZMod p} (hx : x ∈ rzP p rts k) : (toPoly V).eval x = evalC (wP p cs k) x := by
  unfold branchOK at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [← evalC_eq]
  exact h k hk x hx

set_option maxHeartbeats 16000000 in
/-- **No multiple of the divisor of the components is principal.** -/
theorem mumCheck_sound {F : Type*} [Field F] [CharZero F] (f : CPoly ℚ) (cs : List MComp)
    (Pp Pq : MPrime) (Vt : List ℕ) (h : mumCheck f cs Pp Pq Vt = true) {r : ℕ} (α : Fin r → F)
    (κ : Fin r → ℕ) (hκ : ∀ q, κ q < cs.length) (hα : Function.Injective α)
    (hu : ∀ q, aeval (α q) (toPoly (compU cs (κ q))) = 0)
    (hcard : ∀ k < cs.length,
      (Finset.univ.filter fun q ↦ κ q = k).card = (compU cs k).length - 1) :
    ∀ N, 1 ≤ N → ¬ PrincipalMulN ((toPoly f).map (algebraMap ℚ F)) 2 (f.length - 1) α
      (fun q ↦ aeval (α q) (toPoly (compW cs (κ q)))) (fun q ↦ compM cs (κ q)) N := by
  classical
  intro N hN hPN
  unfold mumCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsq, hlen⟩, hlc⟩, hodd⟩, hmumc⟩, hpq⟩, hokp⟩, hokq⟩, hneg⟩ := h
  have hpp : Pp.p.Prime := by
    unfold pOK at hokp; split_ifs at hokp with hp; exact hp
  have hqp : Pq.p.Prime := by
    unfold pOK at hokq; split_ifs at hokq with hq; exact hq
  have : Fact Pp.p.Prime := ⟨hpp⟩
  have : Fact Pq.p.Prime := ⟨hqp⟩
  have hokp' : pOKF Pp.p f cs Pp = true := by unfold pOK at hokp; rwa [dif_pos hpp] at hokp
  have hokq' : pOKF Pq.p f cs Pq = true := by unfold pOK at hokq; rwa [dif_pos hqp] at hokq
  have hneg' : isZero (divMod (sub (mul (castN Pp.p Vt) (castN Pp.p Vt))
      (f.map (Jac.ratMod Pp.p))) (UP Pp.p cs Pp.rts (tOf Pp Pq))).2 = true ∧
      branchOK Pp.p cs Pp.rts (castN Pp.p Vt) = true ∧
      negTest (UP Pp.p cs Pp.rts (tOf Pp Pq)) (castN Pp.p Vt) (tOf Pp Pq * totM cs Pp.rts)
        (f.length - 1) = true := by
    unfold negOK at hneg
    rw [dif_pos hpp] at hneg
    simp only [Bool.and_eq_true] at hneg
    exact ⟨hneg.1.1, hneg.1.2, hneg.2⟩
  have hmum : ∀ k < cs.length, toPoly ((compU cs k).map fun a : ℤ ↦ (a : ℚ)) ∣
      toPoly (compW cs k) ^ 2 - toPoly f := fun k hk ↦ by
    have := dvd_of_rem (hmumc k hk)
    rwa [toPoly_sub, toPoly_mul, ← sq] at this
  -- the field of the points and its embeddings
  set K := IntermediateField.adjoin ℚ (Set.range α) with hK
  have hαK : ∀ q, α q ∈ K := fun q ↦ IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩
  set αK : Fin r → K := fun q ↦ ⟨α q, hαK q⟩ with hαKdef
  have hαKinj : Function.Injective αK := fun q q' he ↦ hα (congrArg Subtype.val he)
  have huK : ∀ q, aeval (αK q) (toPoly (compU cs (κ q))) = 0 := fun q ↦ by
    apply (K.val : K →+* F).injective
    rw [map_aevalZ, map_zero]
    exact hu q
  have hemb : ∀ (P : MPrime) [Fact P.p.Prime], pOKF P.p f cs P = true →
      Nonempty (K →ₐ[ℚ] ℚ_[P.p]) := by
    intro P _ hok
    refine IntermediateField.nonempty_algHom_adjoin_of_splits ?_
    rintro s ⟨q, rfl⟩
    have hk := hκ q
    obtain ⟨hlc', -⟩ := pOKF_comp hok (κ q) hk
    set uQ := toPoly ((compU cs (κ q)).map fun a : ℤ ↦ (a : ℚ)) with huQ
    have huQ0 : uQ ≠ 0 := by
      intro h0
      apply hlc'
      have : ((compU cs (κ q)).getD ((compU cs (κ q)).length - 1) 0 : ℤ) = 0 := by
        have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff ((compU cs (κ q)).length - 1)) h0
        simp only [huQ, toPoly_castQ, coeff_map, coeff_zero, coeff_toPoly] at h1
        simpa using h1
      rw [this, Int.cast_zero]
    have hroot : aeval (α q) uQ = 0 := by rw [huQ, aeval_castQ]; exact hu q
    refine ⟨IsAlgebraic.isIntegral ⟨uQ, huQ0, hroot⟩, ?_⟩
    have hsp := pOKF_split hok (κ q) hk
    have e : uQ.map (algebraMap ℚ ℚ_[P.p]) = (toPoly (compU cs (κ q))).map (algebraMap ℤ ℚ_[P.p]) := by
      rw [huQ, toPoly_castQ, Polynomial.map_map]
      congr 1
    exact Splits.of_dvd (by rw [e]; exact hsp)
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[P.p]).injective).mpr huQ0)
      (Polynomial.map_dvd _ (minpoly.dvd ℚ (α q) hroot))
  obtain ⟨φp'⟩ := hemb Pp hokp'
  obtain ⟨φq'⟩ := hemb Pq hokq'
  set φp : K →+* ℚ_[Pp.p] := φp'.toRingHom with hφp
  set φq : K →+* ℚ_[Pq.p] := φq'.toRingHom with hφq
  set βK : Fin r → K := fun q ↦ aeval (αK q) (toPoly (compW cs (κ q))) with hβK
  set fK : K[X] := toPoly (liftK (K := K) f) with hfK
  set mu : Fin r → ℕ := fun q ↦ compM cs (κ q) with hmu
  obtain ⟨Dp, hDpf, hDpβ, hDpinj, hDpnd, hDpimg⟩ : ∃ D : SupGoodData Pp.p φp fK 2 αK βK,
      D.f.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod Pp.p)) ∧
      (∀ q, PadicInt.toZMod (D.β q) = evalC (wP Pp.p cs (κ q)) (PadicInt.toZMod (D.α q))) ∧
      (Function.Injective fun q ↦ PadicInt.toZMod (D.α q)) ∧
      (∀ k < cs.length, (rzP Pp.p Pp.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image
        (fun q ↦ PadicInt.toZMod (D.α q)) = (rzP Pp.p Pp.rts k).toFinset) :=
    pOKF_facts f cs Pp hokp' hlen hmum φp αK κ hκ hαKinj huK hcard
  obtain ⟨Dq, hDqf, hDqβ, hDqinj, hDqnd, hDqimg⟩ : ∃ D : SupGoodData Pq.p φq fK 2 αK βK,
      D.f.map PadicInt.toZMod = toPoly (f.map (Jac.ratMod Pq.p)) ∧
      (∀ q, PadicInt.toZMod (D.β q) = evalC (wP Pq.p cs (κ q)) (PadicInt.toZMod (D.α q))) ∧
      (Function.Injective fun q ↦ PadicInt.toZMod (D.α q)) ∧
      (∀ k < cs.length, (rzP Pq.p Pq.rts k).Nodup) ∧
      (∀ k < cs.length, (Finset.univ.filter fun q ↦ κ q = k).image
        (fun q ↦ PadicInt.toZMod (D.α q)) = (rzP Pq.p Pq.rts k).toFinset) :=
    pOKF_facts f cs Pq hokq' hlen hmum φq αK κ hκ hαKinj huK hcard
  have hfKmap : fK = (toPoly f).map (algebraMap ℚ K) := toPoly_liftK f
  have hdeg : fK.natDegree = f.length - 1 := by
    rw [hfKmap, natDegree_map]; exact natDegree_of_last hlc
  have hsqK : Squarefree fK := by
    rw [hfKmap]
    exact ((PerfectField.separable_iff_squarefree.mpr (squarefreeCheck_sound hsq)).map).squarefree
  have hd : 0 < fK.natDegree := by rw [hdeg]; omega
  have hcop : Nat.Coprime 2 fK.natDegree := by
    rw [hdeg, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hodd
  have hβ0 : ∀ q, βK q ≠ 0 := fun q h0 ↦ by
    have := Dp.hβmap q
    rw [h0, map_zero] at this
    exact (Dp.hβu q).ne_zero
      ((IsFractionRing.injective ℤ_[Pp.p] ℚ_[Pp.p]) (by rw [← this, map_zero]))
  have hβf : ∀ q, βK q ^ 2 = fK.eval (αK q) := fun q ↦ by
    rw [hfKmap, eval_map, ← aeval_def]
    obtain ⟨G, hG⟩ := hmum (κ q) (hκ q)
    have := congrArg (aeval (αK q)) hG
    rw [map_sub, map_pow, map_mul, aeval_castQ, huK q, zero_mul, sub_eq_zero] at this
    exact this
  have hΓK : ∀ q, ((2 : ℕ) : K) * βK q ^ (2 - 1) ≠ 0 ∧ βK q ^ 2 = fK.eval (αK q) := fun q ↦
    ⟨by simp [hβ0 q], hβf q⟩
  have hP : Function.Injective fun q ↦ (αK q, βK q) := fun q q' he ↦
    hαKinj (congrArg Prod.fst he)
  have hnK : ((2 : ℕ) : K) ≠ 0 := by norm_num
  -- descend to `K`
  have hPK : PrincipalMulN fK 2 fK.natDegree αK βK mu N := by
    rw [hdeg]
    refine principalMulN_descend (K.val : K →+* F) fK (by norm_num) _ αK βK mu hΓK N ?_
    have e1 : fK.map (K.val : K →+* F) = (toPoly f).map (algebraMap ℚ F) := by
      rw [hfKmap, Polynomial.map_map]
      congr 1
    have e2 : (fun q ↦ (K.val : K →+* F) (βK q)) =
        fun q ↦ aeval (α q) (toPoly (compW cs (κ q))) := funext fun q ↦ by
      rw [hβK]; simp only; rw [map_aevalQ]; rfl
    rw [e1, e2]
    exact hPN
  -- the reduced families
  set ap : Fin r → ZMod Pp.p := fun q ↦ PadicInt.toZMod (Dp.α q) with hap
  set bp : Fin r → ZMod Pp.p := fun q ↦ PadicInt.toZMod (Dp.β q) with hbp
  set aq : Fin r → ZMod Pq.p := fun q ↦ PadicInt.toZMod (Dq.α q) with haq
  set bq : Fin r → ZMod Pq.p := fun q ↦ PadicInt.toZMod (Dq.β q) with hbq
  have hmemp : ∀ q, ap q ∈ rzP Pp.p Pp.rts (κ q) := fun q ↦ by
    have : PadicInt.toZMod (Dp.α q) ∈ (Finset.univ.filter fun q' ↦ κ q' = κ q).image
        (fun q ↦ PadicInt.toZMod (Dp.α q)) := Finset.mem_image_of_mem _ (by simp)
    rw [hDpimg (κ q) (hκ q), List.mem_toFinset] at this
    exact this
  have hmemq : ∀ q, aq q ∈ rzP Pq.p Pq.rts (κ q) := fun q ↦ by
    have : PadicInt.toZMod (Dq.α q) ∈ (Finset.univ.filter fun q' ↦ κ q' = κ q).image
        (fun q ↦ PadicInt.toZMod (Dq.α q)) := Finset.mem_image_of_mem _ (by simp)
    rw [hDqimg (κ q) (hκ q), List.mem_toFinset] at this
    exact this
  obtain ⟨hp2, -, -, -, -, -, -, -, -, -, -, hm1p, hbrp, hposp⟩ := pOKF_base hokp'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hm1q, hbrq, hposq⟩ := pOKF_base hokq'
  have hmp : PrincipalMulN (toPoly (f.map (Jac.ratMod Pp.p))) 2 (f.length - 1) ap bp mu Pp.m := by
    obtain ⟨hU, hS⟩ := fam_U cs Pp.rts ap κ hκ hDpnd hDpimg hDpinj Pp.m
    refine principal_of_posTest _ ap bp mu Pp.m (f.length - 1) _ _ _ _ _ _ hU (fun q ↦ ?_)
      (by rw [hS]; exact hposp)
    rw [branch_eval hbrp (hκ q) (hmemp q), hbp]
    exact (hDpβ q).symm
  have hmq : PrincipalMulN (toPoly (f.map (Jac.ratMod Pq.p))) 2 (f.length - 1) aq bq mu Pq.m := by
    obtain ⟨hU, hS⟩ := fam_U cs Pq.rts aq κ hκ hDqnd hDqimg hDqinj Pq.m
    refine principal_of_posTest _ aq bq mu Pq.m (f.length - 1) _ _ _ _ _ _ hU (fun q ↦ ?_)
      (by rw [hS]; exact hposq)
    rw [branch_eval hbrq (hκ q) (hmemq q), hbq]
    exact (hDqβ q).symm
  have hmp' := zmod_to_res Dp.f _ hDpf Dp.α Dp.β mu _ _ hmp
  have hmq' := zmod_to_res Dq.f _ hDqf Dq.α Dq.β mu _ _ hmq
  rw [← hdeg] at hmp' hmq'
  have h1 := principal_at_prime_N φp fK (by norm_num) hsqK hd hcop αK βK mu hΓK Dp Pp.m hmp' hN hPK
  have h2 := principal_at_prime_N φq fK (by norm_num) hsqK hd hcop αK βK mu hΓK Dq Pq.m hmq' hN hPK
  have hg := PrincipalMulN.gcd fK (by norm_num) hsqK hd hcop hnK αK βK mu hP hβ0 hβf h1 h2
  have hmain : PrincipalMulN fK 2 fK.natDegree αK βK mu (tOf Pp Pq) :=
    PrincipalMulN.of_dvd fK (by norm_num) hsqK hd hcop hnK αK βK mu hP hβ0 hβf
      (gcd_dvd_gcd_pow hpp hqp hpq (by omega) (by omega) _ _) hg
  -- its reduction modulo `p` is principal: the negative test forbids it
  have hred := hmain.map φp
  have e1 : (fun q ↦ φp (αK q)) = fun q ↦ algebraMap ℤ_[Pp.p] ℚ_[Pp.p] (Dp.α q) :=
    funext Dp.hαmap
  have e2 : (fun q ↦ φp (βK q)) = fun q ↦ algebraMap ℤ_[Pp.p] ℚ_[Pp.p] (Dp.β q) :=
    funext Dp.hβmap
  rw [Dp.hfmap, e1, e2] at hred
  have hres := MR.principal_reduce Dp.f (by norm_num) Dp.hnu Dp.α Dp.β mu Dp.hβu Dp.hβf hred
  have hz := res_to_zmod Dp.f _ hDpf Dp.α Dp.β mu _ _ hres
  obtain ⟨hU, hS⟩ := fam_U cs Pp.rts ap κ hκ hDpnd hDpimg hDpinj (tOf Pp Pq)
  refine not_principal_of_negTest _ ap bp mu (tOf Pp Pq) fK.natDegree _ _ hDpinj (fun q ↦ ?_) hU
    hneg'.1 (fun q ↦ ?_) (by rw [hS, hdeg]; exact hneg'.2.2) hz
  · have h2ne : (2 : ZMod Pp.p) ≠ 0 := by
      have := two_ne_zero_of (p := Pp.p) (hp2 := hp2)
      exact_mod_cast this
    refine mul_ne_zero h2ne ?_
    rw [hbp]
    simp only
    rw [hDpβ q]
    exact ((pOKF_comp hokp' (κ q) (hκ q)).2.2.2 _ (hmemp q)).2.2.1
  · rw [branch_eval hneg'.2.1 (hκ q) (hmemp q), hbp]
    exact (hDpβ q).symm

end Main

end Sup.MO
