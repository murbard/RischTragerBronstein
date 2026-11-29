import RischTragerBronstein.Mixed.KYRelNeg

/-!
# Without a relation the integral is not elementary (the tower level)

`ky_rel_neg`: for accepted data with `A(0) = κ/zⁿ` and `γ₀ⁿ = κ`, if some component `D_f` has no
relation with the fibre over `t = 0` (`∀ N ≥ 1, ∀ a, N D_f + ∑ aₖ (0, ζᵏγ₀/z)` is not principal up
to `∞`), then `∫ B(t) θʲ / (tᵏ ∏ (t − c_q) Aˡ)` is not elementary. Together with
`kyDecideRL_decides`: in the Mordell–Weil case the decision is complete except for the
certification of the independence of `D_f` from the classes over `t = 0`.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

/-- Scaling the multiplicities instead of the multiple. -/
lemma principalMulN_smul1 {F : Type*} [CommRing F] {f : F[X]} {n d r : ℕ} {α β : Fin r → F}
    {mq : Fin r → ℕ} {s : ℕ} (h : PrincipalMulN f n d α β mq s) :
    PrincipalMulN f n d α β (fun i ↦ s * mq i) 1 := by
  obtain ⟨W, hW0, hWs, hWv⟩ := h
  refine ⟨W, hW0, fun i a h ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hWs i a h
    exact ⟨h1, by rw [one_mul, ← Finset.mul_sum]; exact h2⟩
  · rw [one_mul]; exact hWv q

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 16000000 in
open Classical in
/-- **No relation, no elementary integral** (in a realization containing the constants). -/
theorem ky_rel_neg_core (m : ℕ) (hTr : T.Tr (m + 1)) (A : GPoly (LC m))
    (hsq : Squarefree (GPoly.toPoly (T.MP m hTr.of_succ) A))
    (hdegA : 0 < (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (n : ℕ) (hn : 0 < n) (hcopA : Nat.Coprime n (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (θ : L) (hθ : θ ^ n = T.evP m A) (hM : T.MixHyp (m + 1)) (hmn : m < T.n)
    {g : LC m} (hk : ks m = .exp g) (j : ℕ) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    (ρ : T.F m) (hρ : aeval ρ (toPoly M) = 0) (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (hζ : IsPrimitiveRoot (aeval ρ (toPoly zN)) n)
    (hok : kxOK Fc ks m A B kt l cs = true) (hc : kyConst Fc ks m n j g A B kt l cs = true)
    (hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (z : LC m) (κ : ℚ) (hZ0 : (T.MP m hTr.of_succ).sem z ≠ 0)
    (hzκ : (T.MP m hTr.of_succ).sem z ^ n * (T.MP m hTr.of_succ).sem (A.getD 0 (MO Fc ks m).zero) =
      (κ : T.F m)) (hκ0 : κ ≠ 0) (g0 : CPoly ℚ) (hg0 : powQ M g0 n = NFK.norm M [κ])
    (f0 : ℕ) (hf0 : f0 ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)))
    (hnorel : ∀ N av, 1 ≤ N →
      ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
        (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
        (kyRMult m n j M cs zN gs f0 N av) 1)
    {ι : Type*} (sI : Finset ι) (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i)) : False := by
  classical
  have hTm : T.Tr m := hTr.of_succ
  set K := AlgebraicClosure (T.F m)
  set comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length) with hcomps
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kyFieldOK_spec hF
  have hmin : ∀ P : ℚ[X], P ≠ 0 → P.degree < (toPoly M).degree → aeval ρ P ≠ 0 :=
    hmin_of_irr M ρ hρ (K := KF Fc m) (by rw [← toPoly_liftQ]; exact Fact.out)
  have hok' := T.kxOK_spec m hTm A B kt l cs hok
  have hD0 : ∀ q < cs.length, (T.MP m hTm).sem (kxD Fc ks m g cs q) ≠ 0 := fun q hq ↦
    T.kxD_ne m hM hk cs q (hok'.2 q hq).1
  obtain ⟨-, hβf, hresf⟩ := T.ky_points m hTm n j hn hjc g A B kt l cs M ρ hρ zN gs hok hc hF hmin hD0
  set ψ := T.psiNFM m hTm M ρ hρ with hψ
  have hx := T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk
  obtain ⟨hb, hbm, hDR, hDoff, hbP⟩ := T.ky_data m hTr A hsq hdegA n hn θ hθ B kt l cs j
  set cq : Fin cs.length → T.F m := fun q ↦ (T.MP m hTm).sem (kqC Fc ks m cs q) with hcq
  set βq : Fin cs.length → T.F m := fun q ↦ ψ (kyBeta Fc ks m n j M g A B kt l cs gs q) with hβq
  set ν : Fin comps.length → T.F m := fun t ↦ ρ ^ comps[(t : ℕ)] with hν
  set rr : Fin cs.length → ℕ → Fin comps.length → ℚ := fun q kk t ↦
    kyR n j M zN gs comps[(t : ℕ)] (q * n + kk % n) with hrr
  have hc0 : ∀ q : Fin cs.length, cq q ≠ 0 := fun q ↦ (hok'.2 q q.2).1
  have hRne : ∀ q : Fin cs.length, (X ^ kt * GPoly.toPoly (T.MP m hTm)
      (prodLinG Fc ks m (cs.eraseIdx q))).eval (cq q) ≠ 0 := fun q ↦ T.kx_Rne m hTm A B kt l cs hok q
  have hβq' : ∀ q : Fin cs.length, βq q ≠ 0 ∧ βq q ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = (T.krS m hTr A hsq hdegA n hn θ hθ).p.eval (cq q) := fun q ↦ hβf q q.2
  have hMne : M ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
  have hMdeg : (toPoly M).natDegree = M.length - 1 := by
    have := CPoly.length_trim (p := M) (by rw [htrim]; exact hMne)
    rw [htrim] at this; omega
  have hres : ∀ (q : Fin cs.length) (kk : ℕ), (GPoly.toPoly (T.MP m hTm) B).eval (cq q) *
      (aeval ρ (toPoly zN) ^ kk * βq q) ^ j =
      (∑ t, (rr q kk t : T.F m) * ν t) * (((T.val m g)′ * cq q - (cq q)′) *
        (X ^ kt * GPoly.toPoly (T.MP m hTm) (prodLinG Fc ks m (cs.eraseIdx q)) *
          (T.krS m hTr A hsq hdegA n hn θ hθ).p ^ l).eval (cq q)) := by
    intro q kk
    have h1 := hresf q q.2 kk
    have hi : (q : ℕ) * n + kk % n < cs.length * n := by
      have := Nat.mod_lt kk hn
      nlinarith [q.2]
    rw [hMdeg, ky_res_comps n j M zN gs cs.length (fun f ↦ (ρ : T.F m) ^ f) _ hi] at h1
    rw [h1, T.sem_kxD m hTm, T.sem_kxR m hTm, T.sem_eq_val m hTm g]
    simp only [hrr, hν, hcq]
    congr 1
    have hSp : (T.krS m hTr A hsq hdegA n hn θ hθ).p = GPoly.toPoly (T.MP m hTm) A := rfl
    rw [hSp]
    simp only [eval_mul, eval_pow, eval_X]
    ring
  -- the independence of the coordinates
  have hnd : comps.Nodup := (List.nodup_range).filter _
  have hlt : ∀ t : Fin comps.length, comps[(t : ℕ)] < (toPoly M).natDegree := fun t ↦ by
    have := List.mem_filter.mp (List.getElem_mem t.2)
    rw [hMdeg]; exact List.mem_range.mp this.1
  have hνi : ∀ tt : Fin comps.length → ℚ, ∑ e, (tt e : T.F m) * ν e = 0 → ∀ e, tt e = 0 := by
    intro tt htt e
    set t' : ℕ → ℚ := fun f ↦ ∑ e' : Fin comps.length, if comps[(e' : ℕ)] = f then tt e' else 0
      with ht'
    have hsum : ∑ f ∈ Finset.range (toPoly M).natDegree, (t' f : T.F m) * ρ ^ f = 0 := by
      rw [← htt]
      simp only [ht', Rat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.sum_eq_single comps[(e' : ℕ)] (fun f _ hf ↦ by
          rw [if_neg (Ne.symm hf)]; simp)
        (fun h ↦ absurd (Finset.mem_range.mpr (hlt e')) h), if_pos rfl]
    have := pow_indep M ρ hmin (by intro h; exact hMne (by
      have := (CPoly.trim_eq_nil_iff M).mpr h; rwa [htrim] at this)) t' hsum _ (hlt e)
    simp only [ht'] at this
    rwa [Finset.sum_eq_single e (fun e' _ he' ↦ by
        rw [if_neg]; intro h; exact he' (Fin.ext (hnd.getElem_inj_iff.mp h)))
      (fun h ↦ absurd (Finset.mem_univ e) h), if_pos rfl] at this
  obtain ⟨e0, he0l, he0⟩ := List.mem_iff_getElem.mp hf0
  have hu' : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯ :=
    fun i hi ↦ ⟨(hu i hi).1, T.krS_mem m hTr A hsq hdegA n hn θ hθ _ (hu i hi).2⟩
  obtain ⟨V, hV0, Mv, hMv, hVo, hVz⟩ := (T.krS m hTr A hsq hdegA n hn θ hθ).ky_nontors_free (K := K)
    _ hx (aeval ρ (toPoly zN)) hζ ⟨j, hjn⟩ (fun c ↦ deriv_algebraMap c) (T.keS_good m hM hk)
    (T.keS_constC m) cq hc0 (GPoly.toPoly (T.MP m hTm) B) l _ hb _ _ hDR hRne hDoff hbP βq hβq' ν rr
    hres hj0 hbm hνi sI c u hcd hu' v (T.krS_mem m hTr A hsq hdegA n hn θ hθ _ hv) heq
    ⟨e0, he0l⟩
  -- the points of the relation, on the curve
  set ζ' := aeval ρ (toPoly zN) with hζ'
  obtain ⟨hvR, hinjR⟩ := T.ky_rel_ptsM m hTm M n j hn hjc g A B kt l cs zN gs z g0 κ hκ0 hok hc
    hF hD0 hZ0 hzκ hg0
  have hcinj := T.kx_cinj m hTm A B kt l cs hok
  have hpf : Polynomial.C ((1 : T.F m) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n) * (T.krS m hTr A hsq hdegA n hn θ hθ).p = (toPoly (kyFA Fc m M A)).map ψ := by
    rw [one_pow, map_one, one_mul, hψ, T.kyFA_map m hTm M ρ hρ A]; rfl
  have hp0 : Polynomial.C ((1 : T.F m) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n) * (T.krS m hTr A hsq hdegA n hn θ hθ).p ≠ 0 := by
    rw [one_pow, map_one, one_mul]; exact hsq.ne_zero
  have hsqp : Squarefree (Polynomial.C ((1 : T.F m) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n) * (T.krS m hTr A hsq hdegA n hn θ hθ).p) := by
    rw [one_pow, map_one, one_mul]; exact hsq
  have hcopp : Nat.Coprime n (Polynomial.C ((1 : T.F m) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n) * (T.krS m hTr A hsq hdegA n hn θ hθ).p).natDegree := by
    rw [one_pow, map_one, one_mul]; exact hcopA
  obtain ⟨hd, -, -⟩ := fK_factsN ψ (kyFA Fc m M A) (CPoly.trim_trim _) _ hpf hp0 hsqp n hcopp
  set α : Fin (cs.length * n + n) → T.F m := fun i ↦ ψ (kyRAl Fc ks m n M cs i) with hαdef
  set β : Fin (cs.length * n + n) → T.F m := fun i ↦ ψ (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i)
    with hβdef
  have hβ : ∀ i, β i ≠ 0 ∧ β i ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = (T.krS m hTr A hsq hdegA n hn θ hθ).p.eval (α i) := fun i ↦ by
    refine ⟨(map_ne_zero ψ).mpr (hvR i).1, ?_⟩
    have := congrArg ψ (hvR i).2
    rw [map_pow, ← eval₂_at_apply, ← eval_map, ← hpf, one_pow, map_one, one_mul] at this
    exact this
  have hP : Function.Injective fun i ↦ (α i, β i) := fun i i' h ↦
    hinjR (Prod.ext (ψ.injective (Prod.ext_iff.mp h).1) (ψ.injective (Prod.ext_iff.mp h).2))
  have hΓK : ∀ i, (((T.krS m hTr A hsq hdegA n hn θ hθ).n : ℕ) : NFM Fc m M) *
      (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) ^ ((T.krS m hTr A hsq hdegA n hn θ hθ).n - 1) ≠ 0 ∧
      (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n =
        (toPoly (kyFA Fc m M A)).eval (kyRAl Fc ks m n M cs i) := fun i ↦
    ⟨mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (hvR i).1), (hvR i).2⟩
  have hαlt : ∀ i : Fin (cs.length * n + n), ∀ h : (i : ℕ) < cs.length * n, α i = cq ⟨(i : ℕ) / n,
      (Nat.div_lt_iff_lt_mul hn).mpr h⟩ := by
    intro i h
    simp only [hαdef, kyRAl, dif_pos (show (i : ℕ) < cs.length * n from h), kyAl, hψ,
      T.psiNFM_embM, T.psiF_trC m hTm, hcq]
  have hαge : ∀ i : Fin (cs.length * n + n), ¬ (i : ℕ) < cs.length * n → α i = 0 := by
    intro i h
    simp only [hαdef, kyRAl, dif_neg (show ¬ (i : ℕ) < cs.length * n from h), map_zero]
  set β₀ : T.F m := aeval ρ (toPoly g0) * ((T.MP m hTm).sem z)⁻¹ with hβ₀def
  have hβge : ∀ i : Fin (cs.length * n + n), ¬ (i : ℕ) < cs.length * n →
      β i = ζ' ^ ((i : ℕ) - cs.length * n) * β₀ := by
    intro i h
    simp only [hβdef, kyRBe, dif_neg (show ¬ (i : ℕ) < cs.length * n from h), kyZB, map_mul,
      map_pow, map_inv₀, hψ, T.psiNFM_ofQ, T.psiNFM_embM, T.psiF_trC m hTm, hβ₀def, hζ']
  -- the orders of `V` over `x = 0`
  set Lf : ℕ := kyDen n j M zN gs cs.length f0 with hLf
  set ov : ℕ → ℤ := fun k ↦ (Lf : ℤ) * (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K V 0 (algebraMap (T.F m) K (ζ' ^ k * β₀))
    with hov
  set s : ℕ := ∑ k ∈ Finset.range n, (ov k).natAbs with hs
  have hovs : ∀ k < n, 0 ≤ ov k + s := by
    intro k hk
    have h1 : (ov k).natAbs ≤ s :=
      Finset.single_le_sum (f := fun k ↦ (ov k).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    have h2 : -(ov k) ≤ ((ov k).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs _
    omega
  set av : List ℕ := (List.range n).map fun k ↦ (ov k + s).toNat with hav
  set mq := kyRMult m n j M cs zN gs f0 Mv av with hmq
  have hnot : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) (T.krS m hTr A hsq hdegA n hn θ hθ).n
      ((kyFA Fc m M A).length - 1) (kyRAl Fc ks m n M cs)
      (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0) mq N := by
    intro N hN hPr
    have h1 := principalMulN_smul1 hPr
    have hmq' : (fun i ↦ N * mq i) =
        kyRMult m n j M cs zN gs f0 (N * Mv) (av.map (N * ·)) := by
      funext i
      by_cases hi : (i : ℕ) < cs.length * n
      · simp only [hmq, kyRMult, dif_pos hi]; ring
      · simp only [hmq, kyRMult, dif_neg hi, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (av[(i : ℕ) - cs.length * n]?) <;> simp
    rw [hmq'] at h1
    exact hnorel (N * Mv) _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) h1
  have hnp := (T.krS m hTr A hsq hdegA n hn θ hθ).pts_not_principal (K := K) hcopA α β hP hβ mq ψ (kyFA Fc m M A) 1 one_ne_zero
    hpf hd _ _ (fun _ ↦ rfl) (fun _ ↦ (one_mul _).symm) hΓK hnot
  apply hnp 1 one_pos
  -- `V^L ∏ (x − c_q)^{M sh_q} xˢ` has divisor `Γ`
  set sh : ℕ → ℤ := fun q ↦ kySh n j M zN gs cs.length f0 q with hsh
  set U : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯ :=
    ∏ q : Fin cs.length, (T.krS m hTr A hsq hdegA n hn θ hθ).polyX (X - Polynomial.C (cq q)) ^ ((Mv : ℤ) * sh q) with hU
  have hU0 : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦
    zpow_ne_zero _ ((T.krS m hTr A hsq hdegA n hn θ hθ).polyX_ne_zero (X_sub_C_ne_zero _))
  have hVL : V ^ (Lf : ℤ) ≠ 0 := zpow_ne_zero _ hV0
  have hxs : (T.krS m hTr A hsq hdegA n hn θ hθ).xE ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ (T.krS m hTr A hsq hdegA n hn θ hθ).xE_ne
  have hordU : ∀ a b : K, b ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval a →
      (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K U a b =
        ∑ q : Fin cs.length, (Mv : ℤ) * sh q *
          (if a = algebraMap (T.F m) K (cq q) then (if b = 0 then ((T.krS m hTr A hsq hdegA n hn θ hθ).n : ℤ) else 1) else 0) := by
    intro a b hv
    rw [hU, (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_prod hv _ _ (fun q _ ↦ zpow_ne_zero _ ((T.krS m hTr A hsq hdegA n hn θ hθ).polyX_ne_zero (X_sub_C_ne_zero _)))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [(T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_zpow hv, (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_X_sub _ a b hv]
  have hgsingle : ∀ i : Fin (cs.length * n + n), Differential.SuperData.gammaPts (K := K) α β mq
      (algebraMap (T.F m) K (α i), algebraMap (T.F m) K (β i)) = mq i := by
    intro i
    rw [Differential.SuperData.gammaPts, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      rw [if_neg]
      intro h
      apply hi'
      apply hP
      simp only [Prod.ext_iff] at h ⊢
      exact ⟨((algebraMap (T.F m) K).injective h.1).symm,
        ((algebraMap (T.F m) K).injective h.2).symm⟩
    · simp
  have hord : ∀ a b : K, b ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval a →
      (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K (V ^ (Lf : ℤ) * U * (T.krS m hTr A hsq hdegA n hn θ hθ).xE ^ (s : ℤ)) a b =
        ((1 : ℕ) : ℤ) * Differential.SuperData.gammaPts (K := K) α β mq (a, b) := by
    intro a b hv
    rw [(T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_mul hv (mul_ne_zero hVL hU0) hxs, (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_mul hv hVL hU0, (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_zpow hv,
      hordU a b hv, (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_zpow hv, (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt_xE a b hv, Nat.cast_one, one_mul]
    by_cases hq : ∃ q : Fin cs.length, a = algebraMap (T.F m) K (cq q)
    · obtain ⟨q, rfl⟩ := hq
      have hb0 : algebraMap (T.F m) K (βq q) ≠ 0 := (_root_.map_ne_zero _).mpr (hβq' q).1
      have hv0 : (algebraMap (T.F m) K (βq q)) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n =
          ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval (algebraMap (T.F m) K (cq q)) := by
        rw [← map_pow, (hβq' q).2, eval_map, eval₂_at_apply]
      obtain ⟨kk, hkk0, rfl⟩ := (T.krS m hTr A hsq hdegA n hn θ hθ).over_k ζ' hζ _ _ hb0 hv0 b hv
      have hkk : kk < n := hkk0
      have hbb : algebraMap (T.F m) K ζ' ^ kk * algebraMap (T.F m) K (βq q) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).mpr (hζ.ne_zero hn.ne'))) hb0
      have hilt : q * n + kk < cs.length * n := by nlinarith [q.2]
      set i : Fin (cs.length * n + n) := ⟨q * n + kk, by omega⟩ with hi
      have hiq : (q * n + kk) / n = q := by
        rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hn,
          Nat.div_eq_of_lt hkk, add_zero]
      have hik : (q * n + kk) % n = kk := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hkk]
      have hpti : (algebraMap (T.F m) K (cq q),
          algebraMap (T.F m) K ζ' ^ kk * algebraMap (T.F m) K (βq q)) =
          (algebraMap (T.F m) K (α i), algebraMap (T.F m) K (β i)) := by
        rw [hαlt i hilt]
        have hβi : β i = ζ' ^ kk * βq q := by
          simp only [hβdef, hi, kyRBe, dif_pos (show q * n + kk < cs.length * n from hilt), kyBe,
            map_mul, map_pow, hψ, T.psiNFM_ofQ, hiq, hik, hβq, hζ']
        rw [hβi]
        simp only [hi, hiq, map_mul, map_pow]
      have hc0q : algebraMap (T.F m) K (cq q) ≠ 0 := (_root_.map_ne_zero _).mpr (hc0 q)
      rw [hpti, hgsingle i, Finset.sum_eq_single q (fun q' _ hq' ↦ by
          rw [if_neg, mul_zero]; intro h; apply hq'; apply hcinj
          exact ((algebraMap (T.F m) K).injective h).symm) (fun h ↦ absurd (Finset.mem_univ _) h),
        if_pos rfl, if_neg hbb, mul_one, if_neg hc0q, mul_zero, add_zero]
      have hmqi : (mq i : ℤ) = Mv * kyMult n j M zN gs cs.length f0 ⟨q * n + kk, hilt⟩ := by
        simp only [hmq, kyRMult, hi, dif_pos (show q * n + kk < cs.length * n from hilt)]
        push_cast; ring
      rw [hmqi]
      set i0 : Fin (cs.length * n) := ⟨q * n + kk, hilt⟩ with hi0
      -- the orders of `V` and the multiplicity
      have hVq := hVo q ⟨kk, hkk⟩
      simp only [Differential.SuperData.pq, map_mul, map_pow] at hVq
      have hzc := Differential.SuperData.rat_mul_den_int (kyR n j M zN gs f0 i0) Lf
        (dvd_lcmL (List.mem_map.mpr ⟨i0, List.mem_range.mpr i0.2, rfl⟩))
      have hshq : -kyZc n j M zN gs cs.length f0 i0 ≤ kySh n j M zN gs cs.length f0 q := by
        simp only [kySh]
        refine foldr_max_ge _ _ (List.mem_map.mpr ⟨kk, List.mem_range.mpr hkk, ?_⟩)
        simp only [hi0]
      have hmult : (kyMult n j M zN gs cs.length f0 i0 : ℤ) =
          kyZc n j M zN gs cs.length f0 i0 + kySh n j M zN gs cs.length f0 q := by
        rw [kyMult]
        simp only [hi0, hiq]
        rw [Int.toNat_of_nonneg (by simp only [hi0] at hshq; omega)]
      have hrrq : rr q kk ⟨e0, he0l⟩ = kyR n j M zN gs f0 i0 := by
        simp only [hrr, he0, hi0]
        rw [Nat.mod_eq_of_lt hkk]
      rw [hrrq] at hVq
      have hfin : ((Lf : ℤ) * (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K V
          (algebraMap (T.F m) K (cq q)) (algebraMap (T.F m) K ζ' ^ kk *
            algebraMap (T.F m) K (βq q)) : ℚ) = Mv * kyZc n j M zN gs cs.length f0 i0 := by
        push_cast
        rw [hVq, kyZc, ← hzc]
        ring
      have hfin' : (Lf : ℤ) * (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K V
          (algebraMap (T.F m) K (cq q)) (algebraMap (T.F m) K ζ' ^ kk *
            algebraMap (T.F m) K (βq q)) = Mv * kyZc n j M zN gs cs.length f0 i0 := by
        exact_mod_cast hfin
      rw [hfin', hmult, hsh]
      ring
    · push Not at hq
      have hU0' : ∑ q : Fin cs.length, (Mv : ℤ) * sh q *
          (if a = algebraMap (T.F m) K (cq q) then (if b = 0 then ((T.krS m hTr A hsq hdegA n hn θ hθ).n : ℤ) else 1) else 0) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by rw [if_neg (hq q), mul_zero]
      rw [hU0']
      by_cases ha : a = 0
      · subst ha
        -- `b` is a point over `x = 0`
        have hβ₀0 : algebraMap (T.F m) K β₀ ≠ 0 := by
          have h1 := (hβ ⟨cs.length * n, by omega⟩).1
          rw [hβge _ (by simp), Nat.sub_self, pow_zero, one_mul] at h1
          exact (_root_.map_ne_zero _).mpr h1
        have hv0 : (algebraMap (T.F m) K β₀) ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval 0 := by
          have h1 := (hβ ⟨cs.length * n, by omega⟩).2
          rw [hβge _ (by simp), Nat.sub_self, pow_zero, one_mul, hαge _ (by simp)] at h1
          rw [← map_pow, h1, eval_map, ← map_zero (algebraMap (T.F m) K), eval₂_at_apply]
        obtain ⟨k, hk, rfl⟩ := (T.krS m hTr A hsq hdegA n hn θ hθ).over_zero_k ζ' hζ (algebraMap (T.F m) K β₀) hβ₀0 hv0 b hv
        have hkn : k < n := hk
        have hbk0 := (T.krS m hTr A hsq hdegA n hn θ hθ).bk_ne ζ' hζ (algebraMap (T.F m) K β₀) hβ₀0 k
        set i : Fin (cs.length * n + n) := ⟨cs.length * n + k, by omega⟩ with hi
        have hige : ¬ (i : ℕ) < cs.length * n := by simp [hi]
        have hpti : ((0 : K), Differential.SuperData.bk ζ' (algebraMap (T.F m) K β₀) k) =
            (algebraMap (T.F m) K (α i), algebraMap (T.F m) K (β i)) := by
          rw [hαge i hige, hβge i hige, map_zero]
          simp only [hi, Nat.add_sub_cancel_left, Differential.SuperData.bk, map_mul, map_pow]
        rw [hpti, hgsingle i]
        simp only [eq_self_iff_true, if_true, hbk0, if_false, add_zero, mul_one]
        have hmqi : mq i = (ov k + s).toNat := by
          simp only [hmq, kyRMult, hi, dif_neg (show ¬ cs.length * n + k < cs.length * n by omega),
            Nat.add_sub_cancel_left, hav]
          rw [List.getD_eq_getElem _ _ (by simpa using hkn)]
          simp
        rw [hmqi, Int.toNat_of_nonneg (hovs k hkn)]
        simp only [hov, Differential.SuperData.bk, map_mul, map_pow]
      · rw [hVz a b hv ha hq, if_neg ha]
        have hg0' : Differential.SuperData.gammaPts (K := K) α β mq (a, b) = 0 := by
          rw [Differential.SuperData.gammaPts]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [if_neg]
          intro h
          have h1 := (Prod.ext_iff.mp h).1
          by_cases hil : (i : ℕ) < cs.length * n
          · rw [hαlt i hil] at h1
            exact hq _ h1
          · rw [hαge i hil, map_zero] at h1
            exact ha h1
        rw [hg0']
        simp
  refine ⟨V ^ (Lf : ℤ) * U * (T.krS m hTr A hsq hdegA n hn θ hθ).xE ^ (s : ℤ), mul_ne_zero (mul_ne_zero hVL hU0) hxs,
    fun a b hv ↦ ?_, fun Q hQ ↦ hord Q.1 Q.2 hQ⟩
  rw [hord a b hv]
  positivity

set_option maxHeartbeats 4000000 in
open Classical in
/-- **No relation, no elementary integral**: for accepted data with `A(0) = κ/zⁿ` and a checked
`γ₀ⁿ = κ`, if some component has no relation with the fibre over `t = 0`, the integral is not
elementary. -/
theorem ky_rel_neg (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n)
    (hok : kxOK Fc ks m A B kt l cs = true) (hcst : kyConst Fc ks m n j g A B kt l cs = true)
    (hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (z : LC m) (hz : krZ Fc ks lv m n A = some z) (g0 : CPoly ℚ)
    (hg0 : powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z])
    (f0 : ℕ) (hf0 : f0 ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)))
    (hnorel : ∀ N av, 1 ≤ N →
      ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
        (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
        (kyRMult m n j M cs zN gs f0 N av) 1) :
    ¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) := by
  intro hf
  have hn0 : 0 < n := by omega
  obtain ⟨hTr, -, -, -, -, -, -⟩ := T.kr_setup (lv := lv) hmon hdeg m hn hc n j A hsqc hdegpos hcop
  have hTm : T.Tr m := hTr.of_succ
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kyFieldOK_spec hF
  have hMdegpos : 0 < (toPoly M).natDegree := by
    have hMne : M ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
    have := CPoly.length_trim (p := M) (by rw [htrim]; exact hMne)
    rw [htrim] at this; omega
  have hok0 := T.kxOK_spec m hTm A B kt l cs hok
  have ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false := by
    cases h : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero)
    · rfl
    · exact absurd (((T.MP m hTm).isZero_iff _).mp h) hok0.1
  obtain ⟨-, -, hκ0⟩ := T.kr_z_facts hmon hdeg m n hn0 hn hc A ha0 z hz
  obtain ⟨E, _, _, _, TE, θE, -, ρE, ι, sI, c, u, v, hTEn, hθE, -, -, hρE, hρd, hcd, hu, hv,
    heq⟩ := T.ky_lift m hn n hn0 A θ hθ hgen _ j hf (kyKap Fc ks m n A z) hκ0 (toPoly M) hMdegpos
  obtain ⟨hTrE, hsqE, hdegAE, hcopAE, hME, -, -⟩ :=
    TE.kr_setup (lv := lv) hmon hdeg m hTEn hc n j A hsqc hdegpos hcop
  obtain ⟨ρ, hρ, hζ⟩ := TE.ky_rootF m hTrE.of_succ n j hn0 g A B kt l cs M zN gs hF ρE hρE hρd
  obtain ⟨hZ0E, hzκE⟩ := TE.kr_zsem hmon hdeg m n hn0 hTEn hc hTrE.of_succ A ha0 z hz
  exact TE.ky_rel_neg_core m hTrE A hsqE hdegAE n hn0 hcopAE θE hθE hME (by omega) hk j hj0 hjn hjc
    B kt l cs M ρ hρ zN gs hζ hok hcst hF z (kyKap Fc ks m n A z) hZ0E hzκE hκ0 g0 hg0 f0 hf0
    hnorel sI c u hcd hu v hv heq

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Radicals over an exponential level with poles are decided, the Mordell–Weil case
included up to independence certificates**: at suitable residues, for every large bound and every
large relation bound, either `kyDecideRL` answers correctly, or the fibre over `t = 0` is not
handled (only for `n = 4, 6`: partially split, or `Ψ` not certified non-torsion while a point of
it is), or the integral is **not elementary** because some component `D_f` is independent of the
classes over `t = 0` (no `N ≥ 1`, `a` with `N D_f + ∑ aₖ (0, ζᵏγ₀/z)` principal up to `∞`) — the
one question left open is the certification of that independence. -/
theorem ky_decided_rel (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n) (hr0 : cs.length ≠ 0)
    (hok : kxOK Fc ks m A B kt l cs = true)
    (hF : kyConst Fc ks m n j g A B kt l cs = true →
      kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (g0s : List (CPoly ℚ))
    (hg0 : ∀ z, krZ Fc ks lv m n A = some z →
      ∃ g0 ∈ g0s, powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd → ∃ R0, ∀ R, R0 ≤ R →
      (∃ b, kyDecideRL Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R = some b ∧
        (HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
          b = true)) ∨
      ((krZ Fc ks lv m n A = none ∧ ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n ∧ (krZ Fc ks lv m ℓ A).isSome) ∨
        (∃ z, krZ Fc ks lv m n A = some z ∧ (∃ k < n,
          kyZeroQ Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs k = some none) ∧
          kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
            (primesBelow Bd) Bd rs ≠ some none) ∨
        (¬ HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ∧
          ∃ z, krZ Fc ks lv m n A = some z ∧ ∀ g0 ∈ g0s,
            powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] →
            ∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), ∀ N av, 1 ≤ N →
              ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
                (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
                (kyRMult m n j M cs zN gs f N av) 1)) := by
  obtain ⟨rs, B0, h⟩ := T.kyDecideRL_decides hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop
    B kt l cs hn1 hj0 hjn hjc hr0 hok hF g0s hg0
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨R0, hR⟩ := h Bd hBd
  refine ⟨R0, fun R hR0 ↦ ?_⟩
  rcases hR R hR0 with h1 | ⟨hsn, h2 | ⟨z, hz, hkq, h3 | h3⟩⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    exact Or.inl ⟨b, hb, T.kyDecideRC_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop
      θ hθ hgen B kt l cs _ _ rs g0s _ b hb⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨z, hz, hkq, h3⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨?_, z, hz, h3⟩))
    -- the data are accepted: `kyConst` holds (otherwise `kyDecideC` answers `false`)
    obtain ⟨g0, hg0m, hchk⟩ := hg0 z hz
    by_cases hcst : kyConst Fc ks m n j g A B kt l cs = true
    · obtain ⟨f, hf, hnr⟩ := h3 g0 hg0m hchk
      exact T.ky_rel_neg hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt l cs
        hn1 hj0 hjn hjc hok hcst (hF hcst) z hz g0 hchk f hf hnr
    · intro hf
      obtain ⟨hTr, hsq, hdegA, hcopA, hM, hspecA, hA0⟩ :=
        T.kr_setup (lv := lv) hmon hdeg m hn hc n j A hsqc hdegpos hcop
      have hn0 : 0 < n := by omega
      obtain ⟨E, _, _, _, TE, θE, -, -, ι, sI, c, u, v, hTEn, hθE, -, -, -, -, hcd, hu, hv, heq⟩ :=
        T.ky_lift m hn n hn0 A θ hθ hgen _ j hf 1 one_ne_zero X (by simp)
      obtain ⟨hTrE, hsqE, hdegAE, hcopAE, hME, hspecE, -⟩ :=
        TE.kr_setup (lv := lv) hmon hdeg m hTEn hc n j A hsqc hdegpos hcop
      exact hcst (TE.ky_forward_const m hTrE A hsqE hdegAE n hn0 θE hθE hME (by omega) hk j hj0 hjn
        B kt l cs hok sI c u hcd hu v hv heq)

end MTower

end Curves.MT
