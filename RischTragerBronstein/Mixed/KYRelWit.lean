import RischTragerBronstein.Mixed.KYRelCodes

/-!
# The relation witnesses read on the curve

`ky_rel_ptsM`: the points of the relation search (over the poles and over `t = 0`) are pairwise
distinct points of `yⁿ = A` over `Kₘ ⊗ N`. `ky_rel_wit`: a relation witness, corrected by a
product of `(x − c_q)`, has divisor `N L_f D_f` at the places over `x ≠ 0` (its orders over
`x = 0` are those of the relation, and play no role in `ky_liouville`).
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

section RelPts

variable (m : ℕ) (hm : T.Tr m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]

/-- `zⁿ A(0) = κ` over `Kₘ ⊗ N`. -/
lemma ky_eval0_kyFA (n : ℕ) (A : GPoly (LC m)) (z : LC m) (κ : ℚ)
    (hzκ : (T.MP m hm).sem z ^ n * (T.MP m hm).sem (A.getD 0 (MO Fc ks m).zero) = (κ : T.F m)) :
    eM Fc m M (trC Fc m z) ^ n * (toPoly (kyFA Fc m M A)).eval 0 = (κ : NFM Fc m M) := by
  have h1 : trC Fc m z ^ n * (toPoly (A.map (trC Fc m))).eval 0 = (κ : KF Fc m) := by
    apply (T.psiF m hm).injective
    rw [map_mul, map_pow, T.psiF_trC m hm, ← eval₂_at_apply, map_zero, ← eval_map,
      T.toPoly_trC_map m hm, T.toPoly_eval_zero m hm, hzκ, map_ratCast]
  rw [toPoly_kyFA, eval_map, ← map_zero (eM Fc m M), eval₂_at_apply, ← map_pow, ← map_mul, h1,
    map_ratCast]

set_option maxHeartbeats 1600000 in
/-- **The points of the relation search** are pairwise distinct points of `yⁿ = A` over
`Kₘ ⊗ N`. -/
theorem ky_rel_ptsM (n j : ℕ) (hn : 0 < n) (hjc : Nat.Coprime j n) (g : LC m)
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (z : LC m) (g0 : CPoly ℚ) (κ : ℚ) (hκ0 : κ ≠ 0)
    (hok : kxOK Fc ks m A B kt l cs = true)
    (hc : kyConst Fc ks m n j g A B kt l cs = true)
    (hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (hD0 : ∀ q < cs.length, (T.MP m hm).sem (kxD Fc ks m g cs q) ≠ 0)
    (hz0 : (T.MP m hm).sem z ≠ 0)
    (hzκ : (T.MP m hm).sem z ^ n * (T.MP m hm).sem (A.getD 0 (MO Fc ks m).zero) = (κ : T.F m))
    (hg0 : powQ M g0 n = NFK.norm M [κ]) :
    (∀ i, kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i ≠ 0 ∧
      kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i ^ n =
        (toPoly (kyFA Fc m M A)).eval (kyRAl Fc ks m n M cs i)) ∧
    Function.Injective fun i ↦
      (kyRAl Fc ks m n M cs i, kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) := by
  obtain ⟨hζ, hvK, hinjK⟩ := T.ky_ptsM m hm M n j hn hjc g A B kt l cs zN gs hok hc hF hD0
  have hok' := T.kxOK_spec m hm A B kt l cs hok
  have he0 : embM Fc m M (trC Fc m z) ≠ 0 := fun h0 ↦ hz0 (T.eM_trC_eq_zero m hm M h0)
  have hγ : ofQ Fc m M g0 ^ n = (κ : NFM Fc m M) := by
    rw [← ofQ_powQ, hg0, ofQ_normC]
  have h0v := T.ky_eval0_kyFA m hm M n A z κ hzκ
  rw [eM_apply] at h0v
  have hκN : (κ : NFM Fc m M) ≠ 0 := by exact_mod_cast hκ0
  have hg00 : ofQ Fc m M g0 ≠ 0 := fun h ↦ hκN (by rw [← hγ, h, zero_pow hn.ne'])
  have hc0 : ofQ Fc m M g0 * (embM Fc m M (trC Fc m z))⁻¹ ≠ 0 :=
    mul_ne_zero hg00 (inv_ne_zero he0)
  have hzb : ∀ k, kyZB Fc m M zN z g0 k ≠ 0 ∧
      kyZB Fc m M zN z g0 k ^ n = (toPoly (kyFA Fc m M A)).eval 0 := by
    intro k
    refine ⟨mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn.ne')) hc0, ?_⟩
    rw [kyZB, mul_pow, ← pow_mul, mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow, one_mul, mul_pow,
      hγ, inv_pow]
    have hen : embM Fc m M (trC Fc m z) ^ n ≠ 0 := pow_ne_zero _ he0
    rw [← h0v]
    field_simp
  have hal0 : ∀ i : Fin (cs.length * n), kyAl Fc ks m n M cs i ≠ 0 := by
    intro i h0
    have hin : (i : ℕ) / n < cs.length := (Nat.div_lt_iff_lt_mul hn).mpr i.2
    exact (hok'.2 _ hin).1 (T.eM_trC_eq_zero m hm M h0)
  refine ⟨fun i ↦ ?_, fun i i' h ↦ ?_⟩
  · by_cases hi : (i : ℕ) < cs.length * n
    · simp only [kyRBe, kyRAl, dif_pos hi]; exact hvK _
    · simp only [kyRBe, kyRAl, dif_neg hi]; exact hzb _
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hi : (i : ℕ) < cs.length * n <;> by_cases hi' : (i' : ℕ) < cs.length * n
    · simp only [kyRBe, kyRAl, dif_pos hi, dif_pos hi'] at h1 h2
      have := hinjK (Prod.ext h1 h2)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [kyRAl, dif_pos hi, dif_neg hi'] at h1; exact absurd h1 (hal0 _)
    · simp only [kyRAl, dif_neg hi, dif_pos hi'] at h1; exact absurd h1.symm (hal0 _)
    · simp only [kyRBe, dif_neg hi, dif_neg hi', kyZB] at h2
      have h3 := mul_right_cancel₀ hc0 h2
      have h4 := hζ.pow_inj (by omega) (by omega) h3
      apply Fin.ext; omega

end RelPts

section RelWit

variable (m : ℕ) (hTr : T.Tr (m + 1)) (A : GPoly (LC m))
  (hsq : Squarefree (GPoly.toPoly (T.MP m hTr.of_succ) A))
  (hdegA : 0 < (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
  (n : ℕ) (hn : 0 < n) (hcopA : Nat.Coprime n (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
  (θ : L) (hθ : θ ^ n = T.evP m A)
  (j : ℕ) (hjc : Nat.Coprime j n) (g : LC m) (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
  (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))] (ρ : T.F m)
  (hρ : aeval ρ (toPoly M) = 0) (zN : CPoly ℚ) (gs : List (CPoly ℚ))

set_option maxHeartbeats 3200000 in
include hsq hdegA hcopA hjc in
/-- **The witness of a relation**, read on `yⁿ = A` and corrected by `∏ (x − c_q)^{−N sh_q}`:
divisor `N L_f D_f` at the places over `x ≠ 0`. -/
theorem ky_rel_wit (hok : kxOK Fc ks m A B kt l cs = true)
    (hc : kyConst Fc ks m n j g A B kt l cs = true)
    (hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (hD0 : ∀ q < cs.length, (T.MP m hTr.of_succ).sem (kxD Fc ks m g cs q) ≠ 0)
    (z : LC m) (g0 : CPoly ℚ) (κ : ℚ) (hκ0 : κ ≠ 0)
    (hz0 : (T.MP m hTr.of_succ).sem z ≠ 0)
    (hzκ : (T.MP m hTr.of_succ).sem z ^ n *
      (T.MP m hTr.of_succ).sem (A.getD 0 (MO Fc ks m).zero) = (κ : T.F m))
    (hg0 : powQ M g0 n = NFK.norm M [κ])
    (f N : ℕ) (av : List ℕ) (Wb : BPoly (NFM Fc m M))
    (hW : kyRelWit1 Fc ks m n j M g A B kt l cs zN gs z g0 f N av = some Wb) :
    (∀ i a, ((toB Wb).coeff i).coeff a ≠ 0 → i < n) ∧
    ∃ W : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯,
      W ≠ 0 ∧ (∃ u : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯, u ≠ 0 ∧
        W = (T.krS m hTr A hsq hdegA n hn θ hθ).elemW (((toB Wb).map (mapRingHom
          (T.psiNFM m hTr.of_succ M ρ hρ))).comp (Polynomial.C (Polynomial.C 1) * X)) *
          algebraMap _ _ u) ∧
      (∀ q < cs.length, ∀ k < n, ((T.krS m hTr A hsq hdegA n hn θ hθ).ordAt
        (AlgebraicClosure (T.F m)) W
        (algebraMap (T.F m) _ ((T.MP m hTr.of_succ).sem (kqC Fc ks m cs q)))
        (algebraMap (T.F m) _ (aeval ρ (toPoly zN) ^ k *
          T.psiNFM m hTr.of_succ M ρ hρ (kyBeta Fc ks m n j M g A B kt l cs gs q))) : ℚ) =
          N * kyDen n j M zN gs cs.length f * kyR n j M zN gs f (q * n + k)) ∧
      ∀ a b : AlgebraicClosure (T.F m), b ^ n =
        ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) _)).eval a → a ≠ 0 →
        (∀ q < cs.length, a ≠ algebraMap (T.F m) _ ((T.MP m hTr.of_succ).sem (kqC Fc ks m cs q))) →
        (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt (AlgebraicClosure (T.F m)) W a b = 0 := by
  classical
  have hTm : T.Tr m := hTr.of_succ
  set S := T.krS m hTr A hsq hdegA n hn θ hθ with hS
  set K := AlgebraicClosure (T.F m)
  set ψ := T.psiNFM m hTm M ρ hρ with hψ
  set r := cs.length with hr
  obtain ⟨hvR, hinjR⟩ := T.ky_rel_ptsM m hTm M n j hn hjc g A B kt l cs zN gs z g0 κ hκ0 hok hc
    hF hD0 hz0 hzκ hg0
  have hcinj := T.kx_cinj m hTm A B kt l cs hok
  have hSn : S.n = n := rfl
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := rfl
  have hpf : Polynomial.C ((1 : T.F m) ^ S.n) * S.p = (toPoly (kyFA Fc m M A)).map ψ := by
    rw [one_pow, map_one, one_mul, hSp, hψ, T.kyFA_map m hTm M ρ hρ A]
  have hp0 : Polynomial.C ((1 : T.F m) ^ S.n) * S.p ≠ 0 := by
    rw [one_pow, map_one, one_mul]; exact hsq.ne_zero
  have hsqp : Squarefree (Polynomial.C ((1 : T.F m) ^ S.n) * S.p) := by
    rw [one_pow, map_one, one_mul]; exact hsq
  have hcopp : Nat.Coprime n (Polynomial.C ((1 : T.F m) ^ S.n) * S.p).natDegree := by
    rw [one_pow, map_one, one_mul]; exact hcopA
  obtain ⟨hd, -, -⟩ := fK_factsN ψ (kyFA Fc m M A) (CPoly.trim_trim _) _ hpf hp0 hsqp n hcopp
  set α : Fin (r * n + n) → T.F m := fun i ↦ ψ (kyRAl Fc ks m n M cs i) with hαdef
  set β : Fin (r * n + n) → T.F m := fun i ↦ ψ (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i)
    with hβdef
  have hβ : ∀ i, β i ≠ 0 ∧ β i ^ S.n = S.p.eval (α i) := fun i ↦ by
    refine ⟨(map_ne_zero ψ).mpr (hvR i).1, ?_⟩
    have := congrArg ψ (hvR i).2
    rw [map_pow, ← eval₂_at_apply, ← eval_map, ← hpf, one_pow, map_one, one_mul] at this
    exact this
  have hP : Function.Injective fun i ↦ (α i, β i) := fun i i' h ↦
    hinjR (Prod.ext (ψ.injective (Prod.ext_iff.mp h).1) (ψ.injective (Prod.ext_iff.mp h).2))
  have hΓK : ∀ i, ((S.n : ℕ) : NFM Fc m M) *
      (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) ^ (S.n - 1) ≠ 0 ∧
      (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i) ^ S.n =
        (toPoly (kyFA Fc m M A)).eval (kyRAl Fc ks m n M cs i) := fun i ↦
    ⟨mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (hvR i).1), (hvR i).2⟩
  obtain ⟨hW0ne, hWord⟩ := S.pts_witness (K := K) hcopA α β hP hβ
    (kyRMult m n j M cs zN gs f N av) ψ (kyFA Fc m M A) 1 one_ne_zero hpf hd
    (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0) (fun _ ↦ rfl)
    (fun _ ↦ (one_mul _).symm) hΓK 1 Wb hW
  set W0 := S.elemW (((toB Wb).map (mapRingHom ψ)).comp (Polynomial.C (Polynomial.C 1) * X))
    with hW0def
  set c : ℕ → T.F m := fun q ↦ (T.MP m hTm).sem (kqC Fc ks m cs q) with hcdef
  set sh : ℕ → ℤ := fun q ↦ kySh n j M zN gs cs.length f q with hsh
  letI := algebraAdjoinSimple (F := T.F m) S.x
  set u : (T.F m)⟮S.x⟯ := ∏ q : Fin r,
    (algebraMap (T.F m)[X] (T.F m)⟮S.x⟯ (X - Polynomial.C (c q))) ^ (-((N : ℤ) * sh q)) with hu
  have hlin0 : ∀ q : Fin r, algebraMap (T.F m)[X] (T.F m)⟮S.x⟯ (X - Polynomial.C (c q)) ≠ 0 :=
    fun q h0 ↦ S.polyX_ne_zero (X_sub_C_ne_zero (c q)) (by
      show algebraMap _ _ (algebraMap (T.F m)[X] (T.F m)⟮S.x⟯ _) = 0
      rw [h0, map_zero])
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ zpow_ne_zero _ (hlin0 q)
  have huW : algebraMap (T.F m)⟮S.x⟯ (T.F m)⟮S.x⟯⟮S.y⟯ u =
      ∏ q : Fin r, S.polyX (X - Polynomial.C (c q)) ^ (-((N : ℤ) * sh q)) := by
    rw [hu, map_prod]
    simp only [map_zpow₀]
    rfl
  have hU0 : algebraMap (T.F m)⟮S.x⟯ (T.F m)⟮S.x⟯⟮S.y⟯ u ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (T.F m)⟮S.x⟯ (T.F m)⟮S.x⟯⟮S.y⟯).injective).mpr hu0
  have hordu : ∀ a b : K, b ^ S.n = (S.p.map (algebraMap (T.F m) K)).eval a → b ≠ 0 →
      S.ordAt K (algebraMap (T.F m)⟮S.x⟯ (T.F m)⟮S.x⟯⟮S.y⟯ u) a b =
        ∑ q : Fin r, if a = algebraMap (T.F m) K (c q) then -((N : ℤ) * sh q) else 0 := by
    intro a b hv hb
    rw [huW, S.ordAt_prod hv _ _ (fun q _ ↦ zpow_ne_zero _ (S.polyX_ne_zero (X_sub_C_ne_zero _)))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [S.ordAt_zpow hv, S.ordAt_X_sub _ a b hv]
    split_ifs <;> simp
  have hgam : ∀ i, Differential.SuperData.gammaPts (K := K) α β
      (kyRMult m n j M cs zN gs f N av) (algebraMap (T.F m) K (α i), algebraMap (T.F m) K (β i)) =
      kyRMult m n j M cs zN gs f N av i := fun i ↦ by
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
  have hαlt : ∀ i : Fin (r * n + n), ∀ h : (i : ℕ) < r * n, α i = c ((i : ℕ) / n) := by
    intro i h
    simp only [hαdef, kyRAl, dif_pos (show (i : ℕ) < cs.length * n from h), kyAl, hψ, T.psiNFM_embM, T.psiF_trC m hTm, hcdef]
  have hαge : ∀ i : Fin (r * n + n), ¬ (i : ℕ) < r * n → α i = 0 := by
    intro i h
    simp only [hαdef, kyRAl, dif_neg (show ¬ (i : ℕ) < cs.length * n from h), map_zero]
  obtain ⟨-, hWs, -⟩ := witW_spec (kyFA Fc m M A) S.n S.hn _ _ _ _ 1 hΓK hW
  refine ⟨fun i a h ↦ (hWs i a h).1, W0 * algebraMap _ _ u, mul_ne_zero hW0ne hU0, ⟨u, hu0, rfl⟩,
    fun q hq k hk ↦ ?_, fun a b hv ha hq ↦ ?_⟩
  · have hilt : q * n + k < r * n := by nlinarith
    set i : Fin (r * n + n) := ⟨q * n + k, by omega⟩ with hi
    have hiq : (q * n + k) / n = q := by
      rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hn,
        Nat.div_eq_of_lt hk, add_zero]
    have hik : (q * n + k) % n = k := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
    have hpt : algebraMap (T.F m) K (aeval ρ (toPoly zN) ^ k *
        ψ (kyBeta Fc ks m n j M g A B kt l cs gs q)) = algebraMap (T.F m) K (β i) := by
      congr 1
      simp only [hβdef, hi, kyRBe, dif_pos (show q * n + k < cs.length * n from hilt), kyBe, map_mul, map_pow, hψ, T.psiNFM_ofQ, hiq,
        hik]
    have hpc : algebraMap (T.F m) K ((T.MP m hTm).sem (kqC Fc ks m cs q)) =
        algebraMap (T.F m) K (α i) := by
      rw [hαlt i hilt]; simp only [hi, hiq, hcdef]
    have hv := (hβ i).2
    have hvK : (algebraMap (T.F m) K (β i)) ^ S.n =
        (S.p.map (algebraMap (T.F m) K)).eval (algebraMap (T.F m) K (α i)) := by
      rw [← map_pow, hv, eval_map, eval₂_at_apply]
    have hb0 : algebraMap (T.F m) K (β i) ≠ 0 := (_root_.map_ne_zero _).mpr (hβ i).1
    rw [hpt, hpc, S.ordAt_mul hvK hW0ne hU0, hWord _ _ hvK, hgam i, hordu _ _ hvK hb0,
      Finset.sum_eq_single ⟨q, hq⟩ (fun q' _ hq' ↦ by
        rw [if_neg]; intro h
        apply hq'
        apply hcinj
        have := (algebraMap (T.F m) K).injective h
        rw [hαlt i hilt] at this
        simp only [hi, hiq, hcdef] at this
        exact this.symm) (fun h ↦ absurd (Finset.mem_univ _) h),
      if_pos (by rw [hαlt i hilt]; simp [hi, hiq, hcdef])]
    have hmq : kyRMult m n j M cs zN gs f N av i =
        N * kyMult n j M zN gs cs.length f ⟨q * n + k, hilt⟩ := by
      simp only [kyRMult, hi, dif_pos (show q * n + k < cs.length * n from hilt)]
    rw [hmq]
    -- `mult = zc + sh ≥ 0`
    set i0 : Fin (r * n) := ⟨q * n + k, hilt⟩ with hi0
    have hzc := Differential.SuperData.rat_mul_den_int (kyR n j M zN gs f i0)
      (kyDen n j M zN gs cs.length f)
      (dvd_lcmL (List.mem_map.mpr ⟨i0, List.mem_range.mpr i0.2, rfl⟩))
    have hshq : -kyZc n j M zN gs cs.length f i0 ≤ kySh n j M zN gs cs.length f q := by
      simp only [kySh]
      refine foldr_max_ge _ _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
      simp only [hi0]
    have hmult : (kyMult n j M zN gs cs.length f i0 : ℤ) =
        kyZc n j M zN gs cs.length f i0 + kySh n j M zN gs cs.length f q := by
      rw [kyMult]
      simp only [hi0, hiq]
      rw [Int.toNat_of_nonneg (by simp only [hi0] at hshq; omega)]
    have hzcq : (kyZc n j M zN gs cs.length f i0 : ℚ) =
        kyDen n j M zN gs cs.length f * kyR n j M zN gs f i0 := by
      rw [kyZc, hzc]
    have hkyR : kyR n j M zN gs f i0 = kyR n j M zN gs f (q * n + k) := rfl
    push_cast
    rw [← hkyR]
    have := congrArg (fun z : ℤ ↦ (z : ℚ)) hmult
    push_cast at this
    rw [this, hzcq, hsh]
    ring
  · have hvK : b ^ S.n = (S.p.map (algebraMap (T.F m) K)).eval a := hv
    rw [S.ordAt_mul hvK hW0ne hU0, hWord _ _ hvK, huW,
      S.ordAt_prod hvK _ _ (fun q _ ↦ zpow_ne_zero _ (S.polyX_ne_zero (X_sub_C_ne_zero _)))]
    have hg0' : Differential.SuperData.gammaPts (K := K) α β
        (kyRMult m n j M cs zN gs f N av) (a, b) = 0 := by
      rw [Differential.SuperData.gammaPts]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [if_neg]
      intro h
      have h1 := (Prod.ext_iff.mp h).1
      by_cases hil : (i : ℕ) < r * n
      · rw [hαlt i hil] at h1
        exact hq _ ((Nat.div_lt_iff_lt_mul hn).mpr hil) h1
      · rw [hαge i hil, map_zero] at h1
        exact ha h1
    rw [hg0', Finset.sum_eq_zero fun q _ ↦ by
      rw [S.ordAt_zpow hvK, S.ordAt_X_sub _ a b hvK, if_neg (hq q q.2), mul_zero]]
    simp

end RelWit

end MTower

end Curves.MT
