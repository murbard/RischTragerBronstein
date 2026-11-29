import RischTragerBronstein.Mixed.KYRelCorrect

/-!
# The decision with relations answers, except for independent classes

**`kyDecideRL_decides`**: for accepted data, at suitable residues and for every large bound, the
decision with relations (`kyDecideRL`: local torsion certificates, the complete candidate list
`kyRelCands n R`) answers for every large relation bound `R`, unless

* (only for `n = 4, 6`) the fibre over `t = 0` is partially split (an `ℓ`-th root of `A(0)`,
  `ℓ ∣ n` prime, but no `n`-th root), or `Ψ` is not certified non-torsion while a point
  `(0, ζᵏ)` of the twist is; or
* `Ψ` is certified non-torsion and some component `D_f` has **no relation** with the fibre over
  `t = 0`: no `N ≥ 1` and no orders `a` over `t = 0` make `N D_f + ∑ aₖ (0, ζᵏγ₀/z)` principal
  (up to `∞`) — i.e. the class of `D_f` is independent of the classes over `t = 0` in `J ⊗ ℚ`.

The last case is exactly what remains of the Mordell–Weil exception: what is missing there is a
certificate of independence (heights on the Jacobian of `yⁿ = A`), not the Mordell–Weil group.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

lemma mem_natVecs (R : ℕ) : ∀ (k : ℕ) (v : List ℕ), v.length = k → (∀ x ∈ v, x ≤ R) →
    v ∈ natVecs R k
  | 0, [], _, _ => by simp [natVecs]
  | k + 1, x :: v, hl, hv => by
    simp only [natVecs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨x, Nat.lt_succ_of_le (hv x (by simp)), v,
      mem_natVecs R k v (by simpa using hl) (fun y hy ↦ hv y (by simp [hy])), rfl⟩

lemma foldr_max_le_of_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (foldr_max_le_of_mem l x h).trans (le_max_right _ _)

lemma mem_kyRelCands {n R N : ℕ} {a : List ℕ} (hN : 1 ≤ N) (hNR : N ≤ R) (hl : a.length = n)
    (ha : ∀ x ∈ a, x ≤ R) : (N, a) ∈ kyRelCands n R := by
  simp only [kyRelCands, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨N - 1, by omega, a, mem_natVecs R n a hl ha, by simp; omega⟩

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The decision with relations answers** for every large bound and every large relation bound
(accepted data, a supplied `n`-th root `γ₀ ∈ g0s` of `κ = zⁿ A(0)`), unless the fibre over `t = 0`
is not handled (partially split, or `Ψ` not certified non-torsion while a point of it is — only
for `n = 4, 6`) or, `Ψ` being non-torsion, some component has no relation with the fibre over
`t = 0` (an independence question; such integrals are not elementary). -/
theorem kyDecideRL_decides (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n) (hr0 : cs.length ≠ 0)
    (hok : kxOK Fc ks m A B kt l cs = true)
    (hF : kyConst Fc ks m n j g A B kt l cs = true →
      kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (g0s : List (CPoly ℚ))
    (hg0 : ∀ z, krZ Fc ks lv m n A = some z →
      ∃ g0 ∈ g0s, powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd → ∃ R0, ∀ R, R0 ≤ R →
      (kyDecideRL Fc ks lv m n j g M zN gs A B kt l cs (primesBelow Bd) Bd rs g0s R).isSome ∨
      ((((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).map
          (kyTorsC Fc ks m n j M g A B kt l cs zN gs (fun fK ↦ localCert fK n) (primesBelow Bd) Bd
            rs)).any (· == some none) = true ∧
        ((krZ Fc ks lv m n A = none ∧ ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n ∧ (krZ Fc ks lv m ℓ A).isSome) ∨
          ∃ z, krZ Fc ks lv m n A = some z ∧ (∃ k < n,
            kyZeroQ Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
              (primesBelow Bd) Bd rs k = some none) ∧
            (kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
              (primesBelow Bd) Bd rs ≠ some none ∨
             ∀ g0 ∈ g0s, powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] →
              ∃ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), ∀ N av, 1 ≤ N →
                ¬ PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
                  (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
                  (kyRMult m n j M cs zN gs f N av) 1))) := by
  have hn0 : 0 < n := by omega
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hcopA : Nat.Coprime n (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hcop
  have hok' := T.kxOK_spec m hTm A B kt l cs hok
  have ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false := by
    cases h : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero)
    · rfl
    · exact absurd (((T.MP m hTm).isZero_iff _).mp h) hok'.1
  have hD0 : ∀ q < cs.length, (T.MP m hTm).sem (kxD Fc ks m g cs q) ≠ 0 :=
    fun q hq ↦ T.kxD_ne m MS.hyp hk cs q (hok'.2 q hq).1
  obtain ⟨rs, B0, h⟩ := T.kyDecideL_decides hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop
    B kt l cs hn1 hj0 hjn hjc hr0 hok hF
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  -- the first stage answers
  by_cases h1 : (kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
      (primesBelow Bd) Bd rs).isSome
  · refine ⟨0, fun R _ ↦ Or.inl ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    unfold kyDecideRL kyDecideRC
    rw [hb]
    rfl
  have h1' : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
      (primesBelow Bd) Bd rs = none := by simpa using h1
  rcases h Bd hBd with h2 | ⟨hsn, hcase⟩
  · exact absurd h2 h1
  -- accepted data
  have hacc : (!(decide (1 < n) && decide (0 < j) && decide (j < n) &&
      decide (Nat.Coprime j n))) = false := by
    simp only [decide_eq_true hn1, decide_eq_true hj0, decide_eq_true hjn, decide_eq_true hjc]
    rfl
  have hcst : kyConst Fc ks m n j g A B kt l cs = true := by
    by_contra hcst
    apply h1
    unfold kyDecideC
    dsimp only
    rw [if_neg (by rw [hacc]; decide), if_neg hr0, if_neg (by simp [hok]),
      if_pos (by simpa using hcst)]
    rfl
  have hFt := hF hcst
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kyFieldOK_spec hFt
  rcases hcase with hc1 | ⟨z, hz, hkq⟩
  · exact ⟨0, fun R _ ↦ Or.inr ⟨hsn, Or.inl hc1⟩⟩
  by_cases hpsi : kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) (fun fK ↦ localCert fK n)
      (primesBelow Bd) Bd rs = some none
  swap
  · exact ⟨0, fun R _ ↦ Or.inr ⟨hsn, Or.inr ⟨z, hz, hkq, Or.inl hpsi⟩⟩⟩
  by_cases hrel : ∃ g0 ∈ g0s, powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z] ∧
      ∀ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), ∃ N av, 1 ≤ N ∧
        PrincipalMulN (toPoly (kyFA Fc m M A)) n ((kyFA Fc m M A).length - 1)
          (kyRAl Fc ks m n M cs) (kyRBe Fc ks m n j M g A B kt l cs zN gs z g0)
          (kyRMult m n j M cs zN gs f N av) 1
  swap
  · refine ⟨0, fun R _ ↦ Or.inr ⟨hsn, Or.inr ⟨z, hz, hkq, Or.inr fun g0 hg0m hchk ↦ ?_⟩⟩⟩
    by_contra hall
    push Not at hall
    exact hrel ⟨g0, hg0m, hchk, fun f hf ↦ by
      obtain ⟨N, av, hN, hP⟩ := hall f hf
      exact ⟨N, av, hN, hP⟩⟩
  -- every component has a relation: the relation branch answers for every large `R`
  obtain ⟨g0, hg0m, hchk, hall⟩ := hrel
  choose! Nf avf hNf hPf using hall
  obtain ⟨hz0, hzκ⟩ := T.kr_zsem hmon hdeg m n hn0 hn hc hTm A ha0 z hz
  obtain ⟨-, -, hκ0⟩ := T.kr_z_facts hmon hdeg m n hn0 hn hc A ha0 z hz
  obtain ⟨hvR, hinjR⟩ := T.ky_rel_ptsM m hTm M n j hn0 hjc g A B kt l cs zN gs z g0
    (kyKap Fc ks m n A z) hκ0 hok hcst hFt hD0 hz0 hzκ hchk
  obtain ⟨-, -, -, -, hP0sq, hP0deg⟩ := T.kyFA_facts m hTm M A A 1 one_ne_zero
    (by rw [map_one, one_mul]; exact T.toPoly_trC_map m hTm A) hsq n hcopA hdegA
  have hΓ : ∀ i, ((n : ℕ) : NFM Fc m M) *
      kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i ^ (n - 1) ≠ 0 ∧
      kyRBe Fc ks m n j M g A B kt l cs zN gs z g0 i ^ n =
        (toPoly (kyFA Fc m M A)).eval (kyRAl Fc ks m n M cs i) :=
    fun i ↦ ⟨mul_ne_zero (by exact_mod_cast hn0.ne') (pow_ne_zero _ (hvR i).1), (hvR i).2⟩
  -- the truncated orders over `t = 0`
  set avt : ℕ → List ℕ := fun f ↦ (List.range n).map fun k ↦ (avf f).getD k 0 with havt
  have hmult : ∀ f, kyRMult m n j M cs zN gs f (Nf f) (avt f) =
      kyRMult m n j M cs zN gs f (Nf f) (avf f) := by
    intro f
    funext i
    by_cases hi : (i : ℕ) < cs.length * n
    · simp only [kyRMult, dif_pos hi]
    · simp only [kyRMult, dif_neg hi, havt]
      have hlt : (i : ℕ) - cs.length * n < n := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
      simp
  set R0 : ℕ := (((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).map fun f ↦ Nf f + ((avt f).foldr max 0)).foldr max 0 with hR0
  refine ⟨R0, fun R hR ↦ Or.inl ?_⟩
  have hle : ∀ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), Nf f ≤ R ∧ ∀ x ∈ avt f, x ≤ R := by
    intro f hf
    have h3 : Nf f + (avt f).foldr max 0 ≤ R0 :=
      foldr_max_le_of_mem _ _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    refine ⟨by omega, fun x hx ↦ ?_⟩
    have := foldr_max_le_of_mem _ _ hx
    omega
  -- the relation witnesses
  have hwit : ∀ f ∈ ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)), (kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0 (kyRelCands n R)
      f).isSome := by
    intro f hf
    rw [kyRelWit, List.findSome?_isSome_iff]
    refine ⟨(Nf f, avt f), mem_kyRelCands (hNf f hf) (hle f hf).1 (by simp [havt]) (hle f hf).2, ?_⟩
    have hN0 : Nf f ≠ 0 := by have := hNf f hf; omega
    simp only [hN0, if_false, Option.isSome_map]
    have hP := hPf f hf
    rw [← hmult f] at hP
    exact Option.isSome_iff_ne_none.mpr (witW_ne_none _ n hn0 _ _ _ _ 1 hΓ hP)
  have hsolve : (kySolveRC Fc ks lv m n j g M zN gs A B kt l cs z g0 (kyRelCands n R)).isSome := by
    unfold kySolveRC
    dsimp only
    rcases hW : (((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).map (kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0
      (kyRelCands n R))).allSome with _ | Wl
    · exfalso
      refine allSome_ne_none _ (fun y hy h0 ↦ ?_) hW
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
      have := hwit f hf
      rw [h0] at this; exact absurd this (by simp)
    · rcases hC : (Wl.map fun p ↦ kyColM Fc ks m n M A (MO Fc ks m).one j p.2.2).allSome
        with _ | colss
      · exfalso
        refine allSome_ne_none _ (fun y hy h0 ↦ ?_) hC
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨y', hy', hpw⟩ := List.mem_map.mp (mem_of_allSome hW hp)
        obtain ⟨-, hW1⟩ := kyRelWit_spec hpw
        obtain ⟨hWb0, hWbd, -⟩ := witW_spec (kyFA Fc m M A) n hn0 _ _ _ _ _ hΓ hW1
        have := T.kyColM_isSome m M n hn1 hTm htrim p.2.2 hWb0
          (natDegree_lt_of_witW hWb0 fun i a h ↦ (hWbd i a h).1) A hP0sq hP0deg
          (MO Fc ks m).one j
        rw [h0] at this; exact absurd this (by simp)
      · simp [hC]
  have hbr : (kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs (fun fK ↦ localCert fK n)
      (primesBelow Bd) Bd rs g0 (kyRelCands n R)).isSome := by
    unfold kyRelBranch
    rw [if_neg (by rw [hacc]; decide), if_neg hr0, if_neg (by simp [hok]),
      if_neg (by simp [hcst]), if_neg (by simp [hFt])]
    simp only [hz]
    have hκ0' : kyKap Fc ks m n A z ≠ 0 := hκ0
    simp only [hκ0', if_false, hchk, decide_true, Bool.not_true, Bool.false_eq_true, hpsi]
    exact hsolve
  unfold kyDecideRL kyDecideRC
  rw [h1']
  simp only [List.findSome?_isSome_iff]
  exact ⟨g0, hg0m, hbr⟩

end MTower

end Curves.MT
