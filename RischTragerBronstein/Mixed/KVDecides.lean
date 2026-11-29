import RischTragerBronstein.Mixed.KYFieldExists
import RischTragerBronstein.Mixed.KVMain

/-!
# Radicals over a logarithmic level with poles: the decision answers

`kvDecideL` (local torsion certificates over `Kₘ ⊗ N`) answers for every large bound at suitable
residues (accepted data, `kvDecideL_decides`). Over a logarithm there is no fibre over `t = 0`
and a single place at infinity, so — unlike `kyDecideL_decides` over an exponential — there is
**no Mordell–Weil exception**: a component certified non-torsion answers `false`
(`kvDecide_correct`, through `kv_forward_neg`).

The proof is that of `kyDecideL_decides` without the zero fibre: the points over the poles are
valid points of `yⁿ = A` over `Kₘ ⊗ N` (`kv_ptsM`), the oracle answers at suitable residues
(`kfm_query_els`, `exists_rs_many`), a torsion answer gives a witness (`witW_ne_none`) and the
column computation succeeds (`kyColM_isSome`). With `kvDecide_correct`: **`kv_decided`**.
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

section Pts

variable (m : ℕ) (hm : T.Tr m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]

set_option maxHeartbeats 1600000 in
/-- **The points over the poles** (over a logarithm) are points of `yⁿ = A` over `Kₘ ⊗ N`,
pairwise distinct. -/
theorem kv_ptsM (n j : ℕ) (hn : 0 < n) (hjc : Nat.Coprime j n) (η : LC m) (A B : GPoly (LC m))
    (l : ℕ) (cs : List (LC m)) (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (hok : kqOK Fc ks m A B l cs = true)
    (hc : kvConst Fc ks m n j η A B l cs = true)
    (hF : kvFieldOK Fc ks m n j η A B l cs M zN gs = true)
    (hD0 : ∀ q < cs.length, (T.MP m hm).sem (kqD Fc ks m η cs q) ≠ 0) :
    IsPrimitiveRoot (ofQ Fc m M zN) n ∧
    (∀ i, kvBe Fc ks m n j M η A B l cs zN gs i ≠ 0 ∧
      kvBe Fc ks m n j M η A B l cs zN gs i ^ n =
        (toPoly (kyFA Fc m M A)).eval (kyAl Fc ks m n M cs i)) ∧
    Function.Injective fun i ↦
      (kyAl Fc ks m n M cs i, kvBe Fc ks m n j M η A B l cs zN gs i) := by
  obtain ⟨htrim, hlen, hz1, hz2, -, hgn⟩ := kvFieldOK_spec hF
  have hζ := zetaM_prim Fc m M htrim hlen n hn zN hz1 hz2
  have hok' := fun q (hq : q < cs.length) ↦ T.kqOK_spec m hm A B l cs hok q hq
  have hε0 : ∀ x, (T.MP m hm).sem x ≠ 0 → eM Fc m M (trC Fc m x) ≠ 0 :=
    fun x hx h0 ↦ hx (T.eM_trC_eq_zero m hm M h0)
  -- the roots `β_q`
  have hβ : ∀ q < cs.length, kvBeta Fc ks m n j M η A B l cs gs q ≠ 0 ∧
      kvBeta Fc ks m n j M η A B l cs gs q ^ n =
        eM Fc m M (trC Fc m (evalGC Fc ks m A (kqC Fc ks m cs q))) := by
    intro q hq
    have hAc := (hok' q hq).2.1
    have hBc := (hok' q hq).2.2
    have hR0 := (hok' q hq).1
    have hAε : eM Fc m M (trC Fc m (evalGC Fc ks m A (kqC Fc ks m cs q))) ≠ 0 :=
      hε0 _ (by rw [T.sem_evalGC m hm]; exact hAc)
    have hρε : eM Fc m M (trC Fc m (kvRho Fc ks m η A B l cs q)) ≠ 0 :=
      hε0 _ (by
        rw [T.sem_kvRho m hm]; exact div_ne_zero hBc (mul_ne_zero (hD0 q hq) hR0))
    have hQ : trC Fc m (kvQ Fc ks m n j η A B l cs q) =
        trC Fc m (kvRho Fc ks m η A B l cs q) ^ n *
          trC Fc m (evalGC Fc ks m A (kqC Fc ks m cs q)) ^ j := by
      apply (T.psiF m hm).injective
      rw [map_mul, map_pow, map_pow, T.psiF_trC m hm, T.psiF_trC m hm, T.psiF_trC m hm,
        T.sem_kvQ m hm, T.sem_evalGC m hm]
    have hκ : trC Fc m (kvQ Fc ks m n j η A B l cs q) =
        ((kvK Fc ks m n j η A B l cs q : ℚ) : KF Fc m) := by
      apply (T.psiF m hm).injective
      rw [T.psiF_trC m hm, T.kvConst_spec m hm n j η A B l cs hc q hq, map_ratCast]
    have hγn : ofQ Fc m M (gs.getD q []) ^ n =
        eM Fc m M (trC Fc m (kvRho Fc ks m η A B l cs q)) ^ n *
          eM Fc m M (trC Fc m (evalGC Fc ks m A (kqC Fc ks m cs q))) ^ j := by
      rw [← ofQ_powQ, hgn q hq, ofQ_normC, ← eM_ratCast, ← hκ, hQ, map_mul, map_pow, map_pow]
    have hγ0 : ofQ Fc m M (gs.getD q []) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hn.ne'] at hγn
      exact mul_ne_zero (pow_ne_zero _ hρε) (pow_ne_zero _ hAε) hγn.symm
    have hu0 : ofQ Fc m M (gs.getD q []) * (eM Fc m M (trC Fc m (kvRho Fc ks m η A B l cs q)))⁻¹
        ≠ 0 := mul_ne_zero hγ0 (inv_ne_zero hρε)
    have hun : (ofQ Fc m M (gs.getD q []) *
        (eM Fc m M (trC Fc m (kvRho Fc ks m η A B l cs q)))⁻¹) ^ n =
        eM Fc m M (trC Fc m (evalGC Fc ks m A (kqC Fc ks m cs q))) ^ j := by
      rw [mul_pow, hγn, inv_pow]; field_simp
    have hab : (Nat.gcdA j n : ℤ) * j + Nat.gcdB j n * n = 1 := by
      have := Nat.gcd_eq_gcd_ab j n
      rw [hjc] at this; push_cast at this; linarith
    obtain ⟨hβn, -⟩ := kummer_root _ _ hu0 hAε n j _ _ hab hun
    have hβe : kvBeta Fc ks m n j M η A B l cs gs q =
        (ofQ Fc m M (gs.getD q []) *
          (eM Fc m M (trC Fc m (kvRho Fc ks m η A B l cs q)))⁻¹) ^ (Nat.gcdA j n) *
        eM Fc m M (trC Fc m (evalGC Fc ks m A (kqC Fc ks m cs q))) ^ (Nat.gcdB j n) := rfl
    rw [hβe]
    exact ⟨fun h0 ↦ hAε (by rw [← hβn, h0, zero_pow hn.ne']), hβn⟩
  have hin : ∀ i : Fin (cs.length * n), (i : ℕ) / n < cs.length :=
    fun i ↦ (Nat.div_lt_iff_lt_mul hn).mpr i.2
  have hcinj := T.kq_cinj m hm A B l cs hok
  refine ⟨hζ, fun i ↦ ⟨?_, ?_⟩, fun i i' h ↦ ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn.ne')) (hβ _ (hin i)).1
  · rw [kvBe, mul_pow, ← pow_mul, mul_comm _ n, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
      (hβ _ (hin i)).2]
    exact (T.eval_kyFA m hm M A _).symm
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : (i : ℕ) / n = i' / n := by
      have : (T.MP m hm).sem (kqC Fc ks m cs (i / n)) =
          (T.MP m hm).sem (kqC Fc ks m cs (i' / n)) := by
        rw [← T.psiF_trC m hm, ← T.psiF_trC m hm, (eM Fc m M).injective h1]
      exact congrArg Fin.val (hcinj (a₁ := ⟨_, hin i⟩) (a₂ := ⟨_, hin i'⟩) this)
    simp only [kvBe, h1'] at h2
    have h3 := mul_right_cancel₀ (hβ _ (hin i')).1 h2
    have h4 := hζ.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h3
    apply Fin.ext
    rw [← Nat.div_add_mod i n, ← Nat.div_add_mod i' n, h1', h4]

end Pts

section Solve

variable (m : ℕ) (hm : T.Tr m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
  [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]

set_option maxHeartbeats 1600000 in
open Classical in
/-- `kvSolveC` answers when every component is torsion. -/
lemma kvSolveC_isSome (n j : ℕ) (hn1 : 1 < n) (hjc : Nat.Coprime j n) (η : LC m)
    (htrim : CPoly.trim M = M) (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m))
    (l : ℕ) (cs : List (LC m))
    (hok : kqOK Fc ks m A B l cs = true)
    (hc : kvConst Fc ks m n j η A B l cs = true)
    (hF : kvFieldOK Fc ks m n j η A B l cs M zN gs = true)
    (hD0 : ∀ q < cs.length, (T.MP m hm).sem (kqD Fc ks m η cs q) ≠ 0)
    (hsq : Squarefree (GPoly.toPoly (T.MP m hm) A))
    (hcop : Nat.Coprime n (GPoly.toPoly (T.MP m hm) A).natDegree)
    (hdpos : 0 < (GPoly.toPoly (T.MP m hm) A).natDegree)
    (rs : ℕ → ℕ) (Bd : ℕ)
    (hall : ∀ f ∈ (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length), ∃ N,
      kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n) (primesBelow Bd) Bd rs f =
        some (some N)) :
    (kvSolveC Fc ks lv m n j η M zN gs A B l cs (fun fK ↦ localCert fK n) (primesBelow Bd) Bd
      rs).isSome := by
  have hn0 : 0 < n := by omega
  obtain ⟨hζ, hvK, hinjK⟩ := T.kv_ptsM m hm M n j hn0 hjc η A B l cs zN gs hok hc hF hD0
  obtain ⟨hd, hlc, hsqK, hcop2, hP0sq, hP0deg⟩ := T.kyFA_facts m hm M A A 1 one_ne_zero
    (by rw [map_one, one_mul]; exact T.toPoly_trC_map m hm A) hsq n hcop hdpos
  have hspec := torsOracleC_spec (redAtNFM Fc m M rs) (localCert (kyFA Fc m M A) n)
    (fun p _ R h ↦ redAtNFM_valid Fc m M rs p R h) (primesBelow Bd) Bd hsqK hcop2
  have hΓ : ∀ i, ((n : ℕ) : NFM Fc m M) * kvBe Fc ks m n j M η A B l cs zN gs i ^ (n - 1) ≠ 0 ∧
      kvBe Fc ks m n j M η A B l cs zN gs i ^ n =
        (toPoly (kyFA Fc m M A)).eval (kyAl Fc ks m n M cs i) :=
    fun i ↦ ⟨mul_ne_zero (by exact_mod_cast hn0.ne') (pow_ne_zero _ (hvK i).1), (hvK i).2⟩
  unfold kvSolveC
  dsimp only
  set comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length) with hcomps
  set tors := comps.map (kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n)
    (primesBelow Bd) Bd rs) with htorsdef
  have hwit : ∀ f N, kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n)
      (primesBelow Bd) Bd rs f = some (some N) →
      kvWit Fc ks m n j M η A B l cs zN gs f N ≠ none := by
    intro f N hN
    have hP := ((hspec _ _ _ (kyMult n j M zN gs cs.length f) hvK hinjK).1 N hN).2
    exact witW_ne_none _ n hn0 _ _ _ _ N hΓ hP
  have hws : ∀ p ∈ List.zip comps tors,
      kvWit Fc ks m n j M η A B l cs zN gs p.1 ((p.2.getD none).getD 0) ≠ none := by
    intro p hp
    have hp1 : p.1 ∈ comps := (List.of_mem_zip hp).1
    have hp2 : p.2 = kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n)
        (primesBelow Bd) Bd rs p.1 := by
      obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
      rw [← hpi]
      simp [htorsdef]
    obtain ⟨N, hN⟩ := hall p.1 hp1
    rw [hp2, hN]
    exact hwit p.1 N hN
  rcases hW : ((List.zip comps tors).map fun p ↦
      kvWit Fc ks m n j M η A B l cs zN gs p.1 ((p.2.getD none).getD 0)).allSome with _ | Wbs
  · exfalso
    refine allSome_ne_none _ (fun y hy h0 ↦ ?_) hW
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hws p hp h0
  · rcases hC : (Wbs.map (kyColM Fc ks m n M A (MO Fc ks m).one j)).allSome with _ | colss
    · exfalso
      refine allSome_ne_none _ (fun y hy h0 ↦ ?_) hC
      obtain ⟨Wb, hWb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨p, -, hpw⟩ := List.mem_map.mp (mem_of_allSome hW hWb)
      obtain ⟨hWb0, hWbd, -⟩ := witW_spec (kyFA Fc m M A) n hn0 _ _ _ _ _ hΓ hpw
      have := T.kyColM_isSome m M n hn1 hm htrim Wb hWb0
        (natDegree_lt_of_witW hWb0 fun i a h ↦ (hWbd i a h).1) A hP0sq hP0deg (MO Fc ks m).one j
      rw [h0] at this; exact absurd this (by simp)
    · simp only [hW, hC, Option.isSome_some]

end Solve

set_option maxHeartbeats 4000000 in
open Classical in
/-- **`kvDecideL` answers** for every large bound, at suitable residues (accepted data:
`1 < n`, `0 < j < n` prime to `n`, at least one pole, `kqOK`, and the number field accepted when
the residue invariants are constant). No exception: over a logarithm there is no fibre over
`t = 0`. -/
theorem kvDecideL_decides (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (B : GPoly (LC m)) (l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n) (hr0 : cs.length ≠ 0)
    (hok : kqOK Fc ks m A B l cs = true)
    (hF : kvConst Fc ks m n j η A B l cs = true →
      kvFieldOK Fc ks m n j η A B l cs M zN gs = true) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd →
      (kvDecideL Fc ks lv m n j η M zN gs A B l cs (primesBelow Bd) Bd rs).isSome := by
  have hn0 : 0 < n := by omega
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hcopA : Nat.Coprime n (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hcop
  have hD0 : ∀ q < cs.length, (T.MP m hTm).sem (kqD Fc ks m η cs q) ≠ 0 :=
    fun q _ ↦ T.kvD_ne m MS.hyp hk cs q
  have hacc : (!(decide (1 < n) && decide (0 < j) && decide (j < n) &&
      decide (Nat.Coprime j n))) = false := by
    simp only [decide_eq_true hn1, decide_eq_true hj0, decide_eq_true hjn, decide_eq_true hjc]
    rfl
  by_cases hcst : kvConst Fc ks m n j η A B l cs = true
  swap
  · refine ⟨fun _ ↦ 0, 0, fun _ _ ↦ ?_⟩
    unfold kvDecideL kvDecideC
    dsimp only
    rw [if_neg (by rw [hacc]; decide), if_neg hr0, if_neg (by simp [hok]),
      if_pos (by simpa using hcst)]
    rfl
  have hFt := hF hcst
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kvFieldOK_spec hFt
  obtain ⟨hζ, hvK, hinjK⟩ := T.kv_ptsM m hTm M n j hn0 hjc η A B l cs zN gs hok hcst hFt hD0
  obtain ⟨hd, hlc, hsqK, hcop2, -, -⟩ := T.kyFA_facts m hTm M A A 1 one_ne_zero
    (by rw [map_one, one_mul]; exact T.toPoly_trC_map m hTm A) hsq n hcopA hdegA
  obtain ⟨D, hD, mZ, hmZ, hsepM, hdegM⟩ := M_clear Fc m M htrim hlen
  set comps := (List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length) with hcomps
  -- the queries
  obtain ⟨rs, hrs⟩ := exists_rs_many Fc m comps (fun f rs ↦ ∃ B0, ∀ Bb, B0 ≤ Bb →
      (kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n) (primesBelow Bb) Bb
        rs f).isSome)
    (fun f _ ↦ kfm_query_els Fc m M n (by omega) _ hζ D hD mZ hmZ hsepM hdegM hd hlc hsqK hcop2
      _ _ (kyMult n j M zN gs cs.length f) hvK hinjK)
  obtain ⟨B1, hB1⟩ := eventually_list comps (fun f Bb ↦
    (kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n) (primesBelow Bb) Bb
      rs f).isSome) fun f hf ↦ hrs f hf
  refine ⟨rs, B1, fun Bd hBd ↦ ?_⟩
  have hB1' := hB1 Bd hBd
  set tors := comps.map (kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n)
    (primesBelow Bd) Bd rs) with htorsdef
  have hnone : ¬ tors.any (· == none) = true := by
    intro h
    obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    have := hB1' f hf
    simp only [beq_iff_eq] at hx0
    rw [hx0] at this; exact absurd this (by simp)
  have hallT : ¬ tors.any (· == some none) = true → ∀ f ∈ comps, ∃ N,
      kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n) (primesBelow Bd) Bd rs f =
        some (some N) := by
    intro hsn f hf
    rcases h : kvTorsC Fc ks m n j M η A B l cs zN gs (fun fK ↦ localCert fK n) (primesBelow Bd)
      Bd rs f with _ | _ | N
    · have := hB1' f hf; rw [h] at this; exact absurd this (by simp)
    · exfalso; apply hsn
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨_, hf, h⟩, by simp⟩
    · exact ⟨N, rfl⟩
  unfold kvDecideL kvDecideC
  dsimp only
  rw [if_neg (by rw [hacc]; decide), if_neg hr0, if_neg (by simp [hok]), if_neg (by simp [hcst]),
    if_neg (by simp [hFt])]
  rw [← hcomps, ← htorsdef, if_neg hnone]
  by_cases hsn : tors.any (· == some none) = true
  · rw [if_pos hsn]; rfl
  · rw [if_neg hsn]
    exact T.kvSolveC_isSome (lv := lv) m hTm M n j hn1 hjc η htrim zN gs A B l cs hok hcst hFt hD0
      hsq hcopA hdegA rs Bd (hallT hsn)

/-- **Radicals over a logarithmic level with ordinary poles are decided** (accepted data): at
suitable residues and every large bound, `kvDecideL` answers, and its answer is the decision.
The analogue of `kr_decided` and `ky_decided`, without exception. -/
theorem kv_decided (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (l : ℕ) (cs : List (LC m))
    (hn1 : 1 < n) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n) (hr0 : cs.length ≠ 0)
    (hok : kqOK Fc ks m A B l cs = true)
    (hF : kvConst Fc ks m n j η A B l cs = true →
      kvFieldOK Fc ks m n j η A B l cs M zN gs = true) :
    ∃ rs : ℕ → ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd →
      ∃ b, kvDecideL Fc ks lv m n j η M zN gs A B l cs (primesBelow Bd) Bd rs = some b ∧
        (HasElementaryIntegral (T.ev (m + 1) ((B, kvDen Fc ks m A l cs) : LC (m + 1)) * θ ^ j) ↔
          b = true) := by
  obtain ⟨rs, B0, h⟩ := T.kvDecideL_decides hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop
    B l cs hn1 hj0 hjn hjc hr0 hok hF
  refine ⟨rs, B0, fun Bd hBd ↦ ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h Bd hBd)
  exact ⟨b, hb, T.kvDecide_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen
    B l cs _ _ rs b hb⟩

end MTower

/-- **The converse of `kvFieldOK_spec`.** -/
lemma kvFieldOK_of [Fact (Irreducible (toPoly (fKc Fc)))] {m n j : ℕ} {η : LC m}
    {A B : GPoly (LC m)} {l : ℕ} {cs : List (LC m)} {M zN : CPoly ℚ} {gs : List (CPoly ℚ)}
    (htrim : CPoly.trim M = M) (hlen : 1 < M.length) (h1 : powQ M zN n = NFK.norm M [1])
    (h2 : ∀ k, 0 < k → k < n → powQ M zN k ≠ NFK.norm M [1]) (hgl : gs.length = cs.length)
    (hgn : ∀ q < cs.length,
      powQ M (gs.getD q []) n = NFK.norm M [kvK Fc ks m n j η A B l cs q]) :
    kvFieldOK Fc ks m n j η A B l cs M zN gs = true := by
  simp only [kvFieldOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨htrim, hlen⟩, h1⟩, fun k hk ↦ ?_⟩, hgl⟩, fun q hq ↦ hgn q hq⟩
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · exact Or.inr (h2 k (by omega) hk)

end Curves.MT
