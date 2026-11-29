import RischTragerBronstein.Mixed.KYRelMain

/-!
# The decision with relations is correct

`kySolveR_spec` reads the relation branch; `ky_fwd_rel` is the forward direction when `Ψ` is not
torsion; `kyRelBranch_correct` and **`kyDecideRC_correct`**: every answer of `kyDecideRC` (any
certificate provider, any candidate list) is correct.
-/

open Polynomial Differential IntermediateField CPoly CPoly.Kron Ramanujan

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

section Spec

variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- A relation witness found by the search. -/
lemma kyRelWit_spec {m n j : ℕ} {g : LC m} {M : CPoly ℚ} [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    {A B : GPoly (LC m)} {kt l : ℕ} {cs : List (LC m)} {zN : CPoly ℚ} {gs : List (CPoly ℚ)}
    {z : LC m} {g0 : CPoly ℚ} {cands : List (ℕ × List ℕ)} {f N : ℕ} {av : List ℕ}
    {W : BPoly (NFM Fc m M)}
    (h : kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0 cands f = some (N, av, W)) :
    1 ≤ N ∧ kyRelWit1 Fc ks m n j M g A B kt l cs zN gs z g0 f N av = some W := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  by_cases h0 : c.1 = 0
  · simp [h0] at hc
  · rw [if_neg h0] at hc
    obtain ⟨W', hW', he⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨Nat.one_le_iff_ne_zero.mpr h0, hW'⟩

omit [CharZero Cc] [CharZero L] in
/-- **The parametric equation of the relation branch.** -/
lemma kySolveR_spec (m n j : ℕ) (g : LC m) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (z : LC m) (g0 : CPoly ℚ)
    (cands : List (ℕ × List ℕ)) (b : Bool)
    (h : kySolveRC Fc ks lv m n j g M zN gs A B kt l cs z g0 cands = some b) :
    ∃ (Ns : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → ℕ) (avs : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → List ℕ)
      (Wbs : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → BPoly (NFM Fc m M)) (colss : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length → List (LC (m + 1))),
      (∀ t, 1 ≤ Ns t) ∧
      (∀ t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length, kyRelWit1 Fc ks m n j M g A B kt l cs zN gs z g0 ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] (Ns t) (avs t) =
        some (Wbs t)) ∧
      (∀ t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length, kyColM Fc ks m n M A (MO Fc ks m).one j (Wbs t) = some (colss t)) ∧
      b = (prdeC Fc ks lv (m + 1) (kpFr Fc ks m j n A)
        (((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) :: ([] ++ (List.ofFn colss).flatten))).any
          (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) := by
  unfold kySolveRC at h
  dsimp only at h
  generalize hw : (((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).map (kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0 cands)).allSome = ow
    at h
  rcases ow with _ | Wl
  · exact absurd h (by simp)
  obtain ⟨hWl, hWv⟩ := MTower.allSome_spec _ Wl hw
  have hWl' : Wl.length = ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length := by rw [hWl, List.length_map]
  have hget : ∀ t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length, kyRelWit Fc ks m n j M g A B kt l cs zN gs z g0 cands
      ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] = some (Wl[(t : ℕ)]'(by rw [hWl']; exact t.2)) := fun t ↦ by
    have := hWv t (by rw [List.length_map]; exact t.2) (by rw [hWl']; exact t.2)
    simpa using this
  simp only at h
  generalize hc : (Wl.map fun p ↦ kyColM Fc ks m n M A (MO Fc ks m).one j p.2.2).allSome = oc at h
  rcases oc with _ | cll
  · exact absurd h (by simp)
  obtain ⟨hcl, hcv⟩ := MTower.allSome_spec _ cll hc
  have hcl' : cll.length = ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length := by rw [hcl, List.length_map, hWl']
  refine ⟨fun t ↦ (Wl[(t : ℕ)]'(by rw [hWl']; exact t.2)).1,
    fun t ↦ (Wl[(t : ℕ)]'(by rw [hWl']; exact t.2)).2.1,
    fun t ↦ (Wl[(t : ℕ)]'(by rw [hWl']; exact t.2)).2.2,
    fun t ↦ cll[(t : ℕ)]'(by rw [hcl']; exact t.2), fun t ↦ (kyRelWit_spec (hget t)).1,
    fun t ↦ (kyRelWit_spec (hget t)).2, fun t ↦ ?_, ?_⟩
  · have := hcv t (by rw [List.length_map, hWl']; exact t.2) (by rw [hcl']; exact t.2)
    simpa using this
  · have hofn : List.ofFn (fun t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length ↦ cll[(t : ℕ)]'(by rw [hcl']; exact t.2)) =
        cll := by
      apply List.ext_getElem
      · simp [hcl']
      · intro i h1 h2; simp
    rw [List.nil_append, hofn]
    exact (Option.some.inj h).symm

end Spec

namespace MTower

variable (T : MTower Fc ks Cc L) [Fact (Irreducible (toPoly (fKc Fc)))]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Forward, `Ψ` not torsion, relation witnesses for all components** (`W₀ = 1`). -/
theorem ky_fwd_rel (m : ℕ) (hTr : T.Tr (m + 1))
    (A : GPoly (LC m)) (hsq : Squarefree (GPoly.toPoly (T.MP m hTr.of_succ) A))
    (hdegA : 0 < (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (n : ℕ) (hn : 0 < n) (hn1 : 1 < n)
    (hcopA : Nat.Coprime n (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (θ : L) (hθ : θ ^ n = T.evP m A) (hM : T.MixHyp (m + 1)) (hmn : m < T.n)
    {g : LC m} (hk : ks m = .exp g) (j : ℕ) (hj0 : 0 < j) (hjn : j < n) (hjc : Nat.Coprime j n)
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]
    (ρ : T.F m) (hρ : aeval ρ (toPoly M) = 0) (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (hζ : IsPrimitiveRoot (aeval ρ (toPoly zN)) n)
    (hok : kxOK Fc ks m A B kt l cs = true) (hcst : kyConst Fc ks m n j g A B kt l cs = true)
    (hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true)
    (hspec : RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hTr)
      ((T.MP (m + 1) hTr).sem (fCode (MO Fc ks (m + 1)) (kpFr Fc ks m j n A)))
      (prdeC Fc ks lv (m + 1) (kpFr Fc ks m j n A)))
    (z : LC m) (κ : ℚ) (hZ0 : (T.MP m hTr.of_succ).sem z ≠ 0)
    (hzκ : (T.MP m hTr.of_succ).sem z ^ n * (T.MP m hTr.of_succ).sem (A.getD 0 (MO Fc ks m).zero) =
      (κ : T.F m)) (hκ0 : κ ≠ 0) (g0 : CPoly ℚ) (hg0 : powQ M g0 n = NFK.norm M [κ])
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    {cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)}
    (ht : kyTorsPsiC Fc ks m n M A zN z κ cpf ps bound rs = some none)
    {ι : Type*} (sI : Finset ι) (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i))
    (cands : List (ℕ × List ℕ)) (b : Bool)
    (hsolve : kySolveRC Fc ks lv m n j g M zN gs A B kt l cs z g0 cands = some b) :
    b = true := by
  classical
  set K := AlgebraicClosure (T.F m)
  have hTm : T.Tr m := hTr.of_succ
  obtain ⟨htrim, hlen, -, -, -, -⟩ := kyFieldOK_spec hF
  have hmin : ∀ P : ℚ[X], P ≠ 0 → P.degree < (toPoly M).degree → aeval ρ P ≠ 0 :=
    hmin_of_irr M ρ hρ (K := KF Fc m) (by rw [← toPoly_liftQ]; exact Fact.out)
  have hok' := T.kxOK_spec m hTm A B kt l cs hok
  have hD0 : ∀ q < cs.length, (T.MP m hTm).sem (kxD Fc ks m g cs q) ≠ 0 := fun q hq ↦
    T.kxD_ne m hM hk cs q (hok'.2 q hq).1
  set ψ := T.psiNFM m hTm M ρ hρ with hψ
  -- `Ψ` not torsion: `W₀ = 1`
  have hsF : (aeval ρ (toPoly g0)) ^ n = (κ : T.F m) := by
    rw [← aeval_powQ M ρ hρ, hg0, aeval_normQ M ρ hρ]; simp [CPoly.toPoly]
  obtain ⟨hμ₀, -, -, -, -, -, -, -, hβS, -, -⟩ :=
    T.ky_zfacts m hTr A hsq hdegA n hn hcopA M ρ hρ zN hζ θ hθ z κ hZ0 hzκ hκ0 _ hsF
  set μ₀ : T.F m := (T.MP m hTm).sem z / aeval ρ (toPoly g0) with hμ₀def
  set β₀ : K := algebraMap (T.F m) K μ₀⁻¹ with hβ₀def
  have hβ0 : β₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap (T.F m) K).injective).mpr (inv_ne_zero hμ₀)
  have hv0 : β₀ ^ (T.krS m hTr A hsq hdegA n hn θ hθ).n = ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval 0 := by
    have h0 := (hβS ⟨0, hn⟩).2
    simp only [pow_zero, one_div] at h0
    rw [hβ₀def, ← map_pow, h0, eval_map, ← map_zero (algebraMap (T.F m) K), eval₂_at_apply]
  have hnt := T.ky_hnt m hTr A hsq hdegA n hn hcopA M ρ hρ zN hζ θ hθ z κ hZ0 hzκ hκ0 _ hsF ps
    bound rs ht
  -- the relation witnesses
  obtain ⟨Ns, avs, Wbs, colss, hNs, hwit, hcol, rfl⟩ :=
    kySolveR_spec (lv := lv) m n j g M zN gs A B kt l cs z g0 cands b hsolve
  have hW : ∀ t : Fin ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length)).length, ∃ W : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯, W ≠ 0 ∧
      (∀ q < cs.length, ∀ k < n, ((T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K W
        (algebraMap (T.F m) K ((T.MP m hTm).sem (kqC Fc ks m cs q)))
        (algebraMap (T.F m) K (aeval ρ (toPoly zN) ^ k *
          ψ (kyBeta Fc ks m n j M g A B kt l cs gs q))) : ℚ) =
          Ns t * kyDen n j M zN gs cs.length ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] *
            kyR n j M zN gs ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] (q * n + k)) ∧
      (∀ a b : K, b ^ n = ((T.krS m hTr A hsq hdegA n hn θ hθ).p.map (algebraMap (T.F m) K)).eval a → a ≠ 0 →
        (∀ q < cs.length, a ≠ algebraMap (T.F m) K ((T.MP m hTm).sem (kqC Fc ks m cs q))) →
        (T.krS m hTr A hsq hdegA n hn θ hθ).ordAt K W a b = 0) ∧
      ∃ EW : Fin n → (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯,
        (T.krS m hTr A hsq hdegA n hn θ hθ).dl (Polynomial.C (T.val m g)′ * X) (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) W =
          ∑ i, algebraMap (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯ (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯⟮(T.krS m hTr A hsq hdegA n hn θ hθ).y⟯ (EW i) *
            AdjoinSimple.gen (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯ (T.krS m hTr A hsq hdegA n hn θ hθ).y ^ (i : ℕ) ∧
        ((EW ⟨j, hjn⟩ : (T.F m)⟮(T.krS m hTr A hsq hdegA n hn θ hθ).x⟯) : L) = ∑ f ∈ Finset.range (M.length - 1),
          T.ev (m + 1) ((colss t).getD f (MO Fc ks (m + 1)).zero) * ((ρ : T.F m) : L) ^ f := by
    intro t
    obtain ⟨hWdeg, W, hW0, ⟨uu, huu, hWe⟩, hWo, hWz⟩ := T.ky_rel_wit m hTr A hsq hdegA n hn hcopA
      θ hθ j hjc g B kt l cs M ρ hρ zN gs hok hcst hF hD0 z g0 κ hκ0 hZ0 hzκ hg0
      ((List.range (M.length - 1)).filter (kyNZ n j M zN gs cs.length))[(t : ℕ)] (Ns t) (avs t) (Wbs t) (hwit t)
    refine ⟨W, hW0, hWo, hWz, ?_⟩
    have hone : (T.MP m hTm).sem (MO Fc ks m).one / (1 : T.F m) = 1 := by
      rw [(T.MP m hTm).sem_one, div_one]
    have hel0 : (T.krS m hTr A hsq hdegA n hn θ hθ).elemW (((toB (Wbs t)).map (mapRingHom ψ)).comp
        (Polynomial.C (Polynomial.C ((T.MP m hTm).sem (MO Fc ks m).one / 1)) * X)) ≠ 0 := by
      rw [hone]
      intro h0
      apply hW0
      rw [hWe, h0, zero_mul]
    have hAh : T.ev (m + 1) (pcP Fc ks m A) = (T.ev m (MO Fc ks m).one / ((1 : T.F m) : L)) ^ n *
        T.evP m A := by
      rw [T.ev_one_code m hTm]
      change T.evP m A / T.evP m [(MO Fc ks m).one] = _
      rw [T.evP_single, T.ev_one_code m hTm]
      simp
    obtain ⟨E', hE', hE'j⟩ := T.ky_dl_coords m hTr A hsq hdegA n hn θ hθ hmn hk M htrim hlen ρ hρ A
      (MO Fc ks m).one 1 one_ne_zero hAh (by rw [T.ev_one_code m hTm]; exact one_ne_zero) (Wbs t)
      hWdeg hel0 j hjn (colss t) (hcol t)
    have hel0' : (T.krS m hTr A hsq hdegA n hn θ hθ).elemW (((toB (Wbs t)).map (mapRingHom ψ)).comp
        (Polynomial.C (Polynomial.C 1) * X)) ≠ 0 := by rw [← hone]; exact hel0
    rw [hone] at hE'
    obtain ⟨EW, hEW, hEWj⟩ := (T.krS m hTr A hsq hdegA n hn θ hθ).dl_mul_base _ (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) _
      hel0' uu huu E' hE'
    refine ⟨EW, ?_, ?_⟩
    · rw [hWe]; exact hEW
    · have h1 := congrArg Subtype.val (hEWj ⟨j, hjn⟩ (by simp; omega))
      refine h1.trans (hE'j.trans ?_)
      simp
  choose Wt hWt0 hWo hWz EWc hEWc hEWj using hW
  have hcl : ∀ t, (colss t).length = M.length - 1 := fun t ↦
    kyColM_length (Fc := Fc) (ks := ks) m n M A _ j _ _ (hcol t)
  refine T.ky_forward_rel m hTr A hsq hdegA n hn hcopA θ hθ hM hmn hk j hj0 hjn hjc B kt l cs M ρ hρ
    zN gs hζ hok hcst hF hspec 1 (fun U hU0 hsU ↦ ⟨0, by simp, ?_⟩) 0 ?_ [] [] rfl (by simp)
    (by simp) sI c u hcd hu v hv heq Ns hNs Wt hWt0 hWo hWz colss hcl EWc hEWc hEWj
  · rw [(T.krS m hTr A hsq hdegA n hn θ hθ).four_dl_nontors _ (T.krS_hx m hTr A hsq hdegA n hn θ hθ hmn hk) _ hζ β₀ hβ0 hv0 hcopA
      ⟨j, hjn⟩ hjc hn1 hnt U hU0 hsU, SuperData.cst_zero', zero_mul]
  · rw [SuperData.dl_one']
    simp

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The relation branch is correct.** -/
theorem kyRelBranch_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    {cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)} (g0 : CPoly ℚ)
    (cands : List (ℕ × List ℕ)) (b : Bool)
    (hdec : kyRelBranch Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0 cands = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
      b = true := by
  obtain ⟨hTr, hsq, hdegA, hcopA, hM, hspecA, hA0⟩ :=
    T.kr_setup (lv := lv) hmon hdeg m hn hc n j A hsqc hdegpos hcop
  have hTm : T.Tr m := hTr.of_succ
  unfold kyRelBranch at hdec
  by_cases hchk : (decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) = true
  swap
  · simp only [Bool.not_eq_true] at hchk
    simp [hchk] at hdec
  rw [if_neg (by simp only [hchk, Bool.not_true]; decide)] at hdec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hn1, hj0⟩, hjn⟩, hjc⟩ := hchk
  have hn0 : 0 < n := by omega
  by_cases hr0 : cs.length = 0
  · rw [if_pos hr0] at hdec; exact absurd hdec (by simp)
  rw [if_neg hr0] at hdec
  by_cases hok : kxOK Fc ks m A B kt l cs = true
  swap
  · rw [if_pos (by simpa using hok)] at hdec; exact absurd hdec (by simp)
  rw [if_neg (by simp [hok])] at hdec
  by_cases hcst : kyConst Fc ks m n j g A B kt l cs = true
  swap
  · rw [if_pos (by simpa using hcst)] at hdec; exact absurd hdec (by simp)
  rw [if_neg (by simp [hcst])] at hdec
  by_cases hF : kyFieldOK Fc ks m n j g A B kt l cs M zN gs = true
  swap
  · rw [if_pos (by simpa using hF)] at hdec; exact absurd hdec (by simp)
  rw [if_neg (by simp [hF])] at hdec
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
  rcases hz : krZ Fc ks lv m n A with _ | z
  · simp only [hz] at hdec; exact absurd hdec (by simp)
  simp only [hz] at hdec
  by_cases hκ0 : kyKap Fc ks m n A z = 0
  · rw [if_pos hκ0] at hdec; exact absurd hdec (by simp)
  rw [if_neg hκ0] at hdec
  by_cases hg0 : powQ M g0 n = NFK.norm M [kyKap Fc ks m n A z]
  swap
  · rw [if_pos (by simpa using hg0)] at hdec; exact absurd hdec (by simp)
  rw [if_neg (by simp [hg0])] at hdec
  rcases ht : kyTorsPsiC Fc ks m n M A zN z (kyKap Fc ks m n A z) cpf ps bound rs with _ | _ | N0
  · simp only [ht] at hdec; exact absurd hdec (by simp)
  swap
  · simp only [ht] at hdec; exact absurd hdec (by simp)
  simp only [ht] at hdec
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ρE, ι, sI, c, u, v, hTEn, hθE, -, -, hρE, hρd, hcd, hu, hv,
      heq⟩ := T.ky_lift m hn n hn0 A θ hθ hgen _ j hf (kyKap Fc ks m n A z) hκ0 (toPoly M) hMdegpos
    obtain ⟨hTrE, hsqE, hdegAE, hcopAE, hME, hspecE, -⟩ :=
      TE.kr_setup (lv := lv) hmon hdeg m hTEn hc n j A hsqc hdegpos hcop
    obtain ⟨ρ, hρ, hζ⟩ := TE.ky_rootF m hTrE.of_succ n j hn0 g A B kt l cs M zN gs hF ρE hρE hρd
    obtain ⟨hZ0E, hzκE⟩ := TE.kr_zsem hmon hdeg m n hn0 hTEn hc hTrE.of_succ A ha0 z hz
    exact TE.ky_fwd_rel m hTrE A hsqE hdegAE n hn0 hn1 hcopAE θE hθE hME (by omega) hk j hj0 hjn
      hjc B kt l cs M ρ hρ zN gs hζ hok hcst hF hspecE z (kyKap Fc ks m n A z) hZ0E hzκE hκ0 g0 hg0
      ps bound rs ht sI c u hcd hu v hv heq cands b hdec
  · intro hb
    subst hb
    obtain ⟨Ns, avs, Wbs, colss, -, -, hcol, hbeq⟩ :=
      kySolveR_spec (lv := lv) m n j g M zN gs A B kt l cs z g0 cands true hdec
    exact (T.ky_backward m n j hn0 hjn hTr A θ hθ hA0 M htrim hlen hspecA _ [] (by simp) Wbs
      colss hcol hbeq.symm).hasElementaryIntegral

/-- **The decision with relations is correct**: whenever `kyDecideRC` answers `some b` (any
certificate provider, any list of relation candidates), the integral of
`B(t) θʲ / (tᵏ ∏_q (t − c_q) A(t)ˡ)` is elementary exactly when `b = true`. -/
theorem kyDecideRC_correct (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (M : CPoly ℚ) [Fact (Irreducible (toPoly (liftQ Fc m M)))]
    [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))] (zN : CPoly ℚ) (gs : List (CPoly ℚ))
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m)) (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    {cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)} (g0s : List (CPoly ℚ))
    (cands : List (ℕ × List ℕ)) (b : Bool)
    (hdec : kyDecideRC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs g0s cands = some b) :
    HasElementaryIntegral (T.ev (m + 1) ((B, kxDen Fc ks m A kt l cs) : LC (m + 1)) * θ ^ j) ↔
      b = true := by
  unfold kyDecideRC at hdec
  rcases h1 : kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs with _ | b1
  · simp only [h1] at hdec
    obtain ⟨g0, -, hg0⟩ := List.exists_of_findSome?_eq_some hdec
    exact T.kyRelBranch_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt
      l cs ps bound rs g0 cands b hg0
  · simp only [h1, Option.some.injEq] at hdec
    subst hdec
    exact T.kyDecide_correct hmon hdeg m hn hc hk n j M zN gs A hsqc hdegpos hcop θ hθ hgen B kt l
      cs ps bound rs b1 h1

end MTower

end Curves.MT
