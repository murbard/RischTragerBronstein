import RischTragerBronstein.Mixed.UnifiedTrigDep

/-!
# Sines and cosines of several arguments: answers under a hypothesis on the reading

`runTrigN_spec` asks the decision function `D` to be correct in every realization of the
reading (`UOK`). A decider whose answer *not elementary* holds only when some explicit
expressions `w` in the nodes of the reading do not vanish (`m_t/m_s + c ≠ 0` for two monomials
of one character: a statement about the value of a constant such as `e^{i}`, which no equation
of the differential field decides) is described by `UOKN`, and `runTrigNK_spec` is
`runTrigN_spec` for such a decider: the hypothesis is asked for the realization of the reading
built in the proof, `i` a square root of `−1` in an extension `M` of `E`, `exp(i bⱼ) ↦ Cⱼ + i Sⱼ`,
the other nodes unchanged.

* `Uni.UOKN D`: an answer `some r` of `D` means *not elementary* in every realization in which
  the expression `w` does not vanish when `r = some w` (no condition when `r = none`);
* `Uni.runTrigNK`, **`Uni.runTrigNK_spec`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- A function that answers *not elementary*, possibly under the hypothesis that an expression
in the nodes does not vanish, is correct. -/
def UOKN (D : UE → Option (Option UE)) : Prop :=
  ∀ (e₀ : UE) (r : Option UE), D e₀ = some r →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
    (∀ w, r = some w → UE.val x ρ w ≠ 0) → ¬ HasElementaryIntegral (UE.val x ρ e₀)

/-- `runTrigN` for a function that answers under a hypothesis. -/
def runTrigNK (D : UE → Option (Option UE)) (bs : List UE) (e : UTN) : Option (Option UE) :=
  if e.idxOK bs.length && decide bs.Nodup && decide (UT.kap ∉ (e.shadow bs).nodes) &&
      bs.all (fun b ↦ decide (UT.tau b ∉ (e.shadow bs).nodes) &&
        decide (UT.tau b ∈ (e.read bs).nodes)) then D (e.read bs)
  else none

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the finite extension E(i)
/-- **Sines and cosines of several arguments, an answer under a hypothesis.** An answer
`some r` of `runTrigNK D` (`D` correct, `UOKN`) means that the value of `e` has no elementary
integral, in every differential field generated over its constants by `x`, the values `S j`,
`C j` of the sines and of the cosines of the arguments `bⱼ` and the values of the other nodes,
provided, when `r = some w`, that `w` does not vanish in the realizations of the reading: `M` a
field with `φ : E → M`, `i² = −1`, `ρ′ κ = i`, `ρ′ (exp(κ bⱼ)) = φ(Cⱼ) + i φ(Sⱼ)`, `ρ′ = φ ∘ ρ`
on the other nodes. -/
theorem runTrigNK_spec (D : UE → Option (Option UE)) (hD : UOKN D)
    (bs : List UE) (e : UTN) (r : Option UE)
    (h : runTrigNK D bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  classical
  unfold runTrigNK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hidx, hnd⟩, hκn⟩, hτ⟩ := hchk
  set n := bs.length with hndef
  have hτn : ∀ j < n, UT.tau (UTN.arg bs j) ∉ (e.shadow bs).nodes :=
    fun j hj ↦ (hτ _ (UTN.arg_mem bs j hj)).1
  have hτm : ∀ j < n, UT.tau (UTN.arg bs j) ∈ (e.read bs).nodes :=
    fun j hj ↦ (hτ _ (UTN.arg_mem bs j hj)).2
  -- `i` in the algebraic closure
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure E, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    norm_num at hi
  have hi' : i′ = 0 := by
    have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  have hMc : DerivClosed (adjoin E ({i} : Set (AlgebraicClosure E))) := by
    have h := (derivClosed_bot (F := E) (K := AlgebraicClosure E)).adjoin_set {i} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hi']
      exact zero_mem _)
    rwa [bot_sup_eq] at h
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField E (AlgebraicClosure E),
      M = adjoin E ({i} : Set (AlgebraicClosure E)) := ⟨_, rfl⟩
  have hiM : i ∈ M := by rw [hMdef]; exact mem_adjoin_simple_self E i
  rw [← hMdef] at hMc
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M (AlgebraicClosure E) := differentialAlgebra_of_derivClosed hMc
  haveI : DifferentialAlgebra E M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure E) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  haveI : FiniteDimensional E M := by
    rw [hMdef]
    exact adjoin.finiteDimensional (IsIntegral.of_pow (by norm_num : 0 < 2)
      (by rw [hi]; exact isIntegral_one.neg))
  obtain ⟨iM, hiMdef⟩ : ∃ iM : M, iM = ⟨i, hiM⟩ := ⟨_, rfl⟩
  have hiM2 : iM ^ 2 = -1 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [hiMdef, map_pow, map_neg, map_one]
    exact hi
  have hiM' : iM′ = 0 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [map_zero, ← deriv_algebraMap, hiMdef]
    exact hi'
  have hiM0 : iM ≠ 0 := by
    intro h0
    rw [h0] at hiM2
    norm_num at hiM2
  -- the images
  obtain ⟨φ, hφ⟩ : ∃ φ : E →+* M, φ = algebraMap E M := ⟨_, rfl⟩
  have hφd : ∀ z : E, (φ z)′ = φ (z′) := fun z ↦ by rw [hφ, deriv_algebraMap]
  obtain ⟨tM, htMdef⟩ : ∃ tM : ℕ → M, tM = fun j ↦ φ (C j) + iM * φ (S j) := ⟨_, rfl⟩
  have htM1 : ∀ j < n, tM j * (φ (C j) - iM * φ (S j)) = 1 := fun j hj ↦ by
    have hSCM : φ (S j) ^ 2 + φ (C j) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hSC j hj, map_one]
    rw [htMdef]
    linear_combination hSCM - φ (S j) ^ 2 * hiM2
  have htM0 : ∀ j < n, tM j ≠ 0 := fun j hj ↦ left_ne_zero_of_mul_eq_one (htM1 j hj)
  have htinv : ∀ j < n, (tM j)⁻¹ = φ (C j) - iM * φ (S j) := fun j hj ↦
    (eq_inv_of_mul_eq_one_right (htM1 j hj)).symm
  have htM' : ∀ j < n, (tM j)′ = iM * φ ((UE.val x ρ (UTN.arg bs j))′) * tM j := fun j hj ↦ by
    rw [htMdef]
    simp only
    rw [map_add, Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, hφd,
      hS j hj, hCd j hj, map_neg, map_mul, map_mul]
    linear_combination (-(φ ((UE.val x ρ (UTN.arg bs j))′) * φ (S j))) * hiM2
  -- the values of the nodes in `M`
  have htsnd : (bs.map UT.tau).Nodup := hnd.map tau_inj
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : UE → M, ρ' = fun s ↦
      if s = UT.kap then iM else if s ∈ bs.map UT.tau then tM ((bs.map UT.tau).idxOf s)
      else φ (ρ s) := ⟨_, rfl⟩
  have hρ'κ : ρ' (.root 2 (.cst (-1))) = iM := by
    rw [hρ'def]
    exact if_pos rfl
  have hρ'τ : ∀ j < n, ρ' (UT.tau (UTN.arg bs j)) = tM j := fun j hj ↦ by
    have hts : (bs.map UT.tau)[j]'(by rw [List.length_map]; exact hj) =
        UT.tau (UTN.arg bs j) := by
      rw [List.getElem_map, UTN.arg, List.getD_eq_getElem _ _ hj]
    have hmem : UT.tau (UTN.arg bs j) ∈ bs.map UT.tau := by
      rw [← hts]
      exact List.getElem_mem _
    have hidx : (bs.map UT.tau).idxOf (UT.tau (UTN.arg bs j)) = j := by
      rw [← hts]
      exact htsnd.idxOf_getElem j _
    rw [hρ'def]
    simp only
    rw [if_neg (fun h0 ↦ kap_ne_tau _ h0.symm), if_pos hmem, hidx]
  have hρ'sh : ∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s) := fun s hs ↦ by
    rw [hρ'def]
    simp only
    have h1 : s ≠ UT.kap := fun h0 ↦ hκn (h0 ▸ hs)
    have h2 : s ∉ bs.map UT.tau := by
      intro h0
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h0
      exact (hτ b hb).1 hs
    rw [if_neg h1, if_neg h2]
  have hvalmap : ∀ w : UE, (∀ s ∈ w.nodes, s ∈ (e.shadow bs).nodes) →
      UE.val (φ x) ρ' w = φ (UE.val x ρ w) :=
    fun w hw ↦ val_map φ x ρ ρ' w (fun s hs ↦ hρ'sh s (hw s hs))
  have hbsub : ∀ j < n, ∀ s ∈ (UTN.arg bs j).nodes, s ∈ (e.shadow bs).nodes :=
    fun j hj s hs ↦ List.mem_append_left _ (UTN.nodes_sumL bs _ (UTN.arg_mem bs j hj) s hs)
  have hcsub : ∀ s ∈ (e.core).nodes, s ∈ (e.shadow bs).nodes :=
    fun s hs ↦ List.mem_append_right _ hs
  have hrn : ∀ s ∈ (e.read bs).nodes, s = UT.kap ∨ (∃ j < n, s = UT.tau (UTN.arg bs j)) ∨
      s ∈ (e.shadow bs).nodes := fun s hs ↦ by
    rcases read_nodesN bs e hidx s hs with h1 | ⟨j, hj, h1 | h1⟩ | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, hj, h1⟩)
    · exact Or.inr (Or.inr (hbsub j hj s h1))
    · exact Or.inr (Or.inr (hcsub s h1))
  have hsubn : ∀ s ∈ (e.shadow bs).nodes, ∀ r ∈ s.nodes, r ∈ (e.shadow bs).nodes :=
    fun s hs r hr ↦ nodes_sub _ s hs r hr
  have hshr : ∀ s ∈ (e.shadow bs).nodes, s ∈ (e.read bs).nodes := fun s hs ↦ by
    rcases List.mem_append.mp hs with h1 | h1
    · obtain ⟨b, hb, h2⟩ := UTN.sumL_nodes bs s h1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hbj : UTN.arg bs j = bs[j] := by rw [UTN.arg, List.getD_eq_getElem _ _ hj]
      refine nodes_sub _ (UT.tau (UTN.arg bs j)) (hτm j hj) s ?_
      simp only [UT.tau, UE.nodes, List.mem_append]
      rw [hbj]
      exact Or.inl (Or.inr h2)
    · exact core_nodes_readN bs e s h1
  -- the reading is realized in `M`
  have hR' : Realizes (φ x) ρ' (e.read bs) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · obtain ⟨rfl, rfl⟩ : m = 2 ∧ a = .cst (-1) := by
          simpa [UT.kap] using h1
        rw [hρ'κ, hiM2]
        simp [UE.val]
      · cases h1
      · rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr)),
          ← map_pow, hR.1 m a h1]
    · intro a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · obtain rfl : a = .mul (.root 2 (.cst (-1))) (UTN.arg bs j) := by
          simpa [UT.tau, UT.kap] using h1
        have e2 : UE.val (φ x) ρ' (.mul (.root 2 (.cst (-1))) (UTN.arg bs j)) =
            iM * φ (UE.val x ρ (UTN.arg bs j)) := by
          rw [UE.val, hvalmap _ (hbsub j hj)]
          change ρ' (.root 2 (.cst (-1))) * _ = _
          rw [hρ'κ]
        rw [show UE.exp (.mul (.root 2 (.cst (-1))) (UTN.arg bs j)) = UT.tau (UTN.arg bs j)
          from rfl, hρ'τ j hj, e2]
        refine ⟨?_, htM0 j hj⟩
        rw [Derivation.leibniz, hiM', smul_zero, add_zero, smul_eq_mul, hφd, htM' j hj]
      · obtain ⟨hd, hne⟩ := hR.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_mul],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        exact ⟨by rw [hφd, hφd, hd, map_div₀],
          fun h0 ↦ hne (φ.injective (by rw [h0, map_zero]))⟩
    · intro a hmem
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · cases h1
      · obtain ⟨hd, hne⟩ := hR.2.2.2.1 a h1
        rw [hρ'sh _ h1, hvalmap a (fun r hr ↦ hsubn _ h1 r (List.mem_append_left _ hr))]
        refine ⟨by rw [hφd, hφd, hd, map_div₀, map_add, map_one, map_pow], fun h0 ↦ hne ?_⟩
        apply φ.injective
        rw [map_zero, map_add, map_one, map_pow]
        exact h0
    · intro q hmem hq1 P hP
      rcases hrn _ hmem with h1 | ⟨j, hj, h1⟩ | h1
      · cases h1
      · cases h1
      · have h2 := hR.2.2.2.2 q h1 hq1 P hP
        rw [hρ'sh _ h1]
        intro h0
        apply h2
        apply φ.injective
        rw [map_zero, ← h0, Polynomial.hom_eval₂,
          Subsingleton.elim (φ.comp (algebraMap ℚ E)) (algebraMap ℚ M)]
  have hC' : ∀ c : constants M, c′ = 0 := fun _ ↦ rfl
  have hconst' : ∀ z : M, z′ = 0 → z ∈ Set.range (algebraMap (constants M) M) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hx' : (φ x)′ = 1 := by rw [hφd, hx, map_one]
  -- generation
  have hG' : Gen (constants M) (φ x) ρ' (e.read bs) := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = (adjoin (constants M)
        (insert (φ x) (ρ' '' {s | s ∈ (e.read bs).nodes}))).toSubfield := ⟨_, rfl⟩
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact (adjoin (constants M) _).algebraMap_mem (⟨c, hc⟩ : constants M)
    have hxT : φ x ∈ Ts := by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert _ _)
    have hnT : ∀ s ∈ (e.read bs).nodes, ρ' s ∈ Ts := fun s hs ↦ by
      rw [hTs]
      exact subset_adjoin (constants M) _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    have hiT : iM ∈ Ts := hcT _ hiM'
    have htT : ∀ j < n, tM j ∈ Ts := fun j hj ↦ by
      have := hnT _ (hτm j hj)
      rwa [hρ'τ j hj] at this
    have hSM : ∀ j < n, φ (S j) ∈ Ts := fun j hj ↦ by
      have hne : iM + iM ≠ 0 := by
        intro h0
        have : (2 : M) * iM = 0 := by linear_combination h0
        exact hiM0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
      have hSe : φ (S j) = (tM j - (tM j)⁻¹) / (iM + iM) := by
        rw [eq_div_iff hne, htinv j hj, htMdef]
        ring
      rw [hSe]
      exact div_mem (sub_mem (htT j hj) (inv_mem (htT j hj))) (add_mem hiT hiT)
    have hCM : ∀ j < n, φ (C j) ∈ Ts := fun j hj ↦ by
      have hCe : φ (C j) = tM j - iM * φ (S j) := by rw [htMdef]; ring
      rw [hCe]
      exact sub_mem (htT j hj) (mul_mem hiT (hSM j hj))
    have hET : ∀ z : E, φ z ∈ Ts := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          (insert x ((S '' {j | j < bs.length} ∪ C '' {j | j < bs.length}) ∪
            ρ '' {s | s ∈ (e.shadow bs).nodes}))) := hG z
      have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪
          (insert x ((S '' {j | j < bs.length} ∪ C '' {j | j < bs.length}) ∪
            ρ '' {s | s ∈ (e.shadow bs).nodes}))) ≤ Ts.comap φ := by
        rw [Subfield.closure_le]
        rintro w (⟨k, rfl⟩ | hw)
        · exact hcT _ (by rw [hφd, deriv_algebraMap, hC, map_zero, map_zero])
        · rcases hw with hw | ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨s, hs, rfl⟩)
          · rw [hw]; exact hxT
          · exact hSM j hj
          · exact hCM j hj
          · change φ (ρ s) ∈ Ts
            rw [← hρ'sh s hs]
            exact hnT s (hshr s hs)
      exact hle hz
    rintro ⟨zv, hzv⟩
    have hzM : zv ∈
        Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) := by
      have h2 : zv ∈ adjoin E ({i} : Set (AlgebraicClosure E)) := by rw [← hMdef]; exact hzv
      exact h2
    have hle : Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {i}) ≤
        Ts.map (algebraMap M (AlgebraicClosure E)) := by
      rw [Subfield.closure_le]
      rintro w (⟨k, rfl⟩ | hw)
      · exact ⟨φ k, hET k, by rw [hφ]; rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨iM, hiT, by rw [hiMdef]; rfl⟩
    obtain ⟨z', hz'T, hz'⟩ := hle hzM
    have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
    rw [hzz, hTs] at hz'T
    exact hz'T
  have key := hD (e.read bs) r h _ _ hC' hconst' (φ x) ρ' hx' hR' hG'
    (fun w hw' ↦ hw w hw' M φ iM hiM2 ρ' hρ'κ
      (fun j hj ↦ by rw [hρ'τ j hj, htMdef]) hρ'sh)
  -- the multiples of the arguments
  have hcs1 : ∀ j < n, ∀ k : ℕ,
      (UT.csK (S j) (C j) k).2 ^ 2 + (UT.csK (S j) (C j) k).1 ^ 2 = 1 := by
    intro j hj k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      simp only [UT.csK]
      linear_combination (S j ^ 2 + C j ^ 2) * ih + hSC j hj
  have hpow : ∀ j < n, ∀ k : ℕ,
      tM j ^ k = φ (UT.csK (S j) (C j) k).1 + iM * φ (UT.csK (S j) (C j) k).2 := by
    intro j hj k
    induction k with
    | zero => simp [UT.csK]
    | succ k ih =>
      rw [pow_succ, ih, htMdef]
      simp only [UT.csK, map_sub, map_add, map_mul]
      linear_combination (φ (UT.csK (S j) (C j) k).2 * φ (S j)) * hiM2
  have hpowinv : ∀ j < n, ∀ k : ℕ,
      (tM j ^ k)⁻¹ = φ (UT.csK (S j) (C j) k).1 - iM * φ (UT.csK (S j) (C j) k).2 := by
    intro j hj k
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h1 : φ (UT.csK (S j) (C j) k).2 ^ 2 + φ (UT.csK (S j) (C j) k).1 ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hcs1 j hj k, map_one]
    rw [hpow j hj k]
    linear_combination h1 - φ (UT.csK (S j) (C j) k).2 ^ 2 * hiM2
  -- the value of the reading
  have hv : ∀ e' : UTN, e'.idxOK n = true → (∀ s ∈ (e'.core).nodes, s ∈ (e.shadow bs).nodes) →
      UE.val (φ x) ρ' (e'.read bs) = φ (e'.val x ρ S C) := by
    intro e'
    induction e' with
    | u w => intro _ hw; exact hvalmap w hw
    | add a c iha ihc =>
      intro hi hw
      simp only [UTN.idxOK, Bool.and_eq_true] at hi
      simp only [UTN.read, UTN.val, UE.val, map_add]
      rw [iha hi.1 (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc hi.2 (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hi hw
      simp only [UTN.idxOK, Bool.and_eq_true] at hi
      simp only [UTN.read, UTN.val, UE.val, map_mul]
      rw [iha hi.1 (fun s hs ↦ hw s (List.mem_append_left _ hs)),
        ihc hi.2 (fun s hs ↦ hw s (List.mem_append_right _ hs))]
    | neg a iha =>
      intro hi hw
      simp only [UTN.read, UTN.val, UE.val, map_neg]
      rw [iha hi hw]
    | inv a iha =>
      intro hi hw
      simp only [UTN.read, UTN.val, UE.val, map_inv₀]
      rw [iha hi hw]
    | sinK j k =>
      intro hi _
      simp only [UTN.idxOK, decide_eq_true_eq] at hi
      have hτv : UE.val (φ x) ρ' (UT.tau (UTN.arg bs j)) = tM j := hρ'τ j hi
      have hκv : UE.val (φ x) ρ' UT.kap = iM := hρ'κ
      simp only [UTN.read, UTN.sinR, UE.val, UTN.val, UT.upow_val]
      rw [hτv, hκv]
      have h2 : ((2 : ℚ) : M) * iM ≠ 0 := mul_ne_zero (by norm_num) hiM0
      rw [hpowinv j hi, hpow j hi, mul_inv_eq_iff_eq_mul₀ h2]
      push_cast
      ring
    | cosK j k =>
      intro hi _
      simp only [UTN.idxOK, decide_eq_true_eq] at hi
      have hτv : UE.val (φ x) ρ' (UT.tau (UTN.arg bs j)) = tM j := hρ'τ j hi
      simp only [UTN.read, UTN.cosR, UE.val, UTN.val, UT.upow_val]
      rw [hτv]
      rw [hpowinv j hi, hpow j hi]
      push_cast
      ring
  rw [hv e hidx hcsub, hφ] at key
  exact fun hE ↦ key ((hasElementaryIntegral_elementary_iff
    isElementaryExtension_of_finiteDimensional _).mpr hE)

end Uni
