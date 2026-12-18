import RischTragerBronstein.Mixed.LWCheck
import RischTragerBronstein.Mixed.UnifiedTrigLinK
import RischTragerBronstein.Mixed.UnifiedAsinB
import RischTragerBronstein.Mixed.TrigMu2

/-!
# The trigonometric routes and the function semantics decide the real functions (a157)

a150 (`Mixed/RealModel.lean`, `Mixed/LWCheck.lean`) built the field `RF z₀ ov e` of the germs at
`z₀` of the functions of an expression and proved there the hypotheses of `UOK`, `UOKS`, `UOKS2`
and (with `W ≠ 0` checked) `TOKN`. This file adds the remaining semantics:

* **`RM.realizesF_R`**: the function semantics `RealizesF` (`exp(m a) = exp(a)ᵐ`, the roots of one
  radicand powers of one branch) holds for the functions: `ExpRel` because `exp` is a
  homomorphism, `RootRel` because `(w^{1/m})^{m'} = w^{m'/m}` for the principal power
  (`Complex.cpow_nat_mul`). Hence **`RM.uokf_real`**: a decider proved `UOKF` decides the
  functions.
* The model of the sines and the cosines (a150's `LW.eT`, `sinG = (τ − 1/τ)/(2i)`,
  `cosG = (τ + 1/τ)/2`, `τⱼ = exp(i bⱼ)`): the hypotheses of `TOK` (`shadow_realizes`,
  `sinG_deriv`, `cosG_deriv`, `sinG_cosG`, `gen_T`), `RealizesF` of the shadow, and
  **`trigRel_T`**: `TrigRel` (`∏ (Cⱼ + i Sⱼ)^{βⱼ} = 1` in `F[i]` whenever `∑ βⱼ bⱼ = 0`), through
  the two homomorphisms `F[i] → F`, `i ↦ ±I` (`QuadraticAlgebra.lift`), under which the product is
  `exp(± I ∑ βⱼ bⱼ) = 1` as a germ (`prodE_germ`).
* Composed theorems, "the answer of the decider is the truth for the functions `sin bⱼ`,
  `cos bⱼ`": **`tok_real`** (`TOK`: `runTrigN`, `runTrigG` and the other trigonometric routes),
  **`trigDep_real`** (`trigDep`, `TOK`), **`tokr_real`** (`TOKR`), **`trigDepR_real`**,
  **`trigLin_real`** (`TL.trigLin`, `TOK`).
* **`muLinIndep`**: `I η₁ √a`, `I η₂ √b` are linearly independent over `ℚ` when `η₁ η₂ ≠ 0` and
  `a b` is not a square (two distinct squarefree numbers, one of them possibly `1`), and they are
  algebraic; **`RM.uoks2_real_sqrt`**: the deciders `UOKS2` of `TrigMu2` decide the functions with
  `μⱼ = exp(i ηⱼ √aⱼ)`, `MuIndep` proved (Lindemann–Weierstrass).

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel` (only for
the theorems that go through `realizes_R`, the transcendence of `log c`, or Lindemann–Weierstrass).
-/

open Polynomial Differential Filter Topology
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni

namespace RM

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

variable {z₀ : ℂ}

/-! ### The function semantics holds for the functions -/

/-- **`exp(m a) = exp(a)ᵐ` for the functions**: an integer relation `m a = n b` between the
arguments of two exponential nodes gives `exp(a)ᵐ = exp(b)ⁿ`. -/
theorem expRel_R (e : UE) (hg : Good z₀ ov₀ e) : ExpRel (xR z₀ ov₀ e) (ρR z₀ ov₀ e) e := by
  intro a b ha hb m n hrel
  have hga := good_of_node e hg _ ha
  have hgb := good_of_node e hg _ hb
  have hrel' := congrArg (fun z : RF z₀ ov₀ e ↦ (z : Mer z₀)) hrel
  push_cast at hrel'
  rw [val_R_coe e a (nodes_sub_exp ha), val_R_coe e b (nodes_sub_exp hb), val_M a hga.1,
    val_M b hgb.1] at hrel'
  apply Subtype.ext
  have hz : ∀ (u : RF z₀ ov₀ e) (k : ℤ), ((u ^ k : RF z₀ ov₀ e) : Mer z₀) = (u : Mer z₀) ^ k :=
    fun u k ↦ map_zpow₀ (DS (T z₀ ov₀ e)).val.toRingHom u k
  rw [hz, hz, ρR_coe ha, ρR_coe hb, ρM_eq (mer _ hga), ρM_eq (mer _ hgb)]
  have hm' : ((m : Mer z₀)) = mk (fun _ ↦ (m : ℂ)) (MeromorphicAt.const _ z₀) := by
    rw [← Mer.algebraMap_eq, map_intCast]
  have hn' : ((n : Mer z₀)) = mk (fun _ ↦ (n : ℂ)) (MeromorphicAt.const _ z₀) := by
    rw [← Mer.algebraMap_eq, map_intCast]
  rw [hm', hn', mk_mul, mk_mul, mk_eq_mk] at hrel'
  rw [mk_zpow_eq, mk_zpow_eq, mk_eq_mk]
  filter_upwards [hrel'] with z hz
  simp only [Pi.mul_apply] at hz
  simp only [Pi.pow_apply]
  rw [fv_exp_none rfl, fv_exp_none rfl]
  simp only
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, hz]

/-- **The roots of one radicand are powers of one branch for the functions**:
`(w^{1/m})^{m'} = w^{m'/m} = (w^{1/n})^{n'}` when `m' n = n' m`. -/
theorem rootRel_R (e : UE) (hg : Good z₀ ov₀ e) : RootRel (ρR z₀ ov₀ e) e := by
  intro m n a hm hn hm0 hn0 m' n' hmn
  have hgm := good_of_node e hg _ hm
  have hgn := good_of_node e hg _ hn
  apply Subtype.ext
  push_cast
  rw [ρR_coe hm, ρR_coe hn, ρM_eq (mer _ hgm), ρM_eq (mer _ hgn), mk_pow, mk_pow, mk_eq_mk]
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Pi.pow_apply]
  show (fv ov₀ a z ^ ((m : ℂ)⁻¹)) ^ m' = (fv ov₀ a z ^ ((n : ℂ)⁻¹)) ^ n'
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
  congr 1
  have hm1 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hn1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have h : (m' : ℂ) * n = n' * m := by exact_mod_cast hmn
  field_simp
  linear_combination h

/-- **The function semantics `RealizesF` holds in the field of the functions.** -/
theorem realizesF_R (e : UE) (hg : Good z₀ ov₀ e) : RealizesF (xR z₀ ov₀ e) (ρR z₀ ov₀ e) e :=
  ⟨realizes_R e hg, expRel_R e hg, rootRel_R e hg⟩

/-- **A decider proved in the function semantics (`UOKF`) decides the functions.** -/
theorem uokf_real {D : UE → Option Bool} (hD : UOKF D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (hg : Good z₀ ov₀ e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov₀ e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ e)
  exact hD e ans h ℂ (RF z₀ ov₀ e) (fun _ ↦ rfl) (DF_const _) (xR z₀ ov₀ e) (ρR z₀ ov₀ e)
    (xR_deriv e) (realizesF_R e hg) (gen_R e hg)

end RM

lemma realizesN_mono {E : Type*} [Field E] [CharZero E] [Differential E] {x : E} {ρ : UE → E}
    {e e' : UE} (h : UE.Realizes x ρ e) (hs : ∀ s ∈ e'.nodes, s ∈ e.nodes) : UE.Realizes x ρ e' := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  exact ⟨fun n a hm ↦ r1 n a (hs _ hm), fun a hm ↦ r2 a (hs _ hm), fun a hm ↦ r3 a (hs _ hm),
    fun a hm ↦ r4 a (hs _ hm), fun c hm ↦ r5 c (hs _ hm)⟩

lemma realizesF_mono {E : Type*} [Field E] [CharZero E] [Differential E] {x : E} {ρ : UE → E}
    {e e' : UE} (h : RealizesF x ρ e) (hs : ∀ s ∈ e'.nodes, s ∈ e.nodes) : RealizesF x ρ e' :=
  ⟨realizesN_mono h.1 hs, fun a b ha hb ↦ h.2.1 a b (hs _ ha) (hs _ hb),
    fun m n a hm hn ↦ h.2.2 m n a (hs _ hm) (hs _ hn)⟩

namespace LW

open RM

local notation "ov₀" => (fun _ : UE ↦ (none : Option ℂ))

section TrigModel

variable {z₀ : ℂ} {bs : List UE} {e : UTN}

/-! ### The hypotheses of `TOK` in the field of the functions -/

lemma shadow_realizes (hg : Good z₀ ov₀ (eT bs e)) :
    UE.Realizes (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (e.shadow bs) :=
  realizesN_mono (realizes_R _ hg) shadow_sub

lemma shadow_realizesF (hg : Good z₀ ov₀ (eT bs e)) :
    RealizesF (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (e.shadow bs) :=
  realizesF_mono (realizesF_R _ hg) shadow_sub

lemma sinG_deriv (hg : Good z₀ ov₀ (eT bs e)) : ∀ j < bs.length,
    (sinG z₀ bs e j)′ = (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j))′ *
      cosG z₀ bs e j := by
  intro j hj
  have hA0 : (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (2 * Complex.I)⁻¹)′ = 0 := alg_deriv _
  simp only [sinG, Derivation.leibniz, hA0, smul_zero, add_zero, smul_eq_mul, map_sub,
    τ_deriv hg hj, τinv_deriv hg hj, cosG]
  linear_combination (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j))′ *
      (tauG z₀ bs e j + (tauG z₀ bs e j)⁻¹) * A_I

lemma cosG_deriv (hg : Good z₀ ov₀ (eT bs e)) : ∀ j < bs.length,
    (cosG z₀ bs e j)′ = -((UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (UTN.arg bs j))′ * sinG z₀ bs e j) := by
  intro j hj
  have hB0 : (algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (1 / 2))′ = 0 := alg_deriv _
  simp only [cosG, Derivation.leibniz, hB0, smul_zero, add_zero, smul_eq_mul, map_add,
    τ_deriv hg hj, τinv_deriv hg hj, sinG]
  linear_combination (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j))′ *
      (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) * B_I

lemma sinG_cosG (hg : Good z₀ ov₀ (eT bs e)) : ∀ j < bs.length,
    sinG z₀ bs e j ^ 2 + cosG z₀ bs e j ^ 2 = 1 := by
  intro j hj
  have hτσ : tauG z₀ bs e j * (tauG z₀ bs e j)⁻¹ = 1 := mul_inv_cancel₀ (τ_ne hg hj)
  simp only [sinG, cosG]
  linear_combination (tauG z₀ bs e j - (tauG z₀ bs e j)⁻¹) ^ 2 * A_sq +
    4 * algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (1 / 2) ^ 2 * hτσ +
    (2 * algebraMap ℂ (RM.RF z₀ ov₀ (eT bs e)) (1 / 2) + 1) * two_B

lemma gen_T (hg : Good z₀ ov₀ (eT bs e)) : ∀ z : RM.RF z₀ ov₀ (eT bs e),
    z ∈ IntermediateField.adjoin ℂ (insert (xR z₀ ov₀ (eT bs e))
      ((sinG z₀ bs e '' {j | j < bs.length} ∪ cosG z₀ bs e '' {j | j < bs.length}) ∪
        ρR z₀ ov₀ (eT bs e) '' {s | s ∈ (e.shadow bs).nodes})) := by
  intro z
  have hz := gen_R _ hg z
  refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
  rintro y (rfl | ⟨s, hs, rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  · rcases List.mem_append.mp hs with hs | hs
    · exact IntermediateField.subset_adjoin _ _
        (Set.mem_insert_of_mem _ (Or.inr ⟨s, hs, rfl⟩))
    · obtain ⟨t, ht, hst⟩ := UTN.sumL_nodes _ s hs
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [← arg_eq hj] at hst
      simp only [UT.tau, UT.kap, UE.nodes, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hst
      rcases hst with (rfl | hst) | rfl
      · rw [show UE.root 2 (UE.cst (-1)) = UT.kap from rfl, ρR_kap hg hj]
        exact IntermediateField.algebraMap_mem _ _
      · have : s ∈ (e.shadow bs).nodes :=
          List.mem_append_left _ (sumL_mem_nodes _ _ (arg_mem hj) _ hst)
        exact IntermediateField.subset_adjoin _ _
          (Set.mem_insert_of_mem _ (Or.inr ⟨s, this, rfl⟩))
      · change tauG z₀ bs e j ∈ _
        rw [← E_I hg j hj]
        refine IntermediateField.add_mem _ ?_ (IntermediateField.mul_mem _
          (IntermediateField.algebraMap_mem _ _) ?_)
        · exact IntermediateField.subset_adjoin _ _
            (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
        · exact IntermediateField.subset_adjoin _ _
            (Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨j, hj, rfl⟩)))

/-! ### The germs of `Cⱼ ± i Sⱼ` and of their products -/

/-- The inclusion of the field of the functions in the germs. -/
abbrev cR (z₀ : ℂ) (e : UE) : RM.RF z₀ ov₀ e →+* Mer z₀ := (DS (RM.T z₀ ov₀ e)).val.toRingHom

lemma good_arg (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) :
    Good z₀ ov₀ (UTN.arg bs j) ∧ AnalyticAt ℂ (fv ov₀ (UTN.arg bs j)) z₀ := by
  have h := good_of_node _ hg _ (tau_mem (e := e) hj)
  have ha : AnalyticAt ℂ (fv ov₀ (UE.mul UT.kap (UTN.arg bs j))) z₀ := h.2.2 rfl
  refine ⟨h.1.2, ?_⟩
  have hf : fv ov₀ (UTN.arg bs j) = fun z ↦ -Complex.I * fv ov₀ (UE.mul UT.kap (UTN.arg bs j)) z := by
    funext z
    simp only [fv, Pi.mul_apply, fv_kap]
    rw [← mul_assoc, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
      one_mul]
  rw [hf]
  exact analyticAt_const.mul ha

lemma val_arg_coe (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) :
    cR z₀ (eT bs e) (UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j)) = mk (fv ov₀ (UTN.arg bs j)) (mer _ (good_arg hg hj).1) := by
  change ((UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j) :
    RM.RF z₀ ov₀ (eT bs e)) : Mer z₀) = _
  rw [val_R_coe (eT bs e) _ (fun s hs ↦ List.mem_append_left _
    (List.mem_append_left _ (sumL_mem_nodes _ _ (arg_mem hj) _ hs))), val_M _ (good_arg hg hj).1]

lemma tau_coe (hg : Good z₀ ov₀ (eT bs e)) {j : ℕ} (hj : j < bs.length) :
    ∃ hm, ((tauG z₀ bs e j : RM.RF z₀ ov₀ (eT bs e)) : Mer z₀) =
      mk (fun z ↦ Complex.exp (Complex.I * fv ov₀ (UTN.arg bs j) z)) hm := by
  have hgs := good_of_node _ hg _ (tau_mem (e := e) hj)
  refine ⟨?_, ?_⟩
  · have hf : (fun z ↦ Complex.exp (Complex.I * fv ov₀ (UTN.arg bs j) z)) =
        fv ov₀ (UT.tau (UTN.arg bs j)) := by
      funext z; simp [UT.tau, fv, fv_kap]
    rw [hf]; exact mer _ hgs
  · unfold tauG
    rw [ρR_coe (tau_mem hj), ρM_eq (mer _ hgs), mk_eq_mk]
    exact Eventually.of_forall fun z ↦ by simp [UT.tau, fv, fv_kap]

/-- `Cⱼ + j Sⱼ` for `j = ±I`. -/
noncomputable def EG (z₀ : ℂ) (bs : List UE) (e : UTN) (jj : ℂ) (m : ℕ) : RM.RF z₀ ov₀ (eT bs e) :=
  cosG z₀ bs e m + algebraMap ℂ _ jj * sinG z₀ bs e m

/-- **The germ of `Cⱼ ± i Sⱼ` is `exp(± I bⱼ)`.** -/
lemma EG_coe (hg : Good z₀ ov₀ (eT bs e)) {jj : ℂ} (hjj : jj = Complex.I ∨ jj = -Complex.I)
    {m : ℕ} (hm : m < bs.length) :
    ∃ hM, cR z₀ (eT bs e) (EG z₀ bs e jj m) =
      mk (fun z ↦ Complex.exp (jj * fv ov₀ (UTN.arg bs m) z)) hM := by
  obtain ⟨hτm, hτ⟩ := tau_coe (e := e) hg hm
  rcases hjj with rfl | rfl
  · exact ⟨hτm, by unfold EG; rw [E_I hg m hm]; exact hτ⟩
  · refine ⟨?_, ?_⟩
    · have hf : (fun z ↦ Complex.exp (-Complex.I * fv ov₀ (UTN.arg bs m) z)) =
          (fun z ↦ Complex.exp (Complex.I * fv ov₀ (UTN.arg bs m) z))⁻¹ := by
        funext z; simp [Complex.exp_neg, neg_mul]
      rw [hf]; exact hτm.inv
    · unfold EG
      rw [E_nI hg m hm]
      rw [map_inv₀]
      change ((tauG z₀ bs e m : RM.RF z₀ ov₀ (eT bs e)) : Mer z₀)⁻¹ = _
      rw [hτ, mk_inv, mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by simp [Complex.exp_neg, neg_mul]

lemma EG_ne (hg : Good z₀ ov₀ (eT bs e)) {jj : ℂ} (hjj : jj = Complex.I ∨ jj = -Complex.I)
    {m : ℕ} (hm : m < bs.length) : EG z₀ bs e jj m ≠ 0 := by
  rcases hjj with rfl | rfl
  · unfold EG; rw [E_I hg m hm]; exact τ_ne hg hm
  · unfold EG; rw [E_nI hg m hm]; exact inv_ne_zero (τ_ne hg hm)

/-- **The germs of `∑ βⱼ bⱼ` and of `∏ (Cⱼ ± i Sⱼ)^{βⱼ}`.** -/
lemma prodE_germ (hg : Good z₀ ov₀ (eT bs e)) {jj : ℂ} (hjj : jj = Complex.I ∨ jj = -Complex.I)
    (β : List ℤ) : ∀ n ≤ bs.length,
    (∃ hs, cR z₀ (eT bs e) (∑ j ∈ Finset.range n, (TL.vget β j : RM.RF z₀ ov₀ (eT bs e)) *
        UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j)) =
      mk (fun z ↦ ∑ j ∈ Finset.range n, (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z) hs) ∧
    (∃ hp, cR z₀ (eT bs e) (∏ j ∈ Finset.range n, EG z₀ bs e jj j ^ (TL.vget β j)) =
      mk (fun z ↦ Complex.exp (jj * ∑ j ∈ Finset.range n,
        (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z)) hp) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨by simpa using MeromorphicAt.const (0 : ℂ) z₀, ?_⟩,
      ⟨by simpa using MeromorphicAt.const (1 : ℂ) z₀, ?_⟩⟩
    · simp only [Finset.range_zero, Finset.sum_empty, map_zero]
      rw [mk_zero, mk_eq_mk]
    · simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_zero,
        Complex.exp_zero, map_one]
      rw [mk_one, mk_eq_mk]
  | succ n ih =>
    intro hn
    obtain ⟨⟨hs, hS⟩, ⟨hp, hP⟩⟩ := ih (by omega)
    have hnl : n < bs.length := by omega
    have hv := val_arg_coe (e := e) hg hnl
    obtain ⟨hM, hE⟩ := EG_coe (e := e) hg hjj hnl
    have hk : cR z₀ (eT bs e) ((TL.vget β n : ℤ) : RM.RF z₀ ov₀ (eT bs e)) =
        mk (fun _ ↦ ((TL.vget β n : ℤ) : ℂ)) (MeromorphicAt.const _ z₀) := by
      rw [map_intCast, ← Mer.algebraMap_eq, map_intCast]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (fun z ↦ ∑ j ∈ Finset.range (n + 1), (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z) =
          (fun z ↦ ∑ j ∈ Finset.range n, (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z) +
            (fun _ ↦ ((TL.vget β n : ℤ) : ℂ)) * fv ov₀ (UTN.arg bs n) := by
        funext z; simp [Finset.sum_range_succ]
      rw [this]; exact hs.add ((MeromorphicAt.const _ z₀).mul (mer _ (good_arg hg hnl).1))
    · rw [Finset.sum_range_succ, map_add, hS, map_mul, hk, hv, mk_mul, mk_add, mk_eq_mk]
      exact Eventually.of_forall fun z ↦ by simp [Finset.sum_range_succ]
    · have : (fun z ↦ Complex.exp (jj * ∑ j ∈ Finset.range (n + 1),
            (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z)) =
          (fun z ↦ Complex.exp (jj * ∑ j ∈ Finset.range n,
            (TL.vget β j : ℂ) * fv ov₀ (UTN.arg bs j) z)) *
            (fun z ↦ Complex.exp (jj * fv ov₀ (UTN.arg bs n) z)) ^ (TL.vget β n) := by
        funext z
        simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_range_succ]
        rw [← Complex.exp_int_mul, ← Complex.exp_add]
        ring_nf
      rw [this]; exact hp.mul (hM.zpow _)
    · rw [Finset.prod_range_succ, map_mul, hP, map_zpow₀, hE, mk_zpow_eq, mk_mul, mk_eq_mk]
      refine Eventually.of_forall fun z ↦ ?_
      simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_range_succ]
      rw [← Complex.exp_int_mul, ← Complex.exp_add]
      ring_nf

/-- `∏ (Cⱼ ± i Sⱼ)^{βⱼ} = 1` when `∑ βⱼ bⱼ = 0`. -/
lemma prodE_one (hg : Good z₀ ov₀ (eT bs e)) {jj : ℂ} (hjj : jj = Complex.I ∨ jj = -Complex.I)
    (β : List ℤ) (hβ : ∑ j ∈ Finset.range bs.length, (TL.vget β j : RM.RF z₀ ov₀ (eT bs e)) *
        UE.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) (UTN.arg bs j) = 0) :
    ∏ j ∈ Finset.range bs.length, EG z₀ bs e jj j ^ (TL.vget β j) = 1 := by
  obtain ⟨⟨hs, hS⟩, ⟨hp, hP⟩⟩ := prodE_germ (e := e) hg hjj β bs.length le_rfl
  rw [hβ, map_zero, mk_zero, mk_eq_mk] at hS
  apply (cR z₀ (eT bs e)).injective
  rw [hP, map_one, mk_one, mk_eq_mk]
  filter_upwards [hS] with z hz
  beta_reduce at hz ⊢
  rw [← hz, mul_zero, Complex.exp_zero]

/-- **`TrigRel` for the sines and the cosines of the functions.** -/
theorem trigRel_T (hg : Good z₀ ov₀ (eT bs e)) :
    TL.TrigRel (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e)) bs (sinG z₀ bs e) (cosG z₀ bs e) := by
  intro β hβ
  set F := RM.RF z₀ ov₀ (eT bs e)
  set I' : F := algebraMap ℂ F Complex.I
  have hI2 : ∀ u : F, u = I' ∨ u = -I' → u * u = (-1 : F) • 1 + (0 : F) • u := by
    intro u hu
    have : I' * I' = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    rcases hu with rfl | rfl
    · rw [this]; simp
    · rw [neg_mul_neg, this]; simp
  -- the two evaluations `i ↦ ±I`
  have key : ∀ (s : Bool), QuadraticAlgebra.lift
      ⟨if s then I' else -I', hI2 _ (by cases s <;> simp)⟩
      (∏ j ∈ Finset.range bs.length, TL.zp (sinG z₀ bs e) (cosG z₀ bs e) j (TL.vget β j)) = 1 := by
    intro s
    set jj : ℂ := if s then Complex.I else -Complex.I
    have hjj : jj = Complex.I ∨ jj = -Complex.I := by cases s <;> simp [jj]
    have hu : (if s then I' else -I') = algebraMap ℂ F jj := by
      cases s <;> simp [jj, I']
    rw [map_prod]
    have hzp : ∀ j < bs.length, ∀ k : ℤ, QuadraticAlgebra.lift
        ⟨if s then I' else -I', hI2 _ (by cases s <;> simp)⟩
        (TL.zp (sinG z₀ bs e) (cosG z₀ bs e) j k) = EG z₀ bs e jj j ^ k := by
      intro j hj k
      have htp : QuadraticAlgebra.lift ⟨if s then I' else -I', hI2 _ (by cases s <;> simp)⟩
          (TL.tp (sinG z₀ bs e) (cosG z₀ bs e) j) = EG z₀ bs e jj j := by
        simp only [QuadraticAlgebra.lift_apply_apply, TL.tp, smul_eq_mul, mul_one, hu, EG]
        ring
      have htc : QuadraticAlgebra.lift ⟨if s then I' else -I', hI2 _ (by cases s <;> simp)⟩
          (TL.tc (sinG z₀ bs e) (cosG z₀ bs e) j) = (EG z₀ bs e jj j)⁻¹ := by
        rw [← htp]
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, mul_comm, TL.tp_mul_tc _ _ j (sinG_cosG hg j hj), map_one]
      unfold TL.zp
      by_cases hk : 0 ≤ k
      · rw [if_pos hk, map_pow, htp, ← zpow_natCast, Int.toNat_of_nonneg hk]
      · rw [if_neg hk, map_pow, htc, inv_pow, ← zpow_natCast, ← zpow_neg,
          Int.toNat_of_nonneg (by omega : 0 ≤ -k), neg_neg]
    rw [Finset.prod_congr rfl fun j hj ↦ hzp j (Finset.mem_range.mp hj) _]
    exact prodE_one (e := e) hg hjj β hβ
  set P := ∏ j ∈ Finset.range bs.length, TL.zp (sinG z₀ bs e) (cosG z₀ bs e) j (TL.vget β j)
  have h1 := key true
  have h2 := key false
  simp only [QuadraticAlgebra.lift_apply_apply, if_true, smul_eq_mul, mul_one,
    Bool.false_eq_true, if_false] at h1 h2
  have hI0 : I' ≠ 0 := by simp [I', Complex.I_ne_zero]
  have him : P.im = 0 := by
    have : (2 * I') * P.im = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hI0)
    · exact h
  have hre : P.re = 1 := by rw [him, zero_mul, add_zero] at h1; exact h1
  ext
  · rw [hre]; rfl
  · rw [him]; rfl

end TrigModel

/-! ### Composed theorems -/

section Composed

variable (z₀ : ℂ) (bs : List UE) (e : UTN)

/-- **A decider proved `TOK` decides the functions** `sin bⱼ`, `cos bⱼ` (read as `sinG`, `cosG`
in the field of the germs at `z₀` generated by `z`, the node functions of the shadow and
`exp(i bⱼ)`). -/
theorem tok_real (Td : List UE → UTN → Option Bool) (hT : TOK Td) {ans : Bool}
    (h : Td bs e = some ans) (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact hT bs e ans h ℂ (RM.RF z₀ ov₀ (eT bs e)) (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _)
    (shadow_realizes hg) (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (gen_T hg)

/-- **`trigDep` (dependent exponentials normalized) decides the functions.** -/
theorem trigDep_real (Td : List UE → UTN → Option Bool) (hT : TOK Td) {ans : Bool}
    (h : trigDep Td bs e = some ans) (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact trigDep_spec (Kc := ℂ) Td hT bs e ans h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _)
    (shadow_realizesF hg) (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (gen_T hg)

/-- **A decider proved `TOKR` (with `TrigRel`) decides the functions.** -/
theorem tokr_real (Td : List UE → UTN → Option Bool) (hT : TL.TOKR Td) {ans : Bool}
    (h : Td bs e = some ans) (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact hT bs e ans h ℂ (RM.RF z₀ ov₀ (eT bs e)) (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _)
    (shadow_realizes hg) (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (trigRel_T hg)
    (gen_T hg)

/-- **`trigDep` of a decider `TOKR` decides the functions.** -/
theorem trigDepR_real (Td : List UE → UTN → Option Bool) (hT : TL.TOKR Td) {ans : Bool}
    (h : trigDep Td bs e = some ans) (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact TL.trigDepR_spec (Kc := ℂ) Td hT bs e ans h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _)
    (shadow_realizesF hg) (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (trigRel_T hg)
    (gen_T hg)

/-- **The linearization `TL.trigLin` (integer relations between the arguments) decides the
functions.** -/
theorem trigLin_real (Td : List UE → UTN → Option Bool) (hT : TOK Td) {ans : Bool}
    (h : TL.trigLin Td bs e = some ans) (hg : Good z₀ ov₀ (eT bs e)) :
    ans = true ↔ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact TL.trigLin_spec (Kc := ℂ) Td hT bs e ans h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _)
    (shadow_realizesF hg) (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (trigRel_T hg)
    (gen_T hg)

/-- **`trigLinK` without hypothesis decides the functions** (an answer `some none`). -/
theorem trigLinK_none_real (Td : List UE → UTN → Option (Option UE)) (hT : TOKN Td)
    (h : TL.trigLinK Td bs e = some none) (hg : Good z₀ ov₀ (eT bs e)) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact TL.trigLinK_none_spec (Kc := ℂ) Td hT bs e h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
    (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _)
    (shadow_realizesF hg) (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (trigRel_T hg)
    (gen_T hg)

/-- **`trigDepK` without hypothesis decides the functions** (an answer `some none`). -/
theorem trigDepK_none_real (Td : List UE → UTN → Option (Option UE)) (hT : TOKN Td)
    (h : trigDepK Td bs e = some none) (hg : Good z₀ ov₀ (eT bs e)) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov₀ (eT bs e))
  exact trigDepK_spec (Kc := ℂ) Td hT bs e none h (fun _ ↦ rfl) (xR z₀ ov₀ (eT bs e))
    (ρR z₀ ov₀ (eT bs e)) (sinG z₀ bs e) (cosG z₀ bs e) (xR_deriv _) (shadow_realizesF hg)
    (sinG_deriv hg) (cosG_deriv hg) (sinG_cosG hg) (gen_T hg) (fun w hw ↦ by cases hw)

/-- **A decider `TOKN` without hypothesis decides the functions** (an answer `some none`). -/
theorem tokn_none_real (Td : List UE → UTN → Option (Option UE)) (hT : TOKN Td)
    (h : Td bs e = some none) (hg : Good z₀ ov₀ (eT bs e)) :
    ¬ HasElementaryIntegral (UTN.val (xR z₀ ov₀ (eT bs e)) (ρR z₀ ov₀ (eT bs e))
      (sinG z₀ bs e) (cosG z₀ bs e) e) :=
  tokn_real z₀ bs e Td hT h hg fun w hw ↦ by cases hw

end Composed

end LW

/-! ### Two offsets `η₁ √a`, `η₂ √b` (`TrigMu2`) -/

/-- **`I η₁ √a` and `I η₂ √b` are linearly independent over `ℚ`** when `η₁`, `η₂` are nonzero
and `a b` is not a square (for instance two distinct squarefree numbers, one of them `1`). -/
theorem muLinIndep (a b : ℕ) (η₁ η₂ : ℚ) (hab : ¬ IsSquare (a * b)) (h₁ : η₁ ≠ 0)
    (h₂ : η₂ ≠ 0) :
    LinearIndependent ℚ ![Complex.I * ((η₁ : ℂ) * (Real.sqrt a : ℂ)),
      Complex.I * ((η₂ : ℂ) * (Real.sqrt b : ℂ))] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ha : a ≠ 0 := by rintro rfl; exact hab ⟨0, by simp⟩
  have hb : b ≠ 0 := by rintro rfl; exact hab ⟨0, by simp⟩
  have hR : (s : ℝ) * η₁ * Real.sqrt a + (t : ℝ) * η₂ * Real.sqrt b = 0 := by
    have h' : Complex.I * (((s * η₁ : ℚ) : ℂ) * (Real.sqrt a : ℂ) +
        ((t * η₂ : ℚ) : ℂ) * (Real.sqrt b : ℂ)) = 0 := by
      rw [← hst, Rat.smul_def, Rat.smul_def]; push_cast; ring
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h Complex.I_ne_zero
    · have : (((s * η₁ : ℚ) : ℝ) * Real.sqrt a + ((t * η₂ : ℚ) : ℝ) * Real.sqrt b : ℝ) = 0 := by
        exact_mod_cast h
      push_cast at this
      linarith
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hb)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero ha)
  have hirr : Irrational (Real.sqrt ((a * b : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr hab
  have hsq : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt a * Real.sqrt b := by
    push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
  by_cases hs : s = 0
  · subst hs
    refine ⟨rfl, ?_⟩
    have : (t : ℝ) * η₂ * Real.sqrt b = 0 := by simpa using hR
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact_mod_cast h
      · exact absurd (by exact_mod_cast h) h₂
    · exact absurd h hsb.ne'
  · exfalso
    apply hirr
    refine ⟨-(t * η₂ * b) / (s * η₁), ?_⟩
    rw [hsq]
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    have h1' : (η₁ : ℝ) ≠ 0 := by exact_mod_cast h₁
    have hbb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (Nat.cast_nonneg _)
    push_cast
    field_simp
    linear_combination (-(Real.sqrt b)) * hR + (t : ℝ) * η₂ * hbb

lemma isAlgebraic_muArg (a : ℕ) (η : ℚ) :
    IsAlgebraic ℚ (Complex.I * ((η : ℂ) * (Real.sqrt a : ℂ))) := by
  have hI : IsAlgebraic ℚ Complex.I :=
    ⟨X ^ 2 + 1, by intro h; have := congrArg (Polynomial.natDegree) h; simp at this,
      by simp [Complex.I_sq]⟩
  have hs : IsAlgebraic ℚ (Real.sqrt a : ℂ) := by
    refine ⟨X ^ 2 - C (a : ℚ), X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    have : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    rw [this]; simp
  exact hI.mul ((isAlgebraic_algebraMap (η : ℚ)).mul hs)

/-- A non-square, by the integer square root (the check printed by the tool). -/
lemma not_isSquare_of_sqrt {n : ℕ} (h : Nat.sqrt n * Nat.sqrt n ≠ n) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  exact h (by rw [Nat.sqrt_eq])

namespace RM

/-- **The deciders of `TrigMu2` decide the functions**, `MuIndep` proved: the placeholders
`US.mu η₁`, `US.mu η₂` stand for `exp(i h₁)`, `exp(i h₂)` with `h₁ = c₁ √a`, `h₂ = c₂ √b`,
`c₁ c₂ ≠ 0` rational and `a b` not a square (Lindemann–Weierstrass, from Schanuel's theorem). -/
theorem uoks2_real_sqrt {η₁ η₂ : ℚ} {D : UE → Option Bool} (hD : UOKS2 η₁ η₂ D) {e : UE}
    {ans : Bool} (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e)
    (hm₁ : US.mu η₁ ∈ e.nodes) (hm₂ : US.mu η₂ ∈ e.nodes) (a b : ℕ) (c₁ c₂ : ℚ)
    (hab : ¬ IsSquare (a * b)) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hμ₁ : ov (US.mu η₁) = some (Complex.exp (Complex.I * ((c₁ : ℂ) * (Real.sqrt a : ℂ)))))
    (hμ₂ : ov (US.mu η₂) = some (Complex.exp (Complex.I * ((c₂ : ℂ) * (Real.sqrt b : ℂ))))) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) := by
  refine uoks2_real hD h z₀ ov hg hm₁ hm₂ ![Complex.I * ((c₁ : ℂ) * (Real.sqrt a : ℂ)),
    Complex.I * ((c₂ : ℂ) * (Real.sqrt b : ℂ))] hμ₁ hμ₂ (muLinIndep a b c₁ c₂ hab hc₁ hc₂) ?_
  intro i
  fin_cases i
  · exact isAlgebraic_muArg a c₁
  · exact isAlgebraic_muArg b c₂

end RM

end Uni
