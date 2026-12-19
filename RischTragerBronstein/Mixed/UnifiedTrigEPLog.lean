import RischTragerBronstein.Mixed.UnifiedExpSumLog
import RischTragerBronstein.Mixed.UnifiedTrigRtLN
import RischTragerBronstein.Mixed.UnifiedExpPolyParam

/-!
# Mixed `{log(R(w)), atan(R(w)), exp(P(w)), sin/cos(Q(w))}` over `ℚ(w)` and linear roots (a173)

`UnifiedExpSumLog` (`xlDecide`, `tDecideXL`) restricts the base logarithm `log u` to affine
`u = α x + β` (`affChk`), so after the substitution `w = √(x + 2)` (`x = w² − 2`) it refuses
`exp(w) cos(w) log(w² − 2)` (`exp(√(x + 2)) cos(√(x + 2)) log x`).

1. **General primitive base `B = C(x)(v)`** (`v = log u(x)` or `v = atan u(x)` with `u ∈ ℚ(x)`):
   whenever `Iη = CPoly.integrateRational En Ed` (`v′ = P x En / P x Ed`) passes
   `CPoly.rationalCheck En Ed Iη` with `!CPoly.isZero Iη.r`, `v′` is not a derivative in `C(x)`
   (`no_prim_ratCheck`: `rationalCheck_sound_map` + `eq_zero_of_deriv_eq_proper_fraction` over
   `(constants E)(x)`). Hence `v` is transcendental over `C(x)` (`transcendental_primBase`),
   `e′ = μ e` (`μ ∈ C[x]`, `μ ≠ 0`) has no non-zero solution in `C(x)(v)` (`hom_primBase`), and
   any sum of exponential monomials `∑ₖ aₖ t^{eₖ}` (`aₖ ∈ C(x, v)`) splits by characters
   (`hasElementaryIntegral_term_of_sum_primBase`), each term decided by `Tower.decide3` of shape
   `expPrim` over `ℚ(i)` (`xlPFor`, `xlPDecide`, `xlPDecide_ok : UOK xlPDecide`).

2. **Single-argument and multi-argument trig composition with `w = root(k, α x + β)`**:
   * `tDecideXLP` (`TOK tDecideXLP`): `runTrigN xlPDecide`;
   * `tDecideEPLog1` (`tDecideEPLog1_spec`): `runTrigG xlPDecide`, composed with `tDecideRtLG`
     in `tDecideRtEPLog` (`tDecideRtEPLog_spec`, covering both `r = x` and `r = α x + β`);
   * `tDecideRtLGN` (`tDecideRtLGN_tok : TOK D → TOK (tDecideRtLGN D r k)`): `rtSigLN` lifted to
     several trigonometric arguments (`UTN`), and `tDecideRtXLN` (`TOK tDecideRtXLN`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Base

variable {E : Type*} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

variable (x : E)

lemma P_mem_Fl (vs : List E) (q : CPoly ℚ) : _root_.Biquad.P x q ∈ Fl x vs := by
  unfold _root_.Biquad.P
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact mul_mem (const_mem_Fl x vs (Differential.deriv_ratCast_L _)) (pow_mem (x_mem_Fl x vs) i)

/-- **`P x En / P x Ed` is not a derivative in `C(x)`** when its rational integral has a non-zero
logarithmic residual `Iη.r`, for any field of constants. -/
lemma no_prim_ratCheck (hx : x′ = 1) (En Ed : CPoly ℚ) (Iη : CPoly.RationalIntegral ℚ)
    (_hEd : CPoly.isZero Ed = false) (hc : CPoly.rationalCheck En Ed Iη = true)
    (hr : CPoly.isZero Iη.r = false) (b : E) (hb : b ∈ Fl x [])
    (h : b′ = _root_.Biquad.P x En / _root_.Biquad.P x Ed) : False := by
  classical
  let Cc := constants E
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have htrx : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hx]; exact one_ne_zero)
  have hw : x′ = aeval x (1 : Cc[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := Cc) x
  let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
  let _ : Differential Cc⟮x⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have hFR : IsFractionRing Cc[X] Cc⟮x⟯ := isFractionRing_adjoin_simple x htrx
  have hDA : DifferentialAlgebra Cc[X] Cc⟮x⟯ := differentialAlgebra_adjoin_simple x 1 hw
  have hDx : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hCc0 P
  set ι : ℚ →+* Cc := algebraMap ℚ Cc
  obtain ⟨hdecη, hsqη, hdegη⟩ :=
    CPoly.rationalCheck_sound_map (K := Cc⟮x⟯) ι hDx En Ed Iη hc
  have hr0 : (CPoly.toPoly Iη.r).map ι ≠ 0 := by
    intro h0
    have h1 : CPoly.toPoly Iη.r = 0 :=
      Polynomial.map_injective _ ι.injective (by rw [h0, Polynomial.map_zero])
    rw [← CPoly.isZero_iff] at h1
    rw [h1] at hr
    exact Bool.noConfusion hr
  have hb' : b ∈ (Cc⟮x⟯ : IntermediateField Cc E) := hb
  set b₀ : Cc⟮x⟯ := ⟨b, hb'⟩
  have hcoe : ∀ q : CPoly ℚ,
      ((algebraMap Cc[X] Cc⟮x⟯ ((CPoly.toPoly q).map ι) : Cc⟮x⟯) : E) =
        _root_.Biquad.P x q := fun q ↦ by
    rw [algebraMap_adjoinSimple, aeval_map_algebraMap]
    rfl
  have hb₀' : b₀′ = algebraMap Cc[X] Cc⟮x⟯ ((CPoly.toPoly En).map ι) /
      algebraMap Cc[X] Cc⟮x⟯ ((CPoly.toPoly Ed).map ι) := by
    apply Subtype.ext
    rw [coe_deriv_of_derivClosed, IntermediateField.coe_div, hcoe, hcoe]
    exact h
  refine hr0 (eq_zero_of_deriv_eq_proper_fraction (K := Cc⟮x⟯) hDx _ _ hsqη hdegη
    (b₀ - (algebraMap Cc[X] Cc⟮x⟯ ((CPoly.toPoly Iη.gn).map ι) /
      algebraMap Cc[X] Cc⟮x⟯ ((CPoly.toPoly Iη.gd).map ι) +
      algebraMap Cc[X] Cc⟮x⟯ ((CPoly.toPoly Iη.Q).map ι))) ?_)
  rw [CPoly.deriv_sub', hb₀', hdecη]
  ring

/-- `v` (`v′ = P x En / P x Ed`, non-exact in `C(x)`) is transcendental over `C(x)`. -/
lemma transcendental_primBase (hx : x′ = 1) (v : E) (En Ed : CPoly ℚ)
    (Iη : CPoly.RationalIntegral ℚ) (hEd : CPoly.isZero Ed = false)
    (hc : CPoly.rationalCheck En Ed Iη = true) (hr : CPoly.isZero Iη.r = false)
    (hv : v′ = _root_.Biquad.P x En / _root_.Biquad.P x Ed) :
    Transcendental (Fl x []) v := by
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  let _ : Differential (Fl x []) := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra (Fl x []) E := differentialAlgebra_of_derivClosed hcl
  have _ : CharZero (Fl x []) := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set η : Fl x [] := ⟨_root_.Biquad.P x En / _root_.Biquad.P x Ed,
    div_mem (P_mem_Fl x [] En) (P_mem_Fl x [] Ed)⟩
  have hv' : v′ = algebraMap (Fl x []) E η := hv
  exact transcendental_primitive η hv' fun b hb ↦ by
    have hb' := congrArg Subtype.val hb
    rw [coe_deriv_of_derivClosed] at hb'
    exact no_prim_ratCheck x hx En Ed Iη hEd hc hr b b.2 hb'

set_option maxHeartbeats 1600000 in
-- degree comparison in C(x)(v)
/-- **No exponential of a polynomial in `C(x)(v)`**: `e′ = μ e` with `μ ≠ 0` a polynomial in `x`
forces `e = 0`. -/
theorem hom_primBase (hx : x′ = 1) (v : E) (En Ed : CPoly ℚ) (Iη : CPoly.RationalIntegral ℚ)
    (hEd : CPoly.isZero Ed = false) (hc : CPoly.rationalCheck En Ed Iη = true)
    (hr : CPoly.isZero Iη.r = false)
    (hv : v′ = _root_.Biquad.P x En / _root_.Biquad.P x Ed)
    (μ : E) (hμ : μ ∈ PX x) (hμ0 : μ ≠ 0) (e : E) (he : e ∈ Fl x [v])
    (h : e′ = μ * e) : e = 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_primBase x hx v En Ed Iη hEd hc hr hv
  have hη0 : _root_.Biquad.P x En / _root_.Biquad.P x Ed ∈ Fl x [] :=
    div_mem (P_mem_Fl x [] En) (P_mem_Fl x [] Ed)
  have hμ1 : μ ∈ Fl x [] := PX_le_Fl x [] hμ
  have hbase : ∀ y ∈ Fl x [], y′ = μ * y → y = 0 := fun y hy hyd ↦
    hom_base' x hx μ hμ hμ0 y hy hyd
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hη0 hμ1 hbase
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have hinj : Function.Injective (aeval v : M[X] →ₐ[M] E) := transcendental_iff_injective.mp htr0
  obtain ⟨η, hηdef⟩ : ∃ η : M,
      (η : E) = _root_.Biquad.P x En / _root_.Biquad.P x Ed :=
    ⟨⟨_, hη0⟩, rfl⟩
  obtain ⟨μM, hμM⟩ : ∃ μM : M, (μM : E) = μ := ⟨⟨_, hμ1⟩, rfl⟩
  have hw : v′ = aeval v (C η) := by
    rw [aeval_C]
    change v′ = (η : E)
    rw [hηdef, hv]
  have he' : e ∈ (M⟮v⟯ : IntermediateField M E) := by
    have h1 : e ∈ Fl x [] ⊔ (constants E)⟮v⟯ := he
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨P, D, hPD⟩ := (mem_adjoin_simple_iff M e).mp he'
  by_cases hD0 : aeval v D = 0
  · rw [hPD, hD0, div_zero]
  have hDne : D ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  have hdP := deriv_aeval_eq_implicitDeriv v (C η) hw P
  have hdD := deriv_aeval_eq_implicitDeriv v (C η) hw D
  have hpoly : D * implicitDeriv (C η) P - P * implicitDeriv (C η) D = C μM * (P * D) := by
    apply hinj
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, ← hdP, ← hdD, aeval_C]
    change _ = (μM : E) * _
    rw [hμM]
    rw [hPD, Derivation.leibniz_div] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    linear_combination h
  by_cases hP0 : P = 0
  · rw [hPD, hP0, map_zero, zero_div]
  exfalso
  have hdegI : ∀ Y : M[X], (implicitDeriv (C η) Y).natDegree ≤ Y.natDegree := fun Y ↦ by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hk,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_lt hk), map_zero, zero_mul, mul_zero,
      add_zero]
  have htop : ∀ Y : M[X], (implicitDeriv (C η) Y).coeff Y.natDegree = (Y.leadingCoeff)′ :=
    fun Y ↦ by
      rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
        mul_zero, add_zero, coeff_natDegree]
  have hc1 : (D * implicitDeriv (C η) P).coeff (D.natDegree + P.natDegree) =
      D.leadingCoeff * (P.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI P), htop, coeff_natDegree]
  have hc2 : (P * implicitDeriv (C η) D).coeff (P.natDegree + D.natDegree) =
      P.leadingCoeff * (D.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI D), htop, coeff_natDegree]
  have hc3 : (C μM * (P * D)).coeff (P.natDegree + D.natDegree) =
      μM * (P.leadingCoeff * D.leadingCoeff) := by
    rw [coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, coeff_natDegree,
      coeff_natDegree]
  have hc4 : D.leadingCoeff * (P.leadingCoeff)′ - P.leadingCoeff * (D.leadingCoeff)′ =
      μM * (P.leadingCoeff * D.leadingCoeff) := by
    rw [← hc1, ← hc3, ← hpoly, coeff_sub, add_comm D.natDegree P.natDegree, hc2]
  have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hlD : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hDne
  have hy : (P.leadingCoeff / D.leadingCoeff)′ = μM * (P.leadingCoeff / D.leadingCoeff) := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    linear_combination hc4
  have hyE := congrArg Subtype.val hy
  rw [coe_deriv_of_derivClosed] at hyE
  have hy0 := hbase _ (P.leadingCoeff / D.leadingCoeff).2 (by
    rw [hyE]
    change (μM : E) * _ = _
    rw [hμM])
  have hy1 : P.leadingCoeff / D.leadingCoeff = 0 := Subtype.ext hy0
  rcases div_eq_zero_iff.mp hy1 with h1 | h1
  · exact hlP h1
  · exact hlD h1

end Base

section Main

variable {L : Type*} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

lemma map_P_rat {E : Type*} [Field E] [CharZero E] (ψ : L →+* E) (x : L) (q : CPoly ℚ) :
    ψ (_root_.Biquad.P x q) = _root_.Biquad.P (ψ x) q := by
  unfold _root_.Biquad.P
  rw [aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (ψ.comp (algebraMap ℚ L)) (algebraMap ℚ E), ← aeval_def]

set_option maxHeartbeats 3200000 in
-- embedding into the elementary extension and character splitting
/-- **Sums of exponentials of polynomials over `C(x)(v)` (`v` any non-exact primitive over `ℚ(x)`)
split.** -/
theorem hasElementaryIntegral_term_of_sum_primBase (x : L) (hx : x′ = 1) (v : L)
    (En Ed : CPoly ℚ) (Iη : CPoly.RationalIntegral ℚ) (hEd : CPoly.isZero Ed = false)
    (hc : CPoly.rationalCheck En Ed Iη = true) (hr : CPoly.isZero Iη.r = false)
    (hv : v′ = _root_.Biquad.P x En / _root_.Biquad.P x Ed)
    (gs : List (L × L)) (hgs : GenP x gs)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : L | c′ = 0}))
    (terms : List (List ℤ × L)) (hterms : ∀ p ∈ terms, p.2 ∈ RXV x v)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup) (w : List ℤ × L) (hw : w ∈ terms)
    (hw0 : lin gs w.1 ≠ 0)
    (h : HasElementaryIntegral ((terms.map (termVal' gs)).sum)) :
    HasElementaryIntegral (termVal' gs w) := by
  classical
  obtain ⟨E, _, _, _, _, hE, G, hG⟩ := h
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  set mp : L × L → E × E := fun g ↦ (ψ g.1, ψ g.2) with hmp
  set mt : List ℤ × L → List ℤ × E := fun p ↦ (p.1, ψ p.2) with hmt
  set xE := ψ x with hxEd
  set vE := ψ v with hvEd
  have hxE : xE′ = 1 := by rw [hψd, hx, map_one]
  have hvE : vE′ = _root_.Biquad.P xE En / _root_.Biquad.P xE Ed := by
    rw [hψd, hv, map_div₀, map_P_rat, map_P_rat]
  have hvalt : ∀ p : List ℤ × L, ψ (termVal' gs p) = termVal' (gs.map mp) (mt p) := fun p ↦ by
    simp only [termVal', hmt, hmp, map_mul, mono_map]
  have hval : ψ ((terms.map (termVal' gs)).sum) =
      ((terms.map mt).map (termVal' (gs.map mp))).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  have hlinE : ∀ c : List ℤ, lin (gs.map mp) c = ψ (lin gs c) := fun c ↦ lin_map ψ gs c
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (Vsp (gs.map mp)).toAddSubgroup := ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = ψ (lin gs c) := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc'⟩ := exists_lin_of_mem_Vsp (gs.map mp) (y := μ) hμ
    exact ⟨c, by rw [← hc', hlinE]⟩
  have hlinP : ∀ c : List ℤ, ψ (lin gs c) ∈ PX xE := fun c ↦
    PX_map ψ hψd x (lin_mem_PX x gs hgs c).1
  have hB : BaseOK xE [vE] A :=
    { closed := by
        have h0 : DerivClosed (Fl xE []) := derivClosed_Fl' xE [] (fun _ h ↦ by cases h) hxE
        change DerivClosed (Fl xE [] ⊔ (constants E)⟮vE⟯)
        refine h0.adjoin vE ?_
        rw [hvE]
        exact (le_sup_left : Fl xE [] ≤ _)
          (div_mem (P_mem_Fl xE [] En) (P_mem_Fl xE [] Ed))
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PX_le_Fl xE [vE] (hlinP c)
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact hom_primBase xE hxE vE En Ed Iη hEd hc hr hvE _ (hlinP c) hμ0 e he heq }
  have hRXV : ∀ a : L, a ∈ RXV x v → ψ a ∈ Fl xE [vE] := by
    intro a ha
    have hle : RXV x v ≤ (Fl xE [vE]).toSubfield.comap ψ := by
      rw [RXV, Subfield.closure_le]
      rintro z (rfl | rfl | hz)
      · change xE ∈ Fl xE [vE]
        exact x_mem_Fl xE _
      · change vE ∈ Fl xE [vE]
        exact mem_Fl_of_mem xE [vE] (List.mem_singleton_self _)
      · change ψ z ∈ Fl xE [vE]
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hgsE : GenB xE [vE] A (gs.map mp) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2, -, p, hp, hp'⟩ := hgs g' hg'
    refine ⟨(map_ne_zero_iff _ ψ.injective).mpr h1, ?_, ?_, ψ p,
      PX_le_Fl xE [vE] (PX_map ψ hψd x hp), ?_⟩
    · simp only [hmp]
      rw [hψd, h2, map_mul]
    · rw [hAdef]
      exact Submodule.subset_span (List.mem_map_of_mem (List.mem_map_of_mem hg'))
    · simp only [hmp]
      rw [hψd, hp']
  set Ftop := Fl xE ((gs.map mp).map Prod.fst ++ [vE]) with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have ha := gen a
    have hle : Subfield.closure (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪
        {c : L | c′ = 0}) ≤ Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | hz
        · change xE ∈ Ftop
          exact x_mem_Fl xE _
        · change vE ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_right _ (List.mem_singleton_self _))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
          change ψ g.1 ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_left _
            (List.mem_map.mpr ⟨mp g, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
      · change ψ z ∈ Ftop
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl xE _ hz
    exact fun z hz ↦ this hz
  have htermsE : ∀ p ∈ terms.map mt, p.2 ∈ Fl xE [vE] := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hRXV _ (hterms q hq)
  have hndE : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1).Nodup := by
    have h1 : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1) =
        (terms.map fun p ↦ lin gs p.1).map ψ := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ hlinE p.1
    rw [h1]
    exact hnd.map ψ.injective
  obtain ⟨ι, s, c, u, v', hdata, hv', heq⟩ := liouville_strong hE _ G hG
  obtain ⟨y, -, hy⟩ := liou_split_dep hB s c (fun i hi ↦ (hdata i hi).1) (gs.map mp) hgsE
    (terms.map mt) htermsE hndE u v'
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩)
    (hcf _ hv') (by rw [← hval]; exact heq) (mt w) (List.mem_map_of_mem hw)
    (by
      change lin (gs.map mp) w.1 ≠ 0
      rw [hlinE]
      exact (map_ne_zero_iff _ ψ.injective).mpr hw0)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hE,
    y * mono (gs.map mp) w.1, ?_⟩
  rw [Derivation.leibniz, mono_deriv' (gs.map mp) w.1
    (fun g hg ↦ ⟨(hgsE g hg).1, (hgsE g hg).2.1⟩)]
  change _ = ψ (termVal' gs w)
  rw [hvalt]
  simp only [termVal', hmt, smul_eq_mul]
  simp only [hmt] at hy
  linear_combination (mono (gs.map mp) w.1) * hy

end Main

end XB

end Differential

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The primitive node `log u` or `atan u`. -/
def primNodeU (atan : Bool) (u : UE) : UE := if atan then .atan u else .log u

/-- **Sums of exponentials of polynomials over `ℚ(i)(x)(v)`, `v = log u` or `atan u` for any
rational `u ∈ ℚ(x)` whose rational integral has a non-zero logarithmic part.** -/
def xlPFor (atan : Bool) (u e : UE) : Option Bool :=
  let pN := primNodeU atan u
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = pN) ||
          decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) && decide (pN ∈ e.nodes) then
      (primED atan u).bind fun ED ↦
        let Iη := CPoly.integrateRational ED.1 ED.2
        if primChk atan u ED.1 ED.2 && !isZero ED.2 && CPoly.rationalCheck ED.1 ED.2 Iη &&
            !isZero Iη.r then
          (polys fIae (expNodes e)).bind fun ps ↦
            (xparN pN (expNodes e) e).bind fun l ↦
              clsAns fIae ps ((grpX l).map fun s ↦
                (s, decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps s))
        else none
    else none
  else none

/-- **Sums of exponentials of polynomials over `ℚ(i)(x)(v)`** (`v` one `log u` or `atan u`). -/
def xlPDecide (e : UE) : Option Bool :=
  match primNodes e with
  | [(isAt, u)] => xlPFor isAt u e
  | _ => none

/-- **Sines and cosines of several polynomial arguments, with exponentials of polynomials, over a
logarithm or arctangent `log u` / `atan u`, `u ∈ ℚ(x)`**: `runTrigN` with `xlPDecide`. -/
def tDecideXLP (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xlPDecide bs e else none

/-- **Single-argument trigonometric expression with `exp(P(x))` and `log(R(x))` / `atan(R(x))`**:
`runTrigG xlPDecide`. -/
def tDecideEPLog1 (b : UE) (e : UT) : Option Bool :=
  if xcount (e.read b) ≤ 256 then runTrigG xlPDecide b e else none

section SpecP

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field ℚ(i) as a field of constants, the primitive base, then the terms one by one
/-- **`xlPFor` is correct** (the shape of `uDecideS_spec`). -/
theorem xlPFor_spec (atan : Bool) (u e : UE) (ans : Bool) (h : xlPFor atan u e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlPFor at h
  dsimp only at h
  set pN := primNodeU atan u
  split_ifs at h with hf hN
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨hnodes0, hκm⟩, hbm⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : pN ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  set Iη := CPoly.integrateRational ED.1 ED.2
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hpc, hEd⟩, hrc⟩, hr0⟩ := hchk
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hps hl
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = pN ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ pN := ⟨_, rfl⟩
  have hpd : v′ = P x ED.1 / P x ED.2 := by
    rw [hvdef]
    cases atan <;> exact prim_deriv _ u ED.1 ED.2 hpc hC x ρ hx e hR hbm
  have hvι : v′ = eval₂ ι x (toPoly (castNF fIae ED.1)) /
      eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative Q) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]; rfl
  have hgsP : Differential.XP.GenP x gs := by
    intro g hg
    rw [hgsdef] at hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    refine ⟨h2, h1, ?_, UE.val x ρ a, ?_, rfl⟩
    · show (UE.val x ρ a)′ ∈ _
      rw [hv, deriv_eval₂_const ι hιc x hx]
      exact eval₂_mem_PX ι hιc x _
    · rw [hv]
      exact eval₂_mem_PX ι hιc x _
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgsP g hg).1, (hgsP g hg).2.1⟩
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]
        exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative Q) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  obtain ⟨x1, x2⟩ := xparN_spec x ρ pN ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpXN_spec x ρ pN ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  have hchar : ∀ c : List ℤ, Differential.lin gs c =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps c))) := fun c ↦ by
    rw [hgsdef, hlin c, toPoly_deriv]
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      eval₂ ι x (derivative (toPoly (qcomb ps c))) * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlin]
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEn pN c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c :=
    fun c t t₂ ht ↦ by
      rw [hvdef]
      exact toMEn_val x ρ pN _ rfl rfl hιg c t ht
  have hGD : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      gDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) ps c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold gDecL at hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expPrim_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) _ _ _ (qcomb ps c) (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι (hmd c) (hm0 c) (ns.map ρ) hts
      (genT _) t
  have hZ : ∀ (c : UE) (bz : Bool),
      zDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecL at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGD w t bz hw
    rw [hvc c t _ ht] at key
    exact key
  have hT : ∀ s ∈ l', ∀ b' : Bool,
      decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s _ b' hb'
    unfold decTL at hb'
    split_ifs at hb' with hz
    · have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
        rw [← toPoly_deriv]
        exact (CPoly.isZero_iff _).mp hz
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [hmd, hz', eval₂_zero, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecL at hb'
      obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      have key := hGD s.1 (ME.mul t (ME.atom 2)) b' hb'
      have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
          (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
        rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]; rfl
      rw [hv'] at key
      exact key
  obtain ⟨dT, hdT⟩ : ∃ dT : XT → Option Bool,
      dT = decTL fIae (castNF fIae ED.1) (castNF fIae ED.2) pN ps := ⟨_, rfl⟩
  rw [← hdT] at h hT
  have hds : ∀ s ∈ l', (s, dT s) ∈ l'.map fun s ↦ (s, dT s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold clsAns at h
  split_ifs at h with hall hbt hany
  · obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [hvale]
    refine hei_list_sum _ l' fun s hs ↦ ?_
    have h1 := List.all_eq_true.mp hbt _ (hds s hs)
    rw [beq_iff_eq] at h1
    exact (hT s hs true h1).mpr rfl
  · obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exfalso
    obtain ⟨sd, hsd, hs'⟩ := List.any_eq_true.mp hany
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs'
    obtain ⟨⟨hsd', hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := by
      rw [hchar]
      intro h0
      have h1 := eval₂_x_inj ι hιc x hx _ h0
      rw [zeroCh, (CPoly.isZero_iff _).mpr h1] at hsz
      cases hsz
    have hmain := Differential.XB.hei_term_of_class (Differential.XB.RXV x v)
      (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)))
      gs hgs2
      (fun G c1 c2 w hw hw0 hEG ↦
        Differential.XB.hasElementaryIntegral_term_of_sum_primBase x hx v ED.1 ED.2 Iη hEd hrc hr0
          hpd gs hgsP gen G c2 c1 w hw hw0 hEG)
      (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t, ht⟩ := g1 s' hs'
        rw [hvdef]
        exact toMEn_RXV x ρ pN hκ' s'.2 t ht)
      (by rw [List.map_map]; exact g2)
      (s.1, UE.val x ρ s.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) hsz'
      (fun q hq hne hc ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        rw [htv]
        have h1 := List.all_eq_true.mp hsing _ (hds s' hs')
        rw [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | h1
        · exfalso
          rw [otherCh, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          rcases h1 with h1 | h1
          · have := List.inj_on_of_nodup_map g2 hs' hs h1
            rw [this] at hne
            exact hne rfl
          · simp only at hc
            rw [hchar, hchar] at hc
            have h2 : eval₂ ι x (toPoly (CPoly.sub (CPoly.deriv (qcomb ps s'.1))
                (CPoly.deriv (qcomb ps s.1)))) = 0 := by
              rw [toPoly_sub, eval₂_sub, hc, sub_self]
            have h3 := eval₂_x_inj ι hιc x hx _ h2
            rw [(CPoly.isZero_iff _).mpr h3] at h1
            cases h1
        · exact (hT s' hs' true h1).mpr rfl)
      (by
        rw [List.map_map]
        have h1 : (l'.map (Differential.XP.termVal' gs ∘ fun s : XT ↦ (s.1, UE.val x ρ s.2))) =
            l'.map (tvx x ρ ns) := List.map_congr_left fun s' _ ↦ htv s'
        rw [h1, ← hvale]
        exact hE)
    rw [htv] at hmain
    have := (hT s hs false hsd').mp hmain
    cases this

/-- **`xlPDecide` is correct** (the shape of `uDecideS_spec`). -/
theorem xlPDecide_spec (e : UE) (ans : Bool) (h : xlPDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xlPDecide at h
  split at h
  · exact xlPFor_spec _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem xlPDecide_ok : UOK xlPDecide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xlPDecide_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **`tDecideXLP` is correct.** -/
theorem tDecideXLP_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXLP bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXLP at h
  split_ifs at h
  exact runTrigN_spec xlPDecide xlPDecide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **`tDecideEPLog1` is correct** (the shape of `tDecide_spec`). -/
theorem tDecideEPLog1_spec (b : UE) (e : UT) (ans : Bool)
    (h : tDecideEPLog1 b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideEPLog1 at h
  split_ifs at h
  exact runTrigG_spec xlPDecide xlPDecide_ok b e ans h hC x ρ S C hx hR hS hCd hSC hG

end SpecP

theorem tDecideXLP_tok : TOK tDecideXLP :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXLP_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-! ### `w = root(k, α x + β)` with `tDecideEPLog1` and multi-argument `UTN` -/

/-- Single-argument trig + `{exp, log/atan}` after `w = root(k, α x + β)` (`r = x` or linear). -/
def tDecideTEPL (b : UE) (e : UT) : Option Bool :=
  (tDecideTE b e).orElse fun _ ↦ tDecideEPLog1 b e

theorem tDecideTEPL_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecideTEPL b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideTEPL at h
  rcases orElse_some_T h with h | h
  · exact tDecideTE_spec b e ans h hC x ρ S C hx hR hS hCd hSC hG
  · exact tDecideEPLog1_spec b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **`tDecideRtLG` with `tDecide`, `tDecideEP` and `tDecideEPLog1`** on `root(r, k)` (`r` linear,
including `r = x`). Decides `exp(√(x + 2)) cos(√(x + 2)) log x`, `exp(√x) sin(√x) log x`, etc. -/
def tDecideRtEPLog (k : ℕ) (r : UE) (b : UE) (e : UT) : Option Bool :=
  (linOf r).bind fun (βα : ℚ × ℚ) ↦ tDecideRtLG tDecideTEPL r k βα.2 βα.1 b e

theorem tDecideRtEPLog_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (r : UE) (b : UE) (e : UT) (ans : Bool) (h : tDecideRtEPLog k r b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideRtEPLog at h
  obtain ⟨⟨β, α⟩, hlin, h⟩ := Option.bind_eq_some_iff.mp h
  exact tDecideRtLG_spec tDecideTEPL
    (fun b₀ e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG' ↦
      tDecideTEPL_spec b₀ e₀ ans h hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG')
    r k α β b e ans h hlin hC x ρ S C hx hR hS hCd hSC hG

/-- `rtSigLN` lifted to multi-argument trigonometric expressions `UTN`. -/
def rtSigUTN (r : UE) (k : ℕ) (α β : ℚ) : UTN → Option UTN
  | .u e => (rtSigLN r k α β e).map .u
  | .add a b => (rtSigUTN r k α β a).bind fun a' ↦ (rtSigUTN r k α β b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigUTN r k α β a).bind fun a' ↦ (rtSigUTN r k α β b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigUTN r k α β a).map .neg
  | .inv a => (rtSigUTN r k α β a).map .inv
  | .sinK j m => some (.sinK j m)
  | .cosK j m => some (.cosK j m)

lemma rtSigUTN_core (r : UE) (k : ℕ) (α β : ℚ) : ∀ (e e' : UTN), rtSigUTN r k α β e = some e' →
    rtSigLN r k α β e.core = some e'.core
  | .u m, e', h => by
    simp only [rtSigUTN] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hm
  | .add a b, e', h => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UTN.core, rtSigLN, rtSigUTN_core r k α β a a' ha, rtSigUTN_core r k α β b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UTN.core, rtSigLN, rtSigUTN_core r k α β a a' ha, rtSigUTN_core r k α β b b' hb]
  | .neg a, e', h => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigUTN_core r k α β a a' ha
  | .inv a, e', h => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigUTN_core r k α β a a' ha
  | .sinK j m, e', h => by obtain rfl := Option.some.inj h; rfl
  | .cosK j m, e', h => by obtain rfl := Option.some.inj h; rfl

lemma rtSigLN_sumL (r : UE) (k : ℕ) (α β : ℚ) :
    ∀ (bs bs' : List UE), bs.mapM (rtSigLN r k α β) = some bs' →
      rtSigLN r k α β (UTN.sumL bs) = some (UTN.sumL bs') ∧ bs'.length = bs.length ∧
      ∀ j < bs.length, rtSigLN r k α β (UTN.arg bs j) = some (UTN.arg bs' j)
  | [], bs', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨by simp [UTN.sumL, rtSigLN], rfl, fun _ hj ↦ by simp at hj⟩
  | b :: bs, bs', h => by
    simp only [List.mapM_cons, bind] at h
    obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tl, htl, h'⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq] at h'
    subst h'
    obtain ⟨hsum, hlen, harg⟩ := rtSigLN_sumL r k α β bs tl htl
    refine ⟨by simp [UTN.sumL, rtSigLN, hb', hsum], by simp [hlen], fun j hj ↦ ?_⟩
    cases j with
    | zero => simpa [UTN.arg] using hb'
    | succ j' =>
      have hj' : j' < bs.length := Nat.lt_of_succ_lt_succ hj
      simpa [UTN.arg] using harg j' hj'

lemma rtSigUTN_val {E : Type*} [Field E] [CharZero E] (r : UE) (k : ℕ) (α β : ℚ)
    (x w : E) (ρ ρ' : UE → E) (S C : ℕ → E) (hα : α ≠ 0) (hw : w ^ k = (α : E) * x + β)
    (hρ : ρ (.root k r) = w) :
    ∀ (e e' : UTN), rtSigUTN r k α β e = some e' →
      (∀ n ∈ e.core.nodes, n ≠ .root k r → ∀ n', rtSigLN r k α β n = some n' → ρ' n' = ρ n) →
      e'.val w ρ' S C = e.val x ρ S C
  | .u m, e', h, hn => by
    simp only [rtSigUTN] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigLN_val r k α β x w ρ ρ' hα hw hρ m m' hm hn
  | .add a b, e', h, hn => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val,
      rtSigUTN_val r k α β x w ρ ρ' S C hα hw hρ a a' ha
        fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigUTN_val r k α β x w ρ ρ' S C hα hw hρ b b' hb
        fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, e', h, hn => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val,
      rtSigUTN_val r k α β x w ρ ρ' S C hα hw hρ a a' ha
        fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigUTN_val r k α β x w ρ ρ' S C hα hw hρ b b' hb
        fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, e', h, hn => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val, rtSigUTN_val r k α β x w ρ ρ' S C hα hw hρ a a' ha hn]
  | .inv a, e', h, hn => by
    simp only [rtSigUTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UTN.val, rtSigUTN_val r k α β x w ρ ρ' S C hα hw hρ a a' ha hn]
  | .sinK j m, e', h, _ => by obtain rfl := Option.some.inj h; rfl
  | .cosK j m, e', h, _ => by obtain rfl := Option.some.inj h; rfl

/-- **Multi-argument trigonometric decision with `w = root(k, α x + β)` as the variable**, other
nodes carried along, followed by any `TOK` decider `D`. -/
def tDecideRtLGN (D : List UE → UTN → Option Bool) (k : ℕ) (r : UE)
    (bs : List UE) (e : UTN) : Option Bool :=
  (linOf r).bind fun (βα : ℚ × ℚ) ↦
    let α := βα.2
    let β := βα.1
    (bs.mapM (rtSigLN r k α β)).bind fun bs' ↦
      (rtSigUTN r k α β e).bind fun e' ↦
        if rtOKL r k α β (e.shadow bs).nodes then
          D bs' (UTN.mul (.u (rtFacL k α)) e')
        else none

set_option maxHeartbeats 3200000 in
-- derivation rescaling across multi-argument trigonometric nodes
/-- **`tDecideRtLGN` preserves `TOK`**. -/
theorem tDecideRtLGN_tok {D : List UE → UTN → Option Bool} (hD : TOK D) (k : ℕ) (r : UE) :
    TOK (tDecideRtLGN D k r) := by
  classical
  intro bs e ans h Kc E _ _ _ _ dE _ _ _ hC x ρ S C hx hR hS hCd hSC hG
  unfold tDecideRtLGN at h
  obtain ⟨⟨β, α⟩, hlin, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨bs', hbs', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [rtOKL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hk, hroot⟩, hinj⟩ := hchk
  obtain ⟨hsum, hlen, hargB⟩ := rtSigLN_sumL r k α β bs bs' hbs'
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k r) := ⟨_, rfl⟩
  have hα : α ≠ 0 := by
    unfold linOf at hlin
    split at hlin
    · split_ifs at hlin with hα'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hlin)
      exact hα'
    · cases hlin
  have hα' : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
  have hr0 : r.nodes = [] := linOf_nodes hlin
  have hw : w ^ k = (α : E) * x + (β : E) := by
    rw [hwd, hR.1 k r hroot, linOf_val x ρ r β α hlin]
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : ((α : E) * x + (β : E))′ = 0 := by
      rw [← hw, h0, zero_pow (Nat.pos_iff_ne_zero.mp hk), map_zero]
    rw [map_add, Derivation.leibniz, hx, Differential.deriv_ratCast_L,
      Differential.deriv_ratCast_L] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact hα' h1
  obtain ⟨c, hc⟩ : ∃ c : E, c = ((k / α : ℚ) : E) * w ^ (k - 1) := ⟨_, rfl⟩
  have hk0 : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero ?_ (pow_ne_zero _ hw0)
    push_cast
    exact div_ne_zero hk0 hα'
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hw1 : (rescale dE c).deriv w = 1 := by
    have h1 : (w ^ k)′ = α := by
      rw [hw, map_add, Derivation.leibniz, hx, Differential.deriv_ratCast_L,
        Differential.deriv_ratCast_L]
      simp
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    rw [hd, hc]
    push_cast
    field_simp
    linear_combination h1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = rtRhoL r k α β (e.shadow bs).nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ (e.shadow bs).nodes, n ≠ .root k r → ∀ n', rtSigLN r k α β n = some n' →
      ρ' n' = ρ n := by
    rw [hρ']
    exact rtRhoL_spec r k α β _ ρ hinj
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ (e.shadow bs).nodes) → ∀ m',
      rtSigLN r k α β m = some m' → UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    rtSigLN_val r k α β x w ρ ρ' hα hw hwd.symm m m' hs fun n hn ↦ hρn n (hm n hn)
  have hvbj : ∀ j < bs.length, UE.val w ρ' (UTN.arg bs' j) = UE.val x ρ (UTN.arg bs j) := by
    intro j hj
    refine hvsub (UTN.arg bs j) (fun s hs ↦ List.mem_append_left _ ?_) _ (hargB j hj)
    have hmem : UTN.arg bs j ∈ bs := by
      rw [UTN.arg, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    exact UTN.nodes_sumL bs _ hmem s hs
  have hve : e'.val w ρ' S C = e.val x ρ S C :=
    rtSigUTN_val r k α β x w ρ ρ' S C hα hw hwd.symm e e' he' fun n hn ↦
      hρn n (List.mem_append_right _ hn)
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ (e.shadow bs).nodes →
      ∀ s ∈ a.nodes, s ∈ (e.shadow bs).nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  have hsig : rtSigLN r k α β (e.shadow bs) = some (e'.shadow bs') := by
    simp [UTN.shadow, rtSigLN, hsum, rtSigUTN_core r k α β e e' he']
  obtain ⟨e'', he''⟩ : ∃ e'' : UTN, e'' = UTN.mul (.u (rtFacL k α)) e' := ⟨_, rfl⟩
  rw [← he''] at h
  have hsh : (e''.shadow bs').nodes = (e'.shadow bs').nodes := by
    rw [he'']
    simp [UTN.shadow, UTN.core, UE.nodes, rtFacL, pw_x_nodes]
  have hback : ∀ n' ∈ (e''.shadow bs').nodes,
      ∃ n ∈ (e.shadow bs).nodes, n ≠ .root k r ∧ rtSigLN r k α β n = some n' :=
    fun n' hn' ↦ by
      rw [hsh] at hn'
      exact rtSigLN_nodes r k α β _ _ hsig n' hn'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' (e''.shadow bs') := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀, -⟩ := rtSigLN_root hk hsn
      rw [hρn _ hn hnr _ hsn, hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_exp hk hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_log hk hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_atan hk hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_log hk hsn
      obtain rfl := rtSigLN_cst hk ha₀
      rw [hρn _ hn hnr _ hsn]
      exact hRt q hn hq P hP
  have key := @hD bs' e'' ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC w ρ' S C hw1 hR'
    (fun j hj ↦ by
      rw [hlen] at hj
      change c * (S j)′ = (rescale dE c).deriv (UE.val w ρ' (UTN.arg bs' j)) * C j
      rw [hvbj j hj, hd, hS j hj]
      ring)
    (fun j hj ↦ by
      rw [hlen] at hj
      change c * (C j)′ = -((rescale dE c).deriv (UE.val w ρ' (UTN.arg bs' j)) * S j)
      rw [hvbj j hj, hd, hCd j hj]
      ring)
    (fun j hj ↦ by rw [hlen] at hj; exact hSC j hj)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hwM : w ∈ adjoin Kc (insert w ((S '' {j | j < bs'.length} ∪
          C '' {j | j < bs'.length}) ∪ ρ' '' {s | s ∈ (e''.shadow bs').nodes})) :=
        subset_adjoin Kc _ (Set.mem_insert _ _)
      rintro v (hv | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n, hn, rfl⟩)
      · have hxe : x = (w ^ k - (β : E)) / (α : E) := by rw [hw]; field_simp; ring
        rw [hv, hxe]
        exact div_mem (sub_mem (pow_mem hwM k) (SubfieldClass.ratCast_mem _ β))
          (SubfieldClass.ratCast_mem _ α)
      · refine subset_adjoin Kc _ (Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨j, ?_, rfl⟩)))
        rwa [hlen]
      · refine subset_adjoin Kc _ (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨j, ?_, rfl⟩)))
        rwa [hlen]
      · by_cases hnr : n = .root k r
        · rw [hnr, ← hwd]; exact hwM
        · obtain ⟨n', hsn, hn'⟩ := (rtSigLN_nodes_fwd r k α β hr0 _ _ hsig n hn).resolve_left hnr
          rw [← hρn n hn hnr n' hsn]
          exact subset_adjoin Kc _ (Set.mem_insert_of_mem _
            (Or.inr ⟨n', by rw [hsh]; exact hn', rfl⟩)))
  have hval : e''.val w ρ' S C = c * e.val x ρ S C := by
    rw [he'']
    simp only [UTN.val, UE.val, rtFacL, val_pw, hve, hc]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

/-- Multi-argument trig + `{exp, log/atan}` after `w = root(k, α x + β)`: tries `tDecideXLP`,
`tDecideXPP`, and `tDecideN`. -/
def tDecideRtXLN (k : ℕ) (r : UE) : List UE → UTN → Option Bool :=
  tDecideRtLGN (fun bs e ↦ ((tDecideXLP bs e).orElse fun _ ↦ tDecideXPP bs e).orElse fun _ ↦
    tDecideN bs e) k r

theorem tDecideRtXLN_tok (k : ℕ) (r : UE) : TOK (tDecideRtXLN k r) := by
  refine tDecideRtLGN_tok
    (fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦ ?_) k r
  rcases orElse_some_T h with h | h
  · rcases orElse_some_T h with h | h
    · exact tDecideXLP_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG
    · exact tDecideXPP_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG
  · exact tDecideN_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem tDecideRtXLN_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (r : UE) (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideRtXLN k r bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  tDecideRtXLN_tok k r bs e ans h Kc E hC x ρ S C hx hR hS hCd hSC hG

end Uni
