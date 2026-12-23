import RischTragerBronstein.Mixed.MTSound

/-!
# Mixed towers over a curve with an arctangent on top (a205)

In `elM` a primitive level must be a logarithm: `certC` checks `η = v′/v` with a code `v`
(`MixHyp.log`), which the proofs use in two places: the structure theorem below an exponential
(`mix_structure`, `prdePrimC`'s balanced case) and the elementarity of `L` over the level below
(`IsElementaryExtension`, in the inductive step at a logarithmic level). Over `ℚ` an arctangent
`t = atan b` (`t′ = b′/(1 + b²)`) is not a logarithm, but over constants containing `ι = √−1`
it is `(1/2ι) log((1 + ιb)/(1 − ιb))`: a constant multiple of one.

Here the **top** level `n` of a tower may be such an arctangent (an arcsine `asin u` is
`atan(u/√(1 − u²))`): `atanLevel` checks `η (1 + b²) = b′`, `1 + b² ≠ 0` and that `η` has no
antiderivative at level `n` (`paramLimC`), on top of the usual certificate `certC` of the levels
below (`certAtan`). Nothing is put above the arctangent, so neither the structure theorem nor the
Risch equation over it is needed; the step of `elM` at the arctangent level is the step at a
logarithmic level (`elM_step_prim`), with:

* transcendence and "no antiderivative" from the limited-integration check alone
  (`atan_tr_nd`, in every realization);
* `L` elementary over `F n` through `ι`: `(2ι t)′ = logDeriv((1 + ιb)/(1 − ιb))`
  (`isElementary_atan`, constants algebraically closed).

* `elM_step_atan`: the decision for algebraically closed constants;
* **`elMA_decides_any`**: over any constants (the realization pushed into the algebraic closure,
  as `elM_decides_any`);
* **`elMA_sound`**: every answer of `elM`, at any bound, is correct.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

/-- **The arctangent check at level `n`**: `ηₙ (1 + b²) = b′`, `1 + b² ≠ 0`, and `ηₙ` has no
antiderivative at level `n`. -/
def atanLevel (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n : ℕ)
    (b : LC n) : Bool :=
  let O := MO Fc ks n
  match ks n with
  | .prim η =>
    let s := O.add O.one (O.mul b b)
    !O.isZero s && O.isZero (O.add (O.mul η s) (O.neg (O.deriv b))) &&
      (paramLimC Fc ks lv n [η]).all fun r ↦ r.1.getD 0 0 == 0
  | .exp _ => false

/-- **The certificate of a tower with an arctangent on top**: the levels below `n` certified as
usual, the level `n` an arctangent of `b`. -/
def certAtan (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n : ℕ)
    (b : LC n) : Bool :=
  certC Fc ks lv n && atanLevel Fc ks lv n b

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma certAtan_certC {n : ℕ} {b : LC n} (h : certAtan Fc ks lv n b = true) :
    certC Fc ks lv n = true := by
  simp only [certAtan, Bool.and_eq_true] at h; exact h.1

lemma certAtan_prim {n : ℕ} {b : LC n} (h : certAtan Fc ks lv n b = true) :
    ∃ η, ks n = .prim η := by
  simp only [certAtan, atanLevel, Bool.and_eq_true] at h
  rcases hk : ks n with η | a
  · exact ⟨η, rfl⟩
  · rw [hk] at h; simp at h

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The arctangent check, in the model. -/
lemma atanLevel_sem {n : ℕ} {b η : LC n} (hk : ks n = .prim η) (h : T.Tr n)
    (hc : atanLevel Fc ks lv n b = true) :
    (1 + (T.MP n h).sem b * (T.MP n h).sem b ≠ 0) ∧
      (T.MP n h).sem η * (1 + (T.MP n h).sem b * (T.MP n h).sem b) = ((T.MP n h).sem b)′ := by
  simp only [atanLevel, hk, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hc
  set M := T.MP n h
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have : (MO Fc ks n).isZero ((MO Fc ks n).add (MO Fc ks n).one ((MO Fc ks n).mul b b)) = true := by
      rw [M.isZero_iff, M.sem_add, M.sem_one, M.sem_mul]; exact h0
    rw [this] at h1; exact Bool.noConfusion h1
  · rw [M.isZero_iff, M.sem_add, M.sem_neg, M.sem_mul, M.sem_add, M.sem_one, M.sem_mul,
      M.sem_deriv] at h2
    linear_combination h2

/-- The limited-integration part of the arctangent check. -/
lemma atanLevel_lim {n : ℕ} {b η : LC n} (hk : ks n = .prim η)
    (hc : atanLevel Fc ks lv n b = true) :
    ∀ r ∈ paramLimC Fc ks lv n [η], r.1.getD 0 0 = 0 := by
  simp only [atanLevel, hk, Bool.and_eq_true] at hc
  intro r hr
  simpa using List.all_eq_true.mp hc.2 r hr

/-- **Transcendence and no antiderivative at the arctangent level**, in every realization of
height at least `n + 1` (the soundness and completeness of `paramLimC` at level `n`). -/
theorem atan_tr_nd (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) {n : ℕ}
    {b η : LC n} (hk : ks n = .prim η) (hc : certAtan Fc ks lv n b = true) (hn : n + 1 ≤ T.n) :
    T.Tr (n + 1) ∧ ∀ y : T.F n, y′ ≠ T.val n η := by
  classical
  have MS := T.mspecs hmon hdeg lv n (by omega) (certAtan_certC hc)
  have hcl : atanLevel Fc ks lv n b = true := by
    simp only [certAtan, Bool.and_eq_true] at hc; exact hc.2
  have hnd : ∀ y : T.F n, y′ ≠ T.val n η := by
    intro y hy
    have hl0 := atanLevel_lim hk hcl
    obtain ⟨β, hβ, -⟩ := MS.lim.complete [η] [1] (fun k hk ↦ by
      rcases k with _ | k
      · simp at hk
      · rfl) y (by
        rw [hy]
        simp [sC, T.sem_MP_F])
    have h0 := hβ 0
    rw [Finset.sum_eq_zero fun k hk ↦ ?_] at h0
    · simp at h0
    · rw [hl0 _ (getD_memC _ _ (Finset.mem_range.mp hk)), map_zero, mul_zero]
  refine ⟨fun i hi ↦ ?_, hnd⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact MS.hyp.tr i hi
  · exact transcendental_primitive (T.val i η) (by rw [T.ht i (by omega), hk]; rfl) hnd

/-- **`L` is elementary over the level below the arctangent**, when the constants contain a
square root of `−1`: `2ι t` is a logarithm of `(1 + ιb)/(1 − ιb)`. -/
theorem isElementary_atan {n : ℕ} {b η : LC n} (hk : ks n = .prim η) (h : T.Tr n)
    (hc : atanLevel Fc ks lv n b = true) (hn : n < T.n) (ι : Cc) (hι : ι * ι = -1)
    (hgenK : IntermediateField.adjoin (T.F n) {T.ts n} = ⊤) :
    IsElementaryExtension (T.F n) L := by
  classical
  obtain ⟨hs0, hη⟩ := T.atanLevel_sem hk h hc
  set M := T.MP n h
  set B : L := T.ev n b with hB
  set E : L := T.ev n η with hE
  set j : L := algebraMap Cc L ι with hj
  have hsemB : ((M.sem b : T.F n) : L) = B := T.sem_MP n h b
  have hsemE : ((M.sem η : T.F n) : L) = E := T.sem_MP n h η
  have hj2 : j * j = -1 := by rw [hj, ← map_mul, hι, map_neg, map_one]
  have hj' : j′ = 0 := by rw [hj, deriv_algebraMap, T.hC, map_zero]
  have hsL : 1 + B * B ≠ 0 := fun h0 ↦ hs0 (Subtype.ext (by
    rw [IntermediateField.coe_add, IntermediateField.coe_one, IntermediateField.coe_mul, hsemB]
    simpa using h0))
  have hηL : E * (1 + B * B) = B′ := by
    have := congrArg Subtype.val hη
    rw [IntermediateField.coe_mul, IntermediateField.coe_add, IntermediateField.coe_one,
      IntermediateField.coe_mul, T.coe_deriv, hsemB, hsemE] at this
    exact this
  have hp : 1 + j * B ≠ 0 := fun h0 ↦ hsL (by linear_combination (1 - j * B) * h0 + B * B * hj2)
  have hm : 1 - j * B ≠ 0 := fun h0 ↦ hsL (by linear_combination (1 + j * B) * h0 + B * B * hj2)
  set w : L := (1 + j * B) / (1 - j * B) with hw
  have hwF : w ∈ T.F n := by
    have hBF : B ∈ T.F n := T.ev_mem n b
    have hjF : j ∈ T.F n := T.const_mem n ι
    exact div_mem (add_mem (one_mem _) (mul_mem hjF hBF)) (sub_mem (one_mem _) (mul_mem hjF hBF))
  have hw0 : w ≠ 0 := div_ne_zero hp hm
  set t := T.ts n with htdef
  have ht' : t′ = E := by rw [htdef, T.ht n hn, hk]; rfl
  set s : L := (2 * j) * t with hs
  have h2j : (2 : L) * j ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h0 ↦ ?_
    have := hj2; rw [h0, zero_mul] at this; exact zero_ne_one (neg_eq_zero.mp this.symm).symm
  have hgenS : IntermediateField.adjoin (T.F n) {s} = ⊤ := by
    rw [eq_top_iff, ← hgenK, IntermediateField.adjoin_simple_le_iff]
    have hjm : (2 * j)⁻¹ ∈ IntermediateField.adjoin (T.F n) {s} :=
      inv_mem ((IntermediateField.adjoin (T.F n) {s}).algebraMap_mem
        (⟨2 * j, mul_mem (ofNat_mem _ 2) (T.const_mem n ι)⟩ : T.F n))
    have : t = (2 * j)⁻¹ * s := by rw [hs, ← mul_assoc, inv_mul_cancel₀ h2j, one_mul]
    rw [this]
    exact mul_mem hjm (IntermediateField.mem_adjoin_simple_self _ s)
  refine isElementaryExtension_log' s hgenS w ⟨⟨w, hwF⟩, rfl⟩ hw0 ?_
  have hds : s′ = 2 * j * E := by
    rw [hs, Derivation.leibniz, ht', Derivation.leibniz, hj']
    simp only [smul_eq_mul]
    have h2 : (2 : L)′ = 0 := by simpa using T.deriv_ratCast_E (2 : ℚ)
    rw [h2]; ring
  rw [hds, logDeriv, hw, Derivation.leibniz_div]
  simp only [smul_eq_mul, Derivation.map_add, Derivation.map_sub, Derivation.leibniz, hj',
    Derivation.map_one_eq_zero]
  field_simp
  linear_combination (2 * j) * hηL - (2 * j * E * B * B) * hj2

end MTower

set_option maxHeartbeats 8000000 in
/-- **The inductive step at an arctangent level** (constants algebraically closed): the step at a
logarithmic level (`elM_step_prim`), with transcendence from `atan_tr_nd` and the elementarity of
`L` over the level below from `isElementary_atan`. -/
theorem MTower.elM_step_atan [IsAlgClosed Cc] (T : MTower Fc ks Cc L)
    (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (hsh : curveShape Fc = true)
    (k : ℕ) {η : LC k} (bc : LC k) (hkη : ks k = .prim η) (hn : T.n = k + 1)
    (hc : certAtan Fc ks lv k bc = true)
    (hgen : ∀ z : L, z ∈ T.F (k + 1)) (qq : LC (k + 1)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, elM Fc ks lv (k + 1) qq N = some b ∧
      (HasElementaryIntegral (T.ev (k + 1) qq) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (T.ev (k + 1) qq)) := by
  classical
  have IH : ELHypM.{u} Fc ks lv k := elM_decides hmon hdeg hsh k
  have hcK : certC Fc ks lv k = true := certAtan_certC hc
  have hcl : atanLevel Fc ks lv k bc = true := by
    simp only [certAtan, Bool.and_eq_true] at hc; exact hc.2
  have MSk := T.mspecs hmon hdeg lv k (by omega) hcK
  obtain ⟨hTr, -⟩ := T.atan_tr_nd hmon hdeg hkη hc (by omega)
  have hk : T.Tr k := hTr.of_succ
  have hkn : k < T.n := by omega
  have htr : Transcendental (T.F k) (T.ts k) := hTr k (by omega)
  have hsemM : ∀ a, (((T.MP k hk).sem a : T.F k) : L) = T.ev k a := T.sem_MP k hk
  have haev : ∀ p, aeval (T.ts k) (GPoly.toPoly (T.MP k hk) p) = T.evP k p :=
    T.aeval_toPoly (T.MP k hk) hsemM
  have hvalq : T.ev (k + 1) qq = aeval (T.ts k) (GPoly.toPoly (T.MP k hk) (qq : GFrac (LC k)).1) /
      aeval (T.ts k) (GPoly.toPoly (T.MP k hk) (qq : GFrac (LC k)).2) := by
    rw [haev, haev]; rfl
  simp only [elM]
  rw [hvalq]
  set O := MO Fc ks k with hO
  set M := T.MP k hk with hMdef
  set t := T.ts k with htdef
  set ηv := M.sem η with hηv
  set A := (qq : GFrac (LC k)).1 with hAdef
  set D := (qq : GFrac (LC k)).2 with hDdef
  set w : GPoly (LC k) := wKC O (.prim η) with hwdef
  have ht' : t′ = algebraMap (T.F k) L ηv := by
    rw [htdef, T.ht k hkn, hkη]
    exact (hsemM η).symm
  have hgenK : IntermediateField.adjoin (T.F k) {t} = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ (T.mem_F_succ).mp (hgen z)
  have hE : IsElementaryExtension (T.F k) L := by
    obtain ⟨ι, hι⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : Cc[X]) (by
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_one, degree_X_pow]; norm_num),
        degree_X_pow]; norm_num)
    have hι' : ι * ι = -1 := by
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hι
      linear_combination hι
    exact T.isElementary_atan hkη hk hcl hkn ι hι' hgenK
  -- the zero integrand
  by_cases hz : GPoly.isZero O D = true
  · have hD0 : GPoly.toPoly M D = 0 := (GPoly.isZero_iff M _).mp hz
    have h00 : HasElementaryIntegralIn (0 : L) := by
      simpa using hasElementaryIntegralIn_deriv (0 : L)
    refine ⟨0, fun N _ ↦ ⟨true, by rw [if_pos hz], ?_, fun _ ↦ ?_⟩⟩
    · rw [hD0, map_zero, div_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ h00.hasElementaryIntegral⟩
    · rw [hD0, map_zero, div_zero]; exact h00
  have hD0 : GPoly.toPoly M D ≠ 0 := fun h0 ↦ hz ((GPoly.isZero_iff M _).mpr h0)
  have hifz : ∀ {β : Type} (a b : β), (if GPoly.isZero (MO Fc ks k) D = true then a else b) = b :=
    fun a b ↦ if_neg hz
  simp only [hifz]
  have hWp : GPoly.toPoly M w = C ηv := by
    simp [hwdef, wKC, hηv]
  have hw : t′ = aeval t (C ηv) := by rw [aeval_C, ht']
  -- the fraction field `F k ⟮t⟯`
  letI := algebraAdjoinSimple (F := T.F k) t
  letI dP : Differential (T.F k)[X] := polynomialOfDeriv (C ηv)
  letI : Differential (T.F k)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  haveI hFR : IsFractionRing (T.F k)[X] (T.F k)⟮t⟯ := isFractionRing_adjoin_simple t htr
  haveI hDAL : DifferentialAlgebra (T.F k)[X] (T.F k)⟮t⟯ := differentialAlgebra_adjoin_simple t _ hw
  have hD : ∀ P : (T.F k)[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
    rw [hWp]; rfl
  have hφ : ∀ P : (T.F k)[X], (((algebraMap (T.F k)[X] (T.F k)⟮t⟯ P) : (T.F k)⟮t⟯) : L) =
      aeval t P := fun P ↦ algebraMap_adjoinSimple t P
  have hinjt : ∀ P : (T.F k)[X], aeval t P = 0 → P = 0 := fun P h ↦
    transcendental_iff.mp htr P h
  have hnormAll : ∀ p : (T.F k)[X], Irreducible p → ¬p ∣ p′ := fun p hp h ↦
    T.normal_prim k htr hkη p hp (by
      rw [T.wPoly_prim hkn hkη, ← T.sem_MP_F]
      exact h)
  have hnormal : ∀ p : (T.F k)[X], Irreducible p → p ∣ GPoly.toPoly M D →
      ¬p ∣ implicitDeriv (GPoly.toPoly M w) p := fun p hp _ h ↦
    hnormAll p hp (by rwa [hD p])
  -- (1) Hermite reduction
  have hchk := GPoly.hermiteCheck_hermite M w A D hnormal hD0
  obtain ⟨hid, hsq⟩ := GPoly.hermiteCheck_sound_in (L := (T.F k)⟮t⟯) M w A D _ hD hchk
  set h := GPoly.hermite O w A D with hh
  set Sd := GPoly.toPoly M h.s with hSd
  have hS0 : Sd ≠ 0 := hsq.ne_zero
  have hsep : Sd.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  -- (2) polynomial and proper parts
  have hdm := GPoly.divMod_spec M h.b h.s
  have hdeglt := GPoly.divMod_degree_lt M h.b h.s hS0
  set qc := (GPoly.divMod O h.b h.s).1 with hqc
  set rem := (GPoly.divMod O h.b h.s).2 with hrem
  -- (3) the residue polynomial
  have hcop0 : IsCoprime Sd′ Sd := isCoprime_deriv_of_squarefree hsq fun p hp _ ↦ hnormAll p hp
  have hcop : IsCoprime (implicitDeriv (GPoly.toPoly M w) Sd) Sd := by
    rw [← hD Sd]; exact hcop0
  have hr := GPoly.residuePoly_spec M w rem h.s hS0 hcop
  set r := GPoly.toPoly M (GPoly.residuePoly O w rem h.s) with hrdef
  have hidd : implicitDeriv (GPoly.toPoly M w) Sd = mapCoeffs Sd + C ηv * derivative Sd := by
    rw [hWp, implicitDeriv, Derivation.add_apply, Derivation.smul_apply]
    rfl
  have hr' : Sd ∣ r * (mapCoeffs Sd + C ηv * derivative Sd) - GPoly.toPoly M rem := by
    rwa [hidd] at hr
  have hst : aeval t Sd ≠ 0 := fun h0 ↦ hS0 (hinjt _ h0)
  -- (4) the integrand
  set g : L := (((algebraMap (T.F k)[X] (T.F k)⟮t⟯ (GPoly.toPoly M h.gn) /
    algebraMap (T.F k)[X] (T.F k)⟮t⟯ (GPoly.toPoly M h.gd) : (T.F k)⟮t⟯)) : L) with hg
  set Pq := GPoly.toPoly M qc with hPq
  set Pr := GPoly.toPoly M rem with hPr
  have hform : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
      g′ + (aeval t Pq + aeval t Pr / aeval t Sd) := by
    have hid' : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
        g′ + aeval t (GPoly.toPoly M h.b) / aeval t Sd := by
      have := congrArg Subtype.val hid
      rw [IntermediateField.coe_add, IntermediateField.coe_div, IntermediateField.coe_div, hφ, hφ,
        hφ, hφ] at this
      exact this
    rw [hid', hdm, map_add, map_mul, ← hSd]
    field_simp
  -- (5) the coefficients of the polynomial part
  have hcoefF : ∀ j, Pq.coeff j = M.sem (qc.getD j O.zero) := fun j ↦
    Tower.NestP.coeff_toPoly_getD' M qc j
  have hcoef : ∀ j, ((Pq.coeff j : T.F k) : L) = T.ev k (qc.getD j O.zero) := fun j ↦ by
    rw [hcoefF, hsemM]
  have hdq : Pq.natDegree ≤ qc.length := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoefF, List.getD_eq_default _ _ (by exact_mod_cast hN.le), M.sem_zero]
  have hlogIn : Sd ∣ residueTest r Sd → HasElementaryIntegralIn (aeval t Pr / aeval t Sd) :=
    fun hT ↦ hasElementaryIntegralIn_of_residueTest t ηv 0
      (by rw [ht', map_zero, zero_mul, add_zero]) 1 one_ne_zero
      (by rw [map_zero]; simp [logDeriv]) Sd Pr r hsep hst hdeglt
      (by rwa [C_0, zero_mul, add_zero]) hT
  -- (6) the constant term, one level down
  have constD := T.constDec k IH hkn.le hcK hE
  -- (7) necessity
  have hnec : HasElementaryIntegral (aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D)) →
      Sd ∣ residueTest r Sd ∧ ∃ R, mchain Fc ks lv k η qc qc.length O.zero = some R ∧
        HasElementaryIntegral (T.ev k (mconst Fc ks k η qc R)) := by
    intro hf
    have h1 : HasElementaryIntegral (aeval t Pq + aeval t Pr / aeval t Sd) := by
      have := hf.sub_in (hasElementaryIntegralIn_deriv g)
      rwa [hform, add_sub_cancel_left] at this
    have hT : Sd ∣ residueTest r Sd := by
      obtain ⟨E, _, _, _, _, hE1, gE, hgE⟩ := h1
      haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
      obtain ⟨TE, hTEn, hTEts, -, hTEmem⟩ := T.exists_lift E
      have htrE : Transcendental (TE.F k) (algebraMap L E t) := by
        have := (TE.atan_tr_nd hmon hdeg hkη hc (by omega)).1 k (by omega)
        rwa [hTEts] at this
      exact residue_of_lift_prim (F₀ := T.F k) t hgenK ηv ht' Pq Pr Sd r hsq hr' E hE1 gE hgE hst
        (TE.F k) (TE.derivClosed k) (fun f ↦ hTEmem k _ f.2) htrE
    refine ⟨hT, ?_⟩
    have h2 : HasElementaryIntegral (aeval t Pq) := by
      have := h1.sub_in (hlogIn hT)
      rwa [add_sub_cancel_right] at this
    obtain ⟨E2, _, _, _, _, hE2, g2, hg2⟩ := h2
    haveI : CharZero E2 := charZero_of_injective_algebraMap (algebraMap L E2).injective
    obtain ⟨TE, hTEn, hTEts, hTEev, hTEmem⟩ := T.exists_lift E2
    set ψ := algebraMap L E2 with hψ
    obtain ⟨hTETr, hTEnd⟩ := TE.atan_tr_nd hmon hdeg hkη hc (by omega)
    have MSEk := TE.mspecs hmon hdeg lv k (by omega) hcK
    have hTEk : TE.Tr k := MSEk.hyp.tr
    have htrE : Transcendental (TE.F k) (ψ t) := by
      have := hTETr k (by omega)
      rwa [hTEts] at this
    obtain ⟨p, hpF, hrec, htop, hgsum⟩ := poly_of_lift_prim t hgenK ηv ht' Pq qc.length hdq E2 hE2
      g2 hg2 (TE.F k) (TE.derivClosed k) (fun f ↦ hTEmem k _ f.2) htrE
    -- the recurrence inside the lifted level
    set p' : ℕ → TE.F k := fun i ↦ ⟨p i, hpF i⟩ with hp'
    have hsemE : ∀ a, (((TE.MP k hTEk).sem a : TE.F k) : E2) = ψ (T.ev k a) := by
      intro a; rw [TE.sem_MP, hTEev]
    have hηE : (((TE.MP k hTEk).sem η : TE.F k) : E2) = ψ (algebraMap (T.F k) L ηv) := by
      rw [hsemE, ← hsemM]
      rfl
    have hrec' : ∀ i, 1 ≤ i → i ≤ qc.length → (p' i)′ + ((i + 1 : ℕ) : TE.F k) *
        (TE.MP k hTEk).sem η * p' (i + 1) = (TE.MP k hTEk).sem (qc.getD i O.zero) := by
      intro i h1 _
      apply Subtype.ext
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
        MTower.coe_deriv, hηE, hsemE, ← hcoef i]
      have := hrec i h1
      push_cast at this ⊢
      exact this
    have hQ0 : (p' (qc.length + 1) - (TE.MP k hTEk).sem O.zero)′ = 0 := by
      rw [(TE.MP k hTEk).sem_zero, sub_zero]
      exact Subtype.ext (by rw [MTower.coe_deriv]; exact htop)
    have hndE : ∀ y : TE.F k, y′ ≠ (TE.MP k hTEk).sem η := by
      intro y hy
      exact hTEnd y (by rw [hy, TE.sem_MP_F])
    obtain ⟨R, hR, hR1⟩ := TE.mchain_complete k hTEk MSEk.lim η hndE qc p' qc.length hrec' O.zero
      hQ0
    refine ⟨R, hR, E2, inferInstance, inferInstance, inferInstance, inferInstance, hE2,
      g2 - ∑ j ∈ Finset.range (qc.length + 1), p (j + 1) * ψ t ^ (j + 1) +
        (p 1 - ψ (T.ev k R)) * ψ t, ?_⟩
    have hκ : (p 1 - ψ (T.ev k R))′ = 0 := by
      have := congrArg Subtype.val hR1
      rw [MTower.coe_deriv, AddSubgroupClass.coe_sub, hsemE] at this
      exact this
    have hc0 : T.ev k (mconst Fc ks k η qc R) =
        T.ev k (qc.getD 0 O.zero) - algebraMap (T.F k) L ηv * T.ev k R := by
      rw [← hsemM, T.sem_mconst, AddSubgroupClass.coe_sub, IntermediateField.coe_mul,
        hsemM (qc.getD 0 O.zero), hsemM R]
      rfl
    have ha0 : algebraMap (T.F k) L (Pq.coeff 0) = T.ev k (qc.getD 0 O.zero) := hcoef 0
    rw [Derivation.map_add, hgsum, Derivation.leibniz, hκ, deriv_algebraMap, ht', hc0, ha0]
    simp only [smul_eq_mul, mul_zero, add_zero, map_sub, map_mul]
    ring
  -- (8) sufficiency, given the chain
  have hsuff : ∀ R, mchain Fc ks lv k η qc qc.length O.zero = some R → Sd ∣ residueTest r Sd →
      HasElementaryIntegralIn (T.ev k (mconst Fc ks k η qc R)) →
      HasElementaryIntegralIn (aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D)) := by
    intro R hR hT hc
    obtain ⟨P, hPrec, ⟨q0, hq0⟩, hP1⟩ := T.mchain_sound k hk MSk.lim η qc qc.length O.zero R hR
    have htop : ((P (qc.length + 1) : T.F k) : L)′ = 0 := by
      rw [← MTower.coe_deriv, hq0, Derivation.map_add, T.deriv_ratCast, add_zero, M.sem_zero,
        Derivation.map_zero]
      rfl
    have hsum := prim_sum_deriv t (ηv : L) ht' (fun i ↦ T.ev k (qc.getD i O.zero))
      (fun i ↦ (P i : L)) qc.length (fun i h1 h2 ↦ by
        have := congrArg Subtype.val (hPrec i h1 h2)
        rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
          MTower.coe_deriv, hsemM (qc.getD i O.zero)] at this
        push_cast at this ⊢
        exact this) htop
    have hA' : aeval t Pq = ∑ i ∈ Finset.range (qc.length + 1), T.ev k (qc.getD i O.zero) * t ^ i := by
      rw [aeval_eq_sum_range' (n := qc.length + 1) (by omega)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, ← hcoef i]
      rfl
    have hL := ((hc.add (hasElementaryIntegralIn_deriv
      (∑ j ∈ Finset.range (qc.length + 1), (P (j + 1) : L) * t ^ (j + 1)))).add
        (hlogIn hT)).add (hasElementaryIntegralIn_deriv g)
    rw [hform]
    convert hL using 1
    rw [hsum, ← hsemM (mconst Fc ks k η qc R), T.sem_mconst, AddSubgroupClass.coe_sub,
      IntermediateField.coe_mul, hsemM, ← hP1, hA']
    ring
  -- (9) the algorithm
  simp only [hkη]
  cases hres : GPoly.residueCheck O w rem h.s with
  | false =>
    refine ⟨0, fun N _ ↦ ⟨false, by simp, ?_, by simp⟩⟩
    simp only [Bool.false_eq_true, iff_false]
    intro hf
    have := (GPoly.residueCheck_iff M w rem h.s hS0).mpr (hnec hf).1
    rw [hres] at this
    exact Bool.noConfusion this
  | true =>
    have hT : Sd ∣ residueTest r Sd := (GPoly.residueCheck_iff M w rem h.s hS0).mp hres
    cases hch : mchain Fc ks lv k η qc qc.length O.zero with
    | none =>
      refine ⟨0, fun N _ ↦ ⟨false, by simp, ?_, by simp⟩⟩
      simp only [Bool.false_eq_true, iff_false]
      intro hf
      obtain ⟨R, hR, -⟩ := (hnec hf).2
      rw [hch] at hR
      simp at hR
    | some R =>
      obtain ⟨N₀, hN₀⟩ := constD (mconst Fc ks k η qc R)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      obtain ⟨b, hb, hiff, hIn⟩ := hN₀ N hN
      refine ⟨b, by simpa [hres, hch] using hb,
        ⟨fun hf ↦ ?_, fun hb1 ↦ (hsuff R hch hT (hIn hb1)).hasElementaryIntegral⟩,
        fun hb1 ↦ hsuff R hch hT (hIn hb1)⟩
      obtain ⟨-, R', hR', hc⟩ := hnec hf
      rw [hch, Option.some.injEq] at hR'
      subst hR'
      exact hiff.mp hc

/-- **A tower over a curve with an arctangent on top is decided, over any constant field**: for a
realization of height `k + 1` generating `L` whose certificate `certAtan` holds, `elM` answers
for every large bound, correctly, and an elementary answer holds over every elementary extension
of `L`. -/
theorem elMA_decides_any (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L]
    [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower Fc ks Cc L) (k : ℕ) (bc : LC k) (hn : T.n = k + 1)
    (hc : certAtan Fc ks lv k bc = true)
    (hgen : ∀ z : L, z ∈ T.F (k + 1)) (q : LC (k + 1)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, elM Fc ks lv (k + 1) q N = some b ∧
      (HasElementaryIntegral (T.ev (k + 1) q) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (T.ev (k + 1) q)) := by
  classical
  obtain ⟨η, hkη⟩ := certAtan_prim hc
  set Ē := AlgebraicClosure L
  obtain ⟨T', hT'n, -, hT'ev, hT'mem⟩ := T.exists_lift Ē
  haveI : IsAlgClosed (constants Ē) := isAlgClosed_constants Ē
  obtain ⟨Tk, hTkn, hTkev, hTkgen, -⟩ := T'.exists_sub (k + 1) (by omega)
  have H := Tk.elM_step_atan hmon hdeg hsh k bc hkη hTkn hc hTkgen q
  set K := T'.F (k + 1)
  let j : L →+* K :=
    { toFun := fun z ↦ ⟨algebraMap L Ē z, hT'mem (k + 1) z (hgen z)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  letI : Algebra L K := j.toAlgebra
  haveI hDA : DifferentialAlgebra L K :=
    ⟨fun z ↦ Subtype.val_injective (by
      rw [MTower.coe_deriv]
      exact deriv_algebraMap (A := L) (B := Ē) z)⟩
  have halg : Algebra.IsAlgebraic L K := ⟨fun z ↦ by
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) (z : Ē)
    refine ⟨p, hp0, Subtype.val_injective ?_⟩
    let φ : K →ₐ[L] Ē :=
      { toRingHom := K.val.toRingHom
        commutes' := fun _ ↦ rfl }
    have := Polynomial.aeval_algHom_apply φ z p
    change aeval (z : Ē) p = φ (aeval z p) at this
    change φ (aeval z p) = φ 0
    rw [← this, hp, map_zero]⟩
  have hval : algebraMap L K (T.ev (k + 1) q) = Tk.ev (k + 1) q := Subtype.val_injective (by
    rw [hTkev (k + 1) le_rfl q, hT'ev]
    rfl)
  obtain ⟨N₀, hN₀⟩ := H
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨b, hb, hiff, hIn⟩ := hN₀ N hN
  refine ⟨b, hb, ?_, fun hb1 ↦ ?_⟩
  · rw [← hasElementaryIntegral_isAlgebraic_iff halg, hval]
    exact hiff
  · exact HasElementaryIntegralIn.of_isAlgebraic halg (by rw [hval]; exact hIn hb1)

open Classical in
/-- **`elM` is sound at every bound on a tower with an arctangent on top.** -/
theorem elMA_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L]
    [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower Fc ks Cc L) (k : ℕ) (bc : LC k) (hn : T.n = k + 1)
    (hc : certAtan Fc ks lv k bc = true)
    (hgen : ∀ z : L, z ∈ T.F (k + 1)) (q : LC (k + 1)) (N : ℕ) (b : Bool)
    (h : elM Fc ks lv (k + 1) q N = some b) :
    (HasElementaryIntegral (T.ev (k + 1) q) ↔ b = true) ∧
      (b = true → HasElementaryIntegralIn (T.ev (k + 1) q)) := by
  obtain ⟨N₀, hN⟩ := elMA_decides_any hmon hdeg hsh T k bc hn hc hgen q
  obtain ⟨b', hb', hiff, hin⟩ := hN (max N N₀) (le_max_right _ _)
  have := elM_mono (k + 1) q h (le_max_left N N₀)
  rw [this] at hb'
  obtain rfl := Option.some.inj hb'
  exact ⟨hiff, hin⟩

end Curves.MT
