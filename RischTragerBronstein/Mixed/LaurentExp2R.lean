import RischTragerBronstein.Mixed.LaurentExp2Decide

/-!
# The residue criterion of a188 with a real exponential `T` (a198)

`exp(exp(exp x)) tan x` (survey194 w277), `exp(exp(exp x))/cos x`, `exp(eˣ + exp(eˣ)) tan(2x)`:
the tower is `ℚ(i)(x, v₁, v₂, T)(θ)` with `v₁ = exp a₁(x)`, `v₂ = exp a₂(x, v₁)` as in a188's
`lx2Decide`, `θ = exp(i s_θ)`, but `T = exp(q_T + i s_T)` has a real part `q_T`, a polynomial of
positive degree in `v₂` (`T = exp(exp(eˣ))`: `q_T′ = eˣ exp(eˣ)`). a188's decider requires a
purely imaginary `T`.

* `T` is transcendental over `C(x, v₁, v₂)`: the group `A = ℤ q_T′ + i ℚ[x, v₁, v₂]` of a188's
  `xe2DecideC` (`hom_exp2Base_gen`; the degree of `q_T′` in `v₂` excludes `ℤ lv₂ + ℤ lv₁`).
* `θ` is transcendental over `C(x, v₁, v₂, T)`: `n i s_θ′ = k (q_T′ + i s_T′)` forces `k q_T′ = 0`
  (`kappa_zero_SQ3`), so `k = 0` and `s_θ′ = 0`, excluded (`hom_zero_b`).
* Then a188's residue test at a constant pole of `θ` (`lauCheckWithη`, `lauStepη_sound`).

`Uni.lx2DecideR` (`lx2DecideR_ok : UOK lx2DecideR`); it only answers `some false`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-- Try `v₁ = exp a₁`, `v₂ = exp a₂`, `T = exp aT` (a real part of positive degree in `v₂`),
`θ = exp aθ` (purely imaginary). -/
def lx2TryR (a₁ a₂ aT aθ e : UE) : Option Bool :=
  let rv₁ := UE.exp a₁
  let rv₂ := UE.exp a₂
  let rT := UE.exp aT
  let rθ := UE.exp aθ
  if hf : Kron.irredQ fIae = true then
    let _ : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if kfreeP .x a₁ && kfreeP rv₁ a₂ && nodesIn e [UT.kap, rv₁, rv₂, rT, rθ] then
      (polyK fIae UT.kap a₁).bind fun p₁ ↦
        if CPoly.isZero (CPoly.deriv p₁) then none
        else
          (poly1Of fIae rv₁ a₂).bind fun a₂P ↦
            let η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
            if 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length then
              let O₂ := xe2O2 fIae p₁
              let w₃ : XE2P2 fIae := [O₂.zero, (η₂P, [(xe2O1 fIae).one])]
              (topNodeInfoC fIae p₁ w₃ rv₁ rv₂ rT).bind fun iT ↦
                (topNodeInfoC fIae p₁ w₃ rv₁ rv₂ rθ).bind fun iθ ↦
                  if !GPoly.isZero O₂ iT.2.2.1 && decide (2 ≤ (GPoly.trim O₂ iT.2.2.1).length) &&
                      GPoly.isZero O₂ iθ.2.2.1 && !GPoly.isZero O₂ iθ.2.2.2 then
                    lauCheckWithη fIae
                      ((O₂.monomialF w₃).monomialF [(O₂.monomialF w₃).zero,
                        (xe2LC fIae p₁ iT, [O₂.one])])
                      (fun r ↦ liftC (O₂.monomialF w₃) (liftC O₂ (xe2Cst2 fIae r)))
                      (liftC (O₂.monomialF w₃) (liftC O₂ (xe2X2 fIae)))
                      ((rT, tC (O₂.monomialF w₃)) ::
                        [(rv₁, liftC O₂ (xe2V1 fIae)), (rv₂, tC O₂)].map
                          fun p ↦ (p.1, liftC (O₂.monomialF w₃) p.2))
                      rθ
                      (liftC (O₂.monomialF w₃)
                        (GPoly.mul O₂ [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2, [O₂.one]))
                      e
                  else none
            else none
    else none
  else none

/-- Core decider: exactly four exponential nodes, in every order. -/
def lx2DecideR0 (e : UE) : Option Bool :=
  let exps := (expNodes e).filterMap fun s ↦ match s with | .exp a => some a | _ => none
  if exps.length = 4 then
    exps.findSome? fun a₁ ↦
      exps.findSome? fun a₂ ↦
        exps.findSome? fun aT ↦
          exps.findSome? fun aθ ↦ lx2TryR a₁ a₂ aT aθ e
  else none

/-- **Residue decider for a rational function of `θ = exp(i s)` over `ℚ(i)(x, v₁, v₂, T)`, `T` an
exponential with a real part** (`exp(exp(exp x)) tan x`), with `i` padded via `padKRun`. -/
def lx2DecideR (e : UE) : Option Bool :=
  padKRun lx2DecideR0 (-1) e

section SoundnessX

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the base model, K₃ = K₂⟮v₂⟯ with its code model, the two transcendence proofs
theorem lx2TryR_spec (a₁ a₂ aT aθ e : UE) (ans : Bool)
    (h : lx2TryR a₁ a₂ aT aθ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold lx2TryR at h
  dsimp only at h
  set rv₁ := UE.exp a₁
  set rv₂ := UE.exp a₂
  set rT := UE.exp aT
  set rθ := UE.exp aθ
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hgate, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true] at hgate
  obtain ⟨⟨hkf₁, hkf₂⟩, hN⟩ := hgate
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκm : UT.kap ∈ e.nodes := hmem _ (by simp)
  have hrv₁m : rv₁ ∈ e.nodes := hmem _ (by simp)
  have hrv₂m : rv₂ ∈ e.nodes := hmem _ (by simp)
  have hTm : rT ∈ e.nodes := hmem _ (by simp)
  have hθm : rθ ∈ e.nodes := hmem _ (by simp)
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hdp₁, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨a₂P, ha₂P, h⟩ := Option.bind_eq_some_iff.mp h
  set η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
  obtain ⟨hη₂_deg, h⟩ := Option.ite_none_right_eq_some.mp h
  set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
  obtain ⟨iT, hiT, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨iθ, hiθ, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hchk, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hTre, hTlen⟩, hθre⟩, hθim⟩ := hchk
  have hans : ans = false := lauCheckWithη_ans fIae _ _ _ _ _ _ _ _ h
  rw [hans]
  simp only [Bool.false_eq_true, false_iff]
  intro hEl
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by push_cast at hκn; exact hκn
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; linear_combination hκ2
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  obtain ⟨hv₁dE, hv₁0E⟩ := hR.2.1 a₁ hrv₁m
  obtain ⟨hv₂dE, hv₂0E⟩ := hR.2.1 a₂ hrv₂m
  have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
    polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
  set lv₁E := eval₂ ι x (derivative (toPoly p₁))
  have ha₁d : (UE.val x ρ a₁)′ = lv₁E := by
    rw [ha₁v, deriv_eval₂_const ι hιc x hx]
  have hv₁E : (ρ rv₁)′ = lv₁E * ρ rv₁ := by rw [hv₁dE, ha₁d]
  have hl₁0E : lv₁E ≠ 0 := by
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    exact hdp₁ ((CPoly.isZero_iff _).mpr h1)
  obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
    (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
  set ψ := algebraMap E K'
  have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
  have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
  set xK := ψ x
  set ρK : UE → K' := fun n ↦ ψ (ρ n)
  set ιK : NFC.NF fIae →+* K' := ψ.comp ι
  have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
  have hιKc : ∀ r, (ιK r)′ = 0 := fun r ↦ by change (ψ (ι r))′ = 0; rw [hψd, hιc, map_zero]
  have hιKg : ιK (NFC.mk fIae [0, 1]) = ρK UT.kap := congrArg ψ hιg
  have hκK2 : ιK (NFC.mk fIae [0, 1]) ^ 2 = -1 := by
    change (ψ (ι (NFC.mk fIae [0, 1]))) ^ 2 = -1
    rw [hιg, ← map_pow, hκ2, map_neg, map_one]
  have hκK2' : ρK UT.kap ^ 2 = -1 := by rw [← hιKg]; exact hκK2
  have hκK' : (ρK UT.kap)′ = 0 := by change (ψ (ρ UT.kap))′ = 0; rw [hψd, hκ', map_zero]
  have hκK0 : ρK UT.kap ≠ 0 := fun h0 ↦ by rw [h0] at hκK2'; norm_num at hκK2'
  set v₁K := ρK rv₁
  set v₂K := ρK rv₂
  set lv₁K := ψ lv₁E
  have hv₁0K : v₁K ≠ 0 := (map_ne_zero ψ).mpr hv₁0E
  have hv₂0K : v₂K ≠ 0 := (map_ne_zero ψ).mpr hv₂0E
  have hv₁K : v₁K′ = lv₁K * v₁K := by
    change (ψ (ρ rv₁))′ = _; rw [hψd, hv₁E, map_mul]
  have hlv₁K_eq : lv₁K = eval₂ ιK xK (derivative (toPoly p₁)) := by
    change ψ (eval₂ ι x (derivative (toPoly p₁))) = _
    rw [hom_eval₂]
  have hl₁K : lv₁K ∈ Differential.XP.PX xK := by
    rw [hlv₁K_eq]; exact eval₂_mem_PX ιK hιKc xK _
  have hl₁0K : lv₁K ≠ 0 := (map_ne_zero ψ).mpr hl₁0E
  have hlp₁K : ∃ q ∈ Differential.XP.PX xK, q′ = lv₁K :=
    ⟨eval₂ ιK xK (toPoly p₁), eval₂_mem_PX ιK hιKc xK _,
      by rw [deriv_eval₂_const ιK hιKc xK hxK, hlv₁K_eq]⟩
  have BM : XE2BaseModel p₁ K' ιK xK v₁K :=
    mkXE2BaseModel p₁ K' ιK hιKc xK v₁K lv₁K hxK hv₁0K hv₁K hlv₁K_eq hl₁K hl₁0K
  have ha₂_evK : ev1 BM a₂P = UE.val xK ρK a₂ := poly1Of_val BM ρK rv₁ rfl a₂ a₂P ha₂P
  set lv₂K := ev1 BM η₂P
  have hlv₂_eq : lv₂K = (UE.val xK ρK a₂)′ := by
    change ev1 BM (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
    rw [← deriv_ev1 BM a₂P, ha₂_evK]
  have hv₂K : v₂K′ = lv₂K * v₂K := by
    change (ψ (ρ rv₂))′ = _
    rw [hψd, hv₂dE, map_mul, hlv₂_eq, ← xe2_val_map_hom ψ x ρ a₂, hψd]
  have ha₁dK : (UE.val xK ρK a₁)′ = lv₁K := by
    rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
  have hSQ2dK : ∀ z ∈ SQ ({xK, v₁K} : Set K'), z′ ∈ SQ ({xK, v₁K} : Set K') :=
    xe2_SQ2_deriv xK ρK hxK a₁ hkf₁ v₁K (by rw [ha₁dK]; exact hv₁K)
  have hlv₁S : lv₁K ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    have h1 : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
      kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
    have h2 := SQ_deriv ({xK} : Set K')
      (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) h1
    rw [ha₁dK] at h2
    exact SQ_mono (by intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact Or.inl rfl) h2
  have hlv₂S2 : lv₂K ∈ SQ ({xK, v₁K} : Set K') := by
    have h1 : UE.val xK ρK a₂ ∈ SQ ({xK, v₁K} : Set K') :=
      kfreeP_mem xK ρK rv₁ ({xK, v₁K} : Set K') (Or.inl rfl)
        (fun a ha ↦ by rw [ha]; exact Subring.subset_closure (Or.inl (Or.inr rfl))) a₂ hkf₂
    have h2 := hSQ2dK _ h1
    rwa [← hlv₂_eq] at h2
  have hsub23 : ({xK, v₁K} : Set K') ⊆ ({xK, v₁K, v₂K} : Set K') := by
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
  have hlv₂S : lv₂K ∈ SQ ({xK, v₁K, v₂K} : Set K') := SQ_mono hsub23 hlv₂S2
  have hl₂K : lv₂K ∈ Differential.XB.PXV xK v₁K :=
    Differential.XB.SQ2_le_PXV xK v₁K hlv₂S2
  have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by
    rw [h0] at hη₂_deg; cases hη₂_deg
  have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
  have hlv₂_out : lv₂K ∉ (Differential.Fl xK [] : Set K') := by
    intro hmem'
    obtain ⟨c₁, hc₁⟩ := BM.mem_Fl₀ lv₂K hmem'
    have heqP : GPoly.toPoly BM.M₁ η₂P = C c₁ := by
      apply IsFractionRing.injective BM.K₁[X] BM.K₂
      apply (algebraMap BM.K₂ K').injective
      rw [BM.hcoe₁, BM.hcoe₁, eval₂_C, hc₁]
      rfl
    rw [heqP, natDegree_C] at hdeg_η₂
    omega
  obtain ⟨η₂_K₂, hη₂_def⟩ : ∃ η : BM.K₂,
      η = algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P) := ⟨_, rfl⟩
  have hη₂_L : algebraMap BM.K₂ K' η₂_K₂ = lv₂K := by rw [hη₂_def]; exact BM.hcoe₁ _
  have htr_v₂ : Transcendental BM.K₂ v₂K :=
    Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0K
      (by rw [← hη₂_def, hη₂_L, hv₂K])
  have hinj_v₂ : Function.Injective (aeval v₂K : BM.K₂[X] →ₐ[BM.K₂] K') :=
    transcendental_iff_injective.mp htr_v₂
  have hSQ3_Fl2 : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z ∈ Differential.Fl xK [v₂K, v₁K] := by
    have hle : SQ ({xK, v₁K, v₂K} : Set K') ≤ (Differential.Fl xK [v₂K, v₁K]).toSubring := by
      rw [SQ, Subring.closure_le]
      intro w hw
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
      rcases hw with (rfl | rfl | rfl) | ⟨q, rfl⟩
      · exact Differential.x_mem_Fl xK [v₂K, v₁K]
      · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
      · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
      · exact SubfieldClass.ratCast_mem (Differential.Fl xK [v₂K, v₁K]) q
    exact fun z hz ↦ hle hz
  have hSQ3_deriv : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z′ ∈ SQ ({xK, v₁K, v₂K} : Set K') :=
    fun z hz ↦ SQ_deriv _ (fun t ht ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · rw [hxK]; exact one_mem _
      · rw [hv₁K]; exact mul_mem hlv₁S (Subring.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
      · rw [hv₂K]
        exact mul_mem hlv₂S
          (Subring.subset_closure (Or.inl (Or.inr (Or.inr (Set.mem_singleton_iff.mpr rfl)))))) hz
  -- the two top nodes
  have hNdK : ∀ N ∈ e.nodes, ∀ a, N = .exp a →
      (ρK N)′ = (UE.val xK ρK a)′ * ρK N ∧ ρK N ≠ 0 := by
    intro N hN' a ha
    have hm0 : UE.exp a ∈ e.nodes := ha ▸ hN'
    obtain ⟨hdE, h0E⟩ := hR.2.1 a hm0
    refine ⟨?_, (map_ne_zero ψ).mpr (by rw [ha]; exact h0E)⟩
    rw [ha]
    change (ψ (ρ (.exp a)))′ = _
    rw [hψd, hdE, map_mul, ← xe2_val_map_hom ψ x ρ a, hψd]
  obtain ⟨hT0, hTd, hTl, hTRe1, hTIm1, hTRe2, hTIm2, -, -⟩ :=
    topNodeInfoC_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK2' hκK' hSQ2dK rT
      (hNdK rT hTm) iT hiT
  obtain ⟨hθ0, hθd, hθl, hθRe1, hθIm1, -, hθIm2, -, -⟩ :=
    topNodeInfoC_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK2' hκK' hSQ2dK rθ
      (hNdK rθ hθm) iθ hiθ
  have hθre0 : (UE.val xK ρK iθ.1)′ = 0 := by
    rw [← hθRe1]
    change aeval v₂K (GPoly.toPoly BM.M₂ iθ.2.2.1) = 0
    rw [(GPoly.isZero_iff BM.M₂ _).mp hθre, map_zero]
  set qT : K' := xe2Ev2 BM v₂K iT.2.2.1
  set sT : K' := xe2Ev2 BM v₂K iT.2.2.2
  set sθ : K' := xe2Ev2 BM v₂K iθ.2.2.2
  have hPq0 : GPoly.toPoly BM.M₂ iT.2.2.1 ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff BM.M₂ _).mpr h0] at hTre; cases hTre
  have hPθ0 : GPoly.toPoly BM.M₂ iθ.2.2.2 ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff BM.M₂ _).mpr h0] at hθim; cases hθim
  have hqT0 : qT ≠ 0 := fun h0 ↦ hPq0 (hinj_v₂ (by rw [map_zero]; exact h0))
  have hsθ0 : sθ ≠ 0 := fun h0 ↦ hPθ0 (hinj_v₂ (by rw [map_zero]; exact h0))
  have hqTS : qT ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    rw [hTRe1]; exact hSQ3_deriv _ hTRe2
  have hsTS : sT ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    rw [hTIm1]; exact hSQ3_deriv _ hTIm2
  have hsθS : sθ ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
    rw [hθIm1]; exact hSQ3_deriv _ hθIm2
  have hLC : xe2Ev2 BM v₂K (xe2LC fIae p₁ iT) = qT + ρK UT.kap * sT := by
    rw [hTl, ← hTRe1, ← hTIm1]
  have hTd' : (ρK rT)′ = (qT + ρK UT.kap * sT) * ρK rT := by
    rw [hTd, hLC]
  have hθd' : (ρK rθ)′ = (ρK UT.kap * sθ) * ρK rθ := by
    rw [hθd, hθl, hθre0, zero_add, ← hθIm1]
  have hQdeg : 1 ≤ (GPoly.toPoly BM.M₂ iT.2.2.1).natDegree := by
    have htr : GPoly.trim (xe2O2 fIae p₁) iT.2.2.1 ≠ [] := fun h0 ↦ by
      rw [h0] at hTlen; cases hTlen
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr).1; omega
  have hinj3 := Differential.XB.ev3_inj xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
    v₂K lv₂K hv₂0K hv₂K hl₂K hlv₂_out
  obtain ⟨b₁, hb₁⟩ := BM.mem_Fl₁ lv₁K (Differential.XP.PX_le_Fl xK [v₁K] hl₁K)
  have hlT0 : ∀ n : ℤ, n ≠ 0 → (n : K') * (qT + ρK UT.kap * sT) ≠ 0 := by
    intro n hn h0
    have h1 : ρK UT.kap * ((n : K') * sT) = -((n : K') * qT) := by linear_combination h0
    obtain ⟨-, h2⟩ := Differential.XB.kappa_zero_SQ3 xK v₁K v₂K (ρK UT.kap) hκK2' hinj3 _ _
      (mul_mem (intCast_mem _ n) hsTS) (neg_mem (mul_mem (intCast_mem _ n) hqTS)) h1
    have h3 : (n : K') * qT = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hn (by exact_mod_cast h4)
    · exact hqT0 h4
  -- `BaseOK` on `Fl xK [v₂K, v₁K]` with `A = ℤ q_T + κ · SQ {xK, v₁K, v₂K}` (a188's group)
  let A : AddSubgroup K' :=
    { carrier := {μ | ∃ m : ℤ, ∃ s₃ ∈ SQ ({xK, v₁K, v₂K} : Set K'),
        μ = (m : K') * qT + ρK UT.kap * s₃}
      add_mem' := by
        rintro _ _ ⟨m₁, s₁, hs₁, rfl⟩ ⟨m₂, s₂, hs₂, rfl⟩
        exact ⟨m₁ + m₂, s₁ + s₂, add_mem hs₁ hs₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      neg_mem' := by
        rintro _ ⟨m₁, s₁, hs₁, rfl⟩
        exact ⟨-m₁, -s₁, neg_mem hs₁, by push_cast; ring⟩ }
  have hB : Differential.XB.BaseOK xK [v₂K, v₁K] A :=
    { closed := by
        have hgen₁ : Differential.XP.GenP xK [(v₁K, lv₁K)] := fun g hg ↦ by
          rw [List.mem_singleton.mp hg]
          exact ⟨hv₁0K, hv₁K, hl₁K, hlp₁K⟩
        have hcl₁ : DerivClosed (Differential.Fl xK [v₁K]) :=
          Differential.XP.derivClosed_Fl' xK [(v₁K, lv₁K)] hgen₁ hxK
        change DerivClosed (Differential.Fl xK [v₁K] ⊔ (constants K')⟮v₂K⟯)
        refine hcl₁.adjoin v₂K ?_
        rw [hv₂K]
        exact mul_mem
          ((le_sup_left : Differential.Fl xK [v₁K] ≤ _)
            (Differential.XB.PXV_le_Fl xK v₁K hl₂K))
          ((le_sup_right : _ ≤ Differential.Fl xK [v₁K] ⊔ _)
            (mem_adjoin_simple_self _ v₂K))
      sub := by
        rintro _ ⟨m, s₃, hs₃, rfl⟩
        exact add_mem (hSQ3_Fl2 _ (mul_mem (intCast_mem _ m) hqTS))
          (mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 s₃ hs₃))
      hom := by
        rintro _ ⟨m, s₃, hs₃, rfl⟩ hμ0 e' he' hde'
        refine Differential.XB.hom_exp2Base_gen xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
          v₂K lv₂K hv₂0K hv₂K hl₂K hlv₂_out (ρK UT.kap) hκK' ((m : K') * qT) s₃
          (mul_mem (intCast_mem _ m) hqTS) hs₃ ?_ e' he' hde'
        intro n k hnk
        have hq3 : (n : K') * lv₂K + (k : K') * lv₁K - (m : K') * qT ∈
            SQ ({xK, v₁K, v₂K} : Set K') :=
          sub_mem (add_mem (mul_mem (intCast_mem _ n) hlv₂S) (mul_mem (intCast_mem _ k) hlv₁S))
            (mul_mem (intCast_mem _ m) hqTS)
        obtain ⟨hs0, hre0⟩ := Differential.XB.kappa_zero_SQ3 xK v₁K v₂K (ρK UT.kap) hκK2' hinj3
          s₃ _ hs₃ hq3 (by linear_combination hnk)
        have hmq : (m : K') * qT = 0 := by
          by_cases hm : m = 0
          · rw [hm, Int.cast_zero, zero_mul]
          exfalso
          have hmK : (m : BM.K₂) ≠ 0 := Int.cast_ne_zero.mpr hm
          have h1 : aeval v₂K (C (m : BM.K₂) * GPoly.toPoly BM.M₂ iT.2.2.1) =
              aeval v₂K (C ((n : BM.K₂) * η₂_K₂ + (k : BM.K₂) * b₁)) := by
            rw [map_mul, aeval_C, aeval_C, map_add, map_mul, map_mul, map_intCast,
              map_intCast, map_intCast, hη₂_L, hb₁]
            change (m : K') * qT = _
            linear_combination -hre0
          have h2 := congrArg natDegree (hinj_v₂ h1)
          rw [natDegree_C_mul hmK, natDegree_C] at h2
          omega
        apply hμ0
        rw [hmq, hs0, mul_zero, add_zero] }
  -- `K₃ = K₂⟮v₂⟯` with its code model
  have hwv₂ : v₂K′ = aeval v₂K (C η₂_K₂ * X : BM.K₂[X]) := by
    rw [map_mul, aeval_C, aeval_X, hη₂_L, hv₂K]
  let _ := algebraAdjoinSimple (F := BM.K₂) v₂K
  let _ : Differential BM.K₂[X] := polynomialOfDeriv (C η₂_K₂ * X)
  let _ : Differential ((BM.K₂)⟮v₂K⟯) :=
    differentialOfDerivClosed (derivClosed_adjoin_simple v₂K (C η₂_K₂ * X) hwv₂)
  have _ : IsFractionRing BM.K₂[X] ((BM.K₂)⟮v₂K⟯) := isFractionRing_adjoin_simple v₂K htr_v₂
  have _ : DifferentialAlgebra BM.K₂[X] ((BM.K₂)⟮v₂K⟯) :=
    differentialAlgebra_adjoin_simple v₂K (C η₂_K₂ * X) hwv₂
  have _ : DifferentialAlgebra ((BM.K₂)⟮v₂K⟯) K' :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple v₂K (C η₂_K₂ * X) hwv₂)
  have _ : CharZero ((BM.K₂)⟮v₂K⟯) :=
    charZero_of_injective_algebraMap (algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯)).injective
  have hsem_η₂ : BM.M₂.sem (η₂P, [(xe2O1 fIae).one]) = η₂_K₂ := by
    rw [hη₂_def, BM.sem_M₂_eq, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      BM.M₁.sem_one, map_one, map_one, div_one]
  have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
  have hw₃_eq : GPoly.toPoly BM.M₂ w₃ = C η₂_K₂ * X := by
    simp [w₃, hO₂0, hsem_η₂]
  have hDW₃ : ∀ P : BM.K₂[X], P′ = implicitDeriv (GPoly.toPoly BM.M₂ w₃) P := fun P ↦ by
    rw [hw₃_eq]; rfl
  have hcoe₃ : ∀ P : BM.K₂[X],
      algebraMap ((BM.K₂)⟮v₂K⟯) K' (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂K⟯) P) = aeval v₂K P :=
    fun P ↦ algebraMap_adjoinSimple v₂K P
  obtain ⟨M₃, hM₃⟩ : ∃ M₃ : CField (GFrac (XE2C2 fIae)) ((BM.K₂)⟮v₂K⟯)
      ((xe2O2 fIae p₁).monomialF w₃), M₃ = BM.M₂.monomialInF w₃ ((BM.K₂)⟮v₂K⟯) hDW₃ := ⟨_, rfl⟩
  have hM₃lift : ∀ c : XE2C2 fIae, algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (liftC (xe2O2 fIae p₁) c)) = sem2 BM c := fun c ↦ by
    rw [hM₃, CField.sem_monomialInF, sem_liftC_monomialIn, hcoe₃, aeval_C]
    rfl
  have hM₃t : algebraMap ((BM.K₂)⟮v₂K⟯) K' (M₃.sem (tC (xe2O2 fIae p₁))) = v₂K := by
    rw [hM₃, CField.sem_monomialInF, sem_tC_monomialIn, hcoe₃, aeval_X]
  have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
  have hM₃frac : ∀ P : XE2P2 fIae, algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (P, [(xe2O2 fIae p₁).one])) = xe2Ev2 BM v₂K P := fun P ↦ by
    rw [hM₃]
    change algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂K⟯) (GPoly.toPoly BM.M₂ P) /
        algebraMap BM.K₂[X] ((BM.K₂)⟮v₂K⟯) (GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one])) = _
    rw [hone, map_one, div_one, hcoe₃]
    rfl
  have hκmul : ∀ P : XE2P2 fIae, xe2Ev2 BM v₂K
      (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] P) =
      ρK UT.kap * xe2Ev2 BM v₂K P := fun P ↦ by
    simp only [xe2Ev2, GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero,
      add_zero, map_mul, aeval_C]
    rw [← hιKg, ← BM.sem₂_cst (NFC.mk fIae [0, 1])]
  -- every element of `K₃` lies in `Fl xK [v₂K, v₁K]`
  have hK₃Fl : ∀ b : (BM.K₂)⟮v₂K⟯,
      algebraMap ((BM.K₂)⟮v₂K⟯) K' b ∈ Differential.Fl xK [v₂K, v₁K] := by
    let N : IntermediateField BM.K₂ K' :=
      { (Differential.Fl xK [v₂K, v₁K]).toSubfield with
        algebraMap_mem' := fun b ↦
          (le_sup_left : Differential.Fl xK [v₁K] ≤ Differential.Fl xK [v₁K] ⊔ _)
            (BM.to_Fl₁ b) }
    have hle : (BM.K₂)⟮v₂K⟯ ≤ N :=
      adjoin_simple_le_iff.mpr (Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp))
    exact fun b ↦ hle b.2
  -- `T` is transcendental over `K₃`
  have hTdK₃ : (ρK rT)′ = algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (xe2LC fIae p₁ iT, [(xe2O2 fIae p₁).one])) * ρK rT := by
    rw [hM₃frac, hLC]; exact hTd'
  have hθdK₃ : (ρK rθ)′ = algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
        [(xe2O2 fIae p₁).one])) * ρK rθ := by
    rw [hM₃frac, hκmul]; exact hθd'
  have htrT : Transcendental ((BM.K₂)⟮v₂K⟯) (ρK rT) := by
    refine transcendental_exponential _ hT0 hTdK₃ fun n hn b hb ↦ ?_
    apply (algebraMap ((BM.K₂)⟮v₂K⟯) K').injective
    rw [map_zero]
    have h1 := congrArg (algebraMap ((BM.K₂)⟮v₂K⟯) K') hb
    rw [← deriv_algebraMap, map_mul, map_mul, map_natCast, hM₃frac, hLC] at h1
    refine hB.hom ((n : K') * (qT + ρK UT.kap * sT)) ⟨n, (n : K') * sT,
      mul_mem (natCast_mem _ n) hsTS, by push_cast; ring⟩
      (by exact_mod_cast hlT0 n (by exact_mod_cast hn)) _ (hK₃Fl b) ?_
    rw [h1]
  -- the homogeneous equation of `θ` in `Fl xK [T, v₂K, v₁K]`
  have hgsB : Differential.XB.GenB xK [v₂K, v₁K] A [(ρK rT, qT + ρK UT.kap * sT)] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    refine ⟨hT0, hTd', ⟨1, sT, hsTS, by push_cast; ring⟩,
      UE.val xK ρK iT.1 + ρK UT.kap * UE.val xK ρK iT.2.1,
      add_mem (hSQ3_Fl2 _ hTRe2)
        (mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 _ hTIm2)), ?_⟩
    rw [map_add, Derivation.leibniz, hκK', smul_zero, add_zero, smul_eq_mul, ← hTRe1, ← hTIm1]
  have hInd : Differential.Ind [(ρK rT, qT + ρK UT.kap * sT)] := by
    intro w hw hlin k hk
    match w, hw with
    | [k'], _ =>
      rw [List.mem_singleton.mp hk]
      rw [Differential.lin_cons, Differential.lin_nil, add_zero] at hlin
      by_contra hk0
      exact hlT0 k' hk0 hlin
  have hShom : ∀ n : ℕ, n ≠ 0 → ∀ b ∈ (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield,
      b′ = (n : K') * algebraMap ((BM.K₂)⟮v₂K⟯) K'
        (M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
          [(xe2O2 fIae p₁).one])) * b → b = 0 := by
    intro n hn b hb hbd
    rw [hM₃frac, hκmul] at hbd
    refine Differential.XB.hom_zero_b hB [(ρK rT, qT + ρK UT.kap * sT)] hgsB hInd
      (ρK UT.kap * ((n : K') * sθ)) ⟨0, (n : K') * sθ, mul_mem (natCast_mem _ n) hsθS,
        by simp⟩ ?_ b hb (by rw [hbd]; ring)
    intro w hw heq'
    match w, hw with
    | [k], _ =>
      rw [Differential.lin_cons, Differential.lin_nil, add_zero] at heq'
      have h1 : ρK UT.kap * ((n : K') * sθ - (k : K') * sT) = (k : K') * qT := by
        linear_combination heq'
      obtain ⟨h2, h3⟩ := Differential.XB.kappa_zero_SQ3 xK v₁K v₂K (ρK UT.kap) hκK2' hinj3 _ _
        (sub_mem (mul_mem (natCast_mem _ n) hsθS) (mul_mem (intCast_mem _ k) hsTS))
        (mul_mem (intCast_mem _ k) hqTS) h1
      have hk0 : (k : K') = 0 := by
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact absurd h4 hqT0
      rw [hk0, zero_mul, sub_zero] at h2
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact hn (by exact_mod_cast h4)
      · exact hsθ0 h4
  -- the constants and the codes of the base
  have hιK₃mem : ∀ r, ιK r ∈ (BM.K₂)⟮v₂K⟯ := fun r ↦ by
    rw [← BM.sem₂_cst r]
    exact ((BM.K₂)⟮v₂K⟯).algebraMap_mem _
  let ιKB : NFC.NF fIae →+* (BM.K₂)⟮v₂K⟯ := ιK.codRestrict ((BM.K₂)⟮v₂K⟯) hιK₃mem
  have hηθ0 : M₃.sem (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])]
      iθ.2.2.2, [(xe2O2 fIae p₁).one]) ≠ 0 := by
    intro h0
    have h1 := hM₃frac (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2)
    rw [h0, map_zero, hκmul] at h1
    exact mul_ne_zero hκK0 hsθ0 h1.symm
  have hK₂K₃ : ∀ b : BM.K₂, algebraMap ((BM.K₂)⟮v₂K⟯) K'
      (algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯) b) = algebraMap BM.K₂ K' b := fun b ↦
    (IsScalarTower.algebraMap_apply BM.K₂ ((BM.K₂)⟮v₂K⟯) K' b).symm
  have hKBc : ∀ z : K', z′ = 0 → ∃ c : (BM.K₂)⟮v₂K⟯,
      algebraMap ((BM.K₂)⟮v₂K⟯) K' c = z := fun z hz ↦ by
    obtain ⟨b, hb⟩ := BM.mem_Fl₁ z (Differential.const_mem_Fl xK [v₁K] hz)
    exact ⟨algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯) b, (hK₂K₃ b).trans hb⟩
  have hιKB : ∀ r, algebraMap ((BM.K₂)⟮v₂K⟯) K' (ιKB r) = algebraMap E K' (ι r) :=
    fun _ ↦ rfl
  have hcCB : ∀ r, M₃.sem (liftC (xe2O2 fIae p₁) (xe2Cst2 fIae r)) = ιKB r := fun r ↦ by
    apply (algebraMap ((BM.K₂)⟮v₂K⟯) K').injective
    rw [hM₃lift, hιKB]
    exact BM.sem₂_cst r
  have hxCB : algebraMap ((BM.K₂)⟮v₂K⟯) K' (M₃.sem (liftC (xe2O2 fIae p₁) (xe2X2 fIae))) =
      algebraMap E K' x := by
    rw [hM₃lift]; exact BM.sem₂_x
  have hnodesB : ∀ p ∈ [(rv₁, liftC (xe2O2 fIae p₁) (xe2V1 fIae)), (rv₂, tC (xe2O2 fIae p₁))],
      algebraMap ((BM.K₂)⟮v₂K⟯) K' (M₃.sem p.2) = algebraMap E K' (ρ p.1) := fun p hp ↦ by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hM₃lift]; exact BM.sem₂_v₁
    · exact hM₃t
  have hSB : ∀ b : (BM.K₂)⟮v₂K⟯, algebraMap ((BM.K₂)⟮v₂K⟯) K' b ∈
      (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield := fun b ↦
    (le_sup_left : Differential.Fl xK [v₂K, v₁K] ≤
      Differential.Fl xK [v₂K, v₁K] ⊔ (constants K')⟮ρK rT⟯) (hK₃Fl b)
  have hST : algebraMap E K' (ρ rT) ∈ (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield :=
    Differential.mem_Fl_of_mem xK [ρK rT, v₂K, v₁K] List.mem_cons_self
  have hnodes_KB : ∀ n ∈ e.nodes, n = UT.kap ∨ n = rT ∨ n = rθ ∨
      ∃ b : (BM.K₂)⟮v₂K⟯, algebraMap ((BM.K₂)⟮v₂K⟯) K' b = algebraMap E K' (ρ n) := fun n hn ↦ by
    have h1 := hsub n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr
        ⟨algebraMap BM.K₂ ((BM.K₂)⟮v₂K⟯) (BM.M₂.sem (xe2V1 fIae)),
          (hK₂K₃ _).trans BM.sem₂_v₁⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨v₂K, mem_adjoin_simple_self BM.K₂ v₂K⟩, rfl⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h' : lauCheckWithη fIae
      (((xe2O2 fIae p₁).monomialF w₃).monomialF [((xe2O2 fIae p₁).monomialF w₃).zero,
        (xe2LC fIae p₁ iT, [(xe2O2 fIae p₁).one])])
      (fun r ↦ liftC ((xe2O2 fIae p₁).monomialF w₃) (liftC (xe2O2 fIae p₁) (xe2Cst2 fIae r)))
      (liftC ((xe2O2 fIae p₁).monomialF w₃) (liftC (xe2O2 fIae p₁) (xe2X2 fIae)))
      ((rT, tC ((xe2O2 fIae p₁).monomialF w₃)) ::
        [(rv₁, liftC (xe2O2 fIae p₁) (xe2V1 fIae)), (rv₂, tC (xe2O2 fIae p₁))].map
          fun p ↦ (p.1, liftC ((xe2O2 fIae p₁).monomialF w₃) p.2))
      rθ
      (liftC ((xe2O2 fIae p₁).monomialF w₃)
        (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
          [(xe2O2 fIae p₁).one]))
      e = some ans := h
  exact lauStepη_sound (KB := (BM.K₂)⟮v₂K⟯) ((xe2O2 fIae p₁).monomialF w₃) M₃ hKBc
    x ρ hκ' ι hιg hιc ιKB hιKB
    (fun r ↦ liftC (xe2O2 fIae p₁) (xe2Cst2 fIae r)) hcCB
    (liftC (xe2O2 fIae p₁) (xe2X2 fIae)) hxCB
    [(rv₁, liftC (xe2O2 fIae p₁) (xe2V1 fIae)), (rv₂, tC (xe2O2 fIae p₁))] hnodesB
    rT (xe2LC fIae p₁ iT, [(xe2O2 fIae p₁).one]) hTdK₃ htrT
    rθ (GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] iθ.2.2.2,
      [(xe2O2 fIae p₁).one]) hθdK₃ hθ0 hηθ0
    (Differential.Fl xK [ρK rT, v₂K, v₁K]).toSubfield hSB hST hShom e ans h'
    (constField_mem_of_nodes hC x ρ e hG) hnodes_KB s cc u v hd hv heq

theorem lx2DecideR0_spec (e : UE) (ans : Bool) (h : lx2DecideR0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold lx2DecideR0 at h
  dsimp only at h
  split_ifs at h
  obtain ⟨a₁, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a₂, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨aT, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨aθ, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact lx2TryR_spec a₁ a₂ aT aθ e ans h hC hconst x ρ hx hR hG

theorem lx2DecideR0_ok : UOK lx2DecideR0 := fun e ans h _ _ ↦ lx2DecideR0_spec e ans h

/-- **`lx2DecideR` is a correct decider** (`UOK`). -/
theorem lx2DecideR_ok : UOK lx2DecideR := padKRun_ok lx2DecideR0 lx2DecideR0_ok (-1)

end SoundnessX

end Uni
