import RischTragerBronstein.Mixed.MumTrace
import RischTragerBronstein.Mixed.MumAnyAux

/-!
# Residues in `γ ℚ(α)`, a divisor given by Mumford pairs over `ℚ` (a109): the check and soundness

`supPtsMuC` checks, for `∫ (A₀ + A₁ y)/D` on `y² = f(x)` (`deg f` odd), with all the data given:

* a104's checks of the Hermite reduction over `ℚ` and of `L` (`T − f L = S Q′`, `deg L < deg S`);
* `q₀ ∈ ℚ*`, `N₀ ∈ ℚ*`, and **components** `(Uₖ, wₖ, eₖ)` (`Uₖ ∈ ℤ[x]` irreducible, `wₖ ∈ ℚ[x]`,
  `eₖ ∈ ℕ`) with `gₖ ∈ ℚ[x]`: `∏ Uₖ = κ S`, the `Uₖ` pairwise coprime, and modulo each `Uₖ`:
  `f ≡ q₀ wₖ²` (the ordinates are `±γ wₖ(α)`, `γ² = q₀`) and `S′ gₖ ≡ L wₖ` (the residue at
  `(α, γ wₖ(α))` is `γ gₖ(α)`); `N₀ Tr(gₖ(α)) = eₖ deg Uₖ` (`trC`, the trace in the power basis);
* `mumAny` (a109's `mumCheck`, or a111's Cantor chains `mumCheckC`) on the twist `y² = f/q₀`
  with these components: the divisor
  `∑ₖ eₖ ∑_{Uₖ(α) = 0} (α, wₖ(α))` has infinite order (two primes).

**`supPtsMuC_soundF`** (over any field `F` containing the poles and their ordinates): the
functional `ℓ(z) = N₀ Tr(z/γ)/[K : ℚ]` (`exists_trace_functional`) takes the value `±eₖ` on every
residue of the orbit `k` (`mum_divisor`); Abel's theorem for it (`superLogP_sound`) needs a
principal multiple of `∑ 2 eₖ (α, γ wₖ(α))`, and there is none (`mum_nonprinc`). Nothing is
evaluated over `F`; the field of the poles is never built. The case of all the residues on one
line `ℚ γ` is `gₖ` constant.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

/-- **The data** (proposed): `L`, `q₀`, `N₀`, the components and the residue polynomials `gₖ`,
`κ`, the certificate of infinite order (a109's two primes and `Vₜ`, or a111's chains). -/
structure MuD where
  L : CPoly ℚ
  q0 : ℚ
  N0 : ℚ
  cs : List MO.MComp
  gs : List (CPoly ℚ)
  κF : ℚ
  mc : MO.MCert

/-- The checks modulo each component. -/
def mcompsOK (f S : CPoly ℚ) (t : MuD) : Bool :=
  (List.range t.cs.length).all fun k ↦
    decide ((MO.compU t.cs k).getD ((MO.compU t.cs k).length - 1) 0 ≠ 0) &&
    Kron.irredQ (mcompQ t.cs k) &&
    isZero (divMod (sub f (smul t.q0 (mul (MO.compW t.cs k) (MO.compW t.cs k))))
      (mcompQ t.cs k)).2 &&
    isZero (divMod (sub (mul (CPoly.deriv S) (t.gs.getD k [])) (mul t.L (MO.compW t.cs k)))
      (mcompQ t.cs k)).2 &&
    decide (t.N0 * trC (mcompQ t.cs k) (t.gs.getD k []) =
      (MO.compM t.cs k : ℚ) * (((MO.compU t.cs k).length - 1 : ℕ) : ℚ)) &&
    (List.range k).all fun j ↦ QP.gcdOne (mcompQ t.cs j) (mcompQ t.cs k)

/-- **The check with all the data given** (`deg f` odd). `true`: not elementary. -/
def supPtsMuC (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (t : MuD) : Bool :=
  let S := nbPartK f D
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime 2 (f.length - 1)) && !isZero D && squarefreeCheck S &&
      decide (1 < (trim S).length) && decide (t.L.length < (trim S).length) &&
      QP.gcdOne S f && decide (t.q0 ≠ 0) && decide (t.N0 ≠ 0) && decide (t.κF ≠ 0) &&
      decide (trim (TC.prodL ((List.range t.cs.length).map (mcompQ t.cs))) =
        trim (smul t.κF S)) &&
      mcompsOK f S t && MO.mumAny (smul t.q0⁻¹ f) t.cs t.mc then
    match hermQ f (A.getD 1 []) D with
    | some (_, T) => isZero (divMod (sub T (mul f t.L)) S).2
    | none => false
  else false

section Comps

variable {F : Type*} [Field F] [CharZero F]

/-- **What `mcompsOK` gives** at a root `z` of the component `k`. -/
theorem mcompsOK_facts {f S : CPoly ℚ} {t : MuD} (h : mcompsOK f S t = true) {k : ℕ}
    (hk : k < t.cs.length) :
    (MO.compU t.cs k).getD ((MO.compU t.cs k).length - 1) 0 ≠ 0 ∧
    Kron.irredQ (mcompQ t.cs k) = true ∧
    (∀ z : F, aeval z (toPoly (mcompQ t.cs k)) = 0 →
      aeval z (toPoly f) = (t.q0 : F) * (aeval z (toPoly (MO.compW t.cs k)) *
        aeval z (toPoly (MO.compW t.cs k)))) ∧
    (∀ z : F, aeval z (toPoly (mcompQ t.cs k)) = 0 →
      aeval z (derivative (toPoly S)) * aeval z (toPoly (t.gs.getD k [])) =
        aeval z (toPoly t.L) * aeval z (toPoly (MO.compW t.cs k))) ∧
    t.N0 * trC (mcompQ t.cs k) (t.gs.getD k []) =
      (MO.compM t.cs k : ℚ) * (((MO.compU t.cs k).length - 1 : ℕ) : ℚ) ∧
    ∀ j < k, QP.gcdOne (mcompQ t.cs j) (mcompQ t.cs k) = true := by
  unfold mcompsOK at h
  have h1 := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨⟨⟨⟨⟨hlc, hirr⟩, hf⟩, hL⟩, htr⟩, hco⟩ := h1
  refine ⟨hlc, hirr, fun z hz ↦ ?_, fun z hz ↦ ?_, htr, hco⟩
  · have hd := MO.dvd_of_rem hf
    have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero hd hz
    simp only [toPoly_sub, toPoly_smul, toPoly_mul, map_sub, map_mul, aeval_C, eq_ratCast]
      at h2
    exact sub_eq_zero.mp h2
  · have hd := MO.dvd_of_rem hL
    have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero hd hz
    simp only [toPoly_sub, toPoly_mul, toPoly_deriv, map_sub, map_mul] at h2
    exact sub_eq_zero.mp h2

end Comps

section Divisor

variable {F : Type*} [Field F] [CharZero F]

set_option maxHeartbeats 4000000 in
/-- **The functional and its divisor**: the ordinates `b′ᵢ = γ wₖ(aᵢ)`, the trace functional
`ℓ = N₀ Tr(·/γ)/[K : ℚ]` with the values `±eₖ` on the residues `L(aᵢ)/S′(aᵢ) · (±b′ᵢ)`, and no
principal multiple of the divisor `∑ 2 eₖ (aᵢ, b′ᵢ)` (`mumCheck` on the twist). -/
theorem mum_divisor (f S : CPoly ℚ) (t : MuD) (hS0 : toPoly S ≠ 0)
    (hcopS : QP.gcdOne S f = true) (hq0 : t.q0 ≠ 0) (hκF : t.κF ≠ 0)
    (hprodE : trim (TC.prodL ((List.range t.cs.length).map (mcompQ t.cs))) =
      trim (smul t.κF S))
    (hcomps : mcompsOK f S t = true)
    (hmc : MO.mumAny (smul t.q0⁻¹ f) t.cs t.mc = true)
    {m : ℕ} (hm : 0 < m) (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly S).map (algebraMap ℚ F) = Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (hS'0 : ∀ i, aeval (a i) (derivative (toPoly S)) ≠ 0)
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f)) :
    ∃ (b' : Fin m → F) (ℓ : F →ₗ[ℚ] ℚ) (zz : Fin m → ℕ → ℤ),
      (∀ i, b' i * b' i = aeval (a i) (toPoly f)) ∧ (∀ i, b' i ≠ 0) ∧
      (∀ i k, k < 2 → ℓ (aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) *
        ((-1 : F) ^ k * b' i)) = zz i k) ∧
      ∀ N, 1 ≤ N → ¬ PrincipalMulN ((toPoly f).map (algebraMap ℚ F)) 2 (f.length - 1)
        (ptA 2 a) (ptB 2 (-1) b') (mqZ 2 zz) N := by
  classical
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, hSa, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  -- the components: each pole on exactly one, `deg Uₖ` poles on each
  have hprodP : ∏ k ∈ Finset.range t.cs.length, toPoly (mcompQ t.cs k) =
      Polynomial.C t.κF * toPoly S := by
    have e := congrArg toPoly hprodE
    rw [toPoly_trim, toPoly_trim, TC.toPoly_prodL, List.map_map, toPoly_smul,
      MO.prod_range_list] at e
    exact e
  have hdisj : ∀ j k, j < t.cs.length → k < t.cs.length → j ≠ k → ∀ z : F,
      aeval z (toPoly (mcompQ t.cs j)) = 0 → aeval z (toPoly (mcompQ t.cs k)) ≠ 0 := by
    intro j k hj hk' hjk z hz
    rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
    · exact QP.gcdOne_root ((mcompsOK_facts (F := F) hcomps hk').2.2.2.2.2 j hlt) z hz
    · intro hz'
      exact QP.gcdOne_root ((mcompsOK_facts (F := F) hcomps hj).2.2.2.2.2 k hlt) z hz' hz
  obtain ⟨κc, hκc, hκr, hκcard⟩ := comp_partition a ha κ (toPoly S) hS0 hSa
    (fun k ↦ toPoly (mcompQ t.cs k)) t.κF hκF hprodP hdisj
  have hlcQ : ∀ k < t.cs.length, (mcompQ t.cs k).getD ((mcompQ t.cs k).length - 1) 0 ≠ 0 := by
    intro k hk'
    have hl := (mcompsOK_facts (F := F) hcomps hk').1
    simp only [mcompQ, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD] at hl
    intro h0
    apply hl
    cases hx : (MO.compU t.cs k)[(MO.compU t.cs k).length - 1]? with
    | none => rfl
    | some v => rw [hx] at h0; simpa using h0
  have hdegQ : ∀ k < t.cs.length,
      (toPoly (mcompQ t.cs k)).natDegree = (MO.compU t.cs k).length - 1 := by
    intro k hk'
    rw [natDegree_of_last (hlcQ k hk')]
    simp [mcompQ]
  have hcard : ∀ k < t.cs.length,
      (Finset.univ.filter fun i ↦ κc i = k).card = (MO.compU t.cs k).length - 1 := by
    intro k hk'
    rw [hκcard k hk', hdegQ k hk']
  -- the ordinates `γ wₖ(aᵢ)`
  have hfa0 : ∀ i, aeval (a i) (toPoly f) ≠ 0 := fun i ↦ QP.gcdOne_root hcopS (a i) (hroot i)
  set w : Fin m → F := fun i ↦ aeval (a i) (toPoly (MO.compW t.cs (κc i))) with hw
  have hfw : ∀ i, aeval (a i) (toPoly f) = (t.q0 : F) * (w i * w i) := fun i ↦
    (mcompsOK_facts hcomps (hκc i)).2.2.1 (a i) (hκr i)
  have hw0 : ∀ i, w i ≠ 0 := fun i h0 ↦ hfa0 i (by rw [hfw, h0, mul_zero, mul_zero])
  set i₀ : Fin m := ⟨0, hm⟩ with hi₀
  set γ : F := b i₀ / w i₀ with hγdef
  have hγ : γ * γ = (t.q0 : F) := by
    rw [hγdef, div_mul_div_comm, hb, hfw, mul_div_assoc,
      div_self (mul_ne_zero (hw0 i₀) (hw0 i₀)), mul_one]
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hγ
    exact hq0 (by exact_mod_cast hγ.symm)
  set b' : Fin m → F := fun i ↦ γ * w i with hb'
  have hb'sq : ∀ i, b' i * b' i = aeval (a i) (toPoly f) := fun i ↦ by
    rw [hfw, hb', ← hγ]; ring
  have hb'0 : ∀ i, b' i ≠ 0 := fun i ↦ mul_ne_zero hγ0 (hw0 i)
  -- the residues: `γ gₖ(aᵢ)`
  set g : Fin m → ℚ[X] := fun i ↦ toPoly (t.gs.getD (κc i) []) with hg
  have hres : ∀ i, aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) * b' i =
      γ * aeval (a i) (g i) := by
    intro i
    have e := (mcompsOK_facts hcomps (hκc i)).2.2.2.1 (a i) (hκr i)
    rw [div_mul_eq_mul_div, div_eq_iff (hS'0 i)]
    simp only [hb', hg, hw]
    linear_combination (-γ) * e
  -- the trace functional
  set Uq : Fin m → ℚ[X] := fun i ↦ toPoly (mcompQ t.cs (κc i)) with hUq
  set μ : Fin m → ℚ[X] := fun i ↦ Polynomial.C (Uq i).leadingCoeff⁻¹ * Uq i with hμ
  have hUq0 : ∀ i, Uq i ≠ 0 := fun i h0 ↦ by
    apply hlcQ _ (hκc i)
    rw [← coeff_toPoly]
    simp only [hUq] at h0
    rw [h0, coeff_zero]
  have hlc0 : ∀ i, (Uq i).leadingCoeff ≠ 0 := fun i ↦ leadingCoeff_ne_zero.mpr (hUq0 i)
  have hμm : ∀ i, (μ i).Monic := fun i ↦ by
    simp only [hμ, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hlc0 i)]
  have hμirr : ∀ i, Irreducible (μ i) := fun i ↦ by
    have hirr := Kron.irredQ_sound _ (mcompsOK_facts (F := F) hcomps (hκc i)).2.1
    exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr
      (IsUnit.mk0 _ (inv_ne_zero (hlc0 i))))).mpr hirr
  have hμa : ∀ i, aeval (a i) (μ i) = 0 := fun i ↦ by
    simp only [hμ, hUq, map_mul, hκr i, mul_zero]
  have hμd : ∀ i, (μ i).natDegree = (MO.compU t.cs (κc i)).length - 1 := fun i ↦ by
    simp only [hμ]
    rw [natDegree_C_mul (inv_ne_zero (hlc0 i)), hUq, hdegQ _ (hκc i)]
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_trace_functional a μ hμirr hμm hμa γ t.q0 hγ hγ0
  refine ⟨b', t.N0 • ℓ₀, fun i k ↦ if k = 0 then (MO.compM t.cs (κc i) : ℤ)
    else -(MO.compM t.cs (κc i) : ℤ), hb'sq, hb'0, ?_, ?_⟩
  · -- the values `±eₖ`
    have hval : ∀ i, (t.N0 • ℓ₀) (γ * aeval (a i) (g i)) = (MO.compM t.cs (κc i) : ℚ) := by
      intro i
      rw [LinearMap.smul_apply, hℓ₀, smul_eq_mul, hμd]
      have htr := (mcompsOK_facts (F := F) hcomps (hκc i)).2.2.2.2.1
      rw [trC_eq _ _ (hlcQ _ (hκc i)), hdegQ _ (hκc i)] at htr
      have hd0 : (((MO.compU t.cs (κc i)).length - 1 : ℕ) : ℚ) ≠ 0 := by
        have h1 : 0 < (Finset.univ.filter fun j ↦ κc j = κc i).card :=
          Finset.card_pos.mpr ⟨i, by simp⟩
        rw [hcard _ (hκc i)] at h1
        exact_mod_cast h1.ne'
      simp only [hμ, hUq, hg] at htr ⊢
      rw [mul_div_assoc', htr]
      field_simp
    intro i k hk
    interval_cases k
    · rw [pow_zero, one_mul, hres, hval]
      simp
    · rw [show aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) *
          ((-1 : F) ^ 1 * b' i) = -(aeval (a i) (toPoly t.L) /
            aeval (a i) (derivative (toPoly S)) * b' i) by ring, map_neg, hres, hval]
      simp
  · intro N hN
    exact mum_nonprincA f t.q0 t.cs t.mc hmc a ha κc hκc hκr hcard γ hγ hγ0 _
      (fun i ↦ ⟨by simp, by simp⟩) N hN

end Divisor

section FrontM

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The integrand of the logarithmic part with `G = [[], [cᵢ]]`. -/
theorem integrandE_two_form (ι : F →+* Kc) (x y : E) (f Bq B₁q : CPoly ℚ) {m : ℕ}
    (a c : Fin m → F) :
    integrandE ι x y (liftK (K := F) f) [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a
      (fun i ↦ [[], [c i]]) =
      (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
        aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
        ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y := by
  unfold integrandE exC
  simp only [evalE_two, map_liftK_comp]
  simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_C, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [add_mul, add_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

set_option maxHeartbeats 16000000 in
/-- **The check is sound over any field containing the poles and their ordinates.** -/
theorem supPtsMuC_soundF (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (t : MuD)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly (nbPartK f D)).map (algebraMap ℚ F) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    (h : supPtsMuC f A D t = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  classical
  unfold supPtsMuC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hpd⟩, hcop⟩, hDz⟩, hsqS⟩, hSlen⟩, hLlen⟩, hcopS⟩, hq0⟩,
    hN0⟩, hκF⟩, hprodE⟩, hcomps⟩, hmc⟩ := hchk
  split at h
  swap
  · cases h
  rename_i W T hWT
  have hLz := h
  -- notation and facts over `ℚ`
  set S := nbPartK f D with hS_def
  set A1 := A.getD 1 [] with hA1
  have hφι : ∀ P : ℚ[X], (P.map (algebraMap ℚ F)).map ι = P.map (algebraMap ℚ Kc) := fun P ↦ by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have hsqf : Squarefree (toPoly f) := squarefreeCheck_sound hsqc
  have hS0 : toPoly S ≠ 0 := (squarefreeCheck_sound hsqS).ne_zero
  have hD0 : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  -- the Hermite reduction over `ℚ`
  unfold hermQ at hWT
  simp only at hWT
  obtain ⟨cs, hcs, hWTe⟩ := Option.map_eq_some_iff.mp hWT
  simp only [Prod.mk.injEq] at hWTe
  obtain ⟨rfl, rfl⟩ := hWTe
  have hH := hermiteS_of_linSolve halfQ f (mul f A1) D S D.length _ cs hcs
  rw [toPoly_mul] at hH
  have hL1 := divMod_spec (sub (cs.drop D.length) (mul f t.L)) S
  rw [(isZero_iff _).mp hLz, add_zero, toPoly_sub, toPoly_mul] at hL1
  have hQ := divMod_spec (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 f
  set Q' := (divMod (sub (cs.drop D.length) (mul f t.L)) S).1 with hQ'
  set Bq := (divMod Q' f).1 with hBq
  set B₁q := (divMod Q' f).2 with hB₁q
  set Wq := cs.take D.length with hWq
  set Tq := cs.drop D.length with hTq
  -- the poles over `F`
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_mul, Polynomial.map_eq_zero_iff (algebraMap ℚ F).injective] at hSa
    exact hS0 hSa
  set Si : Fin m → F[X] := fun i ↦
    Polynomial.C κ * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j)) with hSi
  have h2 : ∀ i, (toPoly S).map (algebraMap ℚ F) = (X - Polynomial.C (a i)) * Si i := fun i ↦ by
    rw [hSa, hSi, ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - Polynomial.C (a j))
      (Finset.mem_univ i)]
    ring
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, h2 i, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hSii : ∀ i, (Si i).eval (a i) ≠ 0 := by
    intro i
    rw [hSi, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hder : ∀ i, aeval (a i) (derivative (toPoly S)) = (Si i).eval (a i) := by
    intro i
    rw [aeval_def, ← eval_map, ← derivative_map, h2 i, derivative_mul]
    simp
  have hdegS : (toPoly S).natDegree = m := by
    rw [← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκ0,
      natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
    simp
  have htrS : trim S ≠ [] := fun h0 ↦ by rw [h0] at hSlen; simp at hSlen
  have hm : 0 < m := by
    have := (natDegree_toPoly_of_trim_ne_nil htrS).1
    omega
  -- `L` and the residues `cᵢ`
  have hLdeg : ((toPoly t.L).map (algebraMap ℚ F)).natDegree < m := by
    rw [natDegree_map]
    have h1 : (toPoly t.L).natDegree ≤ t.L.length - 1 := natDegree_toPoly_le_length t.L
    have h3 := length_trim htrS
    omega
  set c : Fin m → F := fun i ↦ ((toPoly t.L).map (algebraMap ℚ F)).eval (a i) / (Si i).eval (a i)
    with hc
  have hcd : ∀ i, c i = aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) := by
    intro i
    rw [hder]
    simp only [hc, eval_map, aeval_def]
  have hLag : (toPoly t.L).map (algebraMap ℚ F) = ∑ i, Polynomial.C (c i) * Si i :=
    lagrange_split a ha κ hκ0 _ hLdeg
  -- the three identities of `component_identity` over `F`
  have h1 : (toPoly f).map (algebraMap ℚ F) * (toPoly A1).map (algebraMap ℚ F) *
      (toPoly D).map (algebraMap ℚ F) * (toPoly S).map (algebraMap ℚ F) =
      (toPoly S).map (algebraMap ℚ F) * LDS (((1 : ℕ) : F) / ((2 : ℕ) : F))
        ((toPoly f).map (algebraMap ℚ F)) ((toPoly D).map (algebraMap ℚ F))
        ((toPoly Wq).map (algebraMap ℚ F)) +
      ((toPoly D).map (algebraMap ℚ F)) ^ 2 * (toPoly Tq).map (algebraMap ℚ F) := by
    have e := congrArg (Polynomial.map (algebraMap ℚ F)) hH
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, LDS_map] at e
    rw [show (algebraMap ℚ F) halfQ = ((1 : ℕ) : F) / ((2 : ℕ) : F) by simp [halfQ]] at e
    exact e
  have h3 : (toPoly Tq).map (algebraMap ℚ F) = (toPoly f).map (algebraMap ℚ F) *
      ∑ i, Polynomial.C (c i) * Si i + (toPoly S).map (algebraMap ℚ F) *
        ((toPoly f).map (algebraMap ℚ F) * (toPoly Bq).map (algebraMap ℚ F) +
          (toPoly B₁q).map (algebraMap ℚ F)) := by
    rw [← hLag]
    have e1 := congrArg (Polynomial.map (algebraMap ℚ F)) hL1
    have e2 := congrArg (Polynomial.map (algebraMap ℚ F)) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add] at e1 e2
    linear_combination e1 + (toPoly S).map (algebraMap ℚ F) * e2
  -- transcendence of `x`
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hev0 : ∀ P : F[X], P ≠ 0 → aeval x (P.map ι) ≠ 0 := fun P hP h0 ↦
    htr ⟨_, (Polynomial.map_ne_zero_iff ι.injective).mpr hP, h0⟩
  have hmap0 : ∀ P : ℚ[X], P ≠ 0 → P.map (algebraMap ℚ F) ≠ 0 := fun P hP ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ F).injective).mpr hP
  have hyF : y ^ 2 = aeval x (((toPoly f).map (algebraMap ℚ F)).map ι) := by rw [hφι]; exact hy
  have hy0 : y ≠ 0 := by
    intro h0; apply hev0 _ (hmap0 _ hsqf.ne_zero)
    rw [← hyF, h0, zero_pow two_ne_zero]
  have hxa : ∀ i, x - algebraMap Kc E (ι (a i)) ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun t : E ↦ t′) h0
    simp only [map_sub, hx, deriv_algebraMap, hC, map_zero, sub_zero] at this
    exact one_ne_zero this
  have hk := component_identity hC x y hx ι ((toPoly f).map (algebraMap ℚ F)) (n := 2)
    (by norm_num) hy0 hyF 1 _ _ _ _ _ _ _ a c Si (hev0 _ (hmap0 _ hD0)) (hev0 _ (hmap0 _ hS0))
    (hev0 _ (hmap0 _ hsqf.ne_zero)) hxa h1 h2 h3
  simp only [hφι] at hk
  -- the ordinates, the functional and its divisor
  have hS'0 : ∀ i, aeval (a i) (derivative (toPoly S)) ≠ 0 := fun i ↦ by
    rw [hder]; exact hSii i
  obtain ⟨b', ℓ, zz, hb'sq, hb'0, hzv, hnt⟩ := mum_divisor f S t hS0 hcopS hq0 hκF hprodE
    hcomps hmc hm a ha κ hSa hS'0 b hb
  set G : Fin m → BPoly F := fun i ↦ [[], [c i]] with hG
  have hz : ∀ i k, k < 2 → ℓ (resK (-1 : F) a b' G i k) = zz i k := by
    intro i k hk
    rw [hG, resK_two, hcd]
    exact hzv i k hk
  -- the curve over `F`
  set fL := liftK (K := F) f with hfL
  have hfLp : toPoly fL = (toPoly f).map (algebraMap ℚ F) := toPoly_liftK f
  have hlenL : fL.length = f.length := by simp [hfL, liftK]
  have hnt' : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly fL) 2 (fL.length - 1) (ptA 2 a)
      (ptB 2 (-1) b') (mqZ 2 zz) N := by
    intro N hN
    rw [hfLp, hlenL]
    exact hnt N hN
  -- not elementary: the integrand of the logarithmic part
  have hsqL : Squarefree (toPoly fL) := by
    rw [hfLp]; exact ((PerfectField.separable_iff_squarefree.mpr hsqf).map).squarefree
  have hdegL : (toPoly fL).natDegree = fL.length - 1 := by
    rw [hfLp, natDegree_map, hlenL]; exact natDegree_of_last hlc
  have hyL : y ^ 2 = aeval x ((toPoly fL).map ι) := by rw [hfL, map_liftK_comp]; exact hy
  have hbf' : ∀ i, b' i ^ 2 = (toPoly fL).eval (a i) := fun i ↦ by
    rw [sq, hb'sq, hfLp, eval_map, aeval_def]
  have hlog := superLogP_sound hC x y hx ι fL (n := 2) (by norm_num) hsqL hdegL
    (by rw [hlenL]; exact hpd) (by rw [hlenL]; exact hcop) hyL hgen (ζ := (-1 : F))
    (IsPrimitiveRoot.neg_one 0 (by norm_num)) [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q]
    (by simp) (by simp) a b' G (fun i ↦ by simp [hG]) ha hb'0 hbf' ℓ zz hz hnt'
  -- the decomposition
  have hint : integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G =
      (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
        aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
        ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y :=
    integrandE_two_form ι x y f Bq B₁q a c
  set v : E := aeval x ((toPoly Wq).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ 1 with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hr
  have hdecomp : (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) =
      integrandE ι x y fL [[], liftK (K := F) Bq] [[], liftK (K := F) B₁q] a G + (v′ + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, ← hA1, hk, hint]
    simp only [pow_one]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD0) v
  rw [hdecomp]
  intro hh
  have h10 := hh.sub_in hin
  rw [add_sub_cancel_right] at h10
  exact hlog h10

end FrontM

end Sup
