import RischTragerBronstein.Mixed.MobTrans
import RischTragerBronstein.Mixed.MobOracle
import RischTragerBronstein.Mixed.MobFun
import RischTragerBronstein.Mixed.ConstMum

/-!
# Sextics without a rational root: the check and its soundness (a118)

`∫ (A₀ + A₁ y)/D` on `y² = f(x)`, `deg f = 6`, with all the data given (`MobD`):

* a104's Hermite checks over `ℚ`, `L` with `T − f L = S Q′`;
* the poles split into **support orbits** (a109's Mumford pairs `(Uₖ, wₖ, eₖ)` with `f ≡ q₀ wₖ²`
  and `S′ gₖ ≡ L wₖ` modulo `Uₖ`, `N₀ Tr(gₖ) = eₖ deg Uₖ`) and **other orbits** where `f/q₀` is
  not a square (a108's `facsOK`, one prime per factor), all factors pairwise coprime, their
  product `κ S`;
* `g`, an irreducible factor of `f` (its root `θ` is never computed), and the certificate that
  `lc(f)/q₀` is not a square in `ℚ(θ)` (`facsOK` for the constant `lc f` at a root of `g`);
* the oracle on the quintic model of `f/q₀` at `θ` (`mobCheckC`, two primes, Cantor chains).

**`mob_divisor`**: the ordinates `γ wₖ(aᵢ)` on the support, the trace functional
(`exists_trace_functional2`: `±eₖ` on the support, `0` on the other orbits and on `√lc · ℚ(θ)`),
and no principal multiple of its divisor on the model (`mobCheckC_sound`, restricted, unscaled,
twisted). **`supPtsMobC_soundF`**: a104's proof with `mobLog_sound` in place of `superLogP_sound`.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC Differential IntermediateField

namespace Sup

/-- **The data** (proposed). -/
structure MobD where
  L : CPoly ℚ
  q0 : ℚ
  N0 : ℚ
  cs : List MO.MComp
  gs : List (CPoly ℚ)
  ns : List TC.FC
  fZ : List ℤ
  κg : ℚ
  t0 : ℚ
  κF : ℚ
  gZ : List ℤ
  inf : TC.FC
  lZ : List ℤ
  κl : ℚ
  tl : ℚ
  mc : MO.MobPrime × MO.MobPrime × List MO.CStepN

/-- The support data as a109's `MuD` (for `mcompsOK`). -/
def MobD.toMuD (t : MobD) : MuD := ⟨t.L, t.q0, t.N0, t.cs, t.gs, t.κF, .chain default default []⟩

/-- All the factors: the support components, then the other orbits. -/
def MobD.allF (t : MobD) : List (CPoly ℚ) :=
  (List.range t.cs.length).map (mcompQ t.cs) ++ t.ns.map (·.1)

/-- **The check with all the data given** (`deg f = 6`). `true`: not elementary. -/
def supPtsMobC (f : CPoly ℚ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (t : MobD) : Bool :=
  let S := nbPartK f D
  let F := t.allF
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (f.length = 7) &&
      !isZero D && squarefreeCheck S && decide (1 < (trim S).length) &&
      decide (t.L.length < (trim S).length) && QP.gcdOne S f && decide (t.q0 ≠ 0) &&
      decide (t.N0 ≠ 0) && decide (t.κF ≠ 0) && decide (t.cs ≠ []) &&
      decide (trim (TC.prodL F) = trim (smul t.κF S)) &&
      (List.range F.length).all (fun k ↦ (List.range k).all fun j ↦
        QP.gcdOne (F.getD j []) (F.getD k [])) &&
      mcompsOK f S t.toMuD &&
      TC.facsOK t.fZ t.ns && decide (trim (t.fZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κg f)) &&
      decide (t.κg = t.q0 * t.t0 * t.t0) &&
      TC.facsOK t.lZ [t.inf] && decide (t.inf.2.1 = t.gZ) &&
      decide (trim (t.lZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κl [f.getD 6 0])) &&
      decide (t.κl = t.q0 * t.tl * t.tl) &&
      MO.mobCheckC (smul t.q0⁻¹ f) t.gZ t.cs t.mc.1 t.mc.2.1 t.mc.2.2 then
    match hermQ f (A.getD 1 []) D with
    | some (_, T) => isZero (divMod (sub T (mul f t.L)) S).2
    | none => false
  else false

lemma list_prod_getD {M : Type*} [CommMonoid M] (l : List (CPoly ℚ)) (g : CPoly ℚ → M) :
    (l.map g).prod = ∏ k ∈ Finset.range l.length, g (l.getD k []) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, Finset.prod_range_succ']
    simp [mul_comm]

lemma allF_support (t : MobD) {k : ℕ} (hk : k < t.cs.length) : t.allF.getD k [] = mcompQ t.cs k := by
  rw [MobD.allF, List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _
    (by simpa using hk), List.getElem_map, List.getElem_range]

lemma allF_other (t : MobD) {k : ℕ} (hk : t.cs.length ≤ k) :
    t.allF.getD k [] = (t.ns.getD (k - t.cs.length) default).1 := by
  rw [MobD.allF, List.getD_append_right _ _ _ _ (by simpa using hk)]
  simp only [List.length_map, List.length_range, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t.ns[k - t.cs.length]? <;> rfl

lemma model_smul {F : Type*} [Field F] [CharZero F] [DecidableEq F] (f : CPoly ℚ)
    (hf6 : (toPoly f).natDegree = 6) (c : ℚ) (hc : c ≠ 0) (θ : F) (hθ : aeval θ (toPoly f) = 0) :
    toPoly (mobC (liftK (K := F) (smul c f)) θ) =
      Polynomial.C (c : F) * toPoly (mobC (liftK (K := F) f) θ) := by
  have hf6' : (toPoly (smul c f)).natDegree = 6 := by
    rw [toPoly_smul, natDegree_C_mul hc, hf6]
  have hθ' : aeval θ (toPoly (smul c f)) = 0 := by rw [toPoly_smul, map_mul, hθ, mul_zero]
  ext j
  rw [coeff_C_mul]
  by_cases hj : j < 6
  · rw [MO.model_coeff_K _ hf6' θ hθ' hj, MO.model_coeff_K _ hf6 θ hθ hj, toPoly_smul,
      Polynomial.map_mul, Polynomial.map_C, mul_comp, C_comp, coeff_C_mul, eq_ratCast]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (MO.natDegree_model _ hf6' θ hθ') (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (MO.natDegree_model _ hf6 θ hθ) (by omega)),
      mul_zero]

section Divisor

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

set_option maxHeartbeats 16000000 in
/-- **The functional and its divisor on the model.** -/
theorem mob_divisor (f S : CPoly ℚ) (t : MobD) (hS0 : toPoly S ≠ 0) (hcopS : QP.gcdOne S f = true)
    (hq0 : t.q0 ≠ 0) (hκF : t.κF ≠ 0) (hcs : t.cs ≠ [])
    (hprodE : trim (TC.prodL t.allF) = trim (smul t.κF S))
    (hcop : (List.range t.allF.length).all (fun k ↦ (List.range k).all fun j ↦
      QP.gcdOne (t.allF.getD j []) (t.allF.getD k [])) = true)
    (hcomps : mcompsOK f S t.toMuD = true)
    (hns : TC.facsOK t.fZ t.ns = true)
    (hfZ : trim (t.fZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κg f))
    (hκg : t.κg = t.q0 * t.t0 * t.t0)
    (hinf : TC.facsOK t.lZ [t.inf] = true) (hinfg : t.inf.2.1 = t.gZ)
    (hlZ : trim (t.lZ.map fun z : ℤ ↦ (z : ℚ)) = trim (smul t.κl [f.getD 6 0]))
    (hκl : t.κl = t.q0 * t.tl * t.tl)
    (hmc : MO.mobCheckC (smul t.q0⁻¹ f) t.gZ t.cs t.mc.1 t.mc.2.1 t.mc.2.2 = true)
    (hf6 : (toPoly f).natDegree = 6)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly S).map (algebraMap ℚ F) = Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (hS'0 : ∀ i, aeval (a i) (derivative (toPoly S)) ≠ 0)
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    (θ : F) (hθ : aeval θ (toPoly (t.gZ.map fun z : ℤ ↦ (z : ℚ))) = 0)
    (βi : F) (hβi : βi * βi = ((f.getD 6 0 : ℚ) : F)) :
    ∃ (b' : Fin m → F) (ℓ : F →ₗ[ℚ] ℚ) (zz : Fin m → ℕ → ℤ),
      (∀ i, b' i * b' i = aeval (a i) (toPoly f)) ∧ (∀ i, b' i ≠ 0) ∧
      (∀ i k, k < 2 → ℓ (aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S)) *
        ((-1 : F) ^ k * b' i)) = zz i k) ∧
      (∀ s : ℚ⟮θ⟯, ℓ (βi * (s : F)) = 0) ∧
      ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly (mobC (liftK (K := F) f) θ)) 2 5
        (ptA 2 (mobPtA a θ)) (ptB 2 (-1) (mobPtB a b' θ βi)) (mqZ 2 (mobZ zz)) N := by
  classical
  have hroot : ∀ i, aeval (a i) (toPoly S) = 0 := fun i ↦ by
    rw [aeval_def, ← eval_map, hSa, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  set nF := t.allF.length with hnF
  set U : ℕ → ℚ[X] := fun k ↦ toPoly (t.allF.getD k []) with hU
  have hprodP : ∏ k ∈ Finset.range nF, U k = Polynomial.C t.κF * toPoly S := by
    have e := congrArg toPoly hprodE
    rw [toPoly_trim, toPoly_trim, TC.toPoly_prodL, toPoly_smul, list_prod_getD] at e
    exact e
  have hdisj : ∀ j k, j < nF → k < nF → j ≠ k → ∀ z : F, aeval z (U j) = 0 → aeval z (U k) ≠ 0 := by
    intro j k hj hk hjk z hz
    have hc := List.all_eq_true.mp hcop
    rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
    · have := List.all_eq_true.mp (hc k (List.mem_range.mpr hk)) j (List.mem_range.mpr hlt)
      exact QP.gcdOne_root this z hz
    · have := List.all_eq_true.mp (hc j (List.mem_range.mpr hj)) k (List.mem_range.mpr hlt)
      intro hz'
      exact QP.gcdOne_root this z hz' hz
  obtain ⟨κc, hκc, hκr, hκcard⟩ := comp_partition a ha κ (toPoly S) hS0 hSa U t.κF hκF hprodP hdisj
  have hsupU : ∀ k < t.cs.length, U k = toPoly (mcompQ t.cs k) := fun k hk ↦ by
    simp only [hU, allF_support t hk]
  have hMF : ∀ {k}, k < t.cs.length →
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
      ∀ j < k, QP.gcdOne (mcompQ t.cs j) (mcompQ t.cs k) = true :=
    fun hk ↦ mcompsOK_facts (F := F) (t := t.toMuD) hcomps hk
  -- the support components
  have hlcQ : ∀ k < t.cs.length, (mcompQ t.cs k).getD ((mcompQ t.cs k).length - 1) 0 ≠ 0 := by
    intro k hk'
    have hl := (hMF hk').1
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
  have hcardS : ∀ k < t.cs.length,
      (Finset.univ.filter fun i ↦ κc i = k).card = (MO.compU t.cs k).length - 1 := by
    intro k hk'
    rw [hκcard k (by simp [hnF, MobD.allF]; omega), hsupU k hk', hdegQ k hk']
  -- the other orbits
  have hnsF : ∀ k, t.cs.length ≤ k → k < nF → (t.ns.getD (k - t.cs.length) default) ∈ t.ns := by
    intro k hk1 hk2
    have : k - t.cs.length < t.ns.length := by simp [hnF, MobD.allF] at hk2; omega
    rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem this
  have hothU : ∀ k, t.cs.length ≤ k → U k = toPoly (t.ns.getD (k - t.cs.length) default).1 :=
    fun k hk ↦ by simp only [hU, allF_other t hk]
  -- irreducible monic minimal polynomials of all the poles
  have hirrU : ∀ i, Irreducible (U (κc i)) := by
    intro i
    by_cases hs : κc i < t.cs.length
    · rw [hsupU _ hs]
      exact Kron.irredQ_sound _ (hMF hs).2.1
    · rw [hothU _ (not_lt.mp hs)]
      have hc := List.all_eq_true.mp hns _ (hnsF _ (not_lt.mp hs) (hκc i))
      simp only [Bool.and_eq_true] at hc
      exact Kron.irredQ_sound _ hc.1.1.1
  set μ : Fin m → ℚ[X] := fun i ↦ Polynomial.C (U (κc i)).leadingCoeff⁻¹ * U (κc i) with hμ
  have hlc0 : ∀ i, (U (κc i)).leadingCoeff ≠ 0 := fun i ↦
    leadingCoeff_ne_zero.mpr (hirrU i).ne_zero
  have hμm : ∀ i, (μ i).Monic := fun i ↦ by
    simp only [hμ, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hlc0 i)]
  have hμirr : ∀ i, Irreducible (μ i) := fun i ↦
    (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (hlc0 i))))).mpr
      (hirrU i)
  have hμa : ∀ i, aeval (a i) (μ i) = 0 := fun i ↦ by
    simp only [hμ, map_mul, hκr i, mul_zero]
  -- a support point, the ordinates
  have hfa0 : ∀ i, aeval (a i) (toPoly f) ≠ 0 := fun i ↦ QP.gcdOne_root hcopS (a i) (hroot i)
  have hcs0 : 0 < t.cs.length := List.length_pos_of_ne_nil hcs
  obtain ⟨i₀, hi₀⟩ : ∃ i, κc i = 0 := by
    have hpos : 0 < (Finset.univ.filter fun i ↦ κc i = 0).card := by
      rw [hcardS 0 hcs0, ← hdegQ 0 hcs0]
      have := (Kron.irredQ_sound _ (hMF hcs0).2.1).natDegree_pos
      exact this
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  set w : Fin m → F := fun i ↦ aeval (a i) (toPoly (MO.compW t.cs (κc i))) with hw
  have hfw : ∀ i, κc i < t.cs.length → aeval (a i) (toPoly f) = (t.q0 : F) * (w i * w i) :=
    fun i hi ↦ (hMF hi).2.2.1 (a i) (by rw [← hsupU _ hi]; exact hκr i)
  have hw0 : ∀ i, κc i < t.cs.length → w i ≠ 0 := fun i hi h0 ↦
    hfa0 i (by rw [hfw i hi, h0, mul_zero, mul_zero])
  have hi₀s : κc i₀ < t.cs.length := by rw [hi₀]; exact hcs0
  set γ : F := b i₀ / w i₀ with hγdef
  have hγ : γ * γ = (t.q0 : F) := by
    rw [hγdef, div_mul_div_comm, hb, hfw i₀ hi₀s, mul_div_assoc,
      div_self (mul_ne_zero (hw0 i₀ hi₀s) (hw0 i₀ hi₀s)), mul_one]
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hγ
    exact hq0 (by exact_mod_cast hγ.symm)
  set b' : Fin m → F := fun i ↦ if κc i < t.cs.length then γ * w i else b i with hb'
  have hb'sq : ∀ i, b' i * b' i = aeval (a i) (toPoly f) := fun i ↦ by
    by_cases hi : κc i < t.cs.length
    · simp only [hb', if_pos hi]; rw [hfw i hi, ← hγ]; ring
    · simp only [hb', if_neg hi]; exact hb i
  have hb'0 : ∀ i, b' i ≠ 0 := fun i h0 ↦ hfa0 i (by rw [← hb'sq, h0, mul_zero])
  -- the elements on which the functional must vanish
  set z : Fin (m + 2) → F := fun j ↦ if h : j.val < m then b ⟨j.val, h⟩ else
    if j.val = m then θ else βi with hzdef
  have hgQ0 : toPoly (t.gZ.map fun z : ℤ ↦ (z : ℚ)) ≠ 0 := by
    intro h0
    have hc := List.all_eq_true.mp hinf t.inf (List.mem_singleton_self _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hirr, hκ⟩, hsc⟩, -⟩ := hc
    have e := congrArg toPoly hsc
    rw [toPoly_trim, toPoly_trim, toPoly_smul, hinfg, h0] at e
    exact (Kron.irredQ_sound _ hirr).ne_zero
      ((mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hκ))
  have hzi : ∀ j, IsIntegral ℚ (z j) := by
    intro j
    simp only [hzdef]
    split_ifs with h1 h2
    · refine IsIntegral.of_pow two_pos ?_
      rw [sq, hb]
      exact TC.isIntegral_aeval (IsAlgebraic.isIntegral ⟨μ _, (hμirr _).ne_zero, hμa _⟩) _
    · exact IsAlgebraic.isIntegral ⟨_, hgQ0, hθ⟩
    · refine IsIntegral.of_pow two_pos ?_
      rw [sq, hβi]
      exact isIntegral_algebraMap
  obtain ⟨ℓ₀, hℓ₀, hℓodd⟩ := exists_trace_functional2 a μ hμirr hμm hμa z hzi γ t.q0 hγ hγ0
  have hbz : ∀ i, b i ∈ Set.range z := fun i ↦
    ⟨⟨i.val, by omega⟩, by simp [hzdef, i.isLt]⟩
  have hθz : θ ∈ Set.range z := ⟨⟨m, by omega⟩, by simp [hzdef]⟩
  have hβz : βi ∈ Set.range z := ⟨⟨m + 1, by omega⟩, by simp [hzdef]⟩
  -- the infinity: `lc/q₀` is not a square in `ℚ(θ)`
  have hθinf : aeval θ (toPoly t.inf.1) = 0 := by
    have hc := List.all_eq_true.mp hinf t.inf (List.mem_singleton_self _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨-, hκ⟩, hsc⟩, -⟩ := hc
    have e := congrArg (aeval θ) (congrArg toPoly hsc)
    rw [toPoly_trim, toPoly_trim, toPoly_smul, hinfg, hθ, map_mul, aeval_C] at e
    exact (mul_eq_zero.mp e.symm).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr hκ)
  have hinf0 : ∀ s : ℚ⟮θ⟯, ℓ₀ (βi * (s : F)) = 0 := by
    intro s
    obtain ⟨P1, P2, hs⟩ := (mem_adjoin_simple_iff ℚ (s : F)).mp s.2
    rw [hs, mul_comm]
    refine hℓodd θ βi (toPoly [f.getD 6 0]) P1 P2 (Or.inr hθz) hβz ?_ ?_
    · rw [hβi]; simp [toPoly_cons, toPoly_nil]
    · exact TC.facsOK_mem t.lZ [t.inf] hinf t.inf (List.mem_singleton_self _) [f.getD 6 0] t.κl
        t.q0 t.tl hlZ hκl θ hθinf
  -- the values
  set c : Fin m → F := fun i ↦ aeval (a i) (toPoly t.L) / aeval (a i) (derivative (toPoly S))
    with hcdef
  set g : Fin m → ℚ[X] := fun i ↦ toPoly (t.gs.getD (κc i) []) with hg
  have hres : ∀ i, κc i < t.cs.length → c i * b' i = γ * aeval (a i) (g i) := by
    intro i hi
    have e := (hMF hi).2.2.2.1 (a i) (by rw [← hsupU _ hi]; exact hκr i)
    simp only [hcdef, hb', if_pos hi]
    rw [div_mul_eq_mul_div, div_eq_iff (hS'0 i)]
    simp only [hg, hw]
    linear_combination (-γ) * e
  have hval : ∀ i, κc i < t.cs.length →
      (t.N0 • ℓ₀) (γ * aeval (a i) (g i)) = (MO.compM t.cs (κc i) : ℚ) := by
    intro i hi
    have hμd : (μ i).natDegree = (MO.compU t.cs (κc i)).length - 1 := by
      simp only [hμ]
      rw [natDegree_C_mul (inv_ne_zero (hlc0 i)), hsupU _ hi, hdegQ _ hi]
    rw [LinearMap.smul_apply, hℓ₀, smul_eq_mul, hμd]
    have htr := (hMF hi).2.2.2.2.1
    rw [trC_eq _ _ (hlcQ _ hi), hdegQ _ hi] at htr
    have hd0 : (((MO.compU t.cs (κc i)).length - 1 : ℕ) : ℚ) ≠ 0 := by
      have h1 : 0 < (Finset.univ.filter fun j ↦ κc j = κc i).card :=
        Finset.card_pos.mpr ⟨i, by simp⟩
      rw [hcardS _ hi] at h1
      exact_mod_cast h1.ne'
    simp only [hμ, hg] at htr ⊢
    rw [hsupU _ hi, mul_div_assoc', htr]
    field_simp
  have hval0 : ∀ i, ¬ κc i < t.cs.length → (t.N0 • ℓ₀) (c i * b' i) = 0 := by
    intro i hi
    have hmem := hnsF _ (not_lt.mp hi) (hκc i)
    have hroot' : aeval (a i) (toPoly (t.ns.getD (κc i - t.cs.length) default).1) = 0 := by
      rw [← hothU _ (not_lt.mp hi)]; exact hκr i
    simp only [hcdef, hb', if_neg hi]
    rw [LinearMap.smul_apply, hℓodd (a i) (b i) (toPoly f) _ _ (Or.inl ⟨i, rfl⟩) (hbz i) (hb i)
      (TC.facsOK_mem t.fZ t.ns hns _ hmem f t.κg t.q0 t.t0 hfZ hκg (a i) hroot'), smul_zero]
  set zz : Fin m → ℕ → ℤ := fun i k ↦ if κc i < t.cs.length then
    (if k = 0 then (MO.compM t.cs (κc i) : ℤ) else -(MO.compM t.cs (κc i) : ℤ)) else 0 with hzz
  refine ⟨b', t.N0 • ℓ₀, zz, hb'sq, hb'0, ?_, fun s ↦ ?_, ?_⟩
  · intro i k hk
    by_cases hi : κc i < t.cs.length
    · interval_cases k
      · rw [pow_zero, one_mul, show c i * b' i = _ from hres i hi, hval i hi]
        simp [hzz, hi]
      · rw [show c i * ((-1 : F) ^ 1 * b' i) = -(c i * b' i) by ring, map_neg,
          hres i hi, hval i hi]
        simp [hzz, hi]
    · interval_cases k
      · rw [pow_zero, one_mul, hval0 i hi]; simp [hzz, hi]
      · rw [show c i * ((-1 : F) ^ 1 * b' i) = -(c i * b' i) by ring, map_neg, hval0 i hi]
        simp [hzz, hi]
  · rw [LinearMap.smul_apply, hinf0 s, smul_zero]
  · intro N hN hP
    -- the support points
    set sup := Finset.univ.filter fun i : Fin m ↦ κc i < t.cs.length with hsup
    set eS : Fin sup.card ≃ sup := sup.equivFin.symm with heS
    have hsupm : ∀ j : Fin sup.card, κc (eS j).1 < t.cs.length := fun j ↦
      (Finset.mem_filter.mp (eS j).2).2
    set α : Fin sup.card → F := fun j ↦ a (eS j).1 with hα
    set κ' : Fin sup.card → ℕ := fun j ↦ κc (eS j).1 with hκ'
    have hαinj : Function.Injective α := fun j j' h ↦
      eS.injective (Subtype.ext (ha h))
    have hu : ∀ j, aeval (α j) (toPoly (MO.compU t.cs (κ' j))) = 0 := fun j ↦ by
      rw [← MO.aeval_castQ, show ((MO.compU t.cs (κ' j)).map fun a : ℤ ↦ (a : ℚ)) =
        mcompQ t.cs (κ' j) from rfl, ← hsupU _ (hsupm j)]
      exact hκr _
    have hcard' : ∀ k < t.cs.length,
        (Finset.univ.filter fun j ↦ κ' j = k).card = (MO.compU t.cs k).length - 1 := by
      intro k hk
      rw [← hcardS k hk]
      refine Finset.card_bij (fun j _ ↦ (eS j).1) (fun j hj ↦ ?_) (fun j _ j' _ h ↦ ?_)
        (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · exact eS.injective (Subtype.ext h)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hmem : i ∈ sup := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hk⟩
        exact ⟨eS.symm ⟨i, hmem⟩, by simp [hκ', hi], by simp⟩
    have hf6' : (toPoly (smul t.q0⁻¹ f)).natDegree = 6 := by
      rw [toPoly_smul, natDegree_C_mul (inv_ne_zero hq0), hf6]
    have hor := MO.mobCheckC_sound (smul t.q0⁻¹ f) t.gZ t.cs _ _ _ hmc θ hθ α κ' hsupm hαinj hu
      hcard' (N * 2) (by omega)
    -- restrict to the support points, first sheet
    set zz' := mobZ zz with hzz'
    set emb : Fin sup.card → Fin ((m + 1) * 2) := fun j ↦
      finProdFinEquiv (Fin.castSucc (eS j).1, (0 : Fin 2)) with hemb
    have hemb_inj : Function.Injective emb := fun j j' h ↦ by
      have := finProdFinEquiv.injective h
      simp only [Prod.mk.injEq] at this
      exact eS.injective (Subtype.ext (Fin.castSucc_injective _ this.1))
    have hnegs : ∀ i, κc i < t.cs.length → negZ 2 zz' (Fin.castSucc i) = MO.compM t.cs (κc i) := by
      intro i hi
      simp only [negZ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hzz', mobZ,
        Fin.lastCases_castSucc, hzz, if_pos hi]
      simp
    have hmq0 : ∀ j, mqZ 2 zz' (emb j) = 2 * MO.compM t.cs (κ' j) := by
      intro j
      have hf1 : fibI (emb j) = Fin.castSucc (eS j).1 := by simp [hemb]
      have hf2 : ((fibK (emb j) : Fin 2) : ℕ) = 0 := by simp [hemb]
      have hz0 : zz' (Fin.castSucc (eS j).1) 0 = (MO.compM t.cs (κ' j) : ℤ) := by
        simp only [hzz', mobZ, Fin.lastCases_castSucc, hzz, if_pos (hsupm j)]
        rfl
      unfold mqZ
      rw [hf1, hf2, hz0, hnegs _ (hsupm j)]
      show ((MO.compM t.cs (κ' j) : ℤ) + ((MO.compM t.cs (κ' j) : ℕ) : ℤ)).toNat = _
      omega
    have hmq1 : ∀ q, (∀ j, emb j ≠ q) → mqZ 2 zz' q = 0 := by
      intro q hq
      obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective q
      induction i' using Fin.lastCases with
      | last => simp [mqZ, negZ, fibI, fibK, hzz', mobZ]
      | cast i =>
        by_cases hi : κc i < t.cs.length
        · have hk : k = 1 := by
            fin_cases k
            · exfalso
              have hmem : i ∈ sup := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
              exact hq (eS.symm ⟨i, hmem⟩) (by simp [hemb])
            · rfl
          subst hk
          simp only [mqZ, fibI, fibK, Equiv.symm_apply_apply, hnegs i hi]
          simp only [hzz', mobZ, Fin.lastCases_castSucc, hzz, if_pos hi, Fin.val_one]
          simp
        · simp [mqZ, negZ, fibI, fibK, hzz', mobZ, hzz, hi]
    have h1 := MR.PrincipalMulN.restrict emb hemb_inj hmq1 hP
    have ea : (fun j ↦ ptA 2 (mobPtA a θ) (emb j)) = fun j ↦ (α j - θ)⁻¹ := funext fun j ↦ by
      simp [ptA, hemb, fibI, mobPtA, hα]
    have eb : (fun j ↦ ptB 2 (-1) (mobPtB a b' θ βi) (emb j)) =
        fun j ↦ γ * (aeval (α j) (toPoly (MO.compW t.cs (κ' j))) * ((α j - θ)⁻¹) ^ 3) :=
      funext fun j ↦ by
        simp only [ptB, hemb, fibI, fibK, Equiv.symm_apply_apply, Fin.val_zero, pow_zero, one_mul,
          mobPtB, Fin.lastCases_castSucc, hb', if_pos (hsupm j), hw, hα, hκ']
        ring
    have em : (fun j ↦ mqZ 2 zz' (emb j)) = fun j ↦ 2 * MO.compM t.cs (κ' j) := funext hmq0
    rw [ea, eb, em] at h1
    have h3 := MR.PrincipalMulN.unscale 2 h1
    have h4 := MR.PrincipalMulN.twist γ⁻¹ (inv_ne_zero hγ0) h3
    have hcurve : Polynomial.C (γ⁻¹ ^ 2) * toPoly (mobC (liftK (K := F) f) θ) =
        toPoly (mobC (liftK (K := F) (smul t.q0⁻¹ f)) θ) := by
      have hθf : aeval θ (toPoly f) = 0 := by
        obtain ⟨c', hc'⟩ := MO.dvd_of_rem (by
          unfold MO.mobCheckC at hmc
          simp only [Bool.and_eq_true] at hmc
          exact hmc.1.1.1.1.1.2)
        have := congrArg (aeval θ) hc'
        rw [map_mul, hθ, zero_mul, toPoly_smul, map_mul, aeval_C] at this
        exact (mul_eq_zero.mp this).resolve_left (by simpa using hq0)
      rw [model_smul f hf6 t.q0⁻¹ (inv_ne_zero hq0) θ hθf, inv_pow, sq, hγ]
      simp
    have hpt : (fun j ↦ γ⁻¹ * (γ * (aeval (α j) (toPoly (MO.compW t.cs (κ' j))) *
        ((α j - θ)⁻¹) ^ 3))) = fun j ↦ aeval (α j) (toPoly (MO.compW t.cs (κ' j))) *
        ((α j - θ)⁻¹) ^ 3 := funext fun j ↦ by rw [← mul_assoc, inv_mul_cancel₀ hγ0, one_mul]
    rw [hcurve, hpt] at h4
    exact hor h4

end Divisor

section FrontMob

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 16000000 in
/-- **The check is sound over any field containing the poles and their ordinates.** -/
theorem supPtsMobC_soundF (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (ι : F →+* Kc)
    (f : CPoly ℚ) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (A : List (CPoly ℚ)) (D : CPoly ℚ) (t : MobD)
    {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (κ : F)
    (hSa : (toPoly (nbPartK f D)).map (algebraMap ℚ F) =
      Polynomial.C κ * ∏ i, (X - Polynomial.C (a i)))
    (b : Fin m → F) (hb : ∀ i, b i * b i = aeval (a i) (toPoly f))
    (θ : F) (hθ : aeval θ (toPoly (t.gZ.map fun z : ℤ ↦ (z : ℚ))) = 0)
    (βi : F) (hβi : βi * βi = ((f.getD 6 0 : ℚ) : F))
    (h : supPtsMobC f A D t = true) :
    ¬ HasElementaryIntegral (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) := by
  classical
  unfold supPtsMobC at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqc, hlc⟩, hf7⟩, hDz⟩, hsqS⟩, hSlen⟩, hLlen⟩, hcopS⟩, hq0⟩,
    hN0⟩, hκF⟩, hcsne⟩, hprodE⟩, hallcop⟩, hcomps⟩, hns⟩, hfZ⟩, hκg⟩, hinf⟩, hinfg⟩, hlZ⟩, hκl⟩,
    hmc⟩ := hchk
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
  have hf6 : (toPoly f).natDegree = 6 := by rw [natDegree_of_last hlc, hf7]
  have hlcv : (toPoly f).leadingCoeff = f.getD 6 0 := by
    rw [leadingCoeff, hf6, coeff_toPoly]
  obtain ⟨b', ℓ, zz, hb'sq, hb'0, hzv, hinf0, hnt⟩ := mob_divisor f S t hS0 hcopS hq0 hκF hcsne
    hprodE hallcop hcomps hns hfZ hκg hinf hinfg hlZ hκl hmc hf6 a ha κ hSa hS'0 b hb θ hθ βi hβi
  -- `θ` is a root of `f`
  have hθf : aeval θ (toPoly f) = 0 := by
    obtain ⟨c', hc'⟩ := MO.dvd_of_rem (by
      unfold MO.mobCheckC at hmc
      simp only [Bool.and_eq_true] at hmc
      exact hmc.1.1.1.1.1.2)
    have := congrArg (aeval θ) hc'
    rw [map_mul, hθ, zero_mul, toPoly_smul, map_mul, aeval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (by simpa using hq0)
  set K₁ := ℚ⟮θ⟯ with hK₁
  set θ₀ : K₁ := AdjoinSimple.gen ℚ θ with hθ₀
  have hθ₀f : aeval θ₀ (toPoly f) = 0 := by
    apply (K₁.val : K₁ →+* F).injective
    rw [MO.map_aevalQ, map_zero]
    exact hθf
  have hmodel : toPoly ((mobC (liftK (K := K₁) f) θ₀).map (K₁.val : K₁ →+* F)) =
      toPoly (mobC (liftK (K := F) f) θ) := by
    rw [toPoly_mapK, MO.model_map f hf6 (K₁.val : K₁ →+* F) θ₀ hθ₀f]
    rfl
  have hκ0 : κ ≠ 0 := hκ0
  have hlog := mobLog_sound (F₀ := K₁) (K₁.val : K₁ →+* F) hC x y hx ι f hf6 hsqf hy hgen θ₀
    hθ₀f Bq B₁q t.L S a ha c κ hκ0 hSa hLag b' (fun i ↦ by rw [sq, hb'sq]) hb'0 βi
    (by rw [sq, hβi, ← hlcv]; rfl) ℓ zz (fun i k hk ↦ by rw [hcd]; exact hzv i k hk)
    (fun s ↦ hinf0 s) (fun N hN ↦ by rw [hmodel]; exact hnt N hN)
  -- the decomposition
  set v : E := aeval x ((toPoly Wq).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ 1 with hv
  set r : E := aeval x ((toPoly (A.getD 0 [])).map (algebraMap ℚ Kc)) /
    aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hr
  have hdecomp : (∑ j ∈ Finset.range 2,
      aeval x ((toPoly (A.getD j [])).map (algebraMap ℚ Kc)) /
        aeval x ((toPoly D).map (algebraMap ℚ Kc)) * y ^ j) =
      (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
        aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) /
          aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
        ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y + (v′ + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, ← hA1, hk]
    simp only [pow_one]
    ring
  have hin : HasElementaryIntegralIn (v′ + r) := hasElementaryIntegralIn_ratKc hC x hx _ _
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD0) v
  rw [hdecomp]
  intro hh
  have h10 := hh.sub_in hin
  rw [add_sub_cancel_right] at h10
  exact hlog h10

end FrontMob

end Sup
