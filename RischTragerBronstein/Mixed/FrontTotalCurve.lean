import RischTragerBronstein.Mixed.FrontTotal
import RischTragerBronstein.Mixed.KBIrr
import RischTragerBronstein.Algebraic.SuperIrred

/-!
# The total integrator over a base curve

`FrontTotal.lean` makes the front end total over the line. The only fact about the line used
there is that a realization of height `0` exists (`MTower.exists_zero_lineK`); the steps above are
generic (`MTower.exists_succ`). Here:

* `HasBase Fc`: a realization of height `0` of the curve `Fc` exists, generating its field;
* `MTower.exists_of_base`: then realizations of every height exist;
* `front_terminates_c`, `integrateTc`: for a monic curve with `HasBase` the search over the bound
  terminates on every expression passing `frontOKc`, and `integrateTc` is a total function in
  `x`, `y`, `exp`, `log` with `integrateTc_none` (not elementary, in every realization) and
  `integrateTc_some` (a valid antiderivative witness, in every realization);
* **`hasBase_kumC`**: the radical curves `yⁿ = p(x)`, `p ∈ ℚ[x]` squarefree of positive degree,
  have a base. The field is `ℚ(x)[y]/(yⁿ − p)` with the derivation extending `d/dx`, taken over
  its own field of constants `C`, whatever it is: `yⁿ − p` stays irreducible over `C[x]`
  (Eisenstein at a simple factor of `p`), so the curve is a curve over `C`.

Hence `integrateKum`: a total integrator for expressions in `x`, `ⁿ√p`, `exp`, `log` with an
independent tower.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open Curves Curves.LT CPoly Sup

/-- **A realization of height `0` of the curve exists**, generating its field. -/
def HasBase (Fc : BPoly ℚ) : Prop :=
  ∀ ks : (m : ℕ) → KindC m,
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (T : MTower Fc ks Cc L),
      T.n = 0 ∧ ∀ z : L, z ∈ T.F T.n

/-- **Realizations of every height exist over a curve with a base.** -/
theorem MTower.exists_of_base {Fc : BPoly ℚ} (hb : HasBase Fc) (ks : (m : ℕ) → KindC m) (n : ℕ) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (T : MTower Fc ks Cc L),
      T.n = n ∧ ∀ z : L, z ∈ T.F T.n := by
  induction n with
  | zero => exact hb ks
  | succ n ih =>
    obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hn, hgen⟩ := ih
    obtain ⟨Cc', L', i1, i2, i3, i4, i5, i6, i7, i8, T', hn', hgen'⟩ := T.exists_succ hgen
    exact ⟨Cc', L', i1, i2, i3, i4, i5, i6, i7, i8, T', by rw [hn', hn], hgen'⟩

namespace Front

variable (Fc : BPoly ℚ)

/-- **The decidable side conditions** over the curve `Fc`. -/
def frontOKc (e : EE) : Bool :=
  curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length &&
    (comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e).isSome

/-- **Termination** over a curve with a base. -/
theorem front_terminates_c (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true) :
    ∃ N, (frontIntegrate Fc e N).isSome = true := by
  simp only [frontOKc, Bool.and_eq_true] at h
  obtain ⟨⟨hsh, hc⟩, hq⟩ := h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hn, hgen⟩ :=
    MTower.exists_of_base hb (ksOf Fc e) e.nodesOf.length
  obtain ⟨N₀, hN⟩ := front_decided Fc hmon hdeg hsh e hc hq T hn (fun z ↦ hn ▸ hgen z)
  obtain ⟨b, hb', -⟩ := hN N₀ le_rfl
  refine ⟨N₀, ?_⟩
  have := frontIntegrate_isSome Fc e N₀
  rw [hb'] at this
  cases hI : frontIntegrate Fc e N₀ with
  | none => rw [hI] at this; cases this
  | some o => rfl

/-- The bound at which the front end first answers. -/
def boundTc (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc)
    (e : EE) (h : frontOKc Fc e = true) : ℕ :=
  Nat.find (front_terminates_c Fc hmon hdeg hb e h)

lemma boundTc_spec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc)
    (e : EE) (h : frontOKc Fc e = true) :
    (frontIntegrate Fc e (boundTc Fc hmon hdeg hb e h)).isSome = true :=
  Nat.find_spec (front_terminates_c Fc hmon hdeg hb e h)

/-- **The total integrator over the curve**: `none` = not elementary, `some w` = an
antiderivative witness. -/
def integrateTc (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc)
    (e : EE) (h : frontOKc Fc e = true) : Option (ADW e.nodesOf.length) :=
  (frontIntegrate Fc e (boundTc Fc hmon hdeg hb e h)).get (boundTc_spec Fc hmon hdeg hb e h)

/-- `integrateTc` by a single pass over the bounds. -/
def integrateTcOne (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc)
    (e : EE) (h : frontOKc Fc e = true) : Option (ADW e.nodesOf.length) :=
  firstSome (frontIntegrate Fc e) (front_terminates_c Fc hmon hdeg hb e h)

@[csimp] theorem integrateTc_eq_one : @integrateTc = @integrateTcOne := by
  funext Fc hmon hdeg hb e h
  exact (firstSome_eq _ _).symm

lemma integrateTc_eq (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc)
    (e : EE) (h : frontOKc Fc e = true) :
    frontIntegrate Fc e (boundTc Fc hmon hdeg hb e h) = some (integrateTc Fc hmon hdeg hb e h) := by
  unfold integrateTc
  rw [Option.some_get]

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`some w` is an antiderivative**, in every realization of the tower of `e` generating its
field. -/
theorem integrateTc_some (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true) (w : ADW e.nodesOf.length)
    (hw : integrateTc Fc hmon hdeg hb e h = some w)
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ q, T.ev e.nodesOf.length q = evE Fc T e.nodesOf e ∧ T.ValidW e.nodesOf.length q w := by
  have he := integrateTc_eq Fc hmon hdeg hb e h
  rw [hw] at he
  exact frontIntegrate_valid Fc hmon hdeg e _ w he T hn hgen

/-- **`none` means not elementary**, in every realization. -/
theorem integrateTc_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true)
    (hw : integrateTc Fc hmon hdeg hb e h = none)
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  have he := integrateTc_eq Fc hmon hdeg hb e h
  rw [hw] at he
  have hd : frontDecide Fc e (boundTc Fc hmon hdeg hb e h) = some false := by
    rw [← frontIntegrate_isSome, he]; rfl
  intro hE
  have := (front_sound Fc hmon hdeg e _ false hd T hn hgen).mp hE
  cases this

/-- **`some w` means elementary**, in every realization. -/
theorem integrateTc_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true) (w : ADW e.nodesOf.length)
    (hw : integrateTc Fc hmon hdeg hb e h = some w)
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  have he := integrateTc_eq Fc hmon hdeg hb e h
  rw [hw] at he
  have hd : frontDecide Fc e (boundTc Fc hmon hdeg hb e h) = some true := by
    rw [← frontIntegrate_isSome, he]; rfl
  exact (front_sound Fc hmon hdeg e _ true hd T hn hgen).mpr rfl

end Front

/-! ### Radical curves `yⁿ = p(x)` -/

/-- The curve `yⁿ − p(x)`. -/
def kumC (n : ℕ) (p : CPoly ℚ) : BPoly ℚ := CPoly.neg p :: (List.replicate (n - 1) [] ++ [[1]])

lemma toB_replicate (k : ℕ) :
    toB (List.replicate k ([] : CPoly ℚ) ++ [[1]]) = (X : ℚ[X][X]) ^ k := by
  induction k with
  | zero =>
    have h1 : toPoly ([1] : CPoly ℚ) = 1 := by simp [toPoly_cons]
    simp [toB_cons, h1]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, toB_cons, ih, toPoly_nil, map_zero, zero_add,
      pow_succ']

lemma toB_kumC (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) :
    toB (kumC n p) = (X : ℚ[X][X]) ^ n - C (toPoly p) := by
  unfold kumC
  rw [toB_cons, toB_replicate, toPoly_neg, ← pow_succ', Nat.sub_add_cancel hn, map_neg]
  ring

lemma kumC_monic (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) : (toB (kumC n p)).Monic := by
  rw [toB_kumC n hn]; exact monic_X_pow_sub_C _ hn.ne'

lemma kumC_deg (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) :
    (toB (kumC n p)).natDegree = cvN (kumC n p) := by
  rw [toB_kumC n hn, natDegree_X_pow_sub_C]
  simp only [cvN, kumC, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]
  omega

/-- **The radical curve has a realization** (generic constants `K ⊇ ℚ` at the start). -/
theorem exists_zero_kumK (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 0 < n) (p : CPoly ℚ)
    (hsq : Squarefree (toPoly p)) (hp : 0 < (toPoly p).natDegree) (ks : (m : ℕ) → KindC m) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (T : MTower (kumC n p) ks Cc L),
      T.n = 0 ∧ ∀ z : L, z ∈ T.F T.n := by
  classical
  letI : Differential K := ⟨0⟩
  have hQK : ∀ a : K, a′ = 0 := fun _ ↦ rfl
  letI : Differential (RatFunc K) := ratFuncOfDeriv (1 : K[X])
  haveI hDA : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv (1 : K[X])
  haveI hCZ : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  -- the radicand over `K`
  set pK : K[X] := (toPoly p).map (algebraMap ℚ K) with hpK
  have hsep : (toPoly p).Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hsqK : Squarefree pK := (hsep.map (f := algebraMap ℚ K)).squarefree
  have hdegK : 0 < pK.natDegree := by rw [hpK, natDegree_map]; exact hp
  set f : (RatFunc K)[X] := X ^ n - C (algebraMap K[X] (RatFunc K) pK) with hf
  have hfirr : Irreducible f := irreducible_X_pow_sub_C_fraction n hn pK hsqK hdegK (RatFunc K)
  haveI : Fact (Irreducible f) := ⟨hfirr⟩
  haveI : FiniteDimensional (RatFunc K) (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis hfirr.ne_zero).finite
  letI : Differential (AdjoinRoot f) := differentialFiniteDimensional (RatFunc K) (AdjoinRoot f)
  haveI hDAL : DifferentialAlgebra (RatFunc K) (AdjoinRoot f) := differentialAlgebraFiniteDimensional
  haveI hCZL : CharZero (AdjoinRoot f) :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc K) (AdjoinRoot f)).injective
  let x : AdjoinRoot f := algebraMap (RatFunc K) (AdjoinRoot f) RatFunc.X
  have hx1 : x′ = 1 := by
    change (algebraMap (RatFunc K) (AdjoinRoot f) RatFunc.X)′ = 1
    rw [deriv_algebraMap, ratFuncOfDeriv_X, map_one, map_one]
  let y : AdjoinRoot f := AdjoinRoot.root f
  -- polynomials over `ℚ` at `x`
  have hev : ∀ q : ℚ[X], algebraMap (RatFunc K) (AdjoinRoot f)
      (algebraMap K[X] (RatFunc K) (q.map (algebraMap ℚ K))) = aeval x q := by
    intro q
    have : ((algebraMap (RatFunc K) (AdjoinRoot f)).comp
        ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap ℚ K)))) =
        ((aeval x : ℚ[X] →ₐ[ℚ] AdjoinRoot f) : ℚ[X] →+* AdjoinRoot f) := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · exact RingHom.congr_fun (Subsingleton.elim
          (((algebraMap (RatFunc K) (AdjoinRoot f)).comp
            ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap ℚ K)))).comp C)
          (((aeval x : ℚ[X] →ₐ[ℚ] AdjoinRoot f) : ℚ[X] →+* AdjoinRoot f).comp C)) a
      · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_X,
          RatFunc.algebraMap_X, RingHom.coe_coe, aeval_X]
        rfl
    exact RingHom.congr_fun this q
  have hyn : y ^ n = aeval x (toPoly p) := by
    have h0 : aeval y f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 : aeval y (X ^ n - C (algebraMap K[X] (RatFunc K) pK) : (RatFunc K)[X]) = 0 := h0
    rw [map_sub, map_pow, aeval_X, aeval_C] at h1
    rw [← hev (toPoly p)]
    exact sub_eq_zero.mp h1
  -- the curve over the constants
  have hQ : ∀ a : constants (AdjoinRoot f), a′ = 0 := fun _ ↦ rfl
  have htr : Transcendental (constants (AdjoinRoot f)) x :=
    transcendental_of_deriv_ne_zero hQ (by rw [hx1]; exact one_ne_zero)
  set pC : (constants (AdjoinRoot f))[X] :=
    (toPoly p).map (algebraMap ℚ (constants (AdjoinRoot f))) with hpC
  set Fp : (constants (AdjoinRoot f))[X][X] :=
    (toB (kumC n p)).map (mapRingHom (algebraMap ℚ (constants (AdjoinRoot f)))) with hFp
  have hFe : Fp = X ^ n - C pC := by
    rw [hFp, toB_kumC n hn]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      coe_mapRingHom]
    rfl
  have hsqC : Squarefree pC := (hsep.map (f := algebraMap ℚ (constants (AdjoinRoot f)))).squarefree
  have hdegC : 0 < pC.natDegree := by rw [hpC, natDegree_map]; exact hp
  have hFm : Fp.Monic := by rw [hFe]; exact monic_X_pow_sub_C _ hn.ne'
  have hFirr : Irreducible Fp := by
    rw [hFe]; exact irreducible_X_pow_sub_C_of_squarefree n hn pC hsqC hdegC
  have hroot : (Fp.map (aeval x).toRingHom).eval y = 0 := by
    rw [hFe]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hpC, aeval_map_algebraMap, hyn, sub_self]
  let S : CurveData (constants (AdjoinRoot f)) (AdjoinRoot f) :=
    ⟨x, y, Fp, htr, hFm, curve_irr x y htr Fp hFm hFirr hroot, hroot⟩
  let T : MTower (kumC n p) ks (constants (AdjoinRoot f)) (AdjoinRoot f) :=
    { S := S
      hC := hQ
      hx := hx1
      hSF := rfl
      n := 0
      ts := fun _ ↦ 0
      hts := fun _ _ ↦ rfl
      ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hconst := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩ }
  refine ⟨constants (AdjoinRoot f), AdjoinRoot f, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hCZL, T, rfl, ?_⟩
  intro z
  change z ∈ ((constants (AdjoinRoot f))⟮x⟯⟮y⟯).restrictScalars (constants (AdjoinRoot f))
  set M := ((constants (AdjoinRoot f))⟮x⟯⟮y⟯).restrictScalars (constants (AdjoinRoot f)) with hM
  have hxm : x ∈ M :=
    ((constants (AdjoinRoot f))⟮x⟯⟮y⟯).algebraMap_mem
      ⟨x, mem_adjoin_simple_self (constants (AdjoinRoot f)) x⟩
  have hym : y ∈ M := mem_adjoin_simple_self _ y
  have hpoly : ∀ q : K[X], algebraMap (RatFunc K) (AdjoinRoot f)
      (algebraMap K[X] (RatFunc K) q) ∈ M := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      have hw : (algebraMap (RatFunc K) (AdjoinRoot f) (algebraMap K (RatFunc K) a))′ = 0 := by
        rw [deriv_algebraMap, deriv_algebraMap, hQK a, map_zero, map_zero]
      exact M.algebraMap_mem ⟨_, hw⟩
    | add q r hq hr => rw [map_add, map_add]; exact add_mem hq hr
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
      exact mul_mem ih hxm
  have hrat : ∀ r : RatFunc K, algebraMap (RatFunc K) (AdjoinRoot f) r ∈ M := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact div_mem (hpoly _) (hpoly _)
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  induction g using Polynomial.induction_on with
  | C r => rw [aeval_C]; exact hrat r
  | add q r hq hr => rw [map_add]; exact add_mem hq hr
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mul_mem ih hym

/-- **Radical curves have a base.** -/
theorem hasBase_kumC (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) (hsq : Squarefree (toPoly p))
    (hp : 0 < (toPoly p).natDegree) : HasBase (kumC n p) :=
  fun ks ↦ exists_zero_kumK ℚ n hn p hsq hp ks

/-- The decidable conditions on the radical curve: `n ≥ 1`, `p` squarefree of positive degree. -/
def kumOK (n : ℕ) (p : CPoly ℚ) : Bool :=
  decide (0 < n) && squarefreeCheck p && decide (2 ≤ (trim p).length)

theorem hasBase_of_kumOK (n : ℕ) (p : CPoly ℚ) (h : kumOK n p = true) : HasBase (kumC n p) := by
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hsq⟩, hlen⟩ := h
  have htr : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hL := length_trim htr
  exact hasBase_kumC n hn p (squarefreeCheck_sound hsq) (by omega)

lemma kumOK_pos (n : ℕ) (p : CPoly ℚ) (h : kumOK n p = true) : 0 < n := by
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

namespace Front

/-- **The total integrator over `yⁿ = p(x)`**: expressions in `x`, `y = ⁿ√p`, `exp`, `log`. -/
def integrateKum (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) : Option (ADW e.nodesOf.length) :=
  integrateTc (kumC n p) (kumC_monic n (kumOK_pos n p hk) p) (kumC_deg n (kumOK_pos n p hk) p)
    (hasBase_of_kumOK n p hk) e h

/-- The bound found by `integrateKum`. -/
def boundKum (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) : ℕ :=
  boundTc (kumC n p) (kumC_monic n (kumOK_pos n p hk) p) (kumC_deg n (kumOK_pos n p hk) p)
    (hasBase_of_kumOK n p hk) e h

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`none` means not elementary.** -/
theorem integrateKum_none (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) (hw : integrateKum n p hk e h = none)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) :=
  integrateTc_none _ _ _ e h hw T hn hgen

/-- **`some w` means elementary, with a valid antiderivative witness.** -/
theorem integrateKum_some (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) (w : ADW e.nodesOf.length)
    (hw : integrateKum n p hk e h = some w)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) ∧
      ∃ q, T.ev e.nodesOf.length q = evE (kumC n p) T e.nodesOf e ∧
        T.ValidW e.nodesOf.length q w :=
  ⟨integrateTc_elementary _ _ _ e h w hw T hn hgen, integrateTc_some _ _ _ e h w hw T hn hgen⟩

end Front

end Curves.MT
