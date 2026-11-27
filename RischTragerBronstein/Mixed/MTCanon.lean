import RischTragerBronstein.Mixed.MTTransfer
import RischTragerBronstein.Mixed.FrontExpr

/-!
# Realizations exist: one more generator

A realization `T : MTower Fc ks Cc L` of height `n` generating `L` extends to a realization of
height `n + 1` in the monomial extension `L(t)`, `t′` prescribed by the kind `ks n` (a primitive
`t′ = η` or an exponential `t′ = a′ t`), over the constants of `L(t)`, and it generates `L(t)`
(`MTower.exists_succ`). No hypothesis on the tower is needed: the constants of `L(t)` are taken as
the new constant field, whatever they are.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open Curves Curves.LT CPoly Sup

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma adjoin_restrict_congr {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F₁ F₂ : IntermediateField K E) (h : F₁ = F₂) (a b : E) (hab : a = b) :
    (IntermediateField.adjoin F₁ {a}).restrictScalars K =
      (IntermediateField.adjoin F₂ {b}).restrictScalars K := by
  subst h; subst hab; rfl

/-- The derivative of the next generator, as a polynomial in it. -/
noncomputable def nextW (T : MTower Fc ks Cc L) : L[X] :=
  match ks T.n with
  | .prim η => C (T.ev T.n η)
  | .exp a => C (T.ev T.n a)′ * X

/-- **One more generator.** -/
theorem MTower.exists_succ (T : MTower Fc ks Cc L) (hgen : ∀ z : L, z ∈ T.F T.n) :
    ∃ (Cc' L' : Type u) (_ : Field Cc') (_ : Field L') (_ : Algebra Cc' L')
      (_ : Differential Cc') (_ : Differential L') (_ : DifferentialAlgebra Cc' L')
      (_ : CharZero Cc') (_ : CharZero L') (T' : MTower Fc ks Cc' L'),
      T'.n = T.n + 1 ∧ ∀ z : L', z ∈ T'.F T'.n := by
  classical
  letI : Differential (RatFunc L) := ratFuncOfDeriv (nextW T)
  haveI : DifferentialAlgebra L (RatFunc L) := differentialAlgebra_ratFuncOfDeriv (nextW T)
  haveI : CharZero (RatFunc L) :=
    charZero_of_injective_algebraMap (algebraMap L (RatFunc L)).injective
  obtain ⟨T', hn', hts', hev', hF'⟩ := T.exists_lift (RatFunc L)
  set m := T.n with hm
  set tX : RatFunc L := RatFunc.X with htX
  have htX' : tX′ = algebraMap L[X] (RatFunc L) (nextW T) := ratFuncOfDeriv_X (nextW T)
  set ts'' : ℕ → RatFunc L := Function.update T'.ts m tX with hts''
  have hlt : ∀ i, i < m → ts'' i = T'.ts i := fun i hi ↦ by
    rw [hts'', Function.update_of_ne (by omega)]
  have hevc : ∀ i, i ≤ m → ∀ q : LC i,
      evL (cM T'.hC T'.S T'.hx Fc T'.hSF).sem ts'' i q = T'.ev i q := fun i hi q ↦
    evL_congr _ _ _ i (fun j hj ↦ hlt j (by omega)) q
  let T'' : MTower Fc ks (constants (RatFunc L)) (RatFunc L) :=
    { S := T'.S
      hC := T'.hC
      hx := T'.hx
      hSF := T'.hSF
      n := m + 1
      ts := ts''
      hts := fun i hi ↦ by
        rw [hts'', Function.update_of_ne (by omega)]
        exact T'.hts i (by omega)
      ht := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · have e : evL (cM T'.hC T'.S T'.hx Fc T'.hSF).sem ts'' i = T'.ev i :=
            funext (hevc i hi'.le)
          rw [hlt i hi', e]
          exact T'.ht i (by omega)
        · have hsm : ts'' m = tX := by rw [hts'', Function.update_self]
          have e : evL (cM T'.hC T'.S T'.hx Fc T'.hSF).sem ts'' m = T'.ev m :=
            funext (hevc m le_rfl)
          rw [hsm, e, htX']
          unfold nextW
          rcases hk : ks T.n with η | a
          · simp only [kderC, hev']
            rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
          · simp only [kderC, hev', map_mul, deriv_algebraMap]
            rw [RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      hts0 := fun i hi a ha ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · rw [hlt i hi']
          exact T'.hts0 i (by omega) a ha
        · rw [hts'', Function.update_self]
          exact RatFunc.X_ne_zero
      hconst := T'.hconst }
  refine ⟨constants (RatFunc L), RatFunc L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T'', rfl, ?_⟩
  -- the levels below `m` are those of `T'`
  have hFeq : ∀ k, k ≤ m → T''.F k = T'.F k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := ih (by omega)
      have hk' : ts'' k = T'.ts k := hlt k (by omega)
      exact adjoin_restrict_congr _ _ e _ _ hk'
  have hsm : ts'' m = tX := by rw [hts'', Function.update_self]
  have hXmem : tX ∈ T''.F (m + 1) := by
    have := T''.ts_mem m
    rwa [show T''.ts m = tX from hsm] at this
  have hcoe : ∀ c : L, algebraMap L (RatFunc L) c ∈ T''.F (m + 1) := fun c ↦
    T''.le_succ m (by rw [hFeq m le_rfl]; exact hF' m c (hgen c))
  have hpoly : ∀ p : L[X], algebraMap L[X] (RatFunc L) p ∈ T''.F (m + 1) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact hcoe a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact mul_mem ih hXmem
  intro z
  show z ∈ T''.F (m + 1)
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hpoly _) (hpoly _)

end Curves.MT

/-! ### The base: the line `y = −c₀(x)` over `ℚ(x)` -/

namespace Curves.MT

open Curves Curves.LT CPoly Sup

lemma toB_line_map (K : Type) [Field K] [CharZero K] (c0 : CPoly ℚ) :
    (toB ([c0, [1]] : BPoly ℚ)).map (mapRingHom (algebraMap ℚ K)) =
      X + C ((toPoly c0).map (algebraMap ℚ K)) := by
  have h1 : toPoly ([1] : CPoly ℚ) = 1 := by simp [toPoly_cons]
  simp only [toB_cons, toB_nil, mul_zero, add_zero, h1, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, map_one, mul_one, coe_mapRingHom]
  rw [add_comm]

/-- **A realization of height `0` over the line**, in `K(x)` for a field of constants `K`. -/
theorem MTower.exists_zero_lineK (K : Type) [Field K] [CharZero K] (c0 : CPoly ℚ)
    (ks : (m : ℕ) → KindC m) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (T : MTower ([c0, [1]] : BPoly ℚ) ks Cc L),
      T.n = 0 ∧ ∀ z : L, z ∈ T.F T.n := by
  classical
  letI : Differential K := ⟨0⟩
  have hQ : ∀ a : K, a′ = 0 := fun _ ↦ rfl
  letI : Differential (RatFunc K) := ratFuncOfDeriv (1 : K[X])
  have hDA : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv (1 : K[X])
  have hCZ : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  set x : RatFunc K := RatFunc.X with hxdef
  have hx1 : x′ = 1 := by
    rw [hxdef, ratFuncOfDeriv_X, map_one]
  have htr : Transcendental K x :=
    transcendental_of_deriv_ne_zero hQ (by rw [hx1]; exact one_ne_zero)
  set p0 : K[X] := (toPoly c0).map (algebraMap ℚ K) with hp0
  set y : RatFunc K := -aeval x p0 with hydef
  set Fp : K[X][X] := (toB ([c0, [1]] : BPoly ℚ)).map (mapRingHom (algebraMap ℚ K)) with hFp
  have hFe : Fp = X + C p0 := toB_line_map K c0
  let S : CurveData K (RatFunc K) :=
    { x := x
      y := y
      F := Fp
      htr := htr
      monic := by rw [hFe]; exact monic_X_add_C _
      irr := fun G hG h0 ↦ by
        rw [hFe, natDegree_X_add_C, Nat.lt_one_iff] at hG
        rw [eq_C_of_natDegree_eq_zero hG] at h0 ⊢
        simp only [Polynomial.map_C, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
        rw [(injective_iff_map_eq_zero _).mp (transcendental_iff_injective.mp htr) _ h0, map_zero]
      root := by
        rw [hFe]
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hydef]
        ring }
  let T : MTower ([c0, [1]] : BPoly ℚ) ks K (RatFunc K) :=
    { S := S
      hC := hQ
      hx := hx1
      hSF := rfl
      n := 0
      ts := fun _ ↦ 0
      hts := fun _ _ ↦ rfl
      ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hconst := fun z hz ↦ (ratFunc_constants hQ z).mp hz }
  refine ⟨K, RatFunc K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hDA, inferInstance, hCZ, T, rfl, ?_⟩
  intro z
  change z ∈ (K⟮S.x⟯⟮S.y⟯).restrictScalars K
  have hxm : x ∈ (K⟮S.x⟯⟮S.y⟯).restrictScalars K :=
    (K⟮S.x⟯⟮S.y⟯).algebraMap_mem ⟨x, mem_adjoin_simple_self K x⟩
  have hpoly : ∀ p : K[X], algebraMap K[X] (RatFunc K) p ∈ (K⟮S.x⟯⟮S.y⟯).restrictScalars K := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact ((K⟮S.x⟯⟮S.y⟯).restrictScalars K).algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact mul_mem ih hxm
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hpoly _) (hpoly _)

/-- **Realizations of every height exist over the line**, generating their field. -/
theorem MTower.exists_line (c0 : CPoly ℚ) (ks : (m : ℕ) → KindC m) (n : ℕ) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (T : MTower ([c0, [1]] : BPoly ℚ) ks Cc L),
      T.n = n ∧ ∀ z : L, z ∈ T.F T.n := by
  induction n with
  | zero => exact MTower.exists_zero_lineK ℚ c0 ks
  | succ n ih =>
    obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hn, hgen⟩ := ih
    obtain ⟨Cc', L', i1, i2, i3, i4, i5, i6, i7, i8, T', hn', hgen'⟩ := T.exists_succ hgen
    exact ⟨Cc', L', i1, i2, i3, i4, i5, i6, i7, i8, T', by rw [hn', hn], hgen'⟩

end Curves.MT
