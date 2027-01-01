import RischTragerBronstein.Mixed.MTKFinal
import RischTragerBronstein.Mixed.MTCanon

/-!
# Realizations of a tower over `Rk(x)` exist

`Mixed/MTCanon.lean` over a constant field `Rk` and the line (a288, range B):

* `MTower.exists_succ`: a realization of height `n` generating `L` extends to one of height `n + 1`
  in `L(t)`, over the constants of `L(t)`, generating `L(t)`;
* `MTower.exists_zero`: the realization of height `0` in `Rk(x)`, constants `Rk`;
* `MTower.exists_line`: realizations of every height exist, whatever the kinds.

The structure of `Rk`-algebra of the new constant field is part of the data.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace MTK

open CPoly Sup Curves

open scoped Curves.LT

universe u

variable {Rk : Type} [Field Rk] [DecidableEq Rk] {ks : (m : ℕ) → KindC Rk m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L] [Algebra Rk Cc]

/-- The derivative of the next generator, as a polynomial in it. -/
noncomputable def nextW (T : MTower Rk ks Cc L) : L[X] :=
  match ks T.n with
  | .prim η => C (T.ev T.n η)
  | .exp a => C (T.ev T.n a)′ * X

/-- **One more generator.** -/
theorem MTower.exists_succ (T : MTower Rk ks Cc L) (hgen : ∀ z : L, z ∈ T.F T.n) :
    ∃ (Cc' L' : Type u) (_ : Field Cc') (_ : Field L') (_ : Algebra Cc' L')
      (_ : Differential Cc') (_ : Differential L') (_ : DifferentialAlgebra Cc' L')
      (_ : CharZero Cc') (_ : CharZero L') (_ : Algebra Rk Cc') (T' : MTower Rk ks Cc' L'),
      T'.n = T.n + 1 ∧ ∀ z : L', z ∈ T'.F T'.n := by
  classical
  letI : Differential (RatFunc L) := ratFuncOfDeriv (nextW T)
  haveI : DifferentialAlgebra L (RatFunc L) := differentialAlgebra_ratFuncOfDeriv (nextW T)
  haveI : CharZero (RatFunc L) :=
    charZero_of_injective_algebraMap (algebraMap L (RatFunc L)).injective
  obtain ⟨iA, T', -, hn', hts', hev', hF'⟩ := T.exists_lift (RatFunc L)
  set m := T.n with hm
  set tX : RatFunc L := RatFunc.X with htX
  have htX' : tX′ = algebraMap L[X] (RatFunc L) (nextW T) := ratFuncOfDeriv_X (nextW T)
  set ts'' : ℕ → RatFunc L := Function.update T'.ts m tX with hts''
  have hlt : ∀ i, i < m → ts'' i = T'.ts i := fun i hi ↦ by
    rw [hts'', Function.update_of_ne (by omega)]
  have hevc : ∀ i, i ≤ m → ∀ q : LC Rk i,
      evL (sem0 Rk (constants (RatFunc L)) T'.x) ts'' i q = T'.ev i q := fun i hi q ↦
    evL_congr _ _ _ i (fun j hj ↦ hlt j (by omega)) q
  let T'' : MTower Rk ks (constants (RatFunc L)) (RatFunc L) :=
    { x := T'.x
      htrx := T'.htrx
      hC := T'.hC
      hx := T'.hx
      n := m + 1
      ts := ts''
      hts := fun i hi ↦ by
        rw [hts'', Function.update_of_ne (by omega)]
        exact T'.hts i (by omega)
      ht := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · have e : evL (sem0 Rk (constants (RatFunc L)) T'.x) ts'' i = T'.ev i :=
            funext (hevc i hi'.le)
          rw [hlt i hi', e]
          exact T'.ht i (by omega)
        · have hsm : ts'' m = tX := by rw [hts'', Function.update_self]
          have e : evL (sem0 Rk (constants (RatFunc L)) T'.x) ts'' m = T'.ev m :=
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
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, iA, T'', rfl, ?_⟩
  -- the levels below `m` are those of `T'`
  have hFeq : ∀ k, k ≤ m → T''.F k = T'.F k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := ih (by omega)
      have hk' : ts'' k = T'.ts k := hlt k (by omega)
      exact Curves.MT.adjoin_restrict_congr _ _ e _ _ hk'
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

/-- **The realization of height `0`**: `Rk(x)`, with constants `Rk`. -/
theorem MTower.exists_zero (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk]
    (ks : (m : ℕ) → KindC Rk m) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (_ : Algebra Rk Cc) (T : MTower Rk ks Cc L),
      T.n = 0 ∧ ∀ z : L, z ∈ T.F T.n := by
  classical
  letI : Differential Rk := ⟨0⟩
  have hQ : ∀ a : Rk, a′ = 0 := fun _ ↦ rfl
  letI : Differential (RatFunc Rk) := ratFuncOfDeriv (1 : Rk[X])
  have hDA : DifferentialAlgebra Rk (RatFunc Rk) :=
    differentialAlgebra_ratFuncOfDeriv (1 : Rk[X])
  have hCZ : CharZero (RatFunc Rk) :=
    charZero_of_injective_algebraMap (algebraMap Rk (RatFunc Rk)).injective
  set x : RatFunc Rk := RatFunc.X with hxdef
  have hx1 : x′ = 1 := by
    rw [hxdef, ratFuncOfDeriv_X, map_one]
  have htr : Transcendental Rk x :=
    transcendental_of_deriv_ne_zero hQ (by rw [hx1]; exact one_ne_zero)
  let T : MTower Rk ks Rk (RatFunc Rk) :=
    { x := x
      htrx := htr
      hC := hQ
      hx := hx1
      n := 0
      ts := fun _ ↦ 0
      hts := fun _ _ ↦ rfl
      ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hconst := fun z hz ↦ (ratFunc_constants hQ z).mp hz }
  refine ⟨Rk, RatFunc Rk, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hDA, inferInstance, hCZ, inferInstance, T, rfl, ?_⟩
  intro z
  change z ∈ Rk⟮x⟯
  have hxm : x ∈ Rk⟮x⟯ := mem_adjoin_simple_self Rk x
  have hpoly : ∀ p : Rk[X], algebraMap Rk[X] (RatFunc Rk) p ∈ Rk⟮x⟯ := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact (Rk⟮x⟯).algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact mul_mem ih hxm
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hpoly _) (hpoly _)

/-- **Realizations of every height exist**, generating their field. -/
theorem MTower.exists_line (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk]
    (ks : (m : ℕ) → KindC Rk m) (n : ℕ) :
    ∃ (Cc L : Type) (_ : Field Cc) (_ : Field L) (_ : Algebra Cc L)
      (_ : Differential Cc) (_ : Differential L) (_ : DifferentialAlgebra Cc L)
      (_ : CharZero Cc) (_ : CharZero L) (_ : Algebra Rk Cc) (T : MTower Rk ks Cc L),
      T.n = n ∧ ∀ z : L, z ∈ T.F T.n := by
  induction n with
  | zero => exact MTower.exists_zero Rk ks
  | succ n ih =>
    obtain ⟨Cc, L, _, _, _, _, _, _, _, _, _, T, hn, hgen⟩ := ih
    obtain ⟨Cc', L', i1, i2, i3, i4, i5, i6, i7, i8, i9, T', hn', hgen'⟩ := T.exists_succ hgen
    exact ⟨Cc', L', i1, i2, i3, i4, i5, i6, i7, i8, i9, T', by rw [hn', hn], hgen'⟩

end MTK
