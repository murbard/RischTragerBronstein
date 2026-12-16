import RischTragerBronstein.Mixed.NestRDefs
import RischTragerBronstein.Computable.MixNTower

/-!
**(a135) Copy of `Computable/NestPTower.lean` for the tower with reduced codes `Tower.NestR.opsQ`
(every operation followed by `redF`: the same values, small codes); the proofs unchanged.**

# Towers of primitives with nested data inside one differential field

`NestTower Kc E ηs`: `x ∈ E` with `x′ = 1` and `t₀, t₁, … ∈ E` with `tₘ′ = ηₘ`, where
`ηₘ = evN m (ηs m)` is the value of a code of level `m` at `x, t₀, …, t_{m-1}` (so it may involve
the previous generators: `log (log x)`, `li x`, …). `Kc ⊇` all constants of `E`.

The levels `F m`, their derivations and the models of the codes (`MP`) are as for `PrimTower`;
the models agree with the evaluation `evN` (`sem_MP`), which does not depend on the models.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower.NestR

open Tower.NestP

open Tower.PrimN

variable (Kc : Type*) {E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
variable [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc]

/-- The value of a code of level `m` at `x, t₀, …, t_{m-1}`. -/
noncomputable def evN (x : E) (ts : ℕ → E) : (m : ℕ) → Code (m + 1) → E
  | 0, q => evx Kc x q
  | m + 1, q => (q.1.foldr (fun a acc ↦ evN x ts m a + ts m * acc) 0) /
      (q.2.foldr (fun a acc ↦ evN x ts m a + ts m * acc) 0)

/-- The value of a polynomial over level `m` at `tₘ`. -/
noncomputable def evP (x : E) (ts : ℕ → E) (m : ℕ) (p : GPoly (Code (m + 1))) : E :=
  p.foldr (fun a acc ↦ evN Kc x ts m a + ts m * acc) 0

lemma evN_succ (x : E) (ts : ℕ → E) (m : ℕ) (q : Code (m + 2)) :
    evN Kc x ts (m + 1) q = evP Kc x ts m q.1 / evP Kc x ts m q.2 := rfl

variable (E) in
/-- **A tower of primitives with nested data** inside `E`. -/
structure NestTower (ηs : (m : ℕ) → Code (m + 1)) where
  x : E
  ts : ℕ → E
  hC : ∀ c : Kc, c′ = 0
  hx : x′ = 1
  ht : ∀ m, (ts m)′ = evN Kc x ts m (ηs m)
  hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)

lemma oneC_succQ (ηs : (m : ℕ) → Code (m + 1)) : ∀ m : ℕ, oneC (m + 1) = (opsQ ηs m).one
  | 0 => rfl
  | m + 1 => by
    change ([oneC (m + 1)], [oneC (m + 1)]) = ([(opsQ ηs m).one], [(opsQ ηs m).one])
    rw [oneC_succQ ηs m]

namespace NestTower

variable {Kc} {ηs : (m : ℕ) → Code (m + 1)} (T : NestTower Kc E ηs)

/-- The levels `F m = Kc(x, t₀, …, t_{m-1})`. -/
def F (T : NestTower Kc E ηs) : ℕ → IntermediateField Kc E
  | 0 => Kc⟮T.x⟯
  | m + 1 => (IntermediateField.adjoin (F T m) {T.ts m}).restrictScalars Kc

lemma mem_F_succ {m : ℕ} {z : E} :
    z ∈ T.F (m + 1) ↔ z ∈ IntermediateField.adjoin (T.F m) {T.ts m} := Iff.rfl

lemma le_succ (m : ℕ) : T.F m ≤ T.F (m + 1) := fun z hz ↦
  (IntermediateField.adjoin (T.F m) {T.ts m}).algebraMap_mem (⟨z, hz⟩ : T.F m)

lemma F_mono {m k : ℕ} (h : m ≤ k) : T.F m ≤ T.F k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T.le_succ _)

lemma ts_mem (m : ℕ) : T.ts m ∈ T.F (m + 1) :=
  (T.mem_F_succ).mpr (mem_adjoin_simple_self (T.F m) (T.ts m))

lemma aeval_mem_F0 (P : Kc[X]) : aeval T.x P ∈ T.F 0 := by
  let _ := algebraAdjoinSimple (F := Kc) T.x
  rw [← algebraMap_adjoinSimple T.x P]
  exact (algebraMap Kc[X] Kc⟮T.x⟯ P).2

lemma evP_mem (m : ℕ) (hm : ∀ q, evN Kc T.x T.ts m q ∈ T.F m) (p : GPoly (Code (m + 1))) :
    evP Kc T.x T.ts m p ∈ T.F (m + 1) := by
  induction p with
  | nil => exact zero_mem _
  | cons a p ih =>
    exact add_mem (T.le_succ m (hm a)) (mul_mem (T.ts_mem m) ih)

lemma evN_mem : ∀ (m : ℕ) (q : Code (m + 1)), evN Kc T.x T.ts m q ∈ T.F m
  | 0, q => div_mem (T.aeval_mem_F0 _) (T.aeval_mem_F0 _)
  | m + 1, q => div_mem (T.evP_mem m (evN_mem m) _) (T.evP_mem m (evN_mem m) _)

/-- The value of a code of level `m`, in `F m`. -/
noncomputable def valN (m : ℕ) (q : Code (m + 1)) : T.F m := ⟨evN Kc T.x T.ts m q, T.evN_mem m q⟩

/-- The derivation of `F m [tₘ]`: `X′ = ηₘ`. -/
noncomputable def wPoly (m : ℕ) : (T.F m)[X] := C (T.valN m (ηs m))

lemma deriv_ts_aeval (m : ℕ) : (T.ts m)′ = aeval (T.ts m) (T.wPoly m) := by
  rw [T.ht m, wPoly, aeval_C]
  rfl

/-- Every level is closed under the derivation. -/
theorem derivClosed : ∀ m, DerivClosed (T.F m)
  | 0 => derivClosed_adjoin_simple T.x 1 (by rw [T.hx, map_one])
  | m + 1 => by
    letI := differentialOfDerivClosed (derivClosed m)
    letI := differentialAlgebra_of_derivClosed (derivClosed m)
    exact derivClosed_adjoin_simple (F := T.F m) (T.ts m) (T.wPoly m) (T.deriv_ts_aeval m)

noncomputable instance instDifferentialF (m : ℕ) : Differential (T.F m) :=
  differentialOfDerivClosed (T.derivClosed m)

instance instDifferentialAlgebraF (m : ℕ) : DifferentialAlgebra (T.F m) E :=
  differentialAlgebra_of_derivClosed (T.derivClosed m)

lemma coe_deriv {m : ℕ} (z : T.F m) : ((z′ : T.F m) : E) = (z : E)′ := rfl

instance instCharZeroF (m : ℕ) : CharZero (T.F m) :=
  charZero_of_injective_algebraMap (algebraMap Kc (T.F m)).injective

lemma transcendental_x : Transcendental Kc T.x :=
  transcendental_of_deriv_ne_zero T.hC (by rw [T.hx]; exact one_ne_zero)

noncomputable instance instAlgebraF0 : Algebra Kc[X] (T.F 0) := algebraAdjoinSimple (F := Kc) T.x

instance instIsFractionRingF0 : IsFractionRing Kc[X] (T.F 0) :=
  isFractionRing_adjoin_simple T.x T.transcendental_x

/-- `Kc[X] → F 0`, `X ↦ x`. -/
noncomputable def phi0 : Kc[X] →+* T.F 0 := algebraMap Kc[X] (T.F 0)

lemma coe_phi0 (P : Kc[X]) : ((T.phi0 P : T.F 0) : E) = aeval T.x P :=
  algebraMap_adjoinSimple T.x P

lemma phi0_injective : Function.Injective T.phi0 := IsFractionRing.injective Kc[X] (T.F 0)

/-- `F m[X] → F (m + 1)`, `X ↦ tₘ`. -/
noncomputable def phi (m : ℕ) : (T.F m)[X] →+* T.F (m + 1) :=
  eval₂RingHom (IntermediateField.inclusion (T.le_succ m)).toRingHom ⟨T.ts m, T.ts_mem m⟩

lemma coe_phi (m : ℕ) (P : (T.F m)[X]) : ((T.phi m P : T.F (m + 1)) : E) = aeval (T.ts m) P := by
  rw [phi, coe_eval₂RingHom, aeval_def]
  change (T.F (m + 1)).val.toRingHom _ = _
  rw [hom_eval₂]
  rfl

lemma phi_injective {m : ℕ} (htr : Transcendental (T.F m) (T.ts m)) :
    Function.Injective (T.phi m) := fun P Q h ↦ by
  have h' := congrArg (fun z : T.F (m + 1) ↦ (z : E)) h
  simp only [coe_phi] at h'
  exact transcendental_iff_injective.mp htr h'

lemma deriv_phi0 (P : Kc[X]) : (T.phi0 P)′ = T.phi0 (implicitDeriv 1 P) := by
  apply Subtype.ext
  rw [coe_deriv, coe_phi0, coe_phi0]
  exact deriv_aeval_eq_implicitDeriv T.x 1 (by rw [T.hx, map_one]) P

lemma deriv_phi (m : ℕ) (P : (T.F m)[X]) :
    (T.phi m P)′ = T.phi m (implicitDeriv (T.wPoly m) P) := by
  apply Subtype.ext
  rw [coe_deriv, coe_phi, coe_phi]
  exact deriv_aeval_eq_implicitDeriv (T.ts m) (T.wPoly m) (T.deriv_ts_aeval m) P

/-! ### The models -/

/-- The model of `ℚ(x)` in `F 0 = Kc(x)`. -/
noncomputable def model0 : CField (Code 1) (T.F 0) (opsQ ηs 0) :=
  ((CField.ofHom (algebraMap ℚ Kc) T.hC).monomialVia [1] T.phi0
    (fun p hp ↦ T.phi0_injective (hp.trans (map_zero _).symm))
    (fun P ↦ by
      rw [T.deriv_phi0]
      congr 2
      rw [toPoly_ofHom']
      simp [CPoly.toPoly])).normalizeBy CPoly.normCoeff fun q ↦ by
    change T.phi0 _ / T.phi0 _ = T.phi0 _ / T.phi0 _
    simp only [toPoly_ofHom']
    exact CPoly.normCoeff_spec (T.phi0.comp (mapRingHom (algebraMap ℚ Kc)))
      (T.phi0_injective.comp (Polynomial.map_injective _ (algebraMap ℚ Kc).injective)) q

lemma sem_model0 (q : Code 1) : ((T.model0.sem q : T.F 0) : E) = evN Kc T.x T.ts 0 q := by
  change ((T.phi0 _ / T.phi0 _ : T.F 0) : E) = _
  rw [IntermediateField.coe_div, coe_phi0, coe_phi0, toPoly_ofHom', toPoly_ofHom']
  rfl

/-- Transcendence of the generators below level `m`. -/
abbrev Tr (m : ℕ) : Prop := ∀ i < m, Transcendental (T.F i) (T.ts i)

lemma aeval_toPoly {m : ℕ} (M : CField (Code (m + 1)) (T.F m) (opsQ ηs m))
    (hM : ∀ q, ((M.sem q : T.F m) : E) = evN Kc T.x T.ts m q) (p : GPoly (Code (m + 1))) :
    aeval (T.ts m) (GPoly.toPoly M p) = evP Kc T.x T.ts m p := by
  induction p with
  | nil => simp [evP]
  | cons a p ih =>
    rw [GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X, ih]
    simp only [evP, List.foldr_cons]
    rw [← hM a]
    rfl

/-- **`redF` keeps the value** of a fraction under an injective evaluation. -/
lemma redF_sem {α : Type} {K L : Type*} [Field K] [Differential K] [Field L] {O : COps α}
    (M : CField α K O) (φ : K[X] →+* L) (hφ : Function.Injective φ) (q : GPoly α × GPoly α) :
    φ (GPoly.toPoly M (redF O q).1) / φ (GPoly.toPoly M (redF O q).2) =
      φ (GPoly.toPoly M q.1) / φ (GPoly.toPoly M q.2) := by
  unfold redF
  by_cases h0 : GPoly.isZero O q.2 = true
  · rw [if_pos h0]
  rw [if_neg h0]
  have hq2 : GPoly.toPoly M q.2 ≠ 0 := fun hz ↦ by
    rw [(GPoly.isZero_iff M _).mpr hz] at h0; exact h0 rfl
  by_cases h1 : (GPoly.trim O q.2).length = 1
  · simp only [h1, ite_true]
    obtain ⟨c, hc⟩ : ∃ c, GPoly.trim O q.2 = [c] := by
      match GPoly.trim O q.2, h1 with
      | [c], _ => exact ⟨c, rfl⟩
    have hdc : (GPoly.trim O q.2).getD 0 O.one = c := by rw [hc]; rfl
    have hC : GPoly.toPoly M q.2 = Polynomial.C (M.sem c) := by
      rw [← GPoly.toPoly_trim M q.2, hc]; simp
    have hc0 : M.sem c ≠ 0 := fun h ↦ hq2 (by rw [hC, h, map_zero])
    rw [hdc, GPoly.toPoly_trim, GPoly.toPoly_smul, M.sem_inv]
    have h1' : GPoly.toPoly M [O.one] = 1 := by simp [M.sem_one]
    rw [h1', map_one, div_one, hC, map_mul]
    have hφc : φ (Polynomial.C (M.sem c)) ≠ 0 := fun h ↦
      hc0 (Polynomial.C_injective (hφ (h.trans (by rw [map_zero, map_zero]))))
    have hinv : φ (Polynomial.C (M.sem c)⁻¹) * φ (Polynomial.C (M.sem c)) = 1 := by
      rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    rw [eq_div_iff hφc, mul_comm (φ (Polynomial.C (M.sem c)⁻¹)), mul_assoc, hinv, mul_one]
  · simp only [h1, ite_false]
    obtain ⟨h1, h2⟩ := GPoly.redFrac_spec M q hq2
    have hA : φ (GPoly.toPoly M q.2) ≠ 0 := fun h ↦ hq2 (hφ (h.trans (map_zero φ).symm))
    have hB : φ (GPoly.toPoly M (GPoly.redFrac O q).2) ≠ 0 := fun h ↦
      h2 (hφ (h.trans (map_zero φ).symm))
    rw [div_eq_div_iff hB hA, ← map_mul, ← map_mul, h1]

/-- The models, agreeing with the evaluation. -/
noncomputable def MPs : (m : ℕ) → T.Tr m →
    {M : CField (Code (m + 1)) (T.F m) (opsQ ηs m) //
      ∀ q, ((M.sem q : T.F m) : E) = evN Kc T.x T.ts m q}
  | 0, _ => ⟨T.model0, T.sem_model0⟩
  | m + 1, h =>
    let M := (MPs m fun i hi ↦ h i (by omega)).1
    have hM := (MPs m fun i hi ↦ h i (by omega)).2
    have hw : GPoly.toPoly M [ηs m] = T.wPoly m := by
      rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, wPoly]
      congr 1
      exact Subtype.ext (hM _)
    ⟨(M.monomialVia [ηs m] (T.phi m)
      (fun p hp ↦ T.phi_injective (h m (by omega)) (hp.trans (map_zero _).symm))
      (fun P ↦ by rw [hw]; exact T.deriv_phi m P)).normalizeBy (redF (opsQ ηs m))
        (fun q ↦ redF_sem M (T.phi m) (T.phi_injective (h m (by omega))) q), fun q ↦ by
        change ((T.phi m (GPoly.toPoly M q.1) / T.phi m (GPoly.toPoly M q.2) :
          T.F (m + 1)) : E) = _
        rw [IntermediateField.coe_div, coe_phi, coe_phi, T.aeval_toPoly M hM, T.aeval_toPoly M hM]
        rfl⟩

/-- **The model of `Kₘ = F m`.** -/
noncomputable def MP (m : ℕ) (h : T.Tr m) : CField (Code (m + 1)) (T.F m) (opsQ ηs m) :=
  (T.MPs m h).1

lemma sem_MP (m : ℕ) (h : T.Tr m) (q : Code (m + 1)) :
    (((T.MP m h).sem q : T.F m) : E) = evN Kc T.x T.ts m q := (T.MPs m h).2 q

lemma sem_MP_F (m : ℕ) (h : T.Tr m) (q : Code (m + 1)) : (T.MP m h).sem q = T.valN m q :=
  Subtype.ext (T.sem_MP m h q)

lemma sem_MP_succ (m : ℕ) (h : T.Tr (m + 1)) (q : Code (m + 2)) :
    (T.MP (m + 1) h).sem q =
      T.phi m (GPoly.toPoly (T.MP m fun i hi ↦ h i (by omega)) q.1) /
        T.phi m (GPoly.toPoly (T.MP m fun i hi ↦ h i (by omega)) q.2) := rfl

lemma toPoly_wK (m : ℕ) (h : T.Tr m) : GPoly.toPoly (T.MP m h) [ηs m] = T.wPoly m := by
  rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, wPoly, T.sem_MP_F]

end NestTower

end Tower.NestR
