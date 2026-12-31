import RischTragerBronstein.Mixed.MTSpecs

/-!
# Mixed towers over a curve: the converse of the tower certificate (a274, package Q1)

The certificate `certC` of a mixed tower fails at level `m` exactly when the generator of that
level depends on the generators below it. This file reads the dependence off the data that the
certificate computes, and proves both directions.

* `genC m`: the generators `gᵢ` of the structure theorem below level `m` as codes of level `m`
  (`tᵢ` at a logarithmic level, the exponent `aᵢ` at an exponential level; `gensDC` holds their
  derivatives); `unitGC lv m`: the units `uᵢ` with `uᵢ′ / uᵢ = gᵢ′` (the argument `vᵢ` of the
  logarithm, the exponential `tᵢ`).
* `relQC m v`: rational `qᵢ` with `v = ∑ qᵢ gᵢ′`, from the first vector of `mrel` with a non-zero
  first coordinate. `relQC_sound`; `relQC_complete` (any relation with CONSTANT coefficients makes
  `relQC` answer); `relQC_none_iff` (it is the test of `certC`).
* `expRelC m a`: `d ≥ 1`, integers `nᵢ` and a code `κ` with `d a = ∑ nᵢ gᵢ + κ`, `κ′ = 0`
  (`expRelC_sound`); `expRelC_radical`: every `θ` with `θ′ = a′ θ` has `θᵈ = c ∏ uᵢ^{nᵢ}` with `c`
  constant; `certLevel_exp_iff`: the certificate of an exponential level holds iff
  `expRelC = none`; `expRel_iff`: iff `a′` is not a constant combination of the `gᵢ′`.
* `logRelC lv m η`: a code `z` with `z′ = η`, from the first row of `paramLimC` with a non-zero
  parameter (`logRelC_sound`, `logRelC_complete`, `certLevel_prim_iff`).

Statements about a realization `T` use only the levels below `m` (`T.Tr m`, or the certificate
below `m`): the level `m` itself is the one that fails.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- The generator `tₘ` as a code of level `m + 1`. -/
def tGenC (m : ℕ) : LC (m + 1) :=
  (([(MO Fc ks m).zero, (MO Fc ks m).one] : GPoly (LC m)), ([(MO Fc ks m).one] : GPoly (LC m)))

/-- The generators of the structure theorem below level `m` (`tᵢ` for a logarithm, the exponent
`aᵢ` for an exponential), as codes of level `m`. -/
def genC : (m : ℕ) → List (LC m)
  | 0 => []
  | m + 1 => (genC m).map (liftEC Fc ks m) ++ [match ks m with
      | .exp a => liftEC Fc ks m a
      | .prim _ => tGenC Fc ks m]

/-- The units below level `m` (`vᵢ` for the logarithm `tᵢ = log vᵢ`, `tᵢ` for an exponential),
as codes of level `m`: `uᵢ′ / uᵢ = gᵢ′`. -/
def unitGC : (m : ℕ) → List (LC m)
  | 0 => []
  | m + 1 => (unitGC m).map (liftEC Fc ks m) ++ [match ks m with
      | .exp _ => tGenC Fc ks m
      | .prim _ => liftEC Fc ks m (lv m)]

/-- **The relation read off the constant system**: rational `qᵢ` with `v = ∑ qᵢ gᵢ′`, from the
first basis vector of the relations among `v :: gensDC m` with a non-zero first coordinate. -/
def relQC (m : ℕ) (v : LC m) : Option (List ℚ) :=
  ((mrel Fc ks m (v :: gensDC Fc ks m)).find? (fun u ↦ u.getD 0 0 ≠ 0)).map fun u ↦
    (List.range m).map fun i ↦ -(u.getD (i + 1) 0) / u.getD 0 0

/-- A common denominator. -/
def denLC (qs : List ℚ) : ℕ := qs.foldr (fun q acc ↦ Nat.lcm q.den acc) 1

/-- A relation of an exponent: `d a = ∑ nsᵢ gᵢ + κ`. -/
structure ExpRelC (m : ℕ) where
  d : ℕ
  ns : List ℤ
  κ : LC m

/-- **The relation of a dependent exponent** `a` at level `m`: `d a = ∑ nᵢ gᵢ + κ` with integers
`nᵢ` and `κ′ = 0`; `none` iff `a′` is not a constant combination of the `gᵢ′`. -/
def expRelC (m : ℕ) (a : LC m) : Option (ExpRelC m) :=
  let O := MO Fc ks m
  (relQC Fc ks m (O.deriv a)).map fun qs ↦
    let d := denLC qs
    ⟨d, qs.map fun (q : ℚ) ↦ (q * (d : ℚ)).num,
      O.add (O.mul (mcst Fc ks m (d : ℚ)) a)
        (O.neg (lcombCode O (mcst Fc ks m) (qs.map fun (q : ℚ) ↦ q * (d : ℚ)) (genC Fc ks m)))⟩

/-- **The antiderivative of a dependent logarithm**: a code `z` with `z′ = η`, from the first
row of limited integration with a non-zero parameter; `none` iff `η` has no antiderivative in
`Kₘ`. -/
def logRelC (m : ℕ) (η : LC m) : Option (LC m) :=
  ((paramLimC Fc ks lv m [η]).find? (fun r ↦ r.1.getD 0 0 ≠ 0)).map fun r ↦
    (MO Fc ks m).mul (mcst Fc ks m (r.1.getD 0 0)⁻¹) r.2

/-! ### The tests are those of the certificate -/

lemma relQC_none_iff (m : ℕ) (v : LC m) : relQC Fc ks m v = none ↔
    (mrel Fc ks m (v :: gensDC Fc ks m)).all (fun u ↦ u.getD 0 0 == 0) = true := by
  unfold relQC
  rw [Option.map_eq_none_iff, List.find?_eq_none, List.all_eq_true]
  exact forall₂_congr fun u _ ↦ by simp

lemma expRelC_none_iff (m : ℕ) (a : LC m) : expRelC Fc ks m a = none ↔
    (mrel Fc ks m ((MO Fc ks m).deriv a :: gensDC Fc ks m)).all
      (fun u ↦ u.getD 0 0 == 0) = true := by
  unfold expRelC
  simp only [Option.map_eq_none_iff]
  exact relQC_none_iff Fc ks m _

lemma logRelC_none_iff (m : ℕ) (η : LC m) : logRelC Fc ks lv m η = none ↔
    (paramLimC Fc ks lv m [η]).all (fun r ↦ r.1.getD 0 0 == 0) = true := by
  unfold logRelC
  rw [Option.map_eq_none_iff, List.find?_eq_none, List.all_eq_true]
  exact forall₂_congr fun u _ ↦ by simp

/-- **The certificate of an exponential level holds iff the exponent has no relation.** -/
theorem certLevel_exp_iff {m : ℕ} {a : LC m} (hk : ks m = .exp a) :
    certLevel Fc ks lv m = true ↔ expRelC Fc ks m a = none := by
  rw [expRelC_none_iff]
  simp only [certLevel, hk]

/-- **The certificate of a logarithmic level** `tₘ′ = η = v′/v` (the two checks of the data
aside) **holds iff `η` has no antiderivative code.** -/
theorem certLevel_prim_iff {m : ℕ} {η : LC m} (hk : ks m = .prim η)
    (hv : (MO Fc ks m).isZero (lv m) = false)
    (hη : (MO Fc ks m).isZero ((MO Fc ks m).add η ((MO Fc ks m).neg
      ((MO Fc ks m).mul ((MO Fc ks m).deriv (lv m)) ((MO Fc ks m).inv (lv m))))) = true) :
    certLevel Fc ks lv m = true ↔ logRelC Fc ks lv m η = none := by
  rw [logRelC_none_iff]
  simp only [certLevel, hk, hv, hη, Bool.not_false, Bool.and_self, Bool.true_and]

lemma denLC_pos (qs : List ℚ) : 0 < denLC qs := by
  induction qs with
  | nil => exact Nat.one_pos
  | cons q qs ih => exact Nat.lcm_pos q.den_pos ih

lemma den_dvd_denLC (qs : List ℚ) : ∀ q ∈ qs, q.den ∣ denLC qs := by
  induction qs with
  | nil => intro q hq; cases hq
  | cons p qs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.dvd_lcm_left _ _
    · exact (ih q hq).trans (Nat.dvd_lcm_right _ _)

/-- A rational times a multiple of its denominator is its own numerator. -/
lemma num_mul_den_dvdC (q : ℚ) (d : ℕ) (h : q.den ∣ d) : (((q * d).num : ℤ) : ℚ) = q * d := by
  obtain ⟨k, rfl⟩ := h
  have hq : q * ((q.den * k : ℕ) : ℚ) = ((q.num * k : ℤ) : ℚ) := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [hq, Rat.num_intCast]

universe u

variable {Fc ks} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma ev_oneC (m : ℕ) (h : T.Tr m) : T.ev m (MO Fc ks m).one = 1 := by
  rw [← T.sem_MP m h, (T.MP m h).sem_one]; rfl

lemma ev_zeroC (m : ℕ) (h : T.Tr m) : T.ev m (MO Fc ks m).zero = 0 := by
  rw [← T.sem_MP m h, (T.MP m h).sem_zero]; rfl

lemma ev_tGenC (m : ℕ) (h : T.Tr m) : T.ev (m + 1) (tGenC Fc ks m) = T.ts m := by
  change T.evP m [(MO Fc ks m).zero, (MO Fc ks m).one] / T.evP m [(MO Fc ks m).one] = _
  simp only [evP, evPL, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  change (T.ev m (MO Fc ks m).zero + T.ts m * T.ev m (MO Fc ks m).one) /
    T.ev m (MO Fc ks m).one = T.ts m
  rw [T.ev_oneC m h, T.ev_zeroC m h, zero_add, mul_one, div_one]

/-- The unit of level `i`: the argument of the logarithm, or the exponential. -/
noncomputable def unitX (lv : (m : ℕ) → LC m) (i : ℕ) : L :=
  match ks i with
  | .prim _ => T.ev i (lv i)
  | .exp _ => T.ts i

/-- The codes `genC` have the values `genX`. -/
lemma genC_spec : ∀ (m : ℕ) (h : T.Tr m), (genC Fc ks m).length = m ∧ ∀ i < m,
    T.ev m ((genC Fc ks m).getD i (MO Fc ks m).zero) = T.genX i
  | 0, _ => ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | m + 1, h => by
    have hm : T.Tr m := fun i hi ↦ h i (by omega)
    obtain ⟨hl, hv⟩ := genC_spec m hm
    have he : genC Fc ks (m + 1) = (genC Fc ks m).map (liftEC Fc ks m) ++ [match ks m with
      | .exp a => liftEC Fc ks m a
      | .prim _ => tGenC Fc ks m] := rfl
    refine ⟨by rw [he, List.length_append, List.length_map, hl]; rfl, fun i hi ↦ ?_⟩
    rw [he]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [List.length_map, hl]; exact hi),
        NestTower.getD_map' _ _ (MO Fc ks m).zero _ (by rw [hl]; exact hi), T.evN_liftX m hm]
      exact hv i hi
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hl]), List.length_map, hl,
        Nat.sub_self, List.getD_cons_zero]
      unfold genX
      rcases hk : ks i with η | a
      · exact T.ev_tGenC i hm
      · exact T.evN_liftX i hm a

/-- The codes `unitGC` have the values `unitX`. -/
lemma unitGC_spec (lv : (m : ℕ) → LC m) : ∀ (m : ℕ) (h : T.Tr m),
    (unitGC Fc ks lv m).length = m ∧ ∀ i < m,
      T.ev m ((unitGC Fc ks lv m).getD i (MO Fc ks m).zero) = T.unitX lv i
  | 0, _ => ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | m + 1, h => by
    have hm : T.Tr m := fun i hi ↦ h i (by omega)
    obtain ⟨hl, hv⟩ := unitGC_spec lv m hm
    have he : unitGC Fc ks lv (m + 1) = (unitGC Fc ks lv m).map (liftEC Fc ks m) ++ [match ks m with
      | .exp _ => tGenC Fc ks m
      | .prim _ => liftEC Fc ks m (lv m)] := rfl
    refine ⟨by rw [he, List.length_append, List.length_map, hl]; rfl, fun i hi ↦ ?_⟩
    rw [he]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [List.length_map, hl]; exact hi),
        NestTower.getD_map' _ _ (MO Fc ks m).zero _ (by rw [hl]; exact hi), T.evN_liftX m hm]
      exact hv i hi
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hl]), List.length_map, hl,
        Nat.sub_self, List.getD_cons_zero]
      unfold unitX
      rcases hk : ks i with η | a
      · exact T.evN_liftX i hm (lv i)
      · exact T.ev_tGenC i hm

lemma algebraMap_rat_L (q : ℚ) : algebraMap Cc L (algebraMap ℚ Cc q) = (q : L) := by
  rw [eq_ratCast (algebraMap ℚ Cc), map_ratCast]

/-! ### The relation: soundness and completeness -/

/-- **Soundness of `relQC`**: `v = ∑ qᵢ gᵢ′`. -/
theorem relQC_sound (m : ℕ) (h : T.Tr m) (v : LC m) (qs : List ℚ)
    (hq : relQC Fc ks m v = some qs) :
    qs.length = m ∧
      T.ev m v = ∑ i ∈ Finset.range m, ((qs.getD i 0 : ℚ) : L) * (T.genX i)′ := by
  unfold relQC at hq
  obtain ⟨u, hfind, rfl⟩ := Option.map_eq_some_iff.mp hq
  have huU := List.mem_of_find?_eq_some hfind
  have hu0 : u.getD 0 0 ≠ 0 := by simpa using List.find?_some hfind
  refine ⟨by simp, ?_⟩
  set vs : List (LC m) := v :: gensDC Fc ks m with hvs
  obtain ⟨hl, hv⟩ := T.gensD_spec m h
  have hlen : vs.length = m + 1 := by simp [hvs, hl]
  have hs := T.mrel_sound m h vs u huU
  have hsE : ∑ j ∈ Finset.range vs.length, algebraMap Cc L (algebraMap ℚ Cc (u.getD j 0)) *
      (((T.MP m h).sem (vs.getD j (MO Fc ks m).zero) : T.F m) : L) = 0 := by
    rw [← T.rel_val m h vs, hs, ZeroMemClass.coe_zero]
  rw [hlen, Finset.sum_range_succ'] at hsE
  have e : ∀ j ∈ Finset.range m, algebraMap Cc L (algebraMap ℚ Cc (u.getD (j + 1) 0)) *
      (((T.MP m h).sem (vs.getD (j + 1) (MO Fc ks m).zero) : T.F m) : L) =
      ((u.getD (j + 1) 0 : ℚ) : L) * (T.genX j)′ := fun j hj ↦ by
    rw [hvs, List.getD_cons_succ, hv j (Finset.mem_range.mp hj), algebraMap_rat_L]
  have e0 : (((T.MP m h).sem (vs.getD 0 (MO Fc ks m).zero) : T.F m) : L) = T.ev m v := by
    rw [hvs, List.getD_cons_zero, T.sem_MP]
  rw [Finset.sum_congr rfl e, e0, algebraMap_rat_L] at hsE
  have hu0L : ((u.getD 0 0 : ℚ) : L) ≠ 0 := by exact_mod_cast hu0
  have hsum : ∑ i ∈ Finset.range m,
      ((((List.range m).map fun i ↦ -(u.getD (i + 1) 0) / u.getD 0 0).getD i 0 : ℚ) : L) *
        (T.genX i)′ =
      -((u.getD 0 0 : ℚ) : L)⁻¹ *
        ∑ i ∈ Finset.range m, ((u.getD (i + 1) 0 : ℚ) : L) * (T.genX i)′ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [NestTower.getD_range_map _ _ (Finset.mem_range.mp hi)]
    push_cast
    ring
  rw [hsum]
  field_simp
  linear_combination hsE

/-- **Completeness of `relQC`**: if `v` is a combination of the `gᵢ′` with CONSTANT coefficients
(not only rational ones), `relQC` answers. -/
theorem relQC_complete (m : ℕ) (h : T.Tr m) (v : LC m) (c : ℕ → Cc)
    (hrel : T.ev m v = ∑ i ∈ Finset.range m, algebraMap Cc L (c i) * (T.genX i)′) :
    (relQC Fc ks m v).isSome = true := by
  set vs : List (LC m) := v :: gensDC Fc ks m with hvs
  obtain ⟨hl, hv⟩ := T.gensD_spec m h
  have hlen : vs.length = m + 1 := by simp [hvs, hl]
  set f : ℕ → Cc := fun j ↦ if j = 0 then 1 else -c (j - 1) with hf
  obtain ⟨u, hu, hu0⟩ := T.exists_coeff0_ne m h vs ((List.range vs.length).map f) (by simp)
    (Subtype.ext (by
      rw [T.rel_val m h vs f, ZeroMemClass.coe_zero, hlen, Finset.sum_range_succ']
      have e : ∀ j ∈ Finset.range m, algebraMap Cc L (f (j + 1)) *
          (((T.MP m h).sem (vs.getD (j + 1) (MO Fc ks m).zero) : T.F m) : L) =
          -(algebraMap Cc L (c j) * (T.genX j)′) := fun j hj ↦ by
        rw [hvs, List.getD_cons_succ, hv j (Finset.mem_range.mp hj)]
        simp [hf]
      rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
      have e0 : (((T.MP m h).sem (vs.getD 0 (MO Fc ks m).zero) : T.F m) : L) = T.ev m v := by
        rw [hvs, List.getD_cons_zero, T.sem_MP]
      rw [e0]
      simp only [hf, if_pos rfl, map_one, one_mul]
      rw [hrel]
      ring))
    (by rw [NestTower.getD_range_map _ _ (by rw [hlen]; omega)]; simp [hf])
  unfold relQC
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨u, hu, by simpa using hu0⟩

/-- **`relQC` answers exactly when the relation exists** (levels below `m` transcendental). -/
theorem relQC_isSome_iff (m : ℕ) (h : T.Tr m) (v : LC m) :
    (relQC Fc ks m v).isSome = true ↔ ∃ c : ℕ → Cc,
      T.ev m v = ∑ i ∈ Finset.range m, algebraMap Cc L (c i) * (T.genX i)′ := by
  constructor
  · intro hs
    obtain ⟨qs, hqs⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨fun i ↦ algebraMap ℚ Cc (qs.getD i 0), ?_⟩
    rw [(T.relQC_sound m h v qs hqs).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = algebraMap Cc L (algebraMap ℚ Cc (qs.getD i 0)) * _
    rw [algebraMap_rat_L]
  · rintro ⟨c, hc⟩
    exact T.relQC_complete m h v c hc

/-! ### The relation of a dependent exponent -/

lemma ev_deriv (m : ℕ) (h : T.Tr m) (a : LC m) :
    T.ev m ((MO Fc ks m).deriv a) = (T.ev m a)′ := by
  rw [← T.sem_MP m h, (T.MP m h).sem_deriv, coe_deriv, T.sem_MP]

include T in
lemma deriv_ratCast_mul (q : ℚ) (g : L) : ((q : L) * g)′ = (q : L) * g′ := by
  rw [Derivation.leibniz, T.deriv_ratCast_E, smul_zero, add_zero, smul_eq_mul]

include T in
lemma deriv_intCast_mul (n : ℤ) (g : L) : ((n : L) * g)′ = (n : L) * g′ := by
  have := T.deriv_ratCast_mul (n : ℚ) g
  simpa using this

include T in
lemma deriv_natCast_mul (n : ℕ) (g : L) : ((n : L) * g)′ = (n : L) * g′ := by
  have := T.deriv_ratCast_mul (n : ℚ) g
  simpa using this

set_option maxHeartbeats 800000 in
/-- **Soundness of `expRelC`**: `d a = ∑ nᵢ gᵢ + κ` with `d ≥ 1` and `κ′ = 0`. -/
theorem expRelC_sound (m : ℕ) (h : T.Tr m) (a : LC m) (R : ExpRelC m)
    (hR : expRelC Fc ks m a = some R) :
    0 < R.d ∧ R.ns.length = m ∧
      (R.d : L) * T.ev m a =
        ∑ i ∈ Finset.range m, ((R.ns.getD i 0 : ℤ) : L) * T.genX i + T.ev m R.κ ∧
      (T.ev m R.κ)′ = 0 := by
  unfold expRelC at hR
  obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp hR
  obtain ⟨hlq, hrel⟩ := T.relQC_sound m h _ qs hqs
  obtain ⟨hlg, hg⟩ := T.genC_spec m h
  rw [T.ev_deriv m h] at hrel
  have hF : (T.MP m h).sem ((MO Fc ks m).add ((MO Fc ks m).mul (mcst Fc ks m (denLC qs : ℚ)) a)
      ((MO Fc ks m).neg (lcombCode (MO Fc ks m) (mcst Fc ks m)
        (qs.map fun (q : ℚ) ↦ q * (denLC qs : ℚ)) (genC Fc ks m)))) =
      ((denLC qs : ℚ) : T.F m) * (T.MP m h).sem a -
        ∑ i ∈ Finset.range m, ((qs.getD i 0 * (denLC qs : ℚ) : ℚ) : T.F m) *
          (T.MP m h).sem ((genC Fc ks m).getD i (MO Fc ks m).zero) := by
    rw [(T.MP m h).sem_add, (T.MP m h).sem_neg, (T.MP m h).sem_mul, T.sem_mcst m h,
      sem_lcombCode (T.MP m h) (mcst Fc ks m) (T.sem_mcst m h),
      NestTower.zipWith_sum_range _ 0 (MO Fc ks m).zero _ _ (by rw [List.length_map, hlq, hlg]),
      List.length_map, hlq, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [NestTower.getD_map' _ _ 0 _ (by rw [hlq]; exact Finset.mem_range.mp hi)]
  have hκ : T.ev m ((MO Fc ks m).add ((MO Fc ks m).mul (mcst Fc ks m (denLC qs : ℚ)) a)
      ((MO Fc ks m).neg (lcombCode (MO Fc ks m) (mcst Fc ks m)
        (qs.map fun (q : ℚ) ↦ q * (denLC qs : ℚ)) (genC Fc ks m)))) =
      ((denLC qs : ℚ) : L) * T.ev m a -
        ∑ i ∈ Finset.range m, ((qs.getD i 0 * (denLC qs : ℚ) : ℚ) : L) * T.genX i := by
    rw [← T.sem_MP m h, hF, AddSubgroupClass.coe_sub, IntermediateField.coe_mul,
      AddSubmonoidClass.coe_finsetSum, T.sem_MP, T.coe_ratCast]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [IntermediateField.coe_mul, T.sem_MP, hg i (Finset.mem_range.mp hi), T.coe_ratCast]
  have hns : ∀ i ∈ Finset.range m,
      ((((qs.map fun (q : ℚ) ↦ (q * (denLC qs : ℚ)).num).getD i 0 : ℤ)) : L) * T.genX i =
        ((qs.getD i 0 * (denLC qs : ℚ) : ℚ) : L) * T.genX i := fun i hi ↦ by
    have hi' : i < qs.length := by rw [hlq]; exact Finset.mem_range.mp hi
    have e := congrArg (fun r : ℚ ↦ (r : L))
      (num_mul_den_dvdC (qs.getD i 0) (denLC qs) (den_dvd_denLC qs _ (getD_memC qs 0 hi')))
    simp only [Rat.cast_intCast] at e
    rw [NestTower.getD_map' _ _ 0 _ hi', e]
  refine ⟨denLC_pos qs, by rw [List.length_map, hlq], ?_, ?_⟩
  · rw [Finset.sum_congr rfl hns, hκ]
    push_cast
    ring
  · rw [hκ, map_sub, T.deriv_ratCast_mul, map_sum, hrel, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [T.deriv_ratCast_mul]
    push_cast
    ring

/-- `(xⁿ)′/xⁿ = n x′/x` for an integer `n`. -/
lemma logDeriv_zpowC {x : L} (hx : x ≠ 0) (n : ℤ) : logDeriv (x ^ n) = (n : L) * logDeriv x := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, logDeriv_pow, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, ← one_div, logDeriv_div _ _ one_ne_zero (pow_ne_zero k hx),
      logDeriv_one, logDeriv_pow, Int.cast_neg, Int.cast_natCast]
    ring

/-- **The units**: below a certified level, `uᵢ ≠ 0` and `uᵢ′ / uᵢ = gᵢ′`. -/
theorem unitX_logDeriv (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (i : ℕ)
    (hi : i < m) : T.unitX lv i ≠ 0 ∧ logDeriv (T.unitX lv i) = (T.genX i)′ := by
  have hci : certLevel Fc ks lv i = true := by
    rw [certX_eq] at hc
    exact List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have hTrm := (T.mspecs hmon hdeg lv m hm hc).hyp.tr
  have hTr : T.Tr i := fun j hj ↦ hTrm j (by omega)
  have hin : i < T.n := by omega
  rcases hk : ks i with η | a
  · obtain ⟨hv, hη⟩ := T.certLevel_prim hk hTr hci
    have hu : T.unitX lv i = T.ev i (lv i) := by simp only [unitX, hk]
    have hg : T.genX i = T.ts i := by simp only [genX, hk]
    have hd : (T.ts i)′ = T.ev i η := by rw [T.ht i hin, hk]; rfl
    rw [hu, hg, hd]
    refine ⟨fun h0 ↦ hv (Subtype.ext (by rw [T.sem_MP]; exact h0)), ?_⟩
    rw [← T.sem_MP i hTr η, hη, T.coe_logDeriv_FX, T.sem_MP]
  · have hu : T.unitX lv i = T.ts i := by simp only [unitX, hk]
    have hg : T.genX i = T.ev i a := by simp only [genX, hk]
    have hd : (T.ts i)′ = (T.ev i a)′ * T.ts i := by rw [T.ht i hin, hk]; rfl
    have h0 := T.hts0 i hin a hk
    rw [hu, hg]
    refine ⟨h0, ?_⟩
    unfold logDeriv
    rw [hd]
    field_simp

/-- **A dependent exponential is a radical over the tower**: if `expRelC` answers `(d, n, κ)`,
every `θ ≠ 0` with `θ′ = a′ θ` (an exponential of `a`, in the field `L` of the realization)
satisfies `θᵈ = c ∏ uᵢ^{nᵢ}` with `c′ = 0`. -/
theorem expRelC_radical (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (a : LC m)
    (R : ExpRelC m) (hR : expRelC Fc ks m a = some R) (θ : L) (hθ : θ′ = (T.ev m a)′ * θ)
    (hθ0 : θ ≠ 0) :
    (θ ^ R.d / ∏ i ∈ Finset.range m, T.unitX lv i ^ (R.ns.getD i 0))′ = 0 := by
  have hTr := (T.mspecs hmon hdeg lv m hm hc).hyp.tr
  obtain ⟨-, -, heq, hκ⟩ := T.expRelC_sound m hTr a R hR
  have hU := T.unitX_logDeriv hmon hdeg lv m hm hc
  have hP : ∏ i ∈ Finset.range m, T.unitX lv i ^ (R.ns.getD i 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (hU i (Finset.mem_range.mp hi)).1
  rw [← logDeriv_eq_zero, logDeriv_div _ _ (pow_ne_zero _ hθ0) hP, logDeriv_pow,
    logDeriv_prod _ _ _ fun i hi ↦ zpow_ne_zero _ (hU i (Finset.mem_range.mp hi)).1]
  have hlθ : logDeriv θ = (T.ev m a)′ := by
    unfold logDeriv
    rw [hθ]
    field_simp
  have hsum : ∑ i ∈ Finset.range m, logDeriv (T.unitX lv i ^ (R.ns.getD i 0)) =
      ∑ i ∈ Finset.range m, ((R.ns.getD i 0 : ℤ) : L) * (T.genX i)′ :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [logDeriv_zpowC (hU i (Finset.mem_range.mp hi)).1, (hU i (Finset.mem_range.mp hi)).2]
  rw [hlθ, hsum]
  have hd := congrArg (fun z : L ↦ z′) heq
  simp only [map_add, map_sum, T.deriv_natCast_mul, T.deriv_intCast_mul, hκ, add_zero] at hd
  rw [hd, sub_self]

/-- **An exponential level is certified iff its exponent has no relation** with constant
coefficients to the generators below (the levels below being transcendental). -/
theorem expRel_iff (lv : (m : ℕ) → LC m) (m : ℕ) (h : T.Tr m) {a : LC m} (hk : ks m = .exp a) :
    certLevel Fc ks lv m = false ↔ ∃ c : ℕ → Cc,
      (T.ev m a)′ = ∑ i ∈ Finset.range m, algebraMap Cc L (c i) * (T.genX i)′ := by
  rw [← T.ev_deriv m h, ← T.relQC_isSome_iff m h, ← Bool.not_eq_true, certLevel_exp_iff Fc ks lv hk]
  unfold expRelC
  rw [Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none, not_not]

/-! ### The antiderivative of a dependent logarithm -/

/-- **Soundness of `logRelC`**: `z′ = η`. -/
theorem logRelC_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (η z : LC m)
    (hz : logRelC Fc ks lv m η = some z) : (T.ev m z)′ = T.ev m η := by
  have hS := T.mspecs hmon hdeg lv m hm hc
  unfold logRelC at hz
  obtain ⟨r, hfind, rfl⟩ := Option.map_eq_some_iff.mp hz
  have hr := List.mem_of_find?_eq_some hfind
  have hr0 : r.1.getD 0 0 ≠ 0 := by simpa using List.find?_some hfind
  have hs := hS.lim.sound [η] r hr
  have hsQ : sQ (T.MP m hS.hyp.tr) r.1 [η] =
      ((r.1.getD 0 0 : ℚ) : T.F m) * (T.MP m hS.hyp.tr).sem η := by simp [sQ]
  rw [hsQ] at hs
  have hF : ((T.MP m hS.hyp.tr).sem ((MO Fc ks m).mul (mcst Fc ks m (r.1.getD 0 0)⁻¹) r.2))′ =
      (T.MP m hS.hyp.tr).sem η := by
    rw [(T.MP m hS.hyp.tr).sem_mul, T.sem_mcst m hS.hyp.tr, Derivation.leibniz, T.deriv_ratCast,
      smul_zero, add_zero, smul_eq_mul, hs, ← mul_assoc]
    have h0 : ((r.1.getD 0 0 : ℚ) : T.F m) ≠ 0 := by exact_mod_cast hr0
    push_cast
    rw [inv_mul_cancel₀ h0, one_mul]
  have := congrArg (fun y : T.F m ↦ (y : L)) hF
  simpa only [T.coe_deriv, T.sem_MP] using this

/-- **Completeness of `logRelC`**: if `η` has an antiderivative in `Kₘ`, `logRelC` answers. -/
theorem logRelC_complete (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (η : LC m)
    (y : T.F m) (hy : y′ = T.val m η) : (logRelC Fc ks lv m η).isSome = true := by
  classical
  have hS := T.mspecs hmon hdeg lv m hm hc
  unfold logRelC
  rw [Option.isSome_map, List.find?_isSome]
  by_contra hall
  push Not at hall
  have hl0 : ∀ r ∈ paramLimC Fc ks lv m [η], r.1.getD 0 0 = 0 := fun r hr ↦ by
    simpa using hall r hr
  obtain ⟨β, hβ, -⟩ := hS.lim.complete [η] [1] (fun k hk ↦ by
    rcases k with _ | k
    · simp at hk
    · rfl) y (by
      rw [hy]
      simp [sC, T.sem_MP_F])
  have h0 := hβ 0
  rw [Finset.sum_eq_zero fun k hk ↦ ?_] at h0
  · simp at h0
  · rw [hl0 _ (getD_memC _ _ (Finset.mem_range.mp hk)), map_zero, mul_zero]

/-- **`logRelC` answers exactly when `η` has an antiderivative in `Kₘ`** (certified below). -/
theorem logRelC_isSome_iff (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (lv : (m : ℕ) → LC m) (m : ℕ) (hm : m ≤ T.n) (hc : certC Fc ks lv m = true) (η : LC m) :
    (logRelC Fc ks lv m η).isSome = true ↔ ∃ y : T.F m, y′ = T.val m η := by
  constructor
  · intro hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨T.val m z, Subtype.ext ?_⟩
    rw [T.coe_deriv]
    exact T.logRelC_sound hmon hdeg lv m hm hc η z hz
  · rintro ⟨y, hy⟩
    exact T.logRelC_complete hmon hdeg lv m hm hc η y hy

end MTower

end Curves.MT
