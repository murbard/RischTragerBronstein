import RischTragerBronstein.Algebraic.NFInstances
import RischTragerBronstein.Computable.NestMRde0

/-!
# Rational relations among vectors over a computable constant field

For a constant field `R ⊋ ℚ` two different null spaces of an `R`-matrix are needed by the tower
algorithms:

* the `R`-null space (`CPoly.nullBasis`, complete over every extension by `nullBasis_complete`):
  the constant systems of the Risch equation and of limited integration;
* the **`ℚ`-null space**: the relations `∑ qⱼ vⱼ = 0` with `qⱼ ∈ ℚ`. This is what the certificate of
  an exponential level needs (`a′ ∉ ∑ ℚ gᵢ′`), and the recognition of rational and integer values.
  Using the `R`-null space there refuses `exp (√2 x)` beside `exp x` (see `Computable/ExpIndZ.lean`).

`HasQRel R`: columns over `ℚ` with the same rational relations as given columns over `R`
(`qcols`, `qcols_spec`). `qrel cols = nullBasis (qcols cols)` is then a `ℚ`-basis of the rational
relations:

* `qrel_sound`, `qrel_sound_ext`: every basis vector is a relation, in `R` and in every extension;
* `qrel_complete`, `qrel_complete_ext`: every relation with **rational** coefficients — tested in
  any extension field `S` of `R`, through any `ι : R →+* S` — is a `ℚ`-combination of the basis,
  coordinatewise;
* `qrel_coeff0`: if every basis vector has coordinate `0` at `0`, so has every rational relation
  (the shape of the exponential certificate).

Instances: `ℚ` (the columns themselves) and every number field `NFC.NF M` (coordinates in the power
basis `1, θ, …, θ^{d-1}`, the `d` coordinate blocks glued).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace CPoly

section Generic

variable {R S : Type*} [Field R] [DecidableEq R] [Field S] (ι : R →+* S)

/-- The coefficients of `lcombS`, for columns over any field. -/
lemma coeff_lcombSG (j : ℕ) :
    ∀ (β : List S) (ws : List (CPoly R)), (lcombS ι β ws).coeff j =
      (List.zipWith (fun b w ↦ b * ι (w.getD j 0)) β ws).sum
  | [], _ => by simp [lcombS]
  | _ :: _, [] => by simp [lcombS]
  | b :: β, w :: ws => by
    have ih := coeff_lcombSG j β ws
    simp only [lcombS] at ih
    simp only [lcombS, List.zipWith_cons_cons, List.sum_cons, coeff_add, coeff_C_mul, coeff_map,
      coeff_toPoly, ih]

lemma lcombS_id (c : List R) (vs : List (CPoly R)) : lcombS (RingHom.id R) c vs = lcomb c vs := by
  simp [lcombS, lcomb]

lemma lcomb_cons_cons (x : R) (a : List R) (v : CPoly R) (vs : List (CPoly R)) :
    lcomb (x :: a) (v :: vs) = C x * toPoly v + lcomb a vs := by
  simp [lcomb]

lemma lcomb_nil_left (vs : List (CPoly R)) : lcomb ([] : List R) vs = 0 := by simp [lcomb]

lemma lcomb_nil_right (a : List R) : lcomb a ([] : List (CPoly R)) = 0 := by simp [lcomb]

end Generic

/-- **Rational relations over a constant field**: `ℚ`-columns `qcols cols` with the same rational
relations as the `R`-columns `cols`. -/
class HasQRel (R : Type*) [Field R] [DecidableEq R] [CharZero R] where
  /-- the columns over `ℚ` -/
  qcols : List (CPoly R) → List (CPoly ℚ)
  length_qcols : ∀ cols, (qcols cols).length = cols.length
  qcols_spec : ∀ (cols : List (CPoly R)) (q : List ℚ),
    lcomb (q.map (algebraMap ℚ R)) cols = 0 ↔ lcomb q (qcols cols) = 0

section QRel

variable {R : Type*} [Field R] [DecidableEq R] [CharZero R] [HasQRel R]

/-- **A `ℚ`-basis of the rational relations** `∑ qⱼ vⱼ = 0` among columns over `R`. -/
def qrel (cols : List (CPoly R)) : List (CPoly ℚ) := nullBasis (HasQRel.qcols cols)

/-- **Soundness**: every basis vector is a relation. -/
theorem qrel_sound (cols : List (CPoly R)) (w : CPoly ℚ) (hw : w ∈ qrel cols) :
    lcomb (w.map (algebraMap ℚ R)) cols = 0 :=
  (HasQRel.qcols_spec cols w).mpr (nullBasis_sound _ w hw)

variable {S : Type*} [Field S] [CharZero S] (ι : R →+* S)

lemma map_algebraMap_rat (w : List ℚ) :
    (w.map (algebraMap ℚ R)).map ι = w.map (algebraMap ℚ S) := by
  rw [List.map_map]
  refine List.map_congr_left fun r _ ↦ ?_
  simp

/-- **Soundness in every extension** of the constants. -/
theorem qrel_sound_ext (cols : List (CPoly R)) (w : CPoly ℚ) (hw : w ∈ qrel cols) :
    lcombS ι (w.map (algebraMap ℚ S)) cols = 0 := by
  rw [← map_algebraMap_rat ι, lcombS_map_ns, qrel_sound cols w hw, Polynomial.map_zero]

/-- **Completeness**: a relation with rational coefficients is a rational combination of the
basis, coordinatewise. -/
theorem qrel_complete (cols : List (CPoly R)) (q : List ℚ) (hl : q.length = cols.length)
    (h0 : lcomb (q.map (algebraMap ℚ R)) cols = 0) :
    ∃ β : List ℚ, ∀ j, q.getD j 0 = ∑ k ∈ Finset.range (qrel cols).length,
      β.getD k 0 * ((qrel cols).getD k []).getD j 0 := by
  have h1 : lcombS (algebraMap ℚ ℚ) q (HasQRel.qcols cols) = 0 := by
    have := (HasQRel.qcols_spec cols q).mp h0
    rwa [← lcombS_id] at this
  obtain ⟨β, hβ⟩ := Tower.NestM.nullBasis_coeffs (Kc := ℚ) (HasQRel.qcols cols) q
    (by rw [HasQRel.length_qcols]; exact hl) h1
  exact ⟨β, fun j ↦ by simpa [qrel] using hβ j⟩

/-- **Completeness in every extension**: a relation with rational coefficients that holds in an
extension `S` of the constants (through any `ι : R →+* S`) is a rational combination of the
basis, coordinatewise. -/
theorem qrel_complete_ext (cols : List (CPoly R)) (q : List ℚ) (hl : q.length = cols.length)
    (h0 : lcombS ι (q.map (algebraMap ℚ S)) cols = 0) :
    ∃ β : List ℚ, ∀ j, q.getD j 0 = ∑ k ∈ Finset.range (qrel cols).length,
      β.getD k 0 * ((qrel cols).getD k []).getD j 0 := by
  refine qrel_complete cols q hl ?_
  rw [← map_algebraMap_rat ι, lcombS_map_ns] at h0
  exact (Polynomial.map_eq_zero ι).mp h0

/-- If every basis vector has coordinate `0` at `i`, so has every rational relation (the shape of
the certificate of an exponential level, `i = 0`). -/
theorem qrel_coeff_eq_zero (cols : List (CPoly R)) (i : ℕ)
    (hcert : ∀ u ∈ qrel cols, u.getD i 0 = 0) (q : List ℚ) (hl : q.length = cols.length)
    (h0 : lcombS ι (q.map (algebraMap ℚ S)) cols = 0) : q.getD i 0 = 0 := by
  obtain ⟨β, hβ⟩ := qrel_complete_ext ι cols q hl h0
  rw [hβ i]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hmem : (qrel cols).getD k [] ∈ qrel cols := by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hk)]
    exact List.getElem_mem _
  rw [hcert _ hmem, mul_zero]

end QRel

/-- Over `ℚ` the rational relations are the relations. -/
instance : HasQRel ℚ where
  qcols cols := cols
  length_qcols _ := rfl
  qcols_spec cols q := by simp

/-- Over `ℚ`, `qrel` is `nullBasis`. -/
lemma qrel_rat (cols : List (CPoly ℚ)) : qrel cols = nullBasis cols := rfl

end CPoly

namespace NFC

open CPoly

variable (M : CPoly ℚ) [hM : Fact (Irreducible (toPoly M))]

/-- An element whose coordinates in the power basis vanish is `0`. -/
lemma eq_zero_of_coordNF {x : NF M} (h : ∀ j < Kron.degC M, coordNF M j x = 0) : x = 0 := by
  apply toAR_injective M
  rw [toAR_zero]
  have h0 : toPoly x.1 = 0 := by
    ext j
    rw [coeff_zero]
    by_cases hj : j < Kron.degC M
    · rw [coeff_toPoly]
      exact h j hj
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have := natDegree_val_lt M x
      rw [degC_eq_f] at hj
      omega
  change AdjoinRoot.mk (toPoly M) (toPoly x.1) = 0
  rw [h0, map_zero]

/-- The coordinate blocks: block `j` holds the `j`-th coordinates of the columns. -/
def qblocks (cols : List (CPoly (NF M))) : List (List (CPoly ℚ)) :=
  (List.range (Kron.degC M)).map fun j ↦ cols.map (coordPoly M j)

/-- **The columns over `ℚ`** of columns over `ℚ(θ)`: the coordinate blocks, glued. -/
def qcolsNF (cols : List (CPoly (NF M))) : List (CPoly ℚ) :=
  Tower.NestP.glueU cols.length (Tower.NestP.maxLen (qblocks M cols)) (qblocks M cols)

lemma qblocks_ok (cols : List (CPoly (NF M))) :
    ∀ B ∈ qblocks M cols, B.length = cols.length ∧
      ∀ a ∈ B, a.length ≤ Tower.NestP.maxLen (qblocks M cols) := by
  intro B hB
  refine ⟨?_, Tower.NestP.le_maxLen _ B hB⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB
  exact List.length_map _

lemma length_qcolsNF (cols : List (CPoly (NF M))) : (qcolsNF M cols).length = cols.length :=
  Tower.NestP.length_glueU _ _ _ fun B hB ↦ (qblocks_ok M cols B hB).1

/-- The `j`-th coordinate of a rational combination of columns is the combination of the `j`-th
coordinate columns. -/
lemma coordNF_coeff_lcomb (j k : ℕ) : ∀ (q : List ℚ) (cols : List (CPoly (NF M))),
    coordNF M j ((lcomb (q.map (algebraMap ℚ (NF M))) cols).coeff k) =
      (lcomb q (cols.map (coordPoly M j))).coeff k
  | [], cols => by simp [lcomb_nil_left]
  | _ :: _, [] => by simp [lcomb_nil_right]
  | x :: q, v :: cols => by
    have ih := coordNF_coeff_lcomb j k q cols
    rw [List.map_cons, List.map_cons, lcomb_cons_cons, lcomb_cons_cons, coeff_add, coeff_add,
      map_add, ih, coeff_C_mul, coeff_C_mul, coeff_toPoly, coeff_toPoly, ← Algebra.smul_def,
      map_smul, smul_eq_mul]
    congr 2
    exact (getD_map_zero (fun c : NF M ↦ c.1.getD j 0) (map_zero (coordNF M j)) v k).symm

lemma qcolsNF_spec (cols : List (CPoly (NF M))) (q : List ℚ) :
    lcomb (q.map (algebraMap ℚ (NF M))) cols = 0 ↔ lcomb q (qcolsNF M cols) = 0 := by
  rw [← lcombS_id q, qcolsNF,
    Tower.NestP.lcombS_glueU (RingHom.id ℚ) _ _ q _ (qblocks_ok M cols)]
  constructor
  · intro h B hB
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB
    rw [lcombS_id]
    ext k
    rw [← coordNF_coeff_lcomb, h, coeff_zero, coeff_zero, map_zero]
  · intro h
    ext k
    rw [coeff_zero]
    refine eq_zero_of_coordNF M fun j hj ↦ ?_
    have hB := h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    rw [lcombS_id] at hB
    rw [coordNF_coeff_lcomb, hB, coeff_zero]

/-- **Rational relations over a number field**, through the coordinates in the power basis. -/
instance : HasQRel (NF M) where
  qcols := qcolsNF M
  length_qcols := length_qcolsNF M
  qcols_spec := qcolsNF_spec M

end NFC
