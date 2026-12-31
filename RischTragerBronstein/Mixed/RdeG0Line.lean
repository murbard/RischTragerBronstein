import RischTragerBronstein.Mixed.RdeG0
import RischTragerBronstein.Mixed.MTRde0

/-!
# The parametric Risch equation over `C(x)`, arbitrary coefficient: realizations, and the line

* `CPoly.prdeG_sound_x`, `CPoly.prdeG_complete_x`: the solver `CPoly.prdeG` (data in a computable
  field `R`) in a differential field `E ⊇ Kc(x)`, `x′ = 1`, `x` transcendental over a field of
  constants `Kc ⊇ R`: the values are `P(x)/Q(x)`, the solutions are sought in `Kc⟮x⟯`.
* `Curves.prde0G c0 f ws`: the same on the codes of the line `y = −c₀(x)` (curve `[c0, [1]]`, the
  base of the mixed towers of `Mixed/MT*.lean`): `f` is **any** code; `prde0G_sound`,
  `prde0G_complete`.
* `Curves.MT.MTower.prde0G_spec`: the interface `RdeSpecK` at level `0` of a mixed tower over the
  line, for an arbitrary code `f` (compare `prde0C_spec`, which needs `f = h′ + ∑ cⱼ wⱼ′/wⱼ`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace CPoly

section Adjoin

variable {R Kc E : Type*} [Field R] [DecidableEq R] [CharZero R] [HasRatRoots R] [HasNatTest R]
variable [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The value `P(x)/Q(x)` of a fraction (`0` for a zero denominator). -/
noncomputable def evAt (ι : R →+* Kc) (x : E) (q : CPoly R × CPoly R) : E :=
  aeval x ((toPoly q.1).map ι) / aeval x ((toPoly q.2).map ι)

/-- **Soundness of `prdeG` in a realization.** -/
theorem prdeG_sound_x (ι : R →+* Kc) (hC : ∀ c : Kc, c′ = 0) (x : E) (htr : Transcendental Kc x)
    (hx : x′ = 1) (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) :
    ∀ r ∈ prdeG f ws, (evAt ι x r.2)′ + evAt ι x f * evAt ι x r.2 =
      ∑ j ∈ Finset.range ws.length,
        algebraMap Kc E (ι (r.1.getD j 0)) * evAt ι x (ws.getD j ([], [1])) := by
  intro r hr
  have hw : x′ = aeval x (1 : Kc[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := Kc) x
  let _ : Differential Kc[X] := polynomialOfDeriv (1 : Kc[X])
  let _ : Differential Kc⟮x⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have hFR : IsFractionRing Kc[X] Kc⟮x⟯ := isFractionRing_adjoin_simple x htr
  have hDA : DifferentialAlgebra Kc[X] Kc⟮x⟯ := differentialAlgebra_adjoin_simple x 1 hw
  have hD : ∀ P : Kc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hev : ∀ q : CPoly R × CPoly R, ((ev Kc⟮x⟯ ι q : Kc⟮x⟯) : E) = evAt ι x q := fun q ↦ by
    rw [ev, IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
    rfl
  have h := congrArg (fun z : Kc⟮x⟯ ↦ (z : E)) (prdeG_sound (K := Kc⟮x⟯) ι hD f ws r hr)
  rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv_of_derivClosed, hev, hev,
    AddSubmonoidClass.coe_finsetSum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IntermediateField.coe_mul, hev, algebraMap_adjoinSimple, aeval_C]

/-- **Completeness of `prdeG` in a realization**: every solution `z ∈ Kc⟮x⟯` with parameters in
`Kc` is a `Kc`-combination of the returned pairs. -/
theorem prdeG_complete_x (ι : R →+* Kc) (hC : ∀ c : Kc, c′ = 0) (x : E) (htr : Transcendental Kc x)
    (hx : x′ = 1) (f : CPoly R × CPoly R) (ws : List (CPoly R × CPoly R)) (c : List Kc) (z : E)
    (hz : z ∈ Kc⟮x⟯)
    (hE : z′ + evAt ι x f * z = ∑ j ∈ Finset.range ws.length,
      algebraMap Kc E (c.getD j 0) * evAt ι x (ws.getD j ([], [1]))) :
    ∃ β : List Kc,
      (∀ j, j < ws.length → c.getD j 0 = ∑ k ∈ Finset.range (prdeG f ws).length,
        β.getD k 0 * ι (((prdeG f ws).getD k ([], ([], [1]))).1.getD j 0)) ∧
      z = ∑ k ∈ Finset.range (prdeG f ws).length,
        algebraMap Kc E (β.getD k 0) * evAt ι x ((prdeG f ws).getD k ([], ([], [1]))).2 := by
  have hw : x′ = aeval x (1 : Kc[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := Kc) x
  let _ : Differential Kc[X] := polynomialOfDeriv (1 : Kc[X])
  let _ : Differential Kc⟮x⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have hFR : IsFractionRing Kc[X] Kc⟮x⟯ := isFractionRing_adjoin_simple x htr
  have hDA : DifferentialAlgebra Kc[X] Kc⟮x⟯ := differentialAlgebra_adjoin_simple x 1 hw
  have hD : ∀ P : Kc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hev : ∀ q : CPoly R × CPoly R, ((ev Kc⟮x⟯ ι q : Kc⟮x⟯) : E) = evAt ι x q := fun q ↦ by
    rw [ev, IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
    rfl
  set z' : Kc⟮x⟯ := ⟨z, hz⟩ with hz'
  have h' : z'′ + ev Kc⟮x⟯ ι f * z' = ∑ j ∈ Finset.range ws.length,
      algebraMap Kc[X] Kc⟮x⟯ (C (c.getD j 0)) * ev Kc⟮x⟯ ι (ws.getD j ([], [1])) := by
    apply Subtype.ext
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv_of_derivClosed, hev,
      AddSubmonoidClass.coe_finsetSum]
    change z′ + evAt ι x f * z = _
    rw [hE]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IntermediateField.coe_mul, hev, algebraMap_adjoinSimple, aeval_C]
  obtain ⟨β, h1, h2⟩ := prdeG_complete (K := Kc⟮x⟯) ι hD f ws c z' h'
  refine ⟨β, h1, ?_⟩
  have h3 := congrArg (fun z : Kc⟮x⟯ ↦ (z : E)) h2
  rw [AddSubmonoidClass.coe_finsetSum] at h3
  change z = _ at h3
  rw [h3]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [IntermediateField.coe_mul, hev, algebraMap_adjoinSimple, aeval_C]

end Adjoin

end CPoly

namespace Curves

open CPoly Sup

section Alg

/-- A code of the line `y = −c₀(x)` as a fraction in `x`. -/
def lineFrac (c0 : CPoly ℚ) (a : GPoly (GFrac ℚ)) : CPoly ℚ × CPoly ℚ :=
  (cvRed [c0, [1]] a).getD 0 ([], [1])

/-- **The parametric Risch equation on the line** `y = −c₀(x)`, for an arbitrary coefficient `f`:
a basis of the pairs `(β, z)` with `z′ + f z = ∑ βⱼ wⱼ`, the homogeneous solutions included. -/
def prde0G (c0 : CPoly ℚ) (f : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    List (List ℚ × GPoly (GFrac ℚ)) :=
  (CPoly.prdeG (lineFrac c0 f) (ws.map (lineFrac c0))).map fun r ↦ (r.1, [r.2])

lemma prde0G_length (c0 : CPoly ℚ) (f : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    ∀ r ∈ prde0G c0 f ws, r.1.length = ws.length := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr'
  simp [prdeOut]

end Alg

section Proofs

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
variable (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1) (c0 : CPoly ℚ)
  (hSF : S.F = (toB [c0, [1]]).map (mapRingHom (algebraMap ℚ Kc)))

include hSF in
omit [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero E] in
lemma line_F : S.F = X + C ((toPoly c0).map (algebraMap ℚ Kc)) := by
  rw [hSF]
  simp [toPoly_cons, add_comm]

include hSF in
omit [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero E] in
lemma line_natDegree : S.F.natDegree = 1 := by
  rw [line_F S c0 hSF, natDegree_X_add_C]

include hSF in
omit [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero E] in
/-- On the line, `y ∈ Kc⟮x⟯`. -/
lemma line_y_mem : S.y ∈ Kc⟮S.x⟯ := by
  have h := S.root
  rw [line_F S c0 hSF] at h
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  have : S.y = -aeval S.x ((toPoly c0).map (algebraMap ℚ Kc)) := by linear_combination h
  rw [this]
  exact neg_mem (aeval_x_mem S _)

include hSF in
omit [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero E] in
/-- On the line, the function field is `Kc⟮x⟯`. -/
lemma line_mem (z : E) (hz : z ∈ Kc⟮S.x⟯⟮S.y⟯) : z ∈ Kc⟮S.x⟯ := by
  have hy : S.y ∈ (⊥ : IntermediateField Kc⟮S.x⟯ E) :=
    IntermediateField.mem_bot.mpr ⟨⟨S.y, line_y_mem S c0 hSF⟩, rfl⟩
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr hy] at hz
  obtain ⟨w, rfl⟩ := IntermediateField.mem_bot.mp hz
  exact w.2

/-- The value of a code of the line. -/
lemma sem_lineFrac (a : GPoly (GFrac ℚ)) :
    (cM hC S hx [c0, [1]] hSF).sem a = evAt (algebraMap ℚ Kc) S.x (lineFrac c0 a) := by
  have hl := length_cvRed hC S hx [c0, [1]] hSF a
  rw [line_natDegree S c0 hSF] at hl
  rw [← sem_cvRed, sem_cM, evAt]
  unfold lineFrac
  generalize cvRed [c0, [1]] a = l at hl ⊢
  match l, hl with
  | [], _ => simp
  | [q], _ =>
    rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval_C, List.getD_cons_zero]
    exact sem_xModel (algebraMap ℚ Kc) hC S hx q
  | _ :: _ :: _, h => simp at h

/-- The value of a fraction as a code. -/
lemma sem_fracCode (q : CPoly ℚ × CPoly ℚ) :
    (cM hC S hx [c0, [1]] hSF).sem [q] = evAt (algebraMap ℚ Kc) S.x q := by
  rw [sem_cM, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, eval_C]
  exact sem_xModel (algebraMap ℚ Kc) hC S hx q

lemma getD_map_lineFrac (ws : List (GPoly (GFrac ℚ))) (j : ℕ) (hj : j < ws.length) :
    (ws.map (lineFrac c0)).getD j ([], [1]) = lineFrac c0 (ws.getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    ← List.getD_eq_getElem _ [] hj]

lemma getD_prde0G (f : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) (k : ℕ)
    (hk : k < (prde0G c0 f ws).length) :
    (prde0G c0 f ws).getD k ([], []) =
      (((CPoly.prdeG (lineFrac c0 f) (ws.map (lineFrac c0))).getD k ([], ([], [1]))).1,
        [((CPoly.prdeG (lineFrac c0 f) (ws.map (lineFrac c0))).getD k ([], ([], [1]))).2]) := by
  have hk' : k < (CPoly.prdeG (lineFrac c0 f) (ws.map (lineFrac c0))).length := by
    simpa [prde0G] using hk
  rw [prde0G, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
    ← List.getD_eq_getElem _ ([], ([], [1])) hk']

/-- **Soundness on the line.** -/
theorem prde0G_sound (f : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    ∀ r ∈ prde0G c0 f ws,
      ((cM hC S hx [c0, [1]] hSF).sem r.2)′ +
          (cM hC S hx [c0, [1]] hSF).sem f * (cM hC S hx [c0, [1]] hSF).sem r.2 =
        ∑ j ∈ Finset.range ws.length, ((r.1.getD j 0 : ℚ) : E) *
          (cM hC S hx [c0, [1]] hSF).sem (ws.getD j []) := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  have h := prdeG_sound_x (algebraMap ℚ Kc) hC S.x S.htr hx (lineFrac c0 f)
    (ws.map (lineFrac c0)) r' hr'
  rw [List.length_map] at h
  simp only
  rw [sem_fracCode, sem_lineFrac, h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [getD_map_lineFrac c0 ws j (Finset.mem_range.mp hj), sem_lineFrac]
  simp

include hC hx in
/-- **Completeness on the line**: every solution in the function field `Kc(x, y) = Kc(x)`, with
parameters in any field of constants `Kc`, is a `Kc`-combination of the returned pairs. -/
theorem prde0G_complete (f : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) (c : List Kc) (z : E)
    (hzK : z ∈ Kc⟮S.x⟯⟮S.y⟯)
    (hE : z′ + (cM hC S hx [c0, [1]] hSF).sem f * z =
      ∑ j ∈ Finset.range ws.length, algebraMap Kc E (c.getD j 0) *
        (cM hC S hx [c0, [1]] hSF).sem (ws.getD j [])) :
    ∃ β : List Kc,
      (∀ j < ws.length, c.getD j 0 = ∑ l ∈ Finset.range (prde0G c0 f ws).length,
        β.getD l 0 * algebraMap ℚ Kc (((prde0G c0 f ws).getD l ([], [])).1.getD j 0)) ∧
      z = ∑ l ∈ Finset.range (prde0G c0 f ws).length,
        algebraMap Kc E (β.getD l 0) *
          (cM hC S hx [c0, [1]] hSF).sem ((prde0G c0 f ws).getD l ([], [])).2 := by
  have hz := line_mem S c0 hSF z hzK
  have hE' : z′ + evAt (algebraMap ℚ Kc) S.x (lineFrac c0 f) * z =
      ∑ j ∈ Finset.range (ws.map (lineFrac c0)).length, algebraMap Kc E (c.getD j 0) *
        evAt (algebraMap ℚ Kc) S.x ((ws.map (lineFrac c0)).getD j ([], [1])) := by
    rw [← sem_lineFrac hC S hx c0 hSF, hE, List.length_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [getD_map_lineFrac c0 ws j (Finset.mem_range.mp hj), sem_lineFrac]
  obtain ⟨β, h1, h2⟩ := prdeG_complete_x (algebraMap ℚ Kc) hC S.x S.htr hx (lineFrac c0 f)
    (ws.map (lineFrac c0)) c z hz hE'
  have hlen : (prde0G c0 f ws).length =
      (CPoly.prdeG (lineFrac c0 f) (ws.map (lineFrac c0))).length := by simp [prde0G]
  refine ⟨β, fun j hj ↦ ?_, ?_⟩
  · rw [h1 j (by simpa using hj), hlen]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [getD_prde0G c0 f ws k (by rw [hlen]; exact Finset.mem_range.mp hk)]
  · rw [h2, hlen]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [getD_prde0G c0 f ws k (by rw [hlen]; exact Finset.mem_range.mp hk), sem_fracCode]

end Proofs

end Curves

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

namespace MTower

variable {c0 : CPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]
variable (T : MTower [c0, [1]] ks Cc L)

/-- **The parametric Risch equation at the base of a mixed tower over the line, for an arbitrary
coefficient**: `prde0G c0 f` satisfies `RdeSpecK` for **every** code `f` of level `0` — sound, and
every solution in the base field `Cc(x)`, with parameters in the constant field `Cc` of the
realization (any field of characteristic `0`; the data are rational), is a `Cc`-combination of the
returned basis, the homogeneous solutions included. -/
theorem prde0G_spec (h : T.Tr 0) (f : LC 0) :
    RdeSpecK (algebraMap Cc (T.F 0)) (T.MP 0 h) ((T.MP 0 h).sem f) (Curves.prde0G c0 f) := by
  set M := cM T.hC T.S T.hx [c0, [1]] T.hSF with hM
  refine ⟨fun W r hr ↦ ?_, fun W c hc z hz ↦ ?_⟩
  · have hs := prde0G_sound T.hC T.S T.hx c0 T.hSF f W r hr
    apply Subtype.ext
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv, T.sem_MP, T.sem_MP, sQ,
      AddSubmonoidClass.coe_finsetSum]
    refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [IntermediateField.coe_mul, T.sem_MP, coe_ratCast]
    rfl
  · have hzE : (z : L)′ + M.sem f * (z : L) =
        ∑ j ∈ Finset.range W.length, algebraMap Cc L (c.getD j 0) * M.sem (W.getD j []) := by
      have hf : (((T.MP 0 h).sem f : T.F 0) : L) = M.sem f := T.sem_MP 0 h f
      rw [← hf, ← coe_deriv, ← IntermediateField.coe_mul, ← IntermediateField.coe_add, hz, sC,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [IntermediateField.coe_mul, T.sem_MP]
      rfl
    obtain ⟨β, hβ1, hβ2⟩ := prde0G_complete T.hC T.S T.hx c0 T.hSF f W c (z : L) z.2 hzE
    refine ⟨β, fun i ↦ ?_, ?_⟩
    · by_cases hi : i < W.length
      · rw [hβ1 i hi]
        rfl
      · rw [hc i (by omega)]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hz0 := getD_fst_ge (α := LC 0) (Curves.prde0G c0 f W) (MO [c0, [1]] ks 0).zero
          W.length (prde0G_length c0 f W) k i (by omega)
        rw [hz0, map_zero, mul_zero]
    · apply Subtype.ext
      rw [hβ2, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [IntermediateField.coe_mul]
      rfl

end MTower

end Curves.MT
