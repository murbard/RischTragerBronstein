import RischTragerBronstein.Mixed.MTKCert
import RischTragerBronstein.Mixed.RdeG0Line

/-!
# Mixed towers over a computable constant field: the base level

At level `0` (the field `Cc(x)`), for codes with constants in `Rk` (hand-written by a283; it replaces
`Mixed/MTRde0.lean`, whose base is a curve over `ℚ`):

* `prde0G_spec`: `CPoly.prdeG f` (a275) meets `RdeSpecK` for **every** coefficient code `f`;
* `prde0C_spec`: hence `prdeC … 0 fr` is correct for every `fr` (no hypothesis on the logarithmic
  part: unlike the curve solver, the solver of the line takes any coefficient, so `const_rat` and
  `logsQ` have no analogue here);
* `paramLim0C_spec`: parametric limited integration at level `0` is the same solver with `f = 0`.
-/

open Polynomial Differential IntermediateField

attribute [local instance low] MTK.coeAlgLow

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MTK

open CPoly Sup Curves Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

/-- The coefficient vectors of an output list all have length `n`: past `n` they vanish. -/
lemma getD_fst_ge {Rk : Type} [Field Rk] {α : Type*} (out : List (List Rk × α)) (d : α) (n : ℕ)
    (hl : ∀ r ∈ out, r.1.length = n) (k i : ℕ) (hi : n ≤ i) :
    (out.getD k ([], d)).1.getD i 0 = 0 := by
  by_cases hk : k < out.length
  · rw [List.getD_eq_getElem _ _ hk]
    rw [List.getD_eq_default _ _ (by rw [hl _ (List.getElem_mem hk)]; exact hi)]
  · rw [List.getD_eq_default out _ (not_lt.mp hk)]
    simp

lemma prdeG_length {Rk : Type} [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk]
    [HasNatTest Rk] (f : CPoly Rk × CPoly Rk) (ws : List (CPoly Rk × CPoly Rk)) :
    ∀ r ∈ CPoly.prdeG f ws, r.1.length = ws.length := by
  intro r hr
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
  simp [CPoly.prdeOut]

namespace MTower

variable {Rk : Type} [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk]
  [HasNatTest Rk] {ks : (m : ℕ) → KindC Rk m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L] [Algebra Rk Cc]
variable (T : MTower Rk ks Cc L)

/-- **The parametric Risch equation at the base `Cc(x)`, for an arbitrary coefficient**:
`CPoly.prdeG f` meets `RdeSpecK` for every code `f` of level `0`. -/
theorem prde0G_spec (h : T.Tr 0) (f : LC Rk 0) :
    RdeSpecK (algebraMap Cc (T.F 0)) (T.MP 0 h) ((T.MP 0 h).sem f)
      (CPoly.prdeG (f : GFrac Rk)) := by
  refine ⟨fun W r hr ↦ ?_, fun W c hc z hz ↦ ?_⟩
  · have hs := CPoly.prdeG_sound_x (algebraMap Rk Cc) T.hC T.x T.htrx T.hx (f : GFrac Rk) W r hr
    apply Subtype.ext
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv, T.sem_MP, T.sem_MP, sQ,
      AddSubmonoidClass.coe_finsetSum]
    refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [IntermediateField.coe_mul, T.sem_MP, coe_ratCast]
    rfl
  · have hzE : (z : L)′ + CPoly.evAt (algebraMap Rk Cc) T.x (f : GFrac Rk) * (z : L) =
        ∑ j ∈ Finset.range W.length, algebraMap Cc L (c.getD j 0) *
          CPoly.evAt (algebraMap Rk Cc) T.x (W.getD j ([], [1])) := by
      have hf : (((T.MP 0 h).sem f : T.F 0) : L) =
          CPoly.evAt (algebraMap Rk Cc) T.x (f : GFrac Rk) := T.sem_MP 0 h f
      rw [← hf, ← coe_deriv, ← IntermediateField.coe_mul, ← IntermediateField.coe_add, hz, sC,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [IntermediateField.coe_mul, T.sem_MP]
      rfl
    obtain ⟨β, hβ1, hβ2⟩ := CPoly.prdeG_complete_x (algebraMap Rk Cc) T.hC T.x T.htrx T.hx
      (f : GFrac Rk) W c (z : L) z.2 hzE
    refine ⟨β, fun i ↦ ?_, ?_⟩
    · by_cases hi : i < W.length
      · rw [hβ1 i hi]
        rfl
      · rw [hc i (by omega)]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hz0 := getD_fst_ge (α := LC Rk 0) (CPoly.prdeG (f : GFrac Rk) W) (MO Rk ks 0).zero
          W.length (prdeG_length _ W) k i (by omega)
        rw [hz0, map_zero, mul_zero]
    · apply Subtype.ext
      rw [hβ2, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [IntermediateField.coe_mul, T.sem_MP]
      rfl

variable (lv : (m : ℕ) → LC Rk m)

lemma prdeC_zero (fr : FRep (LC Rk 0)) :
    prdeC Rk ks lv 0 fr = CPoly.prdeG (fCode (MO Rk ks 0) fr : GFrac Rk) := by
  funext W
  rfl

lemma paramLimC_zero :
    paramLimC Rk ks lv 0 = CPoly.prdeG ((([] : CPoly Rk), ([1] : CPoly Rk)) : GFrac Rk) := by
  funext W
  rfl

/-- **The parametric Risch equation at level `0`** for `f = h′ + ∑ cⱼ wⱼ′ / wⱼ`. -/
theorem prde0C_spec (h : T.Tr 0) (fr : FRep (LC Rk 0)) :
    RdeSpecK (algebraMap Cc (T.F 0)) (T.MP 0 h) ((T.MP 0 h).sem (fCode (MO Rk ks 0) fr))
      (prdeC Rk ks lv 0 fr) := by
  rw [prdeC_zero]
  exact T.prde0G_spec h _

/-- **Parametric limited integration at level `0`.** -/
theorem paramLim0C_spec (h : T.Tr 0) :
    LimSpec (algebraMap Cc (T.F 0)) (T.MP 0 h) (paramLimC Rk ks lv 0) := by
  have hs := T.prde0G_spec h ((([] : CPoly Rk), ([1] : CPoly Rk)) : GFrac Rk)
  have h0 : (T.MP 0 h).sem ((([] : CPoly Rk), ([1] : CPoly Rk)) : GFrac Rk) = 0 :=
    (T.MP 0 h).sem_zero
  rw [paramLimC_zero]
  refine ⟨fun W r hr ↦ ?_, fun W c hc z hz ↦ ?_⟩
  · have := hs.sound W r hr
    rwa [h0, zero_mul, add_zero] at this
  · obtain ⟨β, hβ1, hβ2⟩ := hs.complete W c hc z (by rw [h0, zero_mul, add_zero]; exact hz)
    exact ⟨β, hβ1, by rw [← hβ2, sub_self, map_zero]⟩

end MTower

end MTK
