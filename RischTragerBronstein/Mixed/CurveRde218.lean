import RischTragerBronstein.Mixed.CurveRdeCs
import RischTragerBronstein.Differential.Monomial

/-!
# (a218) The columns of the curve Risch solver by the Leibniz rule

`curveRdeG Fc fc den Eb ws` (`Mixed/CurveRdeG.lean`, compiled as `curveRdeFastG`,
`Mixed/CurveRdeCs.lean`) solves `z′ + f z = ∑ βⱼ wⱼ` on the curve `Fc` by a linear system over
`ℚ` whose columns are the images of the basis `xᵉ yⁱ/den` (`i < n`, `e ≤ Eb`) under
`z ↦ z′ + f z`. It computes each image with the generic operations of the function field
(`rdeOpF`: a derivation, a product and three reductions modulo the curve, on fractions reduced
by gcds): `n (Eb + 1)` times. On survey194 w004 (`y eˣ + (2x − y) eˣ/(x + 3y²)` on
`x y + y³ = x² + 1`: `n = 3`, `Eb = 33`, `deg den = 24`) that is 27 s of the 30 s of the answer.

The operator is a derivation plus a multiplication, so for `c = xᵉ/den ∈ ℚ(x)`

  `(c yⁱ)′ + f c yⁱ = c′ yⁱ + c ((yⁱ)′ + f yⁱ)`.

`rdeFr218` computes the `n` images `Aᵢ = (yⁱ)′ + f yⁱ = Wᵢ/Qᵢ` with the generic operations
(`rdeOpF` on `bcode [1] i 0`), the `Eb + 1` fractions `c = cn/cd` and `c′ = dn/dd` in `ℚ(x)`, and
writes the image of `xᵉ yⁱ/den` as the fraction (`col218`)

  `(cn dd Wᵢ + Qᵢ cd dn yⁱ) / (Qᵢ cd dd)`.

**Nothing changes but the time.** The two fractions of a column are equal in `ℚ(x)[y]`
(`frRel_col`: cross-multiplied they are congruent modulo the curve, monic in `y`, and of degree
`< n` — proved in the model `ℚ(x) = RatFunc ℚ` of the codes of `ℚ(x)`, `exists_xModel218`, with no
hypothesis on the curve but that it is monic in `y`, `gate218`; a curve that is not is left to
the old columns). So the two systems have the same linear relations (`sameRel_cols218`, through
`sameRel_colsOf`: lcm-scaled columns of cross-equal fractions), `nullBasis` depends only on the
relations (`CPoly.nullBasis_congr`), and the two solvers are **equal functions**:

* **`curveRdeFastG_eq_218 : curveRdeFastG Fc fc den Eb ws = curveRdeG218 Fc fc den Eb ws`**;
* `@[csimp]`: `curveRdeG`, `curveRdeL`, `curveRde` (and `curveRdeFastG`, `curveRdeFastL`,
  `curveRdeF`) are compiled as `curveRdeG218`, `curveRdeL218`, `curveRde218` in every module
  compiled after this one is imported (`Mixed/MTAlg.lean` and above).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves

open CPoly Sup

section Defs

/-- The curve is monic in `y`, of degree at least `1`. -/
def gate218 (Fc : BPoly ℚ) : Bool := decide (Fc.getLast? = some [1]) && decide (2 ≤ Fc.length)

/-- The image of `c yⁱ` as a fraction, from the image `A = W/Q` of `yⁱ`, `c = c.1/c.2` and
`c′ = d.1/d.2`: `(c.1 d.2 W + Q c.2 d.1 yⁱ)/(Q c.2 d.2)`. -/
def col218 (n : ℕ) (A : BPoly ℚ × CPoly ℚ) (i : ℕ) (c d : GFrac ℚ) : BPoly ℚ × CPoly ℚ :=
  let k := CPoly.mul c.1 d.2
  let t := CPoly.mul A.2 (CPoly.mul c.2 d.1)
  ((List.range n).map fun j ↦ CPoly.add (CPoly.mul k (A.1.getD j [])) (if j = i then t else []),
    CPoly.mul A.2 (CPoly.mul c.2 d.2))

/-- The fractions of the columns: the images of `xᵉ yⁱ/den` by the Leibniz rule, then the
right-hand sides. -/
def rdeFr218 (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) : List (BPoly ℚ × CPoly ℚ) :=
  let n := cvN Fc
  let es := (List.range (Eb + 1)).map fun e ↦
    (cleanQ' ((xPowC e : CPoly ℚ), den), cleanQ' (xOps.deriv ((xPowC e : CPoly ℚ), den)))
  ((List.range n).flatMap fun i ↦
    let A := fracOf (cvRed Fc (rdeOpF Fc fc (bcode [1] i 0)))
    es.map fun cd ↦ col218 n A i cd.1 cd.2) ++
  ws.map fun w ↦ fracOf (cvRed Fc (GPoly.neg xOps w))

/-- The lcm-scaled, flattened columns of a list of fractions. -/
def colsOf218 (fr : List (BPoly ℚ × CPoly ℚ)) : List (CPoly ℚ) :=
  let Vs := (scaledWsLcm fr).2
  Vs.map fun V ↦ flatV V (maxLenB Vs)

/-- **The columns of the linear system, by the Leibniz rule** (the old columns if the curve is
not monic in `y`). -/
def rdeCols218 (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) : List (CPoly ℚ) :=
  if gate218 Fc then colsOf218 (rdeFr218 Fc fc den Eb ws) else rdeColsFastG Fc fc den Eb ws

/-- **The generic parametric Risch solver on the curve, with the columns of `rdeCols218`.** -/
def curveRdeG218 (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) : List (List ℚ × GPoly (GFrac ℚ)) :=
  (nullBasis (rdeCols218 Fc fc den Eb ws)).map (rdeOutG Fc den Eb ws)

/-- `curveRdeL` with the columns of `rdeCols218`. -/
def curveRdeL218 (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (logs : List (ℚ × GPoly (GFrac ℚ)))
    (ws : List (GPoly (GFrac ℚ))) : List (List ℚ × GPoly (GFrac ℚ)) :=
  curveRdeG218 Fc (fcodeL Fc h logs) (denL Fc logs ws) (EL Fc logs ws) ws

/-- `curveRde` with the columns of `rdeCols218`. -/
def curveRde218 (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    List (List ℚ × GPoly (GFrac ℚ)) :=
  curveRdeG218 Fc ((curveOps Fc).deriv h) (rdeDen Fc ws) (rdeE Fc ws) ws

end Defs

section Rel

/-- Two fractions `W/Q`, `W′/Q′` with non-zero denominators and `Q′ W = Q W′`. -/
def FrRel (p p' : BPoly ℚ × CPoly ℚ) : Prop :=
  toPoly p.2 ≠ 0 ∧ toPoly p'.2 ≠ 0 ∧
    Polynomial.C (toPoly p'.2) * toB p.1 = Polynomial.C (toPoly p.2) * toB p'.1

lemma frRel218_refl (p : BPoly ℚ × CPoly ℚ) (hp : toPoly p.2 ≠ 0) : FrRel p p := ⟨hp, hp, rfl⟩

lemma forall₂_map_same218 {α β γ : Type*} (R : β → γ → Prop) (l : List α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    exact List.Forall₂.cons (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

lemma forall₂_flatMap_same218 {α β γ : Type*} (R : β → γ → Prop) (l : List α) (f : α → List β)
    (g : α → List γ) (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

lemma getD_forall₂218 {β γ : Type*} {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') (d : β) (d' : γ) :
    ∀ k, k < l.length → R (l.getD k d) (l'.getD k d') := by
  induction h with
  | nil => intro k hk; simp at hk
  | cons hab _ ih =>
    intro k hk
    cases k with
    | zero => simpa using hab
    | succ k => simpa using ih k (by simpa using hk)

/-- An entry of the lcm-scaled numerators: `L · W = Q · V`. -/
lemma scaledLcm_entry218 (fr : List (BPoly ℚ × CPoly ℚ)) (hfr : ∀ p ∈ fr, toPoly p.2 ≠ 0) (k : ℕ)
    (hk : k < fr.length) :
    Polynomial.C (toPoly (scaledWsLcm fr).1) * toB (fr.getD k ([], [])).1 =
      Polynomial.C (toPoly (fr.getD k ([], [])).2) * toB ((scaledWsLcm fr).2.getD k []) := by
  have h1 := scaledWsLcm_cross fr hfr k hk
  have h2 := scaledWs_spec fr k hk
  have hP : (Polynomial.C (toPoly (prodQs fr)) : ℚ[X][X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (prodQs_ne_zero fr hfr)
  apply mul_left_cancel₀ hP
  linear_combination (-(Polynomial.C (toPoly (scaledWsLcm fr).1))) * h2 +
    (Polynomial.C (toPoly (fr.getD k ([], [])).2)) * h1

/-- **The lcm-scaled columns of cross-equal fractions have the same relations.** -/
theorem sameRel_colsOf (fr fr' : List (BPoly ℚ × CPoly ℚ)) (h : List.Forall₂ FrRel fr fr') :
    SameRel (colsOf218 fr) (colsOf218 fr') := by
  have hl : fr.length = fr'.length := h.length_eq
  have hk := getD_forall₂218 h ([], []) ([], [])
  have hfr : ∀ p ∈ fr, toPoly p.2 ≠ 0 := fun p hp ↦ by
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hp
    have := (hk k hk').1
    rwa [List.getD_eq_getElem _ _ hk'] at this
  have hfr' : ∀ p ∈ fr', toPoly p.2 ≠ 0 := fun p hp ↦ by
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hp
    have := (hk k (by rw [hl]; exact hk')).2.1
    rwa [List.getD_eq_getElem _ _ hk'] at this
  unfold colsOf218
  have hl1 : (scaledWsLcm fr).2.length = fr.length := scaledWsLcm_length fr
  have hl2 : (scaledWsLcm fr').2.length = fr'.length := scaledWsLcm_length fr'
  refine ⟨by simp only [List.length_map]; rw [hl1, hl2, hl], fun cs _ ↦ ?_⟩
  rw [flat_rel _ _ (length_le_maxLenB _), flat_rel _ _ (length_le_maxLenB _), hl1, hl2, ← hl]
  have hcross : Polynomial.C (toPoly (scaledWsLcm fr').1) *
      (∑ k ∈ Finset.range fr.length, Polynomial.C (Polynomial.C (cs.getD k 0)) *
        toB ((scaledWsLcm fr).2.getD k [])) =
      Polynomial.C (toPoly (scaledWsLcm fr).1) *
      (∑ k ∈ Finset.range fr.length, Polynomial.C (Polynomial.C (cs.getD k 0)) *
        toB ((scaledWsLcm fr').2.getD k [])) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk0 ↦ ?_
    have hk' := Finset.mem_range.mp hk0
    obtain ⟨hq, hq', hx⟩ := hk k hk'
    have e1 := scaledLcm_entry218 fr hfr k hk'
    have e2 := scaledLcm_entry218 fr' hfr' k (by rw [← hl]; exact hk')
    have hQ : (Polynomial.C (toPoly (fr.getD k ([], [])).2) *
        Polynomial.C (toPoly (fr'.getD k ([], [])).2) : ℚ[X][X]) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hq) (Polynomial.C_ne_zero.mpr hq')
    apply mul_left_cancel₀ hQ
    linear_combination
      (-(Polynomial.C (toPoly (fr'.getD k ([], [])).2) *
        Polynomial.C (toPoly (scaledWsLcm fr').1) * Polynomial.C (Polynomial.C (cs.getD k 0)))) * e1 +
      (Polynomial.C (Polynomial.C (cs.getD k 0)) * Polynomial.C (toPoly (scaledWsLcm fr).1) *
        Polynomial.C (toPoly (fr.getD k ([], [])).2)) * e2 +
      (Polynomial.C (toPoly (scaledWsLcm fr').1) * Polynomial.C (Polynomial.C (cs.getD k 0)) *
        Polynomial.C (toPoly (scaledWsLcm fr).1)) * hx
  have hL : (Polynomial.C (toPoly (scaledWsLcm fr).1) : ℚ[X][X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (scaledWsLcm_ne_zero fr hfr)
  have hL' : (Polynomial.C (toPoly (scaledWsLcm fr').1) : ℚ[X][X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (scaledWsLcm_ne_zero fr' hfr')
  constructor
  · intro h0
    rw [h0, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hL
  · intro h0
    rw [h0, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left hL'

end Rel

section Sem

variable {K : Type*} [Field K] [Differential K] (M : CField (GFrac ℚ) K xOps) (φ : ℚ[X] →+* K)
  (hφ : Function.Injective φ)
  (hsem : ∀ q : GFrac ℚ, M.sem q = φ (toPoly q.1) / φ (toPoly q.2))

include hφ hsem in
/-- The value of a code of `ℚ(x)` on its cleaned fraction, whose denominator is not zero. -/
lemma sem_cleanQ218 (q : GFrac ℚ) :
    M.sem q = φ (toPoly (cleanQ' q).1) / φ (toPoly (cleanQ' q).2) ∧
      φ (toPoly (cleanQ' q).2) ≠ 0 := by
  unfold cleanQ'
  split_ifs with h
  · have h0 := (isZero_iff q.2).mp h
    rw [hsem, h0]
    simp [CPoly.toPoly]
  · exact ⟨hsem q, fun h0 ↦ h ((isZero_iff q.2).mpr ((map_eq_zero_iff φ hφ).mp h0))⟩

include hφ hsem in
/-- **The value of a curve code as a fraction**, in `K[y]`: `W = Q · a`. -/
theorem map_codeW : ∀ a : List (GFrac ℚ),
    (toB (codeW a)).map φ = Polynomial.C (φ (toPoly (codeQ a))) * GPoly.toPoly M a
  | [] => by simp [codeW, codeQ]
  | q :: a => by
    have ih := map_codeW a
    obtain ⟨hq, hd⟩ := sem_cleanQ218 M φ hφ hsem q
    have hC : (Polynomial.C (φ (toPoly (cleanQ' q).2)) : K[X]) * Polynomial.C (M.sem q) =
        Polynomial.C (φ (toPoly (cleanQ' q).1)) := by
      rw [← Polynomial.C_mul, hq, mul_div_cancel₀ _ hd]
    rw [codeW, codeQ, toB_cons, toB_map_mul, GPoly.toPoly_cons, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, ih]
    simp only [toPoly_mul, map_mul]
    linear_combination (-(Polynomial.C (φ (toPoly (codeQ a))))) * hC

/-- **The value of a column of the old system** in `K[y]`, up to a multiple of the curve. -/
lemma val_cvRed_rdeOpF (Fc : BPoly ℚ) (fc z : GPoly (GFrac ℚ)) : ∃ q : K[X],
    GPoly.toPoly M (cvRed Fc (rdeOpF Fc fc z)) =
      implicitDeriv (GPoly.toPoly M (GPoly.algYd xOps (curveCodes Fc))) (GPoly.toPoly M z) +
        GPoly.toPoly M fc * GPoly.toPoly M z + q * GPoly.toPoly M (curveCodes Fc) := by
  have h1 := GPoly.divMod_spec M (GPoly.derivT xOps (GPoly.algYd xOps (curveCodes Fc)) z)
    (curveCodes Fc)
  have h2 := GPoly.divMod_spec M (GPoly.mul xOps fc z) (curveCodes Fc)
  have h3 := GPoly.divMod_spec M (GPoly.add xOps
    (GPoly.algRed xOps (curveCodes Fc) (GPoly.derivT xOps (GPoly.algYd xOps (curveCodes Fc)) z))
    (GPoly.algRed xOps (curveCodes Fc) (GPoly.mul xOps fc z))) (curveCodes Fc)
  have e : cvRed Fc (rdeOpF Fc fc z) = GPoly.trim xOps (GPoly.algRed xOps (curveCodes Fc)
    (GPoly.add xOps
      (GPoly.algRed xOps (curveCodes Fc) (GPoly.derivT xOps (GPoly.algYd xOps (curveCodes Fc)) z))
      (GPoly.algRed xOps (curveCodes Fc) (GPoly.mul xOps fc z)))) := rfl
  rw [e, GPoly.toPoly_trim]
  simp only [GPoly.algRed, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_derivT] at h1 h2 h3 ⊢
  exact ⟨-(GPoly.toPoly M (GPoly.divMod xOps
      (GPoly.derivT xOps (GPoly.algYd xOps (curveCodes Fc)) z) (curveCodes Fc)).1 +
    GPoly.toPoly M (GPoly.divMod xOps (GPoly.mul xOps fc z) (curveCodes Fc)).1 +
    GPoly.toPoly M (GPoly.divMod xOps (GPoly.add xOps
      (GPoly.divMod xOps (GPoly.derivT xOps (GPoly.algYd xOps (curveCodes Fc)) z)
        (curveCodes Fc)).2
      (GPoly.divMod xOps (GPoly.mul xOps fc z) (curveCodes Fc)).2) (curveCodes Fc)).1),
    by linear_combination -h1 - h2 - h3⟩

include hsem in
/-- The value of `xᵉ yⁱ/den` in `K[y]`. -/
lemma val_bcode (den : CPoly ℚ) (i e : ℕ) :
    GPoly.toPoly M (bcode den i e) =
      Polynomial.C (M.sem ((xPowC e : CPoly ℚ), den)) * X ^ i := by
  have hrep : ∀ m : ℕ, GPoly.toPoly M (List.replicate m (([], [1]) : GFrac ℚ)) = 0 :=
    fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, GPoly.toPoly_cons, ih, hsem]
        simp [CPoly.toPoly]
  rw [bcode, GPoly.toPoly_append, hrep, List.length_replicate, GPoly.toPoly_cons,
    GPoly.toPoly_nil]
  ring

include hsem in
/-- A curve that passes `gate218` is monic of degree `cvN Fc ≥ 1` in `K[y]`. -/
lemma gate218_monic (Fc : BPoly ℚ) (hg : gate218 Fc = true) :
    (GPoly.toPoly M (curveCodes Fc)).Monic ∧
      (GPoly.toPoly M (curveCodes Fc)).natDegree = cvN Fc ∧ 0 < cvN Fc := by
  unfold gate218 at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hlast, hlen⟩ := hg
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have hl : cvN (l ++ [[1]]) = l.length := by simp [cvN]
  have h1 : M.sem (([1], [1]) : GFrac ℚ) = 1 := by
    rw [hsem]
    have : φ (toPoly ([1] : CPoly ℚ)) = 1 := by simp [CPoly.toPoly]
    simp
  have hP : GPoly.toPoly M (curveCodes (l ++ [[1]])) =
      X ^ l.length + GPoly.toPoly M (l.map fun c ↦ ((c, [1]) : GFrac ℚ)) := by
    rw [curveCodes, List.map_append, GPoly.toPoly_append, List.length_map, List.map_cons,
      List.map_nil, GPoly.toPoly_cons, GPoly.toPoly_nil, h1]
    simp
    ring
  have hdeg : (GPoly.toPoly M (l.map fun c ↦ ((c, [1]) : GFrac ℚ))).degree < (l.length : ℕ) := by
    have := GPoly.degree_toPoly_lt M (l.map fun c ↦ ((c, [1]) : GFrac ℚ))
    simpa using this
  rw [hP, hl]
  refine ⟨monic_X_pow_add hdeg, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg), natDegree_X_pow]
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

include hsem in
/-- A reduced code has degree `< n`. -/
lemma natDegree_cvRed_lt (Fc : BPoly ℚ) (hg : gate218 Fc = true) (a : GPoly (GFrac ℚ)) :
    (GPoly.toPoly M (cvRed Fc a)).natDegree < cvN Fc := by
  obtain ⟨hPm, hPn, hn⟩ := gate218_monic M φ hsem Fc hg
  have hlt := GPoly.divMod_degree_lt M a (curveCodes Fc) hPm.ne_zero
  have e : GPoly.toPoly M (cvRed Fc a) =
      GPoly.toPoly M (GPoly.divMod xOps a (curveCodes Fc)).2 := by
    rw [cvRed, GPoly.toPoly_trim]; rfl
  rw [e]
  by_cases h0 : GPoly.toPoly M (GPoly.divMod xOps a (curveCodes Fc)).2 = 0
  · rw [h0, natDegree_zero]; exact hn
  · rw [← hPn]
    exact natDegree_lt_natDegree h0 hlt

include hφ hsem in
/-- **A column of the old system and the column by the Leibniz rule are the same fraction.** -/
theorem frRel_col (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ)
    (hg : gate218 Fc = true) (i e : ℕ) (hi : i < cvN Fc) :
    FrRel (fracOf (cvRed Fc (rdeOpF Fc fc (bcode den i e))))
      (col218 (cvN Fc) (fracOf (cvRed Fc (rdeOpF Fc fc (bcode [1] i 0)))) i
        (cleanQ' ((xPowC e : CPoly ℚ), den))
        (cleanQ' (xOps.deriv ((xPowC e : CPoly ℚ), den)))) := by
  obtain ⟨hPm, hPn, hn⟩ := gate218_monic M φ hsem Fc hg
  set n := cvN Fc with hndef
  set P := GPoly.toPoly M (curveCodes Fc) with hPdef
  set a := cvRed Fc (rdeOpF Fc fc (bcode den i e)) with hadef
  set a0 := cvRed Fc (rdeOpF Fc fc (bcode [1] i 0)) with ha0def
  set c := cleanQ' ((xPowC e : CPoly ℚ), den) with hcdef
  set d := cleanQ' (xOps.deriv ((xPowC e : CPoly ℚ), den)) with hddef
  set s := M.sem ((xPowC e : CPoly ℚ), den) with hsdef
  obtain ⟨hc, hc0⟩ := sem_cleanQ218 M φ hφ hsem ((xPowC e : CPoly ℚ), den)
  obtain ⟨hd, hd0⟩ := sem_cleanQ218 M φ hφ hsem (xOps.deriv ((xPowC e : CPoly ℚ), den))
  rw [M.sem_deriv] at hd
  rw [← hcdef] at hc hc0
  rw [← hddef] at hd hd0
  rw [← hsdef] at hc hd
  -- the constants as polynomials
  have hs : (Polynomial.C (φ (toPoly c.2)) : K[X]) * Polynomial.C s = Polynomial.C (φ (toPoly c.1)) := by
    rw [← Polynomial.C_mul, hc, mul_div_cancel₀ _ hc0]
  have hs' : (Polynomial.C (φ (toPoly d.2)) : K[X]) * Polynomial.C (s′) =
      Polynomial.C (φ (toPoly d.1)) := by
    rw [← Polynomial.C_mul, hd, mul_div_cancel₀ _ hd0]
  -- the old column and the image of `yⁱ`
  have U1 := map_codeW M φ hφ hsem a
  have U2 := map_codeW M φ hφ hsem a0
  obtain ⟨q1, h1⟩ := val_cvRed_rdeOpF M Fc fc (bcode den i e)
  obtain ⟨q0, h0⟩ := val_cvRed_rdeOpF M Fc fc (bcode [1] i 0)
  rw [← hadef, ← hPdef, val_bcode M φ hsem, ← hsdef] at h1
  have hone : M.sem ((xPowC 0 : CPoly ℚ), [1]) = 1 := by
    rw [hsem]
    have : φ (toPoly ([1] : CPoly ℚ)) = 1 := by simp [CPoly.toPoly]
    simp [xPowC, this]
  rw [← ha0def, ← hPdef, val_bcode M φ hsem, hone, Polynomial.C_1, one_mul] at h0
  set w := GPoly.toPoly M (GPoly.algYd xOps (curveCodes Fc)) with hwdef
  have hleib : implicitDeriv w (Polynomial.C s * X ^ i) =
      Polynomial.C (s′) * X ^ i + Polynomial.C s * implicitDeriv w (X ^ i) := by
    rw [Derivation.leibniz, implicitDeriv_C, smul_eq_mul, smul_eq_mul]
    ring
  rw [hleib] at h1
  -- the new column
  have hda0 : (GPoly.toPoly M a0).natDegree < n := natDegree_cvRed_lt M φ hsem Fc hg _
  have hda : (GPoly.toPoly M a).natDegree < n := natDegree_cvRed_lt M φ hsem Fc hg _
  set Wn := (col218 n (fracOf a0) i c d).1 with hWn
  have hWnl : Wn.length = n := by simp [hWn, col218]
  have U3 : (toB Wn).map φ = Polynomial.C (φ (toPoly c.1) * φ (toPoly d.2)) * (toB (codeW a0)).map φ +
      Polynomial.C (φ (toPoly (codeQ a0)) * (φ (toPoly c.2) * φ (toPoly d.1))) * X ^ i := by
    ext j
    rw [coeff_map, coeff_toB, coeff_add, coeff_C_mul, coeff_map, coeff_toB, coeff_C_mul_X_pow]
    by_cases hj : j < n
    · have hget : Wn.getD j [] = CPoly.add (CPoly.mul (CPoly.mul c.1 d.2) ((codeW a0).getD j []))
          (if j = i then CPoly.mul (codeQ a0) (CPoly.mul c.2 d.1) else []) := by
        rw [List.getD_eq_getElem _ _ (by rw [hWnl]; exact hj)]
        simp [hWn, col218, fracOf]
      rw [hget, toPoly_add, toPoly_mul, toPoly_mul, map_add, map_mul, map_mul]
      split_ifs with hji
      · rw [toPoly_mul, toPoly_mul, map_mul, map_mul]
      · simp
    · have hget : Wn.getD j [] = [] := List.getD_eq_default _ _ (by rw [hWnl]; omega)
      have hz : ((toB (codeW a0)).map φ).coeff j = 0 := by
        rw [U2, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [coeff_map, coeff_toB] at hz
      rw [hget, hz, if_neg (by omega)]
      simp
  -- the difference is a multiple of the curve, of degree `< n`
  have hQn : toPoly (col218 n (fracOf a0) i c d).2 =
      toPoly (codeQ a0) * (toPoly c.2 * toPoly d.2) := by
    simp [col218, fracOf, toPoly_mul]
  have hdvd : P ∣ Polynomial.C (φ (toPoly (codeQ a0)) * (φ (toPoly c.2) * φ (toPoly d.2))) *
      (toB (codeW a)).map φ - Polynomial.C (φ (toPoly (codeQ a))) * (toB Wn).map φ := by
    refine ⟨Polynomial.C (φ (toPoly (codeQ a))) * Polynomial.C (φ (toPoly (codeQ a0))) *
      Polynomial.C (φ (toPoly d.2)) *
      (Polynomial.C (φ (toPoly c.2)) * q1 - Polynomial.C (φ (toPoly c.1)) * q0), ?_⟩
    rw [U1, U3, U2, h1, h0]
    simp only [Polynomial.C_mul]
    linear_combination
      (Polynomial.C (φ (toPoly (codeQ a))) * Polynomial.C (φ (toPoly (codeQ a0))) *
        Polynomial.C (φ (toPoly c.2)) * X ^ i) * hs' +
      (Polynomial.C (φ (toPoly (codeQ a))) * Polynomial.C (φ (toPoly (codeQ a0))) *
        Polynomial.C (φ (toPoly d.2)) *
        (implicitDeriv w (X ^ i) + GPoly.toPoly M fc * X ^ i)) * hs
  have hdeg : (Polynomial.C (φ (toPoly (codeQ a0)) * (φ (toPoly c.2) * φ (toPoly d.2))) *
      (toB (codeW a)).map φ - Polynomial.C (φ (toPoly (codeQ a))) * (toB Wn).map φ).natDegree <
      P.natDegree := by
    rw [hPn]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · rw [U1]
      exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_C_mul_le _ _)) hda
    · refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
        (natDegree_toB_le Wn))) ?_
      rw [hWnl]; omega
  have hzero := eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  refine ⟨codeQ_ne_zero a, ?_, ?_⟩
  · rw [hQn]
    exact mul_ne_zero (codeQ_ne_zero a0)
      (mul_ne_zero (cleanQ'_den_ne_zero _) (cleanQ'_den_ne_zero _))
  · apply Polynomial.map_injective φ hφ
    have hz := sub_eq_zero.mp hzero
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hQn]
    simp only [map_mul] at hz ⊢
    exact hz

/-- The fractions of the old columns, in the shape of `rdeFr218`. -/
lemma oldFr_eq (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    (((bcodes den (cvN Fc) Eb).map (rdeOpF Fc fc)) ++ ws.map (GPoly.neg xOps)).map
        (fun a ↦ fracOf (cvRed Fc a)) =
      ((List.range (cvN Fc)).flatMap fun i ↦ (List.range (Eb + 1)).map fun e ↦
        fracOf (cvRed Fc (rdeOpF Fc fc (bcode den i e)))) ++
      ws.map fun w ↦ fracOf (cvRed Fc (GPoly.neg xOps w)) := by
  rw [List.map_append, List.map_map, List.map_map, bcodes, List.map_flatMap]
  simp only [List.map_map]
  rfl

lemma rdeFr218_eq (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    rdeFr218 Fc fc den Eb ws =
      ((List.range (cvN Fc)).flatMap fun i ↦ (List.range (Eb + 1)).map fun e ↦
        col218 (cvN Fc) (fracOf (cvRed Fc (rdeOpF Fc fc (bcode [1] i 0)))) i
          (cleanQ' ((xPowC e : CPoly ℚ), den))
          (cleanQ' (xOps.deriv ((xPowC e : CPoly ℚ), den)))) ++
      ws.map fun w ↦ fracOf (cvRed Fc (GPoly.neg xOps w)) := by
  unfold rdeFr218
  simp only [List.map_map]
  rfl

include hφ hsem in
/-- The fractions of the old and of the new columns are cross-equal. -/
theorem forall₂_fr218 (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) (hg : gate218 Fc = true) :
    List.Forall₂ FrRel
      ((((bcodes den (cvN Fc) Eb).map (rdeOpF Fc fc)) ++ ws.map (GPoly.neg xOps)).map
        (fun a ↦ fracOf (cvRed Fc a)))
      (rdeFr218 Fc fc den Eb ws) := by
  rw [oldFr_eq, rdeFr218_eq]
  refine List.rel_append (forall₂_flatMap_same218 _ _ _ _ fun i hi ↦
    forall₂_map_same218 _ _ _ _ fun e _ ↦
      frRel_col M φ hφ hsem Fc fc den hg i e (List.mem_range.mp hi))
    (forall₂_map_same218 _ _ _ _ fun w _ ↦ frRel218_refl _ (codeQ_ne_zero _))

end Sem

section Model

/-- **A model of the codes of `ℚ(x)`**: the field `RatFunc ℚ` with `d/dx`; a code `(p, q)` has
the value `p/q`. -/
theorem exists_xModel218 : ∃ (K : Type) (_ : Field K) (_ : Differential K)
    (M : CField (GFrac ℚ) K xOps) (φ : ℚ[X] →+* K), Function.Injective φ ∧
      ∀ q : GFrac ℚ, M.sem q = φ (toPoly q.1) / φ (toPoly q.2) := by
  let _ : Differential ℚ := ⟨0⟩
  let _ : Differential (RatFunc ℚ) := ratFuncOfDeriv (1 : ℚ[X])
  have hC : ∀ c : ℚ, c′ = 0 := fun _ ↦ rfl
  let M0 : CField ℚ ℚ (COps.ofDecidableField ℚ) := CField.ofHom (RingHom.id ℚ) hC
  have h0 : ∀ l : List ℚ, GPoly.toPoly M0 l = toPoly l := fun l ↦ by
    rw [toPoly_ofHom_list]; exact Polynomial.map_id
  let φ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hφ : Function.Injective φ := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  let M1 : CField (GFrac ℚ) (RatFunc ℚ) ((COps.ofDecidableField ℚ).monomial [1]) :=
    M0.monomialVia [1] φ (fun p hp ↦ (map_eq_zero_iff φ hφ).mp hp)
      (fun P ↦ by
        have h := ratFuncOfDeriv_algebraMap (1 : ℚ[X]) P
        rw [h0]
        simpa [CPoly.toPoly] using h)
  have hne : ∀ Q : ℚ[X], Q ≠ 0 → φ Q ≠ 0 := fun Q hQ h ↦ hQ ((map_eq_zero_iff φ hφ).mp h)
  have hred : ∀ q : GFrac ℚ,
      M1.sem (GPoly.redFrac (COps.ofDecidableField ℚ) q) = M1.sem q := by
    intro q
    change φ (GPoly.toPoly M0 (GPoly.redFrac (COps.ofDecidableField ℚ) q).1) /
        φ (GPoly.toPoly M0 (GPoly.redFrac (COps.ofDecidableField ℚ) q).2) =
      φ (GPoly.toPoly M0 q.1) / φ (GPoly.toPoly M0 q.2)
    by_cases ha : GPoly.toPoly M0 q.2 = 0
    · have hz : GPoly.isZero (COps.ofDecidableField ℚ) q.2 = true :=
        (GPoly.isZero_iff M0 _).mpr ha
      simp [GPoly.redFrac, hz]
    · obtain ⟨h1, h2⟩ := GPoly.redFrac_spec M0 q ha
      have h1' := congrArg φ h1
      rw [map_mul, map_mul] at h1'
      rw [div_eq_div_iff (hne _ h2) (hne _ ha)]
      linear_combination h1'
  exact ⟨RatFunc ℚ, inferInstance, inferInstance, M1.normalizeBy _ hred, φ, hφ, fun q ↦ by
    change φ (GPoly.toPoly M0 q.1) / φ (GPoly.toPoly M0 q.2) = _
    rw [h0, h0]⟩

end Model

/-- **The old and the new columns have the same linear relations.** -/
theorem sameRel_cols218 (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    SameRel (rdeColsFastG Fc fc den Eb ws) (rdeCols218 Fc fc den Eb ws) := by
  unfold rdeCols218
  split_ifs with hg
  · obtain ⟨K, iF, iD, M, φ, hφ, hsem⟩ := exists_xModel218
    have hold : rdeColsFastG Fc fc den Eb ws =
        colsOf218 ((((bcodes den (cvN Fc) Eb).map (rdeOpF Fc fc)) ++ ws.map (GPoly.neg xOps)).map
          (fun a ↦ fracOf (cvRed Fc a))) := rfl
    rw [hold]
    exact sameRel_colsOf _ _ (@forall₂_fr218 K iF iD M φ hφ hsem Fc fc den Eb ws hg)
  · exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- **The two generic solvers are the same function.** -/
theorem curveRdeFastG_eq_218 (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    curveRdeFastG Fc fc den Eb ws = curveRdeG218 Fc fc den Eb ws := by
  unfold curveRdeFastG curveRdeG218
  rw [nullBasis_congr (sameRel_cols218 Fc fc den Eb ws)]

theorem curveRdeG_eq_218' (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    curveRdeG Fc fc den Eb ws = curveRdeG218 Fc fc den Eb ws :=
  (curveRdeG_eq_fastG Fc fc den Eb ws).trans (curveRdeFastG_eq_218 Fc fc den Eb ws)

/-- **The compiled generic solver on a curve computes its columns by the Leibniz rule.** -/
@[csimp] theorem curveRdeG_eq_curveRdeG218 : @curveRdeG = @curveRdeG218 := by
  funext Fc fc den Eb ws
  exact curveRdeG_eq_218' Fc fc den Eb ws

/-- **The same for `curveRdeL`** (logarithmic potential). -/
@[csimp] theorem curveRdeL_eq_curveRdeL218 : @curveRdeL = @curveRdeL218 := by
  funext Fc h logs ws
  exact curveRdeG_eq_218' _ _ _ _ _

/-- **The same for `curveRde`.** -/
@[csimp] theorem curveRde_eq_curveRde218 : @curveRde = @curveRde218 := by
  funext Fc h ws
  exact (curveRdeG_eq_fastG _ _ _ _ _).trans (curveRdeFastG_eq_218 _ _ _ _ _)

/-- The same for the lcm-scaled solvers of `Mixed/CurveRdeFast.lean`, `Mixed/CurveRdeCs.lean`. -/
@[csimp] theorem curveRdeFastG_eq_curveRdeG218 : @curveRdeFastG = @curveRdeG218 := by
  funext Fc fc den Eb ws
  exact curveRdeFastG_eq_218 Fc fc den Eb ws

@[csimp] theorem curveRdeFastL_eq_curveRdeL218 : @curveRdeFastL = @curveRdeL218 := by
  funext Fc h logs ws
  exact curveRdeFastG_eq_218 _ _ _ _ _

@[csimp] theorem curveRdeF_eq_curveRde218 : @curveRdeF = @curveRde218 := by
  funext Fc h ws
  exact curveRdeFastG_eq_218 _ _ _ _ _

end Curves
