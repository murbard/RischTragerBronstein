import RischTragerBronstein.Mixed.EigPoly
import RischTragerBronstein.Curves.LScale
import RischTragerBronstein.Curves.Coords
import RischTragerBronstein.Algebraic.HypGlue

/-!
# The curve `yⁿ = G(x)` for a radicand with multiplicities (a181)

`G ∈ C[x]` any nonzero polynomial (not squarefree in general: `G = A⁴B⁵` for
`y = A^{1/5} B^{1/4}`). The data `EigCurve.Hyp n G P Θ fs` (all checkable on the coefficients):

* `P` squarefree, `n Θ G = P G′` (so `y′/y = Θ/P`);
* `fs` a list of factors `(p, a)` of `P`, each of positive degree, with `p ∣ n Θ − a P′`
  (the multiplicity of `G` at the roots of `p` is `a`, `Hyp.mult_G`), `0 < a < n`, and every
  root of `P` is a root of some `p` (`P ∣ ∏ p`);
* for every `0 < δ < n` some `a` has `n ∤ δ a` (the character of `y` is faithful);
* `n ∤ deg G` (the places at infinity are ramified enough to carry no residue of `R y dx`).

Results:

* `Hyp.no_log`: no rational function `w ≠ 0` has `w′/w = δ Θ/P`, `0 < |δ| < n`;
* `li`: `1, y, …, yⁿ⁻¹` are linearly independent over `C⟮x⟯` (no Capelli: the relation of
  minimal support, differentiated);
* `curve`: the `Curves.CurveData` of `Yⁿ − G`.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace EigCurve

/-- **The checkable data of the curve `yⁿ = G`.** -/
structure Hyp {Cc : Type*} [Field Cc] (n : ℕ) (G P Θ : Cc[X]) (fs : List (Cc[X] × ℕ)) : Prop where
  hn : 2 ≤ n
  hG0 : G ≠ 0
  hsq : Squarefree P
  hΘ : C (n : Cc) * Θ * G = P * derivative G
  hfs : ∀ pa ∈ fs, 0 < pa.1.natDegree ∧ pa.1 ∣ P ∧
    pa.1 ∣ C (n : Cc) * Θ - C (pa.2 : Cc) * derivative P ∧ 0 < pa.2 ∧ pa.2 < n
  hP : P ∣ (fs.map Prod.fst).prod
  hδ : ∀ δ, 0 < δ → δ < n → ∃ pa ∈ fs, ¬ n ∣ δ * pa.2
  hinf : ¬ n ∣ G.natDegree

namespace Hyp

section Map

variable {Cc C' : Type*} [Field Cc] [CharZero Cc] [Field C'] {n : ℕ} {G P Θ : Cc[X]}
  {fs : List (Cc[X] × ℕ)}

/-- The data are stable under extension of the constants. -/
lemma map (φ : Cc →+* C') (h : Hyp n G P Θ fs) :
    Hyp n (G.map φ) (P.map φ) (Θ.map φ) (fs.map fun pa ↦ (pa.1.map φ, pa.2)) where
  hn := h.hn
  hG0 := (Polynomial.map_ne_zero_iff φ.injective).mpr h.hG0
  hsq := ((PerfectField.separable_iff_squarefree.mpr h.hsq).map).squarefree
  hΘ := by
    have := congrArg (Polynomial.map φ) h.hΘ
    simpa [Polynomial.map_mul, derivative_map] using this
  hfs := by
    intro pa hpa
    obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp hpa
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.hfs qa hqa
    refine ⟨by rw [natDegree_map_eq_of_injective φ.injective]; exact h1,
      Polynomial.map_dvd φ h2, ?_, h4, h5⟩
    have := Polynomial.map_dvd φ h3
    simpa [derivative_map] using this
  hP := by
    have e : ((fs.map fun pa ↦ (pa.1.map φ, pa.2)).map Prod.fst) =
        (fs.map Prod.fst).map (Polynomial.map φ) := by
      simp [List.map_map, Function.comp_def]
    rw [e, ← Polynomial.map_list_prod]
    exact Polynomial.map_dvd φ h.hP
  hδ := by
    intro δ h0 hlt
    obtain ⟨qa, hqa, hq⟩ := h.hδ δ h0 hlt
    exact ⟨(qa.1.map φ, qa.2), List.mem_map_of_mem hqa, hq⟩
  hinf := by rw [natDegree_map_eq_of_injective φ.injective]; exact h.hinf

end Map

section AC

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {G P Θ : K[X]} {fs : List (K[X] × ℕ)}

lemma at_root (h : Hyp n G P Θ fs) {pa : K[X] × ℕ} (hpa : pa ∈ fs) {a : K}
    (ha : pa.1.eval a = 0) :
    P.eval a = 0 ∧ (n : K) * Θ.eval a = (pa.2 : K) * (derivative P).eval a := by
  obtain ⟨-, ⟨c, hc⟩, ⟨d, hd⟩, -, -⟩ := h.hfs pa hpa
  refine ⟨by rw [hc, eval_mul, ha, zero_mul], ?_⟩
  have := congrArg (eval a) hd
  simp only [eval_sub, eval_mul, eval_C, ha, zero_mul] at this
  exact sub_eq_zero.mp this

lemma root_fs (h : Hyp n G P Θ fs) {a : K} (ha : P.eval a = 0) :
    ∃ pa ∈ fs, pa.1.eval a = 0 := by
  obtain ⟨c, hc⟩ := h.hP
  have h0 : ((fs.map Prod.fst).prod).eval a = 0 := by rw [hc, eval_mul, ha, zero_mul]
  rw [eval_list_prod, List.prod_eq_zero_iff] at h0
  obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0
  obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hq
  exact ⟨pa, hpa, hq0⟩

lemma deriv_ne (h : Hyp n G P Θ fs) {a : K} (ha : P.eval a = 0) :
    (derivative P).eval a ≠ 0 := by
  obtain ⟨P₁, hP₁, hP₁a⟩ := EigPoly.exists_simple_root h.hsq ha
  rw [hP₁, EigPoly.eval_derivative_X_sub_C_mul]; exact hP₁a

/-- The residues of `Θ/P` are not integers. -/
lemma nonint (h : Hyp n G P Θ fs) {a : K} (ha : P.eval a = 0) (z : ℤ) :
    Θ.eval a ≠ z * (derivative P).eval a := by
  intro hz
  obtain ⟨pa, hpa, hpa0⟩ := h.root_fs ha
  obtain ⟨-, hΘa⟩ := h.at_root hpa hpa0
  obtain ⟨-, -, -, h0, hlt⟩ := h.hfs pa hpa
  have hd := h.deriv_ne ha
  rw [hz] at hΘa
  have h1 : ((n : K) * z - pa.2) * (derivative P).eval a = 0 := by linear_combination hΘa
  have h2 : ((n : ℤ) * z - pa.2 : ℤ) = 0 := by
    have := (mul_eq_zero.mp h1).resolve_right hd
    exact_mod_cast this
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have h0' : (0 : ℤ) < pa.2 := by exact_mod_cast h0
  have hlt' : (pa.2 : ℤ) < n := by exact_mod_cast hlt
  rcases le_or_gt z 0 with hz0 | hz0
  · have : (n : ℤ) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0 hz0
    linarith
  · have : (n : ℤ) * 1 ≤ n * z := mul_le_mul_of_nonneg_left (by omega) hn0
    linarith

/-- **The multiplicity of `G`** at a root of the factor `(p, a)` is `a`. -/
lemma mult_G (h : Hyp n G P Θ fs) {pa : K[X] × ℕ} (hpa : pa ∈ fs) {a : K}
    (ha : pa.1.eval a = 0) : rootMultiplicity a G = pa.2 := by
  obtain ⟨hPa, hΘa⟩ := h.at_root hpa ha
  obtain ⟨P₁, hP₁, hP₁a⟩ := EigPoly.exists_simple_root h.hsq hPa
  obtain ⟨G₁, hG₁, hG₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G h.hG0 a
  have hG₁a : G₁.eval a ≠ 0 := fun h0 ↦ hG₁d (dvd_iff_isRoot.mpr h0)
  have hΘ := h.hΘ
  have hloc := EigPoly.loc_root a P P₁ (-(C (n : K) * Θ)) 0 G 1 G₁ 1 (rootMultiplicity a G) 0 1
    le_rfl hP₁ hG₁ (by simp) hG₁a (by simp) hP₁a (Or.inl rfl) (by
      simp only [derivative_one, mul_zero, sub_zero, mul_one, pow_one, Nat.sub_self, pow_zero,
        zero_mul]
      linear_combination -hΘ)
  rw [hP₁, EigPoly.eval_derivative_X_sub_C_mul] at hΘa
  simp only [eval_neg, eval_mul, eval_C, Nat.cast_zero, zero_sub] at hloc
  have h1 : ((rootMultiplicity a G : K) - pa.2) * P₁.eval a = 0 := by
    linear_combination hloc + hΘa
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hP₁a)
  exact_mod_cast h2

/-- **No rational function has logarithmic derivative `δ Θ/P`**, `0 < |δ| < n`. -/
lemma no_log [IsAlgClosed K] (h : Hyp n G P Θ fs) (U V : K[X]) (hU : U ≠ 0) (hV : V ≠ 0)
    (δ : ℤ) (hδ0 : δ ≠ 0) (hδn : |δ| < n)
    (hW : P * (derivative U * V - U * derivative V) = C (δ : K) * Θ * U * V) : False := by
  have hδn' : δ.natAbs < n := by rw [Int.abs_eq_natAbs] at hδn; exact_mod_cast hδn
  obtain ⟨pa, hpa, hnd⟩ := h.hδ δ.natAbs (Int.natAbs_pos.mpr hδ0) hδn'
  obtain ⟨hdeg, -, -, -, -⟩ := h.hfs pa hpa
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root pa.1 (fun h0 ↦ by
    have : pa.1.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega)
  obtain ⟨hPa, hΘa⟩ := h.at_root hpa ha
  obtain ⟨P₁, hP₁, hP₁a⟩ := EigPoly.exists_simple_root h.hsq hPa
  obtain ⟨U₁, hU₁, hU₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd U hU a
  obtain ⟨V₁, hV₁, hV₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd V hV a
  have hU₁a : U₁.eval a ≠ 0 := fun h0 ↦ hU₁d (dvd_iff_isRoot.mpr h0)
  have hV₁a : V₁.eval a ≠ 0 := fun h0 ↦ hV₁d (dvd_iff_isRoot.mpr h0)
  have hloc := EigPoly.loc_root a P P₁ (-(C (δ : K) * Θ)) 0 U V U₁ V₁ (rootMultiplicity a U)
    (rootMultiplicity a V) 1 le_rfl hP₁ hU₁ hV₁ hU₁a hV₁a hP₁a (Or.inl rfl) (by
      simp only [pow_one, Nat.sub_self, pow_zero, zero_mul, mul_one]
      linear_combination hW)
  rw [hP₁, EigPoly.eval_derivative_X_sub_C_mul] at hΘa
  simp only [eval_neg, eval_mul, eval_C] at hloc
  set u := rootMultiplicity a U
  set v := rootMultiplicity a V
  have h1 : ((δ : K) * pa.2 + n * ((v : K) - u)) * P₁.eval a = 0 := by
    linear_combination (-(δ : K)) * hΘa - (n : K) * hloc
  have hz : (δ * pa.2 + n * ((v : ℤ) - u) : ℤ) = 0 := by
    have := (mul_eq_zero.mp h1).resolve_right hP₁a
    exact_mod_cast this
  apply hnd
  have h2 : (n : ℤ) ∣ δ * pa.2 := ⟨(u : ℤ) - v, by linarith⟩
  have h3 := Int.natCast_dvd.mp h2
  rwa [Int.natAbs_mul, Int.natAbs_natCast] at h3

end AC

end Hyp

section Curve

variable {Cc L : Type*} [Field Cc] [CharZero Cc] [Field L] [CharZero L] [Algebra Cc L]
variable [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
variable {n : ℕ} {G P Θ : Cc[X]} {fs : List (Cc[X] × ℕ)}

omit [CharZero L] [Differential Cc] [DifferentialAlgebra Cc L] in
lemma y_ne_zero (h : Hyp n G P Θ fs) {x y : L} (htr : Transcendental Cc x)
    (hy : y ^ n = aeval x G) : y ≠ 0 := by
  intro h0
  have hn : n ≠ 0 := by have := h.hn; omega
  rw [h0, zero_pow hn] at hy
  exact aeval_ne_zero_of_tr x htr h.hG0 hy.symm

/-- `y′ = (Θ/P) y`. -/
lemma deriv_y (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) {x y : L} (hx : x′ = 1)
    (hy : y ^ n = aeval x G) : y′ = aeval x Θ / aeval x P * y := by
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hPx : aeval x P ≠ 0 := aeval_ne_zero_of_tr x htr h.hsq.ne_zero
  have hGx : aeval x G ≠ 0 := aeval_ne_zero_of_tr x htr h.hG0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.hn; omega⟩
  have h1 : ((m + 1 : ℕ) : L) * y ^ m * y′ = aeval x (derivative G) := by
    have := congrArg (fun z : L ↦ z′) hy
    simp only [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul,
      deriv_aeval_x x hC hx] at this
    rw [← this]; ring
  have h2 : ((m + 1 : ℕ) : L) * aeval x Θ * aeval x G = aeval x P * aeval x (derivative G) := by
    have := congrArg (aeval x) h.hΘ
    simpa [map_mul, aeval_C, map_natCast] using this
  have hn0 : ((m + 1 : ℕ) : L) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have key : ((m + 1 : ℕ) : L) * aeval x G * (y′ * aeval x P - aeval x Θ * y) = 0 := by
    linear_combination (y * aeval x P) * h1 - (((m + 1 : ℕ) : L) * y′ * aeval x P) * hy - y * h2
  have h3 := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero hn0 hGx))
  field_simp
  linear_combination h3

/-- `(c yⁱ)′ = (c′ + i (Θ/P) c) yⁱ`. -/
lemma deriv_term (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) {x y : L} (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (c : L) (i : ℕ) :
    (c * y ^ i)′ = (c′ + (i : L) * (aeval x Θ / aeval x P) * c) * y ^ i := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_y h hC hx hy]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rcases i with _ | i
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- **No element of `C⟮x⟯` has logarithmic derivative `δ Θ/P`**, `0 < |δ| < n`. -/
lemma no_log_L (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) {x : L} (hx : x′ = 1)
    (w : L) (hw : w ∈ Cc⟮x⟯) (hw0 : w ≠ 0) (δ : ℤ) (hδ0 : δ ≠ 0) (hδn : |δ| < n)
    (hw' : w′ = (δ : L) * (aeval x Θ / aeval x P) * w) : False := by
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hPx : aeval x P ≠ 0 := aeval_ne_zero_of_tr x htr h.hsq.ne_zero
  obtain ⟨U, V, rfl⟩ := (mem_adjoin_simple_iff Cc w).mp hw
  have hVx : aeval x V ≠ 0 := fun h0 ↦ hw0 (by rw [h0, div_zero])
  have hUx : aeval x U ≠ 0 := fun h0 ↦ hw0 (by rw [h0, zero_div])
  have hU : U ≠ 0 := fun h0 ↦ hUx (by rw [h0, map_zero])
  have hV : V ≠ 0 := fun h0 ↦ hVx (by rw [h0, map_zero])
  have hwV : aeval x U / aeval x V * aeval x V = aeval x U := div_mul_cancel₀ _ hVx
  have hd := congrArg (fun z : L ↦ z′) hwV
  simp only [Derivation.leibniz, smul_eq_mul, deriv_aeval_x x hC hx] at hd
  have hpoly : aeval x (P * (derivative U * V - U * derivative V) -
      C (δ : Cc) * Θ * U * V) = 0 := by
    simp only [map_sub, map_mul, aeval_C]
    rw [map_intCast (algebraMap Cc L), ← hd, hw']
    field_simp
    ring
  have hpoly' := sub_eq_zero.mp ((transcendental_iff_injective.mp htr)
    (hpoly.trans (map_zero _).symm))
  let K := AlgebraicClosure Cc
  have hK := h.map (algebraMap Cc K)
  refine hK.no_log (U.map (algebraMap Cc K)) (V.map (algebraMap Cc K))
    ((Polynomial.map_ne_zero_iff (algebraMap Cc K).injective).mpr hU)
    ((Polynomial.map_ne_zero_iff (algebraMap Cc K).injective).mpr hV) δ hδ0 hδn ?_
  have := congrArg (Polynomial.map (algebraMap Cc K)) hpoly'
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, ← derivative_map] at this
  rw [map_intCast (algebraMap Cc K)] at this
  exact this

/-- **`1, y, …, yⁿ⁻¹` are linearly independent over `C⟮x⟯`.** -/
theorem li (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) {x y : L} (hx : x′ = 1)
    (hy : y ^ n = aeval x G) (s : Finset ℕ) :
    ∀ b : ℕ → L, (∀ i ∈ s, i < n) → (∀ i, b i ∈ Cc⟮x⟯) → ∑ i ∈ s, b i * y ^ i = 0 →
      ∀ i ∈ s, b i = 0 := by
  classical
  have htr : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hy0 : y ≠ 0 := y_ne_zero h htr hy
  have hcl : DerivClosed Cc⟮x⟯ := derivClosed_adjoin_simple x 1 (by rw [hx, map_one])
  set η : L := aeval x Θ / aeval x P with hη
  have hηm : η ∈ Cc⟮x⟯ := div_mem (aeval_mem_adj x Θ) (aeval_mem_adj x P)
  induction s using Finset.induction_on with
  | empty => intro b _ _ _ i hi; simp at hi
  | insert i₀ s hi₀ ih =>
    intro b hs hb hsum i hi
    rw [Finset.sum_insert hi₀] at hsum
    by_cases hb0 : b i₀ = 0
    · rw [hb0, zero_mul, zero_add] at hsum
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hb0
      · exact ih b (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) hb hsum i hi'
    · exfalso
      set c : ℕ → L := fun j ↦ b j / b i₀ with hc
      have hcm : ∀ j, c j ∈ Cc⟮x⟯ := fun j ↦ div_mem (hb j) (hb i₀)
      have hsum' : y ^ i₀ + ∑ j ∈ s, c j * y ^ j = 0 := by
        have h1 : (b i₀)⁻¹ * (b i₀ * y ^ i₀ + ∑ j ∈ s, b j * y ^ j) = 0 := by
          rw [hsum, mul_zero]
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul, Finset.mul_sum] at h1
        rw [← h1]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hc]
        ring
      set d : ℕ → L := fun j ↦ (c j)′ + (((j : ℤ) - i₀ : ℤ) : L) * η * c j with hdd
      have hd : ∑ j ∈ s, d j * y ^ j = 0 := by
        have h1 := congrArg (fun z : L ↦ z′) hsum'
        simp only [map_add, map_sum, map_zero] at h1
        have h2 : (y ^ i₀)′ = (i₀ : L) * η * y ^ i₀ := by
          have := deriv_term h hC hx hy 1 i₀
          simpa using this
        rw [h2] at h1
        simp only [deriv_term h hC hx hy] at h1
        have e : ∑ j ∈ s, d j * y ^ j = ∑ j ∈ s, ((c j)′ + (j : L) * η * c j) * y ^ j -
            (i₀ : L) * η * ∑ j ∈ s, c j * y ^ j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hdd]
          push_cast
          ring
        rw [e]
        linear_combination h1 - ((i₀ : L) * η) * hsum'
      have hdm : ∀ j, d j ∈ Cc⟮x⟯ := fun j ↦
        add_mem (hcl _ (hcm j)) (mul_mem (mul_mem (intCast_mem _ _) hηm) (hcm j))
      have hdz := ih d (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) hdm hd
      have hcz : ∀ j ∈ s, c j = 0 := by
        intro j hj
        by_contra hne
        have hji : j ≠ i₀ := fun e ↦ hi₀ (e ▸ hj)
        have hjn := hs j (Finset.mem_insert_of_mem hj)
        have hin := hs i₀ (Finset.mem_insert_self _ _)
        have hz := hdz j hj
        refine no_log_L h hC hx (c j) (hcm j) hne ((i₀ : ℤ) - j)
          (sub_ne_zero.mpr (by exact_mod_cast hji.symm)) (abs_lt.mpr ⟨by omega, by omega⟩) ?_
        simp only [hdd] at hz
        push_cast at hz ⊢
        linear_combination hz
      rw [Finset.sum_eq_zero (fun j hj ↦ by rw [hcz j hj, zero_mul]), add_zero] at hsum'
      exact pow_ne_zero _ hy0 hsum'

/-- **The curve `Yⁿ = G(x)`** as a `CurveData`. -/
noncomputable def curve (h : Hyp n G P Θ fs) (hC : ∀ c : Cc, c′ = 0) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = aeval x G) : Curves.CurveData Cc L where
  x := x
  y := y
  F := X ^ n - C G
  htr := transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  monic := monic_X_pow_sub_C G (by have := h.hn; omega)
  irr := by
    intro Q hQ hQy
    have htr : Transcendental Cc x :=
      transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
    rw [natDegree_X_pow_sub_C] at hQ
    rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le hQ)] at hQy
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQy
    have hz := li h hC hx hy (Finset.range n) (fun i ↦ aeval x (Q.coeff i))
      (fun i hi ↦ Finset.mem_range.mp hi) (fun i ↦ aeval_mem_adj x _) hQy
    refine Polynomial.ext fun i ↦ ?_
    by_cases hi : i < n
    · have := hz i (Finset.mem_range.mpr hi)
      rw [(transcendental_iff_injective.mp htr) (this.trans (map_zero _).symm), coeff_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  root := by
    simp [hy]

end Curve

end EigCurve
