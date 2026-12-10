import RischTragerBronstein.Computable.CPoly
import RischTragerBronstein.Computable.CFrac
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import RischTragerBronstein.Computable.Euclid

/-!
# Evaluation at a point: a proved certificate of non-vanishing (a119)

Codes of a tower `R(x)(v)(τ₁)` are fractions of fractions of fractions; their values lie in a
field `E`. When `x`, `v`, `τ₁` are algebraically independent, the elements `φ n / φ d` with
`ε d ≠ 0` (`φ : A →+* E` injective, `A = R[X][X][X]`, `ε : A →+* R` the evaluation at a point)
form a local subring `regS` of `E` with a ring morphism `πS` to `R` (the value at the point).

* `IsReg`, `regS`, `πv` (the value), `πS` (a ring morphism), `isReg_inv` (an element with a
  non-zero value is a unit): a non-zero value proves a non-zero element.
* `JR z a b`: `z` and `z′` are regular with values `a`, `b` (first-order jets); the closure under
  the field operations (`JR_add`, `JR_mul`, `JR_inv`) and the evaluation of codes by Horner's rule
  (`jPoly`, `jFrac`, computable; `jPoly_spec`, `jFrac_spec`).
* `P0 P p`: a polynomial over `E` with regular coefficients and its image `p ∈ R[X]`;
  `dvd_transfer`: `sd ∣ W` over `E` implies `p_sd ∣ p_W` over `R` when the degree of `sd` is
  kept at the point. A remainder of `p_W` modulo `p_sd` that is not zero (`remOK`, computed in
  `R`) therefore proves `sd ∤ W` without computing `W` (`remOK_not_dvd`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Differential

namespace PtEv

section Loc

variable {A E R : Type*} [CommRing A] [Field E] [Field R]
variable (φ : A →+* E) (ε : A →+* R)

/-- `z` is regular at the point: `z φ(d) = φ(n)` with `ε d ≠ 0`. -/
def IsReg (z : E) : Prop := ∃ n d : A, ε d ≠ 0 ∧ z * φ d = φ n

variable {φ ε}

lemma isReg_of (a : A) : IsReg φ ε (φ a) := ⟨a, 1, by simp, by simp⟩

lemma isReg_mul {z w : E} (hz : IsReg φ ε z) (hw : IsReg φ ε w) : IsReg φ ε (z * w) := by
  obtain ⟨n, d, hd, h⟩ := hz
  obtain ⟨n', d', hd', h'⟩ := hw
  refine ⟨n * n', d * d', by rw [map_mul]; exact mul_ne_zero hd hd', ?_⟩
  rw [map_mul, map_mul, ← h, ← h']
  ring

lemma isReg_add {z w : E} (hz : IsReg φ ε z) (hw : IsReg φ ε w) : IsReg φ ε (z + w) := by
  obtain ⟨n, d, hd, h⟩ := hz
  obtain ⟨n', d', hd', h'⟩ := hw
  refine ⟨n * d' + n' * d, d * d', by rw [map_mul]; exact mul_ne_zero hd hd', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
  ring

lemma isReg_neg {z : E} (hz : IsReg φ ε z) : IsReg φ ε (-z) := by
  obtain ⟨n, d, hd, h⟩ := hz
  exact ⟨-n, d, hd, by rw [map_neg, ← h]; ring⟩

lemma isReg_zero : IsReg φ ε 0 := ⟨0, 1, by simp, by simp⟩

lemma isReg_one : IsReg φ ε 1 := ⟨1, 1, by simp, by simp⟩

variable (φ ε)

/-- The regular elements: a subring. -/
def regS : Subring E where
  carrier := {z | IsReg φ ε z}
  mul_mem' := isReg_mul
  one_mem' := isReg_one
  add_mem' := isReg_add
  zero_mem' := isReg_zero
  neg_mem' := isReg_neg

lemma mem_regS {z : E} : z ∈ regS φ ε ↔ IsReg φ ε z := Iff.rfl

open Classical in
/-- **The value at the point** (`0` outside the regular elements). -/
noncomputable def πv (z : E) : R :=
  if h : ∃ p : A × A, ε p.2 ≠ 0 ∧ z * φ p.2 = φ p.1 then ε h.choose.1 / ε h.choose.2 else 0

variable {φ ε}
variable (hφ : Function.Injective φ)
include hφ

lemma πv_eq {z : E} {n d : A} (hd : ε d ≠ 0) (h : z * φ d = φ n) : πv φ ε z = ε n / ε d := by
  have hr : ∃ p : A × A, ε p.2 ≠ 0 ∧ z * φ p.2 = φ p.1 := ⟨(n, d), hd, h⟩
  rw [πv, dif_pos hr]
  obtain ⟨hd', h'⟩ := hr.choose_spec
  have key : n * hr.choose.2 = hr.choose.1 * d :=
    hφ (by rw [map_mul, map_mul, ← h, ← h']; ring)
  have := congrArg ε key
  simp only [map_mul] at this
  rw [div_eq_div_iff hd' hd]
  linear_combination -this

lemma πv_of (a : A) : πv φ ε (φ a) = ε a := by
  rw [πv_eq hφ (n := a) (d := 1) (by simp) (by simp), map_one, div_one]

lemma πv_zero : πv φ ε (0 : E) = 0 := by
  rw [← map_zero φ, πv_of hφ, map_zero]

lemma πv_one : πv φ ε (1 : E) = 1 := by
  rw [← map_one φ, πv_of hφ, map_one]

lemma πv_mul {z w : E} (hz : IsReg φ ε z) (hw : IsReg φ ε w) :
    πv φ ε (z * w) = πv φ ε z * πv φ ε w := by
  obtain ⟨n, d, hd, h⟩ := hz
  obtain ⟨n', d', hd', h'⟩ := hw
  rw [πv_eq hφ hd h, πv_eq hφ hd' h', πv_eq hφ (n := n * n') (d := d * d')
    (by rw [map_mul]; exact mul_ne_zero hd hd') (by rw [map_mul, map_mul, ← h, ← h']; ring),
    map_mul, map_mul, mul_div_mul_comm]

lemma πv_add {z w : E} (hz : IsReg φ ε z) (hw : IsReg φ ε w) :
    πv φ ε (z + w) = πv φ ε z + πv φ ε w := by
  obtain ⟨n, d, hd, h⟩ := hz
  obtain ⟨n', d', hd', h'⟩ := hw
  rw [πv_eq hφ hd h, πv_eq hφ hd' h', πv_eq hφ (n := n * d' + n' * d) (d := d * d')
    (by rw [map_mul]; exact mul_ne_zero hd hd')
    (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring), div_add_div _ _ hd hd',
    map_add, map_mul, map_mul, map_mul]
  ring

lemma πv_neg {z : E} (hz : IsReg φ ε z) : πv φ ε (-z) = -πv φ ε z := by
  obtain ⟨n, d, hd, h⟩ := hz
  rw [πv_eq hφ hd h, πv_eq hφ (n := -n) (d := d) hd (by rw [map_neg, ← h]; ring), map_neg,
    neg_div]

/-- **A non-zero value proves a non-zero element.** -/
lemma ne_zero_of_πv {z : E} (h : πv φ ε z ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact h (πv_zero hφ)

/-- **The local ring**: an element with a non-zero value is invertible, the inverse regular. -/
lemma isReg_inv {z : E} (hz : IsReg φ ε z) (h0 : πv φ ε z ≠ 0) :
    IsReg φ ε z⁻¹ ∧ πv φ ε z⁻¹ = (πv φ ε z)⁻¹ := by
  obtain ⟨n, d, hd, h⟩ := hz
  have hv := πv_eq hφ hd h
  have hn : ε n ≠ 0 := by
    intro hn
    rw [hv, hn, zero_div] at h0
    exact h0 rfl
  have hz0 : z ≠ 0 := ne_zero_of_πv hφ h0
  have h2 : z⁻¹ * φ n = φ d := by
    rw [← h]
    field_simp
  exact ⟨⟨d, n, hn, h2⟩, by rw [πv_eq hφ hn h2, hv, inv_div]⟩

variable (φ ε) in
/-- **The value at the point, a ring morphism** on the regular elements. -/
noncomputable def πS : regS φ ε →+* R where
  toFun z := πv φ ε z
  map_one' := πv_one hφ
  map_mul' a b := πv_mul hφ a.2 b.2
  map_zero' := πv_zero hφ
  map_add' a b := πv_add hφ a.2 b.2

lemma πS_apply (z : regS φ ε) : πS φ ε hφ z = πv φ ε z := rfl

lemma isUnit_of_πS (z : regS φ ε) (h : πS φ ε hφ z ≠ 0) : IsUnit z := by
  obtain ⟨hr, -⟩ := isReg_inv hφ z.2 h
  have hz0 : (z : E) ≠ 0 := ne_zero_of_πv hφ h
  refine ⟨⟨z, ⟨(z : E)⁻¹, hr⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    change (z : E) * (z : E)⁻¹ = 1
    exact mul_inv_cancel₀ hz0
  · apply Subtype.ext
    change (z : E)⁻¹ * (z : E) = 1
    exact inv_mul_cancel₀ hz0

/-! ### Polynomials with regular coefficients -/

variable (φ ε) in
/-- `P` has regular coefficients, `p` their values. -/
def P0 (P : E[X]) (p : R[X]) : Prop :=
  ∃ Ps : (regS φ ε)[X], Ps.map (regS φ ε).subtype = P ∧ Ps.map (πS φ ε hφ) = p

lemma P0_add {P Q : E[X]} {p q : R[X]} (hP : P0 φ ε hφ P p) (hQ : P0 φ ε hφ Q q) :
    P0 φ ε hφ (P + Q) (p + q) := by
  obtain ⟨Ps, h1, h2⟩ := hP
  obtain ⟨Qs, h3, h4⟩ := hQ
  exact ⟨Ps + Qs, by rw [Polynomial.map_add, h1, h3], by rw [Polynomial.map_add, h2, h4]⟩

lemma P0_sub {P Q : E[X]} {p q : R[X]} (hP : P0 φ ε hφ P p) (hQ : P0 φ ε hφ Q q) :
    P0 φ ε hφ (P - Q) (p - q) := by
  obtain ⟨Ps, h1, h2⟩ := hP
  obtain ⟨Qs, h3, h4⟩ := hQ
  exact ⟨Ps - Qs, by rw [Polynomial.map_sub, h1, h3], by rw [Polynomial.map_sub, h2, h4]⟩

lemma P0_mul {P Q : E[X]} {p q : R[X]} (hP : P0 φ ε hφ P p) (hQ : P0 φ ε hφ Q q) :
    P0 φ ε hφ (P * Q) (p * q) := by
  obtain ⟨Ps, h1, h2⟩ := hP
  obtain ⟨Qs, h3, h4⟩ := hQ
  exact ⟨Ps * Qs, by rw [Polynomial.map_mul, h1, h3], by rw [Polynomial.map_mul, h2, h4]⟩

lemma P0_C {z : E} (hz : IsReg φ ε z) : P0 φ ε hφ (C z) (C (πv φ ε z)) :=
  ⟨C ⟨z, hz⟩, by rw [map_C]; rfl, by rw [map_C]; rfl⟩

lemma P0_zero : P0 φ ε hφ 0 0 := ⟨0, by simp, by simp⟩

lemma P0_X : P0 φ ε hφ X X := ⟨X, by simp, by simp⟩

lemma P0_pow {P : E[X]} {p : R[X]} (hP : P0 φ ε hφ P p) (n : ℕ) : P0 φ ε hφ (P ^ n) (p ^ n) := by
  obtain ⟨Ps, h1, h2⟩ := hP
  exact ⟨Ps ^ n, by rw [Polynomial.map_pow, h1], by rw [Polynomial.map_pow, h2]⟩

lemma P0_derivative {P : E[X]} {p : R[X]} (hP : P0 φ ε hφ P p) :
    P0 φ ε hφ (derivative P) (derivative p) := by
  obtain ⟨Ps, h1, h2⟩ := hP
  exact ⟨derivative Ps, by rw [← derivative_map, h1], by rw [← derivative_map, h2]⟩

lemma P0_natCast (k : ℕ) : P0 φ ε hφ (k : E[X]) (k : R[X]) := by
  have h := P0_C hφ (isReg_of (φ := φ) (ε := ε) (k : A))
  rw [πv_of hφ] at h
  simpa only [map_natCast] using h

/-- **The transfer of a divisibility to the point**: when `sd` keeps its degree at the point,
`sd ∣ W` over `E` gives `s ∣ w` over `R`. -/
theorem dvd_transfer {sd W : E[X]} {s w : R[X]} (hs : P0 φ ε hφ sd s) (hw : P0 φ ε hφ W w)
    (hdeg : sd.natDegree ≤ s.natDegree) (hs0 : s ≠ 0) (hdvd : sd ∣ W) : s ∣ w := by
  obtain ⟨Ss, hSs, hSπ⟩ := hs
  obtain ⟨Ws, hWs, hWπ⟩ := hw
  have hinj : Function.Injective (regS φ ε).subtype := Subtype.val_injective
  have hnd : Ss.natDegree = sd.natDegree := by rw [← hSs, natDegree_map_eq_of_injective hinj]
  have hle : s.natDegree ≤ Ss.natDegree := by rw [← hSπ]; exact natDegree_map_le
  have hl : πS φ ε hφ Ss.leadingCoeff ≠ 0 := by
    have h1 : s.natDegree = Ss.natDegree := le_antisymm hle (hnd ▸ hdeg)
    have h2 : s.coeff s.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hs0
    rw [h1, ← hSπ, coeff_map] at h2
    exact h2
  obtain ⟨u, hu⟩ := isUnit_of_πS hφ _ hl
  have hmon : (C (↑u⁻¹ : regS φ ε) * Ss).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hU : IsUnit (C ((regS φ ε).subtype (↑u⁻¹ : regS φ ε))) :=
    isUnit_C.mpr ((Units.map (regS φ ε).subtype.toMonoidHom u⁻¹).isUnit)
  have h1 : (C (↑u⁻¹ : regS φ ε) * Ss).map (regS φ ε).subtype ∣ W := by
    rw [Polynomial.map_mul, map_C, hSs]
    exact hU.mul_left_dvd.mpr hdvd
  have h2 : (Ws %ₘ (C (↑u⁻¹ : regS φ ε) * Ss)).map (regS φ ε).subtype = 0 := by
    rw [map_modByMonic _ hmon, hWs]
    exact (modByMonic_eq_zero_iff_dvd (hmon.map _)).mpr h1
  have h3 : Ws %ₘ (C (↑u⁻¹ : regS φ ε) * Ss) = 0 :=
    Polynomial.map_injective _ hinj (by rw [h2, Polynomial.map_zero])
  have h4 := Polynomial.map_dvd (πS φ ε hφ) ((modByMonic_eq_zero_iff_dvd hmon).mp h3)
  rw [hWπ, Polynomial.map_mul, map_C, hSπ] at h4
  exact dvd_trans (dvd_mul_left s _) h4

lemma P0_natDegree_le {P : E[X]} {p : R[X]} (hP : P0 φ ε hφ P p) : p.natDegree ≤ P.natDegree := by
  obtain ⟨Ps, h1, h2⟩ := hP
  have hinj : Function.Injective (regS φ ε).subtype := Subtype.val_injective
  rw [← h2, ← h1, natDegree_map_eq_of_injective hinj]
  exact natDegree_map_le

/-- **The transfer of a coprimality from the point**: when `f` keeps its degree at the point and
the values are coprime, `f` and `g` are coprime (the resultant over the local ring has a non-zero
value, hence is a unit). -/
theorem coprime_transfer {f g : E[X]} {f' g' : R[X]} (hf : P0 φ ε hφ f f') (hg : P0 φ ε hφ g g')
    (hdeg : f.natDegree ≤ f'.natDegree) (hf0 : f' ≠ 0) (hpos : f.natDegree ≠ 0)
    (hc : IsCoprime f' g') : IsCoprime f g := by
  obtain ⟨Fs, hFs, hFπ⟩ := hf
  obtain ⟨Gs, hGs, hGπ⟩ := hg
  have hinj : Function.Injective (regS φ ε).subtype := Subtype.val_injective
  have hnd : Fs.natDegree = f.natDegree := by rw [← hFs, natDegree_map_eq_of_injective hinj]
  have hle : f'.natDegree ≤ Fs.natDegree := by rw [← hFπ]; exact natDegree_map_le
  have hm : f'.natDegree = Fs.natDegree := le_antisymm hle (hnd ▸ hdeg)
  have hgle : g'.natDegree ≤ Gs.natDegree := by rw [← hGπ]; exact natDegree_map_le
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (m := Fs.natDegree)
    (n := Gs.natDegree) Fs Gs le_rfl le_rfl (Or.inl (by rw [hnd]; exact hpos))
  have hres : πS φ ε hφ (resultant Fs Gs Fs.natDegree Gs.natDegree) ≠ 0 := by
    rw [← resultant_map_map, hFπ, hGπ, ← hm]
    obtain ⟨j, hj⟩ : ∃ j, Gs.natDegree = g'.natDegree + j := ⟨_, (Nat.add_sub_cancel' hgle).symm⟩
    rw [hj, resultant_add_right_deg (f := f') (g := g') (m := f'.natDegree)
      (n := g'.natDegree) (k := j) le_rfl]
    refine mul_ne_zero (pow_ne_zero _ ?_) (resultant_ne_zero f' g' hc)
    exact leadingCoeff_ne_zero.mpr hf0
  obtain ⟨u, hu⟩ := isUnit_of_πS hφ _ hres
  have hcop : IsCoprime Fs Gs := ⟨C (↑u⁻¹ : regS φ ε) * p, C (↑u⁻¹ : regS φ ε) * q, by
    calc C (↑u⁻¹ : regS φ ε) * p * Fs + C (↑u⁻¹ : regS φ ε) * q * Gs =
        C (↑u⁻¹ : regS φ ε) * (Fs * p + Gs * q) := by ring
    _ = 1 := by rw [hpq, ← hu, ← C_mul, Units.inv_mul, C_1]⟩
  have := hcop.map (Polynomial.mapRingHom (regS φ ε).subtype)
  simpa [hFs, hGs] using this

/-! ### First-order jets -/

section Jets

variable [Differential E]

variable (φ ε) in
/-- `z`, `z′` regular with values `a`, `b`. -/
def JR (z : E) (a b : R) : Prop :=
  IsReg φ ε z ∧ IsReg φ ε z′ ∧ πv φ ε z = a ∧ πv φ ε z′ = b

lemma JR_add {z w : E} {a b c d : R} (hz : JR φ ε z a b) (hw : JR φ ε w c d) :
    JR φ ε (z + w) (a + c) (b + d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨h5, h6, h7, h8⟩ := hw
  refine ⟨isReg_add h1 h5, ?_, ?_, ?_⟩
  · rw [map_add]; exact isReg_add h2 h6
  · rw [πv_add hφ h1 h5, h3, h7]
  · rw [map_add, πv_add hφ h2 h6, h4, h8]

lemma JR_mul {z w : E} {a b c d : R} (hz : JR φ ε z a b) (hw : JR φ ε w c d) :
    JR φ ε (z * w) (a * c) (a * d + b * c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨h5, h6, h7, h8⟩ := hw
  have hd : (z * w)′ = z * w′ + w * z′ := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  refine ⟨isReg_mul h1 h5, ?_, ?_, ?_⟩
  · rw [hd]; exact isReg_add (isReg_mul h1 h6) (isReg_mul h5 h2)
  · rw [πv_mul hφ h1 h5, h3, h7]
  · rw [hd, πv_add hφ (isReg_mul h1 h6) (isReg_mul h5 h2), πv_mul hφ h1 h6, πv_mul hφ h5 h2, h3,
      h4, h7, h8]
    ring

lemma JR_neg {z : E} {a b : R} (hz : JR φ ε z a b) : JR φ ε (-z) (-a) (-b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨isReg_neg h1, ?_, ?_, ?_⟩
  · rw [map_neg]; exact isReg_neg h2
  · rw [πv_neg hφ h1, h3]
  · rw [map_neg, πv_neg hφ h2, h4]

lemma JR_inv {z : E} {a b : R} (hz : JR φ ε z a b) (ha : a ≠ 0) :
    JR φ ε z⁻¹ a⁻¹ (-(b / a ^ 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨hi, hiv⟩ := isReg_inv hφ h1 (by rw [h3]; exact ha)
  have hd : z⁻¹′ = -(z⁻¹ * z⁻¹ * z′) := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    ring
  refine ⟨hi, ?_, by rw [hiv, h3], ?_⟩
  · rw [hd]; exact isReg_neg (isReg_mul (isReg_mul hi hi) h2)
  · rw [hd, πv_neg hφ (isReg_mul (isReg_mul hi hi) h2), πv_mul hφ (isReg_mul hi hi) h2,
      πv_mul hφ hi hi, hiv, h3, h4]
    field_simp

lemma JR_zero : JR φ ε (0 : E) 0 0 := by
  refine ⟨isReg_zero, ?_, πv_zero hφ, ?_⟩
  · rw [map_zero]; exact isReg_zero
  · rw [map_zero, πv_zero hφ]

lemma JR_const {z : E} (hz : IsReg φ ε z) (hd : z′ = 0) : JR φ ε z (πv φ ε z) 0 :=
  ⟨hz, by rw [hd]; exact isReg_zero, rfl, by rw [hd, πv_zero hφ]⟩

lemma JR_ne_zero {z : E} {a b : R} (hz : JR φ ε z a b) (ha : a ≠ 0) : z ≠ 0 :=
  ne_zero_of_πv hφ (by rw [hz.2.2.1]; exact ha)

end Jets

end Loc

/-! ### Jets, computable -/

section JetOps

variable {R : Type*} [Field R] [DecidableEq R]

/-- Sum of jets. -/
def jAdd (p q : R × R) : R × R := (p.1 + q.1, p.2 + q.2)

/-- Product of jets. -/
def jMul (p q : R × R) : R × R := (p.1 * q.1, p.1 * q.2 + p.2 * q.1)

/-- Inverse of a jet (meaningful when `p.1 ≠ 0`). -/
def jInv (p : R × R) : R × R := (p.1⁻¹, -(p.2 / p.1 ^ 2))

/-- A list of codes evaluated by `f`, all values present. -/
def omap {α β : Type*} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => (f a).bind fun b ↦ (omap f l).bind fun bs ↦ some (b :: bs)

/-- **Horner's rule on jets**: a polynomial of codes (the coefficients by `ej`) at the jet `tj`. -/
def jPoly {α : Type*} (ej : α → Option (R × R)) (tj : R × R) : List α → Option (R × R)
  | [] => some (0, 0)
  | a :: l => (ej a).bind fun p ↦ (jPoly ej tj l).bind fun q ↦ some (jAdd p (jMul tj q))

/-- **A fraction of codes at the jet `tj`**: `none` when the denominator vanishes there. -/
def jFrac {α : Type*} (ej : α → Option (R × R)) (tj : R × R) (q : GFrac α) : Option (R × R) :=
  (jPoly ej tj q.1).bind fun n ↦ (jPoly ej tj q.2).bind fun d ↦
    if d.1 = 0 then none else some (jMul n (jInv d))

lemma omap_forall₂ {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (bs : List β), omap f l = some bs → List.Forall₂ (fun a b ↦ f a = some b) l bs
  | [], bs, h => by
    simp only [omap, Option.some.injEq] at h
    subst h
    exact List.Forall₂.nil
  | a :: l, bs, h => by
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs', hbs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact List.Forall₂.cons hb (omap_forall₂ f l bs' hbs)

end JetOps

/-- Horner's rule in a field. -/
def hornerE {α E : Type*} [Field E] (f : α → E) (t : E) : List α → E
  | [] => 0
  | a :: l => f a + t * hornerE f t l

section JetSpec

variable {A E R : Type*} [CommRing A] [Field E] [Differential E] [Field R] [DecidableEq R]
variable {φ : A →+* E} {ε : A →+* R} (hφ : Function.Injective φ)
include hφ

lemma JR_jMul {z w : E} {p q : R × R} (hz : JR φ ε z p.1 p.2) (hw : JR φ ε w q.1 q.2) :
    JR φ ε (z * w) (jMul p q).1 (jMul p q).2 := JR_mul hφ hz hw

lemma JR_jInv {z : E} {p : R × R} (hz : JR φ ε z p.1 p.2) (h : p.1 ≠ 0) :
    JR φ ε z⁻¹ (jInv p).1 (jInv p).2 := JR_inv hφ hz h

/-- **Horner's rule on jets is correct.** -/
theorem jPoly_spec {α : Type*} (f : α → E) (ej : α → Option (R × R))
    (hej : ∀ c p, ej c = some p → JR φ ε (f c) p.1 p.2) (t : E) (tj : R × R)
    (ht : JR φ ε t tj.1 tj.2) :
    ∀ (l : List α) (p : R × R), jPoly ej tj l = some p → JR φ ε (hornerE f t l) p.1 p.2
  | [], p, h => by
    simp only [jPoly, Option.some.injEq] at h
    subst h
    exact JR_zero hφ
  | a :: l, p, h => by
    obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact JR_add hφ (hej a p1 h1) (JR_mul hφ ht (jPoly_spec f ej hej t tj ht l q h2))

/-- **A fraction of codes on jets is correct.** -/
theorem jFrac_spec {α : Type*} (f : α → E) (ej : α → Option (R × R))
    (hej : ∀ c p, ej c = some p → JR φ ε (f c) p.1 p.2) (t : E) (tj : R × R)
    (ht : JR φ ε t tj.1 tj.2) (q : GFrac α) (p : R × R) (h : jFrac ej tj q = some p) :
    JR φ ε (hornerE f t q.1 / hornerE f t q.2) p.1 p.2 := by
  obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, h2, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd
  obtain rfl := Option.some.inj h
  rw [div_eq_mul_inv]
  exact JR_mul hφ (jPoly_spec hφ f ej hej t tj ht _ n h1)
    (JR_inv hφ (jPoly_spec hφ f ej hej t tj ht _ d h2) hd)

end JetSpec

/-! ### Polynomials from lists -/

/-- The polynomial of a list of elements (constant coefficient first). -/
noncomputable def lpE {E : Type*} [Field E] : List E → E[X]
  | [] => 0
  | z :: l => C z + X * lpE l

section LP

variable {A E R : Type*} [CommRing A] [Field E] [Differential E] [Field R] [DecidableEq R]
variable {φ : A →+* E} {ε : A →+* R} (hφ : Function.Injective φ)

lemma mapCoeffs_lpE : ∀ l : List E, mapCoeffs (lpE l) = lpE (l.map (·′))
  | [] => by simp [lpE]
  | z :: l => by
    rw [lpE, map_add, Derivation.leibniz, mapCoeffs_C, mapCoeffs_X, smul_eq_mul, smul_zero,
      add_zero, mapCoeffs_lpE l, List.map_cons, lpE]

lemma C_mul_lpE (a : E) : ∀ l : List E, C a * lpE l = lpE (l.map (a * ·))
  | [] => by simp [lpE]
  | z :: l => by
    rw [lpE, List.map_cons, lpE, ← C_mul_lpE a l, C_mul]
    ring

include hφ in
/-- **The polynomial of a list of jets.** -/
theorem P0_lpE : ∀ (l : List E) (js : List (R × R)),
    List.Forall₂ (fun z p ↦ JR φ ε z p.1 p.2) l js →
      P0 φ ε hφ (lpE l) (CPoly.toPoly (js.map Prod.fst)) ∧
        P0 φ ε hφ (lpE (l.map (·′))) (CPoly.toPoly (js.map Prod.snd))
  | [], [], _ => ⟨P0_zero hφ, P0_zero hφ⟩
  | z :: l, p :: js, h => by
    obtain ⟨hz, hl⟩ := List.forall₂_cons.mp h
    obtain ⟨ih1, ih2⟩ := P0_lpE l js hl
    obtain ⟨h1, h2, h3, h4⟩ := hz
    refine ⟨?_, ?_⟩
    · have := P0_add hφ (P0_C hφ h1) (P0_mul hφ (P0_X hφ) ih1)
      rw [h3] at this
      simpa [lpE, CPoly.toPoly_cons] using this
    · have := P0_add hφ (P0_C hφ h2) (P0_mul hφ (P0_X hφ) ih2)
      rw [h4] at this
      simpa [lpE, CPoly.toPoly_cons] using this

lemma natDegree_lpE_le : ∀ l : List E, (lpE l).natDegree ≤ l.length - 1
  | [] => by simp [lpE]
  | [z] => by simp [lpE]
  | z :: w :: l => by
    have ih := natDegree_lpE_le (w :: l)
    rw [lpE]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    simp only [natDegree_X, List.length_cons] at ih ⊢
    omega

end LP

/-! ### The remainder at the point, computed in `R` -/

section Rem

variable {R : Type*} [Field R] [DecidableEq R]

/-- **The check of a non-zero remainder** in `R[X]`: `c w = q s + r`, `r ≠ 0`, `deg r < deg s`
(the coefficient of `s` of degree `len s − 1` not zero). -/
def remOK (w s q r : CPoly R) (c : R) : Bool :=
  CPoly.beq (CPoly.smul c w) (CPoly.add (CPoly.mul q s) r) && !CPoly.isZero r &&
    decide (r.length < s.length) && decide (s.getD (s.length - 1) 0 ≠ 0)

lemma degree_toPoly_lt (p : CPoly R) : (CPoly.toPoly p).degree < p.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [CPoly.coeff_toPoly]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by exact_mod_cast hm),
    Option.getD_none]

lemma remOK_not_dvd {w s q r : CPoly R} {c : R} (h : remOK w s q r c = true) :
    ¬CPoly.toPoly s ∣ CPoly.toPoly w := by
  simp only [remOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hr⟩, hlen⟩, hs⟩ := h
  have he := (CPoly.beq_iff _ _).mp hb
  simp only [CPoly.toPoly_smul, CPoly.toPoly_add, CPoly.toPoly_mul] at he
  have hr0 : CPoly.toPoly r ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff r).mpr h0] at hr
    exact Bool.noConfusion hr
  intro hd
  have hdr : CPoly.toPoly s ∣ CPoly.toPoly r := by
    have : CPoly.toPoly r = C c * CPoly.toPoly w - CPoly.toPoly q * CPoly.toPoly s := by
      rw [he]; ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
  have hsd : ((s.length - 1 : ℕ) : WithBot ℕ) ≤ (CPoly.toPoly s).degree :=
    le_degree_of_ne_zero (by rw [CPoly.coeff_toPoly]; exact hs)
  have hlt : (CPoly.toPoly r).degree < (CPoly.toPoly s).degree := by
    refine lt_of_lt_of_le (degree_toPoly_lt r) (le_trans ?_ hsd)
    exact_mod_cast (by omega : r.length ≤ s.length - 1)
  exact hr0 (eq_zero_of_dvd_of_degree_lt hdr hlt)

lemma toPoly_coeff_ne {s : CPoly R} (hs : s.getD (s.length - 1) 0 ≠ 0) :
    s.length - 1 ≤ (CPoly.toPoly s).natDegree ∧ CPoly.toPoly s ≠ 0 := by
  have h : (CPoly.toPoly s).coeff (s.length - 1) ≠ 0 := by rw [CPoly.coeff_toPoly]; exact hs
  exact ⟨le_natDegree_of_ne_zero h, fun h0 ↦ h (by rw [h0, coeff_zero])⟩

/-- **Coprime polynomials over `R`**: the extended Euclidean algorithm ends with a non-zero
constant. -/
def copOK (s p : CPoly R) : Bool :=
  match CPoly.trim (CPoly.egcd s p).1 with
  | [c] => decide (c ≠ 0)
  | _ => false

lemma copOK_spec {s p : CPoly R} (h : copOK s p = true) :
    IsCoprime (CPoly.toPoly s) (CPoly.toPoly p) := by
  have he := CPoly.egcd_spec s p
  unfold copOK at h
  split at h
  · rename_i c hc
    simp only [decide_eq_true_eq] at h
    have hg : CPoly.toPoly (CPoly.egcd s p).1 = C c := by
      rw [← CPoly.toPoly_trim, hc]
      simp
    rw [hg] at he
    refine ⟨C c⁻¹ * CPoly.toPoly (CPoly.egcd s p).2.1, C c⁻¹ * CPoly.toPoly (CPoly.egcd s p).2.2, ?_⟩
    have hcc : C c⁻¹ * C c = (1 : R[X]) := by rw [← C_mul, inv_mul_cancel₀ h, C_1]
    linear_combination (C c⁻¹) * he + hcc
  · cases h

/-- `Xⁿ` as a list. -/
def cXpow (n : ℕ) : CPoly R := List.replicate n 0 ++ [1]

lemma toPoly_cXpow : ∀ n : ℕ, CPoly.toPoly (cXpow (R := R) n) = X ^ n
  | 0 => by simp [cXpow]
  | n + 1 => by
    have : cXpow (R := R) (n + 1) = 0 :: cXpow n := rfl
    rw [this, CPoly.toPoly_cons, toPoly_cXpow n, map_zero, zero_add, pow_succ, mul_comm]

end Rem

end PtEv

end Differential
