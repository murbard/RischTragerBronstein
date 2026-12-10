import RischTragerBronstein.Mixed.Tan4Tower
import RischTragerBronstein.Mixed.Tan4Codes
import RischTragerBronstein.Liouville.StepResidueTestExp

/-!
# The residue at a factor of the denominator, at the top of `C(x)(v)(τ₁)(τ₂)`

* `sqf_of_coprime`: `s` coprime to `s′ = s^κ + η X ∂s` is squarefree.
* **`res_core`**: over a field `F` with `t = exp` transcendental over `F` and no new constants:
  an integrand `B/(Xᵏ sd)` with the identities of `GPoly.nChk` (the Bézout identities modulo
  `sd`, all multiplied by powers of the leading coefficient, and a non-zero pseudo-remainder of
  `T̃ = q² · residueTest r sd` of degree below `deg sd`) has no integral of Liouville form in
  `F(t)`: the residue test fails (`residueTest_step_exponential`).
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace T4

section Core

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

lemma implicitDeriv_apply' (w P : F[X]) :
    implicitDeriv w P = mapCoeffs P + w * derivative P := rfl

/-- A polynomial coprime to its derivative for `t′ = η t` is squarefree. -/
lemma sqf_of_coprime (η : F) (s : F[X])
    (h : IsCoprime (mapCoeffs s + C η * X * derivative s) s) : Squarefree s := by
  intro p hp
  obtain ⟨q, rfl⟩ := hp
  have h1 : p ∣ implicitDeriv (C η * X) (p * (p * q)) := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    exact dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_left (dvd_mul_right p q) _)
  rw [implicitDeriv_apply', ← mul_assoc] at h1
  exact h.isUnit_of_dvd' h1 (dvd_mul_of_dvd_left (dvd_mul_right p p) q)

set_option maxHeartbeats 1600000 in
-- the residue test at the top, from the certificate identities
/-- **The residue test fails, hence no Liouville form.** -/
theorem res_core (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F E))
    (B sd u0 u1 u2 Q0 Q1 Q2 Qr Rm : F[X]) (k e0 e1 e2 er : ℕ) (ℓ c0 c1 c2 : F)
    (hℓ : ℓ ≠ 0) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hX : sd.coeff 0 ≠ 0)
    (h0 : C ℓ ^ e0 * (u0 * (mapCoeffs sd + C η * X * derivative sd) - C c0) = Q0 * sd)
    (h1 : C ℓ ^ e1 * (u1 * X ^ k - C c1) = Q1 * sd)
    (h2 : C ℓ ^ e2 * (u2 * (mapCoeffs sd + C η * X * derivative sd) - C c2 * (u1 * B)) =
      Q2 * sd)
    (hr : C ℓ ^ er * ((C (c2 * c1) * mapCoeffs u2 - C (c2 * c1)′ * u2) * derivative sd -
      C (c2 * c1) * (derivative u2 * mapCoeffs sd)) = Qr * sd + Rm)
    (hdeg : Rm.degree < sd.degree) (hRm : Rm ≠ 0)
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → E) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : E) (hv : v ∈ F⟮t⟯)
    (h : aeval t B / (aeval t sd * t ^ k) =
      ∑ i ∈ s, algebraMap F E (c i) * logDeriv (u i) + v′) : False := by
  set sdp := mapCoeffs sd + C η * X * derivative sd with hsdp
  have hunit : ∀ e : ℕ, IsUnit (C ℓ ^ e) := fun e ↦ (isUnit_C.mpr hℓ.isUnit).pow e
  have hcinv : ∀ a : F, a ≠ 0 → C a⁻¹ * C a = (1 : F[X]) := fun a ha ↦ by
    rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  -- the three congruences without the powers of `ℓ`
  obtain ⟨m0, hm0⟩ : sd ∣ u0 * sdp - C c0 :=
    (IsUnit.dvd_mul_left (hunit e0)).mp ⟨Q0, by rw [h0, mul_comm]⟩
  obtain ⟨m1, hm1⟩ : sd ∣ u1 * X ^ k - C c1 :=
    (IsUnit.dvd_mul_left (hunit e1)).mp ⟨Q1, by rw [h1, mul_comm]⟩
  obtain ⟨m2, hm2⟩ : sd ∣ u2 * sdp - C c2 * (u1 * B) :=
    (IsUnit.dvd_mul_left (hunit e2)).mp ⟨Q2, by rw [h2, mul_comm]⟩
  -- squarefree, `X ∤ sd`
  have hcop : IsCoprime sdp sd :=
    ⟨C c0⁻¹ * u0, C c0⁻¹ * (-m0), by linear_combination (C c0⁻¹) * hm0 + hcinv c0 hc0⟩
  have hsq : Squarefree sd := sqf_of_coprime η sd hcop
  have hXd : ¬X ∣ sd := fun hd ↦ hX (X_dvd_iff.mp hd)
  -- `b`, `r`
  set b := C c1⁻¹ * u1 * B with hb
  set q := c2 * c1 with hq
  have hq0 : q ≠ 0 := mul_ne_zero hc2 hc1
  set r := C q⁻¹ * u2 with hrdef
  have hB : sd ∣ B - b * X ^ k :=
    ⟨-(C c1⁻¹ * B * m1), by linear_combination (-(C c1⁻¹ * B)) * hm1 - B * hcinv c1 hc1⟩
  have hqc : C q⁻¹ * C c2 = C c1⁻¹ := by
    rw [← C_mul, hq]
    congr 1
    field_simp
  have hrr : sd ∣ r * sdp - b :=
    ⟨C q⁻¹ * m2, by
      rw [hrdef, hb]
      linear_combination (C q⁻¹) * hm2 + (u1 * B) * hqc⟩
  -- the residue test
  have hdvd := residueTest_step_exponential t htr η ht hconst s c u hu hc v hv B b sd r k hsq hXd
    hB hrr h
  -- `q² · residueTest r sd = T̃`
  have hmr : mapCoeffs r = C q⁻¹ * mapCoeffs u2 + C (-(q⁻¹ ^ 2) * q′) * u2 := by
    rw [hrdef, Derivation.leibniz, mapCoeffs_C, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [C_mul, C_neg, C_pow]
    ring
  have hdr : derivative r = C q⁻¹ * derivative u2 := by rw [hrdef, derivative_C_mul]
  have hT : C (q ^ 2) * residueTest r sd =
      (C q * mapCoeffs u2 - C q′ * u2) * derivative sd - C q * (derivative u2 * mapCoeffs sd) := by
    have e1 : C (q ^ 2) * C q⁻¹ = C q := by rw [← C_mul]; congr 1; field_simp
    have e2 : C (q ^ 2) * C (-(q⁻¹ ^ 2) * q′) = -C q′ := by
      rw [← C_mul, ← C_neg]; congr 1; field_simp
    rw [residueTest, hmr, hdr]
    linear_combination (mapCoeffs u2 * derivative sd - derivative u2 * mapCoeffs sd) * e1 +
      (u2 * derivative sd) * e2
  have hdT : sd ∣ (C q * mapCoeffs u2 - C q′ * u2) * derivative sd -
      C q * (derivative u2 * mapCoeffs sd) := by
    rw [← hT]
    exact dvd_mul_of_dvd_right hdvd _
  have hdR : sd ∣ Rm := by
    have h3 : Rm = C ℓ ^ er * ((C q * mapCoeffs u2 - C q′ * u2) * derivative sd -
        C q * (derivative u2 * mapCoeffs sd)) - Qr * sd := by
      rw [hq, hr]; ring
    rw [h3]
    exact dvd_sub (dvd_mul_of_dvd_right hdT _) (dvd_mul_left sd Qr)
  exact hRm (eq_zero_of_dvd_of_degree_lt hdR hdeg)

end Core

/-! ### The codes of the tower `R(x)(v)(τ₁)` and of the top variable `τ₂` -/

section Codes

variable {R : Type} [Field R] [DecidableEq R]

open GenAnti GPoly

/-- A rational polynomial in `R`. -/
def castQ (pq : CPoly ℚ) : CPoly R := pq.map fun q ↦ (q : R)

/-- The code of `a₁′` in `R(x)`. -/
def a1d (pq : CPoly ℚ) : GFrac R := (CPoly.deriv (castQ pq), [(O0 R).one])

/-- `v′ = a₁′ v`. -/
def w2 (pq : CPoly ℚ) : GPoly (GFrac R) := [(O1 R).zero, a1d pq]

/-- The operations of `R(x)(v)`. -/
abbrev O2 (pq : CPoly ℚ) : COps (GFrac (GFrac R)) := (O1 R).monomial (w2 pq)

/-- The atoms at the level `R(x)(v)`: `0 ↦ x`, `1 ↦ v`, the others `i`. -/
def at2 (iR : R) : ℕ → GFrac (GFrac R)
  | 0 => lift (O1 R) (tv (O0 R))
  | 1 => tv (O1 R)
  | _ => lift (O1 R) (lift (O0 R) iR)

/-- The code of `(i b)′`, `b` a tree over `x`, `v`, `i` (atom `3`). -/
def etaC (iR : R) (pq : CPoly ℚ) (tb : ME) : GFrac (GFrac R) :=
  (O2 pq).deriv ((ME.mul (.atom 3) tb).comp (O2 pq) (at2 iR))

/-- `τ₁′ = (i b₁)′ τ₁`. -/
def w3 (iR : R) (pq : CPoly ℚ) (tb₁ : ME) : GPoly (GFrac (GFrac R)) :=
  [(O2 pq).zero, etaC iR pq tb₁]

/-- The operations of `R(x)(v)(τ₁)`. -/
abbrev O3 (iR : R) (pq : CPoly ℚ) (tb₁ : ME) : COps (GFrac (GFrac (GFrac R))) :=
  (O2 pq).monomial (w3 iR pq tb₁)

/-- `τ₂′ = (i b₂)′ τ₂`. -/
def w4 (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ : ME) : GPoly (GFrac (GFrac (GFrac R))) :=
  [(O3 iR pq tb₁).zero, lift (O2 pq) (etaC iR pq tb₂)]

/-- The atoms at the level `R(x)(v)(τ₁)`: `2 ↦ τ₁`. -/
def at3 (iR : R) (pq : CPoly ℚ) : ℕ → GFrac (GFrac (GFrac R))
  | 2 => tv (O2 pq)
  | n => lift (O2 pq) (at2 iR n)

/-- A rational constant at the level `R(x)(v)(τ₁)`. -/
def cstC (pq : CPoly ℚ) (r : ℚ) : GFrac (GFrac (GFrac R)) :=
  lift (O2 pq) (lift (O1 R) (lift (O0 R) (r : R)))

/-- The atoms as fractions of polynomials in `τ₂` (atom `4`). -/
def atP (iR : R) (pq : CPoly ℚ) (tb₁ : ME) (n : ℕ) :
    GPoly (GFrac (GFrac (GFrac R))) × GPoly (GFrac (GFrac (GFrac R))) :=
  if n = 4 then ([(O3 iR pq tb₁).zero, (O3 iR pq tb₁).one], [(O3 iR pq tb₁).one])
  else ([at3 iR pq n], [(O3 iR pq tb₁).one])

/-- A rational constant as a fraction. -/
def cstP (iR : R) (pq : CPoly ℚ) (tb₁ : ME) (q : ℚ) :
    GPoly (GFrac (GFrac (GFrac R))) × GPoly (GFrac (GFrac (GFrac R))) :=
  ([cstC pq (q.num : ℚ)], [cstC pq (q.den : ℚ)])

/-- **The reading of the integrand**: `B/D`, polynomials in `τ₂`. -/
def rd4 (iR : R) (pq : CPoly ℚ) (tb₁ : ME) (tf : ME) :
    GPoly (GFrac (GFrac (GFrac R))) × GPoly (GFrac (GFrac (GFrac R))) :=
  rdC (O3 iR pq tb₁) (atP iR pq tb₁) (cstP iR pq tb₁) tf

/-- **The search** of the certificate at the top (not trusted). -/
def nFind4 (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ tf : ME) : NCert (GFrac (GFrac (GFrac R))) :=
  let BD := rd4 iR pq tb₁ tf
  nFind (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) BD.1 BD.2

/-- **The test of a non-constant residue at the top**, for a certificate `cc` (`nFind4`). -/
def nTest (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ tf : ME) (cc : NCert (GFrac (GFrac (GFrac R)))) :
    Bool :=
  let BD := rd4 iR pq tb₁ tf
  nChk (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) BD.1 BD.2 cc

end Codes

/-- The values of the atoms at the level `C(x)(v)`. -/
def g2 {E : Type} (x v κ : E) : ℕ → E
  | 0 => x
  | 1 => v
  | _ => κ

/-- The values of the atoms of the integrand: `0 ↦ x`, `1 ↦ v`, `2 ↦ τ₁`, `4 ↦ τ₂`, else `i`. -/
def g4 {E : Type} (x v t₁ κ t₂ : E) (n : ℕ) : E :=
  if n = 4 then t₂ else if n = 2 then t₁ else g2 x v κ n

section NCore

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

open GenAnti GPoly

lemma toPoly_castQ (pq : CPoly ℚ) :
    CPoly.toPoly (castQ (R := R) pq) = (CPoly.toPoly pq).map (algebraMap ℚ R) := by
  induction pq with
  | nil => simp [castQ, CPoly.toPoly]
  | cons a l ih =>
    have h1 : castQ (R := R) (a :: l) = (a : R) :: castQ l := rfl
    rw [h1, CPoly.toPoly_cons, ih, CPoly.toPoly_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, eq_ratCast]

lemma sem_a1d (ι : R →+* constants E) (x : E) (hx : x′ = 1) (pq : CPoly ℚ) :
    (mod1 ι x hx).sem (a1d pq) = aeval x (CPoly.toPoly (CPoly.deriv pq)) := by
  rw [sem_mod1]
  have h1 : GPoly.toPoly (mod0 ι) [(O0 R).one] = 1 := by simp [mod0, CField.ofHom]
  rw [a1d, h1, map_one, div_one, toPoly_mod0, CPoly.toPoly_deriv, toPoly_castQ,
    derivative_map, Polynomial.map_map, CPoly.toPoly_deriv]
  have h2 : ι.comp (algebraMap ℚ R) = algebraMap ℚ (constants E) := RingHom.ext_rat _ _
  rw [h2, aeval_map_algebraMap]

end NCore

end T4

end Differential
