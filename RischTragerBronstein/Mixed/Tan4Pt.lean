import RischTragerBronstein.Mixed.Tan4HermCore
import RischTragerBronstein.Mixed.Tan4PtEval

/-!
# The residue certificate read at a point (a119)

The certificate `nChk`/`nChkS` of a110/a114 proves that the residue of `B/(c τᵏ sd)` at `sd` is
not constant by exact identities of large codes (the residue polynomial `u₂` by Cramer's rule and
the pseudo-remainder of `T̃`): `47` s for `x/(2 + cos(eˣ) cos x)²`. Here no identity of codes is
checked beyond the Hermite chains; everything else is read at a point of `ℚ(i)³`:

* **`res_coreQ`**: with `b`, `r` abstract (`Xᵏ b ≡ B`, `r D(sd) ≡ b`, by `IsCoprime`), a Liouville
  form gives `sd ∣ W₃`, `W₃ = Xᵏ⁺¹ δB D(sd) + k Xᵏ sd^κ B D(sd) − Xᵏ⁺¹ B δ(D(sd))`,
  `δP = P^κ ∂sd − ∂P sd^κ`, `D(sd) = sd^κ + η X ∂sd` (the residue test of `r` times `D(sd)²`,
  reduced modulo `sd`): first derivatives of the coefficients of `B`, two of `sd`, one of `η`;
* **`models3J`**: the model of `R(x)(v)(τ₁)` of `models3` with the jets of its codes at the point
  (`ej3`, values and first derivatives, computed by Horner's rule; `JR` in the local ring of the
  point, `phi3` injective by the transcendence of `x`, `v`, `τ₁`);
* `ptW` (the check, computed in `R = ℚ(i)`): the jets of the coefficients; `sd` and `D(sd)` coprime
  at the point (`copOK`) ⇒ coprime (`coprime_transfer`: the resultant over the local ring is a
  unit), so `sd` is squarefree; `W₃` at the point (`W3C`) with a non-zero remainder modulo `sd`
  at the point (`remOK`) ⇒ `sd ∤ W₃` (`dvd_transfer`);
* `hTestP` (the Hermite chains of a114, then `ptW` on the last remainder) ⇒ **`hCoreP`** ⇒
  **`t4_notP`**.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace T4

open GenAnti GPoly PtEv

/-! ### The residue test modulo `sd` without the residue polynomial -/

section W3

variable {F : Type*} [Field F] [Differential F]

/-- `δP = P^κ ∂sd − ∂P sd^κ` (the residue test is `δ r`). -/
noncomputable def dlt (sd P : F[X]) : F[X] := mapCoeffs P * derivative sd - derivative P * mapCoeffs sd

/-- `D(sd) = sd^κ + η X ∂sd` for `t′ = η t`. -/
noncomputable def sdpF (sd : F[X]) (η : F) : F[X] := mapCoeffs sd + C η * X * derivative sd

/-- **`W₃`**: `Xᴷ⁺¹ (δb D(sd) − b δD(sd))` modulo `sd`, with `Xᴷ b ≡ B` (the residue test of
`r ≡ b / D(sd)` multiplied by `D(sd)²`): first and second derivatives of `sd`, first of `B`. -/
noncomputable def W3 (B sd : F[X]) (η : F) (k : ℕ) : F[X] :=
  X ^ (k + 1) * dlt sd B * sdpF sd η + (k : F[X]) * X ^ k * mapCoeffs sd * B * sdpF sd η -
    X ^ (k + 1) * B * dlt sd (sdpF sd η)

lemma sdpF_map {F' : Type*} [Field F'] [Differential F'] (j : F →+* F')
    (hj : ∀ a : F, j a′ = (j a)′) (sd : F[X]) (η : F) :
    (sdpF sd η).map j = sdpF (sd.map j) (j η) := by
  simp only [sdpF, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    mapCoeffs_map j hj, derivative_map]

lemma W3_map {F' : Type*} [Field F'] [Differential F'] (j : F →+* F')
    (hj : ∀ a : F, j a′ = (j a)′) (B sd : F[X]) (η : F) (k : ℕ) :
    (W3 B sd η k).map j = W3 (B.map j) (sd.map j) (j η) k := by
  simp only [W3, dlt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_natCast, mapCoeffs_map j hj,
    ← derivative_map, sdpF_map j hj]

lemma mapCoeffs_derivative (P : F[X]) : mapCoeffs (derivative P) = derivative (mapCoeffs P) := by
  ext n
  rw [coeff_mapCoeffs, coeff_derivative, coeff_derivative, coeff_mapCoeffs, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  have h : ((n : F) + 1)′ = 0 := by
    rw [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
  rw [h, mul_zero, zero_add, mul_comm]

lemma mapCoeffs_sdpF (sd : F[X]) (η : F) : mapCoeffs (sdpF sd η) =
    mapCoeffs (mapCoeffs sd) + C η′ * X * derivative sd + C η * X * derivative (mapCoeffs sd) := by
  rw [sdpF, map_add, Derivation.leibniz, Derivation.leibniz, mapCoeffs_C, mapCoeffs_X,
    mapCoeffs_derivative]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

end W3

section CoreQ

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

lemma dlt_mul (sd P Q : F[X]) : dlt sd (P * Q) = dlt sd P * Q + P * dlt sd Q := by
  simp only [dlt, Derivation.leibniz, derivative_mul, smul_eq_mul]
  ring

lemma dlt_sub (sd P Q : F[X]) : dlt sd (P - Q) = dlt sd P - dlt sd Q := by
  simp only [dlt, map_sub, derivative_sub]
  ring

lemma dlt_add (sd P Q : F[X]) : dlt sd (P + Q) = dlt sd P + dlt sd Q := by
  simp only [dlt, map_add, derivative_add]
  ring

lemma dlt_self (sd : F[X]) : dlt sd sd = 0 := by
  simp only [dlt]
  ring

lemma X_dlt_pow (sd : F[X]) (k : ℕ) :
    X * dlt sd (X ^ k) = -((k : F[X]) * X ^ k * mapCoeffs sd) := by
  have h1 : mapCoeffs (X ^ k : F[X]) = 0 := by
    simp [Derivation.leibniz_pow, mapCoeffs_X]
  rw [dlt, h1, zero_mul, zero_sub, derivative_X_pow]
  cases k with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ, map_natCast]
    ring

set_option maxHeartbeats 1600000 in
-- the abstract `b`, `r`, the residue test, then the reduction modulo `sd`
/-- **The residue test fails, read without the residue polynomial**: `B / (c τᵏ sd)` with `sd`
coprime to `D(sd)`, `sd(0) ≠ 0`, and `sd ∤ W₃` has no Liouville form. -/
theorem res_coreQ (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F E))
    (B sd : F[X]) (k : ℕ) (c : F) (hc : c ≠ 0) (hX : sd.coeff 0 ≠ 0)
    (hcop : IsCoprime (sdpF sd η) sd)
    (hW : ¬sd ∣ W3 (C c⁻¹ * B) sd η k)
    {ι : Type*} (s : Finset ι) (cs : ι → F) (u : ι → E) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hcs : ∀ i ∈ s, (cs i)′ = 0) (v : E) (hv : v ∈ F⟮t⟯)
    (h : aeval t B / (algebraMap F E c * (aeval t sd * t ^ k)) =
      ∑ i ∈ s, algebraMap F E (cs i) * logDeriv (u i) + v′) : False := by
  apply hW
  set sdp := sdpF sd η with hsdp
  have hsq : Squarefree sd := sqf_of_coprime η sd hcop
  have hXd : ¬X ∣ sd := fun hd ↦ hX (X_dvd_iff.mp hd)
  have hXc : IsCoprime (X ^ k) sd := ((irreducible_X.coprime_iff_not_dvd).mpr hXd).pow_left
  obtain ⟨a1, m1, hbez⟩ := hXc
  obtain ⟨a0, m0', hbez0⟩ := hcop
  set Bt := C c⁻¹ * B with hBt
  set b := a1 * Bt with hb
  set mB := m1 * Bt with hmB
  have hB : sd ∣ Bt - b * X ^ k := ⟨mB, by rw [hb, hmB]; linear_combination (-Bt) * hbez⟩
  set r := a0 * b with hr
  set m := -(m0' * b) with hm
  have H3 : r * sdp = b + sd * m := by rw [hr, hm]; linear_combination b * hbez0
  have hrr : sd ∣ r * sdp - b := ⟨m, by rw [H3]; ring⟩
  have h' : aeval t Bt / (aeval t sd * t ^ k) =
      ∑ i ∈ s, algebraMap F E (cs i) * logDeriv (u i) + v′ := by
    have hc' : algebraMap F E c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc
    rw [← h, hBt, map_mul, aeval_C, map_inv₀, div_mul_eq_div_div_swap]
    field_simp
  obtain ⟨Z0, hZ0⟩ := residueTest_step_exponential t htr η ht hconst s cs u hu hcs v hv Bt b sd r
    k hsq hXd hB hrr h'
  have H1 : dlt sd r = sd * Z0 := hZ0
  have H2 : dlt sd r * sdp + r * dlt sd sdp = dlt sd b + sd * dlt sd m := by
    have := congrArg (dlt sd) H3
    rw [dlt_mul sd r sdp, dlt_add, dlt_mul sd sd m, dlt_self, zero_mul, zero_add] at this
    exact this
  have H4 : X ^ k * b = Bt - sd * mB := by
    rw [hb, hmB]
    linear_combination Bt * hbez
  have H5 : dlt sd (X ^ k) * b + X ^ k * dlt sd b = dlt sd Bt - sd * dlt sd mB := by
    have := congrArg (dlt sd) H4
    rw [dlt_mul sd (X ^ k) b, dlt_sub, dlt_mul sd sd mB, dlt_self, zero_mul, zero_add] at this
    exact this
  have H6 := X_dlt_pow sd k
  refine ⟨X ^ (2 * k + 1) * (Z0 * sdp ^ 2 + m * dlt sd sdp - dlt sd m * sdp) +
    X ^ (k + 1) * dlt sd mB * sdp - X ^ (k + 1) * mB * dlt sd sdp +
    (k : F[X]) * X ^ k * mapCoeffs sd * mB * sdp, ?_⟩
  rw [W3, ← hsdp]
  linear_combination (-(X ^ (k + 1) * sdp)) * H5 +
    (X ^ (k + 1) * dlt sd sdp - (k : F[X]) * X ^ k * mapCoeffs sd * sdp) * H4 +
    (sdp * X ^ k * b) * H6 + (-(X ^ (2 * k + 1) * sdp)) * H2 +
    (X ^ (2 * k + 1) * dlt sd sdp) * H3 + (X ^ (2 * k + 1) * sdp ^ 2) * H1

end CoreQ

/-! ### `W₃` at the point -/

section W3R

variable {R : Type*} [Field R] [DecidableEq R]

/-- `W₃` from the values at the point (`b₀ = B`, `b₁ = B^κ`, `s₀ = sd`, `s₁ = sd^κ`,
`s₂ = sd^κκ`, `e₀ = η`, `e₁ = η′` at the point). -/
noncomputable def W3R (b0 b1 s0 s1 s2 : R[X]) (e0 e1 : R) (k : ℕ) : R[X] :=
  X ^ (k + 1) * (b1 * derivative s0 - derivative b0 * s1) * (s1 + C e0 * X * derivative s0) +
    (k : R[X]) * X ^ k * s1 * b0 * (s1 + C e0 * X * derivative s0) -
    X ^ (k + 1) * b0 * ((s2 + C e1 * X * derivative s0 + C e0 * X * derivative s1) *
      derivative s0 - derivative (s1 + C e0 * X * derivative s0) * s1)

/-- `D(sd)` at the point, computed. -/
def sdpC (s0 s1 : CPoly R) (e0 : R) : CPoly R :=
  CPoly.add s1 (CPoly.mul (CPoly.smul e0 [0, 1]) (CPoly.deriv s0))

/-- `W₃` at the point, computed. -/
def W3C (b0 b1 s0 s1 s2 : CPoly R) (e0 e1 : R) (k : ℕ) : CPoly R :=
  CPoly.sub
    (CPoly.add
      (CPoly.mul (CPoly.mul (cXpow (k + 1))
        (CPoly.sub (CPoly.mul b1 (CPoly.deriv s0)) (CPoly.mul (CPoly.deriv b0) s1)))
        (sdpC s0 s1 e0))
      (CPoly.smul (k : R) (CPoly.mul (CPoly.mul (CPoly.mul (cXpow k) s1) b0) (sdpC s0 s1 e0))))
    (CPoly.mul (CPoly.mul (cXpow (k + 1)) b0)
      (CPoly.sub
        (CPoly.mul (CPoly.add (CPoly.add s2 (CPoly.mul (CPoly.smul e1 [0, 1]) (CPoly.deriv s0)))
          (CPoly.mul (CPoly.smul e0 [0, 1]) (CPoly.deriv s1))) (CPoly.deriv s0))
        (CPoly.mul (CPoly.deriv (sdpC s0 s1 e0)) s1)))

lemma toPoly_sdpC (s0 s1 : CPoly R) (e0 : R) :
    CPoly.toPoly (sdpC s0 s1 e0) =
      CPoly.toPoly s1 + C e0 * X * derivative (CPoly.toPoly s0) := by
  simp only [sdpC, CPoly.toPoly_add, CPoly.toPoly_mul, CPoly.toPoly_smul, CPoly.toPoly_deriv,
    CPoly.toPoly_cons, CPoly.toPoly_nil]
  simp

lemma toPoly_W3C (b0 b1 s0 s1 s2 : CPoly R) (e0 e1 : R) (k : ℕ) :
    CPoly.toPoly (W3C b0 b1 s0 s1 s2 e0 e1 k) =
      W3R (CPoly.toPoly b0) (CPoly.toPoly b1) (CPoly.toPoly s0) (CPoly.toPoly s1)
        (CPoly.toPoly s2) e0 e1 k := by
  simp only [W3C, W3R, CPoly.toPoly_add, CPoly.toPoly_mul, CPoly.toPoly_smul, CPoly.toPoly_sub,
    CPoly.toPoly_deriv, toPoly_cXpow, toPoly_sdpC, CPoly.toPoly_cons, CPoly.toPoly_nil,
    map_natCast]
  simp only [map_zero, zero_add, mul_zero, add_zero, map_one, mul_one, derivative_add,
    derivative_mul, derivative_C, derivative_X]
  ring

variable {A E : Type*} [CommRing A] [Field E] [Differential E]
variable {φ : A →+* E} {ε : A →+* R} (hφ : Function.Injective φ)
include hφ

lemma P0_sdpF {sd : E[X]} {η : E} {s0 s1 : R[X]} {e0 e1 : R} (hs0 : P0 φ ε hφ sd s0)
    (hs1 : P0 φ ε hφ (mapCoeffs sd) s1) (he : JR φ ε η e0 e1) :
    P0 φ ε hφ (sdpF sd η) (s1 + C e0 * X * derivative s0) := by
  have hc0 : P0 φ ε hφ (C η) (C e0) := by
    have := P0_C hφ he.1
    rwa [he.2.2.1] at this
  exact P0_add hφ hs1 (P0_mul hφ (P0_mul hφ hc0 (P0_X hφ)) (P0_derivative hφ hs0))

/-- **`W₃` at the point is the value of `W₃`.** -/
lemma P0_W3 {B sd : E[X]} {η : E} {b0 b1 s0 s1 s2 : R[X]} {e0 e1 : R}
    (hB0 : P0 φ ε hφ B b0) (hB1 : P0 φ ε hφ (mapCoeffs B) b1) (hs0 : P0 φ ε hφ sd s0)
    (hs1 : P0 φ ε hφ (mapCoeffs sd) s1) (hs2 : P0 φ ε hφ (mapCoeffs (mapCoeffs sd)) s2)
    (he : JR φ ε η e0 e1) (k : ℕ) :
    P0 φ ε hφ (W3 B sd η k) (W3R b0 b1 s0 s1 s2 e0 e1 k) := by
  have hc0 : P0 φ ε hφ (C η) (C e0) := by
    have := P0_C hφ he.1
    rwa [he.2.2.1] at this
  have hc1 : P0 φ ε hφ (C η′) (C e1) := by
    have := P0_C hφ he.2.1
    rwa [he.2.2.2] at this
  have hX := P0_X (φ := φ) (ε := ε) hφ
  have hP := P0_sdpF hφ hs0 hs1 he
  have hPk : P0 φ ε hφ (mapCoeffs (sdpF sd η))
      (s2 + C e1 * X * derivative s0 + C e0 * X * derivative s1) := by
    rw [mapCoeffs_sdpF]
    exact P0_add hφ (P0_add hφ hs2 (P0_mul hφ (P0_mul hφ hc1 hX) (P0_derivative hφ hs0)))
      (P0_mul hφ (P0_mul hφ hc0 hX) (P0_derivative hφ hs1))
  unfold W3 dlt W3R
  exact P0_sub hφ
    (P0_add hφ (P0_mul hφ (P0_mul hφ (P0_pow hφ hX _)
        (P0_sub hφ (P0_mul hφ hB1 (P0_derivative hφ hs0)) (P0_mul hφ (P0_derivative hφ hB0) hs1)))
        hP)
      (P0_mul hφ (P0_mul hφ (P0_mul hφ (P0_mul hφ (P0_natCast hφ k) (P0_pow hφ hX k)) hs1) hB0)
        hP))
    (P0_mul hφ (P0_mul hφ (P0_pow hφ hX _) hB0)
      (P0_sub hφ (P0_mul hφ hPk (P0_derivative hφ hs0)) (P0_mul hφ (P0_derivative hφ hP) hs1)))

end W3R

/-! ### The jets of the codes of `R(x)(v)(τ₁)` -/

section Jets

variable {R : Type} [Field R] [DecidableEq R]

/-- Constants: derivative `0`. -/
def ej0 (r : R) : Option (R × R) := some (r, 0)

/-- `R(x)`, `x = (x₀, 1)`. -/
def ej1 (x0 : R) : GFrac R → Option (R × R) := jFrac ej0 (x0, 1)

/-- `R(x)(v)`, `v` the jet `vj`. -/
def ej2 (x0 : R) (vj : R × R) : GFrac (GFrac R) → Option (R × R) := jFrac (ej1 x0) vj

/-- `R(x)(v)(τ₁)`, `v`, `τ₁` the jets `vt`. -/
def ej3 (x0 : R) (vt : (R × R) × (R × R)) : GFrac (GFrac (GFrac R)) → Option (R × R) :=
  jFrac (ej2 x0 vt.1) vt.2

/-- **The jets of `v` and `τ₁` at the point**: `v′ = a₁′ v`, `τ₁′ = η₁ τ₁`. -/
def tj3 (iR : R) (pq : CPoly ℚ) (tb₁ : ME) (x0 v0 t0 : R) : Option ((R × R) × (R × R)) :=
  (ej1 x0 (a1d pq)).bind fun a ↦
    (ej2 x0 (v0, a.1 * v0) (etaC iR pq tb₁)).bind fun η ↦ some ((v0, a.1 * v0), (t0, η.1 * t0))

end Jets

section Tower

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

/-- `R[x][v][τ₁] → E`. -/
noncomputable def phi3 (ι : R →+* constants E) (x v t₁ : E) : R[X][X][X] →+* E :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom ((algebraMap (constants E) E).comp ι) x) v) t₁

/-- The evaluation at the point `(x₀, v₀, t₀)`. -/
noncomputable def eps3 (x0 v0 t0 : R) : R[X][X][X] →+* R :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (RingHom.id R) x0) v0) t0

lemma inj_eval₂ {A K' : Type*} [CommRing A] [Field K'] [Algebra K' E] (ψ : A →+* K')
    (hψ : Function.Injective ψ) (t : E) (htr : Transcendental K' t) :
    Function.Injective (eval₂RingHom ((algebraMap K' E).comp ψ) t) := by
  intro P Q h
  apply Polynomial.map_injective ψ hψ
  apply transcendental_iff_injective.mp htr
  simp only [coe_eval₂RingHom] at h
  rw [aeval_def, aeval_def, eval₂_map, eval₂_map]
  exact h

/-- **`x`, `v`, `τ₁` are algebraically independent**: `phi3` is injective. -/
theorem phi3_inj (ι : R →+* constants E) (x v t₁ : E) (hx : x′ = 1)
    (htrv : Transcendental (Fl x []) v) (htr1 : Transcendental (Fl x [v]) t₁) :
    Function.Injective (phi3 ι x v t₁) := by
  have htx : Transcendental (constants E) x :=
    transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
  set φ1 := eval₂RingHom ((algebraMap (constants E) E).comp ι) x with hφ1
  have h1 : Function.Injective φ1 := inj_eval₂ ι ι.injective x htx
  have hm1 : ∀ P, φ1 P ∈ Fl x [] := fun P ↦ by
    rw [hφ1, coe_eval₂RingHom, ← eval₂_map, ← aeval_def]
    exact aeval_mem_Fl x [] _
  set ψ1 : R[X] →+* Fl x [] := φ1.codRestrict (Fl x []) hm1 with hψ1
  have hi1 : Function.Injective ψ1 := fun a b h ↦ h1 (congrArg Subtype.val h)
  have e1 : (algebraMap (Fl x []) E).comp ψ1 = φ1 := RingHom.ext fun _ ↦ rfl
  set φ2 := eval₂RingHom φ1 v with hφ2
  have h2 : Function.Injective φ2 := by
    rw [hφ2, ← e1]
    exact inj_eval₂ ψ1 hi1 v htrv
  have hm2 : ∀ P, φ2 P ∈ Fl x [v] := fun P ↦ by
    rw [hφ2, coe_eval₂RingHom, eval₂_eq_eval_map]
    exact eval_mem_of_coeff (Fl x [v]) _ (fun i ↦ by
      rw [coeff_map]
      exact (le_sup_left : Fl x [] ≤ Fl x [] ⊔ (constants E)⟮v⟯) (hm1 _))
      (mem_Fl_of_mem x [v] (List.mem_singleton_self _))
  set ψ2 : R[X][X] →+* Fl x [v] := φ2.codRestrict (Fl x [v]) hm2 with hψ2
  have hi2 : Function.Injective ψ2 := fun a b h ↦ h2 (congrArg Subtype.val h)
  have e2 : (algebraMap (Fl x [v]) E).comp ψ2 = φ2 := RingHom.ext fun _ ↦ rfl
  show Function.Injective (eval₂RingHom φ2 t₁)
  rw [← e2]
  exact inj_eval₂ ψ2 hi2 t₁ htr1

lemma phi3_x (ι : R →+* constants E) (x v t₁ : E) : phi3 ι x v t₁ (C (C X)) = x := by
  simp [phi3]

lemma phi3_v (ι : R →+* constants E) (x v t₁ : E) : phi3 ι x v t₁ (C X) = v := by
  simp [phi3]

lemma phi3_t (ι : R →+* constants E) (x v t₁ : E) : phi3 ι x v t₁ X = t₁ := by
  simp [phi3]

lemma phi3_c (ι : R →+* constants E) (x v t₁ : E) (r : R) :
    phi3 ι x v t₁ (C (C (C r))) = ((ι r : constants E) : E) := by
  simp [phi3]
  rfl

lemma eps3_x (x0 v0 t0 : R) : eps3 x0 v0 t0 (C (C X)) = x0 := by simp [eps3]

lemma eps3_v (x0 v0 t0 : R) : eps3 x0 v0 t0 (C X) = v0 := by simp [eps3]

lemma eps3_t (x0 v0 t0 : R) : eps3 x0 v0 t0 X = t0 := by simp [eps3]

lemma eps3_c (x0 v0 t0 : R) (r : R) : eps3 x0 v0 t0 (C (C (C r))) = r := by simp [eps3]

lemma eval_toPoly_horner {α K : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (t : K) : ∀ p : GPoly α, (GPoly.toPoly M p).eval t = hornerE M.sem t p
  | [] => by simp [hornerE]
  | a :: p => by
    rw [GPoly.toPoly_cons, eval_add, eval_C, eval_mul, eval_X, eval_toPoly_horner M t p,
      hornerE]

lemma aeval_mod0_horner (ι : R →+* constants E) (x : E) : ∀ l : List R,
    aeval x (GPoly.toPoly (mod0 ι) l) = hornerE (fun r ↦ ((ι r : constants E) : E)) x l
  | [] => by simp [hornerE]
  | a :: l => by
    rw [GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X, aeval_mod0_horner ι x l,
      hornerE]
    rfl

set_option maxHeartbeats 3200000 in
-- three steps of `stepMod`, as `models3`, with the jets of the codes at every level
/-- **The models of `models3`, with the jets of their codes at a point**: for every point
`(x₀, v₀, t₀)` whose jets of `v`, `τ₁` exist (`tj3`), a code whose jet `ej3` exists is regular
at the point with that jet (`JR`, in the local ring of `phi3`/`eps3`). -/
theorem models3J (ι : R →+* constants E) (iR : R) (x κ : E) (hx : x′ = 1)
    (hι : ((ι iR : constants E) : E) = κ)
    (pq : CPoly ℚ) (v : E) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (t₁ : E) (tb₁ : ME) (ht₁ : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁)
    (htrv : Transcendental (Fl x []) v) (htr1 : Transcendental (Fl x [v]) t₁) :
    ∃ M : CField (GFrac (GFrac (GFrac R))) E (O3 iR pq tb₁),
      (∀ c, M.sem c ∈ Fl x [t₁, v]) ∧
      (∀ n, M.sem (at3 iR pq n) = if n = 2 then t₁ else g2 x v κ n) ∧
      (∀ r : ℚ, M.sem (cstC pq r) = (r : E)) ∧
      (∀ tb : ME, M.sem (lift (O2 pq) (etaC iR pq tb)) = (κ * tb.ev (g2 x v κ))′) ∧
      ∃ hφ : Function.Injective (phi3 ι x v t₁),
      ∀ (x0 v0 t0 : R) (vt : (R × R) × (R × R)), tj3 iR pq tb₁ x0 v0 t0 = some vt →
        ∀ c p, ej3 x0 vt c = some p →
          JR (phi3 ι x v t₁) (eps3 x0 v0 t0) (M.sem c) p.1 p.2 := by
  set M1 := mod1 ι x hx with hM1
  have hT1 : ∀ c, M1.sem c ∈ Fl x [] := mem_mod1 ι x hx
  have ht2 : v′ = (GPoly.toPoly M1 (w2 (R := R) pq)).eval v := by
    rw [w2, toPoly_two, M1.sem_zero, hM1, sem_a1d, hv]
    ring
  have htr2 := htr_of M1 (Fl x []) hT1 htrv
  set M2 := stepMod M1 (w2 (R := R) pq) v ht2 htr2 with hM2
  have hT2 : ∀ c, M2.sem c ∈ Fl x [v] :=
    mem_stepMod M1 _ v ht2 htr2 (Fl x []) (Fl x [v]) hT1 le_sup_left
      (mem_Fl_of_mem x [v] (List.mem_singleton_self _))
  have hat2 : ∀ n, M2.sem (at2 iR n) = g2 x v κ n := by
    intro n
    match n with
    | 0 =>
      rw [at2, hM2, sem_lift, hM1, sem_mod1_tv]
      rfl
    | 1 =>
      rw [at2, hM2, sem_tv]
      rfl
    | n + 2 =>
      have h2 : at2 iR (n + 2) = lift (O1 R) (lift (O0 R) iR) := rfl
      rw [h2, hM2, sem_lift, hM1, sem_mod1_lift, ← hι]
      rfl
  have hη : ∀ tb : ME, M2.sem (etaC iR pq tb) = (κ * tb.ev (g2 x v κ))′ := by
    intro tb
    rw [etaC, M2.sem_deriv, sem_comp M2 (at2 iR) (g2 x v κ) hat2]
    rfl
  have ht3 : t₁′ = (GPoly.toPoly M2 (w3 iR pq tb₁)).eval t₁ := by
    rw [w3, toPoly_two, M2.sem_zero, hη, ht₁]
    ring
  have htr3 := htr_of M2 (Fl x [v]) hT2 htr1
  set M3 := stepMod M2 (w3 iR pq tb₁) t₁ ht3 htr3 with hM3
  have hT3 : ∀ c, M3.sem c ∈ Fl x [t₁, v] :=
    mem_stepMod M2 _ t₁ ht3 htr3 (Fl x [v]) (Fl x [t₁, v]) hT2 le_sup_left
      (mem_Fl_of_mem x [t₁, v] (List.mem_cons_self))
  have hφ := phi3_inj ι x v t₁ hx htrv htr1
  refine ⟨M3, hT3, ?_, ?_, ?_, hφ, ?_⟩
  · intro n
    by_cases h2 : n = 2
    · subst h2
      rw [at3, hM3, sem_tv]
      rfl
    · rw [if_neg h2]
      have : at3 iR pq n = lift (O2 pq) (at2 iR n) := by
        unfold at3
        split
        · exact absurd rfl h2
        · rfl
      rw [this, hM3, sem_lift, hat2]
  · intro r
    rw [cstC, hM3, sem_lift, hM2, sem_lift, hM1, sem_mod1_lift, map_ratCast]
    rfl
  · intro tb
    rw [hM3, sem_lift, hη]
  -- the jets
  intro x0 v0 t0 vt hvt
  set φ := phi3 ι x v t₁ with hφdef
  set ε := eps3 (R := R) x0 v0 t0 with hεdef
  obtain ⟨a, ha, hvt⟩ := Option.bind_eq_some_iff.mp hvt
  obtain ⟨η, hηj, hvt⟩ := Option.bind_eq_some_iff.mp hvt
  obtain rfl := Option.some.inj hvt
  have hj0 : ∀ r p, ej0 r = some p → JR φ ε ((ι r : constants E) : E) p.1 p.2 := by
    intro r p h
    obtain rfl := Option.some.inj h
    have hr : IsReg φ ε ((ι r : constants E) : E) := by
      rw [← phi3_c ι x v t₁ r]
      exact isReg_of _
    have := JR_const hφ hr (ι r).2
    rwa [show πv φ ε ((ι r : constants E) : E) = r by
      rw [← phi3_c ι x v t₁ r, πv_of hφ, eps3_c]] at this
  have hJx : JR φ ε x x0 1 := by
    have hr : IsReg φ ε x := by rw [← phi3_x ι x v t₁]; exact isReg_of _
    refine ⟨hr, by rw [hx]; exact isReg_one, ?_, by rw [hx, πv_one hφ]⟩
    rw [← phi3_x ι x v t₁, πv_of hφ, eps3_x]
  have hj1 : ∀ q p, ej1 x0 q = some p → JR φ ε (M1.sem q) p.1 p.2 := by
    intro q p h
    rw [hM1, sem_mod1, aeval_mod0_horner, aeval_mod0_horner]
    exact jFrac_spec hφ _ ej0 hj0 x (x0, 1) hJx q p h
  have hJa := hj1 _ _ ha
  have hJv : JR φ ε v v0 (a.1 * v0) := by
    have hr : IsReg φ ε v := by rw [← phi3_v ι x v t₁]; exact isReg_of _
    have hv' : v′ = M1.sem (a1d pq) * v := by rw [hM1, sem_a1d, hv]
    have hπv : πv φ ε v = v0 := by rw [← phi3_v ι x v t₁, πv_of hφ, eps3_v]
    refine ⟨hr, by rw [hv']; exact isReg_mul hJa.1 hr, hπv, ?_⟩
    rw [hv', πv_mul hφ hJa.1 hr, hJa.2.2.1, hπv]
  have hj2 : ∀ q p, ej2 x0 (v0, a.1 * v0) q = some p → JR φ ε (M2.sem q) p.1 p.2 := by
    intro q p h
    rw [hM2, sem_stepMod, eval_toPoly_horner, eval_toPoly_horner]
    exact jFrac_spec hφ _ (ej1 x0) hj1 v _ hJv q p h
  have hJη := hj2 _ _ hηj
  have hJt : JR φ ε t₁ t0 (η.1 * t0) := by
    have hr : IsReg φ ε t₁ := by rw [← phi3_t ι x v t₁]; exact isReg_of _
    have ht' : t₁′ = M2.sem (etaC iR pq tb₁) * t₁ := by rw [hη, ht₁]
    have hπt : πv φ ε t₁ = t0 := by rw [← phi3_t ι x v t₁, πv_of hφ, eps3_t]
    refine ⟨hr, by rw [ht']; exact isReg_mul hJη.1 hr, hπt, ?_⟩
    rw [ht', πv_mul hφ hJη.1 hr, hJη.2.2.1, hπt]
  intro q p h
  rw [hM3, sem_stepMod, eval_toPoly_horner, eval_toPoly_horner]
  exact jFrac_spec hφ _ (ej2 x0 (v0, a.1 * v0)) hj2 t₁ _ hJt q p h

end Tower

/-! ### The check at the point -/

section Check

variable {R : Type} [Field R] [DecidableEq R]

/-- **The final check, in `R`** (jets of `B`, `c`, `sd`, `sd^κ`, `η`): `c`, `sd(0)` not zero at the
point, `deg sd ≥ 1`, `sd` coprime to `D(sd)` at the point, and `W₃` at the point not divisible
by `sd` at the point. -/
def ptFin (jb : List (R × R)) (jc : R × R) (js jsD : List (R × R)) (je : R × R) (k : ℕ) : Bool :=
  let jB := jb.map fun p ↦ jMul (jInv jc) p
  let s0 := js.map Prod.fst
  let s1 := js.map Prod.snd
  let w := W3C (jB.map Prod.fst) (jB.map Prod.snd) s0 s1 (jsD.map Prod.snd) je.1 je.2 k
  let dm := CPoly.divMod w s0
  decide (jc.1 ≠ 0) && decide ((js.headD (0, 0)).1 ≠ 0) && decide (2 ≤ js.length) &&
    copOK s0 (sdpC s0 s1 je.1) && remOK w s0 dm.1 dm.2 1

/-- **The check at the point** of the last remainder `B / (c τᵏ sd)`. -/
def ptW (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ : ME) (x0 v0 t0 : R)
    (B : GPoly (GFrac (GFrac (GFrac R)))) (c : GFrac (GFrac (GFrac R))) (k : ℕ)
    (sd : GPoly (GFrac (GFrac (GFrac R)))) : Bool :=
  ((tj3 iR pq tb₁ x0 v0 t0).bind fun vt ↦
    (omap (ej3 x0 vt) B).bind fun jb ↦ (ej3 x0 vt c).bind fun jc ↦
    (omap (ej3 x0 vt) sd).bind fun js ↦
    (omap (ej3 x0 vt) (mapD (O3 iR pq tb₁) sd)).bind fun jsD ↦
    (ej3 x0 vt (lift (O2 pq) (etaC iR pq tb₂))).bind fun je ↦
      some (ptFin jb jc js jsD je k)).getD false

/-- **The test** (*not elementary*): the Hermite chains of the summands (`hPreT`, exact), then the
residue of the last remainder read at the point (`ptW`). -/
def hTestP (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ tf : ME)
    (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R)))))) (sd : GPoly (GFrac (GFrac (GFrac R))))
    (K : ℕ) (x0 v0 t0 : R) : Bool :=
  let r := hPreT iR pq tb₁ tb₂ tf sd K ds
  r.2.2 && ptW iR pq tb₁ tb₂ x0 v0 t0 r.1 r.2.1 K sd

lemma getD_true {o : Option Bool} (h : o.getD false = true) : o = some true := by
  cases o with
  | none => simp at h
  | some b => simp only [Option.getD_some] at h; rw [h]

end Check

/-! ### The answer -/

section HCoreP

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

lemma map_toPoly_restrict {α : Type*} {O : COps α} (T : IntermediateField (constants E) E)
    (hcl : DerivClosed T) (M : CField α E O) (hT : ∀ c, M.sem c ∈ T) :
    ∀ p : GPoly α, letI := differentialOfDerivClosed hcl
      (GPoly.toPoly (restrictT T hcl M hT) p).map (algebraMap T E) = lpE (p.map M.sem)
  | [] => by simp [lpE]
  | a :: p => by
    letI := differentialOfDerivClosed hcl
    rw [GPoly.toPoly_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, map_toPoly_restrict T hcl M hT p, List.map_cons, lpE]
    rfl

lemma forall₂_JR {α : Type*} {A : Type*} [CommRing A] {φ : A →+* E} {ε : A →+* R}
    (f : α → E) (ej : α → Option (R × R))
    (hej : ∀ c p, ej c = some p → JR φ ε (f c) p.1 p.2) (l : List α) (js : List (R × R))
    (h : omap ej l = some js) : List.Forall₂ (fun z p ↦ JR φ ε z p.1 p.2) (l.map f) js := by
  rw [List.forall₂_map_left_iff]
  exact (omap_forall₂ ej l js h).imp fun a p hp ↦ hej a p hp

set_option maxHeartbeats 12800000 in
-- the chain read in `C(x)(v)(τ₁)[τ₂]`, the point check of the last remainder, `res_coreQ`
/-- **No Liouville form** after Hermite reduction, the residue read at a point: an integrand `tf`
with `hTestP = true` is not `∑ cᵢ uᵢ′/uᵢ + w′` with constants `cᵢ` and `uᵢ`, `w` in
`C(x)(v)(τ₁)(τ₂)`. -/
theorem hCoreP (ι : R →+* constants E) (iR : R) (x κ : E) (hx : x′ = 1)
    (hι : ((ι iR : constants E) : E) = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : E) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : E) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ E) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₂)
    (tf : ME) (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R))))))
    (sd : GPoly (GFrac (GFrac (GFrac R)))) (K : ℕ) (x0 v0 t0 : R)
    (hN : hTestP iR pq tb₁ tb₂ tf ds sd K x0 v0 t0 = true)
    {ιs : Type*} (s : Finset ιs) (c : ιs → E) (u : ιs → E)
    (hu : ∀ i ∈ s, u i ∈ Fl x [t₂, t₁, v] ∧ u i ≠ 0) (hc : ∀ i ∈ s, (c i)′ = 0)
    (w : E) (hw : w ∈ Fl x [t₂, t₁, v])
    (h : tf.ev (g4 x v t₁ κ t₂) = ∑ i ∈ s, c i * logDeriv (u i) + w′) : False := by
  classical
  have hκ' : κ′ = 0 := by rw [← hι]; exact (ι iR).2
  obtain ⟨-, hcl2, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : E, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, hcst, hηc, hφ, hjet⟩ :=
    models3J ι iR x κ hx hι pq v hv t₁ tb₁ ht₁' htrv htr1
  set T := Fl x [t₁, v] with hTdef
  letI : Differential T := differentialOfDerivClosed hcl2
  haveI : DifferentialAlgebra T E := differentialAlgebra_of_derivClosed hcl2
  haveI : CharZero T := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set MT := restrictT T hcl2 M3 hT3 with hMT
  have hsemT : ∀ c, ((MT.sem c : T) : E) = M3.sem c := fun c ↦ rfl
  have hcoe : ∀ a : T, algebraMap T E a = (a : E) := fun a ↦ rfl
  -- evaluation at `τ₂`
  have hinj : Function.Injective (aeval t₂ : T[X] →ₐ[T] E) :=
    transcendental_iff_injective.mp htr2
  set ev : T[X] →+* E := (aeval t₂ : T[X] →ₐ[T] E).toRingHom with hev
  have hevp : ∀ p, ev (GPoly.toPoly MT p) = 0 → GPoly.toPoly MT p = 0 := fun p h0 ↦
    hinj (by rw [map_zero]; exact h0)
  have hevC : ∀ a : T, ev (Polynomial.C a) = (a : E) := fun a ↦ by
    rw [hev]
    exact aeval_C _ _
  have hevX : ev X = t₂ := by rw [hev]; exact aeval_X _
  have hone : GPoly.toPoly MT [(O3 iR pq tb₁).one] = 1 := by
    simp [GPoly.toPoly_cons, MT.sem_one]
  have hatP : ∀ n, GPoly.toPoly MT (atP iR pq tb₁ n).2 ≠ 0 ∧
      g4 x v t₁ κ t₂ n = ev (GPoly.toPoly MT (atP iR pq tb₁ n).1) /
        ev (GPoly.toPoly MT (atP iR pq tb₁ n).2) := by
    intro n
    unfold atP
    split_ifs with h4
    · subst h4
      refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one]
      simp [GPoly.toPoly_cons, MT.sem_zero, MT.sem_one, hevX, g4]
    · refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one, g4_ne _ _ _ _ _ n h4, ← hat3 n]
      simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, hevC]
      rfl
  have hcsP : ∀ q : ℚ, GPoly.toPoly MT (cstP iR pq tb₁ q).2 ≠ 0 ∧
      (q : E) = ev (GPoly.toPoly MT (cstP iR pq tb₁ q).1) /
        ev (GPoly.toPoly MT (cstP iR pq tb₁ q).2) := by
    intro q
    have hc1 : ∀ r : ℚ, GPoly.toPoly MT [cstC (R := R) pq r] = Polynomial.C (MT.sem (cstC pq r)) :=
      fun r ↦ by simp [GPoly.toPoly_cons]
    have hc2 : ∀ r : ℚ, ((MT.sem (cstC (R := R) pq r) : T) : E) = (r : E) := fun r ↦ by
      rw [hsemT, hcst]
    unfold cstP
    rw [hc1, hc1, hevC, hevC, hc2, hc2]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rw [Polynomial.C_eq_zero] at h0
      have h1 := congrArg Subtype.val h0
      rw [hc2] at h1
      have : ((q.den : ℚ) : E) ≠ 0 := by exact_mod_cast q.den_nz
      exact this h1
    · rw [Rat.cast_natCast, Rat.cast_intCast]
      exact Rat.cast_def q
  have hrdA := rdC_spec MT ev hevp (atP iR pq tb₁) (cstP iR pq tb₁) (g4 x v t₁ κ t₂) hatP hcsP
  unfold hTestP at hN
  simp only [Bool.and_eq_true] at hN
  obtain ⟨hch, hpt⟩ := hN
  -- `η`
  set η : T := MT.sem (lift (O2 pq) (etaC iR pq tb₂)) with hηdef
  have hηE : (η : E) = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ := by
    rw [hηdef, hsemT, hηc, hb₂, hd]
  have hw4 : GPoly.toPoly MT (w4 iR pq tb₁ tb₂) = Polynomial.C η * X := by
    rw [w4, GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, MT.sem_zero, ← hηdef,
      map_zero, zero_add, mul_zero, add_zero, mul_comm]
  have hdT : ∀ p, GPoly.toPoly MT (derivT (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) p) =
      mapCoeffs (GPoly.toPoly MT p) + Polynomial.C η * X * derivative (GPoly.toPoly MT p) :=
    fun p ↦ by rw [toPoly_derivT, hw4, implicitDeriv_apply']
  have ht₂w : t₂′ = aeval t₂ (GPoly.toPoly MT (w4 iR pq tb₁ tb₂)) := by
    rw [hw4, map_mul, aeval_C, aeval_X, hcoe, hηE, ht₂]
  -- the point check: the jets
  unfold ptW at hpt
  have hpt' := getD_true hpt
  obtain ⟨vt, hvt, hpt'⟩ := Option.bind_eq_some_iff.mp hpt'
  obtain ⟨jb, hjb, hpt'⟩ := Option.bind_eq_some_iff.mp hpt'
  obtain ⟨jc, hjc, hpt'⟩ := Option.bind_eq_some_iff.mp hpt'
  obtain ⟨js, hjs, hpt'⟩ := Option.bind_eq_some_iff.mp hpt'
  obtain ⟨jsD, hjsD, hpt'⟩ := Option.bind_eq_some_iff.mp hpt'
  obtain ⟨je, hje, hpt'⟩ := Option.bind_eq_some_iff.mp hpt'
  have hfin := Option.some.inj hpt'
  have hJ := hjet x0 v0 t0 vt hvt
  set φ := phi3 ι x v t₁ with hφdef
  set ε := eps3 (R := R) x0 v0 t0 with hεdef
  simp only [ptFin, Bool.and_eq_true, decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨⟨hjc1, hjs1⟩, hlen2⟩, hcopR⟩, hrem⟩ := hfin
  have hsd2 := forall₂_JR M3.sem _ hJ _ _ hjs
  have hsD2 := forall₂_JR M3.sem _ hJ _ _ hjsD
  have hB2 := forall₂_JR M3.sem _ hJ _ _ hjb
  have hJc := hJ _ _ hjc
  have hJe := hJ _ _ hje
  -- `sd(0) ≠ 0`
  have hsd2' := (List.forall₂_map_left_iff).mp hsd2
  have hX : (GPoly.toPoly MT sd).coeff 0 ≠ 0 := by
    rw [coeff0_toPoly]
    intro h0'
    have h0E : M3.sem (sd.headD (O3 iR pq tb₁).zero) = 0 := by rw [← hsemT, h0']; rfl
    rcases hsdl : sd with _ | ⟨a, l⟩
    · rw [hsdl, List.forall₂_nil_left_iff] at hsd2'
      rw [hsd2'] at hjs1
      exact hjs1 rfl
    · rw [hsdl] at hsd2' h0E
      obtain ⟨p, js', hp, -, hjs'⟩ := List.forall₂_cons_left_iff.mp hsd2'
      rw [hjs'] at hjs1
      exact JR_ne_zero hφ hp hjs1 h0E
  have hsd0 : GPoly.toPoly MT sd ≠ 0 := fun h0' ↦ hX (by rw [h0', coeff_zero])
  -- the chains of the summands
  obtain ⟨y, hy, hfy, hc₁⟩ := hPreG_spec MT t₂ (w4 iR pq tb₁ tb₂) sd K ht₂w
    (fun p h0 ↦ hevp p h0) ht₂0 hsd0 (rd4 iR pq tb₁) (ME.ev (g4 x v t₁ κ t₂)) hrdA
    (meAdds tf) ds hch
  rw [meAdds_ev] at hfy
  unfold hPreT at hjb hjc hB2 hJc
  generalize hR : hPreG (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) sd K (rd4 iR pq tb₁) (meAdds tf)
    ds = r at hfy hc₁ hjb hjc hB2 hJc hrem
  -- the values at the point
  have hj : ∀ a : T, algebraMap T E a′ = (algebraMap T E a)′ := fun a ↦ (deriv_algebraMap a).symm
  have es := map_toPoly_restrict T hcl2 M3 hT3 sd
  have hηE' : algebraMap T E η = M3.sem (lift (O2 pq) (etaC iR pq tb₂)) := rfl
  obtain ⟨hs0, hs1⟩ := P0_lpE hφ _ _ hsd2
  rw [← mapCoeffs_lpE] at hs1
  have hsD2' : List.Forall₂ (fun z p ↦ JR φ ε z p.1 p.2) ((sd.map M3.sem).map (·′)) jsD := by
    have : (mapD (O3 iR pq tb₁) sd).map M3.sem = (sd.map M3.sem).map (·′) := by
      simp only [mapD, List.map_map]
      exact List.map_congr_left fun c _ ↦ M3.sem_deriv c
    rwa [this] at hsD2
  have hs2 := (P0_lpE hφ _ _ hsD2').2
  rw [← mapCoeffs_lpE, ← mapCoeffs_lpE] at hs2
  have hrem0 := hrem
  simp only [remOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrem
  obtain ⟨hdeg1, hne⟩ := toPoly_coeff_ne hrem.2
  have hlen : (sd.map M3.sem).length = (js.map Prod.fst).length := by
    rw [hsd2.length_eq, List.length_map]
  have hdeg : (lpE (sd.map M3.sem)).natDegree ≤ (CPoly.toPoly (js.map Prod.fst)).natDegree :=
    (natDegree_lpE_le _).trans (by rw [hlen]; exact hdeg1)
  -- `sd` coprime to `D(sd)`, from the point
  have hcopT : IsCoprime (sdpF (GPoly.toPoly MT sd) η) (GPoly.toPoly MT sd) := by
    have hpos : (lpE (sd.map M3.sem)).natDegree ≠ 0 := by
      have h1 := P0_natDegree_le hφ hs0
      have h2 : 1 ≤ (js.map Prod.fst).length - 1 := by rw [List.length_map]; omega
      omega
    have hc := coprime_transfer hφ hs0 (P0_sdpF hφ hs0 hs1 hJe) hdeg hne hpos
      (by rw [← toPoly_sdpC]; exact copOK_spec hcopR)
    rw [← isCoprime_map (algebraMap T E), sdpF_map (algebraMap T E) hj, es, hηE']
    exact hc.symm
  -- `sd ∤ W₃`, by the point
  have hW : ¬GPoly.toPoly MT sd ∣ W3 (Polynomial.C (MT.sem r.2.1)⁻¹ * GPoly.toPoly MT r.1)
      (GPoly.toPoly MT sd) η K := by
    intro hdv
    have hdv' := Polynomial.map_dvd (algebraMap T E) hdv
    have eB : (Polynomial.C (MT.sem r.2.1)⁻¹ * GPoly.toPoly MT r.1).map (algebraMap T E) =
        lpE (r.1.map fun b ↦ (M3.sem r.2.1)⁻¹ * M3.sem b) := by
      rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_toPoly_restrict T hcl2 M3 hT3,
        C_mul_lpE, List.map_map]
      rfl
    rw [W3_map (algebraMap T E) hj, eB, es, hηE'] at hdv'
    have hBl : List.Forall₂ (fun z p ↦ JR φ ε z p.1 p.2)
        (r.1.map fun b ↦ (M3.sem r.2.1)⁻¹ * M3.sem b)
        (jb.map fun p ↦ jMul (jInv jc) p) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      rw [List.forall₂_map_left_iff] at hB2
      exact hB2.imp fun a p hp ↦ JR_mul hφ (JR_inv hφ hJc hjc1) hp
    obtain ⟨hB0, hB1⟩ := P0_lpE hφ _ _ hBl
    rw [← mapCoeffs_lpE] at hB1
    have hP := P0_W3 hφ hB0 hB1 hs0 hs1 hs2 hJe K
    rw [← toPoly_W3C] at hP
    exact remOK_not_dvd hrem0 (dvd_transfer hφ hs0 hP hdeg hne hdv')
  have hadj : ∀ z ∈ Fl x [t₂, t₁, v], z ∈ (↥T)⟮t₂⟯ := by
    intro z hz
    let S : IntermediateField (constants E) E :=
      { ((↥T)⟮t₂⟯).toSubfield with
        algebraMap_mem' := fun r ↦ ((↥T)⟮t₂⟯).algebraMap_mem ⟨(r : E), const_mem_Fl x _ r.2⟩ }
    have hle : Fl x [t₂, t₁, v] ≤ S := by
      show Fl x [t₁, v] ⊔ (constants E)⟮t₂⟯ ≤ S
      refine sup_le (fun y hy ↦ ((↥T)⟮t₂⟯).algebraMap_mem ⟨y, hy⟩) ?_
      rw [adjoin_simple_le_iff]
      exact mem_adjoin_simple_self (↥T) t₂
    exact hle hz
  refine res_coreQ (F := T) t₂ htr2 η (by rw [hcoe, hηE, ht₂])
    (fun z _ hz ↦ ⟨⟨z, const_mem_Fl x _ hz⟩, rfl⟩)
    (GPoly.toPoly MT r.1) (GPoly.toPoly MT sd) K (MT.sem r.2.1) hc₁ hX hcopT hW
    s (fun i ↦ if hi : i ∈ s then (⟨c i, const_mem_Fl x _ (hc i hi)⟩ : T) else 0) u
    (fun i hi ↦ ⟨?_, (hu i hi).2⟩)
    (fun i hi ↦ by
      rw [dif_pos hi]
      exact Subtype.ext (hc i hi))
    (w - y) (sub_mem (hadj w hw) hy) ?_
  · exact hadj _ (hu i hi).1
  · have hsum : ∑ i ∈ s, algebraMap T E
        (if hi : i ∈ s then (⟨c i, const_mem_Fl x _ (hc i hi)⟩ : T) else 0) * logDeriv (u i) =
        ∑ i ∈ s, c i * logDeriv (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [dif_pos hi]; rfl
    rw [hsum, Derivation.map_sub, show algebraMap T E (MT.sem r.2.1) *
      (aeval t₂ (GPoly.toPoly MT sd) * t₂ ^ K) = algebraMap T E (MT.sem r.2.1) *
        t₂ ^ K * aeval t₂ (GPoly.toPoly MT sd) by ring, ← hfy, h]
    ring

end HCoreP

section Answers

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

set_option maxHeartbeats 3200000 in
-- the strong Liouville theorem in an elementary extension, then `nCore` there
/-- **The not-elementary side, the residue read at a point**: in a differential field generated
over its constants by `x`, `v`, `τ₁`, `τ₂`, an integrand with `hTestP = true` has no elementary
integral. -/
theorem t4_notP (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v (insert t₁ (insert t₂ {c : L | c′ = 0})))))
    (tf : ME) (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R))))))
    (sd : GPoly (GFrac (GFrac (GFrac R)))) (K : ℕ) (x0 v0 t0 : R)
    (hN : hTestP iR pq tb₁ tb₂ tf ds sd K x0 v0 t0 = true) :
    ¬HasElementaryIntegral (tf.ev (g4 x v t₁ κ t₂)) := by
  classical
  rintro ⟨E, _, _, _, _, hE, G, hG⟩
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  have hκ' : κ′ = 0 := by rw [← hι]; exact hιc iR
  -- the data in `E`
  have hιE : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ hψc _ (hιc r)
  have hevV : ∀ l : List (CPoly ℚ), ψ (Uni.evV (algebraMap ℚ L) x v l) =
      Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l := fun l ↦ by
    rw [Uni.evV_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hg2 : ∀ n, g2 (ψ x) (ψ v) (ψ κ) n = ψ (g2 x v κ n) := fun n ↦ by
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl
  have hg4 : ∀ n, g4 (ψ x) (ψ v) (ψ t₁) (ψ κ) (ψ t₂) n = ψ (g4 x v t₁ κ t₂ n) := fun n ↦ by
    unfold g4
    split_ifs
    · rfl
    · rfl
    · exact hg2 n
  have hbE : ∀ (tb : ME) (l : List (CPoly ℚ)), tb.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l →
      tb.ev (g2 (ψ x) (ψ v) (ψ κ)) = Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l := fun tb l hb ↦ by
    rw [show g2 (ψ x) (ψ v) (ψ κ) = fun n ↦ ψ (g2 x v κ n) from funext hg2, ME_ev_map, hb,
      hevV]
  have htE : ∀ (t : L) (l : List (CPoly ℚ)), t′ = κ * (Uni.evV (algebraMap ℚ L) x v l)′ * t →
      (ψ t)′ = ψ κ * (Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l)′ * ψ t := fun t l ht ↦ by
    rw [hψd, ht, ← hevV, hψd, map_mul, map_mul]
  have hvE : (ψ v)′ = aeval (ψ x) (CPoly.toPoly (CPoly.deriv pq)) * ψ v := by
    rw [hψd, hv, map_mul, aeval_def, aeval_def, hom_eval₂]
    congr 2
    exact RingHom.ext_rat _ _
  -- the strong Liouville theorem
  obtain ⟨ιs, s, c, u, w, hdata, hw, heq⟩ := liouville_strong hE _ G hG
  -- `L` and the constant field land in `C(x)(v)(τ₁)(τ₂)`
  set Ftop := Fl (ψ x) [ψ t₂, ψ t₁, ψ v] with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have hle : Subfield.closure (insert x (insert v (insert t₁ (insert t₂ {c : L | c′ = 0})))) ≤
        Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      intro z hz
      change ψ z ∈ Ftop
      rcases hz with h | h | h | h | hz
      · rw [h]; exact x_mem_Fl (ψ x) _
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · exact const_mem_Fl (ψ x) _ (hψc z hz)
    exact hle (gen a)
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl (ψ x) _ hz
    exact fun z hz ↦ this hz
  refine hCoreP (toConst (ψ.comp ι) hιE) iR (ψ x) (ψ κ) (by rw [hψd, hx, map_one])
    (by change ψ (ι iR) = ψ κ; rw [hι]) (by rw [← map_pow, hκ, map_neg, map_one]) pq hpq (ψ v)
    ((map_ne_zero_iff _ ψ.injective).mpr hv0) hvE l₁ l₂ (ψ t₁) (ψ t₂)
    ((map_ne_zero_iff _ ψ.injective).mpr ht₁0) ((map_ne_zero_iff _ ψ.injective).mpr ht₂0)
    (htE t₁ l₁ ht₁) (htE t₂ l₂ ht₂) hcert tb₁ tb₂ (hbE tb₁ l₁ hb₁) (hbE tb₂ l₂ hb₂) tf ds sd K x0 v0 t0 hN s c u
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩) (fun i hi ↦ (hdata i hi).1) w
    (hcf _ hw) ?_
  rw [show g4 (ψ x) (ψ v) (ψ t₁) (ψ κ) (ψ t₂) = fun n ↦ ψ (g4 x v t₁ κ t₂ n) from funext hg4,
    ME_ev_map]
  exact heq

end Answers

end T4

end Differential
