import RischTragerBronstein.Mixed.KEEvenW
import RischTragerBronstein.Mixed.KEConicK
import RischTragerBronstein.Mixed.UnifiedSqrtEvenW

/-!
# A function with different orders above `t = 0` over `ℚ(√κ)`

`θ² = A(t)` of even degree `≥ 4` over an exponential level, no pole, `A(0) = κ β₁²` with `κ ∈ ℚ`
not a square and `β₁` in the tower (`exp(x)/sqrt(exp(4*x)+x*exp(2*x)+2)`). The function `W₀` of
`KEEvenW` (`p₁² − A q₁² = c tʲ`, `j > 0`) exists only over `ℚ(√κ)`: on `θ̂² = Â = A/κ` it is
`p + q θ̂` with `p, q` over the tower (the Pell unit of the reversed polynomial of `Â`, whose
leading coefficient `β₁²` is a square), i.e. `√κ p + q θ` up to the constant `√κ`. As for a77's
conic (`ke_forward_conicK`), the forward direction is proved in the lifted realization by cases:

* `√κ = ρ` in the field: `W₀ = ρ p + q θ` has the data of `logsIn_w0_unit` / `logsIn_w0_none`,
  and its column is `(ρ/κ)` times the column of `p + q θ̂` on `Â` (`col_scaleQ`);
* `√κ` not in the field: `A(0)` is not a square there, the orders above `0` are equal
  (`eqOrd_of_nonsquare`), and `LogsIn` holds with the unit alone (`logsIn_unit_core`) or with
  no witness (`logsIn_none_core`); the column of `W₀` enters with the constant `0`.

In both cases the parametric Risch equation with the two columns has a solution with the
coefficient of the integrand non-zero (`ke_forward_cols`); conversely a solution gives an
antiderivative over `L(√κ)` (`ke_backward_twoK`).

* `keDecideEvWK`, **`keDecideEvWK_correct`** (both answers);
* `frontSqrtKEWK`, `runSqrtKEWK`, `uDecideKEWK`, **`uDecideKEWK_spec`**; `relDKWK`,
  `uDecideRelXEWK`, **`uDecideRelXEWK_spec`**; `uDecideSPAWK`, `uDecideLauFWK` and their
  theorems.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

/-- The odd part of the logarithmic derivative of `ρ P + Q y` (`y² = A`, `ρ² = κ` a constant) is
`ρ/κ` times that of `P + Q ŷ` on `ŷ² = A/κ`. -/
lemma col_scaleQ {F : Type*} [Field F] [Differential F] [CharZero F] (P Q A ρ κ Ah one : F)
    (hρ : ρ′ = 0) (hκ : ρ * ρ = κ) (hκ0 : κ ≠ 0) (hA : A ≠ 0)
    (hN : (ρ * P) ^ 2 - Q ^ 2 * A ≠ 0) (hAh : Ah = κ⁻¹ * A) (h1 : one = 1) :
    (ρ * P * (Q′ + Q * (A′ / (2 * A))) - (ρ * P)′ * Q) / ((ρ * P) ^ 2 - Q ^ 2 * A) =
      ρ / κ * ((P * (Q′ + Q * ((1 / 2 : F) * (Ah′ * Ah⁻¹))) - P′ * Q) *
        (P * P - Q * Q * Ah)⁻¹ * one) := by
  subst h1
  have hκd : κ′ = 0 := by rw [← hκ, Derivation.leibniz, hρ]; simp
  have hAhd : Ah′ = κ⁻¹ * A′ := by
    rw [hAh, Derivation.leibniz, Derivation.leibniz_inv, hκd]
    simp
  have hPd : (ρ * P)′ = ρ * P′ := by
    rw [Derivation.leibniz, hρ]; simp
  have hN2 : P * P - Q * Q * Ah = κ⁻¹ * ((ρ * P) ^ 2 - Q ^ 2 * A) := by
    rw [hAh, ← hκ]
    have hρ0 : ρ ≠ 0 := fun h0 ↦ hκ0 (by rw [← hκ, h0, mul_zero])
    field_simp
  rw [hN2, hPd, hAhd, hAh]
  field_simp

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

/-- `LogsIn` for a family of two, the two witnesses exchanged. -/
lemma logsIn_perm2 {W : Fin 2 → L} (h : S.LogsIn K W) (W' : Fin 2 → L) (h0 : W' 0 = W 1)
    (h1 : W' 1 = W 0) : S.LogsIn K W' := by
  intro z hz hgen
  obtain ⟨ℓ, e, he⟩ := h z hz hgen
  refine ⟨ℓ, ![e 1, e 0], ?_⟩
  rw [he, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `LogsIn` with no witness gives `LogsIn` for every family. -/
lemma logsIn_of_nil (h : S.LogsIn K (fun _ : Fin 0 ↦ (1 : L))) {k : ℕ} (W : Fin k → L) :
    S.LogsIn K W := by
  intro z hz hgen
  obtain ⟨ℓ, e, he⟩ := h z hz hgen
  refine ⟨ℓ, 0, ?_⟩
  rw [he]
  simp

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The decision without poles, even degree, `A(0) = κ β₁²`**: the function `W₀` on
`Â = A/κ` (proposed by `w0Find`, checked by `w0OK` on `Â`), then a Pell unit of `A` and the
parametric Risch equation with the scaled column of `W₀` and the column of the unit, or no unit
(`noUnitChk`) and the scaled column of `W₀` alone. -/
def keDecideEvWK (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false then
    match conSideK Fc ks lv m (A.getD 0 (MO Fc ks m).zero) with
    | some (some (κ, _)) =>
      match w0Find Fc ks lv m (scA Fc ks m κ A) with
      | none => none
      | some W =>
        if w0OK Fc ks m (scA Fc ks m κ A) W.1 W.2
            (degG (MO Fc ks m) (nrmG Fc ks m (scA Fc ks m κ A) W.1 W.2)) = true then
          match pellUnitFind Fc ks lv m A with
          | some U =>
            if unitOK Fc ks m A U.1 U.2 = true then
              some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
                [((B, denC Fc ks m k l A) : LC (m + 1)),
                  colK Fc ks m A (κ, W.1, W.2), colK Fc ks m A (1, U.1, U.2)]).any
                fun r ↦ decide (r.1.getD 0 0 ≠ 0))
            else none
          | none =>
            if noUnitChk Fc ks lv m A = true then
              some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
                [((B, denC Fc ks m k l A) : LC (m + 1)),
                  colK Fc ks m A (κ, W.1, W.2), colK Fc ks m A (1, [(MO Fc ks m).one], [])]).any
                fun r ↦ decide (r.1.getD 0 0 ≠ 0))
            else none
        else none
    | _ => none
  else none

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The polynomial of `A/κ`. -/
lemma toPoly_scA (m : ℕ) (h : T.Tr m) (κ : ℚ) (A : GPoly (LC m)) :
    GPoly.toPoly (T.MP m h) (scA Fc ks m κ A) =
      Polynomial.C ((κ : T.F m)⁻¹) * GPoly.toPoly (T.MP m h) A := by
  have e : scA Fc ks m κ A = GPoly.smul (MO Fc ks m) ((MO Fc ks m).mul ((MO Fc ks m).mul
      (MO Fc ks m).one (MO Fc ks m).one) (mcst Fc ks m κ⁻¹)) A := rfl
  rw [e, GPoly.toPoly_smul]
  congr 2
  rw [(T.MP m h).sem_mul, (T.MP m h).sem_mul, (T.MP m h).sem_one, T.sem_mcst m h]
  push_cast; ring

/-- The value of the column of a scaled witness, as in `col_scaleQ`. -/
lemma ev_colK (m : ℕ) (h : T.Tr (m + 1)) (A : GPoly (LC m)) (κ : ℚ) (W0 W1 : GPoly (LC m)) :
    T.ev (m + 1) (colK Fc ks m A (κ, W0, W1)) =
      (T.evP m W0 * ((T.evP m W1)′ + T.evP m W1 *
        ((1 / 2 : L) * ((T.evP m (scA Fc ks m κ A))′ * (T.evP m (scA Fc ks m κ A))⁻¹))) -
        (T.evP m W0)′ * T.evP m W1) *
        (T.evP m W0 * T.evP m W0 - T.evP m W1 * T.evP m W1 * T.evP m (scA Fc ks m κ A))⁻¹ *
          T.ev m (MO Fc ks m).one := by
  rw [colK, T.ev_normC (m + 1) h, T.ev_logCol m h]

set_option maxHeartbeats 3200000 in
-- the two forward cases and the two branches of the units
open Classical in
/-- **`keDecideEvWK` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level) is elementary exactly when
`b = true`. -/
theorem keDecideEvWK_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvWK Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  unfold keDecideEvWK at hdec
  by_cases ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false
  swap
  · rw [if_neg ha0] at hdec; cases hdec
  rw [if_pos ha0] at hdec
  split at hdec
  swap
  · cases hdec
  rename_i κ β₁ hcs
  split at hdec
  · cases hdec
  rename_i W hWf
  by_cases hwok : w0OK Fc ks m (scA Fc ks m κ A) W.1 W.2
      (degG (MO Fc ks m) (nrmG Fc ks m (scA Fc ks m κ A) W.1 W.2)) = true
  swap
  · rw [if_neg hwok] at hdec; cases hdec
  rw [if_pos hwok] at hdec
  have hκ0 : κ ≠ 0 := (T.conSideK_spec hmon hdeg m (by omega) hcm hTr.of_succ _ _ hcs).1
  -- the facts in a lifted realization
  have lift : HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) →
      ∃ (E : Type u) (_ : Field E) (_ : Differential E) (_ : CharZero E)
        (TE : MTower Fc ks (constants E) E) (θE : E) (ι : Type) (sI : Finset ι) (c u : ι → E)
        (v : E) (hTrE : TE.Tr (m + 1))
        (hsq : Squarefree (GPoly.toPoly (TE.MP m hTrE.of_succ) A))
        (hdegA : 0 < (GPoly.toPoly (TE.MP m hTrE.of_succ) A).natDegree)
        (hθE : θE ^ 2 = TE.evP m A) (β₀ : AlgebraicClosure (TE.F m)),
        TE.n = m + 1 ∧ β₀ ≠ 0 ∧
        β₀ ^ 2 = algebraMap (TE.F m) (AlgebraicClosure (TE.F m))
          ((TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).p.eval 0) ∧
        (∀ i ∈ sI, (c i)′ = 0) ∧
        (∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE}) ∧
        v ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE} ∧
        TE.evP m B / (TE.ts m ^ k * TE.evP m A ^ l) * θE =
          v′ + ∑ i ∈ sI, c i * logDeriv (u i) := by
    intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.ke_lift hmon hdeg m hn hc A θ hθ hgen B k l hf 1 one_ne_zero
    have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
    have hTrE : TE.Tr (m + 1) := MSE.hyp.tr
    have hTmE : TE.Tr m := hTrE.of_succ
    have hsq := GPoly.squarefreeCheck_sound (TE.MP m hTmE) hsqc
    have hdeg1 : (GPoly.toPoly (TE.MP m hTmE) A).natDegree = degG (MO Fc ks m) A :=
      (degG_eq (TE.MP m hTmE) A).symm
    have hdegA : 0 < (GPoly.toPoly (TE.MP m hTmE) A).natDegree := by rw [hdeg1]; exact hdegpos
    set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
    have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
    have hp0v : S.p.eval 0 = (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) := by
      rw [hSp, TE.toPoly_eval_zero m hTmE]
    have ha0v : (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) ≠ 0 := fun h ↦ by
      rw [← (TE.MP m hTmE).isZero_iff] at h; rw [h] at ha0; exact Bool.noConfusion ha0
    obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (TE.F m) (AlgebraicClosure (TE.F m)) (S.p.eval 0)) two_pos
    have hβ0 : β₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hβ₀
      have := (map_eq_zero_iff (algebraMap (TE.F m) (AlgebraicClosure (TE.F m)))
        (algebraMap (TE.F m) (AlgebraicClosure (TE.F m))).injective).mp hβ₀.symm
      rw [hp0v] at this
      exact ha0v this
    exact ⟨E, _, _, _, TE, θE, ι, sI, c, u, v, hTrE, hsq, hdegA, hθE, β₀, hTEn, hβ0,
      by rw [hβ₀], hcd, hu, hv, heq⟩
  -- the common part of the forward direction: the witness `W₀` scaled, or its absence
  have fwd : ∀ (U0 U1 : GPoly (LC m)) (hf : HasElementaryIntegral
        (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ))
      (hunits : ∀ (E : Type u) (_ : Field E) (_ : Differential E) (_ : CharZero E)
        (TE : MTower Fc ks (constants E) E) (θE : E) (hTrE : TE.Tr (m + 1))
        (hsq : Squarefree (GPoly.toPoly (TE.MP m hTrE.of_succ) A))
        (hdegA : 0 < (GPoly.toPoly (TE.MP m hTrE.of_succ) A).natDegree)
        (hθE : θE ^ 2 = TE.evP m A) (β₀ : AlgebraicClosure (TE.F m)), TE.n = m + 1 →
        β₀ ≠ 0 → β₀ ^ 2 = algebraMap (TE.F m) (AlgebraicClosure (TE.F m))
          ((TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).p.eval 0) →
        -- with `W₀` (the field contains `√κ`)
        (∀ (p₁ q₁ : (TE.F m)[X]) (κ₁ : TE.F m), κ₁ ≠ 0 → ∀ (m₁ : ℕ), 0 < m₁ →
          q₁.eval 0 ≠ 0 →
          p₁ * p₁ - (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).p * (q₁ * q₁) =
            Polynomial.C κ₁ * X ^ m₁ →
          (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).LogsIn (AlgebraicClosure (TE.F m))
            (fun j : Fin 2 ↦ (![aeval (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).x p₁,
              TE.evP m U0] : Fin 2 → E) j +
              (![aeval (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).x q₁, TE.evP m U1] :
                Fin 2 → E) j * (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).y)) ∧
        -- without it (equal orders above `0`)
        ((TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).EqOrd (AlgebraicClosure (TE.F m)) β₀ →
          (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).LogsIn (AlgebraicClosure (TE.F m))
            (fun j : Fin 2 ↦ (![1, TE.evP m U0] : Fin 2 → E) j +
              (![0, TE.evP m U1] : Fin 2 → E) j *
                (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).y)) ∧
        TE.evP m U0 ^ 2 - TE.evP m U1 ^ 2 * TE.evP m A ≠ 0),
      (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
        colK Fc ks m A (κ, W.1, W.2), colK Fc ks m A (1, U0, U1)]).any
          (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true := by
    intro U0 U1 hf hunits
    obtain ⟨E, _, _, _, TE, θE, ι, sI, c, u, v, hTrE, hsq, hdegA, hθE, β₀, hTEn, hβ0, hβ₀,
      hcd, hu, hv, heq⟩ := lift hf
    have hTmE : TE.Tr m := hTrE.of_succ
    set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
    have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
    have hev : ∀ P : GPoly (LC m), TE.evP m P = aeval S.x (GPoly.toPoly (TE.MP m hTmE) P) :=
      fun P ↦ (TE.aeval_toPoly (TE.MP m hTmE) (TE.sem_MP m hTmE) P).symm
    have hPA : TE.evP m A = aeval S.x S.p := (TE.keS1_P m hTrE A hsq hdegA θE hθE).symm
    have hA0E : TE.evP m A ≠ 0 := MTower.evP_ne_zero TE m hTrE (by omega) A hdegpos
    have hmem := TE.keS_aeval_mem m hTrE A hsq hdegA θE hθE
    obtain ⟨hW0logs, hnoW0, hNU⟩ := hunits E _ _ _ TE θE hTrE hsq hdegA hθE β₀ hTEn hβ0 hβ₀
    have hone : TE.ev m (MO Fc ks m).one = 1 := TE.ev_one_code m hTmE
    have hscA : ∀ κ' : ℚ, TE.evP m (scA Fc ks m κ' A) = ((κ' : ℚ) : E)⁻¹ * TE.evP m A :=
      fun κ' ↦ TE.evP_scA m hTmE κ' A
    -- the column of the unit slot, `γ = 1`
    have hcolU : (TE.evP m U0 * ((TE.evP m U1)′ + TE.evP m U1 *
          ((TE.evP m A)′ / (2 * TE.evP m A))) - (TE.evP m U0)′ * TE.evP m U1) /
        (TE.evP m U0 ^ 2 - TE.evP m U1 ^ 2 * TE.evP m A) =
        (1 : E) * TE.ev (m + 1) (colK Fc ks m A (1, U0, U1)) := by
      rw [TE.ev_colK m hTrE]
      have := col_scaleQ (TE.evP m U0) (TE.evP m U1) (TE.evP m A) 1 1
        (TE.evP m (scA Fc ks m 1 A)) (TE.ev m (MO Fc ks m).one) (by simp) (by ring) one_ne_zero
        hA0E (by rw [one_mul]; exact hNU) (by rw [hscA 1]; simp) hone
      simp only [one_mul, div_one] at this
      rw [this, one_mul]
    have hU0m : TE.evP m U0 ∈ (TE.F m)⟮S.x⟯ := by rw [hev]; exact hmem _
    have hU1m : TE.evP m U1 ∈ (TE.F m)⟮S.x⟯ := by rw [hev]; exact hmem _
    obtain ⟨cc0, hcc0⟩ : ∃ cc : TE.F m, (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) =
        (κ : TE.F m) * (cc * cc) ∧ cc ≠ 0 := by
      obtain ⟨-, h1, h2⟩ := TE.conSideK_spec hmon hdeg m (by omega) hcm hTmE _ _ hcs
      exact ⟨_, h1.symm, h2⟩
    have hp0v : S.p.eval 0 = (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) := by
      rw [hSp, TE.toPoly_eval_zero m hTmE]
    by_cases hρ : ∃ ρ : TE.F m, ρ * ρ = (κ : TE.F m)
    · obtain ⟨ρ, hρ⟩ := hρ
      have hκF : (κ : TE.F m) ≠ 0 := by exact_mod_cast hκ0
      have hρL : (ρ : E) * (ρ : E) = ((κ : ℚ) : E) := by
        have := congrArg (Subtype.val : TE.F m → E) hρ
        simpa using this
      have hρd : ((ρ : E))′ = 0 := deriv_eq_zero_of_mul_self_rat _ κ hρL hκ0
      have hκL : ((κ : ℚ) : E) ≠ 0 := by exact_mod_cast hκ0
      obtain ⟨κ₁, hκ₁, hj, hq1, hWn⟩ := TE.w0OK_spec m hTmE _ W.1 W.2 _ hwok
      rw [TE.toPoly_scA m hTmE] at hWn
      set p₁ := Polynomial.C ρ * GPoly.toPoly (TE.MP m hTmE) W.1 with hp₁
      set q₁ := GPoly.toPoly (TE.MP m hTmE) W.2 with hq₁
      have hρC : Polynomial.C ρ * Polynomial.C ρ = Polynomial.C (κ : TE.F m) := by
        rw [← map_mul, hρ]
      have hκC : Polynomial.C (κ : TE.F m) * Polynomial.C ((κ : TE.F m)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hκF, map_one]
      have hW' : p₁ * p₁ - S.p * (q₁ * q₁) =
          Polynomial.C ((κ : TE.F m) * κ₁) * X ^ (degG (MO Fc ks m)
            (nrmG Fc ks m (scA Fc ks m κ A) W.1 W.2)) := by
        rw [hSp, hp₁, map_mul]
        linear_combination Polynomial.C (κ : TE.F m) * hWn +
          (GPoly.toPoly (TE.MP m hTmE) W.1 * GPoly.toPoly (TE.MP m hTmE) W.1) * hρC +
          (GPoly.toPoly (TE.MP m hTmE) A * (q₁ * q₁)) * hκC
      have hlogs := hW0logs p₁ q₁ _ (mul_ne_zero hκF hκ₁) _ hj hq1 hW'
      have hW0v : aeval S.x p₁ = (ρ : E) * TE.evP m W.1 := by
        rw [hp₁, map_mul, aeval_C, hev]; rfl
      have hW1v : aeval S.x q₁ = TE.evP m W.2 := by rw [hq₁, hev]
      have hNW : ((ρ : E) * TE.evP m W.1) ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A ≠ 0 := by
        have h := congrArg (aeval S.x) hW'
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X] at h
        rw [hW0v, hW1v, ← hPA] at h
        have e : ((ρ : E) * TE.evP m W.1) ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A =
            algebraMap (TE.F m) E ((κ : TE.F m) * κ₁) * S.x ^ (degG (MO Fc ks m)
              (nrmG Fc ks m (scA Fc ks m κ A) W.1 W.2)) := by
          rw [map_mul]
          linear_combination h
        rw [e]
        exact mul_ne_zero ((_root_.map_ne_zero _).mpr (mul_ne_zero hκF hκ₁))
          (pow_ne_zero _ S.x_ne_zero)
      have hcolW : ((ρ : E) * TE.evP m W.1 * ((TE.evP m W.2)′ + TE.evP m W.2 *
            ((TE.evP m A)′ / (2 * TE.evP m A))) - ((ρ : E) * TE.evP m W.1)′ * TE.evP m W.2) /
          (((ρ : E) * TE.evP m W.1) ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A) =
          (ρ : E) / ((κ : ℚ) : E) * TE.ev (m + 1) (colK Fc ks m A (κ, W.1, W.2)) := by
        rw [TE.ev_colK m hTrE]
        exact col_scaleQ _ _ _ _ _ _ _ hρd hρL hκL hA0E hNW (hscA κ) hone
      have hγW : ((ρ : E) / ((κ : ℚ) : E))′ = 0 := by
        rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hρd,
          Tower.NestP.deriv_ratCastK (K := E) κ]
        simp
      have hlogs' : S.LogsIn (AlgebraicClosure (TE.F m)) (fun j : Fin 2 ↦
          (![(ρ : E) * TE.evP m W.1, TE.evP m U0] : Fin 2 → E) j +
            (![TE.evP m W.2, TE.evP m U1] : Fin 2 → E) j * S.y) := by
        rw [← hW0v, ← hW1v]; exact hlogs
      exact TE.ke_forward_cols hmon hdeg m hTEn hc hk A hTrE hsq hdegA θE hθE
        ![(ρ : E) * TE.evP m W.1, TE.evP m U0] ![TE.evP m W.2, TE.evP m U1]
        (fun j ↦ by
          fin_cases j
          · exact mul_mem (IntermediateField.algebraMap_mem _ ρ) (by rw [hev]; exact hmem _)
          · exact hU0m)
        (fun j ↦ by
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [hev]; exact hmem _
          · exact hU1m)
        (fun j ↦ by fin_cases j <;> assumption) hlogs' _ _ ![(ρ : E) / ((κ : ℚ) : E), 1]
        (fun j ↦ by
          fin_cases j
          · exact hγW
          · simp)
        (fun j ↦ by fin_cases j <;> assumption)
        B k l sI c u hcd hu v hv heq
    · -- `A(0)` is not a square in the field: equal orders above `0`, no `W₀`
      have hns : ∀ cc : TE.F m, cc * cc ≠ S.p.eval 0 := by
        intro cc hcc
        apply hρ ⟨cc / cc0, ?_⟩
        rw [hp0v, hcc0.1] at hcc
        have hcc00 := hcc0.2
        field_simp
        linear_combination hcc
      have heqo := S.eqOrd_of_nonsquare (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0 hns
      have hlogs := hnoW0 heqo
      have h1m : (1 : E) ∈ (TE.F m)⟮S.x⟯ := one_mem _
      have h0m : (0 : E) ∈ (TE.F m)⟮S.x⟯ := zero_mem _
      exact TE.ke_forward_cols hmon hdeg m hTEn hc hk A hTrE hsq hdegA θE hθE
        ![1, TE.evP m U0] ![0, TE.evP m U1]
        (fun j ↦ by fin_cases j <;> assumption)
        (fun j ↦ by fin_cases j <;> assumption)
        (fun j ↦ by
          fin_cases j
          · norm_num
          · exact hNU) hlogs _ _ ![0, 1]
        (fun j ↦ by fin_cases j <;> simp)
        (fun j ↦ by
          fin_cases j
          · simp
          · exact hcolU)
        B k l sI c u hcd hu v hv heq
  split at hdec
  · -- a unit
    rename_i U hUf
    by_cases hunit : unitOK Fc ks m A U.1 U.2 = true
    swap
    · rw [if_neg hunit] at hdec; cases hdec
    rw [if_pos hunit] at hdec
    obtain rfl := Option.some.inj hdec
    constructor
    · intro hf
      refine fwd U.1 U.2 hf fun E _ _ _ TE θE hTrE hsq hdegA hθE β₀ hTEn hβ0 hβ₀ ↦ ?_
      have hTmE : TE.Tr m := hTrE.of_succ
      set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
      have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
      obtain ⟨κ₀, hκ₀, hq₀, hUn⟩ := TE.unitOK_spec m hTmE A U.1 U.2 hunit
      have hev : ∀ P : GPoly (LC m), TE.evP m P = aeval S.x (GPoly.toPoly (TE.MP m hTmE) P) :=
        fun P ↦ (TE.aeval_toPoly (TE.MP m hTmE) (TE.sem_MP m hTmE) P).symm
      have hPA : TE.evP m A = aeval S.x S.p := (TE.keS1_P m hTrE A hsq hdegA θE hθE).symm
      have hx := TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk
      refine ⟨fun p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW ↦ ?_, fun heqo ↦ ?_, ?_⟩
      · exact S.logsIn_w0_unit (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
          ((TE.val m g)′) hx p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW
          (GPoly.toPoly (TE.MP m hTmE) U.1) (GPoly.toPoly (TE.MP m hTmE) U.2) κ₀ hκ₀ hq₀
          (by rw [hSp]; exact hUn) _ rfl (by
            change TE.evP m U.1 + TE.evP m U.2 * S.y = _
            rw [hev, hev])
      · have h := S.logsIn_unit_core (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
          ((TE.val m g)′) hx heqo
          (GPoly.toPoly (TE.MP m hTmE) U.1) (GPoly.toPoly (TE.MP m hTmE) U.2) κ₀ hκ₀ hq₀
          (by rw [hSp]; exact hUn) ![TE.evP m U.1 + TE.evP m U.2 * S.y, 1]
          (by simp only [Matrix.cons_val_zero]; rw [hev, hev]) rfl
        refine S.logsIn_perm2 h _ ?_ ?_
        · simp
        · simp
      · have h := congrArg (aeval S.x) hUn
        rw [← hSp] at h
        simp only [map_sub, map_mul, aeval_C, ← hev, ← hPA] at h
        have e : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A =
            algebraMap (TE.F m) E κ₀ := by linear_combination h
        rw [e]
        exact (_root_.map_ne_zero _).mpr hκ₀
    · intro h
      exact (T.ke_backward_twoK m hTr A B k l θ hθ hA0 _ _ hκ0 one_ne_zero hspecA
        h).hasElementaryIntegral
  · -- no unit
    by_cases hnuc : noUnitChk Fc ks lv m A = true
    swap
    · rw [if_neg hnuc] at hdec; cases hdec
    rw [if_pos hnuc] at hdec
    obtain rfl := Option.some.inj hdec
    constructor
    · intro hf
      refine fwd [(MO Fc ks m).one] [] hf fun E _ _ _ TE θE hTrE hsq hdegA hθE β₀ hTEn hβ0 hβ₀ ↦ ?_
      have hTmE : TE.Tr m := hTrE.of_succ
      set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
      have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
      have hdeg1 : (GPoly.toPoly (TE.MP m hTmE) A).natDegree = degG (MO Fc ks m) A :=
        (degG_eq (TE.MP m hTmE) A).symm
      have hgS : S.p.natDegree ≤ 2 * (degG (MO Fc ks m) A / 2) + 1 := by
        rw [hSp, hdeg1]; omega
      have hrev : GPoly.toPoly (TE.MP m hTmE) (GPoly.trim (MO Fc ks m) A).reverse =
          reflect S.p.natDegree S.p := by
        have hne : GPoly.toPoly (TE.MP m hTmE) A ≠ 0 := hsq.ne_zero
        have hlen := GPoly.length_trim (TE.MP m hTmE) (fun h0 ↦ hne
          ((GPoly.trim_eq_nil_iff (TE.MP m hTmE) A).mp h0))
        rw [hSp, MTower.gtoPoly_eq, List.map_reverse, Jac.toPoly_reverseK, ← MTower.gtoPoly_eq,
          GPoly.toPoly_trim, List.length_map]
        congr 1
        omega
      have hnu : ∀ (p q : (TE.F m)[X]) (κ : TE.F m), κ ≠ 0 →
          p * p - S.p * (q * q) = Polynomial.C κ → q = 0 := by
        unfold noUnitChk at hnuc
        split at hnuc
        · rename_i hcs'
          have hspec := TE.conSide_spec hmon hdeg m (by omega) hcm hTmE _ none hcs'
          have hlc : (TE.MP m hTmE).sem ((GPoly.trim (MO Fc ks m) A).reverse.getD 0
              (MO Fc ks m).zero) = S.p.leadingCoeff := by
            rw [← TE.toPoly_eval_zero m hTmE, hrev, ← coeff_zero_eq_eval_zero, coeff_reflect,
              revAt_le (Nat.zero_le _), Nat.sub_zero]
            rfl
          have hlc0 : S.p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
            rw [hSp]; exact hsq.ne_zero)
          refine S.nounit_of_lc fun cc hcc ↦ ?_
          rw [← hlc] at hcc
          exact hspec cc (fun h0 ↦ hlc0 (by rw [← hlc, ← hcc, h0, mul_zero])) hcc
        · unfold kePellChkG at hnuc
          split at hnuc
          · cases hnuc
          rename_i pR hpR
          have hcertR := pellDChk_sound (TE.MP m hTmE) _ _ _ _ pR.1 pR.2 hnuc
          rw [List.map_cons, List.map_nil, (TE.MP m hTmE).sem_zero] at hcertR
          exact S.nounit_of_certR (K := AlgebraicClosure (TE.F m))
            (fun c ↦ deriv_algebraMap c) _ hgS (by rw [← hrev]; exact hcertR)
      have hx := TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk
      have hW1 : TE.evP m [(MO Fc ks m).one] = 1 := by
        simp [evP, evPL, TE.ev_one_code m hTmE]
      have hWz : TE.evP m ([] : GPoly (LC m)) = 0 := by simp [evP, evPL]
      refine ⟨fun p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW ↦ ?_, fun heqo ↦ ?_, ?_⟩
      · exact S.logsIn_w0_none (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
          ((TE.val m g)′) hx p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW hnu _ rfl (by
            change TE.evP m [(MO Fc ks m).one] + TE.evP m ([] : GPoly (LC m)) * S.y = 1
            rw [hW1, hWz]; ring)
      · exact S.logsIn_of_nil (S.logsIn_none_core (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀
          hβ0 ((TE.val m g)′) hx heqo hnu _) _
      · rw [hW1, hWz]; norm_num
    · intro h
      exact (T.ke_backward_twoK m hTr A B k l θ hθ hA0 _ _ hκ0 one_ne_zero hspecA
        h).hasElementaryIntegral

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The exponential-level solver without poles, even degree: `keDecideEvWK`. -/
def keEvenSolveWK : SqrtPoleExpSolver := fun K lv m _ A B kt l cq ↦
  match cq with
  | [] => keDecideEvWK Fc K lv m A B kt l
  | _ :: _ => none

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **The front end for `∫ e₁ √a` without poles, `a` of even degree in an exponential,
`a(0)` a rational constant times a square.** -/
def frontSqrtKEWK (a e1 : EE) : Option Bool :=
  frontSqrtPEvenWith [c0, [1]] (keEvenSolveWK [c0, [1]]) (spE a e1 []) a e1 []

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontSqrtKEWK` is correct.** -/
theorem frontSqrtKEWK_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKEWK c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 []).nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEvenWith_sound _ hmon hdeg _ a e1 [] b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  cases cq with
  | cons c cs => cases hb
  | nil =>
    have hTr : T.Tr (m + 1) := (T.mspecs hmon hdeg _ (m + 1) (by omega) hc).hyp.tr
    have key := T.keDecideEvWK_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l b hb
    rw [show T.ev (m + 1) ((B, kxDen [c0, [1]] _ m A kt l []) : LC (m + 1)) =
      T.evP m B / T.evP m (kxDen [c0, [1]] _ m A kt l []) from rfl,
      evP_kxDen_nil T m hTr.of_succ]
    exact key

/-- **`√a` is not in the tower** when `frontSqrtKEWK` answers. -/
lemma frontSqrtKEWK_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (b : Bool)
    (hb : frontSqrtKEWK c0 a e1 = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 [])) Cc L)
    (hn : T.n = (spE a e1 []).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 []).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 :=
  frontSqrtPEvenWith_irr hmon hdeg _ _ a e1 [] b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root of even degree over an exponential without poles, `a(0) = κ β₁²`.** -/
def runSqrtKEWK (aU : UE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 []) = true then
      frontSqrtKEWK [0, -1] ae (s.split ae).2
    else none

universe u

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtKEWK` is correct.** -/
theorem runSqrtKEWK_spec (aU : UE) (e : UE) (ans : Bool)
    (h : runSqrtKEWK aU e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtKEWK at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtKEWK_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtKEWK_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **A square root of even degree over one exponential, without poles, `a(0)` a rational
constant times a square**: `runSqrtKEWK` on the one root node. -/
def uDecideKEWK (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] => runSqrtKEWK aU e
  | _ => none

/-- **`uDecideKEWK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKEWK_spec (e : UE) (ans : Bool) (h : uDecideKEWK e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKEWK at h
  split at h
  · exact runSqrtKEWK_spec _ e ans h hC x ρ hx hR hG
  · cases h

end Spec

theorem uDecideKEWK_ok : UOK uDecideKEWK :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKEWK_spec e ans h hC hc x ρ hx hR hG

/-- The deciders of a remainder: `relDKW`, then `uDecideKEWK`. -/
def relDKWK (e : UE) : Option Bool :=
  (relDKW e).orElse fun _ ↦ uDecideKEWK e

theorem relDKWK_ok : UOK relDKWK := relDKW_ok.orElse uDecideKEWK_ok

/-- **The relation case** (`uDecideRelXEW` with `relDKWK` on the remainders). -/
def uDecideRelXEWK (e : UE) : Option Bool :=
  uDecideRelE (fun e' ↦ (relDKWK e').orElse fun _ ↦ uDecideRelE relDKWK e') e

theorem uDecideRelXEWK_ok : UOK uDecideRelXEWK :=
  uDecideRelE_ok _ (relDKWK_ok.orElse (uDecideRelE_ok relDKWK relDKWK_ok))

/-- **`uDecideRelXEWK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelXEWK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelXEWK e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelXEWK_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`uDecideKEWK` after the normalization** of a Laurent radicand in `exp b` (`lauData`). -/
def uDecideLauFWK (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b (.cst 0) a e).bind fun p ↦ uDecideKEWK p.2
  | _ => none

section Lau

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideLauFWK` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauFWK_spec (b e : UE) (ans : Bool) (h : uDecideLauFWK b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauFWK at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideKEWK_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

end Lau

end Uni
