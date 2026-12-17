import RischTragerBronstein.Transcendence.SchanuelLog
import RischTragerBronstein.Mixed.ConstBaseSpec
import RischTragerBronstein.Mixed.UnifiedLogRatio
import RischTragerBronstein.Mixed.TrigMu2

/-!
# The transcendence hypotheses of the tool hold in the real model (by Schanuel's theorem)

The deciders of the tool name hypotheses on the constants (`Prop` arguments of their theorems):
`LogQ` (`Mixed/ConstBaseSpec.lean`), `LogRel` (`Mixed/UnifiedLogProd.lean`), `LogRelGS`
(`Mixed/UnifiedLogRatio.lean`), the fifth clause of `Realizes` (`Mixed/Unified.lean`: `log c`
transcendental for rational `c ≠ 1`), the embedding of `ℚ(M)(L)` used by `Tower.decideExpExp`
for two constant bases (`lam2Decide` in `CLI/Parse.lean`) and `MuIndep` (`Mixed/TrigMu2.lean`).
Here they are proved for the values of the real logarithm (and of the complex exponential at
algebraic points for `MuIndep`), in any field `E` with `ℝ → E` (`algebraMap ℝ E`, injective as
`ℝ` is a field), from the consequences of Schanuel's theorem in
`Transcendence/SchanuelLog.lean`. `#print axioms` of each: `propext`, `Classical.choice`,
`Quot.sound`, `RTB.Schanuel.schanuel`.

* `logQ_real`, `logRel_real`, `logRelGS_real`, `realizes_log_real` (and `logLin_real`, which
  needs no Schanuel);
* `lam2_transc_real`, `lam2_embed_real`: `log c₂` is transcendental over `ℚ` and `log c₁` over
  `ℚ(log c₂)`, so `ℚ(M)(L) = RFC.RatFuncC (RFC.RatFuncC ℚ)` embeds with `L ↦ log c₁`,
  `M ↦ log c₂` (multiplicatively independent positive rationals `c₁`, `c₂`);
* `mu_transc_of_algebraic`: `exp(i h)`, `exp h`, `cos h` transcendental for algebraic `h ≠ 0`
  (the hypotheses of `UOKS` and of `tDecideSA`/`tDecideSN` for those values);
* `muIndep_of_algebraic`: `MuIndep (exp α₁) (exp α₂)` for `ℚ`-linearly independent algebraic
  `α₁`, `α₂` (e.g. `αⱼ = i hⱼ`, `hⱼ` real algebraic), through any `ℂ →+* F`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Uni

open UE RTB.Schanuel

section Real

variable {E : Type*} [Field E] [CharZero E] [Algebra ℝ E]

/-- **A real number transcendental over `ℚ` stays transcendental in `E`.** -/
lemma transc_real {r : ℝ} (h : Transcendental ℚ r) :
    RFC.Transc (algebraMap ℚ E) (algebraMap ℝ E r) := by
  intro P hP h0
  have hc : algebraMap ℚ E = (algebraMap ℝ E).comp (algebraMap ℚ ℝ) := RingHom.ext_rat _ _
  rw [hc, ← Polynomial.hom_eval₂] at h0
  have : P.eval₂ (algebraMap ℚ ℝ) r = 0 := (algebraMap ℝ E).injective (by rw [h0, map_zero])
  exact h ⟨P, hP, by rw [aeval_def]; exact this⟩

/-- The sum of a `LogQ` word is the logarithm of its product. -/
lemma logQ_sum (ρ : UE → E) (e : UE)
    (hρ : ∀ a c, UE.log a ∈ e.nodes → cval a = some c → 0 < c →
      ρ (.log a) = algebraMap ℝ E (Real.log c)) :
    ∀ l : List (UE × ℤ), (∀ q ∈ l, ∃ a c, q.1 = .log a ∧ q.1 ∈ e.nodes ∧ cval a = some c ∧ 0 < c) →
      0 < formPi l ∧
        (l.map fun q ↦ (q.2 : E) * ρ q.1).sum = algebraMap ℝ E (Real.log (formPi l))
  | [], _ => by simp [formPi]
  | q :: l, h => by
    obtain ⟨a, c, hq, hn, hc, hc0⟩ := h q (List.mem_cons_self ..)
    obtain ⟨ih0, ih⟩ := logQ_sum ρ e hρ l fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have hlc : logCv q.1 = c := by rw [hq, logCv, hc]; rfl
    have hfp : formPi (q :: l) = c ^ q.2 * formPi l := by
      simp only [formPi, List.map_cons, List.prod_cons, hlc]
    have hρq : ρ q.1 = algebraMap ℝ E (Real.log c) := by
      rw [hq]; exact hρ a c (hq ▸ hn) hc hc0
    refine ⟨by rw [hfp]; exact mul_pos (zpow_pos hc0 _) ih0, ?_⟩
    rw [List.map_cons, List.sum_cons, ih, hρq, hfp]
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
    have hf' : (0 : ℝ) < formPi l := by exact_mod_cast ih0
    push_cast
    rw [Real.log_mul (zpow_pos hc' _).ne' hf'.ne', Real.log_zpow, map_add, map_mul, map_intCast]

/-- **`LogQ` holds for the real logarithm** (Hermite–Lindemann, from Schanuel's theorem): when the
constant logarithm nodes `log a` (`a` of rational value `c > 0`) have the values `log c`. -/
theorem logQ_real (ρ : UE → E) (e : UE)
    (hρ : ∀ a c, UE.log a ∈ e.nodes → cval a = some c → 0 < c →
      ρ (.log a) = algebraMap ℝ E (Real.log c)) : LogQ ρ e := by
  intro l hl
  obtain ⟨h0, hs⟩ := logQ_sum ρ e hρ l hl
  refine ⟨fun h1 ↦ by rw [hs, h1]; simp, fun h1 ↦ ?_⟩
  rw [hs]
  exact transc_real (transcendental_real_log h0 h1)

/-- The sum of a `LogRel` word is the logarithm of its product. -/
lemma logRel_sum (ρ : UE → E) (e : UE)
    (hρ : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → 0 < c →
      ρ (.log (.cst c)) = algebraMap ℝ E (Real.log c)) :
    ∀ l : List (ℚ × ℤ), (∀ p ∈ l, UE.log (.cst p.1) ∈ e.nodes ∧ 0 < p.1) →
      0 < (l.map fun p ↦ p.1 ^ p.2).prod ∧
        (l.map fun p ↦ (p.2 : E) * ρ (.log (.cst p.1))).sum =
          algebraMap ℝ E (Real.log ((l.map fun p ↦ p.1 ^ p.2).prod : ℚ))
  | [], _ => by simp
  | p :: l, h => by
    obtain ⟨hn, hc0⟩ := h p (List.mem_cons_self ..)
    obtain ⟨ih0, ih⟩ := logRel_sum ρ e hρ l fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    refine ⟨by
      rw [List.map_cons, List.prod_cons]; exact mul_pos (zpow_pos hc0 _) ih0, ?_⟩
    rw [List.map_cons, List.sum_cons, ih, hρ p.1 hn hc0, List.map_cons, List.prod_cons]
    have hc' : (0 : ℝ) < p.1 := by exact_mod_cast hc0
    have hf' : (0 : ℝ) < ((l.map fun p ↦ p.1 ^ p.2).prod : ℚ) := by exact_mod_cast ih0
    rw [Rat.cast_mul, Rat.cast_zpow, Real.log_mul (zpow_pos hc' _).ne' hf'.ne', Real.log_zpow,
      map_add, map_mul, map_intCast]

/-- **`LogRel` holds for the real logarithm** (Hermite–Lindemann, from Schanuel's theorem). -/
theorem logRel_real (ρ : UE → E) (e : UE)
    (hρ : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → 0 < c →
      ρ (.log (.cst c)) = algebraMap ℝ E (Real.log c)) : LogRel ρ e := by
  intro l hl h1
  obtain ⟨h0, hs⟩ := logRel_sum ρ e hρ l hl
  rw [hs]
  exact transc_real (transcendental_real_log h0 h1)

/-- `LogLin` for the real logarithm (unconditional: `log` is injective on positive reals; no
Schanuel). -/
theorem logLin_real (ρ : UE → E) (e : UE)
    (hρ : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → 0 < c →
      ρ (.log (.cst c)) = algebraMap ℝ E (Real.log c)) : LogLin ρ e := by
  intro l hl hs
  obtain ⟨h0, hsum⟩ := logRel_sum ρ e hρ l hl
  rw [hsum] at hs
  have hl0 : Real.log (((l.map fun p ↦ p.1 ^ p.2).prod : ℚ) : ℝ) = 0 :=
    (algebraMap ℝ E).injective (by rw [hs, map_zero])
  have h1 := Real.eq_one_of_pos_of_log_eq_zero (by exact_mod_cast h0) hl0
  exact_mod_cast h1

/-- **`LogRelGS` holds for the real logarithm** (Gelfond–Schneider for rationals, from
Schanuel's theorem: `log c`, `log d` algebraically independent). -/
theorem logRelGS_real (ρ : UE → E) (e : UE)
    (hρ : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → 0 < c →
      ρ (.log (.cst c)) = algebraMap ℝ E (Real.log c)) : LogRelGS ρ e := by
  intro c d hc hd hc0 hd0 hind
  rw [hρ c hc hc0, hρ d hd hd0, ← map_div₀]
  exact transc_real (transcendental_log_div hc0 hd0 hind)

/-- **The fifth clause of `Realizes` holds for the real logarithm** (Hermite–Lindemann, from
Schanuel's theorem): `log c` is transcendental over `ℚ` for the rational constants `c ≠ 1` of
the logarithm nodes, given `c ≠ 0, −1` (`Real.log 0 = Real.log (−1) = 0`). -/
theorem realizes_log_real (ρ : UE → E) (e : UE)
    (hρ : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → ρ (.log (.cst c)) = algebraMap ℝ E (Real.log c))
    (hc : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → c ≠ 0 ∧ c ≠ -1) :
    ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → c ≠ 1 →
      ∀ P : ℚ[X], P ≠ 0 → P.eval₂ (algebraMap ℚ E) (ρ (.log (.cst c))) ≠ 0 := by
  intro c hn h1
  obtain ⟨h0, h2⟩ := hc c hn
  rw [hρ c hn]
  exact transc_real (transcendental_real_log' h0 h1 h2)

/-- `log c₁`, `log c₂` algebraically independent in `E`. -/
lemma algIndep_log₂_E {c₁ c₂ : ℚ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hind : ∀ p q : ℤ, c₁ ^ p = c₂ ^ q → p = 0 ∧ q = 0) :
    AlgebraicIndependent ℚ ![algebraMap ℝ E (Real.log c₁), algebraMap ℝ E (Real.log c₂)] := by
  have h := (algebraicIndependent_real_log₂ h₁ h₂ hind).map'
    (f := (algebraMap ℝ E).toRatAlgHom) (algebraMap ℝ E).injective
  convert h using 1
  ext i; fin_cases i <;> rfl

/-- **The two constants of `lam2Decide`** (`ℚ(M)(L)`, `L = log c₁`, `M = log c₂`):
`M` is transcendental over `ℚ` and `L` over `ℚ(M)`, for multiplicatively independent positive
rationals (from Schanuel's theorem). -/
theorem lam2_transc_real {c₁ c₂ : ℚ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hind : ∀ p q : ℤ, c₁ ^ p = c₂ ^ q → p = 0 ∧ q = 0) :
    ∃ hM : RFC.Transc (algebraMap ℚ E) (algebraMap ℝ E (Real.log c₂)),
      RFC.Transc (RFC.evalHom hM) (algebraMap ℝ E (Real.log c₁)) := by
  set L := algebraMap ℝ E (Real.log c₁)
  set M := algebraMap ℝ E (Real.log c₂)
  have hA : AlgebraicIndependent ℚ ![L, M] := algIndep_log₂_E h₁ h₂ hind
  have hMt : Transcendental ℚ M := by simpa using hA.transcendental 1
  have hM : RFC.Transc (algebraMap ℚ E) M := fun P hP h0 ↦ hMt ⟨P, hP, by rwa [aeval_def]⟩
  refine ⟨hM, ?_⟩
  have hs : (![L, M] '' {1} : Set E) = {M} := by simp
  have ht := hA.transcendental_adjoin (s := {1}) (i := 0) (by simp)
  rw [hs] at ht
  have ht' : Transcendental (IntermediateField.adjoin ℚ ({M} : Set E)) L :=
    IntermediateField.transcendental_adjoin_iff.mpr ht
  set F := IntermediateField.adjoin ℚ ({M} : Set E)
  have hmem : ∀ x, RFC.evalHom hM x ∈ F := by
    intro x
    induction x using Quotient.inductionOn with
    | h a =>
      rw [RFC.evalHom_quot]
      have hp : ∀ p : ℚ[X], p.eval₂ (algebraMap ℚ E) M ∈ F := fun p ↦ by
        rw [← aeval_def]
        exact IntermediateField.algebra_adjoin_le_adjoin ℚ ({M} : Set E)
          (Polynomial.aeval_mem_adjoin_singleton ℚ M)
      exact div_mem (hp _) (hp _)
  let ψ : RFC.RatFuncC ℚ →+* F := (RFC.evalHom hM).codRestrict F hmem
  have hψ : (algebraMap F E).comp ψ = RFC.evalHom hM := by ext x; rfl
  intro P hP h0
  apply ht'
  refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hP, ?_⟩
  rw [aeval_def, Polynomial.eval₂_map, hψ]
  exact h0

/-- **`ℚ(M)(L)` embeds** with `L ↦ log c₁`, `M ↦ log c₂`: the field-generic theorems over
`RFC.RatFuncC (RFC.RatFuncC ℚ)` (`Tower.decideExpExp_spec`, `Computable/ExpExpReal.lean`) apply
to the functions `c₁ˣ`, `c₂ˣ`. -/
theorem lam2_embed_real {c₁ c₂ : ℚ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hind : ∀ p q : ℤ, c₁ ^ p = c₂ ^ q → p = 0 ∧ q = 0) :
    ∃ ι : RFC.RatFuncC (RFC.RatFuncC ℚ) →+* E, Function.Injective ι ∧
      ι RFC.tvar = algebraMap ℝ E (Real.log c₁) ∧
      ι (algebraMap (RFC.RatFuncC ℚ) (RFC.RatFuncC (RFC.RatFuncC ℚ)) RFC.tvar) =
        algebraMap ℝ E (Real.log c₂) := by
  obtain ⟨hM, hL⟩ := lam2_transc_real (E := E) h₁ h₂ hind
  refine ⟨RFC.evalHom hL, (RFC.evalHom hL).injective, RFC.evalHom_tvar hL, ?_⟩
  rw [RFC.evalHom_cst, RFC.evalHom_tvar]

end Real

/-- **`MuIndep` from Lindemann–Weierstrass** (a consequence of Schanuel's theorem): for
`ℚ`-linearly independent algebraic `α₁`, `α₂` (e.g. `αⱼ = i hⱼ` with `hⱼ` algebraic),
`exp α₁`, `exp α₂` are algebraically independent, in any field `F` receiving `ℂ`. -/
theorem muIndep_of_algebraic {F : Type*} [Field F] [CharZero F] (f : ℂ →+* F) (α : Fin 2 → ℂ)
    (hα : LinearIndependent ℚ α) (ha : ∀ i, IsAlgebraic ℚ (α i)) :
    MuIndep (f (Complex.exp (α 0))) (f (Complex.exp (α 1))) := by
  have hF := (lindemannWeierstrass α hα ha).map' (f := f.toRatAlgHom) f.injective
  refine ⟨by simpa using hF.transcendental 0, ?_⟩
  have ht := hF.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  have hs : ((f.toRatAlgHom ∘ Complex.exp ∘ α) '' {0} : Set F) = {f (Complex.exp (α 0))} := by
    simp
  rw [hs] at ht
  exact IntermediateField.transcendental_adjoin_iff.mpr ht

/-- **Transcendence through a ring homomorphism** `ℂ → F`. -/
lemma transcendental_hom {F : Type*} [Field F] [CharZero F] (f : ℂ →+* F) {z : ℂ}
    (h : Transcendental ℚ z) : Transcendental ℚ (f z) :=
  fun ha ↦ h ((isAlgebraic_algHom_iff f.toRatAlgHom f.injective).mp ha)

/-- **The hypothesis of `UOKS`** (`Transcendental ℚ (ρ (US.mu η))`) for the values
`μ = exp(i h)` or `μ = exp(h)`, `h ≠ 0` algebraic (Hermite–Lindemann, from Schanuel's theorem),
and the hypothesis "`P = cos h` transcendental over `ℚ`" of `tDecideSA`/`tDecideSN`, in any field
`F` receiving `ℂ`. -/
theorem mu_transc_of_algebraic {F : Type*} [Field F] [CharZero F] (f : ℂ →+* F) {h : ℂ}
    (hh : IsAlgebraic ℚ h) (h0 : h ≠ 0) :
    Transcendental ℚ (f (Complex.exp (Complex.I * h))) ∧
      Transcendental ℚ (f (Complex.exp h)) ∧ Transcendental ℚ (f (Complex.cos h)) :=
  ⟨transcendental_hom f (transcendental_exp_I_mul hh h0),
    transcendental_hom f (transcendental_exp hh h0),
    transcendental_hom f (transcendental_cos hh h0)⟩

end Uni
