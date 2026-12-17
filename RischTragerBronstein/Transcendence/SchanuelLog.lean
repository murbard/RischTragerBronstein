import RischTragerBronstein.Transcendence.Schanuel
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Consequences of Schanuel's theorem

From the axiom `RTB.Schanuel.schanuel` (`Transcendence/Schanuel.lean`) and the three standard
axioms:
* `algebraicIndependent_of_isAlgebraic_exp`: `ℚ`-linearly independent `z₁, …, zₙ` with algebraic
  `exp zᵢ` are algebraically independent over `ℚ`;
* `algebraicIndependent_of_gens` (the general form), `lindemannWeierstrass`: the `exp αᵢ` of
  `ℚ`-linearly independent algebraic `αᵢ` are algebraically independent;
* `transcendental_exp`: `exp α` is transcendental for algebraic `α ≠ 0` (Hermite–Lindemann);
* `transcendental_exp_I_mul`, `transcendental_cos`: `exp(i h)` and `cos h` for algebraic
  `h ≠ 0`;
* `transcendental_of_exp`: `z` is transcendental when `exp z` is algebraic and `z ≠ 0`
  (in particular `Complex.log α` for algebraic `α ≠ 0, 1`: `transcendental_complex_log`);
* `linearIndependent_real_log`, `algebraicIndependent_real_log`: the logarithms of
  multiplicatively independent positive rationals are `ℚ`-linearly, hence algebraically,
  independent; `transcendental_real_log`: `log c` is transcendental for rational `c > 0`, `c ≠ 1`.
-/

open Cardinal Set

namespace RTB.Schanuel

/-! ### The field of Schanuel's statement -/

/-- `ℚ(z, exp z)`. -/
noncomputable abbrev SF {n : ℕ} (z : Fin n → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))

lemma z_mem {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : z i ∈ SF z :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)

lemma exp_mem {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : Complex.exp (z i) ∈ SF z :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)

/-- An element of `ℚ(z, exp z)` algebraic over `ℚ` in `ℂ` is algebraic over `ℚ` in the field. -/
lemma isAlgebraic_in {n : ℕ} {z : Fin n → ℂ} (w : SF z) (h : IsAlgebraic ℚ (w : ℂ)) :
    IsAlgebraic ℚ w :=
  (isAlgebraic_algHom_iff (SF z).val Subtype.val_injective).mp h

/-- **The field is algebraic over a subset `s`** when the generators `zᵢ`, `exp zᵢ` are algebraic
over `ℚ(s)`. -/
theorem isAlgebraic_of_gens {n : ℕ} (z : Fin n → ℂ) (s : Set (SF z))
    (h : ∀ w : SF z, (w : ℂ) ∈ Set.range z ∪ Set.range (Complex.exp ∘ z) →
      IsAlgebraic (IntermediateField.adjoin ℚ s) w) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ s) (SF z) := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set F' := IntermediateField.adjoin ℚ s
  let C : IntermediateField ℚ (SF z) := (algebraicClosure F' (SF z)).restrictScalars ℚ
  have hle : SF z ≤ C.map (SF z).val := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    have hyK : y ∈ SF z := IntermediateField.subset_adjoin _ _ hy
    refine ⟨⟨y, hyK⟩, ?_, rfl⟩
    change (⟨y, hyK⟩ : SF z) ∈ algebraicClosure F' (SF z)
    rw [mem_algebraicClosure_iff]
    exact h _ hy
  constructor
  intro w
  obtain ⟨w', hw', hww'⟩ := hle w.2
  have : w' = w := Subtype.ext hww'
  subst this
  exact mem_algebraicClosure_iff.mp hw'

/-- **Schanuel bound through a generating set**: `n ≤ #s` when the generators are algebraic over
`ℚ(s)`. -/
theorem le_card {n : ℕ} {z : Fin n → ℂ} (hz : LinearIndependent ℚ z) (s : Set (SF z))
    (h : ∀ w : SF z, (w : ℂ) ∈ Set.range z ∪ Set.range (Complex.exp ∘ z) →
      IsAlgebraic (IntermediateField.adjoin ℚ s) w) :
    (n : Cardinal) ≤ #s := by
  have := isAlgebraic_of_gens z s h
  exact (schanuel n z hz).trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ s)

/-- **Algebraic independence through a generating family**: if each generator `zᵢ`, `exp zᵢ` of
`ℚ(z, exp z)` is algebraic over `ℚ` or one of the `yⱼ` (`yⱼ ∈ ℚ(z, exp z)`), then
`y₁, …, yₙ` are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_of_gens {n : ℕ} {z : Fin n → ℂ} (hz : LinearIndependent ℚ z)
    (y : Fin n → ℂ) (hy : ∀ i, y i ∈ SF z)
    (h : ∀ w ∈ Set.range z ∪ Set.range (Complex.exp ∘ z), IsAlgebraic ℚ w ∨ w ∈ Set.range y) :
    AlgebraicIndependent ℚ y := by
  let x : Fin n → SF z := fun i ↦ ⟨y i, hy i⟩
  have h' : ∀ w : SF z, (w : ℂ) ∈ Set.range z ∪ Set.range (Complex.exp ∘ z) →
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) w := by
    intro w hw
    rcases h _ hw with ha | ⟨i, hi⟩
    · exact (isAlgebraic_in w ha).tower_top _
    · have : w = x i := Subtype.ext hi.symm
      subst this
      exact isAlgebraic_algebraMap
        (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range x))
  have := isAlgebraic_of_gens z (Set.range x) h'
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x
    (by rw [Cardinal.mk_fin]; exact schanuel n z hz)
  exact hb.1.map' (f := (SF z).val) Subtype.val_injective

/-- **Algebraic independence**: `ℚ`-linearly independent `zᵢ` with `exp zᵢ` algebraic over `ℚ`
are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_of_isAlgebraic_exp {n : ℕ} (z : Fin n → ℂ)
    (hz : LinearIndependent ℚ z) (he : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) :
    AlgebraicIndependent ℚ z :=
  algebraicIndependent_of_gens hz z (z_mem z) (by
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (he i))

/-- **Lindemann–Weierstrass**: for `ℚ`-linearly independent algebraic `αᵢ`, the `exp αᵢ` are
algebraically independent over `ℚ`. -/
theorem lindemannWeierstrass {n : ℕ} (α : Fin n → ℂ) (hα : LinearIndependent ℚ α)
    (ha : ∀ i, IsAlgebraic ℚ (α i)) : AlgebraicIndependent ℚ (Complex.exp ∘ α) :=
  algebraicIndependent_of_gens hα _ (exp_mem α) (by
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl (ha i)
    · exact Or.inr ⟨i, rfl⟩)

/-! ### One number: Hermite–Lindemann and logarithms -/

lemma linearIndependent_one {z : ℂ} (hz : z ≠ 0) : LinearIndependent ℚ ![z] := by
  rw [linearIndependent_unique_iff]; simpa using hz

/-- **`z` is transcendental when `z ≠ 0` and `exp z` is algebraic.** -/
theorem transcendental_of_exp {z : ℂ} (hz : z ≠ 0) (he : IsAlgebraic ℚ (Complex.exp z)) :
    Transcendental ℚ z := by
  have h := algebraicIndependent_of_isAlgebraic_exp ![z] (linearIndependent_one hz)
    (fun i ↦ by fin_cases i; simpa using he)
  simpa using algebraicIndependent_unique_type_iff.mp h

/-- **Hermite–Lindemann**: `exp α` is transcendental for algebraic `α ≠ 0`. -/
theorem transcendental_exp {α : ℂ} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) :
    Transcendental ℚ (Complex.exp α) :=
  fun he ↦ transcendental_of_exp h0 he hα

/-- **`log α` is transcendental** for algebraic `α ≠ 0, 1`. -/
theorem transcendental_complex_log {α : ℂ} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    Transcendental ℚ (Complex.log α) := by
  refine transcendental_of_exp (fun h ↦ h1 ?_) (by rwa [Complex.exp_log h0])
  rw [← Complex.exp_log h0, h, Complex.exp_zero]

/-- `ℝ → ℂ` as a `ℚ`-algebra map. -/
noncomputable abbrev ofRealQ : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ

lemma transcendental_of_ofReal {r : ℝ} (h : Transcendental ℚ (r : ℂ)) : Transcendental ℚ r :=
  fun ha ↦ h ((isAlgebraic_algHom_iff ofRealQ Complex.ofReal_injective).mpr ha)

lemma isAlgebraic_ratCast (c : ℚ) : IsAlgebraic ℚ ((c : ℝ) : ℂ) := by
  have := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) c
  simpa [Complex.ofReal_ratCast] using this

/-- **`log c` is transcendental** for rational `c > 0`, `c ≠ 1` (Hermite–Lindemann). -/
theorem transcendental_real_log {c : ℚ} (hc : 0 < c) (h1 : c ≠ 1) :
    Transcendental ℚ (Real.log c) := by
  apply transcendental_of_ofReal
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine transcendental_of_exp ?_ ?_
  · rw [Ne, Complex.ofReal_eq_zero]
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · exact hc'.ne' h
    · exact h1 (by exact_mod_cast h)
    · linarith
  · rw [← Complex.ofReal_exp, Real.exp_log hc']
    exact isAlgebraic_ratCast c

/-- **`log c` is transcendental** for rational `c ≠ 0, ±1` (`log c = log |c|`). -/
theorem transcendental_real_log' {c : ℚ} (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ -1) :
    Transcendental ℚ (Real.log c) := by
  have : Real.log c = Real.log ((|c| : ℚ) : ℝ) := by
    rw [Rat.cast_abs, Real.log_abs]
  rw [this]
  refine transcendental_real_log (abs_pos.mpr h0) ?_
  intro h
  rcases abs_eq (zero_le_one) |>.mp h with h | h
  · exact h1 h
  · exact h2 h

/-! ### Logarithms of multiplicatively independent rationals -/

/-- **Linear independence** of the logarithms of multiplicatively independent positive
rationals (unique factorisation is not needed: an integer relation `∑ kᵢ log cᵢ = 0` gives
`∏ cᵢ^{kᵢ} = 1`). -/
theorem linearIndependent_real_log {n : ℕ} (c : Fin n → ℚ) (hpos : ∀ i, 0 < c i)
    (hind : ∀ k : Fin n → ℤ, ∏ i, c i ^ k i = 1 → k = 0) :
    LinearIndependent ℚ (fun i ↦ Real.log (c i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set D : ℕ := ∏ j, (g j).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by exact_mod_cast (g j).den_nz
  have hdvd : ∀ j, (g j).den ∣ D := fun j ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let k : Fin n → ℤ := fun j ↦ (g j).num * ((D / (g j).den : ℕ) : ℤ)
  have hk : ∀ j, (k j : ℚ) = g j * D := by
    intro j
    obtain ⟨m, hm⟩ := hdvd j
    have hd0 : (g j).den ≠ 0 := (g j).den_nz
    simp only [k, hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd0)]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hpos' : ∀ j, (0 : ℝ) < c j := fun j ↦ by exact_mod_cast hpos j
  have hsum : ∑ j, (k j : ℝ) * Real.log (c j) = 0 := by
    have : ∀ j, (k j : ℝ) = (D : ℝ) * (g j : ℝ) := by
      intro j
      have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hk j)
      push_cast at this
      rw [this]; ring
    simp_rw [this, mul_assoc, ← Finset.mul_sum]
    have hg' : ∑ j, (g j : ℝ) * Real.log (c j) = 0 := by
      simpa [Rat.smul_def] using hg
    rw [hg', mul_zero]
  have hprod : ∏ j, ((c j : ℝ)) ^ k j = 1 := by
    have hp : 0 < ∏ j, ((c j : ℝ)) ^ k j :=
      Finset.prod_pos fun j _ ↦ zpow_pos (hpos' j) _
    apply Real.eq_one_of_pos_of_log_eq_zero hp
    rw [Real.log_prod (fun j _ ↦ (zpow_pos (hpos' j) _).ne')]
    simp_rw [Real.log_zpow]
    exact hsum
  have hq : ∏ j, c j ^ k j = 1 := by exact_mod_cast hprod
  have h0 := congrFun (hind k hq) i
  have : (k i : ℚ) = 0 := by simp [h0]
  rw [hk i] at this
  exact (mul_eq_zero.mp this).resolve_right hD0

/-- **Algebraic independence** of the logarithms of multiplicatively independent positive
rationals (Schanuel with `zᵢ = log cᵢ`, `exp zᵢ = cᵢ` algebraic). -/
theorem algebraicIndependent_real_log {n : ℕ} (c : Fin n → ℚ) (hpos : ∀ i, 0 < c i)
    (hind : ∀ k : Fin n → ℤ, ∏ i, c i ^ k i = 1 → k = 0) :
    AlgebraicIndependent ℚ (fun i ↦ Real.log (c i)) := by
  have hli := linearIndependent_real_log c hpos hind
  have hz : LinearIndependent ℚ (ofRealQ ∘ fun i ↦ Real.log (c i)) :=
    hli.map' ofRealQ.toLinearMap (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
  refine AlgebraicIndependent.of_comp ofRealQ
    (algebraicIndependent_of_isAlgebraic_exp _ hz fun i ↦ ?_)
  have hc : (0 : ℝ) < c i := by exact_mod_cast hpos i
  change IsAlgebraic ℚ (Complex.exp ((Real.log (c i) : ℝ) : ℂ))
  rw [← Complex.ofReal_exp, Real.exp_log hc]
  exact isAlgebraic_ratCast (c i)

/-- **Two bases**: `log c`, `log d` algebraically independent for multiplicatively independent
positive rationals `c`, `d`. -/
theorem algebraicIndependent_real_log₂ {c d : ℚ} (hc : 0 < c) (hd : 0 < d)
    (hind : ∀ p q : ℤ, c ^ p = d ^ q → p = 0 ∧ q = 0) :
    AlgebraicIndependent ℚ ![Real.log c, Real.log d] := by
  have h := algebraicIndependent_real_log ![c, d] (fun i ↦ by fin_cases i <;> simpa)
    (fun k hk ↦ by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hk
      have hk' : c ^ k 0 = d ^ (-k 1) := by
        rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hk
      obtain ⟨h0, h1⟩ := hind _ _ hk'
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1)
  convert h using 1
  ext i; fin_cases i <;> simp

/-- **A ratio of algebraically independent elements is transcendental.** -/
theorem transcendental_div_of_algebraicIndependent {A : Type*} [Field A] [Algebra ℚ A] {a b : A}
    (h : AlgebraicIndependent ℚ ![a, b]) : Transcendental ℚ (a / b) := by
  intro hr
  have hb : b ≠ 0 := by simpa using h.ne_zero 1
  have ht := h.transcendental_adjoin (s := {1}) (i := 0) (by simp)
  have hs : (![a, b] '' {1} : Set A) = {b} := by simp
  rw [hs] at ht
  apply ht
  have hrb : a = a / b * b := by field_simp
  rw [hrb]
  refine IsAlgebraic.mul
    (hr.extendScalars (algebraMap ℚ (Algebra.adjoin ℚ ({b} : Set A))).injective) ?_
  exact isAlgebraic_algebraMap
    (⟨b, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin ℚ ({b} : Set A))

/-- **Gelfond–Schneider for logarithms of rationals**: `log c / log d` is transcendental for
multiplicatively independent positive rationals `c`, `d`. -/
theorem transcendental_log_div {c d : ℚ} (hc : 0 < c) (hd : 0 < d)
    (hind : ∀ p q : ℤ, c ^ p = d ^ q → p = 0 ∧ q = 0) :
    Transcendental ℚ (Real.log c / Real.log d) :=
  transcendental_div_of_algebraicIndependent (algebraicIndependent_real_log₂ hc hd hind)

/-! ### `exp(i h)`, `exp h`, `cos h` for algebraic `h` -/

lemma isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp [Complex.I_sq]⟩
  intro h
  have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h
  simp [Polynomial.coeff_one] at this

/-- **`exp(i h)` is transcendental** for algebraic `h ≠ 0` (Hermite–Lindemann). -/
theorem transcendental_exp_I_mul {h : ℂ} (hh : IsAlgebraic ℚ h) (h0 : h ≠ 0) :
    Transcendental ℚ (Complex.exp (Complex.I * h)) :=
  transcendental_exp (isAlgebraic_I.mul hh) (mul_ne_zero Complex.I_ne_zero h0)

/-- **`cos h` is transcendental** for algebraic `h ≠ 0`: `μ = exp(i h)` is a root of
`X² − 2 cos(h) X + 1`, so it would be algebraic. -/
theorem transcendental_cos {h : ℂ} (hh : IsAlgebraic ℚ h) (h0 : h ≠ 0) :
    Transcendental ℚ (Complex.cos h) := by
  intro hc
  set μ := Complex.exp (Complex.I * h)
  have hμ0 : μ ≠ 0 := Complex.exp_ne_zero _
  have hcos : Complex.cos h = (μ + μ⁻¹) / 2 := by
    rw [Complex.cos, ← Complex.exp_neg]
    simp only [μ]
    ring_nf
  set K := IntermediateField.adjoin ℚ ({Complex.cos h} : Set ℂ)
  have hK : Algebra.IsAlgebraic ℚ K :=
    IntermediateField.isAlgebraic_adjoin_simple (isAlgebraic_iff_isIntegral.mp hc)
  let a : K := ⟨2 * Complex.cos h, mul_mem (by
    exact_mod_cast (K.algebraMap_mem (2 : ℚ)))
    (IntermediateField.subset_adjoin ℚ _ rfl)⟩
  have hμK : IsAlgebraic K μ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1, ?_, ?_⟩
    · intro hp
      have := congrArg (fun p : Polynomial K ↦ p.coeff 2) hp
      simp [Polynomial.coeff_one] at this
    · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_one]
      change μ ^ 2 - (2 * Complex.cos h) * μ + 1 = 0
      rw [hcos]
      field_simp
      ring
  exact transcendental_exp_I_mul hh h0 (hμK.restrictScalars ℚ)

end RTB.Schanuel
