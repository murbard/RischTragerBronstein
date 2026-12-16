import RischTragerBronstein.Mixed.NKShear
import RischTragerBronstein.Mixed.SysExpB

/-!
# Moser / Barkatou rank reduction at multiple finite poles

For coupled Risch differential systems `Y′ + (A₀ / q) Y = G₀ / h` over `K(t)` (`t′ = w₀ + b t`),
when an irreducible normal polynomial `p ∈ K[t]` divides `q` to multiplicity `k ≥ 2` (`p² ∣ q`) and
the leading matrix `A₀ mod p` is singular (`p ∣ det A₀`), the naive indicial polynomial
`det(A₀ − E q′ I)` vanishes identically modulo `p` (since `p ∣ q′`) and `indBound2` fails.

Here we formalize Moser (1960) / Barkatou (1995) local rank and pole-order reduction for `2 × 2`
(and unimodular `n × n`) coupled Risch systems, together with complete multiple-pole valuation
bounds and an executable `SolverSpec`-preserving Moser pre-reducer plugging into `SysPrim*` and
`SysExp*`:

* **Unimodular polynomial gauges** (`unimodA`, `sysSol_unimod_fwd`, `sysSol_unimod_bwd`,
  `sysSol_unimod_iff`, `unimod2_mul_eq_one`): for `U, U⁻¹ ∈ Mₙ(K[t])` with `U⁻¹ U = U U⁻¹ = 1`,
  `Y = U W` transforms `Y′ + (A₀/q) Y = G₀/h` equivalentially into
  `W′ + ((U⁻¹ A₀ U + q U⁻¹ D(U)) / q) W = (U⁻¹ G₀) / h` without introducing poles; from any
  coprime left-kernel vector `(v₀, v₁)` of `A₀ mod p` (`a₀ v₀ + b₀ v₁ = 1`), `U` and `U⁻¹` are
  explicit polynomial matrices placing the kernel in row `1`.
* **Pole cancellation and shearing transformations** (`sysSol_cancel_pole_iff`, `moserShearA`,
  `sysSol_moserShear_fwd`, `sysSol_moserShear_bwd`, **`moser_shear_equiv`**): in a kernel basis
  where row `1` of `B₀` is divisible by `p`, the shearing `W = diag(1, p) Z`
  (`Y = (U diag(1, p)) Z`) preserves the matrix denominator `q = p q′`, maps `B₀` to
  `A_new = !![b₀₀, p b₀₁; c₁₀, p c₁₁ + q′ D(p)]`, and satisfies the exact rational-solution
  equivalence `∃ Y d, d ≠ 0 ∧ SysSol … Y d ↔ ∃ Z d, d ≠ 0 ∧ SysSol … Z d`.
* **Moser invariant and termination measure** (`moserRank`, `moserInv`, `moserMeasure`,
  `moserRank_unimod_eq`, `moserMeasure_cancel_lt`, `moserRank_shear_le`, `moserMeasure_shear_lt`):
  `(max(0, k − 1), rank(A₀ mod p))` with linear measure `3 (k − 1) + rank(A₀ mod p)` strictly
  decreases on rank-`0` pole cancellation (`k ↦ k − 1`) and on Moser-reducible rank-`1` shears
  (`rank 1 ↦ 0` when `p² ∣ q`), never increasing rank on any shear (`rank ≤ 1`).
* **Denominator bounds at Moser-irreducible multiple poles** (`sys_den_pole_mult_inv`,
  `sys_den_pole_ramified`, `sys_den_pole_split2`): at `k ≥ 2`, invertible `A₀ mod p` and ramified
  rank-`1` irregular poles (`p ∣ b₀₀`, `p ∤ b₀₁`, `p ∤ c₁₀`) force `e ≤ s` (no poles beyond `h`),
  while unramified split `k = 2` poles (`p ∤ b₀₀`, `p ∣ b₀₁`) satisfy the reduced scalar indicial
  divisibility `p ∣ c₁₁ − e r D(p)`.
* **Executable `SolverSpec`-preserving Moser solver** (`moserSolver`, **`MTower.moserSolver_spec`**,
  `primSysMoser`, `expSysMoser`, `exactTMoser`, `nk_iffTMoser`, `nk_iffETMoser`): reduces multiple
  finite poles on `GPoly (LC m)` codes via checked exact divisions and `egcd`-constructed unimodular
  kernel bases before invoking any `SysSolver m` (`primSysC`, `expSysC`, `expSysT`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Tower.Sys

variable {K : Type*} [Field K] [Differential K] [CharZero K] (w0 b : K)

/-! ### Unimodular polynomial gauges `Y = U W` -/

section Unimodular

variable {n : ℕ}

/-- The transformed numerator matrix `U⁻¹ A₀ U + q U⁻¹ D(U)` under `Y = U W` (`U⁻¹ U = 1`). -/
noncomputable def unimodA (q : K[X]) (U Ui : Matrix (Fin n) (Fin n) K[X])
    (A0 : Matrix (Fin n) (Fin n) K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  Ui * A0 * U + q • (Ui * U.map (DzL w0 b))

lemma DzL_mulVec (M : Matrix (Fin n) (Fin n) K[X]) (v : Fin n → K[X]) (i : Fin n) :
    DzL w0 b (M.mulVec v i) =
      (M.map (DzL w0 b)).mulVec v i + M.mulVec (fun k ↦ DzL w0 b (v k)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_add_distrib]
  unfold DzL
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma unimod_deriv_rel (U Ui : Matrix (Fin n) (Fin n) K[X]) (hUiU : Ui * U = 1) :
    Ui * U.map (DzL w0 b) + Ui.map (DzL w0 b) * U = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) K[X] ↦ DzL w0 b (M i j)) hUiU
  have h1 : DzL w0 b ((1 : Matrix (Fin n) (Fin n) K[X]) i j) = 0 := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp [DzL]
  rw [h1] at h
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply,
    ← Finset.sum_add_distrib] at h ⊢
  unfold DzL at h ⊢
  rw [map_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Inverse unimodular gauge undoes `unimodA`. -/
theorem unimodA_inv (q : K[X]) (U Ui : Matrix (Fin n) (Fin n) K[X])
    (hUiU : Ui * U = 1) (hUUi : U * Ui = 1) (A0 : Matrix (Fin n) (Fin n) K[X]) :
    unimodA w0 b q Ui U (unimodA w0 b q U Ui A0) = A0 := by
  have hrel := unimod_deriv_rel w0 b U Ui hUiU
  unfold unimodA
  set U' := U.map (DzL w0 b)
  set Ui' := Ui.map (DzL w0 b)
  calc U * (Ui * A0 * U + q • (Ui * U')) * Ui + q • (U * Ui')
      = (U * Ui) * A0 * (U * Ui) + q • (U * ((Ui * U') * Ui + Ui')) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc, smul_add]
        abel
    _ = A0 := by
        have h0 : (Ui * U') * Ui + Ui' = 0 := by
          calc (Ui * U') * Ui + Ui' = (Ui * U' + Ui' * U) * Ui := by
                rw [Matrix.add_mul, Matrix.mul_assoc Ui' U Ui, hUUi, Matrix.mul_one]
            _ = 0 := by rw [hrel, Matrix.zero_mul]
        rw [hUUi, Matrix.one_mul, Matrix.mul_one, h0, Matrix.mul_zero, smul_zero, add_zero]

/-- **Forward unimodular polynomial gauge**: `Y ↦ W = U⁻¹ Y` preserves `SysSol` with
denominator `d`. -/
theorem sysSol_unimod_fwd (q h : K[X]) (U Ui : Matrix (Fin n) (Fin n) K[X])
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (A0 : Matrix (Fin n) (Fin n) K[X]) (G0 : Fin n → K[X]) (Y : Fin n → K[X]) (d : K[X])
    (hs : SysSol w0 b q h A0 G0 Y d) :
    SysSol w0 b q h (unimodA w0 b q U Ui A0) (Ui.mulVec G0) (Ui.mulVec Y) d := by
  intro i
  have hrel := unimod_deriv_rel w0 b U Ui hUiU
  have hUiv : U.mulVec (Ui.mulVec Y) = Y := by
    rw [Matrix.mulVec_mulVec, hUUi, Matrix.one_mulVec]
  have hD := DzL_mulVec w0 b Ui Y i
  have hA : ∑ j, unimodA w0 b q U Ui A0 i j * Ui.mulVec Y j =
      (Ui.mulVec (A0.mulVec Y)) i - q * (Ui.map (DzL w0 b)).mulVec Y i := by
    have h1 : (unimodA w0 b q U Ui A0).mulVec (Ui.mulVec Y) =
        Ui.mulVec (A0.mulVec Y) - q • (Ui.map (DzL w0 b)).mulVec Y := by
      rw [unimodA, Matrix.add_mulVec, ← Matrix.mulVec_mulVec (Ui.mulVec Y) (Ui * A0) U, hUiv,
        ← Matrix.mulVec_mulVec Y Ui A0, Matrix.smul_mulVec,
        Matrix.mulVec_mulVec Y (Ui * U.map (DzL w0 b)) Ui]
      have h2 : Ui * U.map (DzL w0 b) * Ui = -Ui.map (DzL w0 b) := by
        calc Ui * U.map (DzL w0 b) * Ui
            = (Ui * U.map (DzL w0 b) + Ui.map (DzL w0 b) * U) * Ui -
                Ui.map (DzL w0 b) * (U * Ui) := by
              simp only [Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]
          _ = -Ui.map (DzL w0 b) := by
              rw [hrel, hUUi, Matrix.zero_mul, Matrix.mul_one, zero_sub]
      rw [h2, Matrix.neg_mulVec, smul_neg, sub_eq_add_neg]
    have := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  rw [hD, hA]
  have hsum := congrArg (fun v ↦ Ui.mulVec v i) (funext hs)
  simp only [Matrix.mulVec, dotProduct, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hsum ⊢
  simp only [show ∀ k, Ui i k * (q * h * (d * DzL w0 b (Y k))) =
      q * h * d * (Ui i k * DzL w0 b (Y k)) from fun _ ↦ by ring,
    show ∀ k, Ui i k * (q * h * (DzL w0 b d * Y k)) =
      q * h * DzL w0 b d * (Ui i k * Y k) from fun _ ↦ by ring,
    show ∀ k, Ui i k * (h * d * ∑ l, A0 k l * Y l) =
      h * d * (Ui i k * ∑ l, A0 k l * Y l) from fun _ ↦ by ring,
    show ∀ k, Ui i k * (q * d ^ 2 * G0 k) =
      q * d ^ 2 * (Ui i k * G0 k) from fun _ ↦ by ring,
    ← Finset.mul_sum] at hsum
  linear_combination hsum

/-- **Backward unimodular polynomial gauge**: `W ↦ Y = U W` maps solutions back with
denominator `d`. -/
theorem sysSol_unimod_bwd (q h : K[X]) (U Ui : Matrix (Fin n) (Fin n) K[X])
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (A0 : Matrix (Fin n) (Fin n) K[X]) (G0 : Fin n → K[X]) (W : Fin n → K[X]) (d : K[X])
    (hs : SysSol w0 b q h (unimodA w0 b q U Ui A0) (Ui.mulVec G0) W d) :
    SysSol w0 b q h A0 G0 (U.mulVec W) d := by
  have h1 := sysSol_unimod_fwd w0 b q h Ui U hUiU hUUi _ _ W d hs
  rwa [unimodA_inv w0 b q U Ui hUiU hUUi, Matrix.mulVec_mulVec, hUUi, Matrix.one_mulVec] at h1

/-- **Equivalence of rational solutions under a unimodular polynomial gauge.** -/
theorem sysSol_unimod_iff (q h : K[X]) (U Ui : Matrix (Fin n) (Fin n) K[X])
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (A0 : Matrix (Fin n) (Fin n) K[X]) (G0 : Fin n → K[X]) :
    (∃ Y d, d ≠ 0 ∧ SysSol w0 b q h A0 G0 Y d) ↔
      (∃ W d, d ≠ 0 ∧ SysSol w0 b q h (unimodA w0 b q U Ui A0) (Ui.mulVec G0) W d) :=
  ⟨fun ⟨Y, d, hd, hs⟩ ↦
    ⟨Ui.mulVec Y, d, hd, sysSol_unimod_fwd w0 b q h U Ui hUUi hUiU A0 G0 Y d hs⟩,
   fun ⟨W, d, hd, hs⟩ ↦
    ⟨U.mulVec W, d, hd, sysSol_unimod_bwd w0 b q h U Ui hUUi hUiU A0 G0 W d hs⟩⟩

end Unimodular

/-! ### Explicit `2 × 2` kernel-basis lift and Moser shearing `W = diag(1, p) Z` -/

/-- Explicit unimodular `2 × 2` matrix `U` from Bézout cofactors `a₀ v₀ + b₀ v₁ = 1`. -/
noncomputable def unimod2U (v0 v1 a0 b0 : K[X]) : Matrix (Fin 2) (Fin 2) K[X] :=
  !![v1, a0; -v0, b0]

/-- Explicit inverse `U⁻¹` placing the left-kernel vector `(v₀, v₁)` into row `1`. -/
noncomputable def unimod2Ui (v0 v1 a0 b0 : K[X]) : Matrix (Fin 2) (Fin 2) K[X] :=
  !![b0, -a0; v0, v1]

lemma unimod2_mul_eq_one (v0 v1 a0 b0 : K[X]) (hbez : a0 * v0 + b0 * v1 = 1) :
    unimod2Ui v0 v1 a0 b0 * unimod2U v0 v1 a0 b0 = 1 ∧
      unimod2U v0 v1 a0 b0 * unimod2Ui v0 v1 a0 b0 = 1 := by
  constructor
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [unimod2U, unimod2Ui, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true]
    · linear_combination hbez
    · ring
    · ring
    · linear_combination hbez
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [unimod2U, unimod2Ui, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true]
    · linear_combination hbez
    · ring
    · ring
    · linear_combination hbez

/-- In the Bézout kernel basis `(v₀, v₁)` (`vᵀ A₀ ≡ 0 mod p`) with `p ∣ q`, row `1` of
`unimodA w₀ b q U U⁻¹ A₀` vanishes modulo `p`. -/
lemma unimod2_row1_dvd (p q v0 v1 a0 b0 : K[X]) (A0 : Matrix (Fin 2) (Fin 2) K[X])
    (hpq : p ∣ q) (hk0 : p ∣ v0 * A0 0 0 + v1 * A0 1 0) (hk1 : p ∣ v0 * A0 0 1 + v1 * A0 1 1) :
    p ∣ unimodA w0 b q (unimod2U v0 v1 a0 b0) (unimod2Ui v0 v1 a0 b0) A0 1 0 ∧
      p ∣ unimodA w0 b q (unimod2U v0 v1 a0 b0) (unimod2Ui v0 v1 a0 b0) A0 1 1 := by
  obtain ⟨qr, rfl⟩ := hpq
  obtain ⟨c0, hc0⟩ := hk0
  obtain ⟨c1, hc1⟩ := hk1
  constructor
  · refine ⟨c0 * v1 - c1 * v0 + qr * (v0 * DzL w0 b v1 + v1 * DzL w0 b (-v0)), ?_⟩
    simp only [unimodA, unimod2U, unimod2Ui, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination v1 * hc0 - v0 * hc1
  · refine ⟨c0 * a0 + c1 * b0 + qr * (v0 * DzL w0 b a0 + v1 * DzL w0 b b0), ?_⟩
    simp only [unimodA, unimod2U, unimod2Ui, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination a0 * hc0 + b0 * hc1

/-- **Rank-`0` pole cancellation**: when `A₀ = p • A₀′` (`p ≠ 0`), `p` cancels from `q = p q′`. -/
theorem sysSol_cancel_pole_iff {n : ℕ} (p q' h : K[X]) (hp : p ≠ 0)
    (A0' : Matrix (Fin n) (Fin n) K[X]) (G0 Z : Fin n → K[X]) (d : K[X]) :
    SysSol w0 b (p * q') h (p • A0') G0 Z d ↔ SysSol w0 b q' h A0' G0 Z d := by
  constructor <;> intro hs i
  · have hi := hs i
    simp only [Matrix.smul_apply, smul_eq_mul] at hi
    have hsum : ∑ j, p * A0' i j * Z j = p * ∑ j, A0' i j * Z j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum] at hi
    apply mul_left_cancel₀ hp
    linear_combination hi
  · have hi := hs i
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ j, p * A0' i j * Z j = p * ∑ j, A0' i j * Z j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    linear_combination p * hi

/-- The matrix with row `1` factored by `p`: `!![b₀₀, b₀₁; p c₁₀, p c₁₁]`. -/
noncomputable def row1MulMat (p b00 b01 c10 c11 : K[X]) : Matrix (Fin 2) (Fin 2) K[X] :=
  !![b00, b01; p * c10, p * c11]

/-- **The Moser-sheared numerator matrix** for `W = diag(1, p) Z` over `q = p q′`:
`A_new = !![b₀₀, p b₀₁; c₁₀, p c₁₁ + q′ D(p)]`. -/
noncomputable def moserShearA (p q' b00 b01 c10 c11 : K[X]) : Matrix (Fin 2) (Fin 2) K[X] :=
  !![b00, p * b01; c10, p * c11 + q' * DzL w0 b p]

/-- **The Moser-sheared right-hand side** over `h_new = p h`: `(p G₀,₀, G₀,₁)`. -/
noncomputable def moserShearG (p : K[X]) (G0 : Fin 2 → K[X]) : Fin 2 → K[X] :=
  ![p * G0 0, G0 1]

/-- **Forward Moser shearing** (`W = diag(1, p) Z`): if `W / d` solves the system with `B₀`, then
`(p W₀, W₁) / (p d)` solves the sheared system. -/
theorem sysSol_moserShear_fwd (p q' h b00 b01 c10 c11 : K[X])
    (G0 W : Fin 2 → K[X]) (d : K[X])
    (hs : SysSol w0 b (p * q') h (row1MulMat p b00 b01 c10 c11) G0 W d) :
    SysSol w0 b (p * q') (p * h) (moserShearA w0 b p q' b00 b01 c10 c11)
      (moserShearG p G0) (![p * W 0, W 1]) (p * d) := by
  intro i
  fin_cases i
  · have h0 := hs 0
    simp only [Fin.zero_eta, row1MulMat, moserShearA, moserShearG, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, DzL_mul] at h0 ⊢
    linear_combination p ^ 3 * h0
  · have h1 := hs 1
    simp only [Fin.mk_one, row1MulMat, moserShearA, moserShearG, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, DzL_mul] at h1 ⊢
    linear_combination p ^ 2 * h1

/-- **Backward Moser shearing** (`W = diag(1, p) Z`): if `Z / d_Z` solves the sheared system, then
`(Z₀, p Z₁) / d_Z` solves the original system with the same denominator `d_Z`. -/
theorem sysSol_moserShear_bwd (p q' h b00 b01 c10 c11 : K[X]) (hp : p ≠ 0)
    (G0 Z : Fin 2 → K[X]) (dZ : K[X])
    (hs : SysSol w0 b (p * q') (p * h) (moserShearA w0 b p q' b00 b01 c10 c11)
      (moserShearG p G0) Z dZ) :
    SysSol w0 b (p * q') h (row1MulMat p b00 b01 c10 c11) G0 (![Z 0, p * Z 1]) dZ := by
  intro i
  fin_cases i
  · have h0 := hs 0
    simp only [Fin.zero_eta, row1MulMat, moserShearA, moserShearG, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
    apply mul_left_cancel₀ hp
    linear_combination h0
  · have h1 := hs 1
    simp only [Fin.mk_one, row1MulMat, moserShearA, moserShearG, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, DzL_mul] at h1 ⊢
    linear_combination h1

/-- **Full Moser shearing equivalence** (`Y = (U diag(1, p)) Z`): solutions of
`Y′ + (A₀ / q) Y = G₀ / h` correspond bijectively to solutions of
`Z′ + (A_new / q) Z = G_new / (p h)`. -/
theorem moser_shear_equiv (p q' h b00 b01 c10 c11 : K[X]) (hp : p ≠ 0)
    (U Ui : Matrix (Fin 2) (Fin 2) K[X]) (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (A0 : Matrix (Fin 2) (Fin 2) K[X])
    (hB0 : unimodA w0 b (p * q') U Ui A0 = row1MulMat p b00 b01 c10 c11)
    (G0 : Fin 2 → K[X]) :
    (∃ Y d, d ≠ 0 ∧ SysSol w0 b (p * q') h A0 G0 Y d) ↔
      (∃ Z d, d ≠ 0 ∧ SysSol w0 b (p * q') (p * h)
        (moserShearA w0 b p q' b00 b01 c10 c11) (moserShearG p (Ui.mulVec G0)) Z d) := by
  rw [sysSol_unimod_iff w0 b (p * q') h U Ui hUUi hUiU A0 G0, hB0]
  constructor
  · rintro ⟨W, d, hd, hs⟩
    exact ⟨![p * W 0, W 1], p * d, mul_ne_zero hp hd,
      sysSol_moserShear_fwd w0 b p q' h b00 b01 c10 c11 (Ui.mulVec G0) W d hs⟩
  · rintro ⟨Z, d, hd, hs⟩
    exact ⟨![Z 0, p * Z 1], d, hd,
      sysSol_moserShear_bwd w0 b p q' h b00 b01 c10 c11 hp (Ui.mulVec G0) Z d hs⟩

/-! ### The Moser invariant `(max(0, k − 1), rank(A₀ mod p))` and termination measure -/

section Invariant

/-- The rank (`0`, `1`, or `2`) of `A₀ mod p` over the residue field `K[t]/(p)`. -/
noncomputable def moserRank (p : K[X]) (A0 : Matrix (Fin 2) (Fin 2) K[X]) : ℕ :=
  open Classical in
  if ∀ i j : Fin 2, p ∣ A0 i j then 0
  else if p ∣ A0.det then 1
  else 2

/-- The Moser invariant `(max(0, k − 1), rank(A₀ mod p))` at pole order `k`. -/
noncomputable def moserInv (k : ℕ) (p : K[X]) (A0 : Matrix (Fin 2) (Fin 2) K[X]) : ℕ × ℕ :=
  (k - 1, if k = 0 then 0 else moserRank p A0)

/-- Strict natural termination measure `3 (k − 1) + rank(A₀ mod p)` for `k ≥ 2` (`0` for `k ≤ 1`),
encoding the lexicographic order on `(max(0, k − 1), rank(A₀ mod p))`. -/
noncomputable def moserMeasure (k : ℕ) (p : K[X]) (A0 : Matrix (Fin 2) (Fin 2) K[X]) : ℕ :=
  if k ≤ 1 then 0 else 3 * (k - 1) + moserRank p A0

lemma moserRank_le_two (p : K[X]) (A0 : Matrix (Fin 2) (Fin 2) K[X]) :
    moserRank p A0 ≤ 2 := by
  classical
  unfold moserRank
  split_ifs <;> omega

lemma det_fin2 (M : Matrix (Fin 2) (Fin 2) K[X]) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

/-- Unimodular polynomial gauges preserve `moserRank p` whenever `p ∣ q`. -/
theorem moserRank_unimod_eq (p q : K[X]) (hpq : p ∣ q)
    (U Ui : Matrix (Fin 2) (Fin 2) K[X]) (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (A0 : Matrix (Fin 2) (Fin 2) K[X]) :
    moserRank p (unimodA w0 b q U Ui A0) = moserRank p A0 := by
  classical
  have hzero_iff : (∀ i j : Fin 2, p ∣ unimodA w0 b q U Ui A0 i j) ↔
      (∀ i j : Fin 2, p ∣ A0 i j) := by
    have fwd : ∀ (X Y : Matrix (Fin 2) (Fin 2) K[X]) (A : Matrix (Fin 2) (Fin 2) K[X]),
        (∀ i j : Fin 2, p ∣ A i j) → ∀ i j : Fin 2, p ∣ unimodA w0 b q X Y A i j := by
      intro X Y A hA i j
      obtain ⟨qr, rfl⟩ := hpq
      simp only [unimodA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_mul_right p qr) _)
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (hA l k) _
    exact ⟨fun h ↦ by
      have := fwd Ui U _ h
      rwa [unimodA_inv w0 b q U Ui hUiU hUUi] at this, fwd U Ui A0⟩
  have hdet_iff : (p ∣ (unimodA w0 b q U Ui A0).det) ↔ (p ∣ A0.det) := by
    have fwd : ∀ (X Y : Matrix (Fin 2) (Fin 2) K[X]), Y * X = 1 → X * Y = 1 →
        ∀ A : Matrix (Fin 2) (Fin 2) K[X], p ∣ A.det → p ∣ (unimodA w0 b q X Y A).det := by
      intro X Y hYX _ A hAd
      obtain ⟨qr, rfl⟩ := hpq
      have hYXd : Y.det * X.det = 1 := by rw [← Matrix.det_mul, hYX, Matrix.det_one]
      have hdiff : p ∣ (unimodA w0 b (p * qr) X Y A).det - (Y * A * X).det := by
        set M1 := Y * A * X
        set M2 := Y * X.map (DzL w0 b)
        change p ∣ (M1 + (p * qr) • M2).det - M1.det
        rw [det_fin2 (M1 + (p * qr) • M2), det_fin2 M1]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact ⟨qr * (M1 0 0 * M2 1 1 + M2 0 0 * M1 1 1 + p * qr * M2 0 0 * M2 1 1 -
          M1 0 1 * M2 1 0 - M2 0 1 * M1 1 0 - p * qr * M2 0 1 * M2 1 0), by ring⟩
      have hM1 : p ∣ (Y * A * X).det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hYXd, one_mul]
        exact hAd
      have := dvd_add hdiff hM1
      rwa [sub_add_cancel] at this
    exact ⟨fun h ↦ by
      have := fwd Ui U hUUi hUiU _ h
      rwa [unimodA_inv w0 b q U Ui hUiU hUUi] at this, fwd U Ui hUiU hUUi A0⟩
  simp only [moserRank, hzero_iff, hdet_iff]

/-- **Rank-`0` cancellation strictly reduces `moserMeasure`** whenever `k ≥ 2`. -/
theorem moserMeasure_cancel_lt (k : ℕ) (hk : 2 ≤ k) (p : K[X])
    (A0' : Matrix (Fin 2) (Fin 2) K[X]) :
    moserMeasure (k - 1) p A0' < moserMeasure k p (p • A0') := by
  classical
  have hall : ∀ i j : Fin 2, p ∣ (p • A0') i j := fun i j ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_right p _
  have hr0 : moserRank p (p • A0') = 0 := by
    simp only [moserRank, hall, forall_const, ↓reduceIte]
  have hr' := moserRank_le_two p A0'
  unfold moserMeasure
  rw [hr0]
  split_ifs <;> omega

/-- **When `p² ∣ q` (`p ∣ q′`), Moser shearing never produces rank `2`** (`moserRank ≤ 1`). -/
theorem moserRank_shear_le (p q' b00 b01 c10 c11 : K[X]) (hpq' : p ∣ q') :
    moserRank p (moserShearA w0 b p q' b00 b01 c10 c11) ≤ 1 := by
  classical
  obtain ⟨r, rfl⟩ := hpq'
  have hdet : p ∣ (moserShearA w0 b p (p * r) b00 b01 c10 c11).det := by
    rw [det_fin2]
    simp only [moserShearA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨b00 * (c11 + r * DzL w0 b p) - b01 * c10, by ring⟩
  simp only [moserRank, hdet, ↓reduceIte]
  split_ifs <;> omega

/-- **Moser rank-reduction step**: when `k ≥ 2` (`p ∣ q′`), `B₀` has `moserRank = 1`, and the
Moser reducibility condition `p ∣ b₀₀ ∧ p ∣ c₁₀` holds, shearing reduces `moserRank` from `1` to
`0` and strictly decreases `moserMeasure`! -/
theorem moserMeasure_shear_lt (k : ℕ) (hk : 2 ≤ k) (p q' b00 b01 c10 c11 : K[X])
    (hpq' : p ∣ q') (hr1 : moserRank p (row1MulMat p b00 b01 c10 c11) = 1)
    (hb00 : p ∣ b00) (hc10 : p ∣ c10) :
    moserRank p (moserShearA w0 b p q' b00 b01 c10 c11) = 0 ∧
      moserMeasure k p (moserShearA w0 b p q' b00 b01 c10 c11) <
        moserMeasure k p (row1MulMat p b00 b01 c10 c11) := by
  classical
  obtain ⟨r, rfl⟩ := hpq'
  have hall : ∀ i j : Fin 2, p ∣ moserShearA w0 b p (p * r) b00 b01 c10 c11 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [moserShearA, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hb00
    · exact dvd_mul_right p b01
    · exact hc10
    · exact dvd_add (dvd_mul_right p c11) (dvd_mul_of_dvd_left (dvd_mul_right p r) _)
  have hr0 : moserRank p (moserShearA w0 b p (p * r) b00 b01 c10 c11) = 0 := by
    simp only [moserRank, hall, forall_const, ↓reduceIte]
  refine ⟨hr0, ?_⟩
  unfold moserMeasure
  rw [hr0, hr1]
  split_ifs <;> omega

end Invariant

/-! ### Complete valuation bounds at Moser-irreducible multiple finite poles (`pᵏ ∣ q`, `k ≥ 2`) -/

section MultiplePoleBounds

/-- **Multiple pole with invertible leading matrix (`rank 2`)**: if `p² ∣ q` and `p ∤ det A₀`,
no solution has pole order `e > s` at `p`. -/
theorem sys_den_pole_mult_inv {n : ℕ} (r : K[X]) (A0 : Matrix (Fin n) (Fin n) K[X])
    (G0 : Fin n → K[X]) (p : K[X]) (hp : Irreducible p) (hdet : ¬ p ∣ A0.det)
    (Z : Fin n → K[X]) (hZ : ∃ i, ¬ p ∣ Z i) (e s : ℕ) (u h1 : K[X])
    (hu : ¬ p ∣ u) (hh1 : ¬ p ∣ h1)
    (hs : SysSol w0 b (p * (p * r)) (p ^ s * h1) A0 G0 Z (p ^ e * u)) : e ≤ s := by
  by_contra hes
  push Not at hes
  have h1 := sys_den_pole w0 b (p * r) A0 G0 p hp Z hZ e s u h1 hu hh1 hes hs
  have hpD : p ∣ DzL w0 b (p * (p * r)) := by
    rw [DzL_mul, DzL_mul]
    exact ⟨r * DzL w0 b p + p * DzL w0 b r + r * DzL w0 b p, by ring⟩
  apply hdet
  let π := Ideal.Quotient.mk (Ideal.span {p})
  have hp0 : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨dq, hdq⟩ := hpD
  set M1 : Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j ↦ A0 i j -
    if i = j then C (e : K) * DzL w0 b (p * (p * r)) else 0
  have hMeq : π.mapMatrix M1 = π.mapMatrix A0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M1, Matrix.of_apply, map_sub]
    split_ifs
    · rw [hdq, map_mul, map_mul, hp0, zero_mul, mul_zero, sub_zero]
    · rw [map_zero, sub_zero]
  obtain ⟨cd, hcd⟩ := h1
  have hq0 : π A0.det = 0 := by
    rw [RingHom.map_det π A0, ← hMeq, ← RingHom.map_det π M1, hcd, map_mul, hp0, zero_mul]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)

/-- **Ramified Moser-irreducible `2 × 2` multiple pole** (`q = pᵏ r`, `k ≥ 2`,
`B₀ = !![p c₀₀, b₀₁; p c₁₀, p c₁₁]` with `p ∤ b₀₁` and `p ∤ c₁₀`, Katz slope `(k − 1/2)`):
every rational solution has pole order `e ≤ s` at `p` (no poles beyond `h`!). -/
theorem sys_den_pole_ramified (k : ℕ) (hk : 2 ≤ k) (r : K[X])
    (c00 b01 c10 c11 : K[X]) (G0 : Fin 2 → K[X]) (p : K[X]) (hp : Irreducible p)
    (hb01 : ¬ p ∣ b01) (hc10 : ¬ p ∣ c10)
    (Z : Fin 2 → K[X]) (hZ : ∃ i, ¬ p ∣ Z i) (e s : ℕ) (u h1 : K[X])
    (hu : ¬ p ∣ u) (hh1 : ¬ p ∣ h1)
    (hs : SysSol w0 b (p ^ k * r) (p ^ s * h1) (row1MulMat p (p * c00) b01 c10 c11)
      G0 Z (p ^ e * u)) : e ≤ s := by
  by_contra hes
  push Not at hes
  obtain ⟨t, rfl⟩ : ∃ t, e = s + t + 1 := ⟨e - s - 1, by omega⟩
  obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
  have hpr := hp.prime
  -- Step 1: Row 0 modulo `p^(s + e + 1)` forces `p ∣ Z 1`.
  have hpZ1 : p ∣ Z 1 := by
    have h0 := hs 0
    simp only [row1MulMat, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rw [DzL_mul, show s + t + 1 = (s + t) + 1 by ring, DzL_pow] at h0
    have key0 : h1 * u * b01 * Z 1 = p * (p ^ (k2 + t + 2) * r * u ^ 2 * G0 0 -
        p ^ k2 * r * h1 * (p * u * DzL w0 b (Z 0) - p * DzL w0 b u * Z 0 -
          ((s + t + 1 : ℕ) : K[X]) * DzL w0 b p * u * Z 0) - h1 * u * c00 * Z 0) := by
      apply mul_left_cancel₀ (pow_ne_zero (2 * s + t + 1) hp.ne_zero)
      linear_combination h0
    have hdvd : p ∣ h1 * u * b01 * Z 1 := ⟨_, key0⟩
    rcases hpr.dvd_or_dvd hdvd with h | h
    · rcases hpr.dvd_or_dvd h with h | h
      · rcases hpr.dvd_or_dvd h with h | h
        · exact absurd h hh1
        · exact absurd h hu
      · exact absurd h hb01
    · exact h
  obtain ⟨W1, hW1⟩ := hpZ1
  -- Since `∃ i, ¬ p ∣ Z i` and `p ∣ Z 1`, we must have `¬ p ∣ Z 0`.
  have hpZ0 : ¬ p ∣ Z 0 := by
    obtain ⟨i, hi⟩ := hZ
    fin_cases i
    · exact hi
    · exact absurd ⟨W1, hW1⟩ hi
  -- Step 2: Row 1 with `Z 1 = p * W1` modulo `p^(s + e + 2)` forces `p ∣ Z 0`, contradiction!
  apply hpZ0
  have h1' := hs 1
  simp only [row1MulMat, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1'
  rw [hW1, DzL_mul w0 b p W1, DzL_mul w0 b (p ^ (s + t + 1)) u,
    show s + t + 1 = (s + t) + 1 by ring, DzL_pow] at h1'
  have key1 : h1 * u * c10 * Z 0 = p * (p ^ (k2 + t + 1) * r * u ^ 2 * G0 1 -
      p ^ k2 * r * h1 * (p * u * DzL w0 b W1 + W1 * DzL w0 b p * u -
        ((s + t + 1 : ℕ) : K[X]) * DzL w0 b p * u * W1 - p * DzL w0 b u * W1) -
      h1 * u * c11 * W1) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * s + t + 2) hp.ne_zero)
    linear_combination h1'
  have hdvd1 : p ∣ h1 * u * c10 * Z 0 := ⟨_, key1⟩
  rcases hpr.dvd_or_dvd hdvd1 with h | h
  · rcases hpr.dvd_or_dvd h with h | h
    · rcases hpr.dvd_or_dvd h with h | h
      · exact absurd h hh1
      · exact absurd h hu
    · exact absurd h hc10
  · exact h

/-- **Unramified split rank-`1` double pole** (`q = p² r`, `B₀ = !![b₀₀, p d₀₁; p c₁₀, p c₁₁]`
with `p ∤ b₀₀`): any pole order `e > s` at `p` satisfies the reduced scalar indicial equation
`p ∣ c₁₁ − e r D(p)`. -/
theorem sys_den_pole_split2 (r : K[X]) (b00 d01 c10 c11 : K[X])
    (G0 : Fin 2 → K[X]) (p : K[X]) (hp : Irreducible p) (hb00 : ¬ p ∣ b00)
    (Z : Fin 2 → K[X]) (hZ : ∃ i, ¬ p ∣ Z i) (e s : ℕ) (u h1 : K[X])
    (hu : ¬ p ∣ u) (hh1 : ¬ p ∣ h1) (hes : s < e)
    (hs : SysSol w0 b (p ^ 2 * r) (p ^ s * h1) (row1MulMat p b00 (p * d01) c10 c11)
      G0 Z (p ^ e * u)) :
    p ∣ c11 - C (e : K) * r * DzL w0 b p := by
  obtain ⟨t, rfl⟩ : ∃ t, e = s + t + 1 := ⟨e - s - 1, by omega⟩
  have hpr := hp.prime
  -- Step 1: Row 0 modulo `p^(s + e + 1)` forces `p ∣ Z 0`.
  have hpZ0 : p ∣ Z 0 := by
    have h0 := hs 0
    simp only [row1MulMat, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rw [DzL_mul, show s + t + 1 = (s + t) + 1 by ring, DzL_pow] at h0
    have key0 : h1 * u * b00 * Z 0 = p * (p ^ (t + 2) * r * u ^ 2 * G0 0 -
        r * h1 * (p * u * DzL w0 b (Z 0) - p * DzL w0 b u * Z 0 -
          ((s + t + 1 : ℕ) : K[X]) * DzL w0 b p * u * Z 0) - h1 * u * d01 * Z 1) := by
      apply mul_left_cancel₀ (pow_ne_zero (2 * s + t + 1) hp.ne_zero)
      linear_combination h0
    have hdvd0 : p ∣ h1 * u * b00 * Z 0 := ⟨_, key0⟩
    rcases hpr.dvd_or_dvd hdvd0 with h | h
    · rcases hpr.dvd_or_dvd h with h | h
      · rcases hpr.dvd_or_dvd h with h | h
        · exact absurd h hh1
        · exact absurd h hu
      · exact absurd h hb00
    · exact h
  obtain ⟨W0, hW0⟩ := hpZ0
  have hpZ1 : ¬ p ∣ Z 1 := by
    obtain ⟨i, hi⟩ := hZ
    fin_cases i
    · exact absurd ⟨W0, hW0⟩ hi
    · exact hi
  -- Step 2: Row 1 modulo `p^(s + e + 2)` yields `p ∣ (c₁₁ − e r D(p))`.
  have h1' := hs 1
  simp only [row1MulMat, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1'
  rw [hW0, DzL_mul w0 b (p ^ (s + t + 1)) u, show s + t + 1 = (s + t) + 1 by ring, DzL_pow] at h1'
  have hcast : C ((s + t + 1 : ℕ) : K) = ((s + t + 1 : ℕ) : K[X]) := C_eq_natCast _
  have key1 : h1 * u * Z 1 * (c11 - C ((s + t + 1 : ℕ) : K) * r * DzL w0 b p) =
      p * (p ^ (t + 1) * r * u ^ 2 * G0 1 - r * h1 * (u * DzL w0 b (Z 1) - DzL w0 b u * Z 1) -
        h1 * u * c10 * W0) := by
    rw [hcast]
    apply mul_left_cancel₀ (pow_ne_zero (2 * s + t + 2) hp.ne_zero)
    linear_combination h1'
  have hdvd1 : p ∣ h1 * u * Z 1 * (c11 - C ((s + t + 1 : ℕ) : K) * r * DzL w0 b p) := ⟨_, key1⟩
  rcases hpr.dvd_or_dvd hdvd1 with h | h
  · rcases hpr.dvd_or_dvd h with h | h
    · rcases hpr.dvd_or_dvd h with h | h
      · exact absurd h hh1
      · exact absurd h hu
    · exact absurd h hpZ1
  · exact h

end MultiplePoleBounds

end Tower.Sys

/-! ### Executable Moser rank reduction on `GPoly (LC m)` codes (`SolverSpec`-preserving) -/

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- Read a `2 × 2` list of polynomial codes as `Fin 2 → Fin 2 → GPoly (LC m)`. -/
def mat2At (m : ℕ) (P : List (List (GPoly (LC m)))) (i j : Fin 2) : GPoly (LC m) :=
  (P.getD (i : ℕ) []).getD (j : ℕ) []

/-- Store `Fin 2 → Fin 2 → GPoly (LC m)` as data. -/
def toMat2L (m : ℕ) (A : Fin 2 → Fin 2 → GPoly (LC m)) : List (List (GPoly (LC m))) :=
  [[A 0 0, A 0 1], [A 1 0, A 1 1]]

/-- `P * Q` for `2 × 2` polynomial code matrices. -/
def mulMat2C (m : ℕ) (P Q : Fin 2 → Fin 2 → GPoly (LC m)) : Fin 2 → Fin 2 → GPoly (LC m) :=
  let O := MO Fc ks m
  fun i j ↦ GPoly.add O (GPoly.mul O (P i 0) (Q 0 j)) (GPoly.mul O (P i 1) (Q 1 j))

/-- `P *ᵥ v` for `2 × 2` polynomial code matrices. -/
def mulVec2C (m : ℕ) (P : Fin 2 → Fin 2 → GPoly (LC m)) (v : Fin 2 → GPoly (LC m)) :
    Fin 2 → GPoly (LC m) :=
  let O := MO Fc ks m
  fun i ↦ GPoly.add O (GPoly.mul O (P i 0) (v 0)) (GPoly.mul O (P i 1) (v 1))

/-- Exact check that `Ui * U = 1` and `U * Ui = 1` over `GPoly (LC m)`. -/
def unimod2OKC (m : ℕ) (U Ui : Fin 2 → Fin 2 → GPoly (LC m)) : Bool :=
  let O := MO Fc ks m
  let idP : Fin 2 → Fin 2 → GPoly (LC m) := fun i j ↦ if i = j then [O.one] else []
  let AB := mulMat2C Fc ks m Ui U
  let BA := mulMat2C Fc ks m U Ui
  (List.finRange 2).all fun i ↦ (List.finRange 2).all fun j ↦
    GPoly.isZero O (GPoly.sub O (AB i j) (idP i j)) &&
      GPoly.isZero O (GPoly.sub O (BA i j) (idP i j))

/-- Executable `unimodA`: `Ui * A₀ * U + q • (Ui * D(U))`. -/
def unimod2AC (m : ℕ) (w0 bc : LC m) (q : GPoly (LC m))
    (U Ui A0 : Fin 2 → Fin 2 → GPoly (LC m)) : Fin 2 → Fin 2 → GPoly (LC m) :=
  let O := MO Fc ks m
  let AU := mulMat2C Fc ks m A0 U
  let UiAU := mulMat2C Fc ks m Ui AU
  let dU : Fin 2 → Fin 2 → GPoly (LC m) := fun i j ↦ DzLC O w0 bc (U i j)
  let UidU := mulMat2C Fc ks m Ui dU
  fun i j ↦ GPoly.add O (UiAU i j) (GPoly.mul O q (UidU i j))

/-- Build a candidate unimodular pair `(U, Ui)` from a candidate left-kernel vector `(w₀, w₁)` via
`egcd`. Untrusted proposal: verified by `unimod2OKC` before use. -/
def bezoutUnimodCand (m : ℕ) (w0p w1p : GPoly (LC m)) :
    List (List (GPoly (LC m))) × List (List (GPoly (LC m))) :=
  let O := MO Fc ks m
  let g0 := (GPoly.egcd O w0p w1p).1
  let v0 := if GPoly.isZero O g0 then w0p else (GPoly.divMod O w0p g0).1
  let v1 := if GPoly.isZero O g0 then w1p else (GPoly.divMod O w1p g0).1
  let e := GPoly.egcd O v0 v1
  let γinv := O.inv (leadG O e.1)
  let a0 := GPoly.smul O γinv e.2.1
  let b0 := GPoly.smul O γinv e.2.2
  ([[v1, a0], [GPoly.neg O v0, b0]], [[b0, GPoly.neg O a0], [v0, v1]])

/-- Candidate unimodular kernel bases for `A₀ mod g`: identity, row swap, and `egcd` lifts from
columns `0` and `1` of `A₀ mod g`. -/
def moserUnimodCands (m : ℕ) (g : GPoly (LC m)) (A0 : Fin 2 → Fin 2 → GPoly (LC m)) :
    List (List (List (GPoly (LC m))) × List (List (GPoly (LC m)))) :=
  let O := MO Fc ks m
  let o1 : GPoly (LC m) := [O.one]
  let r00 := (GPoly.divMod O (A0 0 0) g).2
  let r10 := (GPoly.divMod O (A0 1 0) g).2
  let r01 := (GPoly.divMod O (A0 0 1) g).2
  let r11 := (GPoly.divMod O (A0 1 1) g).2
  [([[o1, []], [[], o1]], [[o1, []], [[], o1]]),
   ([[[], o1], [o1, []]], [[[], o1], [o1, []]]),
   bezoutUnimodCand Fc ks m (GPoly.neg O r10) r00,
   bezoutUnimodCand Fc ks m (GPoly.neg O r11) r01]

/-- **Checked rank-`0` pole cancellation step**: cancels a monic repeated factor `g` of `q` when `g`
divides every entry of `A₀`. -/
def moserCancelStepC (m : ℕ) (w0 bc : LC m) (A0 : Fin 2 → Fin 2 → GPoly (LC m))
    (q : GPoly (LC m)) : Option ((Fin 2 → Fin 2 → GPoly (LC m)) × GPoly (LC m)) :=
  let O := MO Fc ks m
  let g := monicG O (GPoly.gcd O q (DzLC O w0 bc q))
  if !(isMonicC O g) || degG O g == 0 then none else
  let cq := cofC O q g
  let c00 := cofC O (A0 0 0) g
  let c01 := cofC O (A0 0 1) g
  let c10 := cofC O (A0 1 0) g
  let c11 := cofC O (A0 1 1) g
  if !(cq.1 && c00.1 && c01.1 && c10.1 && c11.1) then none else
  let A' : List (List (GPoly (LC m))) := [[c00.2, c01.2], [c10.2, c11.2]]
  some (mat2At m A', cq.2)

/-- **Checked rank-`1` Moser shear step**: for a monic factor `g` with `g² ∣ q`, finds a verified
unimodular basis `(U, Ui)` in which row `1` of `unimod2AC` is divisible by `g`, and returns the
sheared system `(A_new, q, g * hh, G_new)` together with `U` and `g`. -/
def moserShearCandsC (m : ℕ) (w0 bc : LC m) (A0 : Fin 2 → Fin 2 → GPoly (LC m))
    (q hh : GPoly (LC m)) (G0 : List (Fin 2 → GPoly (LC m))) :
    List ((Fin 2 → Fin 2 → GPoly (LC m)) × GPoly (LC m) × GPoly (LC m) ×
      List (Fin 2 → GPoly (LC m)) × (Fin 2 → Fin 2 → GPoly (LC m)) × GPoly (LC m)) :=
  let O := MO Fc ks m
  let g0 := monicG O (GPoly.gcd O q (DzLC O w0 bc q))
  let gs := (if isMonicC O g0 && degG O g0 != 0 then [g0] else []) ++
    ((shearFactors Fc ks m q).map (monicG O) |>.filter fun f ↦ isMonicC O f && degG O f != 0)
  gs.flatMap fun g ↦
    let cq := cofC O q g
    let cq2 := cofC O cq.2 g
    if !(isMonicC O g && cq.1 && cq2.1) then [] else
    (moserUnimodCands Fc ks m g A0).filterMap fun (Ul, Uil) ↦
      let U := mat2At m Ul
      let Ui := mat2At m Uil
      if !(unimod2OKC Fc ks m U Ui) then none else
      let B0 := mat2At m (toMat2L m (unimod2AC Fc ks m w0 bc q U Ui A0))
      let c10 := cofC O (B0 1 0) g
      let c11 := cofC O (B0 1 1) g
      if !(c10.1 && c11.1) then none else
      let AnewL : List (List (GPoly (LC m))) :=
        [[B0 0 0, GPoly.mul O g (B0 0 1)],
         [c10.2, GPoly.add O (GPoly.mul O g c11.2) (GPoly.mul O cq.2 (DzLC O w0 bc g))]]
      let hnew := GPoly.mul O g hh
      let Gnew := G0.map fun gv ↦
        let wg := mulVec2C Fc ks m Ui gv
        let gl : List (GPoly (LC m)) := [GPoly.mul O g (wg 0), wg 1]
        fun i : Fin 2 ↦ gl.getD (i : ℕ) []
      some (mat2At m AnewL, q, hnew, Gnew, U, g)

/-- Pull back a `2`-vector `Z` along `W = U diag(1, g) Z`. -/
def moserPullVec (m : ℕ) (U : Fin 2 → Fin 2 → GPoly (LC m)) (g : GPoly (LC m))
    (Z : Fin 2 → GPoly (LC m)) : Fin 2 → GPoly (LC m) :=
  let O := MO Fc ks m
  let sZ : Fin 2 → GPoly (LC m) := fun i ↦ if (i : ℕ) = 0 then Z 0 else GPoly.mul O g (Z 1)
  let Yl : List (GPoly (LC m)) := [mulVec2C Fc ks m U sZ 0, mulVec2C Fc ks m U sZ 1]
  fun i ↦ Yl.getD (i : ℕ) []

/-- Recursive `2 × 2` Moser reducer with `fuel` reduction steps. -/
def moserSolve2 (m : ℕ) (w0 bc : LC m) (solve : SysSolver m) :
    ℕ → (Fin 2 → Fin 2 → GPoly (LC m)) → GPoly (LC m) → GPoly (LC m) →
      List (Fin 2 → GPoly (LC m)) →
      Option (GPoly (LC m) × List (List ℚ × (Fin 2 → GPoly (LC m))))
  | 0, A0, q, hh, G0 => solve 2 A0 q hh G0
  | fuel + 1, A0, q, hh, G0 =>
    match solve 2 A0 q hh G0 with
    | some res => some res
    | none =>
      match moserCancelStepC Fc ks m w0 bc A0 q with
      | some (A0', q') => moserSolve2 m w0 bc solve fuel A0' q' hh G0
      | none =>
        (moserShearCandsC Fc ks m w0 bc A0 q hh G0).findSome?
          fun (Anew, q1, hnew, Gnew, U, g) ↦
            (moserSolve2 m w0 bc solve fuel Anew q1 hnew Gnew).map fun (Den, out) ↦
              (Den, out.map fun r ↦ (r.1, moserPullVec Fc ks m U g r.2))

/-- **`SysSolver m` with verified Moser rank reduction at multiple finite poles.** -/
def moserSolver (m : ℕ) (w0 bc : LC m) (fuel : ℕ) (solve : SysSolver m) : SysSolver m :=
  fun n A0 q hh G0 ↦
    if h : n = 2 then
      h ▸ moserSolve2 Fc ks m w0 bc solve fuel (h ▸ A0) q hh (h ▸ G0)
    else solve n A0 q hh G0

/-- Primitive-level coupled solver with Moser rank reduction. -/
def primSysMoser (m : ℕ) (η : LC m) (lim : List (LC m) → List (List ℚ × LC m)) : SysSolver m :=
  moserSolver Fc ks m η (MO Fc ks m).zero 4 (primSysC Fc ks m η lim)

/-- Exponential-level coupled solver with Moser rank reduction. -/
def expSysMoser (m : ℕ) (a : LC m)
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m)) : SysSolver m :=
  moserSolver Fc ks m (MO Fc ks m).zero ((MO Fc ks m).deriv a) 4 (expSysT Fc ks m a rdeD)

/-- `exactTS` powered by `moserSolver`. -/
def exactTMoser (m : ℕ) (w0 bc : LC m) (solve : SysSolver m) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) : Option Bool :=
  exactTS Fc ks m (moserSolver Fc ks m w0 bc 4 solve) P Tc Ti f

/-- Kernel-basis Moser shearings of `(Tc, Ti)` over `LC (m + 1)`: lifts `2 × 2` unimodular
kernel bases `(U, Ui)` from `moserUnimodCands` and applies `diag(1, g)` to `(Ui * Tc, Ti * U)`. -/
def moserBasisCands (m : ℕ) (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) :
    List (List (List (LC (m + 1))) × List (List (LC (m + 1)))) :=
  let O := MO Fc ks m
  let O1 := MOr Fc ks (m + 1)
  let n := P.length - 1
  if n ≠ 2 then shearCands Fc ks m P Tc Ti else
  match matDen Fc ks m P Tc Ti with
  | none => []
  | some q =>
    let liftP : GPoly (LC m) → LC (m + 1) := fun p ↦ (p, [O.one])
    let tm : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Tc.getD i []).getD j O1.zero
    let ti : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Ti.getD i []).getD j O1.zero
    let A0approx : Fin 2 → Fin 2 → GPoly (LC m) := fun i j ↦
      ((tm (j : ℕ) (i : ℕ)).1)
    let kerCands := (shearFactors Fc ks m q).flatMap fun g ↦
      (moserUnimodCands Fc ks m g A0approx).map fun (Ul, Uil) ↦
        let uM : ℕ → ℕ → LC (m + 1) := fun i j ↦ liftP ((Ul.getD i []).getD j [])
        let uiM : ℕ → ℕ → LC (m + 1) := fun i j ↦ liftP ((Uil.getD i []).getD j [])
        let TcU := (List.range 2).map fun i ↦ (List.range 2).map fun j ↦
          O1.add (O1.mul (uiM i 0) (tm 0 j)) (O1.mul (uiM i 1) (tm 1 j))
        let TiU := (List.range 2).map fun i ↦ (List.range 2).map fun j ↦
          O1.add (O1.mul (ti i 0) (uM 0 j)) (O1.mul (ti i 1) (uM 1 j))
        shear Fc ks m 2 g 1 2 TcU TiU
    shearCands Fc ks m P Tc Ti ++ kerCands

/-- `exactT` with both coordinate and kernel-basis Moser shearings. -/
def exactTKMoser (m : ℕ) (solve : SysSolver m) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) : Option Bool :=
  (((Tc, Ti) :: moserBasisCands Fc ks m P Tc Ti)).findSome? fun B ↦
    exactT Fc ks m solve P B.1 B.2 f

lemma exactTKMoser_spec {m : ℕ} {solve : SysSolver m} {P : GPoly (LC (m + 1))}
    {Tc Ti : List (List (LC (m + 1)))} {f : List (LC (m + 1))} {res : Bool}
    (h : exactTKMoser Fc ks m solve P Tc Ti f = some res) :
    ∃ Tc' Ti' : List (List (LC (m + 1))), exactT Fc ks m solve P Tc' Ti' f = some res := by
  obtain ⟨B, -, hB⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨B.1, B.2, hB⟩

end Codes

/-! ### Proof that `moserSolver` preserves `MTower.SolverSpec` -/

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

section Helpers

variable {m : ℕ} (h0 : T.Tr m)

lemma cofC_eq_mul (a g : GPoly (LC m)) (hc : (cofC (MO Fc ks m) a g).1 = true) :
    GPoly.toPoly (T.MP m h0) a =
      GPoly.toPoly (T.MP m h0) g * GPoly.toPoly (T.MP m h0) (cofC (MO Fc ks m) a g).2 := by
  have hdm := GPoly.divMod_spec (T.MP m h0) a g
  have hr0 : GPoly.toPoly (T.MP m h0) (GPoly.divMod (MO Fc ks m) a g).2 = 0 :=
    (GPoly.isZero_iff (T.MP m h0) _).mp hc
  rw [hdm, hr0, add_zero]
  simp only [cofC]
  ring

lemma semMat_mat2At (A : Fin 2 → Fin 2 → GPoly (LC m)) :
    semMat (T.MP m h0) (mat2At m (toMat2L m A)) = semMat (T.MP m h0) A := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

lemma semMat_mulMat2C (P Q : Fin 2 → Fin 2 → GPoly (LC m)) :
    semMat (T.MP m h0) (mulMat2C Fc ks m P Q) =
      semMat (T.MP m h0) P * semMat (T.MP m h0) Q := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [semMat, mulMat2C, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
    GPoly.toPoly_add, GPoly.toPoly_mul]

lemma semV_mulVec2C (P : Fin 2 → Fin 2 → GPoly (LC m)) (v : Fin 2 → GPoly (LC m)) :
    semV (T.MP m h0) (mulVec2C Fc ks m P v) =
      (semMat (T.MP m h0) P).mulVec (semV (T.MP m h0) v) := by
  funext i
  simp only [semV, semMat, mulVec2C, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, GPoly.toPoly_add, GPoly.toPoly_mul]

lemma unimod2OKC_spec (U Ui : Fin 2 → Fin 2 → GPoly (LC m))
    (hok : unimod2OKC Fc ks m U Ui = true) :
    semMat (T.MP m h0) Ui * semMat (T.MP m h0) U = 1 ∧
      semMat (T.MP m h0) U * semMat (T.MP m h0) Ui = 1 := by
  simp only [unimod2OKC, List.all_eq_true, Bool.and_eq_true, List.mem_finRange,
    forall_const] at hok
  set M := T.MP m h0
  have hid : ∀ i j : Fin 2,
      GPoly.toPoly M (if i = j then [(MO Fc ks m).one] else []) =
        (1 : Matrix (Fin 2) (Fin 2) (T.F m)[X]) i j := by
    intro i j
    simp only [Matrix.one_apply]
    split_ifs <;> simp [M.sem_one]
  constructor
  · rw [← T.semMat_mulMat2C h0]
    refine Matrix.ext fun i j ↦ ?_
    have h1 := (GPoly.isZero_iff M _).mp (hok i j).1
    rw [GPoly.toPoly_sub, sub_eq_zero, hid i j] at h1
    exact h1
  · rw [← T.semMat_mulMat2C h0]
    refine Matrix.ext fun i j ↦ ?_
    have h2 := (GPoly.isZero_iff M _).mp (hok i j).2
    rw [GPoly.toPoly_sub, sub_eq_zero, hid i j] at h2
    exact h2

lemma semMat_unimod2AC (w0 bc : LC m) (q : GPoly (LC m))
    (U Ui A0 : Fin 2 → Fin 2 → GPoly (LC m)) :
    semMat (T.MP m h0) (unimod2AC Fc ks m w0 bc q U Ui A0) =
      unimodA ((T.MP m h0).sem w0) ((T.MP m h0).sem bc) (GPoly.toPoly (T.MP m h0) q)
        (semMat (T.MP m h0) U) (semMat (T.MP m h0) Ui) (semMat (T.MP m h0) A0) := by
  have hdU : semMat (T.MP m h0) (fun i j ↦ DzLC (MO Fc ks m) w0 bc (U i j)) =
      (semMat (T.MP m h0) U).map (DzL ((T.MP m h0).sem w0) ((T.MP m h0).sem bc)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [semMat, toPoly_DzLC]
  have h1 := T.semMat_mulMat2C h0 Ui (mulMat2C Fc ks m A0 U)
  rw [T.semMat_mulMat2C h0 A0 U] at h1
  have h3 := T.semMat_mulMat2C h0 Ui (fun r s ↦ DzLC (MO Fc ks m) w0 bc (U r s))
  rw [hdU] at h3
  refine Matrix.ext fun i j ↦ ?_
  have h1ij := congrArg (fun X ↦ X i j) h1
  have h3ij := congrArg (fun X ↦ X i j) h3
  simp only [semMat, Matrix.of_apply] at h1ij h3ij
  simp only [semMat, unimod2AC, Matrix.of_apply, GPoly.toPoly_add, GPoly.toPoly_mul, h1ij, h3ij,
    unimodA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]

lemma semV_moserPullVec (U : Fin 2 → Fin 2 → GPoly (LC m)) (g : GPoly (LC m))
    (Z : Fin 2 → GPoly (LC m)) :
    semV (T.MP m h0) (moserPullVec Fc ks m U g Z) =
      (semMat (T.MP m h0) U).mulVec
        ![GPoly.toPoly (T.MP m h0) (Z 0),
          GPoly.toPoly (T.MP m h0) g * GPoly.toPoly (T.MP m h0) (Z 1)] := by
  funext i
  fin_cases i <;>
    simp [moserPullVec, semV, semMat, mulVec2C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma bool_and5 {b1 b2 b3 b4 b5 : Bool} (h : (!(b1 && b2 && b3 && b4 && b5)) = false) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp at h ⊢

lemma bool_and3 {b1 b2 b3 : Bool} (h : (!(b1 && b2 && b3)) = false) :
    b1 = true ∧ b2 = true ∧ b3 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp at h ⊢

lemma bool_and2 {b1 b2 : Bool} (h : (!(b1 && b2)) = false) :
    b1 = true ∧ b2 = true := by
  cases b1 <;> cases b2 <;> simp at h ⊢

lemma moserCancelStepC_spec (w0 bc : LC m) (A0 : Fin 2 → Fin 2 → GPoly (LC m))
    (q : GPoly (LC m)) (A0' : Fin 2 → Fin 2 → GPoly (LC m)) (q' : GPoly (LC m))
    (hc : moserCancelStepC Fc ks m w0 bc A0 q = some (A0', q')) :
    ∃ gp : (T.F m)[X], gp ≠ 0 ∧
      GPoly.toPoly (T.MP m h0) q = gp * GPoly.toPoly (T.MP m h0) q' ∧
      semMat (T.MP m h0) A0 = gp • semMat (T.MP m h0) A0' := by
  unfold moserCancelStepC at hc
  dsimp only at hc
  generalize hg :
    monicG (MO Fc ks m) (GPoly.gcd (MO Fc ks m) q (DzLC (MO Fc ks m) w0 bc q)) = g at hc
  cases h1 : (!isMonicC (MO Fc ks m) g || degG (MO Fc ks m) g == 0)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
    have h1' : isMonicC (MO Fc ks m) g = true := by
      cases hm : isMonicC (MO Fc ks m) g
      · rw [hm] at h1; simp at h1
      · rfl
    cases h2 : !((cofC (MO Fc ks m) q g).1 && (cofC (MO Fc ks m) (A0 0 0) g).1 &&
        (cofC (MO Fc ks m) (A0 0 1) g).1 && (cofC (MO Fc ks m) (A0 1 0) g).1 &&
        (cofC (MO Fc ks m) (A0 1 1) g).1)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
      have h2' := bool_and5 h2
      have hgmon := isMonicC_spec (T.MP m h0) g h1'
      refine ⟨GPoly.toPoly (T.MP m h0) g, hgmon.ne_zero, T.cofC_eq_mul h0 q g h2'.1, ?_⟩
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      · exact T.cofC_eq_mul h0 (A0 0 0) g h2'.2.1
      · exact T.cofC_eq_mul h0 (A0 0 1) g h2'.2.2.1
      · exact T.cofC_eq_mul h0 (A0 1 0) g h2'.2.2.2.1
      · exact T.cofC_eq_mul h0 (A0 1 1) g h2'.2.2.2.2
    · simp only [h2, ↓reduceIte] at hc; cases hc
  · simp only [h1, ↓reduceIte] at hc; cases hc

lemma moserShearCandsC_mem_spec (w0 bc : LC m) (A0 : Fin 2 → Fin 2 → GPoly (LC m))
    (q hh : GPoly (LC m)) (G0 : List (Fin 2 → GPoly (LC m)))
    (Anew : Fin 2 → Fin 2 → GPoly (LC m)) (q1 hnew : GPoly (LC m))
    (Gnew : List (Fin 2 → GPoly (LC m))) (U : Fin 2 → Fin 2 → GPoly (LC m))
    (g : GPoly (LC m))
    (hmem : (Anew, q1, hnew, Gnew, U, g) ∈ moserShearCandsC Fc ks m w0 bc A0 q hh G0) :
    let M := T.MP m h0
    let gp := GPoly.toPoly M g
    q1 = q ∧ gp.Monic ∧ GPoly.toPoly M hnew = gp * GPoly.toPoly M hh ∧
      Gnew.length = G0.length ∧
      ∃ (qp b00 b01 c10 c11 : (T.F m)[X]) (Ui : Matrix (Fin 2) (Fin 2) (T.F m)[X]),
        GPoly.toPoly M q = gp * qp ∧
        Ui * semMat M U = 1 ∧ semMat M U * Ui = 1 ∧
        unimodA (M.sem w0) (M.sem bc) (GPoly.toPoly M q) (semMat M U) Ui (semMat M A0) =
          row1MulMat gp b00 b01 c10 c11 ∧
        semMat M Anew = moserShearA (M.sem w0) (M.sem bc) gp qp b00 b01 c10 c11 ∧
        ∀ l < G0.length, semV M (Gnew.getD l fun _ ↦ []) =
          moserShearG gp (Ui.mulVec (semV M (G0.getD l fun _ ↦ []))) := by
  unfold moserShearCandsC at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨gf, -, hmem⟩ := hmem
  dsimp only at hmem
  cases hg1 : !(isMonicC (MO Fc ks m) gf && (cofC (MO Fc ks m) q gf).1 &&
      (cofC (MO Fc ks m) (cofC (MO Fc ks m) q gf).2 gf).1)
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨⟨Ul, Uil⟩, -, hmem⟩ := hmem
    dsimp only at hmem
    cases huok : !(unimod2OKC Fc ks m (mat2At m Ul) (mat2At m Uil))
    · simp only [huok, Bool.false_eq_true, ↓reduceIte] at hmem
      set B0 := mat2At m (toMat2L m (unimod2AC Fc ks m w0 bc q (mat2At m Ul) (mat2At m Uil) A0))
      cases hc1 : !((cofC (MO Fc ks m) (B0 1 0) gf).1 && (cofC (MO Fc ks m) (B0 1 1) gf).1)
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmem
        have hg1' := bool_and3 hg1
        have huok' : unimod2OKC Fc ks m (mat2At m Ul) (mat2At m Uil) = true := by
          cases hm : unimod2OKC Fc ks m (mat2At m Ul) (mat2At m Uil)
          · rw [hm] at huok; simp at huok
          · rfl
        have hc1' := bool_and2 hc1
        set M := T.MP m h0
        obtain ⟨hUiU, hUUi⟩ := T.unimod2OKC_spec h0 (mat2At m Ul) (mat2At m Uil) huok'
        refine ⟨rfl, isMonicC_spec M gf hg1'.1, by rw [GPoly.toPoly_mul], List.length_map _,
          GPoly.toPoly M (cofC (MO Fc ks m) q gf).2, GPoly.toPoly M (B0 0 0),
          GPoly.toPoly M (B0 0 1), GPoly.toPoly M (cofC (MO Fc ks m) (B0 1 0) gf).2,
          GPoly.toPoly M (cofC (MO Fc ks m) (B0 1 1) gf).2, semMat M (mat2At m Uil),
          T.cofC_eq_mul h0 q gf hg1'.2.1, hUiU, hUUi, ?_, ?_, ?_⟩
        · rw [← T.semMat_unimod2AC h0, ← T.semMat_mat2At h0]
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j
          · rfl
          · rfl
          · exact T.cofC_eq_mul h0 (B0 1 0) gf hc1'.1
          · exact T.cofC_eq_mul h0 (B0 1 1) gf hc1'.2
        · refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;>
            simp [mat2At, semMat, moserShearA, GPoly.toPoly_mul, GPoly.toPoly_add, toPoly_DzLC]
        · intro l hl
          rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getD_eq_getElem G0 _ hl,
            List.getElem_map]
          funext i
          have hmv := T.semV_mulVec2C h0 (mat2At m Uil) G0[l]
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, semV, List.getD_cons_zero, GPoly.toPoly_mul,
              moserShearG, Matrix.cons_val_zero]
            rw [← congrFun hmv 0]; rfl
          · simp only [Fin.mk_one, Fin.isValue, semV, List.getD_cons_succ, List.getD_cons_zero,
              moserShearG, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rw [← congrFun hmv 1]; rfl
      · simp only [hc1, ↓reduceIte] at hmem; cases hmem
    · simp only [huok, ↓reduceIte] at hmem; cases hmem
  · simp only [hg1, ↓reduceIte, List.not_mem_nil] at hmem

end Helpers

set_option maxHeartbeats 1600000 in
-- three-branch fuel induction (direct solver, rank-0 pole cancellation, rank-1 Moser shear)
/-- `moserSolve2` satisfies all `n = 2` clauses of `SolverSpec` whenever `solve` does. -/
theorem moserSolve2_spec {m : ℕ} (h0 : T.Tr m) (w0 bc : LC m) (solve : SysSolver m)
    (S : T.SolverSpec m h0 ((T.MP m h0).sem w0) ((T.MP m h0).sem bc) solve) :
    ∀ (fuel : ℕ) (A0 : Fin 2 → Fin 2 → GPoly (LC m)) (q hh : GPoly (LC m))
      (G0 : List (Fin 2 → GPoly (LC m))) (Den : GPoly (LC m))
      (out : List (List ℚ × (Fin 2 → GPoly (LC m)))),
      moserSolve2 Fc ks m w0 bc solve fuel A0 q hh G0 = some (Den, out) →
      (GPoly.toPoly (T.MP m h0) Den ≠ 0 ∧ GPoly.toPoly (T.MP m h0) q ≠ 0 ∧
        GPoly.toPoly (T.MP m h0) hh ≠ 0) ∧
      (∀ r ∈ out, SysSol ((T.MP m h0).sem w0) ((T.MP m h0).sem bc)
        (GPoly.toPoly (T.MP m h0) q) (GPoly.toPoly (T.MP m h0) hh) (semMat (T.MP m h0) A0)
        (fun i ↦ ∑ l ∈ Finset.range G0.length, C ((r.1.getD l 0 : ℚ) : T.F m) *
          GPoly.toPoly (T.MP m h0) ((G0.getD l fun _ ↦ []) i))
        (semV (T.MP m h0) r.2) (GPoly.toPoly (T.MP m h0) Den)) ∧
      (∀ (c : List Cc), (∀ l, G0.length ≤ l → c.getD l 0 = 0) →
        ∀ (Z : Fin 2 → (T.F m)[X]) (d : (T.F m)[X]), d ≠ 0 →
        SysSol ((T.MP m h0).sem w0) ((T.MP m h0).sem bc)
          (GPoly.toPoly (T.MP m h0) q) (GPoly.toPoly (T.MP m h0) hh) (semMat (T.MP m h0) A0)
          (fun i ↦ ∑ l ∈ Finset.range G0.length, C (algebraMap Cc (T.F m) (c.getD l 0)) *
            GPoly.toPoly (T.MP m h0) ((G0.getD l fun _ ↦ []) i)) Z d →
        ∃ β : List Cc, (∀ l, c.getD l 0 = ∑ k ∈ Finset.range out.length,
            β.getD k 0 * algebraMap ℚ Cc ((out.getD k ([], fun _ ↦ [])).1.getD l 0)) ∧
          ∀ i, GPoly.toPoly (T.MP m h0) Den * Z i = d * ∑ k ∈ Finset.range out.length,
            C (algebraMap Cc (T.F m) (β.getD k 0)) *
              semV (T.MP m h0) (out.getD k ([], fun _ ↦ [])).2 i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A0 q hh G0 Den out hres
    simp only [moserSolve2] at hres
    exact ⟨S.den 2 A0 q hh G0 (Den, out) hres, S.sound 2 A0 q hh G0 Den out hres,
      S.complete 2 A0 q hh G0 Den out hres⟩
  | succ fuel ih =>
    intro A0 q hh G0 Den out hres
    unfold moserSolve2 at hres
    rcases hdirect : solve 2 A0 q hh G0 with _ | ⟨Den1, out1⟩
    · rw [hdirect] at hres
      dsimp only at hres
      rcases hcan : moserCancelStepC Fc ks m w0 bc A0 q with _ | ⟨A0', q'⟩
      · rw [hcan] at hres
        dsimp only at hres
        -- Rank-1 Moser shear branch
        obtain ⟨⟨Anew, q1, hnew, Gnew, U, g⟩, hmem, hsub⟩ :=
          List.exists_of_findSome?_eq_some hres
        dsimp only at hsub
        obtain ⟨⟨Den0, out0⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp hsub
        dsimp only at heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        set M := T.MP m h0
        obtain ⟨hq1, hgmon, hhnew, hGlen, qp, b00, b01, c10, c11, Ui, hqp, hUiU, hUUi, hB0,
          hAnew, hGnew⟩ :=
          T.moserShearCandsC_mem_spec h0 w0 bc A0 q hh G0 Anew q1 hnew Gnew U g hmem
        subst q1
        obtain ⟨⟨hDen0, hq0, hhnew0⟩, hsound0, hcomp0⟩ := ih Anew q hnew Gnew Den0 out0 hrec
        have hhh0 : GPoly.toPoly M hh ≠ 0 := fun h0' ↦ hhnew0 (by rw [hhnew, h0', mul_zero])
        have hgp0 : GPoly.toPoly M g ≠ 0 := hgmon.ne_zero
        -- Helper rewriting RHS sums through `Gnew = moserShearG g (Ui *ᵥ G0)`
        have hrhs : ∀ (f : ℕ → (T.F m)[X]),
            (fun i ↦ ∑ l ∈ Finset.range Gnew.length, f l *
              GPoly.toPoly M ((Gnew.getD l fun _ ↦ []) i)) =
            moserShearG (GPoly.toPoly M g) (Ui.mulVec fun i ↦
              ∑ l ∈ Finset.range G0.length, f l * GPoly.toPoly M ((G0.getD l fun _ ↦ []) i)) := by
          intro f
          rw [hGlen]
          funext i
          have hUi_lin : ∀ k : Fin 2, (Ui.mulVec fun j ↦ ∑ l ∈ Finset.range G0.length,
              f l * GPoly.toPoly M ((G0.getD l fun _ ↦ []) j)) k =
              ∑ l ∈ Finset.range G0.length, f l *
                (Ui.mulVec (semV M (G0.getD l fun _ ↦ []))) k := by
            intro k
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, semV]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, moserShearG, Matrix.cons_val_zero, hUi_lin 0,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have := congrFun (hGnew l (Finset.mem_range.mp hl)) 0
            simp only [semV, moserShearG, Fin.isValue, Matrix.cons_val_zero] at this
            rw [this]; ring
          · simp only [Fin.mk_one, Fin.isValue, moserShearG, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, hUi_lin 1]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have := congrFun (hGnew l (Finset.mem_range.mp hl)) 1
            simp only [semV, moserShearG, Fin.isValue, Matrix.cons_val_one,
              Matrix.cons_val_fin_one] at this
            rw [this]
        refine ⟨⟨hDen0, hq0, hhh0⟩, ?_, ?_⟩
        · -- Soundness of sheared branch
          intro r hr
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
          have hs0 := hsound0 r0 hr0
          rw [hqp, hhnew, hAnew, hrhs] at hs0
          have hb1 := sysSol_moserShear_bwd (M.sem w0) (M.sem bc) (GPoly.toPoly M g) qp
            (GPoly.toPoly M hh) b00 b01 c10 c11 hgp0 _ (semV M r0.2) (GPoly.toPoly M Den0) hs0
          rw [← hqp, ← hB0] at hb1
          have hb2 := sysSol_unimod_bwd (M.sem w0) (M.sem bc) (GPoly.toPoly M q)
            (GPoly.toPoly M hh) (semMat M U) Ui hUUi hUiU (semMat M A0) _ _
            (GPoly.toPoly M Den0) hb1
          rwa [T.semV_moserPullVec h0]
        · -- Completeness of sheared branch
          intro c hc Y d hd hsol
          have hfw1 := sysSol_unimod_fwd (M.sem w0) (M.sem bc) (GPoly.toPoly M q)
            (GPoly.toPoly M hh) (semMat M U) Ui hUUi hUiU (semMat M A0) _ Y d hsol
          rw [hB0, hqp] at hfw1
          set W := Ui.mulVec Y with hW
          have hfw2 := sysSol_moserShear_fwd (M.sem w0) (M.sem bc) (GPoly.toPoly M g) qp
            (GPoly.toPoly M hh) b00 b01 c10 c11 _ W d hfw1
          rw [← hqp, ← hhnew, ← hAnew, ← hrhs] at hfw2
          have hc' : ∀ l, Gnew.length ≤ l → c.getD l 0 = 0 := fun l hl ↦ hc l (hGlen ▸ hl)
          obtain ⟨β, hβ1, hβ2⟩ := hcomp0 c hc' ![GPoly.toPoly M g * W 0, W 1]
            (GPoly.toPoly M g * d) (mul_ne_zero hgp0 hd) hfw2
          refine ⟨β, fun l ↦ ?_, fun i ↦ ?_⟩
          · rw [hβ1 l, List.length_map]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' := Finset.mem_range.mp hk
            rw [List.getD_eq_getElem (out0.map _) _ (by simpa using hk'),
              List.getD_eq_getElem out0 _ hk', List.getElem_map]
          · -- Reconstruct `Den0 * Y = d * ∑ β_k * U (diag(1, g) out0_k)`
            have hW0 : GPoly.toPoly M Den0 * W 0 = d * ∑ k ∈ Finset.range out0.length,
                C (algebraMap Cc (T.F m) (β.getD k 0)) *
                  semV M (out0.getD k ([], fun _ ↦ [])).2 0 := by
              have h00 := hβ2 0
              simp only [Fin.isValue, Matrix.cons_val_zero] at h00
              apply mul_left_cancel₀ hgp0
              linear_combination h00
            have hW1 : GPoly.toPoly M Den0 * W 1 = d * ∑ k ∈ Finset.range out0.length,
                C (algebraMap Cc (T.F m) (β.getD k 0)) *
                  (GPoly.toPoly M g * semV M (out0.getD k ([], fun _ ↦ [])).2 1) := by
              have h11 := hβ2 1
              simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h11
              rw [h11, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            have hYW : Y = (semMat M U).mulVec W := by
              rw [hW, Matrix.mulVec_mulVec, hUUi, Matrix.one_mulVec]
            have hYi := congrFun hYW i
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hYi
            have hsplit : GPoly.toPoly M Den0 * Y i =
                semMat M U i 0 * (GPoly.toPoly M Den0 * W 0) +
                  semMat M U i 1 * (GPoly.toPoly M Den0 * W 1) := by
              rw [hYi]; ring
            rw [hsplit, hW0, hW1, List.length_map]
            simp only [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' := Finset.mem_range.mp hk
            rw [List.getD_eq_getElem (out0.map _) _ (by simpa using hk'),
              List.getD_eq_getElem out0 _ hk', List.getElem_map, T.semV_moserPullVec h0]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, semV]
            ring
      · rw [hcan] at hres
        dsimp only at hres
        -- Rank-0 pole cancellation branch
        obtain ⟨gp, hgp0, hqeq, hAeq⟩ := T.moserCancelStepC_spec h0 w0 bc A0 q A0' q' hcan
        obtain ⟨⟨hDen, hq', hhh⟩, hsound', hcomp'⟩ := ih A0' q' hh G0 Den out hres
        refine ⟨⟨hDen, by rw [hqeq]; exact mul_ne_zero hgp0 hq', hhh⟩, ?_, ?_⟩
        · intro r hr
          rw [hqeq, hAeq]
          exact (sysSol_cancel_pole_iff _ _ gp _ _ hgp0 _ _ _ _).mpr (hsound' r hr)
        · intro c hc Z d hd hsol
          rw [hqeq, hAeq] at hsol
          exact hcomp' c hc Z d hd ((sysSol_cancel_pole_iff _ _ gp _ _ hgp0 _ _ _ _).mp hsol)
    · rw [hdirect] at hres
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
      exact ⟨S.den 2 A0 q hh G0 (Den1, out1) hdirect, S.sound 2 A0 q hh G0 Den1 out1 hdirect,
        S.complete 2 A0 q hh G0 Den1 out1 hdirect⟩

/-- **`moserSolver` preserves `MTower.SolverSpec` for any inner coupled-system solver.** -/
theorem moserSolver_spec {m : ℕ} (h0 : T.Tr m) (w0 bc : LC m) (fuel : ℕ) (solve : SysSolver m)
    (S : T.SolverSpec m h0 ((T.MP m h0).sem w0) ((T.MP m h0).sem bc) solve) :
    T.SolverSpec m h0 ((T.MP m h0).sem w0) ((T.MP m h0).sem bc)
      (moserSolver Fc ks m w0 bc fuel solve) where
  hD := S.hD
  sound := fun n A0 q hh G0 Den out hres ↦ by
    unfold moserSolver at hres
    by_cases hn : n = 2
    · subst hn
      simp only [↓reduceDIte] at hres
      exact (T.moserSolve2_spec h0 w0 bc solve S fuel A0 q hh G0 Den out hres).2.1
    · simp only [hn, ↓reduceDIte] at hres
      exact S.sound n A0 q hh G0 Den out hres
  den := fun n A0 q hh G0 r hres ↦ by
    unfold moserSolver at hres
    by_cases hn : n = 2
    · subst hn
      simp only [↓reduceDIte] at hres
      exact (T.moserSolve2_spec h0 w0 bc solve S fuel A0 q hh G0 r.1 r.2 hres).1
    · simp only [hn, ↓reduceDIte] at hres
      exact S.den n A0 q hh G0 r hres
  complete := fun n A0 q hh G0 Den out hres ↦ by
    unfold moserSolver at hres
    by_cases hn : n = 2
    · subst hn
      simp only [↓reduceDIte] at hres
      exact (T.moserSolve2_spec h0 w0 bc solve S fuel A0 q hh G0 Den out hres).2.2
    · simp only [hn, ↓reduceDIte] at hres
      exact S.complete n A0 q hh G0 Den out hres

/-- **`primSysMoser` meets `SolverSpec` at a primitive level.** -/
theorem primMoserSpec {m : ℕ} (hm : m < T.n) (h0 : T.Tr m) (htr : Transcendental (T.F m) (T.ts m))
    {η : LC m} (hk : ks m = .prim η) (lim : List (LC m) → List (List ℚ × LC m))
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MP m h0) lim) :
    T.SolverSpec m h0 ((T.MP m h0).sem η) 0 (primSysMoser Fc ks m η lim) := by
  have hz : (T.MP m h0).sem (MO Fc ks m).zero = 0 := (T.MP m h0).sem_zero
  rw [ ← hz ]
  exact T.moserSolver_spec h0 η (MO Fc ks m).zero 4 _
    (by rw [hz]; exact T.primSpec hm h0 htr hk lim hlim)

/-- **`expSysMoser` meets `SolverSpec` at an exponential level.** -/
theorem expMoserSpec {m : ℕ} (hm : m < T.n) (h0 : T.Tr m) (htr : Transcendental (T.F m) (T.ts m))
    {a : LC m} (hk : ks m = .exp a) (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (hrdeD : ∀ c : LC m, RdeSpecK (algebraMap Cc (T.F m)) (T.MP m h0) ((T.MP m h0).sem c)′ (rdeD c))
    (hom : ∀ z : T.F m, z ≠ 0 → ∀ j : ℤ, j ≠ 0 →
      z′ + (j : T.F m) * (T.MP m h0).sem ((MO Fc ks m).deriv a) * z ≠ 0) :
    T.SolverSpec m h0 0 ((T.MP m h0).sem ((MO Fc ks m).deriv a)) (expSysMoser Fc ks m a rdeD) := by
  have hz : (T.MP m h0).sem (MO Fc ks m).zero = 0 := (T.MP m h0).sem_zero
  rw [ ← hz ]
  exact T.moserSolver_spec h0 (MO Fc ks m).zero ((MO Fc ks m).deriv a) 4 _
    (by rw [hz]; exact T.expTSpec hm h0 htr hk rdeD hrdeD hom)

/-- **`exactTMoser` decides exactness in any basis for any `SolverSpec` solver.** -/
theorem exactTMoser_correct (m : ℕ) (h1 : T.Tr (m + 1)) (htr : Transcendental (T.F m) (T.ts m))
    (w0 bc : LC m) (solve : SysSolver m)
    (S : T.SolverSpec m h1.of_succ ((T.MP m h1.of_succ).sem w0) ((T.MP m h1.of_succ).sem bc) solve)
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (θ : L) (hP : T.evθ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range (P.length - 1), (a j : L) * θ ^ j = 0 →
      ∀ j < P.length - 1, a j = 0)
    (Tc Ti : List (List (LC (m + 1)))) (res : Bool)
    (hres : exactTMoser Fc ks m w0 bc solve P Tc Ti f = some res) :
    res = true ↔ ∃ Y : ℕ → T.F (m + 1),
      (∑ i ∈ Finset.range (P.length - 1), (Y i : L) * θ ^ i)′ =
        ∑ j ∈ Finset.range (P.length - 1),
          ((T.MPr (m + 1) h1).sem (f.getD j (MOr Fc ks (m + 1)).zero) : L) * θ ^ j := by
  obtain ⟨Tc', Ti', h⟩ := exactTS_spec Fc ks hres
  exact T.exactT_correct m h1 htr _ _ _ (T.moserSolver_spec h1.of_succ w0 bc 4 solve S) P f θ hP
    hind Tc' Ti' res h

/-- **The logarithmic-level non-Kummer decision with kernel-basis Moser shearing
`exactTKMoser`.** -/
theorem nk_iffTMoser (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {η : LC m} (hk : ks m = .prim η)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (s : List (LC (m + 1))) (hs : traceC Fc ks m (nkPC Fc ks m Pp) s = true)
    (fp : List (GPoly (LC m))) (Tc Ti : List (List (LC (m + 1)))) (res : Bool)
    (hres : exactTKMoser Fc ks m (primSysC Fc ks m η (paramLimC Fc ks lv m)) (nkPC Fc ks m Pp) Tc Ti
      (nkRest Fc ks m (nkFl Fc ks m fp) (nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s)) = some res) :
    HasElementaryIntegral (∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j) ↔
      res = true ∧
        HasElementaryIntegral (T.ev (m + 1) (nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s)) := by
  obtain ⟨Tc', Ti', h⟩ := exactTKMoser_spec Fc ks hres
  exact T.nk_iffT hmon hdeg m hn hc hk Pp hsh θ hθ hgen s hs fp Tc' Ti' res h

/-- **The exponential-level non-Kummer decision with kernel-basis Moser shearing
`exactTKMoser`.** -/
theorem nk_iffETMoser (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hk : ks m = .exp a)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true)
    (hsh0 : nkShape0 Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (s : List (LC (m + 1))) (hs : traceC Fc ks m (nkPC Fc ks m Pp) s = true)
    (fp : List (GPoly (LC m))) (Tc Ti : List (List (LC (m + 1)))) (res : Bool)
    (hres : exactTKMoser Fc ks m (expSysT Fc ks m a (rdeE Fc ks lv m)) (nkPC Fc ks m Pp) Tc Ti
      (nkRest Fc ks m (nkFl Fc ks m fp) (nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s)) = some res) :
    HasElementaryIntegral (∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j) ↔
      res = true ∧
        HasElementaryIntegral (T.ev (m + 1) (nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s)) := by
  obtain ⟨Tc', Ti', h⟩ := exactTKMoser_spec Fc ks hres
  exact T.nk_iffET hmon hdeg m hn hc hk Pp hsh hsh0 θ hθ hgen s hs fp Tc' Ti' res h

end MTower

end Curves.MT
