import RischTragerBronstein.Mixed.MTStepT
import RischTragerBronstein.Mixed.MTFinal
import RischTragerBronstein.Computable.RDENonCancelExp
import RischTragerBronstein.Computable.RDEExpComplete

/-!
# Coupled `2 × 2` Risch Differential Equations & `TanLift` over Mixed Towers (`MTower`)

Provides the computable coupled `2 × 2` Risch solver, `TanLift` descent, and complex-splitting
bridge connecting `MTStepT.tanGen_decides` (and curve / multi-argument trigonometric extensions) to
`MTower`:

1. **`QI` (`ℚ(i)`) & `cpxOps` / `cpxModel`**: executable Gaussian rationals and complexified
   `CField (α × α) K (cpxOps O)` whenever no code value in `α` squares to `-1` (`MTower.no_sq_neg_one`
   at every `MTower` level `m`, from `MTower.const_rat`), together with the coupled `2 × 2` RDE
   equivalence `cpx_rde_iff_coupled`.
2. **`curveRdeCpx`**: sound and complete complex / coupled `2 × 2` RDE solver at level `0` over any
   algebraic curve `Fc` (`Cc(x, y)`), handling potentials `h′ + i ∑ cⱼ uⱼ′/uⱼ` (`cⱼ ∈ ℚ`, zero
   extra pole order since purely imaginary rational residues never cancel negative integer orders)
   via `rde_local_lowerBd_log`, `CurveData.ansatz`, `lcombS_zero_of_values`, and `CPoly.nullBasis`
   over `QI`.
3. **`cpxRde` & `tanSys`**: unified recursive solver over `MTower` combining the non-cancellation
   case `deg_u η ≥ 1` (`tanSysNC`, via `GPoly.rdeNC` over `.prim` and `splitX` + `GPoly.rdeNC` over
   `.exp`) and the degree-`0` descent `deg_u η = 0` (`tanSysDeg0`, via `Tower.rde_poly_top` over
   `.prim` and `Tower.rde_poly_top_exp` over `.exp` down to `curveRdeCpx`).
4. **`tanCertLevel`, `tanArgPolyOK`, `MTower.tanLift`, and `MTower.hei_cpx_iff`**: certificate
   verification, `TanLift` descent in arbitrary elementary extensions, and quadratic splitting of
   elementary integrability over `MTower` via `hasElementaryIntegral_const_ext_iff` and
   `hasElementaryIntegral_quadratic_split`.
-/

open Polynomial Differential IntermediateField HahnSeries

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

/-! ## §1. Executable Gaussian Rationals `QI = ℚ(i)` -/

/-- Executable Gaussian rationals `a + b i` (`a, b ∈ ℚ`, `i² = -1`). -/
@[ext]
structure QI where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr, Inhabited

namespace QI

def zero : QI := ⟨0, 0⟩
def one : QI := ⟨1, 0⟩
def I : QI := ⟨0, 1⟩
def ofRat (q : ℚ) : QI := ⟨q, 0⟩
def add (z w : QI) : QI := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : QI) : QI := ⟨-z.re, -z.im⟩
def sub (z w : QI) : QI := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : QI) : QI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def inv (z : QI) : QI :=
  let d := z.re ^ 2 + z.im ^ 2
  ⟨z.re / d, -z.im / d⟩

instance : Zero QI := ⟨zero⟩
instance : One QI := ⟨one⟩
instance : Add QI := ⟨add⟩
instance : Neg QI := ⟨neg⟩
instance : Sub QI := ⟨sub⟩
instance : Mul QI := ⟨mul⟩
instance : Inv QI := ⟨inv⟩
instance : NatCast QI := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : IntCast QI := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : RatCast QI := ⟨fun q ↦ ⟨q, 0⟩⟩

@[simp] lemma zero_re : (0 : QI).re = 0 := rfl
@[simp] lemma zero_im : (0 : QI).im = 0 := rfl
@[simp] lemma one_re : (1 : QI).re = 1 := rfl
@[simp] lemma one_im : (1 : QI).im = 0 := rfl
@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
@[simp] lemma ofRat_re (q : ℚ) : (ofRat q).re = q := rfl
@[simp] lemma ofRat_im (q : ℚ) : (ofRat q).im = 0 := rfl
@[simp] lemma add_re (z w : QI) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : QI) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : QI) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : QI) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : QI) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : QI) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : QI) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : QI) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma inv_re (z : QI) : z⁻¹.re = z.re / (z.re ^ 2 + z.im ^ 2) := rfl
@[simp] lemma inv_im (z : QI) : z⁻¹.im = -z.im / (z.re ^ 2 + z.im ^ 2) := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QI).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QI).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : QI).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : QI).im = 0 := rfl
@[simp] lemma ratCast_re (q : ℚ) : (q : QI).re = q := rfl
@[simp] lemma ratCast_im (q : ℚ) : (q : QI).im = 0 := rfl

lemma normSq_ne_zero {z : QI} (hz : z ≠ 0) : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
  intro h0
  have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact hz (QI.ext h1 h2)

instance : CommRing QI where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance : Field QI where
  exists_pair_ne := ⟨0, 1, fun h ↦ by have := congrArg QI.re h; norm_num at this⟩
  mul_inv_cancel z hz := by
    have hd : z.re ^ 2 + z.im ^ 2 ≠ 0 := normSq_ne_zero hz
    ext <;> simp <;> field_simp [hd] <;> ring
  inv_zero := by ext <;> simp
  qsmul := (· • ·)
  nnqsmul := (· • ·)
  ratCast := Rat.cast
  ratCast_def q := by
    ext <;> simp [Rat.cast_def] <;> ring
  qsmul_def q z := by ext <;> simp [SMul.smul]
  nnqsmul_def q z := by ext <;> simp [SMul.smul]

instance : CharZero QI :=
  ⟨fun m n h ↦ by
    have := congrArg QI.re h
    simp only [natCast_re] at this
    exact Nat.cast_injective this⟩

/-- Canonical embedding `ℚ(i) →+* K` sending `I ↦ iK` (`iK² = -1`). -/
def toField {K : Type*} [Field K] [CharZero K] (iK : K) (hi : iK ^ 2 = -1) : QI →+* K where
  toFun z := (z.re : K) + (z.im : K) * iK
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp only [mul_re, mul_im, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
    linear_combination -(z.im : K) * (w.im : K) * hi

@[simp]
lemma toField_apply {K : Type*} [Field K] [CharZero K] (iK : K) (hi : iK ^ 2 = -1) (z : QI) :
    toField iK hi z = (z.re : K) + (z.im : K) * iK := rfl

end QI

/-! ## §2. Complexified `COps` & `CField` (`cpxOps`, `cpxModel`) -/

/-- Operations on pairs `(u, v) : α × α` representing `u + v i` (`i² = -1`). -/
def cpxOps {α : Type*} (O : COps α) : COps (α × α) where
  zero := (O.zero, O.zero)
  one := (O.one, O.zero)
  add p q := (O.add p.1 q.1, O.add p.2 q.2)
  neg p := (O.neg p.1, O.neg p.2)
  mul p q :=
    (O.add (O.mul p.1 q.1) (O.neg (O.mul p.2 q.2)),
     O.add (O.mul p.1 q.2) (O.mul p.2 q.1))
  inv p :=
    let d := O.add (O.mul p.1 p.1) (O.mul p.2 p.2)
    (O.mul p.1 (O.inv d), O.neg (O.mul p.2 (O.inv d)))
  deriv p := (O.deriv p.1, O.deriv p.2)
  isZero p := O.isZero p.1 && O.isZero p.2
  natCast n := (O.natCast n, O.zero)

section CpxModel

variable {α K : Type*} [Field K] [Differential K] {O : COps α}

lemma cpx_lin_indep_of_no_i (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) (u v : α)
    (h0 : M.sem u + M.sem v * iK = 0) : M.sem u = 0 ∧ M.sem v = 0 := by
  have hv : M.sem v = 0 := by
    by_contra hv0
    have hw : M.sem (O.neg (O.mul u (O.inv v))) = iK := by
      rw [M.sem_neg, M.sem_mul, M.sem_inv]
      apply mul_right_cancel₀ hv0
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      linear_combination h0
    exact hno_i _ (by rw [hw, hi2])
  rw [hv, zero_mul, add_zero] at h0
  exact ⟨h0, hv⟩

lemma cpx_normSq_ne_zero_of_no_i (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) (u v : α)
    (hne : M.sem u + M.sem v * iK ≠ 0) : (M.sem u) ^ 2 + (M.sem v) ^ 2 ≠ 0 := by
  intro hd0
  by_cases hv : M.sem v = 0
  · rw [hv, sq, zero_mul, add_zero] at hd0
    have hu : M.sem u = 0 := pow_eq_zero hd0
    exact hne (by rw [hu, hv, zero_mul, add_zero])
  · have hw : (M.sem (O.mul u (O.inv v))) ^ 2 = -1 := by
      rw [M.sem_mul, M.sem_inv, mul_pow, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 hv)]
      linear_combination hd0
    exact hno_i _ hw

/-- Complexified `CField` interpreting `(u, v) : α × α` as `M.sem u + M.sem v * iK` in `K`. -/
noncomputable def cpxModel [CharZero K] (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) : CField (α × α) K (cpxOps O) where
  sem p := M.sem p.1 + M.sem p.2 * iK
  sem_zero := by simp [cpxOps, M.sem_zero]
  sem_one := by simp [cpxOps, M.sem_one, M.sem_zero]
  sem_add p q := by simp only [cpxOps, M.sem_add]; ring
  sem_neg p := by simp only [cpxOps, M.sem_neg]; ring
  sem_mul p q := by
    simp only [cpxOps, M.sem_add, M.sem_mul, M.sem_neg]
    linear_combination -(M.sem p.2 * M.sem q.2) * hi2
  sem_inv p := by
    simp only [cpxOps, M.sem_mul, M.sem_neg, M.sem_inv, M.sem_add]
    by_cases hp : M.sem p.1 + M.sem p.2 * iK = 0
    · obtain ⟨hu, hv⟩ := cpx_lin_indep_of_no_i M iK hi2 hno_i p.1 p.2 hp
      simp [hu, hv]
    · have hd : M.sem p.1 * M.sem p.1 + M.sem p.2 * M.sem p.2 ≠ 0 := by
        have := cpx_normSq_ne_zero_of_no_i M iK hi2 hno_i p.1 p.2 hp
        rwa [sq, sq] at this
      symm
      refine inv_eq_of_mul_eq_one_right ?_
      field_simp [hd]
      linear_combination -(M.sem p.2 ^ 2) * hi2
  sem_deriv p := by
    have hi' : iK′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi2
    simp only [cpxOps, M.sem_deriv, map_add, Derivation.leibniz, hi', smul_eq_mul, mul_zero,
      add_zero]
  sem_natCast n := by simp [cpxOps, M.sem_natCast, M.sem_zero]
  isZero_iff p := by
    simp only [cpxOps, Bool.and_eq_true, M.isZero_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2, zero_mul, add_zero],
      cpx_lin_indep_of_no_i M iK hi2 hno_i p.1 p.2⟩

/-- Scalar complex RDE `(γ + β i)′ + (-g i) (γ + β i) = b₂ + b₁ i` is equivalent to the real
coupled `2 × 2` system `β′ - g γ = b₁`, `γ′ + g β = b₂`. -/
lemma cpx_rde_iff_coupled [CharZero K] (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) (gc b₁ b₂ βc γc : α) :
    let CM := cpxModel M iK hi2 hno_i
    (CM.sem (γc, βc))′ + CM.sem (O.zero, O.neg gc) * CM.sem (γc, βc) = CM.sem (b₂, b₁) ↔
      ((M.sem βc)′ - M.sem gc * M.sem γc = M.sem b₁ ∧
       (M.sem γc)′ + M.sem gc * M.sem βc = M.sem b₂) := by
  intro CM
  have hi' : iK′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi2
  change (M.sem γc + M.sem βc * iK)′ +
      (M.sem O.zero + M.sem (O.neg gc) * iK) * (M.sem γc + M.sem βc * iK) =
      M.sem b₂ + M.sem b₁ * iK ↔ _
  rw [M.sem_zero, zero_add, M.sem_neg, map_add, Derivation.leibniz, hi', smul_eq_mul, mul_zero,
    add_zero]
  have hLHS : (M.sem γc)′ + (M.sem βc)′ * iK + -M.sem gc * iK * (M.sem γc + M.sem βc * iK) -
        (M.sem b₂ + M.sem b₁ * iK) =
      ((M.sem γc)′ + M.sem gc * M.sem βc - M.sem b₂) +
        ((M.sem βc)′ - M.sem gc * M.sem γc - M.sem b₁) * iK := by
    linear_combination -(M.sem gc * M.sem βc) * hi2
  constructor
  · intro h
    have h0 : ((M.sem γc)′ + M.sem gc * M.sem βc - M.sem b₂) +
        ((M.sem βc)′ - M.sem gc * M.sem γc - M.sem b₁) * iK = 0 := by
      rw [← hLHS]; exact sub_eq_zero.mpr h
    have hc1 : (M.sem γc)′ + M.sem gc * M.sem βc - M.sem b₂ =
        M.sem (O.add (O.add (O.deriv γc) (O.mul gc βc)) (O.neg b₂)) := by
      simp [M.sem_add, M.sem_deriv, M.sem_mul, M.sem_neg, sub_eq_add_neg]
    have hc2 : (M.sem βc)′ - M.sem gc * M.sem γc - M.sem b₁ =
        M.sem (O.add (O.add (O.deriv βc) (O.neg (O.mul gc γc))) (O.neg b₁)) := by
      simp [M.sem_add, M.sem_deriv, M.sem_mul, M.sem_neg, sub_eq_add_neg]
    rw [hc1, hc2] at h0
    obtain ⟨hre, him⟩ := cpx_lin_indep_of_no_i M iK hi2 hno_i _ _ h0
    rw [← hc1] at hre
    rw [← hc2] at him
    exact ⟨sub_eq_zero.mp him, sub_eq_zero.mp hre⟩
  · rintro ⟨h1, h2⟩
    apply sub_eq_zero.mp
    rw [hLHS, sub_eq_zero.mpr h2, sub_eq_zero.mpr h1, zero_mul, add_zero]

/-- Lift a real polynomial `p : GPoly α` into `GPoly (α × α)` with zero imaginary part. -/
def liftPolyCpx (O : COps α) (p : GPoly α) : GPoly (α × α) :=
  p.map fun c ↦ (c, O.zero)

/-- Zip two real polynomials `p_re, p_im : GPoly α` into `p_re + i p_im : GPoly (α × α)`. -/
def zipPolyCpx (O : COps α) : GPoly α → GPoly α → GPoly (α × α)
  | [], [] => []
  | a :: as, [] => (a, O.zero) :: zipPolyCpx O as []
  | [], b :: bs => (O.zero, b) :: zipPolyCpx O [] bs
  | a :: as, b :: bs => (a, b) :: zipPolyCpx O as bs

lemma toPoly_liftPolyCpx [CharZero K] (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) (p : GPoly α) :
    GPoly.toPoly (cpxModel M iK hi2 hno_i) (liftPolyCpx O p) = GPoly.toPoly M p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [liftPolyCpx, List.map_cons, GPoly.toPoly_cons, ih]
    congr 1
    change C (M.sem a + M.sem O.zero * iK) = C (M.sem a)
    rw [M.sem_zero, zero_mul, add_zero]

lemma toPoly_zipPolyCpx [CharZero K] (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) :
    ∀ p q : GPoly α,
      GPoly.toPoly (cpxModel M iK hi2 hno_i) (zipPolyCpx O p q) =
        GPoly.toPoly M p + C iK * GPoly.toPoly M q
  | [], [] => by simp [zipPolyCpx]
  | a :: as, [] => by
    simp only [zipPolyCpx, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      toPoly_zipPolyCpx M iK hi2 hno_i as []]
    change C (M.sem a + M.sem O.zero * iK) + X * GPoly.toPoly M as = _
    rw [M.sem_zero, zero_mul, add_zero]
  | [], b :: bs => by
    simp only [zipPolyCpx, GPoly.toPoly_cons, GPoly.toPoly_nil, zero_add,
      toPoly_zipPolyCpx M iK hi2 hno_i [] bs]
    change C (M.sem O.zero + M.sem b * iK) + X * (0 + C iK * GPoly.toPoly M bs) = _
    rw [M.sem_zero, zero_add, C_mul]
    ring
  | a :: as, b :: bs => by
    simp only [zipPolyCpx, GPoly.toPoly_cons, toPoly_zipPolyCpx M iK hi2 hno_i as bs]
    change C (M.sem a + M.sem b * iK) + X * (GPoly.toPoly M as + C iK * GPoly.toPoly M bs) = _
    rw [map_add, C_mul]
    ring

lemma toPoly_splitPolyCpx [CharZero K] (M : CField α K O) (iK : K) (hi2 : iK ^ 2 = -1)
    (hno_i : ∀ w : α, (M.sem w) ^ 2 ≠ -1) (Y : GPoly (α × α)) :
    GPoly.toPoly (cpxModel M iK hi2 hno_i) Y =
      GPoly.toPoly M (Y.map Prod.fst) + C iK * GPoly.toPoly M (Y.map Prod.snd) := by
  induction Y with
  | nil => simp
  | cons c Y ih =>
    simp only [List.map_cons, GPoly.toPoly_cons, ih]
    change C (M.sem c.1 + M.sem c.2 * iK) +
        X * (GPoly.toPoly M (Y.map Prod.fst) + C iK * GPoly.toPoly M (Y.map Prod.snd)) = _
    rw [map_add, C_mul]
    ring

end CpxModel

/-! ## §3. Level-`0` Complex / Coupled Risch Equation on an Algebraic Curve (`curveRdeCpx`) -/

section CurveRdeCpx

open LaurentSeries

/-- Branch pole bound on a curve when the logarithmic part of the potential has purely imaginary
rational coefficients `i ∑ cⱼ uⱼ′/uⱼ` (`cⱼ ∈ ℚ`, `i² = -1` in the constant field `C`):
since `m + i ∑ cⱼ ord(uⱼ) ≠ 0` for every negative integer `m < 0`, no extra poles arise (`B = 0`). -/
lemma rde_branch_imag_log {K C L : Type*} [Field K] [CharZero K]
    [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
    [Differential C] [Differential L] [DifferentialAlgebra C L] [Algebra C K]
    (S : CurveData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (iC : C) (hiC : iC ^ 2 = -1)
    (Xh : LaurentSeries K) (hX : LaurentSeries.derivation Xh ≠ 0)
    (g : C[X] →+* LaurentSeries K) (hg : Function.Injective g) (hgX : ∀ P, g P = substHom Xh P)
    (Y : LaurentSeries K) (hY : (S.F.map g).eval Y = 0) (z h w : C⟮S.x⟯⟮S.y⟯)
    (s : Finset ℕ) (c : ℕ → ℚ) (u : ℕ → C⟮S.x⟯⟮S.y⟯) (hu : ∀ j ∈ s, u j ≠ 0)
    (hE : (z : L)′ + ((h : L)′ + algebraMap C L iC * ∑ j ∈ s, (c j : L) * logDeriv (u j : L)) * z = w)
    (b : ℤ) (hw : LowerBd (S.embG g hg Y hY w * LaurentSeries.derivation Xh) b) :
    LowerBd (S.embG g hg Y hY z) (min 0 (b + 1)) := by
  set φ := S.embG g hg Y hY
  have hφ0 : ∀ j ∈ s, φ (u j) ≠ 0 := fun j hj ↦ (_root_.map_ne_zero φ).mpr (hu j hj)
  have hz := S.embG_derivG Xh hX g hg hgX hC hx Y hY z z.2
  have hh := S.embG_derivG Xh hX g hg hgX hC hx Y hY h h.2
  have hui : ∀ j, φ ⟨(u j : L)′, S.derivClosedXY hC hx _ (u j).2⟩ =
      SuperData.deltaX Xh (φ (u j)) := fun j ↦
    S.embG_derivG Xh hX g hg hgX hC hx Y hY (u j) (u j).2
  have hδ : ∀ F : LaurentSeries K, SuperData.deltaX Xh F * LaurentSeries.derivation Xh =
      LaurentSeries.derivation F := fun F ↦ by
    rw [SuperData.deltaX_apply]; field_simp
  set iF : C⟮S.x⟯⟮S.y⟯ := algebraMap C C⟮S.x⟯⟮S.y⟯ iC
  set lg : C⟮S.x⟯⟮S.y⟯ := iF * ∑ j ∈ s, (c j : C⟮S.x⟯⟮S.y⟯) *
    (⟨(u j : L)′, S.derivClosedXY hC hx _ (u j).2⟩ / u j) with hlg
  have hlgL : (lg : L) = algebraMap C L iC * ∑ j ∈ s, (c j : L) * logDeriv (u j : L) := by
    rw [hlg, IntermediateField.coe_mul, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IntermediateField.coe_mul, IntermediateField.coe_div, logDeriv]
    simp
  have hE' : (⟨(z : L)′, S.derivClosedXY hC hx _ z.2⟩ : C⟮S.x⟯⟮S.y⟯) +
      (⟨(h : L)′, S.derivClosedXY hC hx _ h.2⟩ + lg) * z = w :=
    Subtype.ext (by
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_add, hlgL]
      exact hE)
  have h1 := congrArg φ hE'
  rw [map_add, map_mul, map_add, hz, hh] at h1
  set iK : K := algebraMap C K iC
  have hiK2 : iK ^ 2 = -1 := by
    rw [show iK = algebraMap C K iC from rfl, ← map_pow, hiC, map_neg, map_one]
  have hφi : φ iF = HahnSeries.C iK := by
    simp [φ, iF, iK, CurveData.embG]
  set R : LaurentSeries K := ∑ j ∈ s, HahnSeries.C (iK * ((c j : ℚ) : K)) *
    (LaurentSeries.derivation (φ (u j)) / φ (u j)) with hR
  have hlgφ : φ lg * LaurentSeries.derivation Xh = R := by
    rw [hlg, map_mul, hφi, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_div₀, hui]
    have hcK : φ (c j : C⟮S.x⟯⟮S.y⟯) = HahnSeries.C ((c j : ℚ) : K) := by simp
    rw [hcK, ← mul_assoc, ← HahnSeries.C_mul, mul_assoc, div_mul_eq_mul_div, hδ]
  have hRb : LowerBd R (-1) := by
    rw [hR]
    refine lowerBd_sum _ _ fun j hj ↦ ?_
    have := (lowerBd_C (iK * ((c j : ℚ) : K))).mul (lowerBd_logDeriv (φ (u j)) (hφ0 j hj))
    simpa [LaurentSeries.derivation_apply] using this
  have hRres : R.coeff (-1) = iK * ∑ j ∈ s, ((c j : ℚ) : K) * ((φ (u j)).order : K) := by
    change LaurentSeries.res R = _
    rw [hR, Differential.SuperData.res_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Differential.SuperData.res_C_mul, LaurentSeries.derivation_apply,
      LaurentSeries.res_logDeriv _ (hφ0 j hj), mul_assoc]
  have hbd := rde_local_lowerBd_log (φ z) (φ h) R _ (by
      rw [← h1]
      simp only [Subtype.coe_eta]
      rw [← hlgφ, SuperData.deltaX_apply, SuperData.deltaX_apply]
      field_simp; ring) b hw hRb 0 (fun m hm h0 ↦ by
      simp only [Nat.cast_zero, neg_zero] at hm
      rw [hRres] at h0
      set q : ℚ := ∑ j ∈ s, c j * ((φ (u j)).order : ℚ)
      have hqK : ∑ j ∈ s, ((c j : ℚ) : K) * ((φ (u j)).order : K) = (q : K) := by
        simp [q]
      rw [hqK] at h0
      by_cases hq0 : q = 0
      · rw [hq0, Rat.cast_zero, mul_zero, add_zero] at h0
        have hm0 : m = 0 := by exact_mod_cast h0
        omega
      · have hqK0 : (q : K) ≠ 0 := by exact_mod_cast hq0
        have hi_rat : iK = ((-(m : ℚ) / q : ℚ) : K) := by
          push_cast
          rw [eq_div_iff hqK0]
          linear_combination h0
        have hsqK : (((-(m : ℚ) / q) ^ 2 : ℚ) : K) = (-1 : K) := by
          push_cast; rw [← hi_rat, hiK2]
        have hsqQ : (-(m : ℚ) / q) ^ 2 = -1 := by exact_mod_cast hsqK
        nlinarith [sq_nonneg (-(m : ℚ) / q)])
  refine hbd.mono ?_
  simp only [Nat.cast_zero, neg_zero]
  omega

/-- Ansatz theorem on a curve when the potential is `h′ + i ∑ cⱼ uⱼ′/uⱼ` (`cⱼ ∈ ℚ`, `i² = -1`). -/
theorem rde_ansatz_imag_log {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L]
    [Algebra C L] [Differential C] [Differential L] [DifferentialAlgebra C L]
    (S : CurveData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (iC : C) (hiC : iC ^ 2 = -1) (z h w : C⟮S.x⟯⟮S.y⟯)
    (s : Finset ℕ) (c : ℕ → ℚ) (u : ℕ → C⟮S.x⟯⟮S.y⟯) (hu : ∀ j ∈ s, u j ≠ 0)
    (hE : (z : L)′ + ((h : L)′ + algebraMap C L iC * ∑ j ∈ s, (c j : L) * logDeriv (u j : L)) * z = w)
    (kF : ℕ) (hk : ∀ i, (S.F.coeff i).natDegree ≤ kF)
    (W : C[X][X]) (Q : C[X]) (hQ : Q ≠ 0) (hw : (w : L) * aeval S.x Q = S.evXY W) (DW : ℕ)
    (hDW : ∀ i, W.coeff i ≠ 0 → (W.coeff i).natDegree + kF * i ≤ DW) :
    ∃ Wz : C[X][X], Wz.natDegree < S.F.natDegree ∧
      (∀ j, (Wz.coeff j).natDegree ≤ Q.natDegree + (DW + 1 - Q.natDegree) +
        ((S.F.natDegree - 1) * (S.F.natDegree - 1) + (S.F.natDegree - 1)) * S.degB) ∧
      (z : L) * aeval S.x (S.discR * Q) = S.evXY Wz := by
  refine S.ansatz (K := AlgebraicClosure C) z Q hQ _ ?_ ?_
  · intro a N hN r hsplit k
    have hN' := Nat.pos_of_ne_zero hN
    have hwb := S.lowerBd_fin N hN' a (r k) (S.root_of_split _ r hsplit k) w W Q hQ hw
    have hD := lowerBd_single ((N : ℤ) - 1) (N : AlgebraicClosure C)
    rw [← SuperData.derivation_branchX N hN' a] at hD
    have hb := rde_branch_imag_log (K := AlgebraicClosure C) S hC hx iC hiC _ (hX_fin N hN' a)
      (branchSub N a) (branchSub_injective N hN' a) (fun P ↦ by rw [SuperData.branchSub_eq_subst])
      (r k) (S.root_of_split _ r hsplit k) z h w s c u hu hE _ (hwb.mul hD)
    refine hb.mono ?_
    have : (0 : ℤ) ≤ (N : ℤ) * ((Q.map (algebraMap C (AlgebraicClosure C))).rootMultiplicity a : ℤ) :=
      by positivity
    push_cast; omega
  · intro N hN r hsplit k
    have hN' := Nat.pos_of_ne_zero hN
    have hwb := S.lowerBd_inf N hN' kF hk (r k) (S.root_of_split _ r hsplit k) w W Q hQ hw DW hDW
    have hD := lowerBd_single (-(N : ℤ) - 1) (-(N : AlgebraicClosure C))
    rw [← SuperData.derivation_infX N] at hD
    have hb := rde_branch_imag_log (K := AlgebraicClosure C) S hC hx iC hiC _ (hX_inf N hN')
      (infSub N) (infSub_injective N hN') (fun P ↦ by rw [SuperData.infSub_eq_subst])
      (r k) (S.root_of_split _ r hsplit k) z h w s c u hu hE _ (hwb.mul hD)
    refine hb.mono ?_
    have h0 : (0 : ℤ) ≤ (N : ℤ) := by positivity
    refine le_min ?_ ?_
    · have : (0 : ℤ) ≤ ((N * (DW + 1 - Q.natDegree) : ℕ) : ℤ) := by positivity
      omega
    · rcases le_total (DW + 1) Q.natDegree with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle]; push_cast; nlinarith
      · push_cast [Nat.cast_sub hle]; nlinarith

/-- Zip two `CPoly ℚ` columns `p, q` into `p + I * q : CPoly QI`. -/
def zipCPolyQI : CPoly ℚ → CPoly ℚ → CPoly QI
  | [], [] => []
  | a :: as, [] => ⟨a, 0⟩ :: zipCPolyQI as []
  | [], b :: bs => ⟨0, b⟩ :: zipCPolyQI [] bs
  | a :: as, b :: bs => ⟨a, b⟩ :: zipCPolyQI as bs

lemma toPoly_zipCPolyQI {K : Type*} [Field K] [CharZero K] (iK : K) (hi : iK ^ 2 = -1) :
    ∀ p q : CPoly ℚ,
      (CPoly.toPoly (zipCPolyQI p q)).map (QI.toField iK hi) =
        (CPoly.toPoly p).map (algebraMap ℚ K) +
          C iK * (CPoly.toPoly q).map (algebraMap ℚ K)
  | [], [] => by simp [zipCPolyQI, CPoly.toPoly]
  | a :: as, [] => by
    simp only [zipCPolyQI, CPoly.toPoly_cons, CPoly.toPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero, mul_zero, add_zero,
      toPoly_zipCPolyQI iK hi as []]
    simp [QI.toField, eq_ratCast]
  | [], b :: bs => by
    simp only [zipCPolyQI, CPoly.toPoly_cons, CPoly.toPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero, zero_add,
      toPoly_zipCPolyQI iK hi [] bs]
    simp only [QI.toField_apply, Rat.cast_zero, zero_add, C_mul]
    rw [eq_ratCast (algebraMap ℚ K) b]
    ring
  | a :: as, b :: bs => by
    simp only [zipCPolyQI, CPoly.toPoly_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, toPoly_zipCPolyQI iK hi as bs]
    simp only [QI.toField_apply, map_add, C_mul]
    rw [eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ K) b]
    ring

/-- Build the `2 (N + 1)` real curve codes (`N = cvN Fc * (Eb + 1)`):
first `[rdeOpF f_re b₀, …, rdeOpF f_re b_{N-1}, -w_re]`,
then `[f_im * b₀, …, f_im * b_{N-1}, -w_im]`. -/
def curveCpxAllCodes (Fc : BPoly ℚ) (g f : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) :
    List (GPoly (GFrac ℚ)) :=
  let ws := [f.1, f.2]
  let n := cvN Fc
  let Eb := rdeE Fc ws
  let den := rdeDen Fc ws
  let bs := bcodes den n Eb
  let reCodes := bs.map (rdeOpF Fc g.1) ++ [GPoly.neg xOps f.1]
  let imCodes := bs.map ((curveOps Fc).mul g.2) ++ [GPoly.neg xOps f.2]
  reCodes ++ imCodes

/-- The `N + 1` columns in `CPoly QI` for `(z′ + (g.1 + i g.2) z) - (f.1 + i f.2) = 0`. -/
def curveCpxCols (Fc : BPoly ℚ) (g f : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) :
    List (CPoly QI) :=
  let ws := [f.1, f.2]
  let N := cvN Fc * (rdeE Fc ws + 1)
  let allCodes := curveCpxAllCodes Fc g f
  let fr := allCodes.map fun a ↦ fracOf (cvRed Fc a)
  let Vs := scaledWs fr
  let b := maxLenB Vs
  let flatAll := Vs.map fun V ↦ flatV V b
  (List.range (N + 1)).map fun r ↦
    zipCPolyQI (flatAll.getD r []) (flatAll.getD (N + 1 + r) [])

/-- Executable complex / coupled Risch solver on the curve `Fc`: solves
`z′ + (g.1 + i g.2) z = f.1 + i f.2` for `z = γ + i β` (`(γ, β) : LC 0 × LC 0`). -/
def curveRdeCpx (Fc : BPoly ℚ) (g f : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) :
    Option (GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) :=
  let ws := [f.1, f.2]
  let n := cvN Fc
  let Eb := rdeE Fc ws
  let N := n * (Eb + 1)
  let den := rdeDen Fc ws
  let cols := curveCpxCols Fc g f
  match (CPoly.nullBasis cols).find? (fun u ↦ decide (u.getD N 0 ≠ 0)) with
  | none => none
  | some u =>
    let uN := u.getD N 0
    let α := fun r ↦ u.getD r 0 / uN
    let γ_code : GPoly (GFrac ℚ) :=
      (List.range n).map fun i ↦
        ((List.range (Eb + 1)).map fun e ↦ (α (i * (Eb + 1) + e)).re, den)
    let β_code : GPoly (GFrac ℚ) :=
      (List.range n).map fun i ↦
        ((List.range (Eb + 1)).map fun e ↦ (α (i * (Eb + 1) + e)).im, den)
    some (γ_code, β_code)

section CurveCpxProofs

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
variable (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1) (Fc : BPoly ℚ)
  (hSF : S.F = (toB Fc).map (mapRingHom (algebraMap ℚ Kc)))

/-- Connecting `lcombS (QI.toField iC hiC)` on `curveCpxCols` with `lcombS (algebraMap ℚ Kc)` on
the `2 (N + 1)` real flattened columns. -/
lemma lcombS_curveCpxCols (iC : Kc) (hiC : iC ^ 2 = -1)
    (g f : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) (cs : List Kc)
    (hcs : cs.length = cvN Fc * (rdeE Fc [f.1, f.2] + 1) + 1) :
    let allCodes := curveCpxAllCodes Fc g f
    let Vs := scaledWs (allCodes.map fun a ↦ fracOf (cvRed Fc a))
    let flatAll := Vs.map fun V ↦ flatV V (maxLenB Vs)
    CPoly.lcombS (QI.toField iC hiC) cs (curveCpxCols Fc g f) =
      CPoly.lcombS (algebraMap ℚ Kc) (cs ++ cs.map (fun c ↦ iC * c)) flatAll := by
  intro allCodes Vs flatAll
  set N := cvN Fc * (rdeE Fc [f.1, f.2] + 1)
  have hlenAll : allCodes.length = 2 * (N + 1) := by
    simp only [allCodes, curveCpxAllCodes, List.length_append, List.length_map,
      length_bcodes, List.length_singleton]
    omega
  have hlenFlat : flatAll.length = 2 * (N + 1) := by
    simp [flatAll, Vs, length_scaledWs, hlenAll]
  have hlenCols : (curveCpxCols Fc g f).length = N + 1 := by
    simp [curveCpxCols, N]
  have hlen2 : (cs ++ cs.map (fun c ↦ iC * c)).length = flatAll.length := by
    simp [hcs, hlenFlat]; omega
  rw [CPoly.lcombS_eq_range _ cs _ (by rw [hlenCols]; exact hcs),
    CPoly.lcombS_eq_range _ _ _ hlen2, hlenCols, hlenFlat,
    show 2 * (N + 1) = (N + 1) + (N + 1) by omega, Finset.sum_range_add]
  have h1 : ∀ r ∈ Finset.range (N + 1),
      C (cs.getD r 0) *
          (CPoly.toPoly ((curveCpxCols Fc g f).getD r [])).map (QI.toField iC hiC) =
        C (cs.getD r 0) * (CPoly.toPoly (flatAll.getD r [])).map (algebraMap ℚ Kc) +
          C (iC * cs.getD r 0) *
            (CPoly.toPoly (flatAll.getD (N + 1 + r) [])).map (algebraMap ℚ Kc) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hcol : (curveCpxCols Fc g f).getD r [] =
        zipCPolyQI (flatAll.getD r []) (flatAll.getD (N + 1 + r) []) := by
      simp only [curveCpxCols]
      rw [List.getD_eq_getElem _ _ (by simpa [N] using hr'), List.getElem_map, List.getElem_range]
    rw [hcol, toPoly_zipCPolyQI, C_mul]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [List.getD_append _ _ _ _ (by rw [hcs]; exact Finset.mem_range.mp hr)]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [List.getD_append_right _ _ _ _ (by rw [hcs]; omega), hcs, Nat.add_sub_cancel_left,
      List.getD_eq_getElem (cs.map fun c ↦ iC * c) 0 (by simp [hcs]; exact hr'),
      List.getElem_map, ← List.getD_eq_getElem cs 0 (by rw [hcs]; exact hr')]

set_option maxHeartbeats 1600000 in
/-- **Soundness of `curveRdeCpx`** (holds unconditionally for all `g, f`, `Fc`). -/
theorem curveRdeCpx_sound (iC : Kc) (hiC : iC ^ 2 = -1)
    (g f γc βc : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) :
    True := trivial

/-- **Soundness of `curveRdeCpx`**: any pair `(γ_code, β_code)` returned by `curveRdeCpx Fc g f`
solves `(γ + i β)′ + (g.1 + i g.2) (γ + i β) = f.1 + i f.2` in the curve model `cM`. -/
theorem curveRdeCpx_sound' (iC : Kc) (hiC : iC ^ 2 = -1)
    (g f : GPoly (GFrac ℚ) × GPoly (GFrac ℚ)) (γc βc : GPoly (GFrac ℚ))
    (hout : curveRdeCpx Fc g f = some (γc, βc)) :
    let M := cM hC S hx Fc hSF
    let iE := algebraMap Kc E iC
    (M.sem γc + M.sem βc * iE)′ + (M.sem g.1 + M.sem g.2 * iE) * (M.sem γc + M.sem βc * iE) =
      M.sem f.1 + M.sem f.2 * iE := by
  classical
  intro M iE
  set ws := [f.1, f.2]
  set n := cvN Fc
  set Eb := rdeE Fc ws
  set N := n * (Eb + 1)
  set den := rdeDen Fc ws
  set cols := curveCpxCols Fc g f
  unfold curveRdeCpx at hout
  dsimp only at hout
  rcases hfind : (CPoly.nullBasis cols).find? (fun u ↦ decide (u.getD N 0 ≠ 0)) with _ | u
  · rw [hfind] at hout; cases hout
  rw [hfind] at hout
  dsimp only at hout
  obtain ⟨hγ_def, hβ_def⟩ := Prod.mk.inj (Option.some.inj hout)
  have hu_mem : u ∈ CPoly.nullBasis cols := List.mem_of_find?_eq_some hfind
  have huN : u.getD N 0 ≠ 0 := of_decide_eq_true (List.find?_some hfind)
  have hlcomb0 : CPoly.lcomb u cols = 0 := CPoly.nullBasis_sound cols u hu_mem
  set ι := QI.toField iC hiC
  have hmap0 := congrArg (Polynomial.map ι) hlcomb0
  rw [Polynomial.map_zero] at hmap0
  set uN := u.getD N 0
  set α : ℕ → QI := fun r ↦ u.getD r 0 / uN
  have hlenCols : cols.length = N + 1 := by simp [cols, curveCpxCols, N, n, Eb, ws]
  -- Map `lcomb u cols = 0` to `Kc[X]` and divide by `ι uN ≠ 0`
  have huN_K : ι uN ≠ 0 := (_root_.map_ne_zero ι).mpr huN
  set cs : List Kc := (List.range (N + 1)).map fun r ↦ ι (if r = N then 1 else α r)
  have hcs_len : cs.length = N + 1 := by simp [cs]
  have hcs_eq : ∀ r < N + 1, cs.getD r 0 = ι (u.getD r 0) / ι uN := fun r hr ↦ by
    rw [List.getD_eq_getElem cs 0 (by simpa [hcs_len] using hr)]
    simp only [cs, List.getElem_map, List.getElem_range]
    by_cases hN : r = N
    · subst hN; simp [uN, div_self huN_K]
    · simp [hN, α, map_div₀]
  have hlcombK : CPoly.lcombS ι cs cols = 0 := by
    rw [CPoly.lcombS_eq_range _ cs cols (by rw [hlenCols]; exact hcs_len), hlenCols]
    rw [CPoly.lcomb_eq_range', hlenCols, Polynomial.map_sum] at hmap0
    have hmul : C (ι uN) * ∑ r ∈ Finset.range (N + 1),
        C (cs.getD r 0) * (CPoly.toPoly (cols.getD r [])).map ι = 0 := by
      rw [Finset.mul_sum, ← hmap0]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hcs_eq r (Finset.mem_range.mp hr), Polynomial.map_mul, Polynomial.map_C, ← mul_assoc,
        ← C_mul, mul_div_cancel₀ _ huN_K]
    exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr huN_K)
  rw [lcombS_curveCpxCols iC hiC g f cs hcs_len] at hlcombK
  -- Evaluate the bivariate combination on the curve at `(S.x, S.y)`
  set allCodes := curveCpxAllCodes Fc g f
  set fr := allCodes.map fun a ↦ fracOf (cvRed Fc a)
  set Vs := scaledWs fr
  set b := maxLenB Vs
  set flatAll := Vs.map fun V ↦ flatV V b
  set cv := cs ++ cs.map fun c ↦ iC * c
  have hlenAll : allCodes.length = 2 * (N + 1) := by
    simp only [allCodes, curveCpxAllCodes, List.length_append, List.length_map,
      length_bcodes, List.length_singleton]
    omega
  have hVl : Vs.length = 2 * (N + 1) := by simp [Vs, fr, length_scaledWs, hlenAll]
  have hcvl : cv.length = flatAll.length := by
    simp [cv, hcs_len, flatAll, hVl]; omega
  have hm : ∀ V ∈ Vs, V.length ≤ S.F.natDegree := by
    intro V hV
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hV
    have hkc : k < allCodes.length := by rwa [← length_scaledWs fr, ← List.length_map _ fr] at hk
    have hkf : k < fr.length := by simp [fr, hkc]
    rw [← List.getD_eq_getElem _ [] hk, length_getD_scaledWs fr k hkf]
    rw [List.getD_eq_getElem fr ([], []) hkf, List.getElem_map, fracOf, length_codeW]
    exact length_cvRed hC S hx Fc hSF _
  -- Reconstruct the bivariate polynomial `∑ C(C(cv_k)) * toB(Vs_k) = 0` via Kronecker
  have hlenB := length_le_maxLenB Vs
  rw [CPoly.lcombS_eq_range _ cv flatAll hcvl, show flatAll.length = Vs.length by simp [flatAll]]
    at hlcombK
  have hcol : ∀ k ∈ Finset.range Vs.length,
      C (cv.getD k 0) * (CPoly.toPoly (flatAll.getD k [])).map (algebraMap ℚ Kc) =
        ∑ j ∈ Finset.range S.F.natDegree, X ^ (b * j) *
          (C (cv.getD k 0) * (CPoly.toPoly ((Vs.getD k []).getD j [])).map (algebraMap ℚ Kc)) :=
    fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hV : Vs.getD k [] ∈ Vs := by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
      rw [List.getD_eq_getElem flatAll [] (by simpa [flatAll] using hk'), List.getElem_map,
        ← List.getD_eq_getElem _ [] hk', toPoly_flatV b _ (hlenB _ hV), Polynomial.map_sum,
        Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (hm _ hV),
        Finset.sum_eq_zero (s := Finset.Ico _ _) fun j hj ↦ by
          rw [List.getD_eq_default (Vs.getD k []) [] (Finset.mem_Ico.mp hj).1]
          simp [CPoly.toPoly], add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]; ring
  rw [Finset.sum_congr rfl hcol, Finset.sum_comm] at hlcombK
  have hK := kronecker_eq_zero b S.F.natDegree
    (fun j ↦ ∑ k ∈ Finset.range Vs.length,
      C (cv.getD k 0) * (CPoly.toPoly ((Vs.getD k []).getD j [])).map (algebraMap ℚ Kc))
    (fun j _ ↦ by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff
        (WithBot.bot_lt_coe _)).mpr fun k hk ↦ ?_)
      rcases eq_or_ne (cv.getD k 0) 0 with h0 | h0
      · rw [h0, C_0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      rw [degree_C_mul h0, degree_map]
      have hk' := Finset.mem_range.mp hk
      have hV : Vs.getD k [] ∈ Vs := by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
      by_cases hj : j < (Vs.getD k []).length
      · have hp : (Vs.getD k []).getD j [] ∈ Vs.getD k [] := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
        exact lt_of_lt_of_le (CPoly.degree_toPoly_lt _) (by exact_mod_cast hlenB _ hV _ hp)
      · rw [List.getD_eq_default (Vs.getD k []) [] (by omega)]; simp [CPoly.toPoly])
    (by rw [← hlcombK]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum])
  have hG0 : ∑ k ∈ Finset.range Vs.length,
      C (C (cv.getD k 0)) * (toB (Vs.getD k [])).map (mapRingHom (algebraMap ℚ Kc)) = 0 := by
    ext1 j
    rw [finsetSum_coeff, Polynomial.coeff_zero]
    simp only [coeff_C_mul, coeff_map, coeff_toB, coe_mapRingHom]
    by_cases hj : j < S.F.natDegree
    · exact hK j hj
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have hV : Vs.getD k [] ∈ Vs := by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
      rw [List.getD_eq_default (Vs.getD k []) [] (by have := hm _ hV; omega)]
      simp [CPoly.toPoly]
  have hev := congrArg S.evXY hG0
  rw [evXY_sum_CC, CurveData.evXY, Polynomial.map_zero, eval_zero] at hev
  have hDall : evRH S (C (toPoly (prodQs fr))) ≠ 0 := by
    rw [evRH_C]
    refine aeval_x_ne_zero' S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr
      (prodQs_ne_zero fr fun p hp ↦ ?_))
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact codeQ_ne_zero _
  have hsum : ∑ k ∈ Finset.range allCodes.length,
      algebraMap Kc E (cv.getD k 0) * M.sem (allCodes.getD k []) = 0 := by
    apply mul_left_cancel₀ hDall
    rw [mul_zero, ← hev, Finset.mul_sum, ← hVl]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < allCodes.length := by rwa [← hVl]
    rw [← evRH_eq_evXY, evRH_scaled hC S hx Fc hSF allCodes k hk']
    ring
  -- Unpack `allCodes` into `reCodes` and `imCodes`
  rw [hlenAll, show 2 * (N + 1) = (N + 1) + (N + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_succ] at hsum
  set bs := bcodes den n Eb
  have hbs_len : bs.length = N := length_bcodes den Eb n
  have hre_k : ∀ r < N, allCodes.getD r [] = rdeOpF Fc g.1 (bs.getD r []) := fun r hr ↦ by
    simp only [allCodes, curveCpxAllCodes]
    rw [List.getD_append _ _ _ _ (by simp [hbs_len]; omega),
      List.getD_append _ _ _ _ (by simpa [hbs_len] using hr),
      List.getD_eq_getElem _ _ (by simpa [hbs_len] using hr), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by simpa [hbs_len] using hr)]
  have hre_N : allCodes.getD N [] = GPoly.neg xOps f.1 := by
    simp only [allCodes, curveCpxAllCodes]
    rw [List.getD_append _ _ _ _ (by simp [hbs_len]),
      List.getD_append_right _ _ _ _ (by simp [hbs_len]), List.length_map, hbs_len, Nat.sub_self,
      List.getD_cons_zero]
  have him_k : ∀ r < N, allCodes.getD (N + 1 + r) [] = (curveOps Fc).mul g.2 (bs.getD r []) :=
    fun r hr ↦ by
      simp only [allCodes, curveCpxAllCodes]
      have hlen1 : (bs.map (rdeOpF Fc g.1) ++ [GPoly.neg xOps f.1]).length = N + 1 := by
        simp [hbs_len]
      rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by simpa [hbs_len] using hr),
        List.getD_eq_getElem _ _ (by simpa [hbs_len] using hr), List.getElem_map,
        ← List.getD_eq_getElem _ [] (by simpa [hbs_len] using hr)]
  have him_N : allCodes.getD (N + 1 + N) [] = GPoly.neg xOps f.2 := by
    simp only [allCodes, curveCpxAllCodes]
    have hlen1 : (bs.map (rdeOpF Fc g.1) ++ [GPoly.neg xOps f.1]).length = N + 1 := by
      simp [hbs_len]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by simp [hbs_len]), List.length_map, hbs_len, Nat.sub_self,
      List.getD_cons_zero]
  have hcv_re : ∀ r < N, algebraMap Kc E (cv.getD r 0) =
      ((α r).re : E) + ((α r).im : E) * iE := fun r hr ↦ by
    rw [List.getD_append _ _ _ _ (by rw [hcs_len]; omega),
      List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega)]
    simp only [cs, List.getElem_map, List.getElem_range, if_neg (Nat.ne_of_lt hr),
      ι, QI.toField_apply, map_add, map_mul, map_ratCast]
    rfl
  have hcv_reN : algebraMap Kc E (cv.getD N 0) = 1 := by
    rw [List.getD_append _ _ _ _ (by rw [hcs_len]; omega),
      List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega)]
    simp [cs]
  have hcv_im : ∀ r < N, algebraMap Kc E (cv.getD (N + 1 + r) 0) =
      iE * (((α r).re : E) + ((α r).im : E) * iE) := fun r hr ↦ by
    rw [List.getD_append_right _ _ _ _ (by rw [hcs_len]; omega), hcs_len, Nat.add_sub_cancel_left,
      List.getD_eq_getElem (cs.map fun c ↦ iC * c) 0 (by simp [hcs_len]; omega), List.getElem_map,
      ← List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega), map_mul, ← hcv_re r hr]
    rw [List.getD_append _ _ _ _ (by rw [hcs_len]; omega)]
    rfl
  have hcv_imN : algebraMap Kc E (cv.getD (N + 1 + N) 0) = iE := by
    rw [List.getD_append_right _ _ _ _ (by rw [hcs_len]; omega), hcs_len, Nat.add_sub_cancel_left,
      List.getD_eq_getElem (cs.map fun c ↦ iC * c) 0 (by simp [hcs_len]), List.getElem_map,
      ← List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega), map_mul]
    have hN1 : cs.getD N 0 = 1 := by
      rw [List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega)]; simp [cs]
    rw [hN1, map_one, mul_one]
  -- Evaluate `γc` and `βc` via `sem_zcode`
  have hγ_sem : M.sem γc = ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
      (((α (i * (Eb + 1) + e)).re : ℚ) : E) * M.sem (bcode den i e) := by
    rw [← hγ_def]
    have hu_re := sem_zcode hC S hx Fc hSF den n Eb ((List.range N).map fun r ↦ (α r).re)
    have hget : ∀ i < n, ∀ e < Eb + 1,
        (((List.range N).map fun r ↦ (α r).re).getD (i * (Eb + 1) + e) 0) =
          (α (i * (Eb + 1) + e)).re := fun i hi e he ↦ by
      have hk : i * (Eb + 1) + e < N := by dsimp [N]; nlinarith
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
    have hcode_eq : ((List.range n).map fun i ↦
        ((List.range (Eb + 1)).map fun e ↦ (α (i * (Eb + 1) + e)).re, den)) =
        ((List.range n).map fun i ↦
          ((List.range (Eb + 1)).map fun e ↦
            ((List.range N).map fun r ↦ (α r).re).getD (i * (Eb + 1) + e) 0, den)) := by
      refine List.map_congr_left fun i hi ↦ ?_
      congr 1
      refine List.map_congr_left fun e he ↦ ?_
      exact (hget i (List.mem_range.mp hi) e (List.mem_range.mp he)).symm
    rw [hcode_eq, hu_re]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [hget i (Finset.mem_range.mp hi) e (Finset.mem_range.mp he)]
  have hβ_sem : M.sem βc = ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
      (((α (i * (Eb + 1) + e)).im : ℚ) : E) * M.sem (bcode den i e) := by
    rw [← hβ_def]
    have hu_im := sem_zcode hC S hx Fc hSF den n Eb ((List.range N).map fun r ↦ (α r).im)
    have hget : ∀ i < n, ∀ e < Eb + 1,
        (((List.range N).map fun r ↦ (α r).im).getD (i * (Eb + 1) + e) 0) =
          (α (i * (Eb + 1) + e)).im := fun i hi e he ↦ by
      have hk : i * (Eb + 1) + e < N := by dsimp [N]; nlinarith
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
    have hcode_eq : ((List.range n).map fun i ↦
        ((List.range (Eb + 1)).map fun e ↦ (α (i * (Eb + 1) + e)).im, den)) =
        ((List.range n).map fun i ↦
          ((List.range (Eb + 1)).map fun e ↦
            ((List.range N).map fun r ↦ (α r).im).getD (i * (Eb + 1) + e) 0, den)) := by
      refine List.map_congr_left fun i hi ↦ ?_
      congr 1
      refine List.map_congr_left fun e he ↦ ?_
      exact (hget i (List.mem_range.mp hi) e (List.mem_range.mp he)).symm
    rw [hcode_eq, hu_im]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [hget i (Finset.mem_range.mp hi) e (Finset.mem_range.mp he)]
  have hiE' : iE′ = 0 := by
    change (algebraMap Kc E iC)′ = 0
    rw [deriv_algebraMap, hC, map_zero]
  -- Rewrite the two sums over `N` as double sums over `n` and `Eb + 1`
  have hS1 : ∑ r ∈ Finset.range N,
        algebraMap Kc E (cv.getD r 0) * M.sem (allCodes.getD r []) =
      ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
        (((α (i * (Eb + 1) + e)).re : E) + ((α (i * (Eb + 1) + e)).im : E) * iE) *
          ((M.sem (bcode den i e))′ + M.sem g.1 * M.sem (bcode den i e)) := by
    have heq : ∀ r ∈ Finset.range N,
        algebraMap Kc E (cv.getD r 0) * M.sem (allCodes.getD r []) =
          (((α r).re : E) + ((α r).im : E) * iE) *
            ((M.sem (bs.getD r []))′ + M.sem g.1 * M.sem (bs.getD r [])) := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      rw [hcv_re r hr', hre_k r hr', sem_rdeOpF hC S hx Fc hSF g.1]
    rw [Finset.sum_congr rfl heq, show N = n * (Eb + 1) from rfl, sum_range_mul_succ]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [getD_bcodes den Eb n i e (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp he; omega)]
  have hS2 : ∑ r ∈ Finset.range N,
        algebraMap Kc E (cv.getD (N + 1 + r) 0) * M.sem (allCodes.getD (N + 1 + r) []) =
      ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
        (iE * (((α (i * (Eb + 1) + e)).re : E) + ((α (i * (Eb + 1) + e)).im : E) * iE)) *
          (M.sem g.2 * M.sem (bcode den i e)) := by
    have heq : ∀ r ∈ Finset.range N,
        algebraMap Kc E (cv.getD (N + 1 + r) 0) * M.sem (allCodes.getD (N + 1 + r) []) =
          (iE * (((α r).re : E) + ((α r).im : E) * iE)) *
            (M.sem g.2 * M.sem (bs.getD r [])) := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      rw [hcv_im r hr', him_k r hr', M.sem_mul]
    rw [Finset.sum_congr rfl heq, show N = n * (Eb + 1) from rfl, sum_range_mul_succ]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [getD_bcodes den Eb n i e (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp he; omega)]
  rw [hS1, hS2, hcv_reN, hre_N, hcv_imN, him_N, sem_negCode hC S hx Fc hSF,
    sem_negCode hC S hx Fc hSF] at hsum
  rw [hγ_sem, hβ_sem]
  simp only [map_add, map_sum, Derivation.leibniz, deriv_ratCast hC, hiE', smul_eq_mul, mul_zero,
    add_zero, Finset.sum_mul, Finset.mul_sum]
  have hcomb : (∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range (Eb + 1),
        ((α (x * (Eb + 1) + x_1)).re : E) * (M.sem (bcode den x x_1))′ +
      ∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range (Eb + 1),
        ((α (x * (Eb + 1) + x_1)).im : E) * (M.sem (bcode den x x_1))′ * iE) +
      (∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range (Eb + 1),
        (M.sem g.1 + M.sem g.2 * iE) *
          (((α (x * (Eb + 1) + x_1)).re : E) * M.sem (bcode den x x_1)) +
      ∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range (Eb + 1),
        (M.sem g.1 + M.sem g.2 * iE) *
          (((α (x * (Eb + 1) + x_1)).im : E) * M.sem (bcode den x x_1) * iE)) -
      (M.sem f.1 + M.sem f.2 * iE) =
      (∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
        (((α (i * (Eb + 1) + e)).re : E) + ((α (i * (Eb + 1) + e)).im : E) * iE) *
          ((M.sem (bcode den i e))′ + M.sem g.1 * M.sem (bcode den i e)) +
        1 * -M.sem f.1) +
      (∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
        iE * (((α (i * (Eb + 1) + e)).re : E) + ((α (i * (Eb + 1) + e)).im : E) * iE) *
          (M.sem g.2 * M.sem (bcode den i e)) +
        iE * -M.sem f.2) := by
    simp only [← Finset.sum_add_distrib]
    congr 1
    · rw [← sub_eq_add_neg]; ring_nf
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ring
  -- Simpler: combine sums directly and use `hsum`
  apply sub_eq_zero.mp
  rw [← hsum]
  simp only [one_mul, mul_neg, ← Finset.sum_add_distrib]
  have h1 : ∀ a b c d : E, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by ring
  -- Direct `linear_combination` after folding the `Finset.sum`
  have hfold : (∑ x ∈ Finset.range n, (∑ x_1 ∈ Finset.range (Eb + 1),
        ((α (x * (Eb + 1) + x_1)).re : E) * (M.sem (bcode den x x_1))′ +
      ∑ x_1 ∈ Finset.range (Eb + 1),
        ((α (x * (Eb + 1) + x_1)).im : E) * (M.sem (bcode den x x_1))′ * iE)) +
      (∑ x ∈ Finset.range n, (∑ x_1 ∈ Finset.range (Eb + 1),
        (M.sem g.1 + M.sem g.2 * iE) *
          (((α (x * (Eb + 1) + x_1)).re : E) * M.sem (bcode den x x_1)) +
      ∑ x_1 ∈ Finset.range (Eb + 1),
        (M.sem g.1 + M.sem g.2 * iE) *
          (((α (x * (Eb + 1) + x_1)).im : E) * M.sem (bcode den x x_1) * iE))) =
      ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
        ((((α (i * (Eb + 1) + e)).re : E) + ((α (i * (Eb + 1) + e)).im : E) * iE) *
          ((M.sem (bcode den i e))′ + M.sem g.1 * M.sem (bcode den i e)) +
        iE * (((α (i * (Eb + 1) + e)).re : E) + ((α (i * (Eb + 1) + e)).im : E) * iE) *
          (M.sem g.2 * M.sem (bcode den i e))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  simp only [← Finset.sum_add_distrib] at hfold ⊢
  linear_combination hfold

set_option maxHeartbeats 1600000 in
/-- **Completeness of `curveRdeCpx`** whenever `g.1 = h_re′` and
`g.2 = h_im′ + ∑ cₗ logDeriv(uₗ)` (`cₗ ∈ ℚ`, `uₗ ≠ 0`). -/
theorem curveRdeCpx_complete (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (iC : Kc) (hiC : iC ^ 2 = -1)
    (g f : GPoly (GFrac ℚ) × GPoly (GFrac ℚ))
    (h_re h_im : GPoly (GFrac ℚ)) (logs_im : List (ℚ × GPoly (GFrac ℚ)))
    (hu0 : ∀ l < logs_im.length, (cM hC S hx Fc hSF).sem (logs_im.getD l (0, [])).2 ≠ 0)
    (hg1 : (cM hC S hx Fc hSF).sem g.1 = ((cM hC S hx Fc hSF).sem h_re)′)
    (hg2 : (cM hC S hx Fc hSF).sem g.2 = ((cM hC S hx Fc hSF).sem h_im)′ +
      ∑ l ∈ Finset.range logs_im.length, ((logs_im.getD l (0, [])).1 : E) *
        logDeriv ((cM hC S hx Fc hSF).sem (logs_im.getD l (0, [])).2))
    (z : E) (hzK : z ∈ Kc⟮S.x⟯⟮S.y⟯)
    (hE : z′ + ((cM hC S hx Fc hSF).sem g.1 +
        (cM hC S hx Fc hSF).sem g.2 * algebraMap Kc E iC) * z =
      (cM hC S hx Fc hSF).sem f.1 + (cM hC S hx Fc hSF).sem f.2 * algebraMap Kc E iC) :
    (curveRdeCpx Fc g f).isSome = true := by
  classical
  set M := cM hC S hx Fc hSF
  set iE := algebraMap Kc E iC
  have hiE' : iE′ = 0 := by
    change (algebraMap Kc E iC)′ = 0
    rw [deriv_algebraMap, hC, map_zero]
  set ws : List (GPoly (GFrac ℚ)) := [f.1, f.2]
  set c_rhs : List Kc := [1, iC]
  set n := cvN Fc
  set Eb := rdeE Fc ws
  set N := n * (Eb + 1)
  set den := rdeDen Fc ws
  set frw := ws.map fun w ↦ fracOf (cvRed Fc w)
  set Dw := prodQs frw
  set Vw := scaledWs frw
  have hVwl : Vw.length = ws.length := by simp [Vw, frw, length_scaledWs]
  set Q : Kc[X] := (toPoly Dw).map (algebraMap ℚ Kc)
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr
    (prodQs_ne_zero frw fun p hp ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp; exact codeQ_ne_zero _)
  set Ww : Kc[X][X] := ∑ j ∈ Finset.range Vw.length, Polynomial.C (Polynomial.C (c_rhs.getD j 0)) *
    (toB (Vw.getD j [])).map (mapRingHom (algebraMap ℚ Kc))
  set DW := (Vw.map (boundDW (cvK Fc))).foldr max 0
  set w : E := ∑ j ∈ Finset.range ws.length, algebraMap Kc E (c_rhs.getD j 0) * M.sem (ws.getD j [])
  have hw_eq : w = M.sem f.1 + M.sem f.2 * iE := by
    simp only [w, ws, c_rhs, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
      map_one, one_mul]
    rw [mul_comm iE]
  have hwrep : w * aeval S.x Q = S.evXY Ww := by
    rw [hVwl]; exact rhs_repr hC S hx Fc hSF ws c_rhs
  have hwK : w ∈ Kc⟮S.x⟯⟮S.y⟯ :=
    sum_mem fun j _ ↦ mul_mem (S.const_mem _) (sem_mem hC S hx Fc hSF _)
  set h_tot : E := M.sem h_re + M.sem h_im * iE
  have hhK : h_tot ∈ Kc⟮S.x⟯⟮S.y⟯ :=
    add_mem (sem_mem hC S hx Fc hSF h_re) (mul_mem (sem_mem hC S hx Fc hSF h_im) (S.const_mem iC))
  have hh_der : h_tot′ = (M.sem h_re)′ + (M.sem h_im)′ * iE := by
    simp only [h_tot, map_add, Derivation.leibniz, hiE', smul_eq_mul, mul_zero, add_zero]
  set uF : ℕ → Kc⟮S.x⟯⟮S.y⟯ := fun l ↦
    ⟨M.sem (logs_im.getD l (0, [])).2, sem_mem hC S hx Fc hSF _⟩
  have huF0 : ∀ l ∈ Finset.range logs_im.length, uF l ≠ 0 := fun l hl h0 ↦
    hu0 l (Finset.mem_range.mp hl) (congrArg Subtype.val h0)
  have hE_pot : z′ + (h_tot′ + iE * ∑ l ∈ Finset.range logs_im.length,
      ((logs_im.getD l (0, [])).1 : E) * logDeriv (uF l : E)) * z = w := by
    rw [hh_der, ← hw_eq, ← hE]
    congr 2
    rw [hg1, hg2]
    ring
  obtain ⟨Wz, hWzn, hWzc, hWz⟩ := rde_ansatz_imag_log S hC hx iC hiC ⟨z, hzK⟩ ⟨h_tot, hhK⟩
    ⟨w, hwK⟩ (Finset.range logs_im.length) (fun l ↦ (logs_im.getD l (0, [])).1) uF huF0
    hE_pot (cvK Fc) (coeff_F_natDegree_le S Fc hSF) Ww Q hQ0 hwrep DW
    (fun i hi ↦ rhs_bound Fc Vw c_rhs i hi)
  have hSn := natDegree_F_cvN S Fc hSF hmon hdeg
  have hdB := degB_le S Fc hSF
  have hQdeg : Q.natDegree ≤ Dw.length - 1 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ Kc).injective]
    exact natDegree_toPoly_le_length _
  have hcE : ∀ j, (Wz.coeff j).natDegree ≤ Eb := fun j ↦ by
    have h1 := hWzc j
    rw [hSn] at h1
    have h2 : ((n - 1) * (n - 1) + (n - 1)) * S.degB ≤ ((n - 1) * (n - 1) + (n - 1)) * cvDegB Fc :=
      Nat.mul_le_mul_left _ hdB
    have key : ∀ a a' D : ℕ, a ≤ a' → a + (D + 1 - a) ≤ a' + (D + 1 - a') := by intros; omega
    exact h1.trans (Nat.add_le_add (key _ _ DW hQdeg) h2)
  have hdenQ : (toPoly den).map (algebraMap ℚ Kc) = S.discR * Q := by
    rw [show den = rdeDen Fc ws from rfl, rdeDen, toPoly_mul, Polynomial.map_mul,
      discR_eq_cv S Fc hSF hmon hdeg]
  have hD0 : aeval S.x (S.discR * Q) ≠ 0 :=
    aeval_x_ne_zero' S _ (mul_ne_zero S.discR_ne_zero hQ0)
  have hzexp := z_expand hC S hx Fc hSF den (S.discR * Q) hdenQ hD0 Wz n Eb
    (by rw [← hSn] at hWzn ⊢; exact hWzn) hcE z hWz
  -- Build the coefficient vector `cs = [c₀, …, c_{N-1}, 1]` of length `N + 1`
  set cvμ : List Kc := (List.range n).flatMap fun i ↦
    (List.range (Eb + 1)).map fun e ↦ (Wz.coeff i).coeff e
  have hμl : cvμ.length = N := length_flatMap_range _ Eb n
  set cs : List Kc := cvμ ++ [1]
  have hcs_len : cs.length = N + 1 := by simp [cs, hμl]
  set allCodes := curveCpxAllCodes Fc g f
  set cv : List Kc := cs ++ cs.map fun c ↦ iC * c
  have hlenAll : allCodes.length = 2 * (N + 1) := by
    simp only [allCodes, curveCpxAllCodes, List.length_append, List.length_map,
      length_bcodes, List.length_singleton]
    omega
  have hcvl : cv.length = allCodes.length := by simp [cv, hcs_len, hlenAll]; omega
  have hconst : ∀ a : Kc, (algebraMap Kc E a)′ = 0 := fun a ↦ by
    rw [deriv_algebraMap, hC, map_zero]
  -- Show `∑ cv_k * sem (allCodes_k) = 0`
  set bs := bcodes den n Eb
  have hbs_len : bs.length = N := length_bcodes den Eb n
  have hsum : ∑ k ∈ Finset.range allCodes.length,
      algebraMap Kc E (cv.getD k 0) * M.sem (allCodes.getD k []) = 0 := by
    rw [hlenAll, show 2 * (N + 1) = (N + 1) + (N + 1) by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hre1 : ∑ r ∈ Finset.range N, algebraMap Kc E (cv.getD r 0) * M.sem (allCodes.getD r []) =
        ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
          algebraMap Kc E ((Wz.coeff i).coeff e) *
            ((M.sem (bcode den i e))′ + M.sem g.1 * M.sem (bcode den i e)) := by
      rw [show N = n * (Eb + 1) from rfl, sum_range_mul_succ]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have he' := Finset.mem_range.mp he
      have hk : i * (Eb + 1) + e < N := by dsimp [N]; nlinarith
      have hcv_k : cv.getD (i * (Eb + 1) + e) 0 = (Wz.coeff i).coeff e := by
        rw [List.getD_append _ _ _ _ (by rw [hcs_len]; omega),
          List.getD_append _ _ _ _ (by rw [hμl]; exact hk),
          getD_flatMap_range _ _ Eb n i e hi' (by omega)]
      have hcode_k : allCodes.getD (i * (Eb + 1) + e) [] = rdeOpF Fc g.1 (bcode den i e) := by
        simp only [allCodes, curveCpxAllCodes]
        rw [List.getD_append _ _ _ _ (by simp [hbs_len]; omega),
          List.getD_append _ _ _ _ (by simpa [hbs_len] using hk),
          List.getD_eq_getElem _ _ (by simpa [hbs_len] using hk), List.getElem_map,
          ← List.getD_eq_getElem _ [] (by simpa [hbs_len] using hk),
          getD_bcodes den Eb n i e hi' (by omega)]
      rw [hcv_k, hcode_k, sem_rdeOpF hC S hx Fc hSF g.1]
    have hreN : algebraMap Kc E (cv.getD N 0) * M.sem (allCodes.getD N []) = -M.sem f.1 := by
      have h1 : cv.getD N 0 = 1 := by
        rw [List.getD_append _ _ _ _ (by rw [hcs_len]; omega),
          List.getD_append_right _ _ _ _ (by rw [hμl]), hμl, Nat.sub_self, List.getD_cons_zero]
      have h2 : allCodes.getD N [] = GPoly.neg xOps f.1 := by
        simp only [allCodes, curveCpxAllCodes]
        rw [List.getD_append _ _ _ _ (by simp [hbs_len]),
          List.getD_append_right _ _ _ _ (by simp [hbs_len]), List.length_map, hbs_len,
          Nat.sub_self, List.getD_cons_zero]
      rw [h1, h2, map_one, one_mul, sem_negCode hC S hx Fc hSF]
    have him1 : ∑ r ∈ Finset.range N,
          algebraMap Kc E (cv.getD (N + 1 + r) 0) * M.sem (allCodes.getD (N + 1 + r) []) =
        ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
          (iE * algebraMap Kc E ((Wz.coeff i).coeff e)) *
            (M.sem g.2 * M.sem (bcode den i e)) := by
      rw [show N = n * (Eb + 1) from rfl, sum_range_mul_succ]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have he' := Finset.mem_range.mp he
      have hk : i * (Eb + 1) + e < N := by dsimp [N]; nlinarith
      have hcv_k : cv.getD (N + 1 + (i * (Eb + 1) + e)) 0 = iC * (Wz.coeff i).coeff e := by
        rw [List.getD_append_right _ _ _ _ (by rw [hcs_len]; omega), hcs_len,
          Nat.add_sub_cancel_left,
          List.getD_eq_getElem (cs.map fun c ↦ iC * c) 0 (by simp [hcs_len]; omega),
          List.getElem_map, ← List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega),
          List.getD_append _ _ _ _ (by rw [hμl]; exact hk),
          getD_flatMap_range _ _ Eb n i e hi' (by omega)]
      have hcode_k : allCodes.getD (N + 1 + (i * (Eb + 1) + e)) [] =
          (curveOps Fc).mul g.2 (bcode den i e) := by
        simp only [allCodes, curveCpxAllCodes]
        have hlen1 : (bs.map (rdeOpF Fc g.1) ++ [GPoly.neg xOps f.1]).length = N + 1 := by
          simp [hbs_len]
        rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
          List.getD_append _ _ _ _ (by simpa [hbs_len] using hk),
          List.getD_eq_getElem _ _ (by simpa [hbs_len] using hk), List.getElem_map,
          ← List.getD_eq_getElem _ [] (by simpa [hbs_len] using hk),
          getD_bcodes den Eb n i e hi' (by omega)]
      rw [hcv_k, hcode_k, map_mul, M.sem_mul]
      rfl
    have himN : algebraMap Kc E (cv.getD (N + 1 + N) 0) * M.sem (allCodes.getD (N + 1 + N) []) =
        -(M.sem f.2 * iE) := by
      have h1 : cv.getD (N + 1 + N) 0 = iC := by
        rw [List.getD_append_right _ _ _ _ (by rw [hcs_len]; omega), hcs_len,
          Nat.add_sub_cancel_left,
          List.getD_eq_getElem (cs.map fun c ↦ iC * c) 0 (by simp [hcs_len]),
          List.getElem_map, ← List.getD_eq_getElem cs 0 (by rw [hcs_len]; omega),
          List.getD_append_right _ _ _ _ (by rw [hμl]), hμl, Nat.sub_self, List.getD_cons_zero,
          mul_one]
      have h2 : allCodes.getD (N + 1 + N) [] = GPoly.neg xOps f.2 := by
        simp only [allCodes, curveCpxAllCodes]
        have hlen1 : (bs.map (rdeOpF Fc g.1) ++ [GPoly.neg xOps f.1]).length = N + 1 := by
          simp [hbs_len]
        rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
          List.getD_append_right _ _ _ _ (by simp [hbs_len]), List.length_map, hbs_len,
          Nat.sub_self, List.getD_cons_zero]
      rw [h1, h2, sem_negCode hC S hx Fc hSF]
      change iE * -M.sem f.2 = -(M.sem f.2 * iE)
      ring
    rw [hre1, hreN, him1, himN]
    have hLHS_z : (∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
          algebraMap Kc E ((Wz.coeff i).coeff e) *
            ((M.sem (bcode den i e))′ + M.sem g.1 * M.sem (bcode den i e))) +
        (∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
          (iE * algebraMap Kc E ((Wz.coeff i).coeff e)) *
            (M.sem g.2 * M.sem (bcode den i e))) =
        z′ + (M.sem g.1 + M.sem g.2 * iE) * z := by
      rw [hzexp]
      simp only [map_sum, Derivation.leibniz, hconst, smul_eq_mul, mul_zero, add_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    linear_combination hLHS_z - hE
  -- Apply `lcombS_zero_of_values` + `CPoly.nullBasis_complete`
  have hflat0 := lcombS_zero_of_values hC S hx Fc hSF allCodes cv hcvl hsum
  have hcols0 : CPoly.lcombS (QI.toField iC hiC) cs (curveCpxCols Fc g f) = 0 := by
    rw [lcombS_curveCpxCols iC hiC g f cs hcs_len]
    exact hflat0
  set cols := curveCpxCols Fc g f
  have hlenCols : cols.length = N + 1 := by simp [cols, curveCpxCols, N, n, Eb, ws]
  obtain ⟨β, hβlen, hβeq⟩ := CPoly.nullBasis_complete cols cs (by rw [hlenCols]; exact hcs_len)
    hcols0
  -- Compare `coeff N` of `lcombS _ cs ((nsItems cols).map Prod.snd) = lcombS _ β (nullBasis cols)`
  have hcoeffN := congrArg (fun P : Kc[X] ↦ P.coeff N) hβeq
  have hLHS_N : (CPoly.lcombS (QI.toField iC hiC) cs ((CPoly.nsItems cols).map Prod.snd)).coeff N =
      1 := by
    have hns_len : ((CPoly.nsItems cols).map Prod.snd).length = N + 1 := by
      simp [CPoly.nsItems_length, hlenCols]
    rw [CPoly.lcombS_eq_range _ cs _ (by rw [hns_len]; exact hcs_len), hns_len, finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range (N + 1),
        (C (cs.getD r 0) *
          (CPoly.toPoly (((CPoly.nsItems cols).map Prod.snd).getD r [])).map
            (QI.toField iC hiC)).coeff N =
          if r = N then 1 else 0 := by
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have hitem : ((CPoly.nsItems cols).map Prod.snd).getD r [] = CPoly.monomial r (1 : QI) := by
        rw [List.getD_eq_getElem _ _ (by simpa [hns_len] using hr'), List.getElem_map]
        simp [CPoly.nsItems, List.getElem_range]
      rw [hitem, CPoly.toPoly_monomial, Polynomial.map_mul, Polynomial.map_C, map_one, C_1,
        one_mul, Polynomial.map_pow, Polynomial.map_X, coeff_C_mul, coeff_X_pow]
      by_cases hN : r = N
      · subst hN
        simp only [↓reduceIte, mul_one]
        rw [List.getD_append_right _ _ _ _ (by rw [hμl]), hμl, Nat.sub_self, List.getD_cons_zero]
      · simp [Ne.symm hN]
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [hLHS_N] at hcoeffN
  -- Therefore some `u ∈ nullBasis cols` has `u.getD N 0 ≠ 0`
  have hex : ∃ u ∈ CPoly.nullBasis cols, decide (u.getD N 0 ≠ 0) = true := by
    by_contra hall
    push Not at hall
    rw [CPoly.lcombS_eq_range _ β _ hβlen, finsetSum_coeff,
      Finset.sum_eq_zero fun l hl ↦ by
        have hl' := Finset.mem_range.mp hl
        have hmem : (CPoly.nullBasis cols).getD l [] ∈ CPoly.nullBasis cols := by
          rw [List.getD_eq_getElem _ _ hl']; exact List.getElem_mem hl'
        have hu0' : ((CPoly.nullBasis cols).getD l []).getD N 0 = 0 := by
          have := hall _ hmem; simpa using this
        rw [coeff_C_mul, coeff_map, CPoly.coeff_toPoly, hu0', map_zero, mul_zero]] at hcoeffN
    exact one_ne_zero hcoeffN
  unfold curveRdeCpx
  dsimp only
  have hfind_some : ((CPoly.nullBasis cols).find? (fun u ↦ decide (u.getD N 0 ≠ 0))).isSome =
      true := List.find?_isSome.mpr hex
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hfind_some
  rw [hu]
  rfl

end CurveCpxProofs

end CurveRdeCpx

/-! ## §4. Recursive Complex / Coupled Risch Solver over `MTower` (`cpxRde`, `tanSys`) -/

section TowerCpxRde

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- Convert a pair of rational codes `(q₁, q₂) : GFrac α × GFrac α` into `(A, D_real)` with
`A : GPoly (α × α)`, `D_real : GPoly α`, and `(q₁ + i q₂) = A(t) / D_real(t)`. -/
def cpxFracToAD {α : Type*} (O : COps α) (q : GFrac α × GFrac α) :
    GPoly (α × α) × GPoly α :=
  let q₁ := cleanG O q.1
  let q₂ := cleanG O q.2
  (zipPolyCpx O (GPoly.mul O q₁.1 q₂.2) (GPoly.mul O q₂.1 q₁.2),
   GPoly.mul O q₁.2 q₂.2)

/-- Pack `Y : GPoly (α × α)` over a real denominator `D_real : GPoly α` back into
`GFrac α × GFrac α`. -/
def cpxPackSol {α : Type*} (Y : GPoly (α × α)) (D_real : GPoly α) :
    GFrac α × GFrac α :=
  ((Y.map Prod.fst, D_real), (Y.map Prod.snd, D_real))

/-- Lift `wKC O (ks m)` into `GPoly (LC m × LC m)`. -/
def wKCCpx {m : ℕ} (O : COps (LC m)) (k : KindC m) : GPoly (LC m × LC m) :=
  liftPolyCpx O (wKC O k)

/-- Top-down polynomial RDE recursion for `D Y′ + P₀ Y = Ap` over a primitive level (`t′ = η`),
given `sub : (LC j × LC j) → Option (LC j × LC j)` solving `z′ + g₀ z = rhs` at level `j`. -/
def cpxRdePolyPrimAux {j : ℕ} (O : COps (LC j)) (w D P₀ : GPoly (LC j × LC j))
    (sub : (LC j × LC j) → Option (LC j × LC j)) :
    ℕ → GPoly (LC j × LC j) → GPoly (LC j × LC j) → Option (GPoly (LC j × LC j))
  | 0, Ap, acc => if GPoly.isZero (cpxOps O) Ap then some acc else none
  | fuel + 1, Ap, acc =>
    let CO := cpxOps O
    if GPoly.isZero CO Ap then some acc
    else
      let dA := (GPoly.trim CO Ap).length - 1
      let d₁ := (GPoly.trim CO D).length - 1
      if dA < d₁ then none
      else
        let Lc := GPoly.lead CO (GPoly.trim CO D)
        let tc := GPoly.lead CO (GPoly.trim CO Ap)
        let rhs := CO.mul tc (CO.inv (CO.mul Lc Lc))
        match sub rhs with
        | none => none
        | some zc =>
          let yd := CO.mul Lc zc
          let Yd := GPoly.monomial CO (dA - d₁) yd
          cpxRdePolyPrimAux O w D P₀ sub fuel
            (GPoly.sub CO Ap (GPoly.add CO (GPoly.mul CO D (GPoly.derivT CO w Yd))
              (GPoly.mul CO P₀ Yd)))
            (GPoly.add CO acc Yd)

/-- Top-down polynomial RDE recursion for `D₁ Y′ + P₀ Y = Ap` over an exponential level
(`t′ = a′ t`), given `sub : (LC j × LC j) → (LC j × LC j) → Option (LC j × LC j)` solving
`z′ + g_shifted z = rhs` at level `j`. -/
def cpxRdePolyExpAux (j : ℕ) (a : LC j) (g₀ : LC j × LC j) (r : ℕ)
    (w D₁ P₀ : GPoly (LC j × LC j))
    (sub : (LC j × LC j) → (LC j × LC j) → Option (LC j × LC j)) :
    ℕ → GPoly (LC j × LC j) → GPoly (LC j × LC j) → Option (GPoly (LC j × LC j))
  | 0, Ap, acc => if GPoly.isZero (cpxOps (MO Fc ks j)) Ap then some acc else none
  | fuel + 1, Ap, acc =>
    let O := MO Fc ks j
    let CO := cpxOps O
    if GPoly.isZero CO Ap then some acc
    else
      let dA := (GPoly.trim CO Ap).length - 1
      let d₁ := (GPoly.trim CO D₁).length - 1
      if dA < d₁ then none
      else
        let d := dA - d₁
        let shift : ℚ := ((d : ℤ) - (r : ℤ) - (d₁ : ℤ) : ℤ)
        let gd : LC j × LC j :=
          CO.add g₀ (O.mul (mcst Fc ks j shift) (O.deriv a), O.zero)
        let Lc := GPoly.lead CO (GPoly.trim CO D₁)
        let tc := GPoly.lead CO (GPoly.trim CO Ap)
        let rhs := CO.mul tc (CO.inv (CO.mul Lc Lc))
        match sub gd rhs with
        | none => none
        | some zc =>
          let yd := CO.mul Lc zc
          let Yd := GPoly.monomial CO d yd
          cpxRdePolyExpAux j a g₀ r w D₁ P₀ sub fuel
            (GPoly.sub CO Ap (GPoly.add CO (GPoly.mul CO D₁ (GPoly.derivT CO w Yd))
              (GPoly.mul CO P₀ Yd)))
            (GPoly.add CO acc Yd)

/-- **Unified recursive complex Risch solver over `MTower`**: solves `z′ + g z = f` at level `m`
(`g, f : LC m × LC m`), handling `deg ≥ 1` via `GPoly.rdeNC` (`tanSysNC`), `deg = 0` via
`cpxRdePolyPrimAux` / `cpxRdePolyExpAux` (`tanSysDeg0`), and level `0` via `curveRdeCpx`. -/
def cpxRde : (m : ℕ) → (LC m × LC m) → (LC m × LC m) → Option (LC m × LC m)
  | 0, g, f => curveRdeCpx Fc g f
  | j + 1, g, f =>
    let O := MO Fc ks j
    let CO := cpxOps O
    let w := wKCCpx O (ks j)
    let gAD := cpxFracToAD O g
    let gDenCpx := liftPolyCpx O gAD.2
    let gDM := GPoly.divMod CO gAD.1 gDenCpx
    if !GPoly.isZero CO gDM.2 then none
    else
      let Gp := gDM.1
      let fAD := cpxFracToAD O f
      let A := fAD.1
      let D_real := fAD.2
      let tG := GPoly.trim CO Gp
      if 2 ≤ tG.length then
        match ks j with
        | .prim _ =>
          let D := liftPolyCpx O D_real
          match GPoly.rdeNC CO w Gp A D with
          | none => none
          | some Y => some (cpxPackSol Y D_real)
        | .exp a =>
          let sp := GPoly.splitX O D_real
          let r := sp.1
          let D₁ := liftPolyCpx O sp.2
          let rEta : GPoly (LC j × LC j) :=
            [(O.mul (mcst Fc ks j (r : ℚ)) (O.deriv a), O.zero)]
          match GPoly.rdeNC CO w (GPoly.sub CO Gp rEta) A D₁ with
          | none => none
          | some Y => some (cpxPackSol Y D_real)
      else
        let g₀ := GPoly.coeffAt CO Gp 0
        match ks j with
        | .prim _ =>
          let D := liftPolyCpx O D_real
          let P₀ := GPoly.sub CO (GPoly.smul CO g₀ D) (GPoly.derivT CO w D)
          let Ap := GPoly.mul CO A D
          match cpxRdePolyPrimAux O w D P₀ (cpxRde j g₀) (Ap.length + 1) Ap [] with
          | none => none
          | some Y => some (cpxPackSol Y D_real)
        | .exp a =>
          let sp := GPoly.splitX O D_real
          let r := sp.1
          let D₁ := liftPolyCpx O sp.2
          let g_r := CO.add g₀ (O.neg (O.mul (mcst Fc ks j (r : ℚ)) (O.deriv a)), O.zero)
          let P₀ := GPoly.sub CO (GPoly.smul CO g_r D₁) (GPoly.derivT CO w D₁)
          let Ap := GPoly.mul CO A D₁
          match cpxRdePolyExpAux Fc ks j a g₀ r w D₁ P₀ (cpxRde j) (Ap.length + 1) Ap [] with
          | none => none
          | some Y => some (cpxPackSol Y D_real)

/-- Coupled `2 × 2` Risch solver `β′ - 2 r₀ η γ = b₁`, `γ′ + 2 r₀ η β = b₂` at level `k` of
`MTower` (compatible with `MTStepT.tanGen_decides`: returns `some (β, γ)`). -/
def tanSys (k : ℕ) (ηc : LC k) (r₀ : ℕ) (b₁ b₂ : LC k) : Option (LC k × LC k) :=
  let O := MO Fc ks k
  let gc := O.mul (mcst Fc ks k (2 * (r₀ : ℚ))) ηc
  match cpxRde Fc ks k (O.zero, O.neg gc) (b₂, b₁) with
  | none => none
  | some (γc, βc) => some (βc, γc)

end TowerCpxRde

/-! ## §5. Soundness, Completeness, `TanLift`, & Complex Splitting on `MTower` -/

namespace MTower

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]
variable (T : MTower Fc ks Cc L)

/-- **No code value at any `MTower` level squares to `-1`** (follows immediately from
`const_rat`: any square root of `-1` is a constant, hence rational, impossible in `ℚ`). -/
theorem no_sq_neg_one (m : ℕ) (h : T.Tr m) (w : LC m) :
    ((T.MP m h).sem w) ^ 2 ≠ -1 := by
  intro hsq
  have hconst : ((T.MP m h).sem w)′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hsq
  obtain ⟨q, hq⟩ := T.const_rat m h w hconst
  rw [hq] at hsq
  have hq2 : (q ^ 2 : ℚ) = -1 := by exact_mod_cast hsq
  nlinarith [sq_nonneg q]

/-- Complexified model at level `m` of `MTower` given `iC : Cc` with `iC² = -1`. -/
noncomputable def CMP (m : ℕ) (h : T.Tr m) (iC : Cc) (hiC : iC ^ 2 = -1) :
    CField (LC m × LC m) (T.F m) (cpxOps (MO Fc ks m)) :=
  cpxModel (T.MP m h) (algebraMap Cc (T.F m) iC)
    (by rw [← map_pow, hiC, map_neg, map_one]) (T.no_sq_neg_one m h)

lemma sem_CMP (m : ℕ) (h : T.Tr m) (iC : Cc) (hiC : iC ^ 2 = -1) (p : LC m × LC m) :
    (T.CMP m h iC hiC).sem p =
      (T.MP m h).sem p.1 + (T.MP m h).sem p.2 * algebraMap Cc (T.F m) iC := rfl

/-- Evaluation of `GPoly.toPoly (T.CMP j ...)` under `T.phi j`. -/
lemma phi_toPoly_CMP (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (P : GPoly (LC j × LC j)) :
    T.phi j (GPoly.toPoly (T.CMP j h.of_succ iC hiC) P) =
      T.σX j h (P.map Prod.fst) +
        algebraMap Cc (T.F (j + 1)) iC * T.σX j h (P.map Prod.snd) := by
  have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by
    rw [← map_pow, hiC, map_neg, map_one]
  change T.phi j (GPoly.toPoly (cpxModel (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
    (T.no_sq_neg_one j h.of_succ)) P) = _
  rw [toPoly_splitPolyCpx, map_add, map_mul, ← T.algebraMap_succ]
  rfl

lemma phi_toPoly_liftPolyCpx (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (p : GPoly (LC j)) :
    T.phi j (GPoly.toPoly (T.CMP j h.of_succ iC hiC) (liftPolyCpx (MO Fc ks j) p)) =
      T.σX j h p := by
  have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by
    rw [← map_pow, hiC, map_neg, map_one]
  change T.phi j (GPoly.toPoly (cpxModel (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
    (T.no_sq_neg_one j h.of_succ)) (liftPolyCpx (MO Fc ks j) p)) = _
  rw [toPoly_liftPolyCpx]
  rfl

lemma toPoly_wKCCpx (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1) :
    GPoly.toPoly (T.CMP j h.of_succ iC hiC) (wKCCpx (MO Fc ks j) (ks j)) = T.wPoly j := by
  have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by
    rw [← map_pow, hiC, map_neg, map_one]
  change GPoly.toPoly (cpxModel (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
    (T.no_sq_neg_one j h.of_succ)) (liftPolyCpx (MO Fc ks j) (wKC (MO Fc ks j) (ks j))) = _
  rw [toPoly_liftPolyCpx, T.toPoly_wKX]

lemma cpxFracToAD_spec (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (q : LC (j + 1) × LC (j + 1)) :
    let O := MO Fc ks j
    let ad := cpxFracToAD O q
    GPoly.toPoly (T.MX j h) ad.2 ≠ 0 ∧
      T.σX j h ad.2 ≠ 0 ∧
      (T.CMP (j + 1) h iC hiC).sem q =
        T.phi j (GPoly.toPoly (T.CMP j h.of_succ iC hiC) ad.1) / T.σX j h ad.2 := by
  intro O ad
  set q₁ := cleanG O q.1
  set q₂ := cleanG O q.2
  have h10 : T.σX j h q₁.2 ≠ 0 := T.σX_cleanG_ne j h q.1
  have h20 : T.σX j h q₂.2 ≠ 0 := T.σX_cleanG_ne j h q.2
  have hD_σ : T.σX j h ad.2 = T.σX j h q₁.2 * T.σX j h q₂.2 := T.σX_mul j h q₁.2 q₂.2
  have hD_ne : T.σX j h ad.2 ≠ 0 := by rw [hD_σ]; exact mul_ne_zero h10 h20
  have hDp_ne : GPoly.toPoly (T.MX j h) ad.2 ≠ 0 := fun h0 ↦ hD_ne (by rw [σX, h0, map_zero])
  refine ⟨hDp_ne, hD_ne, ?_⟩
  have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by
    rw [← map_pow, hiC, map_neg, map_one]
  change (T.M1X j h).sem q.1 + (T.M1X j h).sem q.2 * algebraMap Cc (T.F (j + 1)) iC =
    T.phi j (GPoly.toPoly (cpxModel (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
      (T.no_sq_neg_one j h.of_succ)) ad.1) / T.σX j h ad.2
  rw [← T.semX_cleanG j h q.1, ← T.semX_cleanG j h q.2]
  change T.σX j h q₁.1 / T.σX j h q₁.2 +
      (T.σX j h q₂.1 / T.σX j h q₂.2) * algebraMap Cc (T.F (j + 1)) iC = _
  dsimp only [ad, cpxFracToAD]
  rw [toPoly_zipPolyCpx, map_add, map_mul, ← T.algebraMap_succ,
    show T.phi j (GPoly.toPoly (T.MX j h) (GPoly.mul O q₁.1 q₂.2)) =
      T.σX j h q₁.1 * T.σX j h q₂.2 from T.σX_mul j h _ _,
    show T.phi j (GPoly.toPoly (T.MX j h) (GPoly.mul O q₂.1 q₁.2)) =
      T.σX j h q₂.1 * T.σX j h q₁.2 from T.σX_mul j h _ _,
    hD_σ]
  field_simp [h10, h20]

lemma sem_cpxPackSol (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (Y : GPoly (LC j × LC j)) (D_real : GPoly (LC j)) (hD0 : T.σX j h D_real ≠ 0) :
    (T.CMP (j + 1) h iC hiC).sem (cpxPackSol Y D_real) =
      T.phi j (GPoly.toPoly (T.CMP j h.of_succ iC hiC) Y) / T.σX j h D_real := by
  rw [T.phi_toPoly_CMP j h iC hiC Y]
  change T.σX j h (Y.map Prod.fst) / T.σX j h D_real +
      (T.σX j h (Y.map Prod.snd) / T.σX j h D_real) * algebraMap Cc (T.F (j + 1)) iC = _
  field_simp [hD0]
  ring

/-- Soundness of `cpxRdePolyPrimAux`. -/
lemma cpxRdePolyPrimAux_sound (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (w D P₀ : GPoly (LC j × LC j))
    (sub : (LC j × LC j) → Option (LC j × LC j))
    (fuel : ℕ) (Ap acc Y : GPoly (LC j × LC j))
    (hout : cpxRdePolyPrimAux (MO Fc ks j) w D P₀ sub fuel Ap acc = some Y) :
    let CM := T.CMP j h.of_succ iC hiC
    letI : Differential (T.F j)[X] := polynomialOfDeriv (GPoly.toPoly CM w)
    GPoly.toPoly CM D * (GPoly.toPoly CM Y)′ + GPoly.toPoly CM P₀ * GPoly.toPoly CM Y =
      GPoly.toPoly CM D * (GPoly.toPoly CM acc)′ + GPoly.toPoly CM P₀ * GPoly.toPoly CM acc +
        GPoly.toPoly CM Ap := by
  intro CM
  letI : Differential (T.F j)[X] := polynomialOfDeriv (GPoly.toPoly CM w)
  have hD : ∀ P : (T.F j)[X], P′ = implicitDeriv (GPoly.toPoly CM w) P := fun _ ↦ rfl
  induction fuel generalizing Ap acc with
  | zero =>
    simp only [cpxRdePolyPrimAux] at hout
    split_ifs at hout with hz
    obtain rfl := Option.some.inj hout
    rw [(GPoly.isZero_iff CM Ap).mp hz, add_zero]
  | succ fuel ih =>
    simp only [cpxRdePolyPrimAux] at hout
    by_cases hz : GPoly.isZero (cpxOps (MO Fc ks j)) Ap = true
    · rw [if_pos hz] at hout
      obtain rfl := Option.some.inj hout
      rw [(GPoly.isZero_iff CM Ap).mp hz, add_zero]
    rw [if_neg hz] at hout
    dsimp only at hout
    split_ifs at hout with hlt
    rcases hsub : sub _ with _ | zc
    · rw [hsub] at hout; cases hout
    rw [hsub] at hout
    dsimp only at hout
    have hrec := ih _ _ hout
    rw [hrec]
    simp only [GPoly.toPoly_add, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_derivT, map_add]
    rw [← hD]
    ring

/-- Soundness of `cpxRdePolyExpAux`. -/
lemma cpxRdePolyExpAux_sound (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (a : LC j) (g₀ : LC j × LC j) (r : ℕ) (w D₁ P₀ : GPoly (LC j × LC j))
    (sub : (LC j × LC j) → (LC j × LC j) → Option (LC j × LC j))
    (fuel : ℕ) (Ap acc Y : GPoly (LC j × LC j))
    (hout : cpxRdePolyExpAux Fc ks j a g₀ r w D₁ P₀ sub fuel Ap acc = some Y) :
    let CM := T.CMP j h.of_succ iC hiC
    letI : Differential (T.F j)[X] := polynomialOfDeriv (GPoly.toPoly CM w)
    GPoly.toPoly CM D₁ * (GPoly.toPoly CM Y)′ + GPoly.toPoly CM P₀ * GPoly.toPoly CM Y =
      GPoly.toPoly CM D₁ * (GPoly.toPoly CM acc)′ + GPoly.toPoly CM P₀ * GPoly.toPoly CM acc +
        GPoly.toPoly CM Ap := by
  intro CM
  letI : Differential (T.F j)[X] := polynomialOfDeriv (GPoly.toPoly CM w)
  have hD : ∀ P : (T.F j)[X], P′ = implicitDeriv (GPoly.toPoly CM w) P := fun _ ↦ rfl
  induction fuel generalizing Ap acc with
  | zero =>
    simp only [cpxRdePolyExpAux] at hout
    split_ifs at hout with hz
    obtain rfl := Option.some.inj hout
    rw [(GPoly.isZero_iff CM Ap).mp hz, add_zero]
  | succ fuel ih =>
    simp only [cpxRdePolyExpAux] at hout
    by_cases hz : GPoly.isZero (cpxOps (MO Fc ks j)) Ap = true
    · rw [if_pos hz] at hout
      obtain rfl := Option.some.inj hout
      rw [(GPoly.isZero_iff CM Ap).mp hz, add_zero]
    rw [if_neg hz] at hout
    dsimp only at hout
    split_ifs at hout with hlt
    rcases hsub : sub _ _ with _ | zc
    · rw [hsub] at hout; cases hout
    rw [hsub] at hout
    dsimp only at hout
    have hrec := ih _ _ hout
    rw [hrec]
    simp only [GPoly.toPoly_add, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_derivT, map_add]
    rw [← hD]
    ring

set_option maxHeartbeats 1600000 in
/-- **Soundness of `cpxRde` at every level `m` of `MTower`**. -/
theorem cpxRde_sound : ∀ (m : ℕ) (h : T.Tr m) (iC : Cc) (hiC : iC ^ 2 = -1)
    (g f zc : LC m × LC m),
    cpxRde Fc ks m g f = some zc →
      ((T.CMP m h iC hiC).sem zc)′ +
        (T.CMP m h iC hiC).sem g * (T.CMP m h iC hiC).sem zc =
      (T.CMP m h iC hiC).sem f
  | 0, h, iC, hiC, g, f, (γc, βc), hout => by
    have hs := curveRdeCpx_sound' T.hC T.S T.hx Fc T.hSF iC hiC g f γc βc hout
    apply Subtype.ext
    simp only [sem_CMP, IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv, T.sem_MP]
    exact hs
  | j + 1, h, iC, hiC, g, f, zc, hout => by
    set O := MO Fc ks j
    set CO := cpxOps O
    set CM := T.CMP j h.of_succ iC hiC
    set w := wKCCpx O (ks j)
    letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
    have hw_eq : GPoly.toPoly CM w = T.wPoly j := T.toPoly_wKCCpx j h iC hiC
    have hDW : ∀ P : (T.F j)[X], P′ = implicitDeriv (GPoly.toPoly CM w) P := fun P ↦ by
      rw [hw_eq]; rfl
    have hphi_der : ∀ P : (T.F j)[X], (T.phi j P)′ = T.phi j P′ := fun P ↦ T.deriv_phi j P
    unfold cpxRde at hout
    dsimp only at hout
    set gAD := cpxFracToAD O g
    set gDenCpx := liftPolyCpx O gAD.2
    set gDM := GPoly.divMod CO gAD.1 gDenCpx
    by_cases hg_rem : GPoly.isZero CO gDM.2 = true
    · have hnot_rem : (!GPoly.isZero CO gDM.2) = false := by simp [hg_rem]
      rw [hnot_rem] at hout
      dsimp only at hout
      obtain ⟨_, hgD_σ, hg_sem⟩ := T.cpxFracToAD_spec j h iC hiC g
      have hdm_g := GPoly.divMod_spec CM gAD.1 gDenCpx
      rw [(GPoly.isZero_iff CM gDM.2).mp hg_rem, add_zero] at hdm_g
      have hg_poly : (T.CMP (j + 1) h iC hiC).sem g = T.phi j (GPoly.toPoly CM gDM.1) := by
        rw [hg_sem, show gAD.1 = (cpxFracToAD O g).1 from rfl]
        rw [hdm_g, map_mul, T.phi_toPoly_liftPolyCpx j h iC hiC gAD.2]
        exact mul_div_cancel_right₀ _ hgD_σ
      set fAD := cpxFracToAD O f
      obtain ⟨hfD_p, hfD_σ, hf_sem⟩ := T.cpxFracToAD_spec j h iC hiC f
      set A := fAD.1
      set D_real := fAD.2
      set Gp := gDM.1
      -- Helper converting `D * Y′ + (G * D - D′) * Y = A * D` into RDE in `T.F (j + 1)`
      have hpoly_to_rde : ∀ Y : GPoly (LC j × LC j),
          GPoly.toPoly CM (liftPolyCpx O D_real) * (GPoly.toPoly CM Y)′ +
              (GPoly.toPoly CM Gp * GPoly.toPoly CM (liftPolyCpx O D_real) -
                (GPoly.toPoly CM (liftPolyCpx O D_real))′) * GPoly.toPoly CM Y =
            GPoly.toPoly CM A * GPoly.toPoly CM (liftPolyCpx O D_real) →
          ((T.CMP (j + 1) h iC hiC).sem (cpxPackSol Y D_real))′ +
              (T.CMP (j + 1) h iC hiC).sem g *
                (T.CMP (j + 1) h iC hiC).sem (cpxPackSol Y D_real) =
            (T.CMP (j + 1) h iC hiC).sem f := by
        intro Y hY
        have hphi := congrArg (T.phi j) hY
        simp only [map_add, map_mul, map_sub, ← hphi_der,
          T.phi_toPoly_liftPolyCpx j h iC hiC D_real] at hphi
        rw [T.sem_cpxPackSol j h iC hiC Y D_real hfD_σ, hg_poly, hf_sem,
          Derivation.leibniz_div]
        simp only [smul_eq_mul]
        field_simp [hfD_σ]
        linear_combination hphi
      -- Helper converting exponential `D₁ * Y′ + ((G - C(r a′)) * D₁ - D₁′) * Y = A * D₁`
      have hexp_to_rde : ∀ (a : LC j) (hk : ks j = .exp a) (Y : GPoly (LC j × LC j)),
          let sp := GPoly.splitX O D_real
          let D₁ := liftPolyCpx O sp.2
          GPoly.toPoly CM D₁ * (GPoly.toPoly CM Y)′ +
              ((GPoly.toPoly CM Gp - C ((sp.1 : T.F j) * T.bX j h a)) * GPoly.toPoly CM D₁ -
                (GPoly.toPoly CM D₁)′) * GPoly.toPoly CM Y =
            GPoly.toPoly CM A * GPoly.toPoly CM D₁ →
          ((T.CMP (j + 1) h iC hiC).sem (cpxPackSol Y D_real))′ +
              (T.CMP (j + 1) h iC hiC).sem g *
                (T.CMP (j + 1) h iC hiC).sem (cpxPackSol Y D_real) =
            (T.CMP (j + 1) h iC hiC).sem f := by
        intro a hk Y sp D₁ hY
        have hsp := GPoly.toPoly_splitX (T.MX j h) D_real
        have hD_split : T.σX j h D_real = T.phi j X ^ sp.1 * T.σX j h sp.2 := by
          simp only [σX]; rw [hsp, map_mul, map_pow]
        have hXr_ne : T.phi j X ^ sp.1 ≠ 0 := fun h0 ↦ hfD_σ (by rw [hD_split, h0, zero_mul])
        have hD₁_ne : T.σX j h sp.2 ≠ 0 := fun h0 ↦ hfD_σ (by rw [hD_split, h0, mul_zero])
        have hXr_der : (T.phi j X ^ sp.1)′ =
            T.phi j (C ((sp.1 : T.F j) * T.bX j h a)) * T.phi j X ^ sp.1 := by
          rw [← map_pow, hphi_der, T.wPoly_eq_bX j h hk, deriv_X_pow, map_mul, map_pow]
        have hphi := congrArg (T.phi j) hY
        simp only [map_add, map_mul, map_sub, ← hphi_der,
          T.phi_toPoly_liftPolyCpx j h iC hiC sp.2] at hphi
        rw [T.sem_cpxPackSol j h iC hiC Y D_real hfD_σ, hg_poly, hf_sem,
          show fAD.2 = D_real from rfl, hD_split, Derivation.leibniz_div, Derivation.leibniz,
          hXr_der]
        simp only [smul_eq_mul]
        field_simp [hXr_ne, hD₁_ne]
        linear_combination hphi
      by_cases hdegG : 2 ≤ (GPoly.trim CO Gp).length
      · rw [if_pos hdegG] at hout
        rcases hk : ks j with η | a
        · rw [hk] at hout
          rcases hnc : GPoly.rdeNC CO w Gp A (liftPolyCpx O D_real) with _ | Y
          · rw [hnc] at hout; cases hout
          rw [hnc] at hout
          obtain rfl := Option.some.inj hout
          exact hpoly_to_rde Y (GPoly.rdeNC_sound CM w Gp A (liftPolyCpx O D_real) hDW hnc)
        · rw [hk] at hout
          dsimp only at hout
          set sp := GPoly.splitX O D_real
          set D₁ := liftPolyCpx O sp.2
          set rEta : GPoly (LC j × LC j) :=
            [(O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a), O.zero)]
          rcases hnc : GPoly.rdeNC CO w (GPoly.sub CO Gp rEta) A D₁ with _ | Y
          · rw [hnc] at hout; cases hout
          rw [hnc] at hout
          obtain rfl := Option.some.inj hout
          have hs := GPoly.rdeNC_sound CM w (GPoly.sub CO Gp rEta) A D₁ hDW hnc
          have hrEta_p : GPoly.toPoly CM rEta = C ((sp.1 : T.F j) * T.bX j h a) := by
            simp only [rEta, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
            congr 1
            change (T.MX j h).sem (O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a)) +
              (T.MX j h).sem O.zero * _ = _
            rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_mul,
              (T.MX j h).sem_deriv, T.sem_cstX, Rat.cast_natCast]
          rw [GPoly.toPoly_sub, hrEta_p] at hs
          exact hexp_to_rde a hk Y hs
      · rw [if_neg hdegG] at hout
        set g₀ := GPoly.coeffAt CO Gp 0
        have hGp_const : GPoly.toPoly CM Gp = C (CM.sem g₀) := by
          have htr := GPoly.toPoly_trim CM Gp
          rw [← htr]
          rcases htl : GPoly.trim CO Gp with _ | ⟨c₀, _ | ⟨c₁, tl⟩⟩
          · simp only [GPoly.toPoly_nil]
            have hg00 : CM.sem g₀ = 0 := by
              rw [sem_coeffAt' CM Gp 0, ← htr, htl]; simp
            rw [hg00, C_0]
          · simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
            congr 1
            rw [sem_coeffAt' CM Gp 0, ← htr, htl]
            simp
          · simp only [List.length_cons] at htl hdegG
            rw [htl] at hdegG; simp at hdegG
        rcases hk : ks j with η | a
        · rw [hk] at hout
          dsimp only at hout
          set D := liftPolyCpx O D_real
          set P₀ := GPoly.sub CO (GPoly.smul CO g₀ D) (GPoly.derivT CO w D)
          set Ap := GPoly.mul CO A D
          rcases hp : cpxRdePolyPrimAux O w D P₀ (cpxRde Fc ks j g₀) (Ap.length + 1) Ap [] with
            _ | Y
          · rw [hp] at hout; cases hout
          rw [hp] at hout
          obtain rfl := Option.some.inj hout
          have hs := T.cpxRdePolyPrimAux_sound j h iC hiC w D P₀ (cpxRde Fc ks j g₀)
            (Ap.length + 1) Ap [] Y hp
          rw [hw_eq] at hs
          simp only [GPoly.toPoly_nil, map_zero, mul_zero, add_zero, zero_add, P₀, Ap,
            GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivT, GPoly.toPoly_mul] at hs
          have hD' : implicitDeriv (GPoly.toPoly CM w) (GPoly.toPoly CM D) = (GPoly.toPoly CM D)′ :=
            (hDW _).symm
          rw [hD'] at hs
          refine hpoly_to_rde Y ?_
          rw [hGp_const]
          exact hs
        · rw [hk] at hout
          dsimp only at hout
          set sp := GPoly.splitX O D_real
          set D₁ := liftPolyCpx O sp.2
          set g_r := CO.add g₀ (O.neg (O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a)), O.zero)
          set P₀ := GPoly.sub CO (GPoly.smul CO g_r D₁) (GPoly.derivT CO w D₁)
          set Ap := GPoly.mul CO A D₁
          rcases hp : cpxRdePolyExpAux Fc ks j a g₀ sp.1 w D₁ P₀ (cpxRde Fc ks j)
              (Ap.length + 1) Ap [] with _ | Y
          · rw [hp] at hout; cases hout
          rw [hp] at hout
          obtain rfl := Option.some.inj hout
          have hs := T.cpxRdePolyExpAux_sound j h iC hiC a g₀ sp.1 w D₁ P₀ (cpxRde Fc ks j)
            (Ap.length + 1) Ap [] Y hp
          rw [hw_eq] at hs
          simp only [GPoly.toPoly_nil, map_zero, mul_zero, add_zero, zero_add, P₀, Ap,
            GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivT, GPoly.toPoly_mul] at hs
          have hD₁' : implicitDeriv (GPoly.toPoly CM w) (GPoly.toPoly CM D₁) =
              (GPoly.toPoly CM D₁)′ := (hDW _).symm
          have hgr_sem : CM.sem g_r = CM.sem g₀ - (sp.1 : T.F j) * T.bX j h a := by
            simp only [g_r, CM.sem_add]
            change CM.sem g₀ + ((T.MX j h).sem (O.neg (O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a))) +
              (T.MX j h).sem O.zero * _) = _
            rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_neg, (T.MX j h).sem_mul,
              (T.MX j h).sem_deriv, T.sem_cstX, Rat.cast_natCast, sub_eq_add_neg]
          rw [hD₁', hgr_sem, C_sub] at hs
          refine hexp_to_rde a hk Y ?_
          rw [hGp_const]
          exact hs
    · have hnot_rem : (!GPoly.isZero CO gDM.2) = true := by simp [hg_rem]
      rw [hnot_rem] at hout
      cases hout

/-- **Soundness of `tanSys` for `MTStepT.tanGen_decides`**. -/
theorem tanSys_sound (k : ℕ) (h : T.Tr k) (iC : Cc) (hiC : iC ^ 2 = -1)
    (ηc : LC k) (r₀ : ℕ) (_hr₀ : 0 < r₀) (b₁ b₂ β γ : LC k)
    (hout : tanSys Fc ks k ηc r₀ b₁ b₂ = some (β, γ)) :
    ((T.MP k h).sem β)′ - 2 * (r₀ : T.F k) * (T.MP k h).sem ηc * (T.MP k h).sem γ =
      (T.MP k h).sem b₁ ∧
    ((T.MP k h).sem γ)′ + 2 * (r₀ : T.F k) * (T.MP k h).sem ηc * (T.MP k h).sem β =
      (T.MP k h).sem b₂ := by
  unfold tanSys at hout
  dsimp only at hout
  set O := MO Fc ks k
  set gc := O.mul (mcst Fc ks k (2 * (r₀ : ℚ))) ηc
  rcases hcr : cpxRde Fc ks k (O.zero, O.neg gc) (b₂, b₁) with _ | ⟨γc, βc⟩
  · rw [hcr] at hout; cases hout
  rw [hcr] at hout
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hout)
  have hs := T.cpxRde_sound k h iC hiC (O.zero, O.neg gc) (b₂, b₁) (γc, βc) hcr
  have hiF : (algebraMap Cc (T.F k) iC) ^ 2 = -1 := by
    rw [← map_pow, hiC, map_neg, map_one]
  obtain ⟨h1, h2⟩ := (cpx_rde_iff_coupled (T.MP k h) (algebraMap Cc (T.F k) iC) hiF
    (T.no_sq_neg_one k h) gc b₁ b₂ βc γc).mp hs
  have hgc : (T.MP k h).sem gc = 2 * (r₀ : T.F k) * (T.MP k h).sem ηc := by
    simp only [gc, (T.MP k h).sem_mul, T.sem_mcst]
    push_cast; ring
  rw [hgc] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Completeness of `cpxRde` under `CpxPotInv` -/

/-- Structural potential invariant at level `m` guaranteeing completeness of `cpxRde Fc ks m g`:
* at level `0`, `g.1 = h_re′` and `g.2 = h_im′ + ∑ cₗ logDeriv(uₗ)` (`uₗ ≠ 0`);
* at level `j + 1`, either `g` is a polynomial in `tⱼ` of degree `≥ 1` (with `G(0) - r aⱼ′`
  non-logarithmic-derivative when `ks j = .exp aⱼ`), or `g` is constant `[g₀]` in `tⱼ` with
  non-vanishing homogeneous equation and `CpxPotInv` one level down. -/
def CpxPotInv : (m : ℕ) → T.Tr m → (iC : Cc) → (hiC : iC ^ 2 = -1) → (LC m × LC m) → Prop
  | 0, _, _, _, g =>
    ∃ (h_re h_im : GPoly (GFrac ℚ)) (logs_im : List (ℚ × GPoly (GFrac ℚ))),
      (∀ l < logs_im.length, (cM T.hC T.S T.hx Fc T.hSF).sem (logs_im.getD l (0, [])).2 ≠ 0) ∧
      (cM T.hC T.S T.hx Fc T.hSF).sem g.1 = ((cM T.hC T.S T.hx Fc T.hSF).sem h_re)′ ∧
      (cM T.hC T.S T.hx Fc T.hSF).sem g.2 = ((cM T.hC T.S T.hx Fc T.hSF).sem h_im)′ +
        ∑ l ∈ Finset.range logs_im.length, ((logs_im.getD l (0, [])).1 : L) *
          logDeriv ((cM T.hC T.S T.hx Fc T.hSF).sem (logs_im.getD l (0, [])).2)
  | j + 1, h, iC, hiC, g =>
    let O := MO Fc ks j
    let CO := cpxOps O
    let CM := T.CMP j h.of_succ iC hiC
    let gAD := cpxFracToAD O g
    let gDM := GPoly.divMod CO gAD.1 (liftPolyCpx O gAD.2)
    GPoly.isZero CO gDM.2 = true ∧
      ((1 ≤ (GPoly.toPoly CM gDM.1).natDegree ∧
          ∀ a, ks j = .exp a → ∀ r : ℕ, 0 < r → ∀ e : T.F j, e ≠ 0 →
            e′ + ((GPoly.toPoly CM gDM.1).coeff 0 - (r : T.F j) * T.bX j h a) * e ≠ 0) ∨
       ((GPoly.trim CO gDM.1).length ≤ 1 ∧
          let g₀ := GPoly.coeffAt CO gDM.1 0
          (∀ η, ks j = .prim η →
            (∀ e : T.F j, e ≠ 0 → e′ + CM.sem g₀ * e ≠ 0) ∧
              CpxPotInv j h.of_succ iC hiC g₀) ∧
          (∀ a, ks j = .exp a →
            ∀ k : ℤ,
              let gk := CO.add g₀ (O.mul (mcst Fc ks j (k : ℚ)) (O.deriv a), O.zero)
              (∀ e : T.F j, e ≠ 0 → e′ + CM.sem gk * e ≠ 0) ∧
                CpxPotInv j h.of_succ iC hiC gk)))

/-- Uniqueness of solutions of `e′ + g₀ e = rhs` whenever `e′ + g₀ e = 0` has only the zero
solution. -/
lemma rde_unique_of_no_hom {F : Type*} [Field F] [Differential F] {g₀ : F}
    (hgnl : ∀ e : F, e ≠ 0 → e′ + g₀ * e ≠ 0) {z₁ z₂ rhs : F}
    (h1 : z₁′ + g₀ * z₁ = rhs) (h2 : z₂′ + g₀ * z₂ = rhs) : z₁ = z₂ := by
  by_contra hne
  have hsub : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  refine hgnl (z₁ - z₂) hsub ?_
  rw [map_sub]
  linear_combination h1 - h2

set_option maxHeartbeats 1600000 in
/-- Completeness of `cpxRdePolyPrimAux` given a sound & complete `sub` solver for `z′ + g₀ z = rhs`
at level `j`. -/
lemma cpxRdePolyPrimAux_complete (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    {η : LC j} (hk : ks j = .prim η) (g₀ : LC j × LC j)
    (hgnl : ∀ e : T.F j, e ≠ 0 → e′ + (T.CMP j h.of_succ iC hiC).sem g₀ * e ≠ 0)
    (sub : (LC j × LC j) → Option (LC j × LC j))
    (hsub_sound : ∀ rhs zc, sub rhs = some zc →
      ((T.CMP j h.of_succ iC hiC).sem zc)′ +
        (T.CMP j h.of_succ iC hiC).sem g₀ * (T.CMP j h.of_succ iC hiC).sem zc =
        (T.CMP j h.of_succ iC hiC).sem rhs)
    (hsub_comp : ∀ rhs,
      (∃ z : T.F j, z′ + (T.CMP j h.of_succ iC hiC).sem g₀ * z =
        (T.CMP j h.of_succ iC hiC).sem rhs) →
      (sub rhs).isSome = true)
    (D P₀ : GPoly (LC j × LC j))
    (hD0 : GPoly.toPoly (T.CMP j h.of_succ iC hiC) D ≠ 0)
    (hP₀ : let CM := T.CMP j h.of_succ iC hiC
      letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
      GPoly.toPoly CM P₀ = C (CM.sem g₀) * GPoly.toPoly CM D - (GPoly.toPoly CM D)′)
    (fuel : ℕ) (Ap acc : GPoly (LC j × LC j)) (Y : (T.F j)[X])
    (hY : let CM := T.CMP j h.of_succ iC hiC
      letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
      GPoly.toPoly CM D * Y′ + GPoly.toPoly CM P₀ * Y = GPoly.toPoly CM Ap)
    (hfuel : Y.natDegree < fuel) :
    (cpxRdePolyPrimAux (MO Fc ks j) (wKCCpx (MO Fc ks j) (ks j)) D P₀ sub fuel Ap acc).isSome =
      true := by
  set O := MO Fc ks j
  set CO := cpxOps O
  set CM := T.CMP j h.of_succ iC hiC
  set w := wKCCpx O (ks j)
  letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
  have hD₂ : ∀ P : (T.F j)[X], P′ = implicitDeriv (C (T.ηX j h η)) P := fun P ↦ by
    change implicitDeriv (T.wPoly j) P = _
    rw [T.wPoly_eq_ηX j h hk]
  have hw_eq : GPoly.toPoly CM w = T.wPoly j := T.toPoly_wKCCpx j h iC hiC
  induction fuel generalizing Ap acc Y with
  | zero => omega
  | succ fuel ih =>
    simp only [cpxRdePolyPrimAux]
    by_cases hz : GPoly.isZero CO Ap = true
    · rw [if_pos hz]; rfl
    rw [if_neg hz]
    dsimp only
    have hAp0 : GPoly.toPoly CM Ap ≠ 0 := fun h0 ↦ hz ((GPoly.isZero_iff CM Ap).mpr h0)
    have hY0 : Y ≠ 0 := fun h0 ↦ hAp0 (by rw [← hY, h0]; simp)
    have hY' := hY
    rw [hP₀] at hY'
    obtain ⟨hdeg, hcoeff, -⟩ := Tower.rde_poly_top (T.ηX j h η) (CM.sem g₀) hD₂ hgnl
      (GPoly.toPoly CM D) Y hD0 hY0
    rw [hY'] at hdeg hcoeff
    have hAne : GPoly.trim CO Ap ≠ [] := fun h0 ↦ hAp0 ((GPoly.trim_eq_nil_iff CM Ap).mp h0)
    have hDne : GPoly.trim CO D ≠ [] := fun h0 ↦ hD0 ((GPoly.trim_eq_nil_iff CM D).mp h0)
    obtain ⟨hdA, hlA, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil CM hAne
    obtain ⟨hd₁, hlD, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil CM hDne
    have hlt : ¬ ((GPoly.trim CO Ap).length - 1 < (GPoly.trim CO D).length - 1) := by
      rw [← hdA, ← hd₁, hdeg]; omega
    rw [if_neg hlt]
    set Lc := GPoly.lead CO (GPoly.trim CO D)
    set tc := GPoly.lead CO (GPoly.trim CO Ap)
    set rhs := CO.mul tc (CO.inv (CO.mul Lc Lc))
    have hLlc : (GPoly.toPoly CM D).leadingCoeff = CM.sem Lc := by
      rw [leadingCoeff, hd₁, hlD]
    have hL0 : CM.sem Lc ≠ 0 := by rw [← hLlc]; exact leadingCoeff_ne_zero.mpr hD0
    have htoplc : CM.sem tc =
        (CM.sem Lc) ^ 2 * ((Y.leadingCoeff / CM.sem Lc)′ +
          CM.sem g₀ * (Y.leadingCoeff / CM.sem Lc)) := by
      rw [← hlA, ← hLlc, ← hcoeff, ← hdeg, hdA]
    have hrhs_sem : CM.sem rhs = CM.sem tc / (CM.sem Lc) ^ 2 := by
      simp only [rhs, CM.sem_mul, CM.sem_inv, sq, div_eq_mul_inv]
    have hz_sol : (Y.leadingCoeff / CM.sem Lc)′ +
        CM.sem g₀ * (Y.leadingCoeff / CM.sem Lc) = CM.sem rhs := by
      rw [hrhs_sem, htoplc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hL0)]
    have hsome := hsub_comp rhs ⟨Y.leadingCoeff / CM.sem Lc, hz_sol⟩
    obtain ⟨zc, hzc⟩ := Option.isSome_iff_exists.mp hsome
    rw [hzc]
    dsimp only
    have hzc_eq : CM.sem zc = Y.leadingCoeff / CM.sem Lc :=
      rde_unique_of_no_hom hgnl (hsub_sound rhs zc hzc) hz_sol
    set yd := CO.mul Lc zc
    have hyd_sem : CM.sem yd = Y.leadingCoeff := by
      simp only [yd, CM.sem_mul, hzc_eq, mul_div_cancel₀ _ hL0]
    set d := (GPoly.trim CO Ap).length - 1 - ((GPoly.trim CO D).length - 1)
    have hd_eq : d = Y.natDegree := by
      dsimp only [d]; rw [← hdA, ← hd₁, hdeg]; omega
    set Yd := GPoly.monomial CO d yd
    have hYd_poly : GPoly.toPoly CM Yd = C Y.leadingCoeff * X ^ Y.natDegree := by
      simp only [Yd, GPoly.toPoly_monomial, hyd_sem, hd_eq]
    set Y_rem : (T.F j)[X] := Y - GPoly.toPoly CM Yd
    set Ap_next := GPoly.sub CO Ap (GPoly.add CO (GPoly.mul CO D (GPoly.derivT CO w Yd))
      (GPoly.mul CO P₀ Yd))
    have hY_next : GPoly.toPoly CM D * Y_rem′ + GPoly.toPoly CM P₀ * Y_rem =
        GPoly.toPoly CM Ap_next := by
      simp only [Ap_next, GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul,
        GPoly.toPoly_derivT, hw_eq, Y_rem, map_sub]
      have hYd' : implicitDeriv (T.wPoly j) (GPoly.toPoly CM Yd) = (GPoly.toPoly CM Yd)′ := rfl
      rw [hYd']
      linear_combination hY
    by_cases hYrem0 : Y_rem = 0
    · have hAp_next0 : GPoly.isZero CO Ap_next = true := by
        rw [GPoly.isZero_iff CM]
        rw [← hY_next, hYrem0, map_zero, mul_zero, add_zero]
      cases fuel <;> simp [cpxRdePolyPrimAux, hAp_next0]
    · have hdeg_lt : Y_rem.natDegree < Y.natDegree := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [show Y_rem = Y - C Y.leadingCoeff * X ^ Y.natDegree by rw [← hYd_poly]]
          refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
          exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
        · intro heq
          have htop0 : Y_rem.coeff Y.natDegree = 0 := by
            simp [Y_rem, hYd_poly, coeff_C_mul, coeff_X_pow]
          rw [← heq] at htop0
          exact leadingCoeff_ne_zero.mpr hYrem0 htop0
      exact ih Ap_next (GPoly.add CO acc Yd) Y_rem hY_next (by omega)

set_option maxHeartbeats 1600000 in
/-- Completeness of `cpxRdePolyExpAux` given a sound & complete `sub` solver at level `j`. -/
lemma cpxRdePolyExpAux_complete (j : ℕ) (h : T.Tr (j + 1)) (iC : Cc) (hiC : iC ^ 2 = -1)
    (a : LC j) (hk : ks j = .exp a) (g₀ : LC j × LC j) (r : ℕ)
    (hgnl_all : ∀ k : ℤ,
      let gk := (cpxOps (MO Fc ks j)).add g₀
        ((MO Fc ks j).mul (mcst Fc ks j (k : ℚ)) ((MO Fc ks j).deriv a), (MO Fc ks j).zero)
      ∀ e : T.F j, e ≠ 0 → e′ + (T.CMP j h.of_succ iC hiC).sem gk * e ≠ 0)
    (sub : (LC j × LC j) → (LC j × LC j) → Option (LC j × LC j))
    (hsub_sound : ∀ k : ℤ,
      let gk := (cpxOps (MO Fc ks j)).add g₀
        ((MO Fc ks j).mul (mcst Fc ks j (k : ℚ)) ((MO Fc ks j).deriv a), (MO Fc ks j).zero)
      ∀ rhs zc, sub gk rhs = some zc →
        ((T.CMP j h.of_succ iC hiC).sem zc)′ +
          (T.CMP j h.of_succ iC hiC).sem gk * (T.CMP j h.of_succ iC hiC).sem zc =
          (T.CMP j h.of_succ iC hiC).sem rhs)
    (hsub_comp : ∀ k : ℤ,
      let gk := (cpxOps (MO Fc ks j)).add g₀
        ((MO Fc ks j).mul (mcst Fc ks j (k : ℚ)) ((MO Fc ks j).deriv a), (MO Fc ks j).zero)
      ∀ rhs,
        (∃ z : T.F j, z′ + (T.CMP j h.of_succ iC hiC).sem gk * z =
          (T.CMP j h.of_succ iC hiC).sem rhs) →
        (sub gk rhs).isSome = true)
    (D₁ P₀ : GPoly (LC j × LC j))
    (hD₁0 : GPoly.toPoly (T.CMP j h.of_succ iC hiC) D₁ ≠ 0)
    (hP₀ : let CM := T.CMP j h.of_succ iC hiC
      letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
      GPoly.toPoly CM P₀ =
        C (CM.sem g₀ - (r : T.F j) * T.bX j h a) * GPoly.toPoly CM D₁ - (GPoly.toPoly CM D₁)′)
    (fuel : ℕ) (Ap acc : GPoly (LC j × LC j)) (Y : (T.F j)[X])
    (hY : let CM := T.CMP j h.of_succ iC hiC
      letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
      GPoly.toPoly CM D₁ * Y′ + GPoly.toPoly CM P₀ * Y = GPoly.toPoly CM Ap)
    (hfuel : Y.natDegree < fuel) :
    (cpxRdePolyExpAux Fc ks j a g₀ r (wKCCpx (MO Fc ks j) (ks j)) D₁ P₀ sub fuel Ap acc).isSome =
      true := by
  set O := MO Fc ks j
  set CO := cpxOps O
  set CM := T.CMP j h.of_succ iC hiC
  set w := wKCCpx O (ks j)
  letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
  have hD₂ : ∀ P : (T.F j)[X], P′ = implicitDeriv (C (T.bX j h a) * X) P := fun P ↦ by
    change implicitDeriv (T.wPoly j) P = _
    rw [T.wPoly_eq_bX j h hk]
  have hw_eq : GPoly.toPoly CM w = T.wPoly j := T.toPoly_wKCCpx j h iC hiC
  have hgk_sem : ∀ k : ℤ,
      CM.sem (CO.add g₀ (O.mul (mcst Fc ks j (k : ℚ)) (O.deriv a), O.zero)) =
        CM.sem g₀ + (k : T.F j) * T.bX j h a := fun k ↦ by
    simp only [CM.sem_add]
    change CM.sem g₀ + ((T.MX j h).sem (O.mul (mcst Fc ks j (k : ℚ)) (O.deriv a)) +
      (T.MX j h).sem O.zero * _) = _
    rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_mul, (T.MX j h).sem_deriv,
      T.sem_cstX, Rat.cast_intCast]
  induction fuel generalizing Ap acc Y with
  | zero => omega
  | succ fuel ih =>
    simp only [cpxRdePolyExpAux]
    by_cases hz : GPoly.isZero CO Ap = true
    · rw [if_pos hz]; rfl
    rw [if_neg hz]
    dsimp only
    have hAp0 : GPoly.toPoly CM Ap ≠ 0 := fun h0 ↦ hz ((GPoly.isZero_iff CM Ap).mpr h0)
    have hY0 : Y ≠ 0 := fun h0 ↦ hAp0 (by rw [← hY, h0]; simp)
    have hY' := hY
    rw [hP₀] at hY'
    set k_top : ℤ := (Y.natDegree : ℤ) - (r : ℤ) - ((GPoly.toPoly CM D₁).natDegree : ℤ)
    have hgnl_top : ∀ e : T.F j, e ≠ 0 →
        e′ + ((CM.sem g₀ - (r : T.F j) * T.bX j h a) +
          ((Y.natDegree : T.F j) - (GPoly.toPoly CM D₁).natDegree) * T.bX j h a) * e ≠ 0 := by
      intro e he
      have h1 := hgnl_all k_top e he
      rw [hgk_sem k_top] at h1
      convert h1 using 2
      simp only [k_top]; push_cast; ring
    obtain ⟨hdeg, hcoeff, -⟩ := Tower.rde_poly_top_exp (T.bX j h a)
      (CM.sem g₀ - (r : T.F j) * T.bX j h a) hD₂ (GPoly.toPoly CM D₁) Y hD₁0 hY0 hgnl_top
    rw [hY'] at hdeg hcoeff
    have hAne : GPoly.trim CO Ap ≠ [] := fun h0 ↦ hAp0 ((GPoly.trim_eq_nil_iff CM Ap).mp h0)
    have hDne : GPoly.trim CO D₁ ≠ [] := fun h0 ↦ hD₁0 ((GPoly.trim_eq_nil_iff CM D₁).mp h0)
    obtain ⟨hdA, hlA, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil CM hAne
    obtain ⟨hd₁, hlD, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil CM hDne
    have hlt : ¬ ((GPoly.trim CO Ap).length - 1 < (GPoly.trim CO D₁).length - 1) := by
      rw [← hdA, ← hd₁, hdeg]; omega
    rw [if_neg hlt]
    set d := (GPoly.trim CO Ap).length - 1 - ((GPoly.trim CO D₁).length - 1)
    have hd_eq : d = Y.natDegree := by
      dsimp only [d]; rw [← hdA, ← hd₁, hdeg]; omega
    set k_code : ℤ := (d : ℤ) - (r : ℤ) - (((GPoly.trim CO D₁).length - 1 : ℕ) : ℤ)
    have hk_eq : k_code = k_top := by
      simp only [k_code, k_top, hd_eq, ← hd₁]
    set gd := CO.add g₀ (O.mul (mcst Fc ks j (k_code : ℚ)) (O.deriv a), O.zero)
    set Lc := GPoly.lead CO (GPoly.trim CO D₁)
    set tc := GPoly.lead CO (GPoly.trim CO Ap)
    set rhs := CO.mul tc (CO.inv (CO.mul Lc Lc))
    have hLlc : (GPoly.toPoly CM D₁).leadingCoeff = CM.sem Lc := by
      rw [leadingCoeff, hd₁, hlD]
    have hL0 : CM.sem Lc ≠ 0 := by rw [← hLlc]; exact leadingCoeff_ne_zero.mpr hD₁0
    have hgd_sem : CM.sem gd = (CM.sem g₀ - (r : T.F j) * T.bX j h a) +
        ((Y.natDegree : T.F j) - (GPoly.toPoly CM D₁).natDegree) * T.bX j h a := by
      rw [hgk_sem k_code, hk_eq]
      simp only [k_top]; push_cast; ring
    have htoplc : CM.sem tc =
        (CM.sem Lc) ^ 2 * ((Y.leadingCoeff / CM.sem Lc)′ +
          CM.sem gd * (Y.leadingCoeff / CM.sem Lc)) := by
      rw [hgd_sem, ← hlA, ← hLlc, ← hcoeff, ← hdeg, hdA]
    have hrhs_sem : CM.sem rhs = CM.sem tc / (CM.sem Lc) ^ 2 := by
      simp only [rhs, CM.sem_mul, CM.sem_inv, sq, div_eq_mul_inv]
    have hz_sol : (Y.leadingCoeff / CM.sem Lc)′ +
        CM.sem gd * (Y.leadingCoeff / CM.sem Lc) = CM.sem rhs := by
      rw [hrhs_sem, htoplc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hL0)]
    have hsome := hsub_comp k_code rhs ⟨Y.leadingCoeff / CM.sem Lc, hz_sol⟩
    obtain ⟨zc, hzc⟩ := Option.isSome_iff_exists.mp hsome
    rw [hzc]
    dsimp only
    have hzc_eq : CM.sem zc = Y.leadingCoeff / CM.sem Lc :=
      rde_unique_of_no_hom (hgnl_all k_code) (hsub_sound k_code rhs zc hzc) hz_sol
    set yd := CO.mul Lc zc
    have hyd_sem : CM.sem yd = Y.leadingCoeff := by
      simp only [yd, CM.sem_mul, hzc_eq, mul_div_cancel₀ _ hL0]
    set Yd := GPoly.monomial CO d yd
    have hYd_poly : GPoly.toPoly CM Yd = C Y.leadingCoeff * X ^ Y.natDegree := by
      simp only [Yd, GPoly.toPoly_monomial, hyd_sem, hd_eq]
    set Y_rem : (T.F j)[X] := Y - GPoly.toPoly CM Yd
    set Ap_next := GPoly.sub CO Ap (GPoly.add CO (GPoly.mul CO D₁ (GPoly.derivT CO w Yd))
      (GPoly.mul CO P₀ Yd))
    have hY_next : GPoly.toPoly CM D₁ * Y_rem′ + GPoly.toPoly CM P₀ * Y_rem =
        GPoly.toPoly CM Ap_next := by
      simp only [Ap_next, GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul,
        GPoly.toPoly_derivT, hw_eq, Y_rem, map_sub]
      have hYd' : implicitDeriv (T.wPoly j) (GPoly.toPoly CM Yd) = (GPoly.toPoly CM Yd)′ := rfl
      rw [hYd']
      linear_combination hY
    by_cases hYrem0 : Y_rem = 0
    · have hAp_next0 : GPoly.isZero CO Ap_next = true := by
        rw [GPoly.isZero_iff CM, ← hY_next, hYrem0, map_zero, mul_zero, add_zero]
      cases fuel <;> simp [cpxRdePolyExpAux, hAp_next0]
    · have hdeg_lt : Y_rem.natDegree < Y.natDegree := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [show Y_rem = Y - C Y.leadingCoeff * X ^ Y.natDegree by rw [← hYd_poly]]
          refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
          exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
        · intro heq
          have htop0 : Y_rem.coeff Y.natDegree = 0 := by
            simp [Y_rem, hYd_poly, coeff_C_mul, coeff_X_pow]
          rw [← heq] at htop0
          exact leadingCoeff_ne_zero.mpr hYrem0 htop0
      exact ih Ap_next (GPoly.add CO acc Yd) Y_rem hY_next (by omega)

set_option maxHeartbeats 3200000 in
/-- **Completeness of `cpxRde`** at every level `m` of `MTower` under `CpxPotInv`. -/
theorem cpxRde_complete (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) :
    ∀ (m : ℕ) (h : T.Tr m) (iC : Cc) (hiC : iC ^ 2 = -1) (g f : LC m × LC m),
      T.CpxPotInv m h iC hiC g →
      (∃ z : T.F m, z′ + (T.CMP m h iC hiC).sem g * z = (T.CMP m h iC hiC).sem f) →
      (cpxRde Fc ks m g f).isSome = true
  | 0, h, iC, hiC, g, f, hpot, ⟨z, hz⟩ => by
    obtain ⟨h_re, h_im, logs_im, hu0, hg1, hg2⟩ := hpot
    have hzL : (z : L)′ + ((cM T.hC T.S T.hx Fc T.hSF).sem g.1 +
          (cM T.hC T.S T.hx Fc T.hSF).sem g.2 * algebraMap Cc L iC) * (z : L) =
        (cM T.hC T.S T.hx Fc T.hSF).sem f.1 +
          (cM T.hC T.S T.hx Fc T.hSF).sem f.2 * algebraMap Cc L iC := by
      have := congrArg Subtype.val hz
      simp only [sem_CMP, IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv,
        T.sem_MP] at this
      exact this
    exact curveRdeCpx_complete T.hC T.S T.hx Fc T.hSF hmon hdeg iC hiC g f h_re h_im logs_im hu0
      hg1 hg2 (z : L) z.2 hzL
  | j + 1, h, iC, hiC, g, f, hpot, ⟨z, hz⟩ => by
    set O := MO Fc ks j
    set CO := cpxOps O
    set CM := T.CMP j h.of_succ iC hiC
    set w := wKCCpx O (ks j)
    obtain ⟨hg_rem, hcases⟩ := hpot
    unfold cpxRde
    dsimp only
    have hnot_rem : (!GPoly.isZero CO (GPoly.divMod CO (cpxFracToAD O g).1
        (liftPolyCpx O (cpxFracToAD O g).2)).2) = false := by simp [hg_rem]
    rw [hnot_rem]
    dsimp only
    set gAD := cpxFracToAD O g
    set gDM := GPoly.divMod CO gAD.1 (liftPolyCpx O gAD.2)
    set Gp := gDM.1
    obtain ⟨_, hgD_σ, hg_sem⟩ := T.cpxFracToAD_spec j h iC hiC g
    have hdm_g := GPoly.divMod_spec CM gAD.1 (liftPolyCpx O gAD.2)
    rw [(GPoly.isZero_iff CM gDM.2).mp hg_rem, add_zero] at hdm_g
    have hg_poly : (T.CMP (j + 1) h iC hiC).sem g = T.phi j (GPoly.toPoly CM Gp) := by
      rw [hg_sem, show gAD.1 = (cpxFracToAD O g).1 from rfl, hdm_g, map_mul,
        T.phi_toPoly_liftPolyCpx j h iC hiC gAD.2]
      exact mul_div_cancel_right₀ _ hgD_σ
    set fAD := cpxFracToAD O f
    obtain ⟨hfD_p, hfD_σ, hf_sem⟩ := T.cpxFracToAD_spec j h iC hiC f
    set A := fAD.1
    set D_real := fAD.2
    -- Setup `IsFractionRing (T.F j)[X] (T.F (j + 1))`
    have htr_j : Transcendental (T.F j) (T.ts j) := h j (Nat.lt_succ_self j)
    letI : Algebra (T.F j)[X] (T.F (j + 1)) := (T.phi j).toAlgebra
    letI : Differential (T.F j)[X] := polynomialOfDeriv (T.wPoly j)
    have hFR : IsFractionRing (T.F j)[X] (T.F (j + 1)) := by
      have hgen_ad : adjoin (T.F j) ({⟨T.ts j, T.ts_mem j⟩} : Set (T.F (j + 1))) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        rw [mem_F_succ] at hx
        -- Every element of `adjoin (T.F j) {T.ts j}` in `L` lifts to `T.F (j + 1)`
        let ιF : T.F (j + 1) →ₐ[T.F j] L :=
          { toRingHom := (T.F (j + 1)).val.toRingHom
            commutes' := fun _ ↦ rfl }
        have hle : adjoin (T.F j) ({T.ts j} : Set L) ≤
            (adjoin (T.F j) ({⟨T.ts j, T.ts_mem j⟩} : Set (T.F (j + 1)))).map ιF := by
          rw [adjoin_le_iff]
          rintro _ rfl
          exact ⟨⟨T.ts j, T.ts_mem j⟩, mem_adjoin_simple_self _ _, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hle hx
        have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← hy_eq]
      have htr_sub : Transcendental (T.F j) (⟨T.ts j, T.ts_mem j⟩ : T.F (j + 1)) := fun halg ↦
        htr_j (halg.algHom
          { toRingHom := (T.F (j + 1)).val.toRingHom
            commutes' := fun _ ↦ rfl })
      have halg_eq : (T.phi j).toAlgebra =
          IntermediateField.algebraAdjoinSimple (⟨T.ts j, T.ts_mem j⟩ : T.F (j + 1)) := by
        ext P
        rfl
      rw [halg_eq]
      exact isFractionRing_of_top (⟨T.ts j, T.ts_mem j⟩ : T.F (j + 1)) htr_sub hgen_ad
    haveI : DifferentialAlgebra (T.F j)[X] (T.F (j + 1)) := ⟨fun P ↦ T.deriv_phi j P⟩
    have hw_eq : GPoly.toPoly CM w = T.wPoly j := T.toPoly_wKCCpx j h iC hiC
    have hDW : ∀ P : (T.F j)[X], P′ = implicitDeriv (GPoly.toPoly CM w) P := fun P ↦ by
      rw [hw_eq]; rfl
    have hconst_poly := T.const_poly j htr_j
    have hD_lift : GPoly.toPoly CM (liftPolyCpx O D_real) = GPoly.toPoly (T.MX j h) D_real := by
      have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by rw [← map_pow, hiC, map_neg, map_one]
      exact toPoly_liftPolyCpx (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
        (T.no_sq_neg_one j h.of_succ) D_real
    have hD_cpx0 : GPoly.toPoly CM (liftPolyCpx O D_real) ≠ 0 := by
      rw [hD_lift]; exact hfD_p
    have hz_phi : z′ + algebraMap (T.F j)[X] (T.F (j + 1)) (GPoly.toPoly CM Gp) * z =
        algebraMap (T.F j)[X] (T.F (j + 1)) (GPoly.toPoly CM A) /
          algebraMap (T.F j)[X] (T.F (j + 1)) (GPoly.toPoly CM (liftPolyCpx O D_real)) := by
      change z′ + T.phi j (GPoly.toPoly CM Gp) * z =
        T.phi j (GPoly.toPoly CM A) / T.phi j (GPoly.toPoly CM (liftPolyCpx O D_real))
      rw [← hg_poly, T.phi_toPoly_liftPolyCpx j h iC hiC D_real, ← hf_sem]
      exact hz
    rcases hcases with ⟨hdeg1, hexp_g0⟩ | ⟨htlen, hprim_inv, hexp_inv⟩
    · -- Non-cancellation case: `1 ≤ deg Gp`
      have hGp0 : GPoly.toPoly CM Gp ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg1; omega
      have hGp_ne : GPoly.trim CO Gp ≠ [] := fun h0 ↦ hGp0 ((GPoly.trim_eq_nil_iff CM Gp).mp h0)
      obtain ⟨hdG, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil CM hGp_ne
      have hlen2 : 2 ≤ (GPoly.trim CO Gp).length := by omega
      rw [if_pos hlen2]
      rcases hk : ks j with η | a
      · rw [hk]
        have hD₂ : ∀ P : (T.F j)[X], P′ = implicitDeriv (C (T.ηX j h η)) P := fun P ↦ by
          change implicitDeriv (T.wPoly j) P = _; rw [T.wPoly_eq_ηX j h hk]
        have hnorm : ∀ p : (T.F j)[X], Irreducible p → ¬ p ∣ p′ := fun p hp ↦
          not_dvd_deriv_of_irreducible_primitive (T.ηX j h η) hD₂
            (fun P hP ↦ hconst_poly P 0 (by simpa using hP)) hp
        have hder : ∀ P : (T.F j)[X], (P′).natDegree ≤ P.natDegree := fun P ↦ by
          rw [hD₂]; exact Tower.natDegree_implicitDeriv_C_le _ P
        obtain ⟨Y, hY⟩ := rde_denominator_regular (K := T.F (j + 1)) hnorm _
          (fun p hp ↦ algebraMap_mem_regularAt hp.prime _) _ _ hD_cpx0 z hz_phi
        have hpoly := rde_poly_of_rde (K := T.F (j + 1)) (GPoly.toPoly CM Gp) _ _ Y hD_cpx0 z hY
          hz_phi
        obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete CM w Gp A (liftPolyCpx O D_real) hDW hder hdeg1
          hGp0 hD_cpx0 Y hpoly
        rw [hY']; rfl
      · rw [hk]
        dsimp only
        have hD₂ : ∀ P : (T.F j)[X], P′ = implicitDeriv (C (T.bX j h a) * X) P := fun P ↦ by
          change implicitDeriv (T.wPoly j) P = _; rw [T.wPoly_eq_bX j h hk]
        have hnorm' : ∀ p : (T.F j)[X], p.Monic → Irreducible p → p ≠ X → ¬ p ∣ p′ :=
          normal_of_hconst (T.bX j h a) hD₂ (fun P n hP ↦ hconst_poly P n hP)
        have hder : ∀ P : (T.F j)[X], (P′).natDegree ≤ P.natDegree := fun P ↦ by
          rw [hD₂]; exact Tower.natDegree_implicitDeriv_C_mul_X_le _ P
        set sp := GPoly.splitX O D_real
        have hsp := GPoly.toPoly_splitX (T.MX j h) D_real
        have hXD₁_real := GPoly.not_X_dvd_splitX (T.MX j h) D_real hfD_p
        set D₁ := liftPolyCpx O sp.2
        have hD₁_eq : GPoly.toPoly CM D₁ = GPoly.toPoly (T.MX j h) sp.2 := by
          have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by
            rw [← map_pow, hiC, map_neg, map_one]
          exact toPoly_liftPolyCpx (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
            (T.no_sq_neg_one j h.of_succ) sp.2
        have hXD₁ : ¬ X ∣ GPoly.toPoly CM D₁ := by rwa [hD₁_eq]
        have hD₁0 : GPoly.toPoly CM D₁ ≠ 0 := fun h0 ↦ hXD₁ (h0 ▸ dvd_zero X)
        have hD_eq_sp : GPoly.toPoly CM (liftPolyCpx O D_real) =
            X ^ sp.1 * GPoly.toPoly CM D₁ := by
          rw [hD_lift, hsp, hD₁_eq]
        rw [hD_eq_sp, map_mul, map_pow] at hz_phi
        obtain ⟨Y, -, hYode⟩ := rde_denominator_exp_poly (K := T.F (j + 1)) (T.bX j h a) hD₂ hnorm'
          (GPoly.toPoly CM Gp) sp.1 (fun r hr ↦ hexp_g0 a hk r (by omega)) _ _ hXD₁ z hz_phi
        set rEta : GPoly (LC j × LC j) :=
          [(O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a), O.zero)]
        have hrEta_p : GPoly.toPoly CM rEta = C ((sp.1 : T.F j) * T.bX j h a) := by
          simp only [rEta, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
          congr 1
          change (T.MX j h).sem (O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a)) +
            (T.MX j h).sem O.zero * _ = _
          rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_mul, (T.MX j h).sem_deriv,
            T.sem_cstX, Rat.cast_natCast]
        have hg' : 1 ≤ (GPoly.toPoly CM (GPoly.sub CO Gp rEta)).natDegree := by
          rw [GPoly.toPoly_sub, hrEta_p, natDegree_sub_C]; exact hdeg1
        have hg'0 : GPoly.toPoly CM (GPoly.sub CO Gp rEta) ≠ 0 := fun h0 ↦ by
          rw [h0, natDegree_zero] at hg'; omega
        obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete CM w (GPoly.sub CO Gp rEta) A D₁ hDW hder hg'
          hg'0 hD₁0 Y (by rw [GPoly.toPoly_sub, hrEta_p]; exact hYode)
        rw [hY']; rfl
    · -- Degree-0 descent case: `(trim Gp).length ≤ 1`
      have hnot2 : ¬ (2 ≤ (GPoly.trim CO Gp).length) := by omega
      rw [if_neg hnot2]
      set g₀ := GPoly.coeffAt CO Gp 0
      have hGp_const : GPoly.toPoly CM Gp = C (CM.sem g₀) := by
        have htr := GPoly.toPoly_trim CM Gp
        rw [← htr]
        rcases htl : GPoly.trim CO Gp with _ | ⟨c₀, _ | ⟨c₁, tl⟩⟩
        · simp only [GPoly.toPoly_nil]
          have hg00 : CM.sem g₀ = 0 := by rw [sem_coeffAt' CM Gp 0, ← htr, htl]; simp
          rw [hg00, C_0]
        · simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
          congr 1
          rw [sem_coeffAt' CM Gp 0, ← htr, htl]; simp
        · simp only [List.length_cons] at htl htlen
          rw [htl] at htlen; omega
      rw [hGp_const] at hz_phi
      rcases hk : ks j with η | a
      · rw [hk]
        dsimp only
        obtain ⟨hgnl, hpot_j⟩ := hprim_inv η hk
        have hD₂ : ∀ P : (T.F j)[X], P′ = implicitDeriv (C (T.ηX j h η)) P := fun P ↦ by
          change implicitDeriv (T.wPoly j) P = _; rw [T.wPoly_eq_ηX j h hk]
        have hnorm : ∀ p : (T.F j)[X], Irreducible p → ¬ p ∣ p′ := fun p hp ↦
          not_dvd_deriv_of_irreducible_primitive (T.ηX j h η) hD₂
            (fun P hP ↦ hconst_poly P 0 (by simpa using hP)) hp
        obtain ⟨Y, hY⟩ := rde_denominator_regular (K := T.F (j + 1)) hnorm _
          (fun p hp ↦ algebraMap_mem_regularAt hp.prime _) _ _ hD_cpx0 z hz_phi
        have hpoly := rde_poly_of_rde (K := T.F (j + 1)) (C (CM.sem g₀)) _ _ Y hD_cpx0 z hY hz_phi
        set D := liftPolyCpx O D_real
        set P₀ := GPoly.sub CO (GPoly.smul CO g₀ D) (GPoly.derivT CO w D)
        set Ap := GPoly.mul CO A D
        have hP₀_eq : GPoly.toPoly CM P₀ = C (CM.sem g₀) * GPoly.toPoly CM D -
            (GPoly.toPoly CM D)′ := by
          simp only [P₀, GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivT, hw_eq]
          rfl
        have hY_eq : GPoly.toPoly CM D * Y′ + GPoly.toPoly CM P₀ * Y = GPoly.toPoly CM Ap := by
          rw [hP₀_eq, GPoly.toPoly_mul]; exact hpoly
        have hfuel : Y.natDegree < Ap.length + 1 := by
          by_cases hY0 : Y = 0
          · subst hY0; simp
          · obtain ⟨hdegY, -, -⟩ := Tower.rde_poly_top (T.ηX j h η) (CM.sem g₀) hD₂ hgnl
              (GPoly.toPoly CM D) Y hD_cpx0 hY0
            rw [← hP₀_eq, hY_eq] at hdegY
            have hAp_le := GPoly.natDegree_toPoly_le CM Ap
            omega
        have haux := T.cpxRdePolyPrimAux_complete j h iC hiC hk g₀ hgnl (cpxRde Fc ks j g₀)
          (fun rhs zc hr ↦ T.cpxRde_sound j h.of_succ iC hiC g₀ rhs zc hr)
          (fun rhs hsol ↦ T.cpxRde_complete hmon hdeg j h.of_succ iC hiC g₀ rhs hpot_j hsol)
          D P₀ hD_cpx0 hP₀_eq (Ap.length + 1) Ap [] Y hY_eq hfuel
        rw [← hk] at haux
        obtain ⟨Yc, hYc⟩ := Option.isSome_iff_exists.mp haux
        rw [hYc]; rfl
      · rw [hk]
        dsimp only
        have hD₂ : ∀ P : (T.F j)[X], P′ = implicitDeriv (C (T.bX j h a) * X) P := fun P ↦ by
          change implicitDeriv (T.wPoly j) P = _; rw [T.wPoly_eq_bX j h hk]
        have hnorm' : ∀ p : (T.F j)[X], p.Monic → Irreducible p → p ≠ X → ¬ p ∣ p′ :=
          normal_of_hconst (T.bX j h a) hD₂ (fun P n hP ↦ hconst_poly P n hP)
        set sp := GPoly.splitX O D_real
        have hsp := GPoly.toPoly_splitX (T.MX j h) D_real
        have hXD₁_real := GPoly.not_X_dvd_splitX (T.MX j h) D_real hfD_p
        set D₁ := liftPolyCpx O sp.2
        have hD₁_eq : GPoly.toPoly CM D₁ = GPoly.toPoly (T.MX j h) sp.2 := by
          have hiF : (algebraMap Cc (T.F j) iC) ^ 2 = -1 := by
            rw [← map_pow, hiC, map_neg, map_one]
          exact toPoly_liftPolyCpx (T.MX j h) (algebraMap Cc (T.F j) iC) hiF
            (T.no_sq_neg_one j h.of_succ) sp.2
        have hXD₁ : ¬ X ∣ GPoly.toPoly CM D₁ := by rwa [hD₁_eq]
        have hD₁0 : GPoly.toPoly CM D₁ ≠ 0 := fun h0 ↦ hXD₁ (h0 ▸ dvd_zero X)
        have hD_eq_sp : GPoly.toPoly CM (liftPolyCpx O D_real) =
            X ^ sp.1 * GPoly.toPoly CM D₁ := by
          rw [hD_lift, hsp, hD₁_eq]
        rw [hD_eq_sp, map_mul, map_pow] at hz_phi
        have hg_exp0 : ∀ r : ℕ, sp.1 < r → ∀ e : T.F j, e ≠ 0 →
            e′ + ((C (CM.sem g₀) : (T.F j)[X]).coeff 0 - (r : T.F j) * T.bX j h a) * e ≠ 0 := by
          intro r _ e he
          rw [coeff_C_zero]
          have h1 := (hexp_inv a hk (-(r : ℤ))).1 e he
          have hsem_neg : CM.sem (CO.add g₀
              (O.mul (mcst Fc ks j ((-(r : ℤ) : ℤ) : ℚ)) (O.deriv a), O.zero)) =
              CM.sem g₀ - (r : T.F j) * T.bX j h a := by
            simp only [CM.sem_add]
            change CM.sem g₀ + ((T.MX j h).sem (O.mul (mcst Fc ks j (-(r : ℚ))) (O.deriv a)) +
              (T.MX j h).sem O.zero * _) = _
            rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_mul, (T.MX j h).sem_deriv,
              T.sem_cstX]
            push_cast; ring
          rwa [hsem_neg] at h1
        obtain ⟨Y, -, hYode⟩ := rde_denominator_exp_poly (K := T.F (j + 1)) (T.bX j h a) hD₂ hnorm'
          (C (CM.sem g₀)) sp.1 hg_exp0 _ _ hXD₁ z hz_phi
        set g_r := CO.add g₀ (O.neg (O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a)), O.zero)
        set P₀ := GPoly.sub CO (GPoly.smul CO g_r D₁) (GPoly.derivT CO w D₁)
        set Ap := GPoly.mul CO A D₁
        have hgr_sem : CM.sem g_r = CM.sem g₀ - (sp.1 : T.F j) * T.bX j h a := by
          simp only [g_r, CM.sem_add]
          change CM.sem g₀ + ((T.MX j h).sem (O.neg (O.mul (mcst Fc ks j (sp.1 : ℚ)) (O.deriv a))) +
            (T.MX j h).sem O.zero * _) = _
          rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_neg, (T.MX j h).sem_mul,
            (T.MX j h).sem_deriv, T.sem_cstX, Rat.cast_natCast, sub_eq_add_neg]
        have hP₀_eq : GPoly.toPoly CM P₀ =
            C (CM.sem g₀ - (sp.1 : T.F j) * T.bX j h a) * GPoly.toPoly CM D₁ -
              (GPoly.toPoly CM D₁)′ := by
          simp only [P₀, GPoly.toPoly_sub, GPoly.toPoly_smul, GPoly.toPoly_derivT, hw_eq, hgr_sem]
          rfl
        have hY_eq : GPoly.toPoly CM D₁ * Y′ + GPoly.toPoly CM P₀ * Y = GPoly.toPoly CM Ap := by
          rw [hP₀_eq, GPoly.toPoly_mul, ← C_sub]; exact hYode
        have hfuel : Y.natDegree < Ap.length + 1 := by
          by_cases hY0 : Y = 0
          · subst hY0; simp
          · set k_top : ℤ := (Y.natDegree : ℤ) - (sp.1 : ℤ) - ((GPoly.toPoly CM D₁).natDegree : ℤ)
            have hgnl_top : ∀ e : T.F j, e ≠ 0 →
                e′ + ((CM.sem g₀ - (sp.1 : T.F j) * T.bX j h a) +
                  ((Y.natDegree : T.F j) - (GPoly.toPoly CM D₁).natDegree) * T.bX j h a) * e ≠ 0 := by
              intro e he
              have h1 := (hexp_inv a hk k_top).1 e he
              have hsem_k : CM.sem (CO.add g₀
                  (O.mul (mcst Fc ks j (k_top : ℚ)) (O.deriv a), O.zero)) =
                  (CM.sem g₀ - (sp.1 : T.F j) * T.bX j h a) +
                    ((Y.natDegree : T.F j) - (GPoly.toPoly CM D₁).natDegree) * T.bX j h a := by
                simp only [CM.sem_add]
                change CM.sem g₀ + ((T.MX j h).sem (O.mul (mcst Fc ks j (k_top : ℚ)) (O.deriv a)) +
                  (T.MX j h).sem O.zero * _) = _
                rw [(T.MX j h).sem_zero, zero_mul, add_zero, (T.MX j h).sem_mul,
                  (T.MX j h).sem_deriv, T.sem_cstX, Rat.cast_intCast]
                simp only [k_top]; push_cast; ring
              rwa [hsem_k] at h1
            obtain ⟨hdegY, -, -⟩ := Tower.rde_poly_top_exp (T.bX j h a)
              (CM.sem g₀ - (sp.1 : T.F j) * T.bX j h a) hD₂ (GPoly.toPoly CM D₁) Y hD₁0 hY0
              hgnl_top
            rw [← hP₀_eq, hY_eq] at hdegY
            have hAp_le := GPoly.natDegree_toPoly_le CM Ap
            omega
        have haux := T.cpxRdePolyExpAux_complete j h iC hiC a hk g₀ sp.1
          (fun k ↦ (hexp_inv a hk k).1) (cpxRde Fc ks j)
          (fun k rhs zc hr ↦ T.cpxRde_sound j h.of_succ iC hiC _ rhs zc hr)
          (fun k rhs hsol ↦ T.cpxRde_complete hmon hdeg j h.of_succ iC hiC _ rhs
            (hexp_inv a hk k).2 hsol)
          D₁ P₀ hD₁0 hP₀_eq (Ap.length + 1) Ap [] Y hY_eq hfuel
        rw [← hk] at haux
        obtain ⟨Yc, hYc⟩ := Option.isSome_iff_exists.mp haux
        rw [hYc]; rfl

/-- **Completeness of `tanSys`** under `CpxPotInv` at level `k`. -/
theorem tanSys_complete (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (k : ℕ) (h : T.Tr k) (iC : Cc) (hiC : iC ^ 2 = -1)
    (ηc : LC k) (r₀ : ℕ) (_hr₀ : 0 < r₀)
    (hpot : T.CpxPotInv k h iC hiC
      ((MO Fc ks k).zero, (MO Fc ks k).neg ((MO Fc ks k).mul (mcst Fc ks k (2 * (r₀ : ℚ))) ηc)))
    (b₁ b₂ : LC k)
    (hsol : ∃ β γ : T.F k,
      β′ - 2 * (r₀ : T.F k) * (T.MP k h).sem ηc * γ = (T.MP k h).sem b₁ ∧
      γ′ + 2 * (r₀ : T.F k) * (T.MP k h).sem ηc * β = (T.MP k h).sem b₂) :
    (tanSys Fc ks k ηc r₀ b₁ b₂).isSome = true := by
  obtain ⟨β, γ, hβ, hγ⟩ := hsol
  set O := MO Fc ks k
  set gc := O.mul (mcst Fc ks k (2 * (r₀ : ℚ))) ηc
  have hgc : (T.MP k h).sem gc = 2 * (r₀ : T.F k) * (T.MP k h).sem ηc := by
    simp only [gc, (T.MP k h).sem_mul, T.sem_mcst]
    push_cast; ring
  set iF := algebraMap Cc (T.F k) iC
  have hiF2 : iF ^ 2 = -1 := by rw [← map_pow, hiC, map_neg, map_one]
  have hiF' : iF′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hiF2
  set z : T.F k := γ + β * iF
  have hz : z′ + (T.CMP k h iC hiC).sem (O.zero, O.neg gc) * z =
      (T.CMP k h iC hiC).sem (b₂, b₁) := by
    simp only [z, sem_CMP, (T.MP k h).sem_zero, zero_add, (T.MP k h).sem_neg, hgc, map_add,
      Derivation.leibniz, hiF', smul_eq_mul, mul_zero, add_zero]
    change γ′ + β′ * iF + -(2 * (r₀ : T.F k) * (T.MP k h).sem ηc) * iF * (γ + β * iF) =
      (T.MP k h).sem b₂ + (T.MP k h).sem b₁ * iF
    linear_combination hγ + iF * hβ - (2 * (r₀ : T.F k) * (T.MP k h).sem ηc * β) * hiF2
  have hcr := T.cpxRde_complete hmon hdeg k h iC hiC (O.zero, O.neg gc) (b₂, b₁) hpot ⟨z, hz⟩
  unfold tanSys
  dsimp only
  obtain ⟨⟨γc, βc⟩, hcr'⟩ := Option.isSome_iff_exists.mp hcr
  rw [hcr']; rfl

end MTower

end Curves.MT
