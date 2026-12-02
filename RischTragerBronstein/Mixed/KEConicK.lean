import RischTragerBronstein.Mixed.KEEven

/-!
# The conic over an exponential level, a coefficient a rational constant times a square

`θ² = A(t) = a t² + b t + c` over an exponential level `t` of a certified tower, the integrand
`B(t) θ / (tᵏ Aˡ)`. `KEEven.keConic` gives no answer when the leading or the constant coefficient
is `κ s²` with `s` in the tower and `κ` a rational number that is not a square (`a = 2`). In a
realization whose constants contain `√κ` the logarithm `V∞ = θ + √κ (s t + b/(2 κ s))` exists
and the odd part of its logarithmic derivative is `(√κ/κ)` times a column over the tower: the
column of `θ̂ + s t + b/(2 κ s)` on `θ̂² = A/κ`. In a realization without `√κ` there is no
logarithm on that side. In both cases a Liouville form gives a solution of the parametric Risch
equation with that column (the parameters are constants of the realization), and conversely a
solution gives an antiderivative over `L(√κ)` (`MTower.hcolIn`).

* `conSideK`: one side of the conic, `some (some (κ, s))` with `κ s² = a` (checked), or
  `some none` when `a` is not a constant times a square in any realization;
* `ke_core_logsF`: `ke_core_logs` with the witnesses elements of the field and the columns given
  up to constants;
* `keConicK`, **`keConicK_correct`**; `keDecideEvenK`, **`keDecideEvenK_correct`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

/-- The odd part of the logarithmic derivative of `ρ P + y` (`y² = A`, `ρ² = κ` a constant) is
`ρ/κ` times that of `P + ŷ` on `ŷ² = A/κ`. -/
lemma col_scale {F : Type*} [Field F] [Differential F] [CharZero F] (P A ρ κ Ah one one' : F)
    (hρ : ρ′ = 0) (hκ : ρ * ρ = κ) (hκ0 : κ ≠ 0) (hA : A ≠ 0)
    (hN : (ρ * P) ^ 2 - (1 : F) ^ 2 * A ≠ 0) (hAh : Ah = κ⁻¹ * A) (h1 : one = 1) (h1' : one' = 1) :
    (ρ * P * ((1 : F)′ + 1 * (A′ / (2 * A))) - (ρ * P)′ * 1) / ((ρ * P) ^ 2 - (1 : F) ^ 2 * A) =
      ρ / κ * ((P * (one′ + one * ((1 / 2 : F) * (Ah′ * Ah⁻¹))) - P′ * one) *
        (P * P - one * one * Ah)⁻¹ * one') := by
  subst h1 h1'
  have hρ0 : ρ ≠ 0 := fun h0 ↦ hκ0 (by rw [← hκ, h0, mul_zero])
  have hκd : κ′ = 0 := by rw [← hκ, Derivation.leibniz, hρ]; simp
  have hAhd : Ah′ = κ⁻¹ * A′ := by
    rw [hAh, Derivation.leibniz, Derivation.leibniz_inv, hκd]
    simp
  have hPd : (ρ * P)′ = ρ * P′ := by
    rw [Derivation.leibniz, hρ]; simp
  have hN2 : P * P - 1 * 1 * Ah = κ⁻¹ * ((ρ * P) ^ 2 - (1 : F) ^ 2 * A) := by
    rw [hAh, ← hκ]; field_simp
  have hAh0 : Ah ≠ 0 := by rw [hAh]; exact mul_ne_zero (inv_ne_zero hκ0) hA
  rw [hN2, hPd, hAhd, hAh, Derivation.map_one_eq_zero]
  field_simp

lemma deriv_eq_zero_of_mul_self_rat {F : Type*} [Field F] [Differential F] [CharZero F] (ρ : F)
    (κ : ℚ) (h : ρ * ρ = (κ : F)) (hκ : κ ≠ 0) : ρ′ = 0 := by
  have hρ0 : ρ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h; exact hκ (by exact_mod_cast h.symm)
  have hd := congrArg (fun w ↦ w′) h
  simp only [Derivation.leibniz, smul_eq_mul] at hd
  rw [Tower.NestP.deriv_ratCastK (K := F) κ] at hd
  have h2 : (2 * ρ) * ρ′ = 0 := by linear_combination hd
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero two_ne_zero hρ0)
  · exact h3

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The polynomial `A/κ` (in the form of `MTower.hcolIn`). -/
def scA (m : ℕ) (κ : ℚ) (A : GPoly (LC m)) : GPoly (LC m) :=
  A.map ((MO Fc ks m).mul ((MO Fc ks m).mul ((MO Fc ks m).mul (MO Fc ks m).one (MO Fc ks m).one)
    (mcst Fc ks m κ⁻¹)))

/-- One side of the conic, for the coefficient `a` (leading or constant): `some (some (κ, s))`
with `κ s² = a`, `κ ≠ 0`, `s ≠ 0` (checked; `κ = 1` when `z² a` is a rational square for the
non-zero solution `z` of `z′ + ½ (a′/a) z = 0`); `some none` when that equation has no non-zero
solution (then `a` is not a square in any realization). -/
def conSideK (m : ℕ) (a : LC m) : Option (Option (ℚ × LC m)) :=
  match (prdeC Fc ks lv m (halfFr Fc ks m a) []).find? (fun r ↦ !(MO Fc ks m).isZero r.2) with
  | none => some none
  | some (_, z) =>
    (ratValC Fc ks m ((MO Fc ks m).mul ((MO Fc ks m).mul z z) a)).bind fun κ ↦
      let κ' : ℚ := (ratSqrt κ).elim κ (fun _ ↦ 1)
      let r : ℚ := (ratSqrt κ).getD 1
      let s := normC Fc m ((MO Fc ks m).mul (mcst Fc ks m r) ((MO Fc ks m).inv z))
      if κ' ≠ 0 ∧ (MO Fc ks m).isZero (subC (MO Fc ks m)
            ((MO Fc ks m).mul (mcst Fc ks m κ') ((MO Fc ks m).mul s s)) a) = true ∧
          (MO Fc ks m).isZero s = false then some (some (κ', s)) else none

/-- The polynomial `−(β + (b/(2 κ β)) t)`. -/
def conW0K (m : ℕ) (κ : ℚ) (b β : LC m) : GPoly (LC m) :=
  [(MO Fc ks m).neg β, (MO Fc ks m).neg ((MO Fc ks m).mul b
    ((MO Fc ks m).inv ((MO Fc ks m).mul (mcst Fc ks m (2 * κ)) β)))]

/-- The polynomial `s t + b/(2 κ s)`. -/
def conWiK (m : ℕ) (κ : ℚ) (b s : LC m) : GPoly (LC m) :=
  [(MO Fc ks m).mul b ((MO Fc ks m).inv ((MO Fc ks m).mul (mcst Fc ks m (2 * κ)) s)), s]

/-- The scaled witness above `t = 0`: `(κ, W₀, W₁)`, the logarithm `W₀ + W₁ θ̂` on
`θ̂² = A/κ`. -/
def conP0K (m : ℕ) (b : LC m) : Option (ℚ × LC m) → ℚ × GPoly (LC m) × GPoly (LC m)
  | some (κ, β) => (κ, conW0K Fc ks m κ b β, [(MO Fc ks m).one])
  | none => (1, [(MO Fc ks m).one], [])

/-- The scaled witness at infinity. -/
def conPiK (m : ℕ) (b : LC m) : Option (ℚ × LC m) → ℚ × GPoly (LC m) × GPoly (LC m)
  | some (κ, s) => (κ, conWiK Fc ks m κ b s, [(MO Fc ks m).one])
  | none => (1, [(MO Fc ks m).one], [])

/-- The column of a scaled witness. -/
def colK (m : ℕ) (A : GPoly (LC m)) (w : ℚ × GPoly (LC m) × GPoly (LC m)) : LC (m + 1) :=
  normC Fc (m + 1) (logCol Fc ks m (scA Fc ks m w.1 A) w.2.1 w.2.2 (MO Fc ks m).one)

/-- **The decision without poles on a conic** `θ² = a t² + b t + c`, each of `a`, `c` a rational
constant times a square of the tower, or not a constant times a square. -/
def keConicK (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  match GPoly.trim (MO Fc ks m) A with
  | [c, b, a] =>
    if conOK Fc ks m a b c = true then
      match conSideK Fc ks lv m c, conSideK Fc ks lv m a with
      | some sc, some sa =>
        some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
          [((B, denC Fc ks m k l A) : LC (m + 1)),
            colK Fc ks m A (conP0K Fc ks m b sc),
            colK Fc ks m A (conPiK Fc ks m b sa)]).any fun r ↦ decide (r.1.getD 0 0 ≠ 0))
      | _, _ => none
    else none
  | _ => none

/-- **The exponential-level decision without poles, any degree**: the conic when `deg A = 2`,
else the two certificates. -/
def keDecideEvenK (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if degG (MO Fc ks m) A = 2 then keConicK Fc ks lv m A B k l
  else keDecideEv0 Fc ks lv m A B k l

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

section Core

variable (m : ℕ) (h : T.Tr (m + 1)) (A : GPoly (LC m))
  (hsq : Squarefree (GPoly.toPoly (T.MP m h.of_succ) A))
  (hdeg : 0 < (GPoly.toPoly (T.MP m h.of_succ) A).natDegree)
  (θ : L) (hθ : θ ^ 2 = T.evP m A)

lemma keS_aeval_mem (p : (T.F m)[X]) :
    aeval (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x p ∈
      (T.F m)⟮(T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x⟯ := by
  letI := algebraAdjoinSimple (F := T.F m) (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x
  rw [← algebraMap_adjoinSimple (F := T.F m) (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x _]
  exact SetLike.coe_mem _

open Classical in
/-- **With `LogsIn`, a Liouville form gives a solution of the parametric Risch equation**, the
witnesses elements of `Fₘ(t)` and the columns given up to constants. -/
theorem ke_core_logsF (hM : T.MixHyp (m + 1)) (hmn : m < T.n) {g : LC m} (hk : ks m = .exp g)
    {k' : ℕ} (W0 W1 : Fin k' → L)
    (hW0 : ∀ j, W0 j ∈ (T.F m)⟮(T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x⟯)
    (hW1 : ∀ j, W1 j ∈ (T.F m)⟮(T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x⟯)
    (hNm : ∀ j, W0 j ^ 2 - W1 j ^ 2 * T.evP m A ≠ 0)
    (hlogs : (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).LogsIn (AlgebraicClosure (T.F m))
      (fun j ↦ W0 j + W1 j * (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).y))
    (col γ : Fin k' → L) (hγ : ∀ j, (γ j)′ = 0)
    (hcol : ∀ j, (W0 j * ((W1 j)′ + W1 j * ((T.evP m A)′ / (2 * T.evP m A))) - (W0 j)′ * W1 j) /
      (W0 j ^ 2 - W1 j ^ 2 * T.evP m A) = γ j * col j)
    (B : GPoly (LC m)) (k l : ℕ) {ι : Type*} (s : Finset ι) (c u : ι → L)
    (hcd : ∀ i ∈ s, (c i)′ = 0)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ = v′ + ∑ i ∈ s, c i * logDeriv (u i)) :
    ∃ a ∈ T.F (m + 1), ∃ e : Fin k' → L, (∀ j, (e j)′ = 0) ∧
      a′ + (1 / 2 : L) * logDeriv (T.evP m A) * a =
        T.evP m B / (T.ts m ^ k * T.evP m A ^ l) + ∑ j, e j * col j := by
  classical
  set S := T.keS m h A hsq hdeg θ hθ 1 one_ne_zero with hS
  have hSy : S.y = θ := T.keS1_y m h A hsq hdeg θ hθ
  have hP : aeval S.x S.p = T.evP m A := T.keS1_P m h A hsq hdeg θ hθ
  have hA0 : T.evP m A ≠ 0 := fun h0 ↦ S.htr ⟨_, hsq.ne_zero, by
    change aeval (T.ts m) _ = 0
    rw [T.aeval_toPoly (T.MP m h.of_succ) (T.sem_MP m h.of_succ)]; exact h0⟩
  have hθ0 : θ ≠ 0 := fun h0 ↦ hA0 (by rw [← hθ, h0, zero_pow two_ne_zero])
  set b := T.evP m B / (T.ts m ^ k * T.evP m A ^ l) / (((1 : T.F m) : T.F m) : L) with hbdef
  have hb := T.keS_b m h A hsq hdeg θ hθ 1 one_ne_zero B k l
  have hfm : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ ∈ (T.F m)⟮S.x⟯⟮S.y⟯ :=
    T.keS_mem m h A hsq hdeg θ hθ 1 one_ne_zero _ (mul_mem (IntermediateField.algebraMap_mem _
      (⟨T.evP m B / (T.ts m ^ k * T.evP m A ^ l), div_mem (T.evP_mem m (T.ev_mem m) B)
        (mul_mem (pow_mem (T.ts_mem m) k)
          (pow_mem (T.evP_mem m (T.ev_mem m) A) l))⟩ : T.F (m + 1)))
        (mem_adjoin_simple_self _ _))
  have hby : b * S.y = T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ := by
    rw [hSy, hbdef, IntermediateField.coe_one, div_one]
  have hbm : b * S.y ∈ (T.F m)⟮S.x⟯⟮S.y⟯ := hby ▸ hfm
  have hreg0 := T.keS_reg m h A hsq hdeg θ hθ 1 one_ne_zero B k l hfm
  have hreg : ∀ α β : AlgebraicClosure (T.F m), β ≠ 0 →
      β ^ S.n = (S.p.map (algebraMap (T.F m) _)).eval α →
      α ≠ 0 → 0 ≤ S.ordAt (AlgebraicClosure (T.F m)) ⟨b * S.y, hbm⟩ α β := by
    intro α β hβ hv hα
    have e : (⟨b * S.y, hbm⟩ : (T.F m)⟮S.x⟯⟮S.y⟯) = ⟨_, hfm⟩ := Subtype.ext hby
    rw [e]; exact hreg0 α β hβ hv hα
  have heq' : b * S.y = v′ + ∑ i ∈ s, c i * logDeriv (u i) := by rw [hby]; exact heq
  have hx := T.keS_hx m h A hsq hdeg θ hθ 1 one_ne_zero hmn hk
  obtain ⟨a, ha, e, he, hae⟩ := S.ke_liouville_logs (K := AlgebraicClosure (T.F m)) rfl
    ((T.val m g)′) hx (fun c ↦ deriv_algebraMap c) (T.keS_good m hM hk) (T.keS_constC m)
    W0 W1 hW0 hW1 (fun j ↦ by rw [hP]; exact hNm j) hlogs b hb hbm hreg s c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m h A hsq hdeg θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m h A hsq hdeg θ hθ 1 one_ne_zero _ hv) heq'
  set Bf : Fin k' → L := fun j ↦
    (W0 j * ((W1 j)′ + W1 j *
      (aeval S.x (mapCoeffs S.p + Polynomial.C (T.val m g)′ * X * derivative S.p) /
        ((S.n : L) * aeval S.x S.p))) - (W0 j)′ * W1 j) /
      (W0 j ^ 2 - W1 j ^ 2 * aeval S.x S.p) with hBf
  have hae' : b * S.y = (a * S.y)′ + ∑ j, algebraMap (T.F m) L (e j) * (Bf j * S.y) := hae
  have hPd : (T.evP m A)′ = aeval S.x (mapCoeffs S.p +
      Polynomial.C (T.val m g)′ * X * derivative S.p) := by
    rw [← hP]; exact S.deriv_aeval_xW _ hx S.p
  have hn : ((S.n : ℕ) : L) = 2 := by show ((2 : ℕ) : L) = 2; norm_num
  have hcolB : ∀ j, Bf j = γ j * col j := by
    intro j
    simp only [hBf]
    rw [← hPd, hP, hn]
    exact hcol j
  refine ⟨a, (T.mem_F_succ).mpr ha, fun j ↦ -(algebraMap (T.F m) L (e j) * γ j),
    fun j ↦ by rw [map_neg, Derivation.leibniz, he j, hγ j]; simp, ?_⟩
  have h1 := deriv_mul_radical θ (T.evP m A) 2 two_pos hθ hA0 a 1
  simp only [pow_one] at h1
  rw [hby, hSy, h1] at hae'
  have hsum : ∑ j, algebraMap (T.F m) L (e j) * (Bf j * θ) =
      -(∑ j, -(algebraMap (T.F m) L (e j) * γ j) * col j) * θ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcolB j]; ring
  rw [hsum] at hae'
  apply mul_right_cancel₀ hθ0
  push_cast at hae' ⊢
  linear_combination (-1 : L) * hae'

end Core

variable [Fact (Irreducible (toPoly (fKc Fc)))]

lemma evP_scA (m : ℕ) (h : T.Tr m) (κ : ℚ) (A : GPoly (LC m)) :
    T.evP m (scA Fc ks m κ A) = (κ : L)⁻¹ * T.evP m A := by
  rw [scA, T.evP_mapMul m h]
  congr 1
  rw [← T.sem_MP m h, (T.MP m h).sem_mul, (T.MP m h).sem_mul, (T.MP m h).sem_one,
    T.sem_mcst]
  push_cast; ring

/-- **A solution of the parametric equation with two scaled logarithmic columns gives an
antiderivative.** -/
theorem ke_backward_twoK (m : ℕ) (hTr : T.Tr (m + 1))
    (A B : GPoly (LC m)) (k l : ℕ) (θ : L) (hθ : θ ^ 2 = T.evP m A) (hA0 : T.evP m A ≠ 0)
    (wa wb : ℚ × GPoly (LC m) × GPoly (LC m)) (hκa : wa.1 ≠ 0) (hκb : wb.1 ≠ 0)
    (hspec : RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hTr)
      ((T.MP (m + 1) hTr).sem (fCode (MO Fc ks (m + 1)) (kpFr Fc ks m 1 2 A)))
      (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)))
    (h : (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
      colK Fc ks m A wa, colK Fc ks m A wb]).any
      (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true) :
    HasElementaryIntegralIn (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) := by
  obtain ⟨r, hr, hr0⟩ := List.any_eq_true.mp h
  have hq0 : r.1.getD 0 0 ≠ 0 := of_decide_eq_true hr0
  set cola := colK Fc ks m A wa with hcola
  set colb := colK Fc ks m A wb with hcolb
  set rhs : LC (m + 1) := (B, denC Fc ks m k l A) with hrhs
  have hs := hspec.sound [rhs, cola, colb] r hr
  have hsQ : sQ (T.MP (m + 1) hTr) r.1 [rhs, cola, colb] =
      ((r.1.getD 0 0 : ℚ) : T.F (m + 1)) * (T.MP (m + 1) hTr).sem rhs +
        ((r.1.getD 1 0 : ℚ) : T.F (m + 1)) * (T.MP (m + 1) hTr).sem cola +
        ((r.1.getD 2 0 : ℚ) : T.F (m + 1)) * (T.MP (m + 1) hTr).sem colb := by
    simp [sQ, Finset.sum_range_succ]
  rw [hsQ] at hs
  have hsL := congrArg Subtype.val hs
  simp only [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv] at hsL
  rw [T.sem_kpFr m hTr, hrhs, T.sem_frac_code m hTr, T.evP_denC m hTr.of_succ] at hsL
  simp only [T.sem_MP (m + 1) hTr] at hsL
  rw [hcola, hcolb, colK, colK, T.ev_normC (m + 1) hTr, T.ev_normC (m + 1) hTr] at hsL
  set a : L := T.ev (m + 1) r.2
  set q0 : ℚ := r.1.getD 0 0
  set q1 : ℚ := r.1.getD 1 0
  set q2 : ℚ := r.1.getD 2 0
  set ca := T.ev (m + 1) (logCol Fc ks m (scA Fc ks m wa.1 A) wa.2.1 wa.2.2 (MO Fc ks m).one)
  set cb := T.ev (m + 1) (logCol Fc ks m (scA Fc ks m wb.1 A) wb.2.1 wb.2.2 (MO Fc ks m).one)
  have hq0L : (q0 : L) ≠ 0 := by exact_mod_cast hq0
  have h1 := deriv_mul_radical θ (T.evP m A) 2 two_pos hθ hA0 (a / q0) 1
  simp only [pow_one] at h1
  have hf : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ =
      ((a / q0) * θ)′ + (((-q1 / q0 : ℚ) : L) * (ca * θ) + ((-q2 / q0 : ℚ) : L) * (cb * θ)) := by
    rw [h1]
    have hq0d : ((q0 : L))′ = 0 := Tower.NestP.deriv_ratCastK (K := L) q0
    have hd : (a / (q0 : L))′ = a′ / q0 := by
      rw [div_eq_mul_inv a, Derivation.leibniz, Derivation.leibniz_inv, hq0d, div_eq_mul_inv]
      simp only [smul_zero, smul_eq_mul, mul_zero, zero_add, neg_zero]
      ring
    rw [hd]
    generalize T.evP m B / (T.ts m ^ k * T.evP m A ^ l) = R at hsL ⊢
    push_cast at hsL ⊢
    field_simp
    linear_combination (-2 * θ : L) * hsL
  rw [hf]
  have hone : T.ev m (MO Fc ks m).one ≠ 0 := by
    rw [T.ev_one_code m hTr.of_succ]; exact one_ne_zero
  exact (hasElementaryIntegralIn_deriv _).add
    ((T.hcolIn m hTr A θ hθ hA0 _ hone wa.1 hκa wa.2.1 wa.2.2 (-q1 / q0)).add
      (T.hcolIn m hTr A θ hθ hA0 _ hone wb.1 hκb wb.2.1 wb.2.2 (-q2 / q0)))

open Classical in
/-- **Forward with two columns**: under `LogsIn` for two witnesses whose columns are constants
times the values of two codes, a Liouville form gives a solution of the parametric Risch
equation with the coefficient of the integrand non-zero. -/
theorem ke_forward_cols (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hTr : T.Tr (m + 1))
    (hsq : Squarefree (GPoly.toPoly (T.MP m hTr.of_succ) A))
    (hdegA : 0 < (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (W0 W1 : Fin 2 → L)
    (hW0 : ∀ j, W0 j ∈ (T.F m)⟮(T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero).x⟯)
    (hW1 : ∀ j, W1 j ∈ (T.F m)⟮(T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero).x⟯)
    (hNm : ∀ j, W0 j ^ 2 - W1 j ^ 2 * T.evP m A ≠ 0)
    (hlogs : (T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero).LogsIn (AlgebraicClosure (T.F m))
      (fun j ↦ W0 j + W1 j * (T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero).y))
    (col0 col1 : LC (m + 1)) (γ : Fin 2 → L) (hγ : ∀ j, (γ j)′ = 0)
    (hcol : ∀ j, (W0 j * ((W1 j)′ + W1 j * ((T.evP m A)′ / (2 * T.evP m A))) - (W0 j)′ * W1 j) /
      (W0 j ^ 2 - W1 j ^ 2 * T.evP m A) =
        γ j * (![T.ev (m + 1) col0, T.ev (m + 1) col1] : Fin 2 → L) j)
    (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (cc u : ι → L) (hcd : ∀ i ∈ sI, (cc i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ =
      v′ + ∑ i ∈ sI, cc i * logDeriv (u i)) :
    (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
      col0, col1]).any (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTm : T.Tr m := hTr.of_succ
  obtain ⟨aa, haa, e, he, hae⟩ := T.ke_core_logsF m hTr A hsq hdegA θ hθ MS.hyp (by omega) hk
    W0 W1 hW0 hW1 hNm hlogs _ γ hγ hcol B k l sI cc u hcd hu v hv heq
  rw [Fin.sum_univ_two] at hae
  change aa′ + (1 / 2 : L) * logDeriv (T.evP m A) * aa =
    T.evP m B / (T.ts m ^ k * T.evP m A ^ l) +
      (e 0 * T.ev (m + 1) col0 + e 1 * T.ev (m + 1) col1) at hae
  obtain ⟨c0, hc0'⟩ := T.hconst (e 0) (he 0)
  obtain ⟨c1, hc1'⟩ := T.hconst (e 1) (he 1)
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  set rhs : LC (m + 1) := (B, denC Fc ks m k l A) with hrhs
  obtain ⟨βl, hβl, -⟩ := hspecA.complete [rhs, col0, col1] [1, c0, c1] (fun i hi ↦ by
      rcases i with _ | _ | _ | i
      · simp at hi
      · simp at hi
      · simp at hi
      · rfl) ⟨aa, haa⟩ (by
    apply Subtype.ext
    simp only [sC, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, List.getD_cons_zero, List.getD_cons_succ, IntermediateField.coe_add,
      IntermediateField.coe_mul, MTower.coe_deriv, map_one, one_mul]
    rw [T.sem_kpFr m hTr, hrhs, T.sem_frac_code m hTr, T.evP_denC m hTm]
    simp only [T.sem_MP (m + 1) hTr]
    change _ = _ + algebraMap Cc L c0 * _ + algebraMap Cc L c1 * _
    rw [hc0', hc1']
    change aa′ + _ * aa = _
    rw [show (((1 : ℕ) : ℚ) / (2 : ℕ) : L) = (1 / 2 : L) by push_cast; ring, hae]
    ring)
  have h0 := hβl 0
  simp only [List.getD_cons_zero] at h0
  by_contra hno
  simp only [List.any_eq_true, not_exists, not_and, decide_eq_true_eq, not_not] at hno
  apply one_ne_zero (α := Cc)
  rw [h0]
  refine Finset.sum_eq_zero fun kk hkk ↦ ?_
  have hmem : (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [rhs, col0, col1]).getD kk
      ([], (MO Fc ks (m + 1)).zero) ∈
      prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [rhs, col0, col1] := by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hkk)]
    exact List.getElem_mem _
  rw [hno _ hmem, map_zero, mul_zero]

/-- **What `conSideK` certifies in a realization**: `κ s² = a`, or no square root in the
field. -/
theorem conSideK_spec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hmn : m ≤ T.n) (hcm : certC Fc ks lv m = true) (hTm : T.Tr m) (a : LC m)
    (r : Option (ℚ × LC m)) (h : conSideK Fc ks lv m a = some r) :
    match r with
    | some (κ, s) => κ ≠ 0 ∧
        ((κ : ℚ) : T.F m) * ((T.MP m hTm).sem s * (T.MP m hTm).sem s) = (T.MP m hTm).sem a ∧
        (T.MP m hTm).sem s ≠ 0
    | none => ∀ cc : T.F m, cc ≠ 0 → cc * cc ≠ (T.MP m hTm).sem a := by
  have MSm := T.mspecs hmon hdeg lv m hmn hcm
  unfold conSideK at h
  split at h
  · rename_i hfind
    obtain rfl := Option.some.inj h
    intro cc hcc0 hcc
    have hc2 : cc ^ 2 = (T.MP m hTm).sem a := by rw [pow_two]; exact hcc
    obtain ⟨r, hr, hr0⟩ := T.halfKer_complete (lv := lv) m hTm (halfFr Fc ks m a)
      (MSm.rde _ (T.halfFr_ok m hTm a)) cc⁻¹ (inv_ne_zero hcc0) (by
        apply Subtype.ext
        have hsh := T.sem_halfFr m hTm a
        rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, hsh,
          ← T.sem_MP m hTm a, ← hc2]
        have hccL : ((cc : T.F m) : L) ≠ 0 := fun h0 ↦ hcc0 (Subtype.ext h0)
        rw [IntermediateField.coe_inv, IntermediateField.coe_pow, Differential.logDeriv,
          Derivation.leibniz_inv,
          Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_zero]
        field_simp
        ring)
    have := List.find?_eq_none.mp hfind r hr
    simp [hr0] at this
  · obtain ⟨κ, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with hok
    obtain rfl := Option.some.inj h
    obtain ⟨hκ, h1, h2⟩ := hok
    refine ⟨hκ, ?_, fun h0 ↦ ?_⟩
    · have := ((T.MP m hTm).isZero_iff _).mp h1
      rw [subC, (T.MP m hTm).sem_add, (T.MP m hTm).sem_neg, (T.MP m hTm).sem_mul,
        (T.MP m hTm).sem_mul, T.sem_mcst m hTm] at this
      linear_combination this
    · rw [← (T.MP m hTm).isZero_iff] at h0; rw [h0] at h2; exact Bool.noConfusion h2

open Classical PellConic in
/-- **Forward on a conic**: a Liouville form gives a solution of the parametric Risch equation
with the coefficient of the integrand non-zero. In the realization each side has its logarithm
exactly when its `κ` is a square there. -/
theorem ke_forward_conicK (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (a b c : LC m) (sc sa : Option (ℚ × LC m))
    (htrim : GPoly.trim (MO Fc ks m) A = [c, b, a]) (hok : conOK Fc ks m a b c = true)
    (hsc : conSideK Fc ks lv m c = some sc) (hsa : conSideK Fc ks lv m a = some sa)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (cc u : ι → L) (hcd : ∀ i ∈ sI, (cc i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ =
      v′ + ∑ i ∈ sI, cc i * logDeriv (u i)) :
    (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
      colK Fc ks m A (conP0K Fc ks m b sc),
      colK Fc ks m A (conPiK Fc ks m b sa)]).any (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  set M := T.MP m hTm with hM
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  set aF := M.sem a with haF
  set bF := M.sem b with hbF
  set cF := M.sem c with hcF
  simp only [conOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨h3, h4⟩, h5⟩ := hok
  have ha0 : aF ≠ 0 := fun h0 ↦ by
    rw [← M.isZero_iff] at h0; rw [h0] at h3; exact Bool.noConfusion h3
  have hc0 : cF ≠ 0 := fun h0 ↦ by
    rw [← M.isZero_iff] at h0; rw [h0] at h4; exact Bool.noConfusion h4
  have hdisc : bF ^ 2 - 4 * aF * cF ≠ 0 := fun h0 ↦ by
    have : M.sem (subC (MO Fc ks m) ((MO Fc ks m).mul b b)
        ((MO Fc ks m).mul (mcst Fc ks m 4) ((MO Fc ks m).mul a c))) = 0 := by
      rw [subC, M.sem_add, M.sem_neg, M.sem_mul, M.sem_mul, M.sem_mul, T.sem_mcst m hTm]
      push_cast
      linear_combination h0
    rw [← M.isZero_iff] at this; rw [this] at h5; exact Bool.noConfusion h5
  have hSp : S.p = polA aF bF cF := by
    rw [T.keS1_p m hTr A hsq hdegA θ hθ, ← GPoly.toPoly_trim M A, htrim]
    simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, polA]
    ring
  have hx := T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk
  have hev : ∀ P : GPoly (LC m), T.evP m P = aeval S.x (GPoly.toPoly M P) := fun P ↦
    (T.aeval_toPoly M (T.sem_MP m hTm) P).symm
  have hW1 : T.evP m [(MO Fc ks m).one] = 1 := by
    simp [evP, evPL, T.ev_one_code m hTm]
  have hPA : T.evP m A = aeval S.x (polA aF bF cF) := by
    rw [← hSp]; exact (T.keS1_P m hTr A hsq hdegA θ hθ).symm
  have hκi := Differential.SuperData.conic_hκi aF bF cF ha0 hdisc
  have hκ0 := Differential.SuperData.conic_hκ0 aF bF cF hc0 hdisc
  have hmem := T.keS_aeval_mem m hTr A hsq hdegA θ hθ
  have h1mem : (1 : L) ∈ (T.F m)⟮S.x⟯ := one_mem _
  have h0mem : (0 : L) ∈ (T.F m)⟮S.x⟯ := zero_mem _
  -- the side above `t = 0`
  have h0 : ∃ W0v W1v γ : L, W0v ∈ (T.F m)⟮S.x⟯ ∧ W1v ∈ (T.F m)⟮S.x⟯ ∧
      S.Side0 bF cF (W0v + W1v * S.y) ∧ W0v ^ 2 - W1v ^ 2 * T.evP m A ≠ 0 ∧ γ′ = 0 ∧
      (W0v * (W1v′ + W1v * ((T.evP m A)′ / (2 * T.evP m A))) - W0v′ * W1v) /
        (W0v ^ 2 - W1v ^ 2 * T.evP m A) =
          γ * T.ev (m + 1) (colK Fc ks m A (conP0K Fc ks m b sc)) := by
    have hspec := T.conSideK_spec hmon hdeg m (by omega) hcm hTm c sc hsc
    have triv : (∀ β : T.F m, β * β ≠ cF) → ∃ W0v W1v γ : L, W0v ∈ (T.F m)⟮S.x⟯ ∧
        W1v ∈ (T.F m)⟮S.x⟯ ∧
        S.Side0 bF cF (W0v + W1v * S.y) ∧ W0v ^ 2 - W1v ^ 2 * T.evP m A ≠ 0 ∧ γ′ = 0 ∧
        (W0v * (W1v′ + W1v * ((T.evP m A)′ / (2 * T.evP m A))) - W0v′ * W1v) /
          (W0v ^ 2 - W1v ^ 2 * T.evP m A) =
            γ * T.ev (m + 1) (colK Fc ks m A (conP0K Fc ks m b sc)) := fun hns ↦
      ⟨1, 0, 0, h1mem, h0mem, Or.inr ⟨hns, by ring⟩, by norm_num, by simp, by simp⟩
    cases sc with
    | none => exact triv fun β hβ ↦ hspec β (fun h0 ↦ hc0 (by rw [← hβ, h0, mul_zero])) hβ
    | some w =>
      obtain ⟨κ, β₁⟩ := w
      obtain ⟨hκ0', hβ, hβ0⟩ := hspec
      set β₁F := M.sem β₁ with hβ₁F
      replace hβ : (κ : T.F m) * (β₁F * β₁F) = cF := hβ
      replace hβ0 : β₁F ≠ 0 := hβ0
      by_cases hρ : ∃ ρ : T.F m, ρ * ρ = (κ : T.F m)
      · obtain ⟨ρ, hρ⟩ := hρ
        have hκF : (κ : T.F m) ≠ 0 := by exact_mod_cast hκ0'
        have hρ0 : ρ ≠ 0 := fun h0 ↦ hκF (by rw [← hρ, h0, mul_zero])
        have hβF : ρ * β₁F * (ρ * β₁F) = cF := by rw [← hβ, ← hρ]; ring
        have hβF0 : ρ * β₁F ≠ 0 := mul_ne_zero hρ0 hβ0
        have hρL : (ρ : L) * (ρ : L) = ((κ : ℚ) : L) := by
          have := congrArg (Subtype.val : T.F m → L) hρ
          simpa using this
        have hρd : ((ρ : L))′ = 0 := deriv_eq_zero_of_mul_self_rat _ κ hρL hκ0'
        have hκL : ((κ : ℚ) : L) ≠ 0 := by exact_mod_cast hκ0'
        have e : bF / (2 * (ρ * β₁F)) = ρ * (bF * (((2 * κ : ℚ) : T.F m) * β₁F)⁻¹) := by
          push_cast; rw [← hρ]; field_simp
        have hW : -aeval S.x (polL bF (ρ * β₁F)) =
            (ρ : L) * T.evP m (conW0K Fc ks m κ b β₁) := by
          rw [hev, ← map_neg]
          have : -polL bF (ρ * β₁F) =
              Polynomial.C ρ * GPoly.toPoly M (conW0K Fc ks m κ b β₁) := by
            have h2c : M.sem (mcst Fc ks m (2 * κ)) = ((2 * κ : ℚ) : T.F m) := T.sem_mcst m hTm _
            simp only [conW0K, GPoly.toPoly_cons, GPoly.toPoly_nil, polL, M.sem_neg, M.sem_mul,
              M.sem_inv, h2c]
            rw [e]
            simp only [map_mul, map_neg, hβ₁F, hbF]
            ring
          rw [this, map_mul, aeval_C]; rfl
        have hnorm : ((ρ : L) * T.evP m (conW0K Fc ks m κ b β₁)) ^ 2 -
            (1 : L) ^ 2 * T.evP m A ≠ 0 := by
          have h := congrArg (aeval S.x) (polL_sq aF bF cF (ρ * β₁F) hβF hβF0 two_ne_zero)
          rw [map_sub, map_mul, map_mul, aeval_C, map_pow, aeval_X] at h
          have e : ((ρ : L) * T.evP m (conW0K Fc ks m κ b β₁)) ^ 2 -
              (1 : L) ^ 2 * T.evP m A =
              algebraMap (T.F m) L (bF ^ 2 / (4 * cF) - aF) * S.x ^ 2 := by
            rw [← hW, hPA]
            linear_combination h
          rw [e]
          exact mul_ne_zero ((_root_.map_ne_zero _).mpr hκ0) (pow_ne_zero 2 S.x_ne_zero)
        refine ⟨(ρ : L) * T.evP m (conW0K Fc ks m κ b β₁), 1, (ρ : L) / ((κ : ℚ) : L), ?_,
          h1mem, Or.inl ⟨ρ * β₁F, hβF, hβF0, ?_⟩, hnorm, ?_, ?_⟩
        · rw [← hW]; exact neg_mem (hmem _)
        · rw [← hW]; ring
        · rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hρd,
            Tower.NestP.deriv_ratCastK (K := L) κ]
          simp
        · rw [colK, T.ev_normC (m + 1) hTr, T.ev_logCol m hTr]
          simp only [conP0K]
          exact col_scale _ _ _ _ _ _ _ hρd hρL hκL hA0 hnorm (T.evP_scA m hTm κ A) hW1
            (T.ev_one_code m hTm)
      · refine triv fun β hβ' ↦ hρ ⟨β / β₁F, ?_⟩
        rw [div_mul_div_comm, hβ', ← hβ]
        field_simp
  -- the side at infinity
  have hi : ∃ W0v W1v γ : L, W0v ∈ (T.F m)⟮S.x⟯ ∧ W1v ∈ (T.F m)⟮S.x⟯ ∧
      S.SideI aF bF (W0v + W1v * S.y) ∧ W0v ^ 2 - W1v ^ 2 * T.evP m A ≠ 0 ∧ γ′ = 0 ∧
      (W0v * (W1v′ + W1v * ((T.evP m A)′ / (2 * T.evP m A))) - W0v′ * W1v) /
        (W0v ^ 2 - W1v ^ 2 * T.evP m A) =
          γ * T.ev (m + 1) (colK Fc ks m A (conPiK Fc ks m b sa)) := by
    have hspec := T.conSideK_spec hmon hdeg m (by omega) hcm hTm a sa hsa
    have triv : (∀ s : T.F m, s * s ≠ aF) → ∃ W0v W1v γ : L, W0v ∈ (T.F m)⟮S.x⟯ ∧
        W1v ∈ (T.F m)⟮S.x⟯ ∧
        S.SideI aF bF (W0v + W1v * S.y) ∧ W0v ^ 2 - W1v ^ 2 * T.evP m A ≠ 0 ∧ γ′ = 0 ∧
        (W0v * (W1v′ + W1v * ((T.evP m A)′ / (2 * T.evP m A))) - W0v′ * W1v) /
          (W0v ^ 2 - W1v ^ 2 * T.evP m A) =
            γ * T.ev (m + 1) (colK Fc ks m A (conPiK Fc ks m b sa)) := fun hns ↦
      ⟨1, 0, 0, h1mem, h0mem, Or.inr ⟨hns, by ring⟩, by norm_num, by simp, by simp⟩
    cases sa with
    | none => exact triv fun s hs ↦ hspec s (fun h0 ↦ ha0 (by rw [← hs, h0, mul_zero])) hs
    | some w =>
      obtain ⟨κ, s₁⟩ := w
      obtain ⟨hκ0', hs, hs0⟩ := hspec
      set s₁F := M.sem s₁ with hs₁F
      replace hs : (κ : T.F m) * (s₁F * s₁F) = aF := hs
      replace hs0 : s₁F ≠ 0 := hs0
      by_cases hρ : ∃ ρ : T.F m, ρ * ρ = (κ : T.F m)
      · obtain ⟨ρ, hρ⟩ := hρ
        have hκF : (κ : T.F m) ≠ 0 := by exact_mod_cast hκ0'
        have hρ0 : ρ ≠ 0 := fun h0 ↦ hκF (by rw [← hρ, h0, mul_zero])
        have hsF : ρ * s₁F * (ρ * s₁F) = aF := by rw [← hs, ← hρ]; ring
        have hsF0 : ρ * s₁F ≠ 0 := mul_ne_zero hρ0 hs0
        have hρL : (ρ : L) * (ρ : L) = ((κ : ℚ) : L) := by
          have := congrArg (Subtype.val : T.F m → L) hρ
          simpa using this
        have hρd : ((ρ : L))′ = 0 := deriv_eq_zero_of_mul_self_rat _ κ hρL hκ0'
        have hκL : ((κ : ℚ) : L) ≠ 0 := by exact_mod_cast hκ0'
        have e : bF / (2 * (ρ * s₁F)) = ρ * (bF * (((2 * κ : ℚ) : T.F m) * s₁F)⁻¹) := by
          push_cast; rw [← hρ]; field_simp
        have hW : aeval S.x (polP bF (ρ * s₁F)) =
            (ρ : L) * T.evP m (conWiK Fc ks m κ b s₁) := by
          rw [hev]
          have : polP bF (ρ * s₁F) =
              Polynomial.C ρ * GPoly.toPoly M (conWiK Fc ks m κ b s₁) := by
            have h2c : M.sem (mcst Fc ks m (2 * κ)) = ((2 * κ : ℚ) : T.F m) := T.sem_mcst m hTm _
            simp only [conWiK, GPoly.toPoly_cons, GPoly.toPoly_nil, polP, M.sem_mul,
              M.sem_inv, h2c]
            rw [e]
            simp only [map_mul, hs₁F, hbF]
            ring
          rw [this, map_mul, aeval_C]; rfl
        have hnorm : ((ρ : L) * T.evP m (conWiK Fc ks m κ b s₁)) ^ 2 -
            (1 : L) ^ 2 * T.evP m A ≠ 0 := by
          have h := congrArg (aeval S.x) (polP_sq aF bF cF (ρ * s₁F) hsF hsF0 two_ne_zero)
          rw [map_sub, map_mul, aeval_C] at h
          have e : ((ρ : L) * T.evP m (conWiK Fc ks m κ b s₁)) ^ 2 -
              (1 : L) ^ 2 * T.evP m A =
              algebraMap (T.F m) L (bF ^ 2 / (4 * aF) - cF) := by
            rw [← hW, hPA]
            linear_combination h
          rw [e]
          exact (_root_.map_ne_zero _).mpr hκi
        refine ⟨(ρ : L) * T.evP m (conWiK Fc ks m κ b s₁), 1, (ρ : L) / ((κ : ℚ) : L), ?_,
          h1mem, Or.inl ⟨ρ * s₁F, hsF, hsF0, ?_⟩, hnorm, ?_, ?_⟩
        · rw [← hW]; exact hmem _
        · rw [← hW]; ring
        · rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hρd,
            Tower.NestP.deriv_ratCastK (K := L) κ]
          simp
        · rw [colK, T.ev_normC (m + 1) hTr, T.ev_logCol m hTr]
          simp only [conPiK]
          exact col_scale _ _ _ _ _ _ _ hρd hρL hκL hA0 hnorm (T.evP_scA m hTm κ A) hW1
            (T.ev_one_code m hTm)
      · refine triv fun s hs' ↦ hρ ⟨s / s₁F, ?_⟩
        rw [div_mul_div_comm, hs', ← hs]
        field_simp
  obtain ⟨W0a, W1a, γa, hW0a, hW1a, hsidea, hNa, hγa, hcola⟩ := h0
  obtain ⟨W0b, W1b, γb, hW0b, hW1b, hsideb, hNb, hγb, hcolb⟩ := hi
  have hlogs := S.logsIn_conic_gen (K := AlgebraicClosure (T.F m)) rfl aF bF cF hSp ha0 hc0
    hdisc hsidea hsideb ((T.val m g)′) hx
    (fun j : Fin 2 ↦ (![W0a, W0b] : Fin 2 → L) j + (![W1a, W1b] : Fin 2 → L) j * S.y) rfl rfl
  exact T.ke_forward_cols hmon hdeg m hn hc hk A hTr hsq hdegA θ hθ ![W0a, W0b] ![W1a, W1b]
    (fun j ↦ by fin_cases j <;> assumption) (fun j ↦ by fin_cases j <;> assumption)
    (fun j ↦ by fin_cases j <;> assumption) hlogs _ _ ![γa, γb]
    (fun j ↦ by fin_cases j <;> assumption) (fun j ↦ by fin_cases j <;> assumption)
    B k l sI cc u hcd hu v hv heq

open Classical in
/-- **`keConicK` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = a t² + b t + c`, `t` an exponential level) is elementary exactly
when `b = true`. -/
theorem keConicK_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keConicK Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  unfold keConicK at hdec
  split at hdec
  swap
  · cases hdec
  rename_i c0 b0 a0 htrim
  split_ifs at hdec with hok
  split at hdec
  swap
  · cases hdec
  rename_i sc sa hsc hsa
  obtain rfl := Option.some.inj hdec
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.ke_lift hmon hdeg m hn hc A θ hθ hgen B k l hf 1 one_ne_zero
    exact TE.ke_forward_conicK hmon hdeg m hTEn hc hk A hsqc hdegpos a0 b0 c0 sc sa htrim hok
      hsc hsa θE hθE B k l sI c u hcd hu v hv heq
  · intro h
    have hκc : (conP0K Fc ks m b0 sc).1 ≠ 0 := by
      have hspec := T.conSideK_spec hmon hdeg m (by omega) hcm hTr.of_succ c0 sc hsc
      cases sc with
      | none => exact one_ne_zero
      | some w => exact hspec.1
    have hκa : (conPiK Fc ks m b0 sa).1 ≠ 0 := by
      have hspec := T.conSideK_spec hmon hdeg m (by omega) hcm hTr.of_succ a0 sa hsa
      cases sa with
      | none => exact one_ne_zero
      | some w => exact hspec.1
    exact (T.ke_backward_twoK m hTr A B k l θ hθ hA0 _ _ hκc hκa hspecA
      h).hasElementaryIntegral

/-- **`keDecideEvenK` is correct.** -/
theorem keDecideEvenK_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvenK Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  unfold keDecideEvenK at hdec
  split_ifs at hdec
  · exact T.keConicK_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec
  · exact T.keDecideEv0_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec

end MTower

end Curves.MT
