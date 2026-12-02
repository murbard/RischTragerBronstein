import RischTragerBronstein.Mixed.KEPell
import RischTragerBronstein.Mixed.KEEvenLogs
import RischTragerBronstein.Jacobian.HypDecideEvenK

/-!
# Square roots of even degree over an exponential level, without poles: the decision

`θ² = A(t)`, `t = tₘ` an exponential level of a certified tower, `A ∈ Fₘ[t]` squarefree of any
degree with `A(0) ≠ 0`, and the integrand `B(t) θ / (tᵏ Aˡ)` (no pole at a finite `t ≠ 0`).

* `MTower.ke_core_logs`: with `LogsIn` for a family `Wⱼ = W₀ⱼ + W₁ⱼ θ` (`ke_liouville_logs`), a
  Liouville form gives `a ∈ Fₘ₊₁` and constants `eⱼ` with
  `a′ + ½ (A′/A) a = B/(tᵏ Aˡ) + ∑ eⱼ colⱼ`, `colⱼ = logCol A W₀ⱼ W₁ⱼ 1` the odd part of
  `Wⱼ′/Wⱼ` divided by `θ`.
* `keDecideEv0` (any even or odd degree): when the Manin certificates at the point `0` pass for
  `A` and for the reversed polynomial (`kePellChkG`), there is no logarithm and the answer is
  the solvability of the Risch equation; **`keDecideEv0_correct`**.
* `keConic` (degree `2`, `A = a t² + b t + c`, `b² ≠ 4ac`): for each of `a`, `c`, `conSide`
  gives a square root in `Fₘ` (checked) or the proof that there is none in any realization (the
  equation `z′ + ½ (a′/a) z = 0` has no non-zero solution); the parametric Risch equation with
  the columns of `V₀ = θ − β − (b/(2β)) t` (when `c = β²`) and `V∞ = θ + s t + b/(2s)` (when
  `a = s²`); **`keConic_correct`**. No answer when a square root is a rational non-square times
  an element of `Fₘ` (e.g. `a = 2`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The Manin certificate for the one point `0`, reading it, with `g` coordinates of the
differential given: search `pellDFind` (untrusted), check `pellDChk`. -/
def kePellChkG (m : ℕ) (A : GPoly (LC m)) (g : ℕ) : Bool :=
  match pellDFind Fc ks m A g [(MO Fc ks m).zero] (MO Fc ks m).zero with
  | none => false
  | some p => pellDChk (MO Fc ks m) A g [(MO Fc ks m).zero] (MO Fc ks m).zero p.1 p.2

/-- **The decision without poles and without logarithms**: `A(0) ≠ 0`, the certificate at `0`
for `A` (no function with finite divisor `μ (P₊ − P₋)`) and for the reversed polynomial (no
Pell unit); then the solvability of `y′ + ½ (A′/A) y = B/(tᵏ Aˡ)`. -/
def keDecideEv0 (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false ∧
      kePellChkG Fc ks m A (degG (MO Fc ks m) A / 2) = true ∧
      kePellChkG Fc ks m (GPoly.trim (MO Fc ks m) A).reverse (degG (MO Fc ks m) A / 2) = true
  then
    some (rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) ((B, denC Fc ks m k l A) : LC (m + 1)))
  else none

/-- A rational square root. -/
def ratSqrt (q : ℚ) : Option ℚ :=
  let n := q.num.natAbs.sqrt
  let d := q.den.sqrt
  if 0 ≤ q.num ∧ n * n = q.num.natAbs ∧ d * d = q.den then some ((n : ℚ) / d) else none

/-- One side of the conic, for the coefficient `a` (leading or constant): `some (some s)` with
`s² = a`, `s ≠ 0` (checked; `s` a rational square root of `κ = z² a` over a non-zero solution
`z` of `z′ + ½ (a′/a) z = 0`); `some none` when that equation has no non-zero solution (then
`a` is not a square in any realization); `none` otherwise (`κ` not a rational square). -/
def conSide (m : ℕ) (a : LC m) : Option (Option (LC m)) :=
  match (prdeC Fc ks lv m (halfFr Fc ks m a) []).find? (fun r ↦ !(MO Fc ks m).isZero r.2) with
  | none => some none
  | some (_, z) =>
    (ratValC Fc ks m ((MO Fc ks m).mul ((MO Fc ks m).mul z z) a)).bind fun κ ↦
      (ratSqrt κ).bind fun r ↦
        let s := normC Fc m ((MO Fc ks m).mul (mcst Fc ks m r) ((MO Fc ks m).inv z))
        if (MO Fc ks m).isZero (subC (MO Fc ks m) ((MO Fc ks m).mul s s) a) = true ∧
            (MO Fc ks m).isZero s = false then some (some s) else none

/-- The polynomial `−(β + (b/(2β)) t)` of `V₀ = θ − β − (b/(2β)) t`. -/
def conW0 (m : ℕ) (b β : LC m) : GPoly (LC m) :=
  [(MO Fc ks m).neg β, (MO Fc ks m).neg ((MO Fc ks m).mul b
    ((MO Fc ks m).inv ((MO Fc ks m).mul (mcst Fc ks m 2) β)))]

/-- The polynomial `s t + b/(2s)` of `V∞ = θ + s t + b/(2s)`. -/
def conWi (m : ℕ) (b s : LC m) : GPoly (LC m) :=
  [(MO Fc ks m).mul b ((MO Fc ks m).inv ((MO Fc ks m).mul (mcst Fc ks m 2) s)), s]

/-- The witness `W₀ + W₁ θ` above `t = 0`: `V₀`, or `1` when there is none. -/
def conP0 (m : ℕ) (b : LC m) : Option (LC m) → GPoly (LC m) × GPoly (LC m)
  | some β => (conW0 Fc ks m b β, [(MO Fc ks m).one])
  | none => ([(MO Fc ks m).one], [])

/-- The witness `W₀ + W₁ θ` at infinity: `V∞`, or `1` when there is none. -/
def conPi (m : ℕ) (b : LC m) : Option (LC m) → GPoly (LC m) × GPoly (LC m)
  | some s => (conWi Fc ks m b s, [(MO Fc ks m).one])
  | none => ([(MO Fc ks m).one], [])

/-- The checks on the conic: `a ≠ 0`, `c ≠ 0`, `b² ≠ 4ac`. -/
def conOK (m : ℕ) (a b c : LC m) : Bool :=
  !(MO Fc ks m).isZero a && !(MO Fc ks m).isZero c &&
  !(MO Fc ks m).isZero (subC (MO Fc ks m) ((MO Fc ks m).mul b b)
    ((MO Fc ks m).mul (mcst Fc ks m 4) ((MO Fc ks m).mul a c)))

/-- **The decision without poles on a conic** `θ² = a t² + b t + c`: the parametric Risch
equation with the columns of the logarithms `V₀` (when `c` is a square in the tower) and `V∞`
(when `a` is). -/
def keConic (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  match GPoly.trim (MO Fc ks m) A with
  | [c, b, a] =>
    if conOK Fc ks m a b c = true then
      match conSide Fc ks lv m c, conSide Fc ks lv m a with
      | some sc, some sa =>
        some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
          [((B, denC Fc ks m k l A) : LC (m + 1)),
            normC Fc (m + 1) (logCol Fc ks m A (conP0 Fc ks m b sc).1 (conP0 Fc ks m b sc).2
              (MO Fc ks m).one),
            normC Fc (m + 1) (logCol Fc ks m A (conPi Fc ks m b sa).1 (conPi Fc ks m b sa).2
              (MO Fc ks m).one)]).any fun r ↦ decide (r.1.getD 0 0 ≠ 0))
      | _, _ => none
    else none
  | _ => none

/-- **The exponential-level decision without poles, any degree**: the conic when `deg A = 2`,
else the two certificates. -/
def keDecideEven (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if degG (MO Fc ks m) A = 2 then keConic Fc ks lv m A B k l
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

lemma keS1_y : (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).y = θ := by
  change θ * ((1 : T.F m) : L) = θ
  rw [IntermediateField.coe_one, mul_one]

lemma keS1_p : (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).p = GPoly.toPoly (T.MP m h.of_succ) A := by
  change Polynomial.C ((1 : T.F m) ^ 2) * GPoly.toPoly (T.MP m h.of_succ) A = _
  rw [one_pow, map_one, one_mul]

lemma keS1_P : aeval (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).x
    (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).p = T.evP m A := by
  rw [T.keS1_p m h A hsq hdeg θ hθ]
  exact T.aeval_toPoly (T.MP m h.of_succ) (T.sem_MP m h.of_succ) A

open Classical in
/-- **With `LogsIn`, a Liouville form gives a solution of the parametric Risch equation.** -/
theorem ke_core_logs (hM : T.MixHyp (m + 1)) (hmn : m < T.n) {g : LC m} (hk : ks m = .exp g)
    {k' : ℕ} (W0 W1 : Fin k' → GPoly (LC m))
    (hNm : ∀ j, T.evP m (W0 j) ^ 2 - T.evP m (W1 j) ^ 2 * T.evP m A ≠ 0)
    (hlogs : (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).LogsIn (AlgebraicClosure (T.F m))
      (fun j ↦ T.evP m (W0 j) + T.evP m (W1 j) * (T.keS m h A hsq hdeg θ hθ 1 one_ne_zero).y))
    (B : GPoly (LC m)) (k l : ℕ) {ι : Type*} (s : Finset ι) (c u : ι → L)
    (hcd : ∀ i ∈ s, (c i)′ = 0)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ = v′ + ∑ i ∈ s, c i * logDeriv (u i)) :
    ∃ a ∈ T.F (m + 1), ∃ e : Fin k' → L, (∀ j, (e j)′ = 0) ∧
      a′ + (1 / 2 : L) * logDeriv (T.evP m A) * a =
        T.evP m B / (T.ts m ^ k * T.evP m A ^ l) +
          ∑ j, e j * T.ev (m + 1) (logCol Fc ks m A (W0 j) (W1 j) (MO Fc ks m).one) := by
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
  have hmemx : ∀ P : GPoly (LC m), T.evP m P ∈ (T.F m)⟮S.x⟯ := fun P ↦ by
    letI := algebraAdjoinSimple (F := T.F m) S.x
    rw [← T.aeval_toPoly (T.MP m h.of_succ) (T.sem_MP m h.of_succ) P,
      show aeval (T.ts m) (GPoly.toPoly (T.MP m h.of_succ) P) =
        aeval S.x (GPoly.toPoly (T.MP m h.of_succ) P) from rfl,
      ← algebraMap_adjoinSimple (F := T.F m) S.x _]
    exact SetLike.coe_mem _
  have hx := T.keS_hx m h A hsq hdeg θ hθ 1 one_ne_zero hmn hk
  obtain ⟨a, ha, e, he, hae⟩ := S.ke_liouville_logs (K := AlgebraicClosure (T.F m)) rfl
    ((T.val m g)′) hx (fun c ↦ deriv_algebraMap c) (T.keS_good m hM hk) (T.keS_constC m)
    (fun j ↦ T.evP m (W0 j)) (fun j ↦ T.evP m (W1 j)) (fun j ↦ hmemx _) (fun j ↦ hmemx _)
    (fun j ↦ by rw [hP]; exact hNm j) hlogs b hb hbm hreg s c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, T.keS_mem m h A hsq hdeg θ hθ 1 one_ne_zero _ (hu i hi).2⟩) v
    (T.keS_mem m h A hsq hdeg θ hθ 1 one_ne_zero _ hv) heq'
  set Bf : Fin k' → L := fun j ↦
    (T.evP m (W0 j) * ((T.evP m (W1 j))′ + T.evP m (W1 j) *
      (aeval S.x (mapCoeffs S.p + Polynomial.C (T.val m g)′ * X * derivative S.p) /
        ((S.n : L) * aeval S.x S.p))) - (T.evP m (W0 j))′ * T.evP m (W1 j)) /
      (T.evP m (W0 j) ^ 2 - T.evP m (W1 j) ^ 2 * aeval S.x S.p) with hBf
  have hae' : b * S.y = (a * S.y)′ + ∑ j, algebraMap (T.F m) L (e j) * (Bf j * S.y) := hae
  have hPd : (T.evP m A)′ = aeval S.x (mapCoeffs S.p +
      Polynomial.C (T.val m g)′ * X * derivative S.p) := by
    rw [← hP]; exact S.deriv_aeval_xW _ hx S.p
  have hn : ((S.n : ℕ) : L) = 2 := by show ((2 : ℕ) : L) = 2; norm_num
  have hcol : ∀ j, T.ev (m + 1) (logCol Fc ks m A (W0 j) (W1 j) (MO Fc ks m).one) = Bf j := by
    intro j
    rw [T.ev_logCol m h, T.ev_one_code m h.of_succ, mul_one]
    simp only [hBf]
    rw [← hPd, hP, hn, show T.evP m (W0 j) * T.evP m (W0 j) - T.evP m (W1 j) * T.evP m (W1 j) *
      T.evP m A = T.evP m (W0 j) ^ 2 - T.evP m (W1 j) ^ 2 * T.evP m A by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine ⟨a, (T.mem_F_succ).mpr ha, fun j ↦ -algebraMap (T.F m) L (e j),
    fun j ↦ by rw [map_neg, he j, neg_zero], ?_⟩
  have h1 := deriv_mul_radical θ (T.evP m A) 2 two_pos hθ hA0 a 1
  simp only [pow_one] at h1
  rw [hby, hSy, h1] at hae'
  have hsum : ∑ j, algebraMap (T.F m) L (e j) * (Bf j * θ) =
      -(∑ j, -algebraMap (T.F m) L (e j) *
        T.ev (m + 1) (logCol Fc ks m A (W0 j) (W1 j) (MO Fc ks m).one)) * θ := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]; ring
  rw [hsum] at hae'
  apply mul_right_cancel₀ hθ0
  push_cast at hae' ⊢
  linear_combination (-1 : L) * hae'

include h hθ in
/-- **A logarithmic column times `θ` is elementary.** -/
theorem hcolPlain (hA0 : T.evP m A ≠ 0) (W0 W1 : GPoly (LC m)) (q : ℚ) :
    HasElementaryIntegralIn ((q : L) *
      (T.ev (m + 1) (logCol Fc ks m A W0 W1 (MO Fc ks m).one) * θ)) := by
  rw [T.ev_logCol m h, T.ev_one_code m h.of_succ, mul_one]
  set Pv := T.evP m A
  set W0v := T.evP m W0
  set W1v := T.evP m W1
  set rv := (1 / 2 : L) * (Pv′ * Pv⁻¹) with hrv
  by_cases hN : W0v * W0v - W1v * W1v * Pv = 0
  · rw [hN, inv_zero, mul_zero, zero_mul, mul_zero]
    have : (0 : L) = (0 : L)′ := by simp
    rw [this]; exact hasElementaryIntegralIn_deriv 0
  have hθd : θ′ = rv * θ := by
    have := deriv_mul_radical θ Pv 2 two_pos hθ hA0 1 1
    simp only [one_mul, pow_one, Derivation.map_one_eq_zero, zero_add] at this
    rw [this, hrv, Differential.logDeriv]; push_cast; ring
  have hNm : W0v ^ 2 - W1v ^ 2 * Pv ≠ 0 := by rw [pow_two, pow_two]; exact hN
  have := hei_colIn θ W0v W1v Pv rv hθ hθd hNm (q : L)
    (Tower.NestP.deriv_ratCastK (K := L) q)
  convert this using 1
  rw [show W0v * W0v - W1v * W1v * Pv = W0v ^ 2 - W1v ^ 2 * Pv by ring]
  simp only [div_eq_mul_inv]

end Core

open Classical in
/-- **Forward, no logarithm**: with the two certificates in the realization, a Liouville form
gives a solution of the Risch equation. -/
theorem ke_forward_ev0 (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false)
    (gg : ℕ) (hgg : degG (MO Fc ks m) A ≤ 2 * gg + 1) (hTm : T.Tr m)
    (hcert : PellManin.CertD (GPoly.toPoly (T.MP m hTm) A) gg [0] 0)
    (hcertR : PellManin.CertD (GPoly.toPoly (T.MP m hTm) (GPoly.trim (MO Fc ks m) A).reverse)
      gg [0] 0)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (c u : ι → L) (hcd : ∀ i ∈ sI, (c i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ = v′ + ∑ i ∈ sI, c i * logDeriv (u i)) :
    rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
      ((B, denC Fc ks m k l A) : LC (m + 1)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
  set a0 := A.getD 0 (MO Fc ks m).zero with ha0def
  set S := T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero with hS
  have hSp : S.p = GPoly.toPoly (T.MP m hTm) A := T.keS1_p m hTr A hsq hdegA θ hθ
  have hp0v : S.p.eval 0 = (T.MP m hTm).sem a0 := by
    rw [hSp, T.toPoly_eval_zero m hTm]
  have ha0v : (T.MP m hTm).sem a0 ≠ 0 := fun h0 ↦ by
    rw [← (T.MP m hTm).isZero_iff] at h0; rw [h0] at ha0; exact Bool.noConfusion ha0
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (T.F m) (AlgebraicClosure (T.F m)) (S.p.eval 0)) two_pos
  have hβ0 : β₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hβ₀
    have := (map_eq_zero_iff (algebraMap (T.F m) (AlgebraicClosure (T.F m)))
      (algebraMap (T.F m) (AlgebraicClosure (T.F m))).injective).mp hβ₀.symm
    rw [hp0v] at this
    exact ha0v this
  have hgS : S.p.natDegree ≤ 2 * gg + 1 := by rw [hSp, hdeg1]; exact hgg
  have hrev : GPoly.toPoly (T.MP m hTm) (GPoly.trim (MO Fc ks m) A).reverse =
      reflect S.p.natDegree S.p := by
    have hne : GPoly.toPoly (T.MP m hTm) A ≠ 0 := hsq.ne_zero
    have hlen := GPoly.length_trim (T.MP m hTm) (fun h0 ↦ hne
      ((GPoly.trim_eq_nil_iff (T.MP m hTm) A).mp h0))
    rw [hSp, MTower.gtoPoly_eq, List.map_reverse, Jac.toPoly_reverseK, ← MTower.gtoPoly_eq,
      GPoly.toPoly_trim, List.length_map]
    congr 1
    omega
  have hlogs := S.logsIn_of_certs (K := AlgebraicClosure (T.F m)) (fun c ↦ deriv_algebraMap c)
    rfl gg hgS β₀ (by rw [hβ₀]) hβ0 ((T.val m g)′)
    (T.keS_hx m hTr A hsq hdegA θ hθ 1 one_ne_zero (by omega) hk) (by rw [hSp]; exact hcert)
    (by rw [← hrev]; exact hcertR)
    (fun j : Fin 0 ↦ T.evP m ((fun j : Fin 0 ↦ ([] : GPoly (LC m))) j) +
      T.evP m ((fun j : Fin 0 ↦ ([] : GPoly (LC m))) j) * S.y)
  obtain ⟨aa, haa, e, -, hae⟩ := T.ke_core_logs m hTr A hsq hdegA θ hθ MS.hyp (by omega) hk
    (fun _ : Fin 0 ↦ []) (fun _ : Fin 0 ↦ []) (fun j ↦ j.elim0) hlogs B k l sI c u hcd hu v hv
    heq
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hae
  have hspec := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  refine (T.rdeOKFr_iff (m + 1) hTr _ hspec _).mp ⟨⟨aa, haa⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, T.sem_kpFr m hTr,
    T.sem_frac_code m hTr, T.evP_denC m hTm, ← hae]
  push_cast
  ring

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **`keDecideEv0` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level, any degree) is elementary exactly
when `b = true`. -/
theorem keDecideEv0_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEv0 Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  unfold keDecideEv0 at hdec
  split_ifs at hdec with hok
  obtain ⟨ha0, hchk, hchkR⟩ := hok
  obtain rfl := Option.some.inj hdec
  unfold kePellChkG at hchk hchkR
  split at hchk
  · cases hchk
  rename_i p hp
  split at hchkR
  · cases hchkR
  rename_i pR hpR
  constructor
  · intro hf
    obtain ⟨E, _, _, _, TE, θE, -, ι, sI, c, u, v, hTEn, hθE, -, -, hcd, hu, hv, heq⟩ :=
      T.ke_lift hmon hdeg m hn hc A θ hθ hgen B k l hf 1 one_ne_zero
    have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
    have hTmE : TE.Tr m := MSE.hyp.tr.of_succ
    have hcert := pellDChk_sound (TE.MP m hTmE) A _ _ _ p.1 p.2 hchk
    have hcertR := pellDChk_sound (TE.MP m hTmE) _ _ _ _ pR.1 pR.2 hchkR
    rw [List.map_cons, List.map_nil, (TE.MP m hTmE).sem_zero] at hcert hcertR
    exact TE.ke_forward_ev0 hmon hdeg m hTEn hc hk A hsqc hdegpos ha0 _ (by omega) hTmE
      hcert hcertR θE hθE B k l sI c u hcd hu v hv heq
  · intro h
    exact (T.ke_backward_plain m hTr A B k l θ hθ hA0 hspecA h).hasElementaryIntegral

/-- **A solution of the parametric equation with two logarithmic columns gives an
antiderivative.** -/
theorem ke_backward_two (m : ℕ) (hTr : T.Tr (m + 1))
    (A B : GPoly (LC m)) (k l : ℕ) (θ : L) (hθ : θ ^ 2 = T.evP m A) (hA0 : T.evP m A ≠ 0)
    (Wa Wa1 Wb Wb1 : GPoly (LC m))
    (hspec : RdeSpecK (algebraMap Cc (T.F (m + 1))) (T.MP (m + 1) hTr)
      ((T.MP (m + 1) hTr).sem (fCode (MO Fc ks (m + 1)) (kpFr Fc ks m 1 2 A)))
      (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)))
    (h : (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
      normC Fc (m + 1) (logCol Fc ks m A Wa Wa1 (MO Fc ks m).one),
      normC Fc (m + 1) (logCol Fc ks m A Wb Wb1 (MO Fc ks m).one)]).any
      (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true) :
    HasElementaryIntegralIn (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) := by
  obtain ⟨r, hr, hr0⟩ := List.any_eq_true.mp h
  have hq0 : r.1.getD 0 0 ≠ 0 := of_decide_eq_true hr0
  set cola := normC Fc (m + 1) (logCol Fc ks m A Wa Wa1 (MO Fc ks m).one) with hcola
  set colb := normC Fc (m + 1) (logCol Fc ks m A Wb Wb1 (MO Fc ks m).one) with hcolb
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
  rw [hcola, hcolb, T.ev_normC (m + 1) hTr, T.ev_normC (m + 1) hTr] at hsL
  set a : L := T.ev (m + 1) r.2
  set q0 : ℚ := r.1.getD 0 0
  set q1 : ℚ := r.1.getD 1 0
  set q2 : ℚ := r.1.getD 2 0
  set ca := T.ev (m + 1) (logCol Fc ks m A Wa Wa1 (MO Fc ks m).one)
  set cb := T.ev (m + 1) (logCol Fc ks m A Wb Wb1 (MO Fc ks m).one)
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
  exact (hasElementaryIntegralIn_deriv _).add
    ((T.hcolPlain m hTr A θ hθ hA0 Wa Wa1 (-q1 / q0)).add
      (T.hcolPlain m hTr A θ hθ hA0 Wb Wb1 (-q2 / q0)))

open Classical in
/-- **Forward with two logarithms**: under `LogsIn` for the two witnesses, a Liouville form gives
a solution of the parametric Risch equation with the coefficient of the integrand non-zero. -/
theorem ke_forward_two (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hTr : T.Tr (m + 1))
    (hsq : Squarefree (GPoly.toPoly (T.MP m hTr.of_succ) A))
    (hdegA : 0 < (GPoly.toPoly (T.MP m hTr.of_succ) A).natDegree)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (Wa Wa1 Wb Wb1 : GPoly (LC m))
    (hNa : T.evP m Wa ^ 2 - T.evP m Wa1 ^ 2 * T.evP m A ≠ 0)
    (hNb : T.evP m Wb ^ 2 - T.evP m Wb1 ^ 2 * T.evP m A ≠ 0)
    (hlogs : (T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero).LogsIn (AlgebraicClosure (T.F m))
      (fun j : Fin 2 ↦ T.evP m ((![Wa, Wb] : Fin 2 → GPoly (LC m)) j) +
        T.evP m ((![Wa1, Wb1] : Fin 2 → GPoly (LC m)) j) *
          (T.keS m hTr A hsq hdegA θ hθ 1 one_ne_zero).y))
    (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (cc u : ι → L) (hcd : ∀ i ∈ sI, (cc i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ =
      v′ + ∑ i ∈ sI, cc i * logDeriv (u i)) :
    (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
      normC Fc (m + 1) (logCol Fc ks m A Wa Wa1 (MO Fc ks m).one),
      normC Fc (m + 1) (logCol Fc ks m A Wb Wb1 (MO Fc ks m).one)]).any
        (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTm : T.Tr m := hTr.of_succ
  have hNm : ∀ j, T.evP m ((![Wa, Wb] : Fin 2 → GPoly (LC m)) j) ^ 2 -
      T.evP m ((![Wa1, Wb1] : Fin 2 → GPoly (LC m)) j) ^ 2 * T.evP m A ≠ 0 := by
    intro j
    fin_cases j
    · exact hNa
    · exact hNb
  obtain ⟨aa, haa, e, he, hae⟩ := T.ke_core_logs m hTr A hsq hdegA θ hθ MS.hyp (by omega) hk
    ![Wa, Wb] ![Wa1, Wb1] hNm hlogs B k l sI cc u hcd hu v hv heq
  rw [Fin.sum_univ_two] at hae
  change aa′ + (1 / 2 : L) * logDeriv (T.evP m A) * aa =
    T.evP m B / (T.ts m ^ k * T.evP m A ^ l) +
      (e 0 * T.ev (m + 1) (logCol Fc ks m A Wa Wa1 (MO Fc ks m).one) +
      e 1 * T.ev (m + 1) (logCol Fc ks m A Wb Wb1 (MO Fc ks m).one)) at hae
  obtain ⟨c0, hc0'⟩ := T.hconst (e 0) (he 0)
  obtain ⟨c1, hc1'⟩ := T.hconst (e 1) (he 1)
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  set rhs : LC (m + 1) := (B, denC Fc ks m k l A) with hrhs
  set col0 := normC Fc (m + 1) (logCol Fc ks m A Wa Wa1 (MO Fc ks m).one) with hcol0
  set coli := normC Fc (m + 1) (logCol Fc ks m A Wb Wb1 (MO Fc ks m).one) with hcoli
  obtain ⟨βl, hβl, -⟩ := hspecA.complete [rhs, col0, coli] [1, c0, c1] (fun i hi ↦ by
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
    rw [hcol0, hcoli, T.ev_normC (m + 1) hTr, T.ev_normC (m + 1) hTr]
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
  have hmem : (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [rhs, col0, coli]).getD kk
      ([], (MO Fc ks (m + 1)).zero) ∈
      prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [rhs, col0, coli] := by
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hkk)]
    exact List.getElem_mem _
  rw [hno _ hmem, map_zero, mul_zero]

/-- **What `conSide` certifies in a realization**: a square root, or none in the field. -/
theorem conSide_spec (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hmn : m ≤ T.n) (hcm : certC Fc ks lv m = true) (hTm : T.Tr m) (a : LC m)
    (r : Option (LC m)) (h : conSide Fc ks lv m a = some r) :
    match r with
    | some s => (T.MP m hTm).sem s * (T.MP m hTm).sem s = (T.MP m hTm).sem a ∧
        (T.MP m hTm).sem s ≠ 0
    | none => ∀ cc : T.F m, cc ≠ 0 → cc * cc ≠ (T.MP m hTm).sem a := by
  have MSm := T.mspecs hmon hdeg lv m hmn hcm
  unfold conSide at h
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
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with hok
    obtain rfl := Option.some.inj h
    obtain ⟨h1, h2⟩ := hok
    refine ⟨?_, fun h0 ↦ ?_⟩
    · have := ((T.MP m hTm).isZero_iff _).mp h1
      rw [subC, (T.MP m hTm).sem_add, (T.MP m hTm).sem_neg, (T.MP m hTm).sem_mul] at this
      linear_combination this
    · rw [← (T.MP m hTm).isZero_iff] at h0; rw [h0] at h2; exact Bool.noConfusion h2

open Classical PellConic in
/-- **Forward on a conic**: a Liouville form gives a solution of the parametric Risch equation
with the coefficient of the integrand non-zero. -/
theorem ke_forward_conic (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (a b c : LC m) (sc sa : Option (LC m))
    (htrim : GPoly.trim (MO Fc ks m) A = [c, b, a]) (hok : conOK Fc ks m a b c = true)
    (hsc : conSide Fc ks lv m c = some sc) (hsa : conSide Fc ks lv m a = some sa)
    (θ : L) (hθ : θ ^ 2 = T.evP m A) (B : GPoly (LC m)) (k l : ℕ) {ι : Type} (sI : Finset ι)
    (cc u : ι → L) (hcd : ∀ i ∈ sI, (cc i)′ = 0)
    (hu : ∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (v : L) (hv : v ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (heq : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ =
      v′ + ∑ i ∈ sI, cc i * logDeriv (u i)) :
    (prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A) [((B, denC Fc ks m k l A) : LC (m + 1)),
      normC Fc (m + 1) (logCol Fc ks m A (conP0 Fc ks m b sc).1 (conP0 Fc ks m b sc).2
        (MO Fc ks m).one),
      normC Fc (m + 1) (logCol Fc ks m A (conPi Fc ks m b sa).1 (conPi Fc ks m b sa).2
        (MO Fc ks m).one)]).any (fun r ↦ decide (r.1.getD 0 0 ≠ 0)) = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have hsq := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hdeg1 : (GPoly.toPoly (T.MP m hTm) A).natDegree = degG (MO Fc ks m) A :=
    (degG_eq (T.MP m hTm) A).symm
  have hdegA : 0 < (GPoly.toPoly (T.MP m hTm) A).natDegree := by rw [hdeg1]; exact hdegpos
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
  have h2c : M.sem (mcst Fc ks m 2) = ((2 : ℚ) : T.F m) := T.sem_mcst m hTm 2
  have hW1 : T.evP m [(MO Fc ks m).one] = 1 := by
    simp [evP, evPL, T.ev_one_code m hTm]
  have hWn : T.evP m ([] : GPoly (LC m)) = 0 := by simp [evP, evPL]
  have hPA : T.evP m A = aeval S.x (polA aF bF cF) := by
    rw [← hSp]; exact (T.keS1_P m hTr A hsq hdegA θ hθ).symm
  have hκi := Differential.SuperData.conic_hκi aF bF cF ha0 hdisc
  have hκ0 := Differential.SuperData.conic_hκ0 aF bF cF hc0 hdisc
  -- the side above `t = 0`
  have h0 : S.Side0 bF cF (T.evP m (conP0 Fc ks m b sc).1 + T.evP m (conP0 Fc ks m b sc).2 * S.y) ∧
      T.evP m (conP0 Fc ks m b sc).1 ^ 2 - T.evP m (conP0 Fc ks m b sc).2 ^ 2 * T.evP m A ≠ 0 := by
    have hspec := T.conSide_spec hmon hdeg m (by omega) hcm hTm c sc hsc
    cases sc with
    | none =>
      refine ⟨Or.inr ⟨fun β hβ ↦ hspec β (fun h0 ↦ hc0 (by rw [← hβ, h0, mul_zero])) hβ, ?_⟩, ?_⟩
      · simp only [conP0]; rw [hW1, hWn]; ring
      · simp only [conP0]; rw [hW1, hWn]; norm_num
    | some β =>
      obtain ⟨hβ, hβ0⟩ := hspec
      set βF := M.sem β with hβF
      have hW00 : T.evP m (conW0 Fc ks m b β) = -aeval S.x (polL bF βF) := by
        rw [hev, ← map_neg]
        congr 1
        have hc2 : M.sem ((MO Fc ks m).mul b ((MO Fc ks m).inv
            ((MO Fc ks m).mul (mcst Fc ks m 2) β))) = bF / (2 * βF) := by
          rw [M.sem_mul, M.sem_inv, M.sem_mul, h2c]; push_cast; rw [div_eq_mul_inv]
        simp only [conW0, GPoly.toPoly_cons, GPoly.toPoly_nil, polL, M.sem_neg, hc2]
        simp only [map_neg]
        ring
      refine ⟨Or.inl ⟨βF, hβ, hβ0, ?_⟩, ?_⟩
      · simp only [conP0]; rw [hW00, hW1]; ring
      · simp only [conP0]
        have h := congrArg (aeval S.x) (polL_sq aF bF cF βF hβ hβ0 two_ne_zero)
        rw [map_sub, map_mul, map_mul, aeval_C, map_pow, aeval_X] at h
        have e : T.evP m (conW0 Fc ks m b β) ^ 2 - T.evP m [(MO Fc ks m).one] ^ 2 * T.evP m A =
            algebraMap (T.F m) L (bF ^ 2 / (4 * cF) - aF) * S.x ^ 2 := by
          rw [hW00, hW1, hPA]
          linear_combination h
        rw [e]
        exact mul_ne_zero ((_root_.map_ne_zero _).mpr hκ0) (pow_ne_zero 2 S.x_ne_zero)
  -- the side at infinity
  have hi : S.SideI aF bF (T.evP m (conPi Fc ks m b sa).1 + T.evP m (conPi Fc ks m b sa).2 * S.y) ∧
      T.evP m (conPi Fc ks m b sa).1 ^ 2 - T.evP m (conPi Fc ks m b sa).2 ^ 2 * T.evP m A ≠ 0 := by
    have hspec := T.conSide_spec hmon hdeg m (by omega) hcm hTm a sa hsa
    cases sa with
    | none =>
      refine ⟨Or.inr ⟨fun s hs ↦ hspec s (fun h0 ↦ ha0 (by rw [← hs, h0, mul_zero])) hs, ?_⟩, ?_⟩
      · simp only [conPi]; rw [hW1, hWn]; ring
      · simp only [conPi]; rw [hW1, hWn]; norm_num
    | some s =>
      obtain ⟨hs, hs0⟩ := hspec
      set sF := M.sem s with hsF
      have hW0i : T.evP m (conWi Fc ks m b s) = aeval S.x (polP bF sF) := by
        rw [hev]
        congr 1
        have hc2 : M.sem ((MO Fc ks m).mul b ((MO Fc ks m).inv
            ((MO Fc ks m).mul (mcst Fc ks m 2) s))) = bF / (2 * sF) := by
          rw [M.sem_mul, M.sem_inv, M.sem_mul, h2c]; push_cast; rw [div_eq_mul_inv]
        simp only [conWi, GPoly.toPoly_cons, GPoly.toPoly_nil, polP, hc2]
        ring
      refine ⟨Or.inl ⟨sF, hs, hs0, ?_⟩, ?_⟩
      · simp only [conPi]; rw [hW0i, hW1]; ring
      · simp only [conPi]
        have h := congrArg (aeval S.x) (polP_sq aF bF cF sF hs hs0 two_ne_zero)
        rw [map_sub, map_mul, aeval_C] at h
        have e : T.evP m (conWi Fc ks m b s) ^ 2 - T.evP m [(MO Fc ks m).one] ^ 2 * T.evP m A =
            algebraMap (T.F m) L (bF ^ 2 / (4 * aF) - cF) := by
          rw [hW0i, hW1, hPA]
          linear_combination h
        rw [e]
        exact (_root_.map_ne_zero _).mpr hκi
  have hlogs := S.logsIn_conic_gen (K := AlgebraicClosure (T.F m)) rfl aF bF cF hSp ha0 hc0
    hdisc h0.1 hi.1 ((T.val m g)′) hx
    (fun j : Fin 2 ↦ T.evP m ((![(conP0 Fc ks m b sc).1, (conPi Fc ks m b sa).1] :
        Fin 2 → GPoly (LC m)) j) +
      T.evP m ((![(conP0 Fc ks m b sc).2, (conPi Fc ks m b sa).2] : Fin 2 → GPoly (LC m)) j) *
        S.y) rfl rfl
  exact T.ke_forward_two hmon hdeg m hn hc hk A hTr hsq hdegA θ hθ _ _ _ _ h0.2 hi.2 hlogs B k l
    sI cc u hcd hu v hv heq

open Classical in
/-- **`keConic` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = a t² + b t + c`, `t` an exponential level) is elementary exactly
when `b = true`. -/
theorem keConic_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keConic Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  unfold keConic at hdec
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
    exact TE.ke_forward_conic hmon hdeg m hTEn hc hk A hsqc hdegpos a0 b0 c0 sc sa htrim hok
      hsc hsa θE hθE B k l sI c u hcd hu v hv heq
  · intro h
    exact (T.ke_backward_two m hTr A B k l θ hθ hA0 _ _ _ _ hspecA h).hasElementaryIntegral

/-- **`keDecideEven` is correct.** -/
theorem keDecideEven_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEven Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  unfold keDecideEven at hdec
  split_ifs at hdec
  · exact T.keConic_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec
  · exact T.keDecideEv0_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec

end MTower

end Curves.MT
