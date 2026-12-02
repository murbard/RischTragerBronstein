import RischTragerBronstein.Mixed.KEEvenG

/-!
# Square roots of even degree over an exponential level, without poles: a function with
different orders at the two points above `t = 0`

`θ² = A(t)`, `t` an exponential level, `A ∈ Fₘ[t]` squarefree of even degree with `A(0) ≠ 0`,
`P± = (0, ±β₀)`. `KEEvenG` asks that every function `z` without zero or pole at a finite place
with `t ≠ 0` has equal orders at `P±` (`EqOrd`). Here the opposite case: a function
`W₀ = p₁ + q₁ θ` **defined over the tower** with `p₁² − A q₁² = κ₁ t^{m₁}`, `m₁ > 0`,
`q₁(0) ≠ 0` is given. Its orders `(a, b)` at `P±` differ (`w0_ord`: one of them is `0` and the
other is not, by the values at the two points), and it has no other finite zero or pole. Then
for any `z` with orders `(r, s)`, `z^{a−b} W₀^{−(r−s)}` has equal orders at `P±`, so it is a
power of `t` times a Pell unit (`unit_of_eq`), and the units are the constants, or of rank one
over a given unit (`PellRank.unit_rank_one`): `LogsIn` with the two witnesses `W₀` and the unit
(`logsIn_w0_unit`), or `W₀` alone (`logsIn_w0_none`). No certificate is used for the first
step; when a unit is given none is used at all (the group of such functions modulo constants
has then its full rank 3: `t`, `W₀`, the unit).

`w0Find` (untrusted): the Pell unit of the reversed polynomial, read back. `w0OK`: the check.
`keDecideEvW`, **`keDecideEvW_correct`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open PellManin Classical

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

/-- **A function supported above `x = 0` with equal orders at the two points there is a power
of `x` times a Pell unit** (`unit_of_supp` for one function). -/
theorem unit_of_eq (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (z : C⟮S.x⟯⟮S.y⟯) (hz : z ≠ 0)
    (hgen : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      S.ordAt K z α β = 0)
    (hrs : S.ordAt K z 0 β₀ = S.ordAt K z 0 (-β₀)) :
    ∃ (s : ℤ) (p q : C[X]) (κ : C), κ ≠ 0 ∧
      (z : L) * S.x ^ (-s) = aeval S.x p + aeval S.x q * S.y ∧
      p * p - S.p * (q * q) = Polynomial.C κ := by
  set s := S.ordAt K z 0 (-β₀) with hs
  set y1 := z * S.xE ^ (-s) with hy1
  have hy10 : y1 ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ S.xE_ne)
  have h0 : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K y1 α β' = 0 := by
    intro α β' hv
    rw [S.ordAt_shift hn2 β₀ hp0 hβ₀ z hz (-s) hgen α β' hv, hrs, ← hs]
    split_ifs <;> omega
  obtain ⟨p, q, κ, hκ, hUe, hpell, -⟩ := S.pell_of_div_eq (K := K) hn2
    (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun a ↦ a.elim0) (fun j ↦ j.elim0)
    (fun j ↦ j.elim0) y1 hy10 (fun α β' hv ↦ by rw [h0 α β' hv]; simp)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hpell
  set φ := algebraMap C K with hφ
  set R : C[X] := p * p - S.p * (q * q) with hR
  have hRm : R.map φ = Polynomial.C κ := by
    rw [← hpell, hR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul]
  have hκ' : φ (R.coeff 0) = κ := by
    rw [← coeff_map, hRm, coeff_C_zero]
  have hRC : R = Polynomial.C (R.coeff 0) := by
    apply Polynomial.map_injective φ φ.injective
    rw [hRm, Polynomial.map_C, hκ']
  have hκ0' : R.coeff 0 ≠ 0 := fun h0 ↦ hκ (by rw [← hκ', h0, map_zero])
  have hy1L : ((y1 : C⟮S.x⟯⟮S.y⟯) : L) = aeval S.x p + aeval S.x q * S.y := by
    rw [hUe, IntermediateField.coe_add, IntermediateField.coe_mul, S.polyX_coe, S.polyX_coe,
      AdjoinSimple.coe_gen]
  have e1 : ((y1 : C⟮S.x⟯⟮S.y⟯) : L) = (z : L) * S.x ^ (-s) := by
    rw [hy1, IntermediateField.coe_mul, S.xE_zpow_coe]
  exact ⟨s, p, q, R.coeff 0, hκ0', by rw [← e1, hy1L], hRC⟩

/-- **The orders of `W₀ = p₁ + q₁ y`, `p₁² − p q₁² = κ₁ x^{m₁}`, `m₁ > 0`, `q₁(0) ≠ 0`**: no
zero or pole over `x ≠ 0`, and different orders at the two points `(0, ±β₀)`. -/
theorem w0_ord (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (p₁ q₁ : C[X]) (κ₁ : C) (hκ₁ : κ₁ ≠ 0) (m₁ : ℕ) (hm₁ : 0 < m₁)
    (hq1 : q₁.eval 0 ≠ 0)
    (hW : p₁ * p₁ - S.p * (q₁ * q₁) = Polynomial.C κ₁ * X ^ m₁) :
    S.elemW (wOf p₁ q₁) ≠ 0 ∧
    (∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      S.ordAt K (S.elemW (wOf p₁ q₁)) α β = 0) ∧
    S.ordAt K (S.elemW (wOf p₁ q₁)) 0 β₀ ≠ S.ordAt K (S.elemW (wOf p₁ q₁)) 0 (-β₀) := by
  have hq0 : q₁ ≠ 0 := fun h ↦ hq1 (by rw [h, eval_zero])
  have hne : ∀ q : C[X], q ≠ 0 → S.elemW (wOf p₁ q) ≠ 0 := fun q hq ↦
    S.elemW_ne_zero (wOf p₁ q) (fun h ↦ hq (by
      have := congrArg (fun W : C[X][X] ↦ W.coeff 1) h
      simpa [wOf] using this)) fun i hi ↦ wOf_coeff_ge p₁ q i (by omega)
  have hw := hne q₁ hq0
  have hwc := hne (-q₁) (neg_ne_zero.mpr hq0)
  have hyy : S.y * S.y = aeval S.x S.p := by rw [← pow_two, ← hn2]; exact S.hy
  have hP : Polynomial.C κ₁ * X ^ m₁ ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hκ₁) (pow_ne_zero _ X_ne_zero)
  have hprod : S.elemW (wOf p₁ q₁) * S.elemW (wOf p₁ (-q₁)) =
      S.polyX (Polynomial.C κ₁ * X ^ m₁) := by
    apply Subtype.ext
    rw [S.elemW_wOf hn2, S.elemW_wOf hn2, IntermediateField.coe_mul, IntermediateField.coe_add,
      IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
      S.polyX_coe, S.polyX_coe, S.polyX_coe, S.polyX_coe, AdjoinSimple.coe_gen, ← hW]
    simp only [map_sub, map_mul, map_neg]
    linear_combination (-(aeval S.x q₁ * aeval S.x q₁)) * hyy
  set φ := algebraMap C K with hφ
  refine ⟨hw, fun α β hv hα ↦ ?_, ?_⟩
  · have h1 : 0 ≤ S.ordAt K (S.elemW (wOf p₁ q₁)) α β :=
      S.elemW_integral (K := K) (wOf p₁ q₁) α β hv
    have h2 : 0 ≤ S.ordAt K (S.elemW (wOf p₁ (-q₁))) α β :=
      S.elemW_integral (K := K) (wOf p₁ (-q₁)) α β hv
    have h3 := S.ordAt_mul (K := K) hv hw hwc
    have hroot : ((Polynomial.C κ₁ * X ^ m₁).map φ).rootMultiplicity α = 0 := by
      apply rootMultiplicity_eq_zero
      rw [IsRoot.def, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero ((_root_.map_ne_zero _).mpr hκ₁) (pow_ne_zero _ hα)
    rw [hprod, S.ordAt_polyX _ hP α β hv, hroot, Nat.cast_zero, mul_zero] at h3
    omega
  · have hv0 : β₀ ^ S.n = (S.p.map φ).eval 0 := by rw [hn2, hp0, eval_zero_map]
    have hv0' : (-β₀) ^ S.n = (S.p.map φ).eval 0 := by rw [hn2, neg_sq, hp0, eval_zero_map]
    have i1 := S.one_le_ordAt_wOf_iff (K := K) hn2 p₁ q₁ 0 β₀ hβ₀ hv0 hw
    have i2 := S.one_le_ordAt_wOf_iff (K := K) hn2 p₁ q₁ 0 (-β₀) (neg_ne_zero.mpr hβ₀) hv0' hw
    rw [eval_zero_map, eval_zero_map] at i1 i2
    have hQ : φ (q₁.eval 0) ≠ 0 := (_root_.map_ne_zero _).mpr hq1
    have hN : φ (p₁.eval 0) * φ (p₁.eval 0) - β₀ ^ 2 * (φ (q₁.eval 0) * φ (q₁.eval 0)) = 0 := by
      have := congrArg (fun R : C[X] ↦ φ (R.eval 0)) hW
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, map_sub, map_mul,
        zero_pow hm₁.ne', mul_zero, map_zero] at this
      rw [hp0]; exact this
    have hfac : (φ (p₁.eval 0) + φ (q₁.eval 0) * β₀) *
        (φ (p₁.eval 0) + φ (q₁.eval 0) * (-β₀)) = 0 := by linear_combination hN
    rcases mul_eq_zero.mp hfac with h | h
    · have ha := i1.mpr h
      have hb : ¬ 1 ≤ S.ordAt K (S.elemW (wOf p₁ q₁)) 0 (-β₀) := fun hb ↦ by
        have h' := i2.mp hb
        have : (2 : K) * (φ (q₁.eval 0) * β₀) = 0 := by linear_combination h - h'
        exact (mul_ne_zero two_ne_zero (mul_ne_zero hQ hβ₀)) this
      omega
    · have hb := i2.mpr h
      have ha : ¬ 1 ≤ S.ordAt K (S.elemW (wOf p₁ q₁)) 0 β₀ := fun ha ↦ by
        have h' := i1.mp ha
        have : (2 : K) * (φ (q₁.eval 0) * β₀) = 0 := by linear_combination h' - h
        exact (mul_ne_zero two_ne_zero (mul_ne_zero hQ hβ₀)) this
      omega

/-- **`LogsIn` with a function `W₀` of different orders above `0`**, when the Pell units have
rank at most one over an element `U`. -/
theorem logsIn_w0_core (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (p₁ q₁ : C[X]) (κ₁ : C) (hκ₁ : κ₁ ≠ 0) (m₁ : ℕ) (hm₁ : 0 < m₁) (hq1 : q₁.eval 0 ≠ 0)
    (hW : p₁ * p₁ - S.p * (q₁ * q₁) = Polynomial.C κ₁ * X ^ m₁)
    (U : L) (hU0 : U ≠ 0)
    (hunits : ∀ (p q : C[X]) (κ : C), κ ≠ 0 → p * p - S.p * (q * q) = Polynomial.C κ →
      ∃ (n : ℕ) (k : ℤ) (c : C), 0 < n ∧ c ≠ 0 ∧
        (aeval S.x p + aeval S.x q * S.y) ^ n = algebraMap C L c * U ^ k)
    (W : Fin 2 → L) (hW0 : W 0 = aeval S.x p₁ + aeval S.x q₁ * S.y) (hW1 : W 1 = U) :
    S.LogsIn K W := by
  intro z hz hgen
  obtain ⟨hw, hwgen, hab⟩ := S.w0_ord (K := K) hn2 β₀ hp0 hβ₀ p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW
  set w := S.elemW (wOf p₁ q₁) with hwdef
  set a := S.ordAt K w 0 β₀ with ha
  set b := S.ordAt K w 0 (-β₀) with hb
  set r := S.ordAt K z 0 β₀ with hr
  set s := S.ordAt K z 0 (-β₀) with hs
  set f := z ^ (a - b) * w ^ (-(r - s)) with hf
  have hf0 : f ≠ 0 := mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ hw)
  have hford : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K f α β = (a - b) * S.ordAt K z α β + (-(r - s)) * S.ordAt K w α β := by
    intro α β hv
    rw [hf, S.ordAt_mul hv (zpow_ne_zero _ hz) (zpow_ne_zero _ hw), S.ordAt_zpow hv,
      S.ordAt_zpow hv]
  have hv0 : β₀ ^ S.n = (S.p.map (algebraMap C K)).eval 0 := by
    rw [hn2, hp0, eval_zero_map]
  have hv0' : (-β₀) ^ S.n = (S.p.map (algebraMap C K)).eval 0 := by
    rw [hn2, neg_sq, hp0, eval_zero_map]
  have hfgen : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      S.ordAt K f α β = 0 := by
    intro α β hv hα
    rw [hford α β hv, hgen α β hv hα, hwgen α β hv hα]; ring
  have hfeq : S.ordAt K f 0 β₀ = S.ordAt K f 0 (-β₀) := by
    rw [hford 0 β₀ hv0, hford 0 (-β₀) hv0', ← ha, ← hb, ← hr, ← hs]; ring
  obtain ⟨e, p, q, κ, hκ, hfL, hpell⟩ :=
    S.unit_of_eq (K := K) hn2 β₀ hp0 hβ₀ f hf0 hfgen hfeq
  obtain ⟨n, k, c, hn, hc, hpow⟩ := hunits p q κ hκ hpell
  rw [← hfL] at hpow
  have hzL0 : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  have hwL : ((w : C⟮S.x⟯⟮S.y⟯) : L) = W 0 := by
    rw [hW0, hwdef, S.elemW_wOf hn2, IntermediateField.coe_add, IntermediateField.coe_mul,
      S.polyX_coe, S.polyX_coe, AdjoinSimple.coe_gen]
  have hwL0 : W 0 ≠ 0 := by
    rw [← hwL]; exact fun h ↦ hw (Subtype.ext h)
  have hfc : ((f : C⟮S.x⟯⟮S.y⟯) : L) = (z : L) ^ (a - b) * W 0 ^ (-(r - s)) := by
    rw [hf, IntermediateField.coe_mul,
      show ((z ^ (a - b) : C⟮S.x⟯⟮S.y⟯) : L) = (z : L) ^ (a - b) from
        map_zpow₀ (C⟮S.x⟯⟮S.y⟯).val z _,
      show ((w ^ (-(r - s)) : C⟮S.x⟯⟮S.y⟯) : L) = ((w : C⟮S.x⟯⟮S.y⟯) : L) ^ (-(r - s)) from
        map_zpow₀ (C⟮S.x⟯⟮S.y⟯).val w _, hwL]
  rw [hfc] at hpow
  have hl := congrArg logDeriv hpow
  have hcL : algebraMap C L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [logDeriv_pow, logDeriv_mul (a := (z : L) ^ (a - b) * W 0 ^ (-(r - s))) (b := S.x ^ (-e))
      (mul_ne_zero (zpow_ne_zero _ hzL0) (zpow_ne_zero _ hwL0)) (zpow_ne_zero _ S.x_ne_zero),
    logDeriv_mul (a := (z : L) ^ (a - b)) (b := W 0 ^ (-(r - s))) (zpow_ne_zero _ hzL0)
      (zpow_ne_zero _ hwL0),
    logDeriv_mul (a := algebraMap C L c) (b := U ^ k) hcL (zpow_ne_zero _ hU0),
    (logDeriv_algebraMap c : logDeriv (algebraMap C L c) = _), logDeriv_zpow' _ hzL0,
    logDeriv_zpow' _ hwL0, logDeriv_zpow' _ S.x_ne_zero, logDeriv_zpow' _ hU0,
    S.logDeriv_x' η hx] at hl
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have habZ : a - b ≠ 0 := sub_ne_zero.mpr hab
  have habL : ((a : L) - (b : L)) ≠ 0 := by
    have : (((a - b : ℤ)) : L) ≠ 0 := Int.cast_ne_zero.mpr habZ
    simpa using this
  refine ⟨(logDeriv c / n + e * η) / ((a : C) - (b : C)),
    ![(((r - s : ℤ)) : ℚ) / (((a - b : ℤ)) : ℚ), (k : ℚ) / ((n : ℚ) * (((a - b : ℤ)) : ℚ))], ?_⟩
  rw [Fin.sum_univ_two, hW1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_add, map_sub, map_mul,
    map_intCast, map_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast]
  push_cast at hl ⊢
  field_simp
  linear_combination hl

/-- **`LogsIn` with `W₀` and a Pell unit** `U = p₀ + q₀ y`, `q₀ ≠ 0`: no certificate. -/
theorem logsIn_w0_unit (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (p₁ q₁ : C[X]) (κ₁ : C) (hκ₁ : κ₁ ≠ 0) (m₁ : ℕ) (hm₁ : 0 < m₁) (hq1 : q₁.eval 0 ≠ 0)
    (hW : p₁ * p₁ - S.p * (q₁ * q₁) = Polynomial.C κ₁ * X ^ m₁)
    (p₀ q₀ : C[X]) (κ₀ : C) (hκ₀ : κ₀ ≠ 0) (hq₀ : q₀ ≠ 0)
    (hU : p₀ * p₀ - S.p * (q₀ * q₀) = Polynomial.C κ₀)
    (W : Fin 2 → L) (hW0 : W 0 = aeval S.x p₁ + aeval S.x q₁ * S.y)
    (hW1 : W 1 = aeval S.x p₀ + aeval S.x q₀ * S.y) : S.LogsIn K W := by
  have hyy : S.y * S.y = aeval S.x S.p := by rw [← pow_two, ← hn2]; exact S.hy
  have hU0 : aeval S.x p₀ + aeval S.x q₀ * S.y ≠ 0 := by
    obtain ⟨n, k, c, hn, hc, hU0, -⟩ := PellRank.unit_rank_one (C := C) (L := L) (A := S.p)
      (x := S.x) (y := S.y) two_ne_zero S.hp hyy (p₀, q₀) (p₀, q₀) ⟨κ₀, hκ₀, hU⟩ hq₀
      ⟨κ₀, hκ₀, hU⟩
    simpa only [PellRank.ev] using hU0
  refine S.logsIn_w0_core (K := K) hn2 β₀ hp0 hβ₀ η hx p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW _ hU0
    (fun p q κ hκ hpell ↦ ?_) W hW0 hW1
  obtain ⟨n, k, c, hn, hc, -, hpow⟩ := PellRank.unit_rank_one (C := C) (L := L) (A := S.p)
    (x := S.x) (y := S.y) two_ne_zero S.hp hyy (p₀, q₀) (p, q) ⟨κ₀, hκ₀, hU⟩ hq₀
    ⟨κ, hκ, hpell⟩
  simp only [PellRank.ev] at hpow
  exact ⟨n, k, c, hn, hc, hpow⟩

/-- **`LogsIn` with `W₀` alone**: no Pell unit but the constants. -/
theorem logsIn_w0_none (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (p₁ q₁ : C[X]) (κ₁ : C) (hκ₁ : κ₁ ≠ 0) (m₁ : ℕ) (hm₁ : 0 < m₁) (hq1 : q₁.eval 0 ≠ 0)
    (hW : p₁ * p₁ - S.p * (q₁ * q₁) = Polynomial.C κ₁ * X ^ m₁)
    (hnu : ∀ (p q : C[X]) (κ : C), κ ≠ 0 → p * p - S.p * (q * q) = Polynomial.C κ → q = 0)
    (W : Fin 2 → L) (hW0 : W 0 = aeval S.x p₁ + aeval S.x q₁ * S.y) (hW1 : W 1 = 1) :
    S.LogsIn K W := by
  refine S.logsIn_w0_core (K := K) hn2 β₀ hp0 hβ₀ η hx p₁ q₁ κ₁ hκ₁ m₁ hm₁ hq1 hW 1 one_ne_zero
    (fun p q κ hκ hpell ↦ ?_) W hW0 hW1
  have hq := hnu p q κ hκ hpell
  subst hq
  obtain ⟨γ, hγ0, hp⟩ := PellRank.const_of_unit (A := S.p) (u := (p, 0))
    ⟨κ, hκ, by simpa [PellRank.nrm] using hpell⟩ rfl
  simp only at hp
  refine ⟨1, 0, γ, one_pos, hγ0, ?_⟩
  rw [hp, aeval_C, map_zero, zero_mul, add_zero, pow_one, zpow_zero, mul_one]

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section XPow

variable {α : Type*} (O : COps α)

/-- The code of `Xʲ`. -/
def xPowG : ℕ → GPoly α
  | 0 => [O.one]
  | j + 1 => O.zero :: xPowG j

lemma toPoly_xPowG {K : Type*} [Field K] [Differential K] (M : CField α K O) (j : ℕ) :
    GPoly.toPoly M (xPowG O j) = X ^ j := by
  induction j with
  | zero => simp [xPowG, M.sem_one]
  | succ j ih => simp [xPowG, M.sem_zero, ih, pow_succ, mul_comm]

end XPow

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The norm `p² − A q²`. -/
def nrmG (m : ℕ) (A p q : GPoly (LC m)) : GPoly (LC m) :=
  GPoly.sub (MO Fc ks m) (GPoly.mul (MO Fc ks m) p p)
    (GPoly.mul (MO Fc ks m) A (GPoly.mul (MO Fc ks m) q q))

/-- The checks on a proposed function `p + q θ` with different orders above `t = 0`:
`p² − A q² = c tʲ` with `c ≠ 0` in `Fₘ`, `j > 0`, and `q(0) ≠ 0`. -/
def w0OK (m : ℕ) (A p q : GPoly (LC m)) (j : ℕ) : Bool :=
  decide (0 < j) && !(MO Fc ks m).isZero ((nrmG Fc ks m A p q).getD j (MO Fc ks m).zero) &&
  !(MO Fc ks m).isZero (q.getD 0 (MO Fc ks m).zero) &&
  GPoly.isZero (MO Fc ks m) (GPoly.sub (MO Fc ks m) (nrmG Fc ks m A p q)
    (GPoly.smul (MO Fc ks m) ((nrmG Fc ks m A p q).getD j (MO Fc ks m).zero)
      (xPowG (MO Fc ks m) j)))

/-- A function with different orders above `t = 0` (untrusted): the Pell unit of the reversed
polynomial `t^{deg A} A(1/t)` found by `pellUnitFind`, read back (`p̃ + q̃ θ̃ ↦
t^{deg p̃} (p̃(1/t) + q̃(1/t) θ / t^{deg A/2})`). -/
def w0Find (m : ℕ) (A : GPoly (LC m)) : Option (GPoly (LC m) × GPoly (LC m)) :=
  (pellUnitFind Fc ks lv m (GPoly.trim (MO Fc ks m) A).reverse).map fun U ↦
    ((GPoly.trim (MO Fc ks m) U.1).reverse, (GPoly.trim (MO Fc ks m) U.2).reverse)

/-- **The decision without poles, even degree, `A(0) ≠ 0`, with a function of different orders
above `t = 0`** (proposed by `w0Find`, checked by `w0OK`): then a Pell unit (`pellUnitFind`,
checked) and the parametric Risch equation with the two columns, or no unit (`noUnitChk`) and
the parametric equation with the column of the function. -/
def keDecideEvW (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false then
    match w0Find Fc ks lv m A with
    | none => none
    | some W =>
      if w0OK Fc ks m A W.1 W.2 (degG (MO Fc ks m) (nrmG Fc ks m A W.1 W.2)) = true then
        match pellUnitFind Fc ks lv m A with
        | some U =>
          if unitOK Fc ks m A U.1 U.2 = true then
            some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
              [((B, denC Fc ks m k l A) : LC (m + 1)),
                normC Fc (m + 1) (logCol Fc ks m A W.1 W.2 (MO Fc ks m).one),
                normC Fc (m + 1) (logCol Fc ks m A U.1 U.2 (MO Fc ks m).one)]).any
              fun r ↦ decide (r.1.getD 0 0 ≠ 0))
          else none
        | none =>
          if noUnitChk Fc ks lv m A = true then
            some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
              [((B, denC Fc ks m k l A) : LC (m + 1)),
                normC Fc (m + 1) (logCol Fc ks m A W.1 W.2 (MO Fc ks m).one),
                normC Fc (m + 1) (logCol Fc ks m A [(MO Fc ks m).one] []
                  (MO Fc ks m).one)]).any
              fun r ↦ decide (r.1.getD 0 0 ≠ 0))
          else none
      else none
  else none

/-- `keDecideEvenG`, then `keDecideEvW` in degree at least 4. -/
def keDecideEvenW (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  match keDecideEvenG Fc ks lv m A B k l with
  | some b => some b
  | none => if degG (MO Fc ks m) A = 2 then none else keDecideEvW Fc ks lv m A B k l

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

/-- What `w0OK` certifies in a realization. -/
lemma w0OK_spec (m : ℕ) (hTm : T.Tr m) (A p q : GPoly (LC m)) (j : ℕ)
    (h : w0OK Fc ks m A p q j = true) :
    ∃ κ : T.F m, κ ≠ 0 ∧ 0 < j ∧ (GPoly.toPoly (T.MP m hTm) q).eval 0 ≠ 0 ∧
      GPoly.toPoly (T.MP m hTm) p * GPoly.toPoly (T.MP m hTm) p -
        GPoly.toPoly (T.MP m hTm) A *
          (GPoly.toPoly (T.MP m hTm) q * GPoly.toPoly (T.MP m hTm) q) =
        Polynomial.C κ * X ^ j := by
  simp only [w0OK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hj, hc⟩, hq⟩, hz⟩ := h
  have hz' := (GPoly.isZero_iff (T.MP m hTm) _).mp hz
  rw [GPoly.toPoly_sub, GPoly.toPoly_smul, toPoly_xPowG, nrmG, GPoly.toPoly_sub,
    GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mul] at hz'
  refine ⟨_, fun h0 ↦ ?_, hj, fun h0 ↦ ?_, sub_eq_zero.mp hz'⟩
  · rw [← (T.MP m hTm).isZero_iff] at h0
    rw [nrmG] at hc
    rw [h0] at hc; cases hc
  · rw [T.toPoly_eval_zero m hTm, ← (T.MP m hTm).isZero_iff] at h0
    rw [h0] at hq; cases hq

open Classical in
/-- **`keDecideEvW` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level) is elementary exactly when
`b = true`. -/
theorem keDecideEvW_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvW Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  unfold keDecideEvW at hdec
  by_cases ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false
  swap
  · rw [if_neg ha0] at hdec; cases hdec
  rw [if_pos ha0] at hdec
  split at hdec
  · cases hdec
  rename_i W hWf
  by_cases hwok : w0OK Fc ks m A W.1 W.2 (degG (MO Fc ks m) (nrmG Fc ks m A W.1 W.2)) = true
  swap
  · rw [if_neg hwok] at hdec; cases hdec
  rw [if_pos hwok] at hdec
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
    have ha0v : (TE.MP m hTmE).sem (A.getD 0 (MO Fc ks m).zero) ≠ 0 := fun h0 ↦ by
      rw [← (TE.MP m hTmE).isZero_iff] at h0; rw [h0] at ha0; exact Bool.noConfusion ha0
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
      obtain ⟨E, _, _, _, TE, θE, ι, sI, c, u, v, hTrE, hsq, hdegA, hθE, β₀, hTEn, hβ0, hβ₀,
        hcd, hu, hv, heq⟩ := lift hf
      have hTmE : TE.Tr m := hTrE.of_succ
      set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
      have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
      obtain ⟨κ₀, hκ₀, hq₀, hUn⟩ := TE.unitOK_spec m hTmE A U.1 U.2 hunit
      obtain ⟨κ₁, hκ₁, hj, hq1, hWn⟩ := TE.w0OK_spec m hTmE A W.1 W.2 _ hwok
      have hev : ∀ P : GPoly (LC m), TE.evP m P = aeval S.x (GPoly.toPoly (TE.MP m hTmE) P) :=
        fun P ↦ (TE.aeval_toPoly (TE.MP m hTmE) (TE.sem_MP m hTmE) P).symm
      have hPA : TE.evP m A = aeval S.x S.p := (TE.keS1_P m hTrE A hsq hdegA θE hθE).symm
      have hlogs := S.logsIn_w0_unit (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
        ((TE.val m g)′) (TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk)
        (GPoly.toPoly (TE.MP m hTmE) W.1) (GPoly.toPoly (TE.MP m hTmE) W.2) κ₁ hκ₁ _ hj hq1
        (by rw [hSp]; exact hWn)
        (GPoly.toPoly (TE.MP m hTmE) U.1) (GPoly.toPoly (TE.MP m hTmE) U.2) κ₀ hκ₀ hq₀
        (by rw [hSp]; exact hUn)
        (fun j : Fin 2 ↦ TE.evP m ((![W.1, U.1] : Fin 2 → GPoly (LC m)) j) +
          TE.evP m ((![W.2, U.2] : Fin 2 → GPoly (LC m)) j) * S.y)
        (by
          change TE.evP m W.1 + TE.evP m W.2 * S.y = _
          rw [hev, hev])
        (by
          change TE.evP m U.1 + TE.evP m U.2 * S.y = _
          rw [hev, hev])
      have hNa : TE.evP m W.1 ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A ≠ 0 := by
        have h := congrArg (aeval S.x) hWn
        rw [← hSp] at h
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, ← hev, ← hPA] at h
        have e : TE.evP m W.1 ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A =
            algebraMap (TE.F m) E κ₁ * S.x ^ (degG (MO Fc ks m) (nrmG Fc ks m A W.1 W.2)) := by
          linear_combination h
        rw [e]
        exact mul_ne_zero ((_root_.map_ne_zero _).mpr hκ₁) (pow_ne_zero _ S.x_ne_zero)
      have hNb : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A ≠ 0 := by
        have h := congrArg (aeval S.x) hUn
        rw [← hSp] at h
        simp only [map_sub, map_mul, aeval_C, ← hev, ← hPA] at h
        have e : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A =
            algebraMap (TE.F m) E κ₀ := by linear_combination h
        rw [e]
        exact (_root_.map_ne_zero _).mpr hκ₀
      exact TE.ke_forward_two hmon hdeg m hTEn hc hk A hTrE hsq hdegA θE hθE _ _ _ _ hNa hNb
        hlogs B k l sI c u hcd hu v hv heq
    · intro h
      exact (T.ke_backward_two m hTr A B k l θ hθ hA0 _ _ _ _ hspecA h).hasElementaryIntegral
  · -- no unit
    by_cases hnuc : noUnitChk Fc ks lv m A = true
    swap
    · rw [if_neg hnuc] at hdec; cases hdec
    rw [if_pos hnuc] at hdec
    obtain rfl := Option.some.inj hdec
    constructor
    · intro hf
      obtain ⟨E, _, _, _, TE, θE, ι, sI, c, u, v, hTrE, hsq, hdegA, hθE, β₀, hTEn, hβ0, hβ₀,
        hcd, hu, hv, heq⟩ := lift hf
      have MSE := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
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
        · rename_i hcs
          have hspec := TE.conSide_spec hmon hdeg m (by omega) hcm hTmE _ none hcs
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
      obtain ⟨κ₁, hκ₁, hj, hq1, hWn⟩ := TE.w0OK_spec m hTmE A W.1 W.2 _ hwok
      have hev : ∀ P : GPoly (LC m), TE.evP m P = aeval S.x (GPoly.toPoly (TE.MP m hTmE) P) :=
        fun P ↦ (TE.aeval_toPoly (TE.MP m hTmE) (TE.sem_MP m hTmE) P).symm
      have hW1 : TE.evP m [(MO Fc ks m).one] = 1 := by
        simp [evP, evPL, TE.ev_one_code m hTmE]
      have hWz : TE.evP m ([] : GPoly (LC m)) = 0 := by simp [evP, evPL]
      have hPA : TE.evP m A = aeval S.x S.p := (TE.keS1_P m hTrE A hsq hdegA θE hθE).symm
      have hlogs := S.logsIn_w0_none (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
        ((TE.val m g)′) (TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk)
        (GPoly.toPoly (TE.MP m hTmE) W.1) (GPoly.toPoly (TE.MP m hTmE) W.2) κ₁ hκ₁ _ hj hq1
        (by rw [hSp]; exact hWn) hnu
        (fun j : Fin 2 ↦ TE.evP m ((![W.1, [(MO Fc ks m).one]] : Fin 2 → GPoly (LC m)) j) +
          TE.evP m ((![W.2, []] : Fin 2 → GPoly (LC m)) j) * S.y)
        (by
          change TE.evP m W.1 + TE.evP m W.2 * S.y = _
          rw [hev, hev])
        (by
          change TE.evP m [(MO Fc ks m).one] + TE.evP m ([] : GPoly (LC m)) * S.y = 1
          rw [hW1, hWz]; ring)
      have hNa : TE.evP m W.1 ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A ≠ 0 := by
        have h := congrArg (aeval S.x) hWn
        rw [← hSp] at h
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, ← hev, ← hPA] at h
        have e : TE.evP m W.1 ^ 2 - TE.evP m W.2 ^ 2 * TE.evP m A =
            algebraMap (TE.F m) E κ₁ * S.x ^ (degG (MO Fc ks m) (nrmG Fc ks m A W.1 W.2)) := by
          linear_combination h
        rw [e]
        exact mul_ne_zero ((_root_.map_ne_zero _).mpr hκ₁) (pow_ne_zero _ S.x_ne_zero)
      have hNb : TE.evP m [(MO Fc ks m).one] ^ 2 -
          TE.evP m ([] : GPoly (LC m)) ^ 2 * TE.evP m A ≠ 0 := by
        rw [hW1, hWz]; norm_num
      exact TE.ke_forward_two hmon hdeg m hTEn hc hk A hTrE hsq hdegA θE hθE _ _ _ _ hNa hNb
        hlogs B k l sI c u hcd hu v hv heq
    · intro h
      exact (T.ke_backward_two m hTr A B k l θ hθ hA0 _ _ _ _ hspecA h).hasElementaryIntegral

/-- **`keDecideEvenW` is correct.** -/
theorem keDecideEvenW_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvenW Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  unfold keDecideEvenW at hdec
  split at hdec
  · rename_i b' hb'
    obtain rfl := Option.some.inj hdec
    exact T.keDecideEvenG_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l _ hb'
  · split_ifs at hdec
    exact T.keDecideEvW_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec

end MTower

end Curves.MT
