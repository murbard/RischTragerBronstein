import RischTragerBronstein.Mixed.KEUnit
import RischTragerBronstein.Mixed.KEConicK

/-!
# Square roots of even degree over an exponential level, without poles: the general decision

`θ² = A(t)`, `t` an exponential level, `A ∈ Fₘ[t]` squarefree of even degree with `A(0) ≠ 0`,
the integrand `B(t) θ / (tᵏ Aˡ)`. A function `z` of `Fₘ(t, θ)` without zero or pole at a finite
place with `t ≠ 0` is described in two independent steps.

* **Equal orders at the two points `P±` above `t = 0`** (`EqOrd`): by the Manin certificate at
  the point `0` (`eqOrd_of_cert`, the first half of `logsIn_of_certs`), or with no certificate
  when `A(0)` is not a square in `Fₘ` (`eqOrd_of_nonsquare`: the square of `z t⁻ˢ` has the
  finite divisor `2n P±`, and Pell data with `n > 0` give `√A(0) = −p(0)/q(0) ∈ Fₘ`,
  `pell_of_div_eq`). The second covers the radicands that are even in `t`
  (`(t² + 1)² + x`), where a function with divisor `4(P₊ − P₋) + …` exists over the algebraic
  closure and the certificate cannot.
* Then `z t⁻ˢ` is a Pell unit (`unit_of_supp`), and **the units** are: none but the constants,
  by the certificate of the reversed polynomial (`no_unit_of_certR`) or because the leading
  coefficient of `A` is not a square in `Fₘ` (`nounit_of_lc`); or of rank one over a given unit
  (`PellRank.unit_rank_one`).

`logsIn_none_core`, `logsIn_unit_core`: `LogsIn` in the two cases. `keDecideEvG`: `A(0)` not a
square in any realization (`conSide`) or the certificate; then a unit by `pellUnitFind`
(checked) and the parametric Risch equation with its column, or no unit (`lc A` not a square in
any realization, or the certificate of the reversed polynomial) and the Risch equation.
**`keDecideEvG_correct`**; `keDecideEvenG` (the conic `keConicK` in degree 2),
**`keDecideEvenG_correct`**. It answers wherever `keDecideEv0` and `keDecideEvUF` do.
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

/-- Every function without zeros and poles over `x ≠ 0` has the same order at the two points
`(0, ±β₀)`. -/
def EqOrd (K : Type*) [Field K] [Algebra C K] [IsAlgClosed K] (β₀ : K) : Prop :=
  ∀ z : C⟮S.x⟯⟮S.y⟯, z ≠ 0 →
    (∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 → S.ordAt K z α β = 0) →
    S.ordAt K z 0 β₀ = S.ordAt K z 0 (-β₀)

/-- **Equal orders, by the Manin certificate at the point `0`.** -/
theorem eqOrd_of_cert (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1) (β₀ : K)
    (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0)) (hβ₀ : β₀ ≠ 0)
    (hcert : CertD S.p g [0] 0) : S.EqOrd K β₀ := by
  intro z hz hgen
  set r := S.ordAt K z 0 β₀ with hr
  set s := S.ordAt K z 0 (-β₀) with hs
  set y1 := z * S.xE ^ (-s) with hy1
  have hy10 : y1 ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ S.xE_ne)
  have hord := fun (α β : K) hv ↦ S.ordAt_shift hn2 β₀ hp0 hβ₀ z hz (-s) hgen α β hv
  simp only [← hr, ← hs] at hord
  have hvz : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K 0) := by
    rw [hp0, eval_map, eval₂_at_apply]
  by_contra hne
  set f := y1 ^ 2 * S.xE ^ (-(r - s)) with hf
  have hf0 : f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy10) (zpow_ne_zero _ S.xE_ne)
  have hfo : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K f α β' = if α = 0 then (if β' = β₀ then r - s else -(r - s)) else 0 := by
    intro α β' hv
    rw [hf, S.ordAt_mul hv (pow_ne_zero 2 hy10) (zpow_ne_zero _ S.xE_ne), S.ordAt_pow hv,
      S.ordAt_zpow hv, S.ordAt_xE α β' hv, hord α β' hv]
    by_cases hα : α = 0
    · subst hα
      rcases over_zero hn2 hp0 hv with rfl | rfl
      · simp [hβ₀]; ring
      · simp [neg_ne_self hβ₀, hβ₀]
    · simp [hα]
  have hfin : ∀ (N : ℕ) (σ : ℤ), (N : ℤ) = σ * (r - s) → (σ = 1 ∨ σ = -1) →
      ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      σ * (if α = 0 then (if β' = β₀ then r - s else -(r - s)) else 0) =
      ∑ j : Fin 1, (((fun _ : Fin 1 ↦ N) j : ℕ) : ℤ) *
        (if (α, β') = (algebraMap C K ((fun _ : Fin 1 ↦ (0 : C)) j), (fun _ : Fin 1 ↦ β₀) j)
          then 1 else if (α, β') = (algebraMap C K ((fun _ : Fin 1 ↦ (0 : C)) j),
            -(fun _ : Fin 1 ↦ β₀) j) then -1 else 0) := by
    intro N σ hN hσ α β' hv
    rw [Fin.sum_univ_one, map_zero, hN]
    by_cases hα : α = 0
    · subst hα
      rcases over_zero hn2 hp0 hv with rfl | rfl
      · simp
      · simp [neg_ne_self hβ₀] <;> ring
    · have h2 : ∀ b : K, (α, β') ≠ ((0 : K), b) := fun b h ↦ hα (congrArg Prod.fst h)
      simp [hα, h2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine S.no_div_multi_gen (K := K) hK hn2 g hg (fun _ : Fin 1 ↦ (0 : C)) (fun _ ↦ β₀)
      (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨hβ₀, hvz⟩) (fun _ ↦ (s - r).toNat) 0
      (by show 0 < (s - r).toNat; omega) (by simpa using hcert) f⁻¹ (inv_ne_zero hf0)
      (fun α β' hv ↦ ?_)
    rw [S.ordAt_inv hv, hfo α β' hv, ← hfin (s - r).toNat (-1) (by omega) (Or.inr rfl) α β' hv]
    ring
  · refine S.no_div_multi_gen (K := K) hK hn2 g hg (fun _ : Fin 1 ↦ (0 : C)) (fun _ ↦ β₀)
      (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨hβ₀, hvz⟩) (fun _ ↦ (r - s).toNat) 0
      (by show 0 < (r - s).toNat; omega) (by simpa using hcert) f hf0
      (fun α β' hv ↦ ?_)
    rw [hfo α β' hv, ← hfin (r - s).toNat 1 (by omega) (Or.inl rfl) α β' hv]
    ring

/-- **Equal orders when `p(0)` is not a square in `C`**: no certificate. -/
theorem eqOrd_of_nonsquare (hn2 : S.n = 2) (β₀ : K)
    (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0)) (hβ₀ : β₀ ≠ 0)
    (hns : ∀ cc : C, cc * cc ≠ S.p.eval 0) : S.EqOrd K β₀ := by
  intro z hz hgen
  have hσP : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval 0 := by rw [hp0, eval_zero_map]
  have hσM : (-β₀) ^ 2 = (S.p.map (algebraMap C K)).eval 0 := by rw [neg_sq, hσP]
  set r := S.ordAt K z 0 β₀ with hr
  set s' := S.ordAt K z 0 (-β₀) with hs'
  -- a function whose finite divisor is `2n` times one point above `0`: `n = 0`
  have core : ∀ (σ : K) (_ : σ ≠ 0) (_ : σ ^ 2 = (S.p.map (algebraMap C K)).eval 0) (n : ℕ)
      (U : C⟮S.x⟯⟮S.y⟯) (_ : U ≠ 0)
      (_ : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        S.ordAt K U α β' = if (α, β') = ((0 : K), σ) then ((2 * n : ℕ) : ℤ) else 0), n = 0 := by
    intro σ hσ0 hσ n U hU hord
    by_contra hn
    obtain ⟨p, q, κ, hκ, hUe, hpell, hpt⟩ := S.pell_of_div_eq (K := K) hn2
      (fun _ : Fin 1 ↦ (0 : K)) (fun _ ↦ σ) (fun a b _ ↦ Subsingleton.elim a b)
      (fun _ ↦ ⟨hσ0, hσ⟩) (fun _ ↦ n) U hU (fun α β' hv ↦ by
        rw [hord α β' hv, Fin.sum_univ_one]
        split_ifs <;> simp)
    have hpt0 := hpt 0 (Nat.pos_of_ne_zero hn)
    simp only [eval_zero_map] at hpt0
    obtain ⟨hq0, hpq⟩ := hpt0
    have hq0' : q.eval 0 ≠ 0 := fun h ↦ hq0 (by rw [h, map_zero])
    apply hns (-(p.eval 0) / q.eval 0)
    apply (algebraMap C K).injective
    have hσe : σ = algebraMap C K (-(p.eval 0) / q.eval 0) := by
      rw [map_div₀, map_neg, eq_div_iff hq0]
      linear_combination hpq
    rw [map_mul, ← hσe, ← pow_two, hσ, eval_zero_map]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `r < s'`: the point `(0, −β₀)`
    have := core (-β₀) (neg_ne_zero.mpr hβ₀) hσM (s' - r).toNat
      ((z * S.xE ^ (-r)) ^ 2) (pow_ne_zero 2 (mul_ne_zero hz (zpow_ne_zero _ S.xE_ne))) (by
      intro α β' hv
      rw [S.ordAt_pow hv, S.ordAt_shift hn2 β₀ hp0 hβ₀ z hz (-r) hgen α β' hv, ← hr, ← hs']
      have hN : (((2 * (s' - r).toNat : ℕ)) : ℤ) = 2 * (s' - r) := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]
      rw [hN]
      by_cases hα : α = 0
      · subst hα
        rcases over_zero hn2 hp0 hv with rfl | rfl
        · simp [(neg_ne_self hβ₀).symm] <;> ring
        · simp [neg_ne_self hβ₀] <;> ring
      · have h2 : ∀ b' : K, (α, β') ≠ ((0 : K), b') := fun b' h ↦ hα (congrArg Prod.fst h)
        simp [hα, h2])
    omega
  · have := core β₀ hβ₀ hσP (r - s').toNat ((z * S.xE ^ (-s')) ^ 2)
      (pow_ne_zero 2 (mul_ne_zero hz (zpow_ne_zero _ S.xE_ne))) (by
      intro α β' hv
      rw [S.ordAt_pow hv, S.ordAt_shift hn2 β₀ hp0 hβ₀ z hz (-s') hgen α β' hv, ← hr, ← hs']
      have hN : (((2 * (r - s').toNat : ℕ)) : ℤ) = 2 * (r - s') := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]
      rw [hN]
      by_cases hα : α = 0
      · subst hα
        rcases over_zero hn2 hp0 hv with rfl | rfl
        · simp <;> ring
        · simp [neg_ne_self hβ₀] <;> ring
      · have h2 : ∀ b' : K, (α, β') ≠ ((0 : K), b') := fun b' h ↦ hα (congrArg Prod.fst h)
        simp [hα, h2])
    omega

/-- **With equal orders above `0`, a function supported there is a power of `x` times a Pell
unit.** -/
theorem unit_of_supp (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (heq : S.EqOrd K β₀) (z : C⟮S.x⟯⟮S.y⟯) (hz : z ≠ 0)
    (hgen : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      S.ordAt K z α β = 0) :
    ∃ (s : ℤ) (p q : C[X]) (κ : C), κ ≠ 0 ∧
      (z : L) * S.x ^ (-s) = aeval S.x p + aeval S.x q * S.y ∧
      p * p - S.p * (q * q) = Polynomial.C κ := by
  have hrs := heq z hz hgen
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

/-- **`LogsIn` with no logarithm**: equal orders above `0` and no Pell unit. -/
theorem logsIn_none_core (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (heq : S.EqOrd K β₀)
    (hnu : ∀ (p q : C[X]) (κ : C), κ ≠ 0 → p * p - S.p * (q * q) = Polynomial.C κ → q = 0)
    (W : Fin 0 → L) : S.LogsIn K W := by
  intro z hz hgen
  obtain ⟨s, p, q, κ, hκ, hzL, hpell⟩ := S.unit_of_supp (K := K) hn2 β₀ hp0 hβ₀ heq z hz hgen
  have hq := hnu p q κ hκ hpell
  subst hq
  obtain ⟨γ, hγ0, hp⟩ := PellRank.const_of_unit (A := S.p) (u := (p, 0))
    ⟨κ, hκ, by simpa [PellRank.nrm] using hpell⟩ rfl
  simp only at hp
  rw [hp, aeval_C, map_zero, zero_mul, add_zero] at hzL
  have hzL' : (z : L) = algebraMap C L γ * S.x ^ s := by
    rw [← hzL, mul_assoc, ← zpow_add₀ S.x_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨logDeriv γ + s * η, fun _ ↦ 0, ?_⟩
  rw [hzL', logDeriv_mul (a := algebraMap C L γ) (b := S.x ^ s)
    ((_root_.map_ne_zero _).mpr hγ0) (zpow_ne_zero _ S.x_ne_zero),
    logDeriv_algebraMap, logDeriv_zpow' _ S.x_ne_zero, S.logDeriv_x' η hx, map_add,
    map_mul, map_intCast]
  simp

/-- **`LogsIn` with the logarithm of a Pell unit**: equal orders above `0` and a unit
`U = p₀ + q₀ y`, `q₀ ≠ 0`. -/
theorem logsIn_unit_core (hn2 : S.n = 2) (β₀ : K) (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0))
    (hβ₀ : β₀ ≠ 0) (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (heq : S.EqOrd K β₀)
    (p₀ q₀ : C[X]) (κ₀ : C) (hκ₀ : κ₀ ≠ 0) (hq₀ : q₀ ≠ 0)
    (hU : p₀ * p₀ - S.p * (q₀ * q₀) = Polynomial.C κ₀)
    (W : Fin 2 → L) (hW0 : W 0 = aeval S.x p₀ + aeval S.x q₀ * S.y) (hW1 : W 1 = 1) :
    S.LogsIn K W := by
  intro z hz hgen
  obtain ⟨s, p, q, κ, hκ, hzL, hpell⟩ := S.unit_of_supp (K := K) hn2 β₀ hp0 hβ₀ heq z hz hgen
  have hyy : S.y * S.y = aeval S.x S.p := by rw [← pow_two, ← hn2]; exact S.hy
  obtain ⟨n, k, c, hn, hc, hU0, hpow⟩ := PellRank.unit_rank_one (C := C) (L := L) (A := S.p)
    (x := S.x) (y := S.y) two_ne_zero S.hp hyy (p₀, q₀) (p, q) ⟨κ₀, hκ₀, hU⟩ hq₀
    ⟨κ, hκ, hpell⟩
  simp only [PellRank.ev] at hpow hU0
  rw [← hzL] at hpow
  have hzL0 : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  have hl := congrArg logDeriv hpow
  have hcL : algebraMap C L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [logDeriv_pow, logDeriv_mul (a := (z : L)) (b := S.x ^ (-s)) hzL0
      (zpow_ne_zero _ S.x_ne_zero),
    logDeriv_mul (a := algebraMap C L c) (b := (aeval S.x p₀ + aeval S.x q₀ * S.y) ^ k) hcL
      (zpow_ne_zero _ hU0),
    (logDeriv_algebraMap c : logDeriv (algebraMap C L c) = _), logDeriv_zpow' _ S.x_ne_zero,
    logDeriv_zpow' _ hU0, S.logDeriv_x' η hx] at hl
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨logDeriv c / n + s * η, ![(k : ℚ) / n, 0], ?_⟩
  rw [Fin.sum_univ_two, hW0, hW1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_add, map_mul, map_intCast,
    map_natCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_zero, zero_mul,
    add_zero]
  push_cast at hl ⊢
  field_simp
  linear_combination hl

/-- **No Pell unit when the leading coefficient is not a square in `C`.** -/
theorem nounit_of_lc (hns : ∀ cc : C, cc * cc ≠ S.p.leadingCoeff) (p q : C[X]) (κ : C)
    (hκ : κ ≠ 0) (hpell : p * p - S.p * (q * q) = Polynomial.C κ) : q = 0 := by
  by_contra hq
  obtain ⟨-, -, hl⟩ := PellRank.unit_deg (A := S.p) (u := (p, q)) S.hp ⟨κ, hκ, hpell⟩ hq
  simp only at hl
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  apply hns (p.leadingCoeff / q.leadingCoeff)
  rw [div_mul_div_comm, hl]
  field_simp

/-- **No Pell unit, by the Manin certificate of the reversed polynomial** (over `C`). -/
theorem nounit_of_certR (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′) (g : ℕ)
    (hg : S.p.natDegree ≤ 2 * g + 1)
    (hcertR : CertD (reflect S.p.natDegree S.p) g [0] 0) (p q : C[X]) (κ : C)
    (hκ : κ ≠ 0) (hpell : p * p - S.p * (q * q) = Polynomial.C κ) : q = 0 := by
  have h := congrArg (Polynomial.map (algebraMap C K)) hpell
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C] at h
  have hq := no_unit_of_certR (K := K) hK S.p S.hp g hg hcertR _ _ _
    ((_root_.map_ne_zero _).mpr hκ) h
  exact (Polynomial.map_eq_zero _).mp hq

end SuperData

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

universe u

section Check

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- Equal orders above `t = 0`: `A(0)` is not a square in any realization (`conSide`), or the
Manin certificate at the point `0`. -/
def eqOrdChk (m : ℕ) (A : GPoly (LC m)) : Bool :=
  match conSide Fc ks lv m (A.getD 0 (MO Fc ks m).zero) with
  | some none => true
  | _ => kePellChkG Fc ks m A (degG (MO Fc ks m) A / 2)

/-- No Pell unit: the leading coefficient of `A` is not a square in any realization, or the
Manin certificate of the reversed polynomial. -/
def noUnitChk (m : ℕ) (A : GPoly (LC m)) : Bool :=
  match conSide Fc ks lv m ((GPoly.trim (MO Fc ks m) A).reverse.getD 0 (MO Fc ks m).zero) with
  | some none => true
  | _ => kePellChkG Fc ks m (GPoly.trim (MO Fc ks m) A).reverse (degG (MO Fc ks m) A / 2)

/-- **The decision without poles, even degree, `A(0) ≠ 0`**: equal orders above `t = 0`; then a
Pell unit (proposed by `pellUnitFind`, checked) and the parametric Risch equation with its
column, or no unit and the Risch equation. -/
def keDecideEvG (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false ∧
      eqOrdChk Fc ks lv m A = true then
    match pellUnitFind Fc ks lv m A with
    | some U =>
      if unitOK Fc ks m A U.1 U.2 = true then
        some ((prdeC Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
          [((B, denC Fc ks m k l A) : LC (m + 1)),
            normC Fc (m + 1) (logCol Fc ks m A U.1 U.2 (MO Fc ks m).one),
            normC Fc (m + 1) (logCol Fc ks m A [(MO Fc ks m).one] [] (MO Fc ks m).one)]).any
          fun r ↦ decide (r.1.getD 0 0 ≠ 0))
      else none
    | none =>
      if noUnitChk Fc ks lv m A = true then
        some (rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m 1 2 A)
          ((B, denC Fc ks m k l A) : LC (m + 1)))
      else none
  else none

/-- **The exponential-level decision without poles, any even degree**: the conic `keConicK`
when `deg A = 2`, else `keDecideEvG`. -/
def keDecideEvenG (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if degG (MO Fc ks m) A = 2 then keConicK Fc ks lv m A B k l
  else keDecideEvG Fc ks lv m A B k l

end Check

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

variable [Fact (Irreducible (toPoly (fKc Fc)))]

open Classical in
/-- **`keDecideEvG` is correct**: whenever it answers `some b`, the integral of
`B(t) θ / (tᵏ Aˡ)` (`θ² = A(t)`, `t` an exponential level) is elementary exactly when
`b = true`. -/
theorem keDecideEvG_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvG Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hspecA := MS.rde _ (T.kpFr_ok m hTr 1 2 A)
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  unfold keDecideEvG at hdec
  by_cases hok : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false ∧
      eqOrdChk Fc ks lv m A = true
  swap
  · rw [if_neg hok] at hdec; cases hdec
  rw [if_pos hok] at hdec
  obtain ⟨ha0, heqc⟩ := hok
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
        (TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero).EqOrd (AlgebraicClosure (TE.F m)) β₀ ∧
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
    have hgS : S.p.natDegree ≤ 2 * (degG (MO Fc ks m) A / 2) + 1 := by
      rw [hSp, hdeg1]; omega
    have hEq : S.EqOrd (AlgebraicClosure (TE.F m)) β₀ := by
      unfold eqOrdChk at heqc
      split at heqc
      · rename_i hcs
        have hspec := TE.conSide_spec hmon hdeg m (by omega) hcm hTmE _ none hcs
        refine S.eqOrd_of_nonsquare (K := AlgebraicClosure (TE.F m)) rfl β₀ (by rw [hβ₀]) hβ0
          fun cc hcc ↦ ?_
        rw [hp0v] at hcc
        exact hspec cc (fun h0 ↦ ha0v (by rw [← hcc, h0, mul_zero])) hcc
      · unfold kePellChkG at heqc
        split at heqc
        · cases heqc
        rename_i pc hpc
        have hcert := pellDChk_sound (TE.MP m hTmE) A _ _ _ pc.1 pc.2 heqc
        rw [List.map_cons, List.map_nil, (TE.MP m hTmE).sem_zero] at hcert
        exact S.eqOrd_of_cert (K := AlgebraicClosure (TE.F m)) (fun c ↦ deriv_algebraMap c) rfl
          _ hgS β₀ (by rw [hβ₀]) hβ0 (by rw [hSp]; exact hcert)
    exact ⟨E, _, _, _, TE, θE, ι, sI, c, u, v, hTrE, hsq, hdegA, hθE, β₀, hTEn, hβ0,
      by rw [hβ₀], hEq, hcd, hu, hv, heq⟩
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
        hEq, hcd, hu, hv, heq⟩ := lift hf
      have hTmE : TE.Tr m := hTrE.of_succ
      set S := TE.keS m hTrE A hsq hdegA θE hθE 1 one_ne_zero with hS
      have hSp : S.p = GPoly.toPoly (TE.MP m hTmE) A := TE.keS1_p m hTrE A hsq hdegA θE hθE
      obtain ⟨κ₀, hκ₀, hq₀, hUn⟩ := TE.unitOK_spec m hTmE A U.1 U.2 hunit
      have hev : ∀ P : GPoly (LC m), TE.evP m P = aeval S.x (GPoly.toPoly (TE.MP m hTmE) P) :=
        fun P ↦ (TE.aeval_toPoly (TE.MP m hTmE) (TE.sem_MP m hTmE) P).symm
      have hW1 : TE.evP m [(MO Fc ks m).one] = 1 := by
        simp [evP, evPL, TE.ev_one_code m hTmE]
      have hWn : TE.evP m ([] : GPoly (LC m)) = 0 := by simp [evP, evPL]
      have hPA : TE.evP m A = aeval S.x S.p := (TE.keS1_P m hTrE A hsq hdegA θE hθE).symm
      have hlogs := S.logsIn_unit_core (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
        ((TE.val m g)′) (TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk) hEq
        (GPoly.toPoly (TE.MP m hTmE) U.1) (GPoly.toPoly (TE.MP m hTmE) U.2) κ₀ hκ₀ hq₀
        (by rw [hSp]; exact hUn)
        (fun j : Fin 2 ↦ TE.evP m ((![U.1, [(MO Fc ks m).one]] : Fin 2 → GPoly (LC m)) j) +
          TE.evP m ((![U.2, []] : Fin 2 → GPoly (LC m)) j) * S.y)
        (by
          change TE.evP m U.1 + TE.evP m U.2 * S.y = _
          rw [hev, hev])
        (by
          change TE.evP m [(MO Fc ks m).one] + TE.evP m ([] : GPoly (LC m)) * S.y = 1
          rw [hW1, hWn]; ring)
      have hNa : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A ≠ 0 := by
        have h := congrArg (aeval S.x) hUn
        rw [← hSp] at h
        simp only [map_sub, map_mul, aeval_C, ← hev, ← hPA] at h
        have e : TE.evP m U.1 ^ 2 - TE.evP m U.2 ^ 2 * TE.evP m A =
            algebraMap (TE.F m) E κ₀ := by linear_combination h
        rw [e]
        exact (_root_.map_ne_zero _).mpr hκ₀
      have hNb : TE.evP m [(MO Fc ks m).one] ^ 2 -
          TE.evP m ([] : GPoly (LC m)) ^ 2 * TE.evP m A ≠ 0 := by
        rw [hW1, hWn]; norm_num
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
        hEq, hcd, hu, hv, heq⟩ := lift hf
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
      have hlogs := S.logsIn_none_core (K := AlgebraicClosure (TE.F m)) rfl β₀ hβ₀ hβ0
        ((TE.val m g)′) (TE.keS_hx m hTrE A hsq hdegA θE hθE 1 one_ne_zero (by omega) hk) hEq
        hnu
        (fun j : Fin 0 ↦ TE.evP m ((fun j : Fin 0 ↦ ([] : GPoly (LC m))) j) +
          TE.evP m ((fun j : Fin 0 ↦ ([] : GPoly (LC m))) j) * S.y)
      obtain ⟨aa, haa, e, -, hae⟩ := TE.ke_core_logs m hTrE A hsq hdegA θE hθE MSE.hyp
        (by omega) hk (fun _ : Fin 0 ↦ []) (fun _ : Fin 0 ↦ []) (fun j ↦ j.elim0) hlogs B k l
        sI c u hcd hu v hv heq
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hae
      have hspec := MSE.rde _ (TE.kpFr_ok m hTrE 1 2 A)
      refine (TE.rdeOKFr_iff (m + 1) hTrE _ hspec _).mp ⟨⟨aa, haa⟩, Subtype.ext ?_⟩
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv,
        TE.sem_kpFr m hTrE, TE.sem_frac_code m hTrE, TE.evP_denC m hTmE, ← hae]
      push_cast
      ring
    · intro h
      exact (T.ke_backward_plain m hTr A B k l θ hθ hA0 hspecA h).hasElementaryIntegral

/-- **`keDecideEvenG` is correct.** -/
theorem keDecideEvenG_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ 2 = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : keDecideEvenG Fc ks lv m A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ) ↔ b = true := by
  unfold keDecideEvenG at hdec
  split_ifs at hdec
  · exact T.keConicK_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec
  · exact T.keDecideEvG_correct hmon hdeg m hn hc hk A hsqc hdegpos θ hθ hgen B k l b hdec

end MTower

end Curves.MT
