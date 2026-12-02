import RischTragerBronstein.Mixed.KEEvenCore
import RischTragerBronstein.Mixed.PellConic

/-!
# The functions supported above `x = 0` and at infinity, `y² = p(x)` of even degree

Two cases in which the hypothesis `LogsIn` of `ke_liouville_logs` is proved.

* **`logsIn_of_certs`** (any genus, no unit): with a Manin certificate `CertD p g [0] 0` (no
  function has the finite divisor `μ (P₊ − P₋)`, `μ ≠ 0`, the orders at infinity free:
  `no_div_multi_gen`) and the same certificate for the reversed polynomial `X^{deg p} p(1/X)`
  (no Pell unit: `p₁² − p q₁² = κ` reversed is `p̃₁² − p̃ q̃₁² = κ X^{2 deg p₁}`, Pell data with
  a positive multiplicity at `0`, which `pell_multi_none_gen` excludes), a function without
  zeros and poles over `x ≠ 0` is a constant times a power of `x`: `LogsIn` with no logarithm.
* **`logsIn_conic`** (genus `0`, `p = a X² + b X + c`, `a = s²`, `c = β²` in `C`): the square of
  such a function times a power of `x` has Pell data with norm `κ X^{2n}`, which
  `PellConic.good_of_pell` writes `γ xⁱ V₀ʲ V∞ᵏ`: `LogsIn` with the two logarithms
  `V₀ = y − β − (b/(2β)) x`, `V∞ = y + s x + b/(2s)`.
-/

open Polynomial IntermediateField Classical

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open PellManin PellConic

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

lemma logDeriv_x' (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X)) :
    logDeriv S.x = algebraMap C L η := by
  rw [logDeriv, hx, map_mul, aeval_C, aeval_X, mul_div_assoc, div_self S.x_ne_zero, mul_one]

lemma xE_zpow_coe (e : ℤ) : ((S.xE ^ e : C⟮S.x⟯⟮S.y⟯) : L) = S.x ^ e := by
  rw [show ((S.xE ^ e : C⟮S.x⟯⟮S.y⟯) : L) = ((S.xE : C⟮S.x⟯⟮S.y⟯) : L) ^ e from
    map_zpow₀ (C⟮S.x⟯⟮S.y⟯).val S.xE _, S.xE_val]

/-- **No Pell unit, by the Manin certificate of the reversed polynomial.** -/
theorem no_unit_of_certR (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′) (P : C[X])
    (hP0 : 0 < P.natDegree) (g : ℕ) (hg : P.natDegree ≤ 2 * g + 1)
    (hcertR : CertD (reflect P.natDegree P) g [0] 0) (p q : K[X]) (κ : K) (hκ : κ ≠ 0)
    (hpell : p * p - P.map (algebraMap C K) * (q * q) = Polynomial.C κ) : q = 0 := by
  by_contra hq
  set φ := algebraMap C K with hφ
  set A := P.map φ with hA
  have hAd : A.natDegree = P.natDegree := natDegree_map φ
  have hA0 : A ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hAd; omega
  have hqq : q * q ≠ 0 := mul_ne_zero hq hq
  have hAqq : (A * (q * q)).natDegree = P.natDegree + (q.natDegree + q.natDegree) := by
    rw [natDegree_mul hA0 hqq, natDegree_mul hq hq, hAd]
  have hpp : p * p = A * (q * q) + Polynomial.C κ := by linear_combination hpell
  have hp0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hpp
    have := congrArg natDegree hpp
    rw [natDegree_zero, natDegree_add_C, hAqq] at this
    omega
  have hd : p.natDegree + p.natDegree = P.natDegree + (q.natDegree + q.natDegree) := by
    have := congrArg natDegree hpp
    rw [natDegree_mul hp0 hp0, natDegree_add_C, hAqq] at this
    exact this
  have e1 : reflect (p.natDegree + p.natDegree) (p * p) =
      reflect p.natDegree p * reflect p.natDegree p := reflect_mul _ _ le_rfl le_rfl
  have e2 : reflect (p.natDegree + p.natDegree) (A * (q * q)) =
      reflect P.natDegree A * (reflect q.natDegree q * reflect q.natDegree q) := by
    rw [hd, reflect_mul A (q * q) (le_of_eq hAd) natDegree_mul_le,
      reflect_mul q q le_rfl le_rfl]
  have e3 : reflect (p.natDegree + p.natDegree) (Polynomial.C κ) =
      Polynomial.C κ * X ^ (p.natDegree + p.natDegree) := reflect_C κ _
  have h1 : reflect (p.natDegree + p.natDegree) (p * p) =
      reflect (p.natDegree + p.natDegree) (A * (q * q)) +
        reflect (p.natDegree + p.natDegree) (Polynomial.C κ) := by
    rw [← reflect_add, ← hpp]
  have hKe : reflect p.natDegree p * reflect p.natDegree p -
      (reflect P.natDegree P).map φ * (reflect q.natDegree q * reflect q.natDegree q) =
      Polynomial.C κ * ∏ _j : Fin 1, (X - Polynomial.C (φ 0)) ^ (2 * p.natDegree) := by
    rw [Fin.prod_univ_one, map_zero, map_zero, sub_zero, ← reflect_map]
    linear_combination -e1 + h1 + e2 + e3
  have hq0 : (reflect q.natDegree q).eval (φ 0) = q.leadingCoeff := by
    rw [map_zero, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _),
      Nat.sub_zero]
    rfl
  have hp0' : (reflect p.natDegree p).eval (φ 0) = p.leadingCoeff := by
    rw [map_zero, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _),
      Nat.sub_zero]
    rfl
  have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hpl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hPr : (reflect P.natDegree P).natDegree ≤ 2 * g + 1 := by
    refine le_trans ?_ hg
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt hi
  have := pell_multi_none_gen hK (reflect P.natDegree P) (reflect p.natDegree p)
    (reflect q.natDegree q) g κ (fun _ : Fin 1 ↦ (0 : C))
    (fun _ ↦ -p.leadingCoeff / q.leadingCoeff) (fun _ ↦ p.natDegree) hκ hPr
    (fun a b _ ↦ Subsingleton.elim a b) hKe (fun _ _ ↦ by rw [hq0]; exact hql)
    (fun _ _ ↦ by rw [hq0, hp0']; field_simp; ring) 0
    (div_ne_zero (neg_ne_zero.mpr hpl) hql) (by simpa using hcertR)
  have hd0 : p.natDegree = 0 := this
  omega

/-- **`LogsIn` with no logarithm**, from the two Manin certificates. -/
theorem logsIn_of_certs (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1) (β₀ : K)
    (hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0)) (hβ₀ : β₀ ≠ 0) (η : C)
    (hx : S.x′ = aeval S.x (Polynomial.C η * X))
    (hcert : CertD S.p g [0] 0) (hcertR : CertD (reflect S.p.natDegree S.p) g [0] 0)
    (W : Fin 0 → L) : S.LogsIn K W := by
  intro z hz hgen
  set r := S.ordAt K z 0 β₀ with hr
  set s := S.ordAt K z 0 (-β₀) with hs
  set y1 := z * S.xE ^ (-s) with hy1
  have hy10 : y1 ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ S.xE_ne)
  have hord := fun (α β : K) hv ↦ S.ordAt_shift hn2 β₀ hp0 hβ₀ z hz (-s) hgen α β hv
  simp only [← hr, ← hs] at hord
  have hvz : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K 0) := by
    rw [hp0, eval_map, eval₂_at_apply]
  have hrs : r = s := by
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
  have h0 : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K y1 α β' = 0 := by
    intro α β' hv
    rw [hord α β' hv]
    split_ifs <;> omega
  obtain ⟨p, q, κ, hκ, hUe, hpell, -⟩ := S.pell_of_div_eq (K := K) hn2
    (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun a ↦ a.elim0) (fun j ↦ j.elim0)
    (fun j ↦ j.elim0) y1 hy10 (fun α β' hv ↦ by rw [h0 α β' hv]; simp)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hpell
  have hq := no_unit_of_certR (K := K) hK S.p S.hp g hg hcertR _ _ κ hκ hpell
  have hq' : q = 0 := (Polynomial.map_eq_zero _).mp hq
  subst hq'
  rw [Polynomial.map_zero, mul_zero, mul_zero, sub_zero, ← Polynomial.map_mul] at hpell
  have hdeg : p.natDegree = 0 := by
    have := congrArg natDegree hpell
    rw [natDegree_C, natDegree_map] at this
    by_cases hp : p = 0
    · rw [hp]; rfl
    · rw [natDegree_mul hp hp] at this; omega
  obtain ⟨γ, rfl⟩ := natDegree_eq_zero.mp hdeg
  have hγ0 : γ ≠ 0 := fun h0 ↦ hκ (by
    rw [h0, map_zero, zero_mul, Polynomial.map_zero] at hpell
    exact (Polynomial.C_eq_zero.mp hpell.symm))
  have hγ : algebraMap C L γ = ((y1 : C⟮S.x⟯⟮S.y⟯) : L) := by
    rw [hUe, IntermediateField.coe_add, IntermediateField.coe_mul, S.polyX_coe, S.polyX_coe,
      aeval_C, map_zero, zero_mul, add_zero]
  have hzL : (z : L) = algebraMap C L γ * S.x ^ s := by
    have e1 : ((y1 : C⟮S.x⟯⟮S.y⟯) : L) = (z : L) * S.x ^ (-s) := by
      rw [hy1, IntermediateField.coe_mul, S.xE_zpow_coe]
    rw [hγ, e1, mul_assoc, ← zpow_add₀ S.x_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨logDeriv γ + s * η, fun _ ↦ 0, ?_⟩
  rw [hzL, logDeriv_mul (a := algebraMap C L γ) (b := S.x ^ s)
    ((_root_.map_ne_zero _).mpr hγ0) (zpow_ne_zero _ S.x_ne_zero),
    logDeriv_algebraMap, logDeriv_zpow' _ S.x_ne_zero, S.logDeriv_x' η hx, map_add,
    map_mul, map_intCast]
  simp

/-- On the conic: a function whose finite divisor is `2n` times one point above `x = 0` is in
the group of `x`, `V₀`, `V∞`. -/
theorem conic_core (hn2 : S.n = 2) (a b c s β : C) (hA : S.p = polA a b c) (hs : s * s = a)
    (hβ : β * β = c) (hs0 : s ≠ 0) (hβ0 : β ≠ 0) (hκi : b ^ 2 / (4 * a) - c ≠ 0)
    (hκ0 : b ^ 2 / (4 * c) - a ≠ 0) (σ : K) (hσ0 : σ ≠ 0)
    (hσ : σ ^ 2 = (S.p.map (algebraMap C K)).eval 0) (n : ℕ) (U : C⟮S.x⟯⟮S.y⟯) (hU : U ≠ 0)
    (hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' = if (α, β') = ((0 : K), σ) then ((2 * n : ℕ) : ℤ) else 0) :
    PellConic.G b s β S.x S.y (U : L) := by
  obtain ⟨p, q, κ, hκ, hUe, hpell, -⟩ := S.pell_of_div_eq (K := K) hn2
    (fun _ : Fin 1 ↦ (0 : K)) (fun _ ↦ σ) (fun a b _ ↦ Subsingleton.elim a b)
    (fun _ ↦ ⟨hσ0, hσ⟩) (fun _ ↦ n) U hU (fun α β' hv ↦ by
      rw [hord α β' hv, Fin.sum_univ_one]
      split_ifs <;> simp)
  rw [Fin.prod_univ_one, map_zero, sub_zero] at hpell
  set φ := algebraMap C K with hφ
  set R : C[X] := p * p - S.p * (q * q) with hR
  have hRm : R.map φ = Polynomial.C κ * X ^ (2 * n) := by
    rw [← hpell, hR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul]
  have hκ' : φ (R.coeff (2 * n)) = κ := by
    rw [← coeff_map, hRm, coeff_C_mul_X_pow, if_pos rfl]
  have hRC : R = Polynomial.C (R.coeff (2 * n)) * X ^ (2 * n) := by
    apply Polynomial.map_injective φ φ.injective
    rw [hRm, Polynomial.map_mul, Polynomial.map_C, hκ', Polynomial.map_pow, Polynomial.map_X]
  have hκ0' : R.coeff (2 * n) ≠ 0 := fun h0 ↦ hκ (by rw [← hκ', h0, map_zero])
  have hy : S.y ^ 2 = aeval S.x (polA a b c) := by rw [← hA, ← hn2]; exact S.hy
  have key := good_of_pell a b c s β hs hβ hs0 hβ0 two_ne_zero S.x S.y hy S.x_ne_zero hκi hκ0
    n p q _ hκ0' (by rw [← hA]; exact hRC)
  have hUL : (U : L) = aeval S.x p + aeval S.x q * S.y := by
    rw [hUe, IntermediateField.coe_add, IntermediateField.coe_mul, S.polyX_coe, S.polyX_coe,
      AdjoinSimple.coe_gen]
  rw [hUL]
  exact key

/-- **`LogsIn` on a conic** `y² = a x² + b x + c`, `a = s²`, `c = β²`: the two logarithms
`V₀ = −(β + (b/(2β)) x) + y` and `V∞ = (s x + b/(2s)) + y`. -/
theorem logsIn_conic (hn2 : S.n = 2) (a b c s β : C) (hA : S.p = polA a b c) (hs : s * s = a)
    (hβ : β * β = c) (hs0 : s ≠ 0) (hβ0 : β ≠ 0) (hκi : b ^ 2 / (4 * a) - c ≠ 0)
    (hκ0 : b ^ 2 / (4 * c) - a ≠ 0) (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X)) :
    S.LogsIn K (fun j : Fin 2 ↦
      (![-aeval S.x (polL b β), aeval S.x (polP b s)] : Fin 2 → L) j +
        (![1, 1] : Fin 2 → L) j * S.y) := by
  intro z hz hgen
  set β₀ : K := algebraMap C K β with hβ₀def
  have hβ₀ : β₀ ≠ 0 := (_root_.map_ne_zero _).mpr hβ0
  have hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0) := by
    rw [hA, hβ₀def, ← map_pow]
    congr 1
    simp [polA, ← hβ, pow_two]
  have hσP : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval 0 := by rw [hp0, eval_zero_map]
  have hσM : (-β₀) ^ 2 = (S.p.map (algebraMap C K)).eval 0 := by rw [neg_sq, hσP]
  set r := S.ordAt K z 0 β₀ with hr
  set s' := S.ordAt K z 0 (-β₀) with hs'
  have hy : S.y ^ 2 = aeval S.x (polA a b c) := by rw [← hA, ← hn2]; exact S.hy
  have hV0 := V0_ne a b c β hβ hβ0 two_ne_zero S.x S.y hy S.x_ne_zero hκ0
  have hVi := Vi_ne a b c s hs hs0 two_ne_zero S.x S.y hy hκi
  have hzL0 : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  -- the common end: from `(z x^e)² ∈ G`
  have fin : ∀ e : ℤ, PellConic.G b s β S.x S.y (((z * S.xE ^ e) ^ 2 : C⟮S.x⟯⟮S.y⟯) : L) →
      ∃ (ℓ : C) (e : Fin 2 → ℚ), logDeriv (z : L) = algebraMap C L ℓ + ∑ j, (e j : L) *
        logDeriv ((![-aeval S.x (polL b β), aeval S.x (polP b s)] : Fin 2 → L) j +
          (![1, 1] : Fin 2 → L) j * S.y) := by
    intro e hG
    obtain ⟨γ, i, j, k, hγ, he⟩ := hG
    rw [IntermediateField.coe_pow, IntermediateField.coe_mul, S.xE_zpow_coe] at he
    have hl := congrArg logDeriv he
    have hγL : algebraMap C L γ ≠ 0 := (_root_.map_ne_zero _).mpr hγ
    rw [logDeriv_pow, logDeriv_mul (a := (z : L)) (b := S.x ^ e) hzL0 (zpow_ne_zero _ S.x_ne_zero),
      logDeriv_mul (a := algebraMap C L γ * S.x ^ i * (S.y - aeval S.x (polL b β)) ^ j)
        (b := (S.y + aeval S.x (polP b s)) ^ k)
        (mul_ne_zero (mul_ne_zero hγL (zpow_ne_zero _ S.x_ne_zero)) (zpow_ne_zero _ hV0))
        (zpow_ne_zero _ hVi),
      logDeriv_mul (a := algebraMap C L γ * S.x ^ i) (b := (S.y - aeval S.x (polL b β)) ^ j)
        (mul_ne_zero hγL (zpow_ne_zero _ S.x_ne_zero)) (zpow_ne_zero _ hV0),
      logDeriv_mul (a := algebraMap C L γ) (b := S.x ^ i) hγL (zpow_ne_zero _ S.x_ne_zero),
      (logDeriv_algebraMap γ : logDeriv (algebraMap C L γ) = _), logDeriv_zpow' _ S.x_ne_zero, logDeriv_zpow' _ S.x_ne_zero,
      logDeriv_zpow' _ hV0, logDeriv_zpow' _ hVi, S.logDeriv_x' η hx] at hl
    refine ⟨(logDeriv γ + (i - 2 * e) * η) / 2, ![(j : ℚ) / 2, (k : ℚ) / 2], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul]
    rw [show -aeval S.x (polL b β) + S.y = S.y - aeval S.x (polL b β) by ring,
      show aeval S.x (polP b s) + S.y = S.y + aeval S.x (polP b s) by ring]
    simp only [map_div₀, map_add, map_mul, map_sub, map_intCast, map_ofNat, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_ofNat]
    push_cast at hl ⊢
    linear_combination (1 / 2 : L) * hl
  by_cases hrs : s' ≤ r
  · refine fin (-s') (S.conic_core (K := K) hn2 a b c s β hA hs hβ hs0 hβ0 hκi hκ0 β₀ hβ₀ hσP
      (r - s').toNat _ (pow_ne_zero 2 (mul_ne_zero hz (zpow_ne_zero _ S.xE_ne))) ?_)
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
      simp [hα, h2]
  · refine fin (-r) (S.conic_core (K := K) hn2 a b c s β hA hs hβ hs0 hβ0 hκi hκ0 (-β₀)
      (neg_ne_zero.mpr hβ₀) hσM (s' - r).toNat _
      (pow_ne_zero 2 (mul_ne_zero hz (zpow_ne_zero _ S.xE_ne))) ?_)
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
      simp [hα, h2]

/-! ### The conic with one or no square root in `C` -/

/-- The logarithm at infinity: `V∞ = y + s x + b/(2s)` when `a = s²` in `C`, none (`1`) when `a`
is not a square in `C`. -/
def SideI (a b : C) (Vi : L) : Prop :=
  (∃ s : C, s * s = a ∧ s ≠ 0 ∧ Vi = S.y + aeval S.x (polP b s)) ∨
    ((∀ s : C, s * s ≠ a) ∧ Vi = 1)

/-- The logarithm above `x = 0`: `V₀ = y − β − (b/(2β)) x` when `c = β²` in `C`, none (`1`) when
`c` is not a square in `C`. -/
def Side0 (b c : C) (V0 : L) : Prop :=
  (∃ β : C, β * β = c ∧ β ≠ 0 ∧ V0 = S.y - aeval S.x (polL b β)) ∨
    ((∀ β : C, β * β ≠ c) ∧ V0 = 1)

lemma const_of_sq (p : C[X]) (κ : C) (hκ : κ ≠ 0) (h : p * p = Polynomial.C κ) :
    ∃ γ : C, γ ≠ 0 ∧ p = Polynomial.C γ := by
  have hdeg : p.natDegree = 0 := by
    have := congrArg natDegree h
    rw [natDegree_C] at this
    by_cases hp : p = 0
    · rw [hp]; rfl
    · rw [natDegree_mul hp hp] at this; omega
  obtain ⟨γ, rfl⟩ := natDegree_eq_zero.mp hdeg
  exact ⟨γ, fun h0 ↦ hκ (by
    rw [h0, map_zero, zero_mul] at h
    exact (Polynomial.C_eq_zero.mp h.symm)), rfl⟩

section ConicGen

variable (hn2 : S.n = 2) (a b c : C) (hA : S.p = polA a b c) (ha : a ≠ 0) (hc : c ≠ 0)
  (hdisc : b ^ 2 - 4 * a * c ≠ 0)
include hn2 hA ha hc hdisc

lemma conic_hy : S.y ^ 2 = aeval S.x (polA a b c) := by rw [← hA, ← hn2]; exact S.hy

omit hn2 hA hc in
lemma conic_hκi : b ^ 2 / (4 * a) - c ≠ 0 := fun h0 ↦ hdisc (by
  field_simp at h0
  linear_combination h0)

omit hn2 hA ha in
lemma conic_hκ0 : b ^ 2 / (4 * c) - a ≠ 0 := fun h0 ↦ hdisc (by
  field_simp at h0
  linear_combination h0)

lemma sideI_ne {Vi : L} (hi : S.SideI a b Vi) : Vi ≠ 0 := by
  rcases hi with ⟨s, hs, hs0, rfl⟩ | ⟨-, rfl⟩
  · exact Vi_ne a b c s hs hs0 two_ne_zero S.x S.y (S.conic_hy hn2 a b c hA ha hc hdisc)
      (conic_hκi a b c ha hdisc)
  · exact one_ne_zero

lemma side0_ne {V0 : L} (h0 : S.Side0 b c V0) : V0 ≠ 0 := by
  rcases h0 with ⟨β, hβ, hβ0, rfl⟩ | ⟨-, rfl⟩
  · exact V0_ne a b c β hβ hβ0 two_ne_zero S.x S.y (S.conic_hy hn2 a b c hA ha hc hdisc)
      S.x_ne_zero (conic_hκ0 a b c hc hdisc)
  · exact one_ne_zero

/-- **The Pell units**, in the group of `x`, `V∞` (and any `V₀ ≠ 0`). -/
lemma conic_unit {Vi : L} (hi : S.SideI a b Vi) (V0 : L) (hV0 : V0 ≠ 0) (p q : C[X]) (κ : C)
    (hκ : κ ≠ 0) (hpell : p * p - polA a b c * (q * q) = Polynomial.C κ) :
    Good (C := C) S.x V0 Vi (aeval S.x p + aeval S.x q * S.y) := by
  rcases hi with ⟨s, hs, hs0, rfl⟩ | ⟨hns, rfl⟩
  · exact good_of_unit a b c s hs hs0 two_ne_zero S.x S.y (S.conic_hy hn2 a b c hA ha hc hdisc)
      S.x_ne_zero (conic_hκi a b c ha hdisc) V0 hV0 _ p q κ le_rfl hκ hpell
  · have hq := unit_trivial a b c ha hns p q κ hpell
    subst hq
    rw [mul_zero, mul_zero, sub_zero] at hpell
    obtain ⟨γ, hγ, rfl⟩ := const_of_sq p κ hκ hpell
    rw [map_zero, zero_mul, add_zero, aeval_C]
    exact good_const γ hγ

/-- **The Pell data of the square of a function supported above `x = 0`.** -/
lemma conic_data (z : C⟮S.x⟯⟮S.y⟯) (hz : z ≠ 0)
    (hgen : ∀ α β : K, β ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      S.ordAt K z α β = 0) :
    ∃ (e : ℤ) (n : ℕ) (p q : C[X]) (κ : C), κ ≠ 0 ∧
      (((z * S.xE ^ e) ^ 2 : C⟮S.x⟯⟮S.y⟯) : L) = aeval S.x p + aeval S.x q * S.y ∧
      p * p - S.p * (q * q) = Polynomial.C κ * X ^ (2 * n) ∧
      (0 < n → ∃ cc : C, cc * cc = c) := by
  obtain ⟨β₀, hβ₀e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C K (S.p.eval 0)) two_pos
  have hc0 : S.p.eval 0 = c := by rw [hA]; simp [polA]
  have hp0 : β₀ ^ 2 = algebraMap C K (S.p.eval 0) := hβ₀e
  have hβ₀ : β₀ ≠ 0 := fun h0 ↦ hc (by
    rw [h0, zero_pow two_ne_zero, hc0] at hp0
    exact (map_eq_zero _).mp hp0.symm)
  have hσP : β₀ ^ 2 = (S.p.map (algebraMap C K)).eval 0 := by rw [hp0, eval_zero_map]
  have hσM : (-β₀) ^ 2 = (S.p.map (algebraMap C K)).eval 0 := by rw [neg_sq, hσP]
  set r := S.ordAt K z 0 β₀ with hr
  set s' := S.ordAt K z 0 (-β₀) with hs'
  -- from the orders at one point
  have core : ∀ (σ : K) (_ : σ ≠ 0) (_ : σ ^ 2 = (S.p.map (algebraMap C K)).eval 0) (n : ℕ)
      (U : C⟮S.x⟯⟮S.y⟯) (_ : U ≠ 0)
      (_ : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        S.ordAt K U α β' = if (α, β') = ((0 : K), σ) then ((2 * n : ℕ) : ℤ) else 0),
      ∃ (p q : C[X]) (κ : C), κ ≠ 0 ∧ (U : L) = aeval S.x p + aeval S.x q * S.y ∧
        p * p - S.p * (q * q) = Polynomial.C κ * X ^ (2 * n) ∧
        (0 < n → ∃ cc : C, cc * cc = c) := by
    intro σ hσ0 hσ n U hU hord
    obtain ⟨p, q, κ, hκ, hUe, hpell, hpt⟩ := S.pell_of_div_eq (K := K) hn2
      (fun _ : Fin 1 ↦ (0 : K)) (fun _ ↦ σ) (fun a b _ ↦ Subsingleton.elim a b)
      (fun _ ↦ ⟨hσ0, hσ⟩) (fun _ ↦ n) U hU (fun α β' hv ↦ by
        rw [hord α β' hv, Fin.sum_univ_one]
        split_ifs <;> simp)
    rw [Fin.prod_univ_one, map_zero, sub_zero] at hpell
    set φ := algebraMap C K with hφ
    set R : C[X] := p * p - S.p * (q * q) with hR
    have hRm : R.map φ = Polynomial.C κ * X ^ (2 * n) := by
      rw [← hpell, hR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul]
    have hκ' : φ (R.coeff (2 * n)) = κ := by
      rw [← coeff_map, hRm, coeff_C_mul_X_pow, if_pos rfl]
    have hRC : R = Polynomial.C (R.coeff (2 * n)) * X ^ (2 * n) := by
      apply Polynomial.map_injective φ φ.injective
      rw [hRm, Polynomial.map_mul, Polynomial.map_C, hκ', Polynomial.map_pow, Polynomial.map_X]
    have hκ0' : R.coeff (2 * n) ≠ 0 := fun h0 ↦ hκ (by rw [← hκ', h0, map_zero])
    have hUL : (U : L) = aeval S.x p + aeval S.x q * S.y := by
      rw [hUe, IntermediateField.coe_add, IntermediateField.coe_mul, S.polyX_coe, S.polyX_coe,
        AdjoinSimple.coe_gen]
    refine ⟨p, q, _, hκ0', hUL, hRC, fun hn ↦ ?_⟩
    have hpt0 := hpt 0 hn
    simp only [eval_zero_map] at hpt0
    obtain ⟨hq0, hpq⟩ := hpt0
    have hq0' : q.eval 0 ≠ 0 := fun h ↦ hq0 (by rw [h, map_zero])
    refine ⟨-(p.eval 0) / q.eval 0, ?_⟩
    apply φ.injective
    have hσe : σ = φ (-(p.eval 0) / q.eval 0) := by
      rw [map_div₀, map_neg, eq_div_iff hq0]
      linear_combination hpq
    rw [map_mul, ← hσe, ← pow_two, hσ, eval_zero_map, hc0]
  by_cases hrs : s' ≤ r
  · obtain ⟨p, q, κ, h⟩ := core β₀ hβ₀ hσP (r - s').toNat ((z * S.xE ^ (-s')) ^ 2)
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
    exact ⟨-s', _, p, q, κ, h⟩
  · obtain ⟨p, q, κ, h⟩ := core (-β₀) (neg_ne_zero.mpr hβ₀) hσM (s' - r).toNat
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
    exact ⟨-r, _, p, q, κ, h⟩

/-- **`LogsIn` on a conic `y² = a x² + b x + c`**, with the logarithm `V∞` when `a` is a square
in `C` and `V₀` when `c` is (`SideI`, `Side0`). -/
theorem logsIn_conic_gen {V0 Vi : L} (h0 : S.Side0 b c V0) (hi : S.SideI a b Vi) (η : C)
    (hx : S.x′ = aeval S.x (Polynomial.C η * X)) (W : Fin 2 → L) (hW0 : W 0 = V0)
    (hW1 : W 1 = Vi) : S.LogsIn K W := by
  intro z hz hgen
  have hV0 := S.side0_ne hn2 a b c hA ha hc hdisc h0
  have hVi := S.sideI_ne hn2 a b c hA ha hc hdisc hi
  have hy := S.conic_hy hn2 a b c hA ha hc hdisc
  have hunit := S.conic_unit hn2 a b c hA ha hc hdisc hi V0 hV0
  obtain ⟨e, n, p, q, κ, hκ, hUL, hpell, hsq⟩ := S.conic_data (K := K) hn2 a b c hA ha hc hdisc
    z hz hgen
  rw [hA] at hpell
  have hG : Good (C := C) S.x V0 Vi (((z * S.xE ^ e) ^ 2 : C⟮S.x⟯⟮S.y⟯) : L) := by
    rw [hUL]
    rcases h0 with ⟨β, hβ, hβ0, rfl⟩ | ⟨hns, rfl⟩
    · exact good_of_pell_gen a b c β hβ hβ0 two_ne_zero S.x S.y hy S.x_ne_zero
        (conic_hκ0 a b c hc hdisc) Vi hVi hunit n p q κ hκ hpell
    · have hn0 : n = 0 := by
        by_contra hne
        obtain ⟨cc, hcc⟩ := hsq (Nat.pos_of_ne_zero hne)
        exact hns cc hcc
      subst hn0
      rw [mul_zero, pow_zero, mul_one] at hpell
      exact hunit p q κ hκ hpell
  have hzL0 : (z : L) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  obtain ⟨γ, i, j, k, hγ, he⟩ := hG
  rw [IntermediateField.coe_pow, IntermediateField.coe_mul, S.xE_zpow_coe] at he
  have hl := congrArg logDeriv he
  have hγL : algebraMap C L γ ≠ 0 := (_root_.map_ne_zero _).mpr hγ
  rw [logDeriv_pow, logDeriv_mul (a := (z : L)) (b := S.x ^ e) hzL0 (zpow_ne_zero _ S.x_ne_zero),
    logDeriv_mul (a := algebraMap C L γ * S.x ^ i * V0 ^ j) (b := Vi ^ k)
      (mul_ne_zero (mul_ne_zero hγL (zpow_ne_zero _ S.x_ne_zero)) (zpow_ne_zero _ hV0))
      (zpow_ne_zero _ hVi),
    logDeriv_mul (a := algebraMap C L γ * S.x ^ i) (b := V0 ^ j)
      (mul_ne_zero hγL (zpow_ne_zero _ S.x_ne_zero)) (zpow_ne_zero _ hV0),
    logDeriv_mul (a := algebraMap C L γ) (b := S.x ^ i) hγL (zpow_ne_zero _ S.x_ne_zero),
    (logDeriv_algebraMap γ : logDeriv (algebraMap C L γ) = _), logDeriv_zpow' _ S.x_ne_zero,
    logDeriv_zpow' _ S.x_ne_zero, logDeriv_zpow' _ hV0, logDeriv_zpow' _ hVi,
    S.logDeriv_x' η hx] at hl
  refine ⟨(logDeriv γ + (i - 2 * e) * η) / 2, ![(j : ℚ) / 2, (k : ℚ) / 2], ?_⟩
  rw [Fin.sum_univ_two, hW0, hW1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [map_div₀, map_add, map_mul, map_sub, map_intCast, map_ofNat, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_ofNat]
  push_cast at hl ⊢
  linear_combination (1 / 2 : L) * hl

end ConicGen

end SuperData

end Differential
