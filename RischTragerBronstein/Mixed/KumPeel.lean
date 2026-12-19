import RischTragerBronstein.Mixed.KumTowerDeg

/-!
# The Risch equation of a root over an exponential: a certificate and the top coefficient (a187)

`θⁿ = A(t)`, `t` an exponential on top of a certified tower, `A(0)` not a constant times an
`n`-th power one level down: `∫ B θʲ/(tᵏ Aˡ)` is elementary iff the Risch equation
`y′ + f y = B/(tᵏ Aˡ)`, `f = (j/n) A′/A`, has a solution in the tower (`krDecideC_correct`). The
solver of the tower (`rdeOKFr`) needs a minute on `e^{2x} (eˣ + log x)^{-2/3}`: its coefficient
loop works on unreduced codes (`Mixed/KumRdeRed.lean`). Here the equation is **decided from a
certificate** `y₀ = Y/(tᵏ Aˡ⁻¹)` (`Y` any polynomial, proposed by untrusted code; the residual
is read on its numerator, straight-line polynomial arithmetic in `t`):

* linearity: `y′ + f y = w` has a solution iff `y′ + f y = w − (y₀′ + f y₀)` has one;
* the residual `r = w − (y₀′ + f y₀)` is `0`: a solution (`y₀`); **elementary**, with the
  antiderivative `y₀ θʲ`;
* `r = B₁/A` with `B₁ ≠ 0` and `deg B₁ < deg A` (or `deg B₁ = deg A`, `t ∣ B₁`): no solution by
  the degree lemma of a182 (`kumRde_no_sol`);
* `r = B₁/A` with `deg B₁ ≥ deg A` and the Risch equation of the **top coefficient**, one level
  down, `u′ + ((deg B₁ − d) η + (j/n)(a′/a + d η)) u = b/a` (`a`, `b` the leading coefficients of
  `A`, `B₁`, `d = deg A`), without a solution: no solution (**`Differential.kumRde_top`**: a
  solution of `y′ + (j/n)(A′/A) y = B₁/A` is a polynomial of degree `deg B₁ − d` whose leading
  coefficient solves that equation).

Statements: `Differential.kumRde_top`; `MTower.kumRde_topT` (in the tower),
`MTower.rdeOKFr_kum_top_false`; `krCert`, **`MTower.krCert_correct`** (every answer of the
checker, for every certificate, is the decision of `∫ B θʲ/(tᵏ Aˡ)`); the untrusted proposer
`krPropose` (one Hermite step for `l = 2`, then the polynomial part from the top coefficient
down, each coefficient a Risch equation one level down on reduced codes), `krAuto`,
**`MTower.krAuto_correct`**; `Differential.kum_cert_resid` (the Risch operator on `Y/(τ aˢ)`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Differential

section KumTop

variable {C' K : Type*} [Field C'] [CharZero C'] [Differential C'] [Differential C'[X]]
variable [Field K] [Algebra C'[X] K] [IsFractionRing C'[X] K] [Differential K]
variable [DifferentialAlgebra C'[X] K]

local notation "φ" => algebraMap C'[X] K

/-- **The top coefficient of `y′ + (j/n)(A′/A) y = B/A`** over an exponential `t′ = η t`: a
solution `y` is a polynomial in `t` of degree `deg B − deg A` (so `deg A ≤ deg B`), and its leading
coefficient `u` satisfies the Risch equation one level down
`n a (u′ + (deg B − deg A) η u) + j (a′ + d η a) u = n b` (`a`, `b` the leading coefficients of
`A`, `B`, `d = deg A`). No condition on `A(0)` beyond `A(0) ≠ 0`. -/
theorem kumRde_top (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P)
    (hnorm : ∀ p : C'[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′)
    (hη : ∀ r : ℕ, 0 < r → ∀ e : C', e ≠ 0 → e′ - r * η * e ≠ 0)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A B : C'[X]) (hA : Squarefree A) (hA0 : A.coeff 0 ≠ 0) (hdpos : 0 < A.natDegree)
    (hB : B ≠ 0) (y : K)
    (h : y′ + φ (C ((j : C') / n)) * (φ A′ / φ A) * y = φ B / φ A) :
    A.natDegree ≤ B.natDegree ∧ ∃ u : C',
      (n : C') * (A.leadingCoeff * (u′ + ((B.natDegree - A.natDegree : ℕ) : C') * η * u)) +
        (j : C') * (((A.leadingCoeff)′ + η * ((A.natDegree : C') * A.leadingCoeff)) * u) =
        (n : C') * B.leadingCoeff := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective C'[X] K
  have hAne : A ≠ 0 := hA.ne_zero
  have hφA : φ A ≠ 0 := (map_ne_zero_iff _ hinj).mpr hAne
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hn0 : (n : C') ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h1 : φ B / φ A = 0 := by rw [← h]; simp
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · exact hB ((map_eq_zero_iff _ hinj).mp h1)
    · exact hφA h1
  -- `y tᵏ` is a polynomial
  obtain ⟨z, g, hg, hyg⟩ :=
    exists_zpow_mul_isUnitAt (A := C'[X]) (K := K) (prime_X : Prime (X : C'[X])) hy0
  set k : ℕ := (-z).toNat with hk
  have hregX : y * φ X ^ k ∈ regularAt K (X : C'[X]) prime_X := by
    have hnk : 0 ≤ z + (k : ℤ) := by omega
    have e1 : (φ X) ^ (z + (k : ℤ)) = φ X ^ (z + k).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnk]
    have : y * φ X ^ k = φ X ^ (z + k).toNat * g := by
      rw [← e1, zpow_add₀ hX0, zpow_natCast, hyg]; ring
    rw [this]
    exact mul_mem (pow_mem (algebraMap_mem_regularAt (prime_X : Prime (X : C'[X])) X) _)
      (hg.mem_regularAt prime_X)
  have hall : ∀ (p : C'[X]) (_ : p.Monic) (hp : Irreducible p),
      y * φ X ^ k ∈ regularAt K p hp.prime := by
    intro p hm hp
    by_cases hpX : p = X
    · subst hpX; exact hregX
    · exact mul_mem (kumRde_regularAt (n' + 1) (j' + 1) hj0 hjn A B hA y h p hp
        (hnorm p hm hp hpX)) (pow_mem (algebraMap_mem_regularAt _ _) _)
  obtain ⟨N, hN⟩ := exists_polynomial_of_regularAt _ hall
  have hyN : y = φ N / φ X ^ k := by rw [← hN]; field_simp
  -- the identity in `F[t]`
  have hXk' : (φ X ^ k)′ = φ (C (k * η)) * φ X ^ k := by
    rw [← map_pow, deriv_algebraMap, hD, deriv_X_pow, map_mul, map_pow]
  have hρn : φ (C (((n' + 1 : ℕ) : C'))) * φ (C ((((j' + 1 : ℕ) : C')) / ((n' + 1 : ℕ) : C'))) =
      φ (C (((j' + 1 : ℕ) : C'))) := by
    rw [← map_mul, ← C_mul]
    congr 2
    field_simp
  have hid : C (((n' + 1 : ℕ) : C')) * (A * (N′ - C (k * η) * N)) +
      C (((j' + 1 : ℕ) : C')) * (A′ * N) = C (((n' + 1 : ℕ) : C')) * (B * X ^ k) := by
    apply hinj
    have h2 := h
    rw [hyN, Derivation.leibniz_div, hXk', deriv_algebraMap] at h2
    simp only [smul_eq_mul] at h2
    generalize C ((k : C') * η) = c at h2 ⊢
    simp only [map_mul, map_sub, map_add, map_pow]
    rw [← hρn]
    generalize φ (C ((((j' + 1 : ℕ) : C')) / ((n' + 1 : ℕ) : C'))) = ρ at h2 ⊢
    generalize φ (C (((n' + 1 : ℕ) : C'))) = ν at h2 ⊢
    have hXk : φ X ^ k ≠ 0 := pow_ne_zero _ hX0
    field_simp at h2
    linear_combination ν * h2
  have hNc : ∀ i, (N′ - C (k * η) * N).coeff i =
      (N.coeff i)′ + η * (i * N.coeff i) - k * η * N.coeff i := by
    intro i; rw [coeff_sub, hD, coeff_implicitDeriv_C_mul_X, coeff_C_mul]
  have hAc : ∀ i, (A′).coeff i = (A.coeff i)′ + η * (i * A.coeff i) := by
    intro i; rw [hD, coeff_implicitDeriv_C_mul_X]
  by_cases hN0 : N = 0
  · exact absurd (by rw [hyN, hN0, map_zero, zero_div]) hy0
  set b := N.natDegree with hbdef
  set d := A.natDegree with hddef
  -- the top coefficient
  have htop : k ≤ b → B.natDegree < d + b - k → False := by
    intro hbk hlt
    have hQd : (N′ - C (k * η) * N).natDegree ≤ b :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hNc, coeff_eq_zero_of_natDegree_lt hi]; simp
    have hA'd : (A′).natDegree ≤ d :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hAc, coeff_eq_zero_of_natDegree_lt hi]; simp
    have hc := congrArg (fun P ↦ P.coeff (d + b)) hid
    simp only [coeff_add, coeff_C_mul] at hc
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl hQd, coeff_mul_add_eq_of_natDegree_le hA'd le_rfl,
      coeff_mul_X_pow', if_pos (by omega),
      coeff_eq_zero_of_natDegree_lt hlt, hNc, hAc] at hc
    have had : A.coeff d ≠ 0 := by
      rw [hddef]; exact mt leadingCoeff_eq_zero.mp hAne
    have hnb : N.coeff b ≠ 0 := by
      rw [hbdef]; exact mt leadingCoeff_eq_zero.mp hN0
    set w := A.coeff d ^ (j' + 1) * N.coeff b ^ (n' + 1) with hwdef
    have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ had) (pow_ne_zero _ hnb)
    have hw' : w′ =
        -((((n' + 1 : ℕ) : C') * ((b : C') - k) + ((j' + 1 : ℕ) : C') * d) * η) * w := by
      rw [hwdef, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast at hc ⊢
      linear_combination (A.coeff d ^ j' * N.coeff b ^ n') * hc
    apply hη ((n' + 1) * (b - k) + (j' + 1) * d) (by positivity) w⁻¹ (inv_ne_zero hw)
    rw [Derivation.leibniz_inv, hw', smul_eq_mul]
    have hinv : w⁻¹ ^ 2 * w = w⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ hw, mul_one]
    push_cast [Nat.cast_sub hbk]
    linear_combination (((n' : C') + 1) * ((b : C') - k) + ((j' : C') + 1) * d) * η * hinv
  -- the bottom coefficient
  set i₀ := N.natTrailingDegree with hidef
  have hib : i₀ ≤ b := natTrailingDegree_le_natDegree N
  have hlow : ∀ i < i₀, N.coeff i = 0 := fun i hi ↦ coeff_eq_zero_of_lt_natTrailingDegree hi
  have hmulj : ∀ P Q : C'[X], (∀ i < i₀, Q.coeff i = 0) →
      (P * Q).coeff i₀ = P.coeff 0 * Q.coeff i₀ := by
    intro P Q hQ
    rw [coeff_mul, Finset.sum_eq_single (0, i₀)]
    · rintro ⟨a, c⟩ hac hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hac
      have hc : c < i₀ := by
        by_contra hc
        apply hne
        ext <;> simp <;> omega
      rw [hQ c hc, mul_zero]
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h0
  have hni : N.coeff i₀ ≠ 0 := mt trailingCoeff_eq_zero.mp hN0
  have hki : k ≤ i₀ := by
    by_contra hik'
    have hik : i₀ < k := by omega
    have hc := congrArg (fun P ↦ P.coeff i₀) hid
    simp only [coeff_add, coeff_C_mul] at hc
    rw [hmulj _ _ (fun i hi ↦ by rw [hNc, hlow i hi]; simp), hmulj _ _ hlow, coeff_mul_X_pow',
      hNc, hAc] at hc
    rw [if_neg (by omega)] at hc
    set w := A.coeff 0 ^ (j' + 1) * N.coeff i₀ ^ (n' + 1) with hwdef
    have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hni)
    apply hη ((n' + 1) * (k - i₀)) (Nat.mul_pos (by omega) (by omega)) w hw
    rw [hwdef, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub (show i₀ ≤ k by omega)] at hc ⊢
    linear_combination (A.coeff 0 ^ j' * N.coeff i₀ ^ n') * hc
  have hkb : k ≤ b := by omega
  -- the degree of `B`
  have hQd : (N′ - C (k * η) * N).natDegree ≤ b :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [hNc, coeff_eq_zero_of_natDegree_lt hi]; simp
  have hA'd : (A′).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [hAc, coeff_eq_zero_of_natDegree_lt hi]; simp
  have hnC : (((n' + 1 : ℕ) : C')) ≠ 0 := hn0
  have hdegle : B.natDegree + k ≤ d + b := by
    have h1 : (C (((n' + 1 : ℕ) : C')) * (B * X ^ k)).natDegree = B.natDegree + k := by
      rw [natDegree_C_mul hnC, natDegree_mul_X_pow k hB]
    have h2 : (C (((n' + 1 : ℕ) : C')) * (A * (N′ - C (k * η) * N)) +
        C (((j' + 1 : ℕ) : C')) * (A′ * N)).natDegree ≤ d + b :=
      natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le le_rfl hQd))
        ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le hA'd le_rfl))
    rw [hid, h1] at h2
    exact h2
  have hge : d + b - k ≤ B.natDegree := by
    by_contra hlt
    exact htop hkb (by omega)
  have hBd : B.natDegree = d + b - k := by omega
  -- the top coefficient
  have hc := congrArg (fun P ↦ P.coeff (d + b)) hid
  simp only [coeff_add, coeff_C_mul] at hc
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl hQd, coeff_mul_add_eq_of_natDegree_le hA'd le_rfl,
    coeff_mul_X_pow', if_pos (by omega), ← hBd, hNc, hAc] at hc
  refine ⟨by omega, N.coeff b, ?_⟩
  have hlA : A.leadingCoeff = A.coeff d := rfl
  have hlB : B.leadingCoeff = B.coeff B.natDegree := rfl
  have hsub : B.natDegree - d = b - k := by omega
  rw [hlA, hlB, hsub]
  push_cast [Nat.cast_sub hkb] at hc ⊢
  linear_combination hc

end KumTop

section KumCert

variable {F : Type*} [Field F] [Differential F]

lemma mul_deriv_pow (a : F) (s : ℕ) : a * (a ^ s)′ = s * a ^ s * a′ := by
  induction s with
  | zero => rw [pow_zero, Derivation.map_one_eq_zero]; simp
  | succ s ih =>
    rw [pow_succ, Derivation.leibniz]
    simp only [smul_eq_mul]
    push_cast
    linear_combination a * ih

/-- **The Risch operator on a certificate** `y₀ = Y/(τ aˢ)` (`τ = tᵏ`):
`y₀′ + c (a′/a) y₀ = ((Y′ τ − Y τ′) a + (c − s) a′ Y τ)/(τ² aˢ⁺¹)`. -/
theorem kum_cert_resid (a tk Yv c0 : F) (s : ℕ) (ha : a ≠ 0) (ht : tk ≠ 0) :
    (Yv / (tk * a ^ s))′ + c0 * (a′ / a) * (Yv / (tk * a ^ s)) =
      ((Yv′ * tk - Yv * tk′) * a + (c0 - s) * (a′ * (Yv * tk))) / (tk ^ 2 * a ^ (s + 1)) := by
  have hne : tk * a ^ s ≠ 0 := mul_ne_zero ht (pow_ne_zero s ha)
  have hrel := mul_deriv_pow a s
  have h1 : (Yv / (tk * a ^ s) * (tk * a ^ s))′ = Yv′ := by rw [div_mul_cancel₀ _ hne]
  rw [Derivation.leibniz, Derivation.leibniz] at h1
  simp only [smul_eq_mul] at h1
  generalize (a ^ s)′ = das at hrel h1
  generalize (Yv / (tk * a ^ s))′ = dy at h1 ⊢
  have hd : das = s * a ^ s * a′ / a := by rw [eq_div_iff ha]; linear_combination hrel
  have hy : dy = (Yv′ - Yv / (tk * a ^ s) * (a ^ s * tk′ + tk * das)) / (tk * a ^ s) := by
    rw [eq_div_iff hne]; linear_combination h1
  rw [hy, hd, pow_succ]
  field_simp
  ring

end KumCert

end Differential

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

/-- The potential of the equation of the top coefficient, one level below the top
(`ks m = .exp g`, `e` the degree of the right-hand side):
`((e − d) + j d/n) g′ + (j/n) a′/a`, `a` the leading coefficient of `A`, `d = deg A`. -/
def topFr (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (m j n : ℕ) (g : LC m) (A : GPoly (LC m))
    (e : ℕ) : FRep (LC m) :=
  ⟨(MO Fc ks m).mul (mcst Fc ks m (((e - degG (MO Fc ks m) A : ℕ) : ℚ) +
      (j : ℚ) * (degG (MO Fc ks m) A : ℚ) / n)) g,
    [(mcst Fc ks m ((j : ℚ) / n), A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero)]⟩

/-- The right-hand side of the equation of the top coefficient: `b/a`. -/
def topRhs (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (m : ℕ) (A B : GPoly (LC m)) : LC m :=
  redL Fc ks m ((MO Fc ks m).mul (B.getD (degG (MO Fc ks m) B) (MO Fc ks m).zero)
    ((MO Fc ks m).inv (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero)))

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

lemma sem_redL' (m : ℕ) (h : T.Tr m) (q : LC m) :
    (T.MP m h).sem (redL Fc ks m q) = (T.MP m h).sem q := by
  apply Subtype.ext
  rw [T.sem_MP m h, T.sem_MP m h, T.ev_redL m h]

set_option maxHeartbeats 1600000 in
-- the transfer to `F m (t)`
/-- **The top coefficient in the tower**: below an exponential level `t = tₘ = exp g` of a tower
of any height, a solution `z ∈ Fₘ₊₁` of `z′ + (j/n)(A′/A) z = B/A` (`0 < j < n`, `A` squarefree,
`A(0) ≠ 0`, `B ≠ 0`) forces `deg A ≤ deg B` and a solution `u ∈ Fₘ` of the equation of the top
coefficient. -/
theorem kumRde_topT (m : ℕ) (hM : T.MixHyp (m + 1)) {a : LC m} (hk : ks m = .exp a)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A B : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false)
    (hB : GPoly.isZero (MO Fc ks m) B = false)
    (z : L) (hz : z ∈ T.F (m + 1))
    (heq : z′ + ((j : ℚ) / n : L) * logDeriv (T.evP m A) * z = T.evP m B / T.evP m A) :
    degG (MO Fc ks m) A ≤ degG (MO Fc ks m) B ∧
      (T.MP m hM.tr.of_succ).sem (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero) ≠ 0 ∧
      ∃ u : T.F m,
        (n : T.F m) * ((T.MP m hM.tr.of_succ).sem (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero) *
          (u′ + ((degG (MO Fc ks m) B - degG (MO Fc ks m) A : ℕ) : T.F m) * T.bX m hM.tr a * u)) +
        (j : T.F m) * ((((T.MP m hM.tr.of_succ).sem
            (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero))′ + T.bX m hM.tr a *
            ((degG (MO Fc ks m) A : T.F m) * (T.MP m hM.tr.of_succ).sem
              (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero))) * u) =
        (n : T.F m) * (T.MP m hM.tr.of_succ).sem (B.getD (degG (MO Fc ks m) B) (MO Fc ks m).zero) := by
  classical
  have h := hM.tr
  have hTm : T.Tr m := h.of_succ
  have htr : Transcendental (T.F m) (T.ts m) := h m (by omega)
  set t := T.ts m with ht
  have hw := T.deriv_ts_aeval m
  let _ := algebraAdjoinSimple (F := T.F m) t
  let _ : Differential (T.F m)[X] := polynomialOfDeriv (T.wPoly m)
  let _ : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  have hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple _ htr
  have hDA : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ := differentialAlgebra_adjoin_simple _ _ hw
  have hcoe : ∀ P, ((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P : (T.F m)⟮t⟯) : L) = aeval t P :=
    algebraMap_adjoinSimple _
  have hDe : ∀ P : (T.F m)[X], P′ = implicitDeriv (C (T.bX m h a) * X) P := fun P ↦ by
    change implicitDeriv (T.wPoly m) P = _
    rw [T.wPoly_eq_bX m h hk]
  set Ap := GPoly.toPoly (T.MP m hTm) A with hAp
  set Bp := GPoly.toPoly (T.MP m hTm) B with hBp
  have hAev : aeval t Ap = T.evP m A := T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) A
  have hBev : aeval t Bp = T.evP m B := T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) B
  have hder : ∀ P : (T.F m)[X], aeval t P′ = (aeval t P)′ := fun P ↦
    (deriv_aeval_eq_implicitDeriv t (T.wPoly m) hw P).symm
  have hnc : ∀ k : ℕ, (((k : T.F m)) : L) = (k : L) := fun k ↦ by norm_cast
  set zK : (T.F m)⟮t⟯ := ⟨z, (T.mem_F_succ).mp hz⟩ with hzK
  have hK : zK′ + algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C ((j : T.F m) / n)) *
      (algebraMap (T.F m)[X] (T.F m)⟮t⟯ Ap′ / algebraMap (T.F m)[X] (T.F m)⟮t⟯ Ap) * zK =
      algebraMap (T.F m)[X] (T.F m)⟮t⟯ Bp / algebraMap (T.F m)[X] (T.F m)⟮t⟯ Ap := by
    apply Subtype.ext
    have hzz : ((zK : (T.F m)⟮t⟯) : L) = z := rfl
    have hCc : aeval t (C ((j : T.F m) / n)) = (j : L) / n := by
      rw [aeval_C]
      change (((j : T.F m) / n : T.F m) : L) = _
      rw [IntermediateField.coe_div, hnc, hnc]
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
      hcoe, hder, hAev, hBev, hzz, hCc]
    change z′ + _ = _
    rw [← heq, logDeriv]
    push_cast
    ring
  have hsq : Squarefree Ap := GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc
  have hA0 : Ap.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, T.toPoly_eval_zero m hTm A]
    intro h0
    rw [← (T.MP m hTm).isZero_iff] at h0
    rw [h0] at ha0; exact Bool.noConfusion ha0
  have hB0 : Bp ≠ 0 := by
    intro h0
    rw [hBp, ← GPoly.isZero_iff (T.MP m hTm)] at h0
    rw [h0] at hB; exact Bool.noConfusion hB
  have hnormal : ∀ p : (T.F m)[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′ := by
    intro p hm hp hpX
    have hXp : ¬X ∣ p := fun hX ↦ hpX (eq_of_monic_of_associated hm monic_X
      (associated_of_dvd_dvd (irreducible_X.dvd_symm hp hX) hX))
    exact T.normal_exp m htr hk p hp hXp
  have hhom : ∀ r : ℕ, 0 < r → ∀ e : T.F m, e ≠ 0 → e′ - r * T.bX m h a * e ≠ 0 := by
    intro r hr e he
    have := hM.homX T (Nat.lt_succ_self m) hk h (-(r : ℤ)) (by omega) e he
    intro h0; apply this
    push_cast
    linear_combination h0
  obtain ⟨hd, u, hu⟩ := Differential.kumRde_top (K := (T.F m)⟮t⟯) (T.bX m h a) hDe hnormal hhom
    n j hj0 hjn Ap Bp hsq hA0 (by rw [hAp, ← degG_eq (T.MP m hTm) A]; exact hdegpos) hB0 zK hK
  have hdA : Ap.natDegree = degG (MO Fc ks m) A := (degG_eq (T.MP m hTm) A).symm
  have hdB : Bp.natDegree = degG (MO Fc ks m) B := (degG_eq (T.MP m hTm) B).symm
  have hlA : Ap.leadingCoeff =
      (T.MP m hTm).sem (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero) := by
    rw [leadingCoeff, hdA, hAp, GPoly.coeff_toPoly]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases A[degG (MO Fc ks m) A]? <;> simp [(T.MP m hTm).sem_zero]
  have hlB : Bp.leadingCoeff =
      (T.MP m hTm).sem (B.getD (degG (MO Fc ks m) B) (MO Fc ks m).zero) := by
    rw [leadingCoeff, hdB, hBp, GPoly.coeff_toPoly]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases B[degG (MO Fc ks m) B]? <;> simp [(T.MP m hTm).sem_zero]
  rw [hdA, hdB] at hd
  rw [hlA, hlB, hdA, hdB] at hu
  refine ⟨hd, ?_, u, hu⟩
  rw [← hlA]
  exact mt leadingCoeff_eq_zero.mp hsq.ne_zero

lemma topFr_ok (m j n : ℕ) (h : T.Tr m) (g : LC m) (A : GPoly (LC m)) (e : ℕ) :
    FRepOK (T.MP m h) (topFr Fc ks m j n g A e) := by
  intro cw hcw
  simp only [topFr, List.mem_singleton] at hcw
  subst hcw
  rw [T.sem_mcst, T.deriv_ratCast]

/-- The potential of the equation of the top coefficient. -/
lemma sem_topFr (m j n : ℕ) (h : T.Tr m) (g : LC m) (A : GPoly (LC m)) (e : ℕ) :
    (T.MP m h).sem (fCode (MO Fc ks m) (topFr Fc ks m j n g A e)) =
      ((((e - degG (MO Fc ks m) A : ℕ) : ℚ) + (j : ℚ) * (degG (MO Fc ks m) A : ℚ) / n : ℚ) :
          T.F m) * ((T.MP m h).sem g)′ +
        (((j : ℚ) / n : ℚ) : T.F m) *
          logDeriv ((T.MP m h).sem (A.getD (degG (MO Fc ks m) A) (MO Fc ks m).zero)) := by
  rw [sem_fCode, logSumV]
  simp only [topFr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [(T.MP m h).sem_mul, T.sem_mcst, T.sem_mcst, Derivation.leibniz, T.deriv_ratCast]
  simp only [smul_eq_mul, mul_zero, add_zero]

/-- **The Risch equation of `∫ B θʲ / A` has no solution when the equation of its top
coefficient has none.** -/
theorem rdeOKFr_kum_top_false [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A B : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false)
    (hB : GPoly.isZero (MO Fc ks m) B = false)
    (htop : rdeOKFr Fc ks lv m (topFr Fc ks m j n g A (degG (MO Fc ks m) B))
      (topRhs Fc ks m A B) = false) :
    rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B, denC Fc ks m 0 1 A) : LC (m + 1)) =
      false := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have MSm := T.mspecs hmon hdeg lv m (by omega) hcm
  have hspec := MS.rde _ (T.kpFr_ok m hTr j n A)
  by_contra hne
  rw [Bool.not_eq_false] at hne
  obtain ⟨z, hz⟩ := (T.rdeOKFr_iff (m + 1) hTr _ hspec _).mpr hne
  have hzL := congrArg Subtype.val hz
  rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, T.sem_kpFr m hTr,
    T.sem_frac_code m hTr, T.evP_denC m hTr.of_succ] at hzL
  simp only [pow_zero, one_mul, pow_one] at hzL
  obtain ⟨-, hne0, u, hu⟩ := T.kumRde_topT m MS.hyp hk n j hj0 hjn A B hsqc hdegpos ha0 hB z z.2
    (by rw [← hzL])
  have hn0 : (n : T.F m) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsol : rdeOKFr Fc ks lv m (topFr Fc ks m j n g A (degG (MO Fc ks m) B))
      (topRhs Fc ks m A B) = true := by
    refine (T.rdeOKFr_iff m hTm _ (MSm.rde _ (T.topFr_ok m j n hTm g A _)) _).mp ⟨u, ?_⟩
    rw [T.sem_topFr m j n hTm g A, topRhs, T.sem_redL' m hTm, (T.MP m hTm).sem_mul,
      (T.MP m hTm).sem_inv, logDeriv]
    have hu' := hu
    simp only [MTower.bX] at hu'
    push_cast
    field_simp
    linear_combination hu'
  rw [hsol] at htop
  exact Bool.noConfusion htop

end MTower

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The numerator of the residual** of the certificate `y₀ = Y/(tᵏ Aˡ⁻¹)` over `t²ᵏ Aˢ⁺¹`
(`s = l − 1`, `τ = tᵏ`): `B τ A^{s+1−l} − ((Y′ τ − Y τ′) A + (j/n − s) A′ Y τ)`: straight-line
polynomial arithmetic in `t`, no reduction of the coefficients (a zero test needs none, and a
reduction is a Euclidean algorithm: measured slower, after each operation or each product). -/
def krNum (m n j : ℕ) (A B Y : GPoly (LC m)) (kt l : ℕ) : GPoly (LC m) :=
  let O := MO Fc ks m
  let w := wKC (MO Fc ks m) (ks m)
  let Tk := monoG Fc ks m kt
  GPoly.sub O (GPoly.mul O (GPoly.mul O B Tk) (powG O A (l - 1 + 1 - l)))
    (GPoly.add O
      (GPoly.mul O (GPoly.sub O (GPoly.mul O (GPoly.derivT O w Y) Tk)
        (GPoly.mul O Y (GPoly.derivT O w Tk))) A)
      (GPoly.smul O (mcst Fc ks m ((j : ℚ) / n - ((l - 1 : ℕ) : ℚ)))
        (GPoly.mul O (GPoly.derivT O w A) (GPoly.mul O Y Tk))))

/-- **The checker**: the decision of `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A`, `t = exp g` on top, from a
certificate `y₀ = Y/(tᵏ Aˡ⁻¹)` and a polynomial `B₁` (both untrusted). `A(0)` is not a constant
times an `n`-th power (`krZ`); the residual `r = B/(tᵏ Aˡ) − (y₀′ + (j/n)(A′/A) y₀)` is `0`
(`some true`), or `r = B₁/A` (both read on the numerator `krNum`, polynomial arithmetic in `t`) with `B₁ ≠ 0` and no solution by the degree lemma (`deg B₁ < deg A`, or
`deg B₁ = deg A` and `B₁(0) = 0`, the kernel of `(j/n) A(0)′/A(0)` empty) or by the equation of
the top coefficient one level down (`deg B₁ ≥ deg A`): `some false`; `none` otherwise. -/
def krCert (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (Y B1 : GPoly (LC m)) :
    Option Bool :=
  let O := MO Fc ks m
  let Tk := monoG Fc ks m kt
  let r := krNum Fc ks m n j A B Y kt l
  if !(decide (1 < n) && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n)) then none
  else if O.isZero (A.getD 0 O.zero) then none
  else if (krZ Fc ks lv m n A).isSome then none
  else if GPoly.isZero O r then some true
  else if !GPoly.isZero O (GPoly.sub O r
      (GPoly.mul O B1 (GPoly.mul O Tk (GPoly.mul O Tk (powG O A (l - 1)))))) then none
  else if GPoly.isZero O B1 then none
  else if decide (degG O B1 ≤ degG O A) &&
      (degG O B1 != degG O A || O.isZero (B1.getD 0 O.zero)) &&
      ((prdeC Fc ks lv m (jnFr Fc ks m j n (A.getD 0 O.zero)) []).find?
        (fun r ↦ !O.isZero r.2)).isNone then some false
  else if !rdeOKFr Fc ks lv m (topFr Fc ks m j n g A (degG O B1)) (topRhs Fc ks m A B1) then
    some false
  else none

/-- Reduce the coefficients of a polynomial. -/
def rP (m : ℕ) (P : GPoly (LC m)) : GPoly (LC m) :=
  GPoly.trim (MO Fc ks m) (P.map (redL Fc ks m))

/-- The twisted derivative `P′ − k g′ P` of a polynomial in `t = exp g` (untrusted). -/
def dPolyU (m : ℕ) (g : LC m) (k : ℕ) (P : GPoly (LC m)) : GPoly (LC m) :=
  let O := MO Fc ks m
  rP Fc ks m (GPoly.sub O (GPoly.derivT O (wKC O (ks m)) P)
    (GPoly.smul O (O.mul (mcst Fc ks m (k : ℚ)) (O.deriv g)) P))

/-- The numerator of `y′ + f y` over `tᵏ Aˢ⁺¹` for `y = N/(tᵏ Aˢ)`:
`(N′ − k g′ N) A + (j/n − s) A′ N` (untrusted). -/
def lNumU (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (k s : ℕ) (N : GPoly (LC m)) :
    GPoly (LC m) :=
  let O := MO Fc ks m
  rP Fc ks m (GPoly.add O (GPoly.mul O (dPolyU Fc ks m g k N) A)
    (GPoly.smul O (mcst Fc ks m ((j : ℚ) / n - (s : ℚ))) (GPoly.mul O (dPolyU Fc ks m g 0 A) N)))

/-- **Hermite steps of the proposer** (untrusted), `A = a₁ t + a₀` of degree `1`: the state is
`(R, Y)`, the residual `R/(tᵏ Aˢ⁺²)` and the certificate `Y/(tᵏ Aˡ⁻¹)`; a term `N/(tᵏ Aˢ⁺¹)`,
`N` of degree `0`, removes the pole of order `s + 2` (`(j/n − (s+1)) A′ N ≡ R` modulo `A`: the
values at the root `−a₀/a₁`). -/
def krHermU (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (kt lm1 : ℕ) :
    ℕ → GPoly (LC m) × GPoly (LC m) → GPoly (LC m) × GPoly (LC m)
  | 0, st => st
  | s + 1, (R, Y) =>
    let O := MO Fc ks m
    let ρ := redL Fc ks m (O.neg (O.mul (A.getD 0 O.zero) (O.inv (A.getD 1 O.one))))
    let ev : GPoly (LC m) → LC m := fun P ↦
      redL Fc ks m (P.foldr (fun a acc ↦ O.add a (O.mul ρ acc)) O.zero)
    let dA := ev (dPolyU Fc ks m g 0 A)
    let N : GPoly (LC m) := [redL Fc ks m (O.mul (ev R)
      (O.inv (O.mul (mcst Fc ks m ((j : ℚ) / n - ((s + 1 : ℕ) : ℚ))) dA)))]
    let R' := rP Fc ks m (GPoly.divMod O (rP Fc ks m
      (GPoly.sub O R (lNumU Fc ks m n j g A kt (s + 1) N))) A).1
    krHermU m n j g A kt lm1 s
      (R', rP Fc ks m (GPoly.add O Y (GPoly.mul O N (powG O A (lm1 - (s + 1))))))

/-- **The polynomial part of the proposer** (untrusted, no power of `t` in the denominator):
while the residual is `R/A` with `deg R ≥ deg A`, the top coefficient by a Risch equation one
level down. -/
def krPeelU (m n j : ℕ) (g : LC m) (A : GPoly (LC m)) (lm1 : ℕ) :
    ℕ → GPoly (LC m) × GPoly (LC m) → GPoly (LC m) × GPoly (LC m)
  | 0, st => st
  | fuel + 1, (R, Y) =>
    let O := MO Fc ks m
    if GPoly.isZero O R || decide (degG O R < degG O A) then (R, Y) else
    match rdeSolFr Fc ks lv m (topFr Fc ks m j n g A (degG O R)) (topRhs Fc ks m A R) with
    | none => (R, Y)
    | some u =>
      let Pm := GPoly.monomial O (degG O R - degG O A) (redL Fc ks m u)
      let R' := rP Fc ks m (GPoly.sub O R (lNumU Fc ks m n j g A 0 0 Pm))
      if decide (degG O R ≤ degG O R') && !GPoly.isZero O R' then (R, Y)
      else krPeelU m n j g A lm1 fuel
        (R', rP Fc ks m (GPoly.add O Y (GPoly.mul O Pm (powG O A lm1))))

/-- **The proposer** (untrusted): one Hermite step (`l = 2`, `deg A = 1`, two levels below `t`; no
proposal for the other poles of order `≥ 2`: 13 s and more), then the polynomial part. The numerator `Y` of
the certificate `Y/(tᵏ Aˡ⁻¹)` and the numerator `B₁` of the residual `B₁/A`. -/
def krPropose (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) :
    GPoly (LC m) × GPoly (LC m) :=
  let O := MO Fc ks m
  if 2 < l ∨ (l = 2 ∧ (degG O A ≠ 1 ∨ 1 < m)) then ([], []) else
  let R0 := rP Fc ks m (if l = 0 then GPoly.mul O B A else B)
  let st := krHermU Fc ks m n j g A kt (l - 1) (l - 1) (R0, [])
  let st' := if kt = 0 then krPeelU Fc ks lv m n j g A (l - 1) (degG O st.1 + 2) st else st
  (st'.2, st'.1)

/-- **The decision by the checker on the proposed certificate.** -/
def krAuto (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  krCert Fc ks lv m n j g A B kt l (krPropose Fc ks lv m n j g A B kt l).1
    (krPropose Fc ks lv m n j g A B kt l).2

namespace MTower

variable {Fc} {ks} {lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

lemma aeval_toPolyR (m : ℕ) (h : T.Tr m) (p : GPoly (LC m)) :
    aeval (T.ts m) (GPoly.toPoly (T.MP m h) p) = T.evP m p :=
  T.aeval_toPoly (T.MP m h) (T.sem_MP m h) p

/-- The derivative of the value of a polynomial code. -/
lemma deriv_evP (m : ℕ) (h : T.Tr (m + 1)) (P : GPoly (LC m)) :
    (T.evP m P)′ = T.evP m (GPoly.derivT (MO Fc ks m) (wKC (MO Fc ks m) (ks m)) P) := by
  have hm : T.Tr m := h.of_succ
  rw [← T.aeval_toPolyR m hm, ← T.aeval_toPolyR m hm, GPoly.toPoly_derivT,
    T.toPoly_wKC m hm (T.lt_of_transcendental (h m (by omega)))]
  exact deriv_aeval_eq_implicitDeriv (T.ts m) (T.wPoly m) (T.deriv_ts_aeval m) _

/-- The value of the numerator of the residual. -/
lemma evP_krNum (m : ℕ) (h : T.Tr (m + 1)) (n j : ℕ) (A B Y : GPoly (LC m)) (k l : ℕ) :
    T.evP m (krNum Fc ks m n j A B Y k l) =
      T.evP m B * T.ts m ^ k * T.evP m A ^ (l - 1 + 1 - l) -
        (((T.evP m Y)′ * T.ts m ^ k - T.evP m Y * (T.ts m ^ k)′) * T.evP m A +
          (((j : ℚ) / n : L) - ((l - 1 : ℕ) : L)) *
            ((T.evP m A)′ * (T.evP m Y * T.ts m ^ k))) := by
  have hm : T.Tr m := h.of_succ
  have e := T.aeval_toPolyR m hm
  have hc : algebraMap (T.F m) L ((T.MP m hm).sem
      (mcst Fc ks m ((j : ℚ) / n - ((l - 1 : ℕ) : ℚ)))) = ((j : ℚ) / n : L) - ((l - 1 : ℕ) : L) := by
    change (((T.MP m hm).sem (mcst Fc ks m ((j : ℚ) / n - ((l - 1 : ℕ) : ℚ))) : T.F m) : L) = _
    rw [T.sem_mcst m hm]
    push_cast
    rfl
  have hL : T.evP m (krNum Fc ks m n j A B Y k l) =
      T.evP m B * T.evP m (monoG Fc ks m k) * T.evP m A ^ (l - 1 + 1 - l) -
        ((T.evP m (GPoly.derivT (MO Fc ks m) (wKC (MO Fc ks m) (ks m)) Y) *
            T.evP m (monoG Fc ks m k) -
          T.evP m Y * T.evP m (GPoly.derivT (MO Fc ks m) (wKC (MO Fc ks m) (ks m))
            (monoG Fc ks m k))) * T.evP m A +
          (((j : ℚ) / n : L) - ((l - 1 : ℕ) : L)) *
            (T.evP m (GPoly.derivT (MO Fc ks m) (wKC (MO Fc ks m) (ks m)) A) *
              (T.evP m Y * T.evP m (monoG Fc ks m k)))) := by
    rw [← e (krNum Fc ks m n j A B Y k l), ← hc]
    unfold krNum
    simp only [GPoly.toPoly_sub, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_smul,
      toPoly_powG_XE, map_sub, map_add, map_mul, map_pow, aeval_C, e]
  rw [hL, ← T.deriv_evP m h, ← T.deriv_evP m h, ← T.deriv_evP m h, T.evP_monoG m hm]

set_option maxHeartbeats 1600000 in
-- the unfolding of the checker
open Classical in
/-- **`krCert` is correct, for every certificate**: its answer is `krDecideC`'s (the Risch
equation has a solution iff the equation of the residual has one), hence the decision of
`∫ B θʲ/(tᵏ Aˡ)` for every realization of the tower and every `n`-th root `θ` of `A` generating
the field. -/
theorem krCert_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))]
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (Y B1 : GPoly (LC m)) (b : Bool)
    (hdec : krCert Fc ks lv m n j g A B k l Y B1 = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hspec := MS.rde _ (T.kpFr_ok m hTr j n A)
  have hiff := fun w ↦ T.rdeOKFr_iff (m + 1) hTr _ hspec w
  have ht0 : T.ts m ≠ 0 := fun h0 ↦ (hTr m (by omega)) (by rw [h0]; exact isAlgebraic_zero)
  have ha0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
  have hfL := T.sem_kpFr m hTr j n A
  have hy0L : (((T.MP (m + 1) hTr).sem ((Y, denC Fc ks m k (l - 1) A) : LC (m + 1)) :
      T.F (m + 1)) : L) = T.evP m Y / (T.ts m ^ k * T.evP m A ^ (l - 1)) := by
    rw [T.sem_frac_code m hTr, T.evP_denC m hTm]
  have hwL : (((T.MP (m + 1) hTr).sem ((B, denC Fc ks m k l A) : LC (m + 1)) :
      T.F (m + 1)) : L) = T.evP m B / (T.ts m ^ k * T.evP m A ^ l) := by
    rw [T.sem_frac_code m hTr, T.evP_denC m hTm]
  have hb1L : (((T.MP (m + 1) hTr).sem ((B1, denC Fc ks m 0 1 A) : LC (m + 1)) :
      T.F (m + 1)) : L) = T.evP m B1 / T.evP m A := by
    rw [T.sem_frac_code m hTr, T.evP_denC m hTm, pow_zero, one_mul, pow_one]
  have hres := Differential.kum_cert_resid (T.evP m A) (T.ts m ^ k) (T.evP m Y) ((j : ℚ) / n : L)
    (l - 1) ha0 (pow_ne_zero k ht0)
  have hnum := T.evP_krNum m hTr n j A B Y k l
  have hpow : T.evP m A ^ (l - 1 + 1) = T.evP m A ^ l * T.evP m A ^ (l - 1 + 1 - l) := by
    rw [← pow_add]; congr 1; omega
  -- the residual of the certificate
  have hkey : T.evP m B / (T.ts m ^ k * T.evP m A ^ l) -
      ((T.evP m Y / (T.ts m ^ k * T.evP m A ^ (l - 1)))′ + ((j : ℚ) / n : L) *
        logDeriv (T.evP m A) * (T.evP m Y / (T.ts m ^ k * T.evP m A ^ (l - 1)))) =
      T.evP m (krNum Fc ks m n j A B Y k l) / ((T.ts m ^ k) ^ 2 * T.evP m A ^ (l - 1 + 1)) := by
    rw [logDeriv, hres, hnum, hpow]
    have htk : T.ts m ^ k ≠ 0 := pow_ne_zero k ht0
    field_simp
  -- a zero numerator: the certificate is a solution
  have hE : T.evP m (krNum Fc ks m n j A B Y k l) = 0 →
      rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B, denC Fc ks m k l A) : LC (m + 1)) =
        true := by
    intro h0
    refine (hiff _).mp ⟨(T.MP (m + 1) hTr).sem ((Y, denC Fc ks m k (l - 1) A) : LC (m + 1)),
      Subtype.ext ?_⟩
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, hfL, hy0L, hwL]
    rw [h0, zero_div] at hkey
    linear_combination -hkey
  -- the residual `B₁/A`
  have hN : T.evP m (krNum Fc ks m n j A B Y k l) =
      T.evP m B1 * (T.ts m ^ k * (T.ts m ^ k * T.evP m A ^ (l - 1))) →
      rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B1, denC Fc ks m 0 1 A) : LC (m + 1)) =
        false →
      rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B, denC Fc ks m k l A) : LC (m + 1)) =
        false := by
    intro h0 hfalse
    refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    obtain ⟨y, hy⟩ := (hiff _).mpr ht
    have hyL := congrArg Subtype.val hy
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, hfL, hwL] at hyL
    have htrue := (hiff ((B1, denC Fc ks m 0 1 A) : LC (m + 1))).mp
      ⟨y - (T.MP (m + 1) hTr).sem ((Y, denC Fc ks m k (l - 1) A) : LC (m + 1)), Subtype.ext ?_⟩
    · rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    · have hsub : ∀ a b : T.F (m + 1), ((a - b : T.F (m + 1)) : L) = (a : L) - (b : L) :=
        fun _ _ ↦ rfl
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv,
        hsub, map_sub, hfL, hy0L, hb1L]
      have hq : T.evP m (krNum Fc ks m n j A B Y k l) /
          ((T.ts m ^ k) ^ 2 * T.evP m A ^ (l - 1 + 1)) = T.evP m B1 / T.evP m A := by
        have htk : T.ts m ^ k ≠ 0 := pow_ne_zero k ht0
        rw [h0, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 htk) (pow_ne_zero _ ha0)) ha0]
        ring
      linear_combination hyL + hkey + hq
  have hzOf : ¬(krZ Fc ks lv m n A).isSome = true → krZ Fc ks lv m n A = none := by
    intro h
    simpa using h
  have hjs : ¬(!(decide (1 < n) && decide (0 < j) && decide (j < n) &&
      decide (Nat.Coprime j n))) = true → 0 < j ∧ j < n := by
    intro h1
    have h1' : (decide (1 < n) && decide (0 < j) && decide (j < n) &&
        decide (Nat.Coprime j n)) = true := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    exact ⟨h1'.1.1.2, h1'.1.2⟩
  have hB1v : GPoly.isZero (MO Fc ks m) (GPoly.sub (MO Fc ks m) (krNum Fc ks m n j A B Y k l)
      (GPoly.mul (MO Fc ks m) B1 (GPoly.mul (MO Fc ks m) (monoG Fc ks m k)
        (GPoly.mul (MO Fc ks m) (monoG Fc ks m k) (powG (MO Fc ks m) A (l - 1)))))) = true →
      T.evP m (krNum Fc ks m n j A B Y k l) =
        T.evP m B1 * (T.ts m ^ k * (T.ts m ^ k * T.evP m A ^ (l - 1))) := by
    intro h5
    have h5' := congrArg (aeval (T.ts m)) ((GPoly.isZero_iff (T.MP m hTm) _).mp h5)
    simp only [GPoly.toPoly_sub, GPoly.toPoly_mul, toPoly_powG_XE, map_sub, map_mul,
      map_pow, map_zero, T.aeval_toPolyR m hTm, T.evP_monoG m hTm] at h5'
    linear_combination h5'
  have hfin : ∀ b' : Bool, ¬(!(decide (1 < n) && decide (0 < j) && decide (j < n) &&
      decide (Nat.Coprime j n))) = true →
      ¬(MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = true →
      ¬(krZ Fc ks lv m n A).isSome = true →
      rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B, denC Fc ks m k l A) : LC (m + 1)) = b' →
      (HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ ^ j) ↔ b' = true) := by
    intro b' h1 h2 h3 hb'
    have hdec' : krDecideC Fc ks lv m n j A B k l (fun fK ↦ searchCert fK n) [] 0 (fun _ ↦ 0) =
        some b' := by
      unfold krDecideC
      dsimp only
      rw [if_neg h1, if_neg h2, hzOf h3, hb']
    exact T.krDecideC_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen B k l [] 0
      (fun _ ↦ 0) _ b' hdec'
  unfold krCert at hdec
  dsimp only at hdec
  split_ifs at hdec with h1 h2 h3 h4 h5 h6 h7 h8
  · -- the certificate is a solution
    obtain rfl := (Option.some.inj hdec).symm
    refine hfin true h1 h2 h3 (hE ?_)
    rw [← T.aeval_toPolyR m hTm, (GPoly.isZero_iff (T.MP m hTm) _).mp h4, map_zero]
  · -- the degree lemma on the residual
    obtain rfl := (Option.some.inj hdec).symm
    obtain ⟨hj0, hjn⟩ := hjs h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none] at h7
    obtain ⟨⟨hdB, hB0⟩, hfind⟩ := h7
    have hB0' : degG (MO Fc ks m) B1 = degG (MO Fc ks m) A →
        (MO Fc ks m).isZero (B1.getD 0 (MO Fc ks m).zero) = true := by
      intro hdd
      rcases hB0 with hB0 | hB0
      · exact absurd hdd hB0
      · exact hB0
    have hfalse := T.rdeOKFr_kum_false hmon hdeg m hn hc hk n j hj0 hjn A B1 hsqc hdegpos
      (by simpa using h2) (by simpa using h6) hdB hB0' hfind
    exact hfin false h1 h2 h3 (hN (hB1v (by simpa using h5)) hfalse)
  · -- the top coefficient of the residual
    obtain rfl := (Option.some.inj hdec).symm
    obtain ⟨hj0, hjn⟩ := hjs h1
    have hfalse := T.rdeOKFr_kum_top_false (lv := lv) hmon hdeg m hn hc hk n j hj0 hjn A B1 hsqc
      hdegpos (by simpa using h2) (by simpa using h6) (by simpa using h8)
    exact hfin false h1 h2 h3 (hN (hB1v (by simpa using h5)) hfalse)

/-- **`krAuto` is correct** (`krCert_correct` on the proposed certificate). -/
theorem krAuto_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))]
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : krAuto Fc ks lv m n j g A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ ^ j) ↔ b = true :=
  T.krCert_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen B k l _ _ b hdec

end MTower

end Curves.MT
