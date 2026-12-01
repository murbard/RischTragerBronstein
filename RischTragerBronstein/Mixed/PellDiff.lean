import RischTragerBronstein.Mixed.PellMulti
import RischTragerBronstein.Mixed.PellGlueC

/-!
# The Manin certificate with `diff` steps

The identity (L) `2A·δS − S·δA = T·(2A·Q′ − Q·A′)` of `pell_multi`, with `deg S < n`,
`deg Q ≤ g`, is a linear differential system for the coefficients `s` of `S`. A *row* is a vector
`a` with `a·s = ∑_{k<n} aₖ sₖ = 0` for every solution. `PellManin.Der P T g n a`: the row `a` is
derivable — the rows are closed under linear combinations and under the step

  `diff`: from a row `a` and a weight list `w` with `φ_w(2A Xᵏ) = aₖ` (`k < n`) and
  `φ_w(T(2A (Xᵏ)′ − Xᵏ A′)) = 0` (`k ≤ g`), the row `aₖ′ + φ_w(Xᵏ δA)`

(`a·s = 0` gives `a′·s + a·δs = 0`, and `φ_w` of (L) gives `a·δs = ∑ sₖ φ_w(Xᵏ δA)`). With `a = 0`
this is the algebraic step of `alg_cert_sound`. **`Der.sound`**: derivable rows vanish on the
solutions. `PellManin.CertD P g ts c`: the abscissae `ts` are constants and the row
`ν (1, c, c², …)`, `ν ≠ 0`, is derivable for `T = ∏ (X − t)`: then `S(c) = 0`.
**`pell_multi_none`**: Pell data at the points `ts` have multiplicity `0` at `c`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

section Def

variable {C : Type*} [Field C] [CharZero C] [Differential C]

/-- The derivable rows of the system (L). -/
inductive Der (P T : C[X]) (g n : ℕ) : (ℕ → C) → Prop
  | zero : Der P T g n fun _ ↦ 0
  | add (a b : ℕ → C) : Der P T g n a → Der P T g n b → Der P T g n fun k ↦ a k + b k
  | smul (f : C) (a : ℕ → C) : Der P T g n a → Der P T g n fun k ↦ f * a k
  | diff (a : ℕ → C) (w : List C) : Der P T g n a →
      (∀ k < n, phiW w (2 * P * X ^ k) = a k) →
      (∀ k < g + 1, phiW w (T * (2 * P * derivative (X ^ k) - X ^ k * derivative P)) = 0) →
      Der P T g n fun k ↦ (a k)′ + phiW w (X ^ k * dC P)
  | congr (a b : ℕ → C) : Der P T g n a → (∀ k < n, a k = b k) → Der P T g n b

/-- **The Manin certificate with `diff` steps** for `y² = P`, the points above the abscissae `ts`,
reading the point above `c`. -/
def CertD (P : C[X]) (g : ℕ) (ts : List C) (c : C) : Prop :=
  (∀ t ∈ ts, t′ = 0) ∧ ∃ (a : ℕ → C) (ν : C), ν ≠ 0 ∧
    Der P (ts.map fun t ↦ X - Polynomial.C t).prod g (g + ts.length) a ∧
    ∀ k < g + ts.length, a k = ν * c ^ k

end Def

section Sound

variable {C K : Type*} [Field C] [CharZero C] [Differential C]
variable [Field K] [CharZero K] [Differential K] [Algebra C K]

/-- **Soundness of the derivable rows.** -/
theorem Der.sound (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′) {P T : C[X]} {g n : ℕ}
    {a : ℕ → C} (h : Der P T g n a) (S Q : K[X]) (hSd : S.natDegree < n) (hQd : Q.natDegree ≤ g)
    (hL : 2 * P.map (algebraMap C K) * dC S - S * dC (P.map (algebraMap C K)) =
      T.map (algebraMap C K) * (2 * P.map (algebraMap C K) * derivative Q -
        Q * derivative (P.map (algebraMap C K)))) :
    ∑ k ∈ Finset.range n, algebraMap C K (a k) * S.coeff k = 0 := by
  set φ₀ := algebraMap C K with hφ₀
  induction h with
  | zero => simp
  | add a b _ _ iha ihb =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, iha, ihb, add_zero]
  | smul f a _ ih =>
    simp only [map_mul, mul_assoc]
    rw [← Finset.mul_sum, ih, mul_zero]
  | congr a b _ hab ih =>
    rw [← ih]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hab k (Finset.mem_range.mp hk)]
  | diff a w _ h0 hQ ih =>
    set φ := phiW (w.map φ₀) with hφ
    set A := P.map φ₀ with hA
    have h0' : ∀ k < n, φ (2 * A * X ^ k) = φ₀ (a k) := fun k hk ↦ by
      have e : 2 * A * X ^ k = (2 * P * X ^ k).map φ₀ := by
        simp only [hA, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_ofNat]
      rw [e, hφ, phiW_map, h0 k hk]
    have hQ' : ∀ k < g + 1,
        φ (T.map φ₀ * (2 * A * derivative (X ^ k) - X ^ k * derivative A)) = 0 := fun k hk ↦ by
      have e : T.map φ₀ * (2 * A * derivative (X ^ k) - X ^ k * derivative A) =
          (T * (2 * P * derivative (X ^ k) - X ^ k * derivative P)).map φ₀ := by
        simp only [hA, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_ofNat, derivative_map, derivative_X_pow, map_natCast,
          Polynomial.map_natCast]
      rw [e, hφ, phiW_map, hQ k hk, map_zero]
    have hS' : ∀ k, φ (X ^ k * dC A) = φ₀ (phiW w (X ^ k * dC P)) := fun k ↦ by
      have e : X ^ k * dC A = (X ^ k * dC P).map φ₀ := by
        rw [hA, dC_map hK, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      rw [e, hφ, phiW_map]
    have e1 : φ (2 * A * dC S) = ∑ k ∈ Finset.range n, (S.coeff k)′ * φ₀ (a k) := by
      have := lin_sum (φ ∘ₗ LinearMap.mulLeft K (2 * A)) (dC S) n
        (lt_of_le_of_lt (natDegree_dC_le S) hSd)
      change φ (2 * A * dC S) = _ at this
      rw [this]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      change (dC S).coeff k * φ (2 * A * X ^ k) = _
      rw [h0' k (Finset.mem_range.mp hk), coeff_dC]
    have e2 : φ (S * dC A) =
        ∑ k ∈ Finset.range n, S.coeff k * φ₀ (phiW w (X ^ k * dC P)) := by
      have := lin_sum (φ ∘ₗ LinearMap.mulRight K (dC A)) S n hSd
      change φ (S * dC A) = _ at this
      rw [this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change S.coeff k * φ (X ^ k * dC A) = _
      rw [hS' k]
    have e3 : φ (T.map φ₀ * (2 * A * derivative Q - Q * derivative A)) = 0 := by
      have := lin_sum (φ ∘ₗ LinearMap.mulLeft K (T.map φ₀) ∘ₗ
        (LinearMap.mulLeft K (2 * A) ∘ₗ derivative - LinearMap.mulRight K (derivative A))) Q
        (g + 1) (by omega)
      change φ (T.map φ₀ * (2 * A * derivative Q - Q * derivative A)) = _ at this
      rw [this]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      change Q.coeff k * φ (T.map φ₀ * (2 * A * derivative (X ^ k) - X ^ k * derivative A)) = 0
      rw [hQ' k (Finset.mem_range.mp hk), mul_zero]
    have hφL := congrArg φ hL
    rw [map_sub, e1, e2, e3] at hφL
    have hd := congrArg (fun z : K ↦ z′) ih
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, hK] at hd
    rw [Finset.sum_add_distrib] at hd
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    have e4 : ∑ k ∈ Finset.range n, φ₀ (a k) * (S.coeff k)′ =
        ∑ k ∈ Finset.range n, (S.coeff k)′ * φ₀ (a k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have e5 : ∑ k ∈ Finset.range n, S.coeff k * φ₀ (a k)′ =
        ∑ k ∈ Finset.range n, φ₀ (a k)′ * S.coeff k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have e6 : ∑ k ∈ Finset.range n, S.coeff k * φ₀ (phiW w (X ^ k * dC P)) =
        ∑ k ∈ Finset.range n, φ₀ (phiW w (X ^ k * dC P)) * S.coeff k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    linear_combination hd - e4 - e5 - hφL - e6

/-- **No Pell data with a positive multiplicity at the point read by the certificate.** -/
theorem pell_multi_none (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (P : C[X]) (p q : K[X]) (g : ℕ) (κ : K) {r : ℕ} (c : Fin r → C) (β : Fin r → K)
    (n : Fin r → ℕ) (hκ : κ ≠ 0) (hP : P.natDegree = 2 * g + 1)
    (hpd : p.natDegree ≤ ∑ j, n j) (hqd : q.natDegree + g + 1 ≤ ∑ j, n j)
    (hinj : Function.Injective c)
    (hKe : p * p - P.map (algebraMap C K) * (q * q) =
      Polynomial.C κ * ∏ j, (X - Polynomial.C (algebraMap C K (c j))) ^ (2 * n j))
    (hq : ∀ j, 0 < n j → q.eval (algebraMap C K (c j)) ≠ 0)
    (hp : ∀ j, 0 < n j → p.eval (algebraMap C K (c j)) + q.eval (algebraMap C K (c j)) * β j = 0)
    (j₀ : Fin r) (hβ : β j₀ ≠ 0) (hcert : CertD P g (List.ofFn c) (c j₀)) : n j₀ = 0 := by
  set φ₀ := algebraMap C K with hφ₀
  obtain ⟨hc', a, ν, hν, hder, ha⟩ := hcert
  rw [List.length_ofFn] at hder ha
  by_contra hn
  have hn' : 0 < n j₀ := Nat.pos_of_ne_zero hn
  have hr : 0 < r := j₀.pos
  obtain ⟨S, Q, hSd, hQd, hL, hv⟩ := pell_multi (P.map φ₀) p q g κ hr (fun j ↦ φ₀ (c j)) β n hκ
    (by rw [natDegree_map]; exact hP) hpd hqd
    (fun j ↦ by rw [hK, hc' (c j) (List.mem_ofFn.mpr ⟨j, rfl⟩), map_zero]) hKe hq hp
  have hT : ((List.ofFn c).map fun t ↦ X - Polynomial.C t).prod.map φ₀ =
      ∏ j, (X - Polynomial.C (φ₀ (c j))) := by
    rw [List.map_ofFn, List.prod_ofFn, Polynomial.map_prod]
    simp
  have hsum := hder.sound hK S Q hSd hQd (by rw [hT]; exact hL)
  have hev : φ₀ ν * S.eval (φ₀ (c j₀)) = 0 := by
    rw [eval_eq_sum_range' hSd, Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ha k (Finset.mem_range.mp hk), map_mul, map_pow]
    ring
  rw [hv j₀ hn'] at hev
  have hprod : ∏ i ∈ Finset.univ.erase j₀, (φ₀ (c j₀) - φ₀ (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp hi).1 (hinj (φ₀.injective h)).symm
  have h2 : (n j₀ : K) = 0 := by
    have h3 : φ₀ ν * (2 * β j₀ * ∏ i ∈ Finset.univ.erase j₀, (φ₀ (c j₀) - φ₀ (c i))) ≠ 0 :=
      mul_ne_zero ((map_ne_zero φ₀).mpr hν) (mul_ne_zero (mul_ne_zero two_ne_zero hβ) hprod)
    exact (mul_eq_zero.mp (by linear_combination hev :
      φ₀ ν * (2 * β j₀ * ∏ i ∈ Finset.univ.erase j₀, (φ₀ (c j₀) - φ₀ (c i))) * (n j₀ : K) = 0)
      ).resolve_left h3
  exact hn (by exact_mod_cast h2)

end Sound

end PellManin
