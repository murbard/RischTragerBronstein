import RischTragerBronstein.Mixed.GCheckHom
import Mathlib.FieldTheory.KummerPolynomial

/-!
# The antiderivative check in every differential field, with radicals (a285)

`gCheck_spec_hom` (a276, `Mixed/GCheckHom.lean`) transports a check passed in a description
without radicals to every differential field in which the generators satisfy their equations.
It stops at `cRad`. Two things are missing there, and both are supplied here for a radical of
**prime degree** whose radicand is a **squarefree polynomial of positive degree in one atom**
that was added after the last radical (or is `x`, when there is no radical before):

1. **A specialization passes through an algebraic step** (`rad_step`): if `K ⇝ L` is a
   specialization, `E ↦ e ≠ 0`, `Yᵖ − E` is irreducible over `K` and `y : L` has `yᵖ = e`, then
   `K[Y]/(Yᵖ − E) ⇝ L`, `Y ↦ y`, is a specialization. The element `y` may be anything with
   `yᵖ = e`: nothing is asked of the degree of `y` over the image. (The relation is the one of
   `ratFunc_spec`, on quotients `P(Y)/Q(Y)` with `Q(y) ≠ 0`; it is functional because the
   quotient of a polynomial by the *monic* `Yᵖ − E` has its coefficients in the ring generated
   by the coefficients, `eval_eq_zero_of_dvd_rad`.)
2. **The formal model must be a field in which `Y` has degree `p`** (`Lev.rad` asks for the
   minimality `hmin`): `Yᵖ − E` irreducible over the formal field, which is an iterated field of
   rational functions. For `p` prime this is "`E` is not a `p`-th power" (Mathlib,
   `X_pow_sub_C_irreducible_of_prime`), proved here for `E = q(T)`, `q` squarefree of positive
   degree over `ℚ`, `T` a formal generator (`noRoot_aeval_X`: `K[T]` is integrally closed), and
   kept along the later transcendental generators (`NoRoot.ratFunc`). After a radical the
   statement is lost for the atoms before it (`√x` then `x^(1/4)`), hence the set `F` of
   **fresh atoms** of `HasFormalR`.

* `HasFormalR c g F`: a formal model of the description `c` with a specialization to the values
  `g`, in which every squarefree polynomial of positive degree in a fresh atom has no `p`-th root;
* `HasFormalR.base`, `.mono` (`.const`, `.exp`, `.log`, `.atan`, `.tan`), **`.rad`**;
* **`HasFormalR.spec`**, **`HasFormalR.elementary`**: the conclusion of `gCheck_spec_hom`.

Not covered: radicals of composite degree (Mathlib has the criterion for a prime exponent
only), radicands that are not a polynomial in one fresh atom (a product of two generators, a
second radical over the same variable): for those the irreducibility over the formal field is
not proved here, and when the radicand is a `p`-th power of the formal field it is false.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GenAnti

open CPoly Curves.LT

universe u

/-! ### Elements without a `p`-th root -/

/-- `a` has no `p`-th root in `K`. -/
def NoRoot (K : Type*) [Field K] (p : ℕ) (a : K) : Prop := ∀ b : K, b ^ p ≠ a

section NoRoot

variable {K : Type*} [Field K]

/-- A `p`-th root, in `K(T)`, of a polynomial is a polynomial (`K[T]` is integrally closed). -/
lemma ratFunc_root_poly {p : ℕ} (hp : 0 < p) (P : K[X]) (s : RatFunc K)
    (hs : s ^ p = algebraMap K[X] (RatFunc K) P) : ∃ r : K[X], r ^ p = P := by
  have hint : IsIntegral K[X] s :=
    ⟨X ^ p - C P, monic_X_pow_sub_C _ hp.ne', by simp [hs]⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨r, RatFunc.algebraMap_injective K ?_⟩
  rw [map_pow, hr, hs]

/-- **No new root of a constant** in the field of rational functions. -/
lemma NoRoot.ratFunc {p : ℕ} (hp : 0 < p) {a : K} (h : NoRoot K p a) :
    NoRoot (RatFunc K) p (algebraMap K (RatFunc K) a) := by
  intro s hs
  have hs' : s ^ p = algebraMap K[X] (RatFunc K) (C a) := by
    rw [hs, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  obtain ⟨r, hr⟩ := ratFunc_root_poly hp (C a) s hs'
  have hd : r.natDegree = 0 := by
    have h1 := congrArg natDegree hr
    rw [natDegree_pow, natDegree_C] at h1
    rcases Nat.mul_eq_zero.mp h1 with h0 | h0
    · omega
    · exact h0
  obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hd
  rw [← C_pow] at hr
  exact h b (C_injective hr)

/-- **A squarefree polynomial of positive degree has no `p`-th root** in `K(T)`, `p ≥ 2`. -/
lemma noRoot_of_squarefree {p : ℕ} (hp : 2 ≤ p) {P : K[X]} (hsq : Squarefree P)
    (hdeg : 0 < P.natDegree) : NoRoot (RatFunc K) p (algebraMap K[X] (RatFunc K) P) := by
  intro s hs
  obtain ⟨r, hr⟩ := ratFunc_root_poly (by omega) P s hs
  have hdvd : r * r ∣ P := ⟨r ^ (p - 2), by
    rw [← hr, ← pow_two, ← pow_add]
    congr 1
    omega⟩
  have hu : IsUnit P := by
    rw [← hr]
    exact (hsq r hdvd).pow p
  have := natDegree_eq_zero_of_isUnit hu
  omega

/-- The same for `q(T)`, `q` squarefree over `ℚ`. -/
lemma noRoot_aeval_X [CharZero K] {p : ℕ} (hp : 2 ≤ p) {q : ℚ[X]} (hq : Squarefree q)
    (hdeg : 0 < q.natDegree) : NoRoot (RatFunc K) p (aeval (RatFunc.X : RatFunc K) q) := by
  have e : aeval (RatFunc.X : RatFunc K) q =
      algebraMap K[X] (RatFunc K) (q.map (algebraMap ℚ K)) := by
    rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, ← aeval_map_algebraMap K,
      aeval_X_left_apply]
  rw [e]
  have hsep : (q.map (algebraMap ℚ K)).Separable :=
    ((PerfectField.separable_iff_squarefree).mpr hq).map
  refine noRoot_of_squarefree hp hsep.squarefree ?_
  rwa [natDegree_map]

end NoRoot

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-! ### A specialization through a radical -/

section RadStep

variable {K : Type} [Field K] [Differential K] [CharZero K]

lemma RP.pow {S : Spec K L} {p : K[X]} {P : L[X]} (h : RP S p P) :
    ∀ n : ℕ, RP S (p ^ n) (P ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    exact RP.one
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (RP.pow h n).mul h

/-- **A multiple of `Yᵖ − E` vanishes at `y`** (`yᵖ = e`, `E ↦ e`), whenever its coefficients
have values: the quotient by the monic `Yᵖ − E` is computed in the ring of the coefficients. -/
lemma eval_eq_zero_of_dvd_rad (S : Spec K L) {p : ℕ} (hp : 0 < p) {E : K} {e y : L}
    (hE : S.r E e) (hy : y ^ p = e) : ∀ (n : ℕ) (P : K[X]) (PL : L[X]), P.natDegree ≤ n →
      RP S P PL → (X ^ p - C E) ∣ P → PL.eval y = 0 := by
  have small : ∀ (P : K[X]) (PL : L[X]), P.natDegree < p → RP S P PL → (X ^ p - C E) ∣ P →
      PL.eval y = 0 := by
    intro P PL hlt h hdvd
    have hP : P = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (by
      rw [natDegree_X_pow_sub_C]
      exact hlt)
    subst hP
    rw [RP.fn h RP.zero, eval_zero]
  intro n
  induction n with
  | zero =>
    intro P PL hd h hdvd
    exact small P PL (by omega) h hdvd
  | succ n ih =>
    intro P PL hd h hdvd
    by_cases hlt : P.natDegree < p
    · exact small P PL hlt h hdvd
    · rw [not_lt] at hlt
      have hA : S.r (P.coeff P.natDegree) (PL.coeff P.natDegree) := h _
      have hRP1 : RP S (P - C (P.coeff P.natDegree) * X ^ (P.natDegree - p) * (X ^ p - C E))
          (PL - C (PL.coeff P.natDegree) * X ^ (P.natDegree - p) * (X ^ p - C e)) :=
        h.sub (((RP.C hA).mul (RP.X.pow _)).mul ((RP.X.pow _).sub (RP.C hE)))
      have hdvd1 : (X ^ p - C E) ∣
          P - C (P.coeff P.natDegree) * X ^ (P.natDegree - p) * (X ^ p - C E) :=
        dvd_sub hdvd (dvd_mul_left _ _)
      have hdeg1 : (P - C (P.coeff P.natDegree) * X ^ (P.natDegree - p) *
          (X ^ p - C E)).natDegree ≤ n := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have e1 : C (P.coeff P.natDegree) * X ^ (P.natDegree - p) * (X ^ p - C E) =
            C (P.coeff P.natDegree) * X ^ P.natDegree -
              C (P.coeff P.natDegree * E) * X ^ (P.natDegree - p) := by
          rw [mul_sub, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt, C_mul]
          ring
        rw [e1, coeff_sub, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        have h2 : ¬ N = P.natDegree - p := by omega
        rw [ite_eq_right h2, sub_zero]
        by_cases h3 : N = P.natDegree
        · rw [ite_eq_left h3, h3, sub_self]
        · rw [ite_eq_right h3, sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := ih _ _ hdeg1 hRP1 hdvd1
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hy, sub_self, mul_zero,
        sub_zero] at h1
      exact h1

/-- **A specialization extends to a radical extension**: `K[Y]/(Yᵖ − E) ⇝ L`, `Y ↦ y`, for any
`y` with `yᵖ = e`, when `E ↦ e ≠ 0` and `Yᵖ − E` is irreducible over `K`. The field
`K' = K[Y]/(Yᵖ − E)` has the derivation that extends the one of `K`; `Y` has degree `p` over
`K`. -/
theorem rad_step (S : Spec K L) (p : ℕ) (hp : 0 < p) (E : K) (e y : L) (hE : S.r E e)
    (he : e ≠ 0) (hy : y ^ p = e) (hirr : Irreducible (X ^ p - C E : K[X])) :
    ∃ (K' : Type) (_ : Field K') (_ : Differential K') (_ : CharZero K')
      (j : K →+* K') (_ : ∀ a : K, j a′ = (j a)′) (S' : Spec K' L) (Y : K'),
      Y ^ p = j E ∧ (∀ P : K[X], P.natDegree < p → (P.map j).eval Y = 0 → P = 0) ∧
      (∀ a u, S.r a u → S'.r (j a) u) ∧ S'.r Y y := by
  have hE0 : E ≠ 0 := fun h ↦ he (S.fn hE (h ▸ S.zero))
  obtain ⟨G, hG⟩ : ∃ G : K[X], G = X ^ p - C E := ⟨_, rfl⟩
  rw [← hG] at hirr
  have hGdeg : G.natDegree = p := by
    rw [hG]
    exact natDegree_X_pow_sub_C
  have : Fact (Irreducible G) := ⟨hirr⟩
  have : FiniteDimensional K (AdjoinRoot G) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  let : Differential (AdjoinRoot G) := differentialFiniteDimensional K (AdjoinRoot G)
  have hDA : DifferentialAlgebra K (AdjoinRoot G) := differentialAlgebraFiniteDimensional
  have hCZ : CharZero (AdjoinRoot G) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot G)).injective
  have hmkY : ∀ P : K[X], (P.map (algebraMap K (AdjoinRoot G))).eval (AdjoinRoot.root G) =
      AdjoinRoot.mk G P := fun P ↦ by
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq]
  have hYp : (AdjoinRoot.root G) ^ p = algebraMap K (AdjoinRoot G) E := by
    have h : AdjoinRoot.mk G (X ^ p - C E) = 0 := by
      rw [← hG]
      exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    rw [AdjoinRoot.algebraMap_eq]
    exact h
  have hjE : algebraMap K (AdjoinRoot G) E ≠ 0 := (_root_.map_ne_zero _).mpr hE0
  have hY0 : AdjoinRoot.root G ≠ 0 := fun h ↦ by
    rw [h, zero_pow hp.ne'] at hYp
    exact hjE hYp.symm
  have hY' : (AdjoinRoot.root G)′ =
      algebraMap K (AdjoinRoot G) (E′ / ((p : K) * E)) * AdjoinRoot.root G := by
    have h1 : ((AdjoinRoot.root G) ^ p)′ = (algebraMap K (AdjoinRoot G) E)′ := by rw [hYp]
    rw [Derivation.leibniz_pow, hDA.deriv_algebraMap] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    have hpK : ((p : ℕ) : AdjoinRoot G) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hs : (AdjoinRoot.root G) ^ p = (AdjoinRoot.root G) ^ (p - 1) * AdjoinRoot.root G :=
      (pow_sub_one_mul hp.ne' _).symm
    have hp1 := pow_ne_zero (p - 1) hY0
    rw [map_div₀, map_mul, map_natCast, ← h1, ← hYp, hs]
    field_simp
  have hmk' : ∀ P : K[X], (AdjoinRoot.mk G P)′ =
      AdjoinRoot.mk G (implicitDeriv (C (E′ / ((p : K) * E)) * X) P) := fun P ↦ by
    rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq]
    exact deriv_aeval_eq_implicitDeriv _ _ (by rw [hY', map_mul, aeval_C, aeval_X]) P
  have hy0 : y ≠ 0 := fun h ↦ by
    rw [h, zero_pow hp.ne'] at hy
    exact he hy.symm
  have hy' : y′ = e′ / ((p : L) * e) * y := by
    have h1 : (y ^ p)′ = e′ := by rw [hy]
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    have hpL : ((p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hs : y ^ p = y ^ (p - 1) * y := (pow_sub_one_mul hp.ne' _).symm
    have hp1 := pow_ne_zero (p - 1) hy0
    rw [← h1, ← hy, hs]
    field_simp
  have hderL : ∀ P : L[X], (P.eval y)′ =
      (implicitDeriv (C (e′ / ((p : L) * e)) * X) P).eval y := fun P ↦ by
    have h := deriv_aeval_eq_implicitDeriv y (C (e′ / ((p : L) * e)) * X) (by
      rw [hy']
      simp) P
    simpa only [coe_aeval_eq_eval] using h
  have hW : RP S (C (E′ / ((p : K) * E)) * X) (C (e′ / ((p : L) * e)) * X) :=
    (RP.C (S.div (S.deriv hE) (S.mul (S.natCast p) hE)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') he))).mul RP.X
  have hvan : ∀ (P : K[X]) (PL : L[X]), RP S P PL → AdjoinRoot.mk G P = 0 → PL.eval y = 0 := by
    intro P PL h h0
    refine eval_eq_zero_of_dvd_rad S hp hE hy _ P PL le_rfl h ?_
    rw [← hG]
    exact AdjoinRoot.mk_eq_zero.mp h0
  have hq0 : ∀ {Q : K[X]} {QL : L[X]}, RP S Q QL → QL.eval y ≠ 0 → AdjoinRoot.mk G Q ≠ 0 :=
    fun h hQ h0 ↦ hQ (hvan _ _ h h0)
  refine ⟨AdjoinRoot G, inferInstance, inferInstance, hCZ, algebraMap K (AdjoinRoot G),
    fun a ↦ (hDA.deriv_algebraMap a).symm, {
    r := fun f v ↦ ∃ (P Q : K[X]) (PL QL : L[X]), RP S P PL ∧ RP S Q QL ∧ QL.eval y ≠ 0 ∧
      f = AdjoinRoot.mk G P / AdjoinRoot.mk G Q ∧ v = PL.eval y / QL.eval y
    fn := ?_, rat := ?_, add := ?_, mul := ?_, neg := ?_, inv := ?_, deriv := ?_ },
    AdjoinRoot.root G, hYp, ?_, ?_, ?_⟩
  · rintro f u v ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
      ⟨P', Q', PL', QL', hP', hQ', hQy', hf, rfl⟩
    rw [div_eq_div_iff (hq0 hQ hQy) (hq0 hQ' hQy')] at hf
    have h2 : AdjoinRoot.mk G (P * Q' - P' * Q) = 0 := by
      rw [map_sub, map_mul, map_mul, hf, sub_self]
    have h4 := hvan _ _ ((hP.mul hQ').sub (hP'.mul hQ)) h2
    rw [eval_sub, eval_mul, eval_mul, sub_eq_zero] at h4
    rw [div_eq_div_iff hQy hQy']
    exact h4
  · intro c
    refine ⟨C (c : K), 1, C (c : L), 1, RP.C (S.rat c), RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, AdjoinRoot.mk_C, map_ratCast]
  · rintro a b u v ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
      ⟨P', Q', PL', QL', hP', hQ', hQy', rfl, rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', PL * QL' + QL * PL', QL * QL',
      (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQy hQy'
    · rw [div_add_div _ _ (hq0 hQ hQy) (hq0 hQ' hQy'), map_add, map_mul, map_mul, map_mul]
    · rw [div_add_div _ _ hQy hQy', eval_add, eval_mul, eval_mul, eval_mul]
  · rintro a b u v ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
      ⟨P', Q', PL', QL', hP', hQ', hQy', rfl, rfl⟩
    refine ⟨P * P', Q * Q', PL * PL', QL * QL', hP.mul hP', hQ.mul hQ', ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQy hQy'
    · rw [div_mul_div_comm, map_mul, map_mul]
    · rw [div_mul_div_comm, eval_mul, eval_mul]
  · rintro a u ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
    exact ⟨-P, Q, -PL, QL, hP.neg, hQ, hQy, by rw [map_neg, neg_div], by rw [eval_neg, neg_div]⟩
  · rintro a u ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩ hu
    have hPy : PL.eval y ≠ 0 := fun h ↦ hu (by rw [h, zero_div])
    exact ⟨Q, P, QL, PL, hQ, hP, hPy, by rw [inv_div], by rw [inv_div]⟩
  · rintro a u ⟨P, Q, PL, QL, hP, hQ, hQy, rfl, rfl⟩
    refine ⟨implicitDeriv (C (E′ / ((p : K) * E)) * X) P * Q -
        P * implicitDeriv (C (E′ / ((p : K) * E)) * X) Q, Q * Q,
      implicitDeriv (C (e′ / ((p : L) * e)) * X) PL * QL -
        PL * implicitDeriv (C (e′ / ((p : L) * e)) * X) QL, QL * QL,
      ((hW.implicit hP).mul hQ).sub (hP.mul (hW.implicit hQ)), hQ.mul hQ, ?_, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQy hQy
    · rw [Derivation.leibniz_div, hmk', hmk', map_sub, map_mul, map_mul, map_mul]
      simp only [smul_eq_mul]
      have hQ0 := hq0 hQ hQy
      field_simp
      try ring
    · rw [Derivation.leibniz_div, hderL, hderL, eval_sub, eval_mul, eval_mul, eval_mul]
      simp only [smul_eq_mul]
      field_simp
  · intro P hdeg h0
    rw [hmkY, AdjoinRoot.mk_eq_zero] at h0
    exact Polynomial.eq_zero_of_dvd_of_natDegree_lt h0 (by rw [hGdeg]; exact hdeg)
  · intro a u h
    refine ⟨C a, 1, C u, 1, RP.C h, RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  · refine ⟨X, 1, X, 1, RP.X, RP.one, by simp, ?_, by simp⟩
    rw [map_one, div_one, AdjoinRoot.mk_X]

/-- `step_formal` with the field named: `K' = K(T)`, the model transported along `K → K(T)`. -/
theorem step_formalX {α : Type} {O : COps α} (M : CField α K O) (S : Spec K L) (w : GPoly α)
    (WL : L[X]) (hW : RP S (GPoly.toPoly M w) WL) (t : L) (ht : t′ = WL.eval t) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    ∃ (hj : ∀ a : K, algebraMap K (RatFunc K) a′ = (algebraMap K (RatFunc K) a)′)
      (S' : Spec (RatFunc K) L),
      (RatFunc.X : RatFunc K)′ =
        (GPoly.toPoly (M.mapHom (algebraMap K (RatFunc K)) hj) w).eval RatFunc.X ∧
      (∀ p : GPoly α, (GPoly.toPoly (M.mapHom (algebraMap K (RatFunc K)) hj) p).eval
        RatFunc.X = 0 → GPoly.toPoly (M.mapHom (algebraMap K (RatFunc K)) hj) p = 0) ∧
      (∀ a u, S.r a u → S'.r (algebraMap K (RatFunc K) a) u) ∧ S'.r RatFunc.X t := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M w)
  obtain ⟨S', hl, hX⟩ := ratFunc_spec S (GPoly.toPoly M w) WL hW t ht
  have hDA := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly M w)
  have hj : ∀ a : K, algebraMap K (RatFunc K) a′ = (algebraMap K (RatFunc K) a)′ :=
    fun a ↦ (hDA.deriv_algebraMap a).symm
  have hev : ∀ p : GPoly α,
      (GPoly.toPoly (M.mapHom (algebraMap K (RatFunc K)) hj) p).eval RatFunc.X =
        algebraMap K[X] (RatFunc K) (GPoly.toPoly M p) := fun p ↦ by
    rw [GPoly.toPoly_mapHom, eval_map, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]
  refine ⟨hj, S', ?_, ?_, fun a u h ↦ hl _ u h, hX⟩
  · rw [hev]
    exact ratFuncOfDeriv_X _
  · intro p hp
    rw [hev] at hp
    have h0 : GPoly.toPoly M p = 0 := RatFunc.algebraMap_injective K (by rw [hp, map_zero])
    rw [GPoly.toPoly_mapHom, h0, Polynomial.map_zero]

end RadStep

/-! ### Formal models with fresh atoms -/

/-- **The fresh atoms**: every squarefree polynomial of positive degree over `ℚ` in the value of
an atom of `F` has no `p`-th root in `K`, for every `p ≥ 2`. -/
def Fresh (K : Type) [Field K] [CharZero K] (g : ℕ → K) (F : Set ℕ) : Prop :=
  ∀ j ∈ F, ∀ q : ℚ[X], Squarefree q → 0 < q.natDegree → ∀ p : ℕ, 2 ≤ p →
    NoRoot K p (aeval (g j) q)

/-- **A formal model with fresh atoms `F`**: `HasFormal`, and the atoms of `F` are fresh in the
formal field. -/
def HasFormalR (c : CLev) (g : ℕ → L) (F : Set ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : CharZero K) (l : Lev K c)
    (S : Spec K L), (∀ i, S.r (l.g i) (g i)) ∧ Fresh K l.g F

namespace HasFormalR

variable {c : CLev} {g : ℕ → L} {F : Set ℕ}

theorem hasFormal (hf : HasFormalR c g F) : HasFormal c g := by
  obtain ⟨K, iF, iD, iC, l, S, hg, -⟩ := hf
  exact ⟨K, iF, iD, iC, l, S, hg⟩

/-- **With a formal model, the check gives the antiderivative in `L`** — radicals included. -/
theorem spec (hf : HasFormalR c g F) (A : GAnti) (e : ME)
    (h : gCheck c.O c.atom A e = true) (hG : A.Good g e) : AntiSpec g A e :=
  hf.hasFormal.spec A e h hG

/-- **… and the integrand has an elementary integral there.** -/
theorem elementary (hf : HasFormalR c g F) (A : GAnti) (e : ME)
    (h : gCheck c.O c.atom A e = true) (hG : A.Good g e) : HasElementaryIntegral (e.ev g) :=
  (hf.spec A e h hG).elementary

/-- Fewer fresh atoms. -/
theorem mono_set (hf : HasFormalR c g F) {F' : Set ℕ} (h : F' ⊆ F) : HasFormalR c g F' := by
  obtain ⟨K, iF, iD, iC, l, S, hg, hfr⟩ := hf
  exact ⟨K, iF, iD, iC, l, S, hg, fun j hj ↦ hfr j (h hj)⟩

/-- **The base `ℚ(x)`**: every atom is `x`, and fresh. -/
theorem base (x : L) (hx : x′ = 1) : HasFormalR cBase (fun _ ↦ x) Set.univ := by
  let _ : Differential ℚ := ⟨0⟩
  have hd0 : ∀ a : ℚ, a′ = 0 := fun _ ↦ rfl
  let S0 : Spec ℚ L :=
    { r := fun a v ↦ v = (a : L)
      fn := by rintro a u v rfl rfl; rfl
      rat := fun q ↦ by simp
      add := by rintro a b u v rfl rfl; push_cast; rfl
      mul := by rintro a b u v rfl rfl; push_cast; rfl
      neg := by rintro a u rfl; push_cast; rfl
      inv := by rintro a u rfl _; push_cast; rfl
      deriv := by
        rintro a u rfl
        rw [hd0 a, deriv_ratCast']
        simp }
  have e1 : GPoly.toPoly (CField.ofDecidableField ℚ hd0) [1] = Polynomial.C 1 := by
    simp [GPoly.toPoly_cons, CField.ofDecidableField]
  let _ := ratFuncOfDeriv (GPoly.toPoly (CField.ofDecidableField ℚ hd0) [1])
  obtain ⟨hj, S, hT, -, -, hTx⟩ :=
    step_formalX (CField.ofDecidableField ℚ hd0) S0 [1] (Polynomial.C 1)
      (by rw [e1]; exact RP.C (S := S0) (a := 1) (u := 1) (by change (1 : L) = ((1 : ℚ) : L); simp))
      x (by rw [hx]; simp)
  have hT' : (RatFunc.X : RatFunc ℚ)′ = 1 := by
    rw [hT, GPoly.toPoly_cons]
    simp only [GPoly.toPoly_nil, mul_zero, add_zero, eval_C]
    exact CField.sem_one _
  refine ⟨RatFunc ℚ, inferInstance, inferInstance, inferInstance, baseLev RatFunc.X hT', S,
    fun i ↦ ?_, fun j _ q hq hdeg p hp ↦ ?_⟩
  · have := S.xMod hT' hx hTx xc
    rwa [sem_xc, sem_xc] at this
  · exact noRoot_aeval_X hp hq hdeg

/-- **One more generator `t′ = w(t)`**: it is fresh, and the fresh atoms stay fresh. -/
theorem mono (hf : HasFormalR c g F) (k : ℕ) (w : GPoly c.α) (t : L)
    (hw : ∀ (K : Type) [Field K] [Differential K] [CharZero K] (l : Lev K c) (S : Spec K L),
      (∀ i, S.r (l.g i) (g i)) → ∃ WL : L[X], RP S (GPoly.toPoly l.M w) WL ∧ t′ = WL.eval t) :
    HasFormalR (cMono k c w) (fun i ↦ if i = k then t else g i) (insert k F) := by
  obtain ⟨K, iF, iD, iC, l, S, hg, hfr⟩ := hf
  obtain ⟨WL, hW, ht⟩ := hw K l S hg
  let _ := ratFuncOfDeriv (GPoly.toPoly l.M w)
  obtain ⟨hj, S', hT, htr, hl, hTt⟩ := step_formalX l.M S w WL hW t ht
  let l0 : Lev (RatFunc K) c := ⟨l.M.mapHom (algebraMap K (RatFunc K)) hj,
    fun i ↦ (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom i), fun _ ↦ rfl⟩
  refine ⟨RatFunc K, inferInstance, ratFuncOfDeriv (GPoly.toPoly l.M w), inferInstance,
    l0.mono k w RatFunc.X hT htr, S', fun i ↦ ?_, fun j hj' q hq hdeg p hp ↦ ?_⟩
  · change S'.r (if i = k then RatFunc.X
      else (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom i)) (if i = k then t else g i)
    split_ifs
    · exact hTt
    · exact hl _ _ (by rw [l.hatom]; exact hg i)
  · change NoRoot (RatFunc K) p (aeval (if j = k then RatFunc.X
      else (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom j)) q)
    split_ifs with hjk
    · exact noRoot_aeval_X hp hq hdeg
    · have hjF : j ∈ F := (Set.mem_insert_iff.mp hj').resolve_left hjk
      have e : (l.M.mapHom (algebraMap K (RatFunc K)) hj).sem (c.atom j) =
          algebraMap K (RatFunc K) (l.g j) := by
        rw [← l.hatom]
        rfl
      rw [e, aeval_algebraMap_apply]
      exact (hfr j hjF q hq hdeg p hp).ratFunc (by omega)

/-- A constant `λ′ = 0`. -/
theorem const (hf : HasFormalR c g F) (k : ℕ) (lam : L) (hlam : lam′ = 0) :
    HasFormalR (cConst k c) (fun i ↦ if i = k then lam else g i) (insert k F) :=
  hf.mono k [] lam fun K _ _ _ l S hg ↦ ⟨0, RP.zero, by rw [hlam, eval_zero]⟩

/-- An exponential `t′ = a′ t`. -/
theorem exp (hf : HasFormalR c g F) (k : ℕ) (a : ME) (t : L) (ha : a.Good g)
    (ht : t′ = (a.ev g)′ * t) :
    HasFormalR (cExp k a c) (fun i ↦ if i = k then t else g i) (insert k F) := by
  refine hf.mono k _ t fun K _ _ _ l S hg ↦
    ⟨Polynomial.C 0 + Polynomial.X * (Polynomial.C ((a.ev g)′) + Polynomial.X * 0),
      RP.cons l.M (by rw [l.M.sem_zero]; exact S.zero)
        (RP.cons l.M (by rw [l.M.sem_deriv, l.sem_comp']; exact S.deriv (S.ev hg a ha))
          RP.zero), ?_⟩
  rw [ht]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero, zero_add]
  ring

/-- A logarithm `θ′ = a′/a`, `a ≠ 0`. -/
theorem log (hf : HasFormalR c g F) (k : ℕ) (a : ME) (θ : L) (ha : a.Good g)
    (h0 : a.ev g ≠ 0) (hθ : θ′ = (a.ev g)′ / a.ev g) :
    HasFormalR (cPrim k false a c) (fun i ↦ if i = k then θ else g i) (insert k F) := by
  refine hf.mono k [primCode c false a] θ fun K _ _ _ l S hg ↦
    ⟨Polynomial.C ((a.ev g)′ / a.ev g) + Polynomial.X * 0,
      RP.cons l.M (by
        rw [l.sem_primCode]
        exact S.div (S.deriv (S.ev hg a ha)) (S.ev hg a ha) h0) RP.zero, ?_⟩
  rw [hθ]
  simp

/-- An arctangent `θ′ = a′/(1 + a²)`, `1 + a² ≠ 0`. -/
theorem atan (hf : HasFormalR c g F) (k : ℕ) (a : ME) (θ : L) (ha : a.Good g)
    (h0 : 1 + a.ev g ^ 2 ≠ 0) (hθ : θ′ = (a.ev g)′ / (1 + a.ev g ^ 2)) :
    HasFormalR (cPrim k true a c) (fun i ↦ if i = k then θ else g i) (insert k F) := by
  refine hf.mono k [primCode c true a] θ fun K _ _ _ l S hg ↦
    ⟨Polynomial.C ((a.ev g)′ / (1 + a.ev g ^ 2)) + Polynomial.X * 0,
      RP.cons l.M (by
        rw [l.sem_primCode]
        exact S.div (S.deriv (S.ev hg a ha)) (S.add S.one (S.pow (S.ev hg a ha) 2)) h0)
        RP.zero, ?_⟩
  rw [hθ]
  simp

/-- A tangent `v′ = a′ (1 + v²)/2`. -/
theorem tan (hf : HasFormalR c g F) (k : ℕ) (a : ME) (v : L) (ha : a.Good g)
    (hv : v′ = (a.ev g)′ * (1 + v ^ 2) / 2) :
    HasFormalR (cTan k a c) (fun i ↦ if i = k then v else g i) (insert k F) := by
  refine hf.mono k _ v fun K _ _ _ l S hg ↦
    ⟨Polynomial.C (((1 / 2 : ℚ) : L) * (a.ev g)′) + Polynomial.X * (Polynomial.C 0 +
        Polynomial.X * (Polynomial.C (((1 / 2 : ℚ) : L) * (a.ev g)′) + Polynomial.X * 0)),
      RP.cons l.M (by
          rw [l.M.sem_mul, sem_ratCode, l.M.sem_deriv, l.sem_comp']
          exact S.mul (S.rat _) (S.deriv (S.ev hg a ha)))
        (RP.cons l.M (by rw [l.M.sem_zero]; exact S.zero)
          (RP.cons l.M (by
            rw [l.M.sem_mul, sem_ratCode, l.M.sem_deriv, l.sem_comp']
            exact S.mul (S.rat _) (S.deriv (S.ev hg a ha))) RP.zero)), ?_⟩
  rw [hv]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero]
  push_cast
  ring

/-- **A radical of prime degree** `yᵖ = a`, `a ≠ 0`, whose radicand has no `p`-th root in any
field in which the atoms of `F` are fresh. No atom is fresh after it. Nothing is asked of `y`
beyond `yᵖ = a`. -/
theorem rad (hf : HasFormalR c g F) (k p : ℕ) (hp : p.Prime) (a : ME) (y : L)
    (ha : a.Good g) (hy : y ^ p = a.ev g) (h0 : a.ev g ≠ 0)
    (hnr : ∀ (K : Type) [Field K] [Differential K] [CharZero K] (g' : ℕ → K),
      Fresh K g' F → NoRoot K p (a.ev g')) :
    HasFormalR (cRad k p a c) (fun i ↦ if i = k then y else g i) ∅ := by
  obtain ⟨K, iF, iD, iC, l, S, hg, hfr⟩ := hf
  have hE : S.r (a.ev l.g) (a.ev g) := S.ev hg a ha
  have hirr : Irreducible (X ^ p - C (a.ev l.g) : K[X]) :=
    X_pow_sub_C_irreducible_of_prime hp (hnr K l.g hfr)
  obtain ⟨K', iF', iD', iC', j, hj, S', Y, hY, hmin, hl, hYy⟩ :=
    rad_step S p hp.pos _ _ y hE h0 hy hirr
  let l0 : Lev K' c := ⟨l.M.mapHom j hj, fun i ↦ (l.M.mapHom j hj).sem (c.atom i), fun _ ↦ rfl⟩
  have hev : a.ev l0.g = j (a.ev l.g) := by
    rw [← l0.sem_comp', ← l.sem_comp']
    rfl
  refine ⟨K', iF', iD', iC', l0.rad k p hp.pos a Y (by rw [hY, hev]) (fun P hdeg h0' ↦ ?_), S',
    fun i ↦ ?_, fun j hj' ↦ absurd hj' (Set.notMem_empty j)⟩
  · change (GPoly.toPoly (l.M.mapHom j hj) P).natDegree < p at hdeg
    change (GPoly.toPoly (l.M.mapHom j hj) P).eval Y = 0 at h0'
    change GPoly.toPoly (l.M.mapHom j hj) P = 0
    rw [GPoly.toPoly_mapHom] at hdeg h0' ⊢
    rw [natDegree_map_eq_of_injective j.injective] at hdeg
    rw [hmin _ hdeg h0', Polynomial.map_zero]
  · change S'.r (if i = k then Y else (l.M.mapHom j hj).sem (c.atom i))
      (if i = k then y else g i)
    split_ifs
    · exact hYy
    · exact hl _ _ (by rw [l.hatom]; exact hg i)

end HasFormalR

/-! ### Radicands that are a polynomial in one atom -/

/-- An expression as a polynomial in the atom `j` (no inverse, no other atom). -/
def mePoly (j : ℕ) : ME → Option (CPoly ℚ)
  | .atom i => if i = j then some [0, 1] else none
  | .cst q => some [q]
  | .add a b => do
    let pa ← mePoly j a
    let pb ← mePoly j b
    pure (CPoly.add pa pb)
  | .mul a b => do
    let pa ← mePoly j a
    let pb ← mePoly j b
    pure (CPoly.mul pa pb)
  | .neg a => do
    let pa ← mePoly j a
    pure (CPoly.neg pa)
  | .inv _ => none

theorem mePoly_spec {K : Type u} [Field K] [Differential K] [CharZero K] (g : ℕ → K) (j : ℕ) :
    ∀ (a : ME) (P : CPoly ℚ), mePoly j a = some P →
      a.ev g = aeval (g j) (toPoly P) ∧ a.Good g
  | .atom i, P, h => by
    simp only [mePoly] at h
    split_ifs at h with hij
    simp only [Option.some.injEq] at h
    subst h
    subst hij
    exact ⟨by simp [ME.ev, toPoly_cons], trivial⟩
  | .cst q, P, h => by
    simp only [mePoly, Option.some.injEq] at h
    subst h
    exact ⟨by simp [ME.ev, toPoly_cons], trivial⟩
  | .add a b, P, h => by
    simp only [mePoly, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨Pa, ha, Pb, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := mePoly_spec g j a Pa ha
    obtain ⟨b1, b2⟩ := mePoly_spec g j b Pb hb
    exact ⟨by simp only [ME.ev, toPoly_add, map_add, a1, b1], a2, b2⟩
  | .mul a b, P, h => by
    simp only [mePoly, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨Pa, ha, Pb, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := mePoly_spec g j a Pa ha
    obtain ⟨b1, b2⟩ := mePoly_spec g j b Pb hb
    exact ⟨by simp only [ME.ev, toPoly_mul, map_mul, a1, b1], a2, b2⟩
  | .neg a, P, h => by
    simp only [mePoly, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨Pa, ha, rfl⟩ := h
    obtain ⟨a1, a2⟩ := mePoly_spec g j a Pa ha
    exact ⟨by simp only [ME.ev, toPoly_neg, map_neg, a1], a2⟩
  | .inv _, _, h => by simp [mePoly] at h

/-- **The check of a radicand**: a polynomial in the atom `j`, squarefree (`squarefreeCheck`:
the gcd with the derivative is a constant), of positive degree. -/
def radOK (j : ℕ) (a : ME) : Bool :=
  match mePoly j a with
  | some P => squarefreeCheck P && decide (2 ≤ (trim P).length)
  | none => false

/-- **A radical of prime degree of a checked radicand in a fresh atom.** -/
theorem HasFormalR.radPoly {c : CLev} {g : ℕ → L} {F : Set ℕ} (hf : HasFormalR c g F)
    (k p : ℕ) (hp : p.Prime) (a : ME) (y : L) (hy : y ^ p = a.ev g) (h0 : a.ev g ≠ 0)
    (j : ℕ) (hj : j ∈ F) (hr : radOK j a = true) :
    HasFormalR (cRad k p a c) (fun i ↦ if i = k then y else g i) ∅ := by
  unfold radOK at hr
  split at hr
  · next P hP =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hsq, hlen⟩ := hr
    have hsq' : Squarefree (toPoly P) := squarefreeCheck_sound hsq
    have hne : trim P ≠ [] := fun h ↦ by
      rw [h] at hlen
      simp at hlen
    have hdeg : 0 < (toPoly P).natDegree := by
      have := length_trim hne
      omega
    refine hf.rad k p hp a y (mePoly_spec g j a P hP).2 hy h0 fun K _ _ _ g' hfr ↦ ?_
    rw [(mePoly_spec g' j a P hP).1]
    exact hfr j hj (toPoly P) hsq' hdeg p hp.two_le
  · cases hr

end GenAnti
