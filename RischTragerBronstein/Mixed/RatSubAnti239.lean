import RischTragerBronstein.Mixed.KumSubst
import RischTragerBronstein.Computable.RationalComplete

/-!
# (a239) The antiderivative behind a checked change of variables to a rational integrand

`ratSubCheck n p ks e U C A D` (the certificate `KumCert.ratSub` of `kumDecide`) checks, by the
zero test of the curve `yⁿ = p`, that `c u′ = 1` and `c e D(u) = A(u)` for `u = ⟦U⟧`,
`c = ⟦C⟧`: the integrand is `(A/D)(u) u′`. `kum_ratSub` concludes "elementary" by the existence
theorem for rational functions. Here the same check with the antiderivative stated:

* `deriv_aeval_chain`: `(P(u))′ = P′(u) u′` for `P ∈ ℚ[X]`, any `u`;
* **`kum_ratSub_anti`**: with `I = integrateRational A D` (Hermite's reduction, the library's
  rational integrator, `rationalCheck_integrateRational`),
  `⟦e⟧ = (gn(u)/gd(u) + Q(u))′ + (r(u)/s(u)) u′`, `s` squarefree, `deg r < deg s`, `s(u) ≠ 0`:
  the last term is the derivative of `∑_{s(α)=0} r(α)/s′(α) log(u − α)`
  (`hasElementaryIntegral_rootSum`).

So the rational function integrated in the new variable, read at `u = ⟦U⟧`, is an antiderivative
of the input by the identity the decision checks; nothing is differentiated and compared.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

/-- `(P(u))′ = P′(u) u′` for `P ∈ ℚ[X]`. -/
lemma deriv_aeval_chain {L : Type*} [Field L] [CharZero L] [Differential L] (u : L) (P : ℚ[X]) :
    (aeval u P)′ = aeval u (derivative P) * u′ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, derivative_add, map_add, hP, hQ, add_mul]
  | monomial n a =>
    simp only [aeval_monomial, derivative_monomial, eq_ratCast, Derivation.leibniz, smul_eq_mul,
      deriv_ratCast_L, mul_zero, add_zero]
    rcases n with _ | n
    · simp
    · rw [Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring

variable {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The antiderivative of an integrand that a checked change of variables makes rational**:
on every realization of the curve, with `u = ⟦U⟧` and `I = integrateRational A D`,
`⟦e⟧ = (gn(u)/gd(u) + Q(u))′ + (r(u)/s(u)) u′`. -/
theorem kum_ratSub_anti (n : ℕ) (p : CPoly ℚ) (e U C : EE) (A D : CPoly ℚ)
    (hchk : ratSubCheck n p ks e U C A D = true)
    (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    evE (kumC n p) T nodes e =
        (aeval (evE (kumC n p) T nodes U) (toPoly (integrateRational A D).gn) /
            aeval (evE (kumC n p) T nodes U) (toPoly (integrateRational A D).gd) +
          aeval (evE (kumC n p) T nodes U) (toPoly (integrateRational A D).Q))′ +
        aeval (evE (kumC n p) T nodes U) (toPoly (integrateRational A D).r) /
          aeval (evE (kumC n p) T nodes U) (toPoly (integrateRational A D).s) *
          (evE (kumC n p) T nodes U)′ ∧
      aeval (evE (kumC n p) T nodes U) (toPoly (integrateRational A D).s) ≠ 0 ∧
      Squarefree (toPoly (integrateRational A D).s) ∧
      (toPoly (integrateRational A D).r).degree < (toPoly (integrateRational A D).s).degree := by
  simp only [ratSubCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hn0, hpz⟩, hDz⟩, hU⟩, -⟩, h1⟩, h2⟩ := hchk
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  set uu := evE (kumC n p) T nodes U with huu
  set cc := evE (kumC n p) T nodes C with hcc
  set ff := evE (kumC n p) T nodes e with hff
  have e1 := zeroE_spec n p _ h1 T nodes
  simp only [EE.sub, evE] at e1
  rw [evE_dE n hn0 p hp T nodes U hU] at e1
  have hcu : cc * uu′ = 1 := by
    have : cc * uu′ + -((1 : ℚ) : L) = 0 := e1
    rw [Rat.cast_one] at this
    linear_combination this
  have hu0 : uu′ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcu; exact zero_ne_one hcu
  have e2 := zeroE_spec n p _ h2 T nodes
  simp only [EE.sub, evE, evE_polyAt] at e2
  have hsum : cc * ff * aeval uu (toPoly D) = aeval uu (toPoly A) := by
    linear_combination e2
  -- `u` is transcendental over the constants: a nonzero rational polynomial is nonzero at `u`
  have htr : Transcendental Cc uu := transcendental_of_deriv_ne_zero T.hC hu0
  have hne : ∀ P : ℚ[X], P ≠ 0 → aeval uu P ≠ 0 := fun P hP h0 ↦
    htr ⟨P.map (algebraMap ℚ Cc), (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hP,
      by rw [aeval_map_algebraMap]; exact h0⟩
  -- the certificate of the rational integrator
  have hrc := rationalCheck_integrateRational A D hD
  rw [rationalCheck, Bool.and_eq_true, decide_eq_true_eq] at hrc
  obtain ⟨hH, hlen⟩ := hrc
  rw [CPoly.hermiteCheck_iff] at hH
  obtain ⟨-, hgd, hs0, hid, hsqc⟩ := hH
  simp only [toPoly_add, toPoly_mul, toPoly_deriv] at hid
  have hid' := congrArg (aeval uu) hid
  simp only [map_mul, map_add, map_sub] at hid'
  have hd0 := hne _ hD
  have hg0 := hne _ hgd
  have hss := hne _ hs0
  refine ⟨?_, hss, squarefreeCheck_sound hsqc, degree_lt_of_trim_length_lt hlen⟩
  have hf : ff = aeval uu (toPoly A) / aeval uu (toPoly D) * uu′ := by
    rw [div_mul_eq_mul_div, eq_div_iff hd0]
    linear_combination uu′ * hsum - ff * aeval uu (toPoly D) * hcu
  have hq : aeval uu (toPoly A) / aeval uu (toPoly D) =
      (aeval uu (derivative (toPoly (integrateRational A D).gn)) *
          aeval uu (toPoly (integrateRational A D).gd) -
        aeval uu (toPoly (integrateRational A D).gn) *
          aeval uu (derivative (toPoly (integrateRational A D).gd))) /
        (aeval uu (toPoly (integrateRational A D).gd) *
          aeval uu (toPoly (integrateRational A D).gd)) +
      aeval uu (derivative (toPoly (integrateRational A D).Q)) +
      aeval uu (toPoly (integrateRational A D).r) /
        aeval uu (toPoly (integrateRational A D).s) := by
    field_simp
    linear_combination hid'
  rw [hf, hq, map_add, Derivation.leibniz_div, deriv_aeval_chain, deriv_aeval_chain,
    deriv_aeval_chain]
  simp only [smul_eq_mul]
  field_simp

end Curves.MT.Front
