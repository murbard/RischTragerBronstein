import RischTragerBronstein.Computable.Hermite
import RischTragerBronstein.Computable.EuclidDegree

/-!
# LogToAtan (Bronstein, *Symbolic Integration I*, §2.8; Rioboo)

For polynomials `A`, `B` over a field `K`, `logToAtan? A B` is a list of polynomials `w₁, …, w_k`
such that

  `d/dx ∑ 2·atan(w_j) = d/dx i·log((A + iB)/(A − iB)) = 2 (A′B − AB′)/(A² + B²)`.

No `i` and no real number occurs: the statement `logToAtan_spec` is the identity

  `∑ 2 w_j′ / (1 + w_j²) = 2 (A′B − AB′)/(A² + B²)`

between the values of the polynomials under ANY ring homomorphism `φ : K[X] →+* F` into a
differential field `F` (evaluation at an element `x`, or the inclusion into `K(x)`), under the
conditions that the denominators that occur, `A² + B²` and the `1 + w_j²`, are not zero in `F`
(these are the conditions under which the arctangents and the logarithm exist).

The recursion (after `A`, `B` are divided by their gcd):

* `B = 0`: no term;
* `B ∣ A`: the term `A/B`;
* `deg A < deg B`: the terms of `(−B, A)`;
* otherwise `B·D − A·C = γ`, a nonzero constant (extended Euclid, `D` reduced modulo `A`): the
  term `(A·D + B·C)/γ`, then the terms of `(D, C)`.

All arguments are polynomials (Rioboo's point: no discontinuity is introduced).  The recursion
runs on fuel; every algebraic fact it uses is checked on the way (`B·D − A·C = γ`, `γ ≠ 0`), so
that soundness needs no property of Euclid's algorithm.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace CPoly

namespace LTA

variable {K : Type*} [Field K] [DecidableEq K]

/-- The recursion of LogToAtan, on fuel. -/
def logToAtanAux : ℕ → CPoly K → CPoly K → Option (List (CPoly K))
  | 0, _, _ => none
  | n + 1, A, B =>
    if isZero B then some []
    else if isZero (divMod A B).2 then some [trim (divMod A B).1]
    else if (trim A).length < (trim B).length then logToAtanAux n (neg B) A
    else
      let e := egcd B (neg A)
      let γ := lead (trim e.1)
      let D := trim (divMod e.2.1 A).2
      let C := trim (divMod (sub (mul B D) [γ]) A).1
      if γ ≠ 0 ∧ isZero (sub (sub (mul B D) (mul A C)) [γ]) = true then
        (logToAtanAux n D C).map fun ws ↦ trim (smul γ⁻¹ (add (mul A D) (mul B C))) :: ws
      else none

/-- The fuel given to the recursion. -/
def fuel (A B : CPoly K) : ℕ := 2 * (A.length + B.length) + 4

/-- **LogToAtan**: the arguments `w` of the arctangents, `none` only for `A = B = 0`
(`logToAtan?_isSome`). -/
def logToAtan? (A B : CPoly K) : Option (List (CPoly K)) :=
  let g := trim (egcd A B).1
  if isZero g = false ∧ isZero (divMod A g).2 = true ∧ isZero (divMod B g).2 = true then
    logToAtanAux (fuel (trim (divMod A g).1) (trim (divMod B g).1))
      (trim (divMod A g).1) (trim (divMod B g).1)
  else none

/-- The list of arguments (empty when `logToAtan?` has no answer). -/
def logToAtan (A B : CPoly K) : List (CPoly K) := (logToAtan? A B).getD []

section Spec

variable {F : Type*} [Field F] [Differential F]

lemma one_add_div_sq (a b c d : F) (hG : b * d - a * c ≠ 0) :
    1 + ((a * d + b * c) / (b * d - a * c)) ^ 2 =
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) / (b * d - a * c) ^ 2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hG), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hG)]
  ring

/-- Both sides of the statement are unchanged when `a`, `b` are multiplied by `g ≠ 0`. -/
lemma scale_inv (a b g : F) (hg : g ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    2 * ((a * g)′ * (b * g) - a * g * (b * g)′) / ((a * g) ^ 2 + (b * g) ^ 2) =
      2 * (a′ * b - a * b′) / (a ^ 2 + b ^ 2) := by
  have h2 : (a * g) ^ 2 + (b * g) ^ 2 = (a ^ 2 + b ^ 2) * g ^ 2 := by ring
  rw [h2]
  simp only [Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

/-- The derivative of the arctangent of a quotient `(ad + bc)/(bd − ac)`: the addition formula
of the arctangent, differentiated. -/
lemma atan_add_deriv (a b c d : F) (hG : b * d - a * c ≠ 0) (h1 : a ^ 2 + b ^ 2 ≠ 0)
    (h2 : c ^ 2 + d ^ 2 ≠ 0) :
    ((a * d + b * c) / (b * d - a * c))′ / (1 + ((a * d + b * c) / (b * d - a * c)) ^ 2) =
      (a′ * b - a * b′) / (a ^ 2 + b ^ 2) + (c′ * d - c * d′) / (c ^ 2 + d ^ 2) := by
  have h3 := one_add_div_sq a b c d hG
  rw [h3, Derivation.leibniz_div]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

/-- The derivative of the arctangent of a quotient. -/
lemma atan_div_deriv (w b : F) (hb : b ≠ 0) (hw : 1 + w ^ 2 ≠ 0) :
    w′ / (1 + w ^ 2) = ((w * b)′ * b - w * b * b′) / ((w * b) ^ 2 + b ^ 2) := by
  have h : (w * b) ^ 2 + b ^ 2 = (1 + w ^ 2) * b ^ 2 := by ring
  rw [h]
  simp only [Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

variable (φ : K[X] →+* F)

/-- The value of a polynomial under `φ`. -/
noncomputable def ev (p : CPoly K) : F := φ (toPoly p)

/-- The sum of the derivatives of the terms `2·atan(w)`. -/
noncomputable def atanDeriv (ws : List (CPoly K)) : F :=
  (ws.map fun w ↦ 2 * (ev φ w)′ / (1 + ev φ w ^ 2)).sum

/-- **Soundness of the recursion.** -/
theorem logToAtanAux_spec : ∀ (n : ℕ) (A B : CPoly K) (ws : List (CPoly K)),
    logToAtanAux n A B = some ws → ev φ A ^ 2 + ev φ B ^ 2 ≠ 0 →
    (∀ w ∈ ws, 1 + ev φ w ^ 2 ≠ 0) →
    atanDeriv φ ws =
      2 * ((ev φ A)′ * ev φ B - ev φ A * (ev φ B)′) / (ev φ A ^ 2 + ev φ B ^ 2)
  | 0, A, B, ws, h, _, _ => by simp [logToAtanAux] at h
  | n + 1, A, B, ws, h, hAB, hw => by
    rw [logToAtanAux] at h
    split_ifs at h with hB hdiv hlt
    · -- `B = 0`
      obtain rfl := Option.some.inj h
      have hb : ev φ B = 0 := by rw [ev, (isZero_iff B).mp hB, map_zero]
      simp [atanDeriv, hb]
    · -- `B ∣ A`
      obtain rfl := Option.some.inj h
      have hsp := divMod_spec A B
      rw [(isZero_iff _).mp hdiv, add_zero] at hsp
      set w := ev φ (trim (divMod A B).1) with hwdef
      have ha : ev φ A = w * ev φ B := by
        rw [hwdef, ev, ev, ev, toPoly_trim, ← map_mul, ← hsp]
      have hw1 : 1 + w ^ 2 ≠ 0 := hw _ (List.mem_singleton.mpr rfl)
      have hb : ev φ B ≠ 0 := by
        intro hb
        rw [ha, hb] at hAB
        simp at hAB
      have := atan_div_deriv w (ev φ B) hb hw1
      simp only [atanDeriv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ha, mul_div_assoc, this, mul_div_assoc]
    · -- `deg A < deg B`
      have hnb : ev φ (neg B) = -ev φ B := by rw [ev, toPoly_neg, map_neg, ev]
      have hAB' : ev φ (neg B) ^ 2 + ev φ A ^ 2 ≠ 0 := by
        rw [hnb]
        intro h0
        apply hAB
        linear_combination h0
      rw [logToAtanAux_spec n (neg B) A ws h hAB' hw, hnb]
      have hd : (-ev φ B)′ = -(ev φ B)′ := map_neg _ _
      rw [hd]
      congr 1
      · ring
      · ring
    · -- the Euclidean step
      dsimp only at h
      split_ifs at h with hchk
      obtain ⟨hγ, hchk⟩ := hchk
      obtain ⟨ws', hws', rfl⟩ := Option.map_eq_some_iff.mp h
      set γ := lead (trim (egcd B (neg A)).1) with hγdef
      set D := trim (divMod (egcd B (neg A)).2.1 A).2 with hD
      set C := trim (divMod (sub (mul B D) [γ]) A).1 with hC
      have hid : toPoly B * toPoly D - toPoly A * toPoly C = Polynomial.C γ := by
        have := (isZero_iff _).mp hchk
        simp only [toPoly_sub, toPoly_mul, toPoly_cons, toPoly_nil, mul_zero, add_zero] at this
        linear_combination this
      have hG : ev φ B * ev φ D - ev φ A * ev φ C = φ (Polynomial.C γ) := by
        simp only [ev]
        rw [← map_mul, ← map_mul, ← map_sub, hid]
      have hγF : φ (Polynomial.C γ) ≠ 0 := by
        intro h0
        have h1 : φ (Polynomial.C γ) * φ (Polynomial.C γ⁻¹) = 1 := by
          rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hγ, Polynomial.C_1, map_one]
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      have hG0 : ev φ B * ev φ D - ev φ A * ev φ C ≠ 0 := by rw [hG]; exact hγF
      have hwv : ev φ (trim (smul γ⁻¹ (add (mul A D) (mul B C)))) =
          (ev φ A * ev φ D + ev φ B * ev φ C) / (ev φ B * ev φ D - ev φ A * ev φ C) := by
        have h1 : φ (Polynomial.C γ⁻¹) * φ (Polynomial.C γ) = 1 := by
          rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hγ, Polynomial.C_1, map_one]
        rw [hG, eq_div_iff hγF]
        simp only [ev, toPoly_trim, toPoly_smul, toPoly_add, toPoly_mul, map_mul, map_add]
        linear_combination (φ (toPoly A) * φ (toPoly D) + φ (toPoly B) * φ (toPoly C)) * h1
      have hw1 : 1 + ev φ (trim (smul γ⁻¹ (add (mul A D) (mul B C)))) ^ 2 ≠ 0 :=
        hw _ List.mem_cons_self
      have hDC : ev φ D ^ 2 + ev φ C ^ 2 ≠ 0 := by
        intro h0
        apply hw1
        rw [hwv]
        rw [one_add_div_sq _ _ _ _ hG0, add_comm (ev φ C ^ 2), h0, mul_zero, zero_div]
      have hCD : ev φ C ^ 2 + ev φ D ^ 2 ≠ 0 := by rwa [add_comm]
      have ih := logToAtanAux_spec n D C ws' hws' hDC
        (fun w hw' ↦ hw w (List.mem_cons_of_mem _ hw'))
      have hstep := atan_add_deriv (ev φ A) (ev φ B) (ev φ C) (ev φ D) hG0 hAB hCD
      rw [← hwv] at hstep
      have hsum : atanDeriv φ (trim (smul γ⁻¹ (add (mul A D) (mul B C))) :: ws') =
          2 * (ev φ (trim (smul γ⁻¹ (add (mul A D) (mul B C)))))′ /
            (1 + ev φ (trim (smul γ⁻¹ (add (mul A D) (mul B C)))) ^ 2) + atanDeriv φ ws' := by
        simp [atanDeriv]
      rw [hsum, ih, mul_div_assoc, hstep]
      field_simp
      ring

/-- **Soundness of LogToAtan**: for every ring homomorphism `φ` from `K[X]` into a differential
field, `∑ 2 w′/(1 + w²) = 2 (A′B − AB′)/(A² + B²)` for the values under `φ`, when the
denominators are not zero. -/
theorem logToAtan?_spec (A B : CPoly K) (ws : List (CPoly K)) (h : logToAtan? A B = some ws)
    (hAB : ev φ A ^ 2 + ev φ B ^ 2 ≠ 0) (hw : ∀ w ∈ ws, 1 + ev φ w ^ 2 ≠ 0) :
    atanDeriv φ ws =
      2 * ((ev φ A)′ * ev φ B - ev φ A * (ev φ B)′) / (ev φ A ^ 2 + ev φ B ^ 2) := by
  unfold logToAtan? at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨-, ha, hb⟩ := hc
  set g := trim (egcd A B).1 with hg
  have hA := divMod_spec A g
  have hB := divMod_spec B g
  rw [(isZero_iff _).mp ha, add_zero] at hA
  rw [(isZero_iff _).mp hb, add_zero] at hB
  have hAv : ev φ A = ev φ (trim (divMod A g).1) * ev φ g := by
    simp only [ev, toPoly_trim]
    rw [← map_mul, ← hA]
  have hBv : ev φ B = ev φ (trim (divMod B g).1) * ev φ g := by
    simp only [ev, toPoly_trim]
    rw [← map_mul, ← hB]
  have hg0 : ev φ g ≠ 0 := by
    intro h0
    rw [hAv, hBv, h0] at hAB
    simp at hAB
  have hab : ev φ (trim (divMod A g).1) ^ 2 + ev φ (trim (divMod B g).1) ^ 2 ≠ 0 := by
    intro h0
    apply hAB
    rw [hAv, hBv]
    linear_combination ev φ g ^ 2 * h0
  rw [logToAtanAux_spec φ _ _ _ ws h hab hw, hAv, hBv]
  exact (scale_inv _ _ _ hg0 hab).symm

end Spec

end LTA

end CPoly

#eval CPoly.LTA.logToAtan? ([0, 1] : CPoly ℚ) [1]
-- Bronstein's example 2.8.1: `(x³ − 2x) + i (x² − 1)`... here `A = x³ − 3x`, `B = x² − 2`
#eval CPoly.LTA.logToAtan? ([0, -3, 0, 1] : CPoly ℚ) [-2, 0, 1]
#eval CPoly.LTA.logToAtan? ([1, 0, 1] : CPoly ℚ) [0, 1]
