import RischTragerBronstein.Computable.Hermite
import RischTragerBronstein.Computable.EuclidDegree
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A fast squarefreeness test over `ℚ` (reduction modulo a prime, exact fallback)

`CPoly.squarefreeCheck s` runs the extended Euclidean algorithm on `s` and `s′` over `ℚ`; on the
norm polynomials of `NFC.rootsInZ` (degree 30–60) the coefficients explode and one call can take
more than 20 s (a164's profile of the `--ref` timeouts).

`SqfFast.sqfQ s` first clears the denominators of `s` (`t = L s`, checked to be integral at run
time), reduces `t` modulo a prime `p` that does not divide its leading coefficient, and runs the
same test over `ZMod p`. If `t mod p` is coprime to its derivative, so is `s` over `ℚ`
(`coprime_of_mod`: a common factor over `ℚ` gives a primitive integral common factor `G` with the
same degree, whose leading coefficient divides that of `t`, so `G mod p` is a nonconstant common
factor of `t mod p` and its derivative). Otherwise (an unlucky prime, or `s` not squarefree) it
falls back to `squarefreeCheck`. Hence `sqfQ_eq : sqfQ s = squarefreeCheck s`: same value,
so every caller keeps its behaviour.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace CPoly.SqfFast

/-! ### Lifting coprimality from `ZMod p` to `ℚ` -/

/-- A nonzero `g ∈ ℚ[x]` has a primitive integral multiple `G` of the same degree that divides
every integral polynomial whose image `g` divides. -/
lemma prim_dvd {g : ℚ[X]} (hg0 : g ≠ 0) :
    ((IsLocalization.integerNormalization (nonZeroDivisors ℤ) g).primPart).natDegree =
        g.natDegree ∧
      ∀ FZ : ℤ[X], FZ ≠ 0 → g ∣ FZ.map (Int.castRingHom ℚ) →
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) g).primPart ∣ FZ := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  obtain ⟨b, hb, hG⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  set G0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have eG : G0.map (Int.castRingHom ℚ) = C (b : ℚ) * g := by
    change G0.map (algebraMap ℤ ℚ) = _
    rw [hG, ← smul_eq_C_mul]; exact (Int.cast_smul_eq_zsmul ℚ b g).symm
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hG00 : G0 ≠ 0 := fun h ↦ by
    rw [h, Polynomial.map_zero] at eG
    exact mul_ne_zero (C_ne_zero.mpr hbQ) hg0 eG.symm
  have hdeg0 : G0.natDegree = g.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj G0, eG, natDegree_C_mul hbQ]
  refine ⟨by rw [natDegree_primPart, hdeg0], fun FZ hF hg ↦ ?_⟩
  have h1 : G0.primPart ∣ FZ.primPart := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart G0)]
    have e1 : G0.map (Int.castRingHom ℚ) =
        C ((G0.content : ℤ) : ℚ) * G0.primPart.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [G0.eq_C_content_mul_primPart]
      simp
    have e2 : FZ.map (Int.castRingHom ℚ) =
        C ((FZ.content : ℤ) : ℚ) * FZ.primPart.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [FZ.eq_C_content_mul_primPart]
      simp
    have hc2 : ((FZ.content : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (content_eq_zero_iff.not.mpr hF)
    have h3 : G0.primPart.map (Int.castRingHom ℚ) ∣ g :=
      ⟨C (((G0.content : ℤ) : ℚ) * (b : ℚ)⁻¹), by
        have : g = C ((b : ℚ)⁻¹) * G0.map (Int.castRingHom ℚ) := by
          rw [eG, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hbQ, C_1, one_mul]
        rw [this, e1, C_mul]; ring⟩
    have h4 : G0.primPart.map (Int.castRingHom ℚ) ∣ FZ.map (Int.castRingHom ℚ) := h3.trans hg
    rw [e2] at h4
    exact (IsUnit.dvd_mul_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc2))).mp h4
  exact h1.trans (primPart_dvd FZ)

/-- **Coprimality lifts from a good prime.** If the leading coefficient of `F ∈ ℤ[x]` is a unit
modulo `p` and `F mod p` is coprime to its derivative, then `F` is coprime to its derivative
over `ℚ`. -/
theorem coprime_of_mod {F : ℤ[X]} (p : ℕ) [Fact p.Prime]
    (hlc : Int.castRingHom (ZMod p) F.leadingCoeff ≠ 0)
    (hcop : IsCoprime (F.map (Int.castRingHom (ZMod p)))
      (derivative (F.map (Int.castRingHom (ZMod p))))) :
    IsCoprime (F.map (Int.castRingHom ℚ)) (derivative (F.map (Int.castRingHom ℚ))) := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hlc
  set f := F.map (Int.castRingHom ℚ) with hf
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hF0
  set g := EuclideanDomain.gcd f (derivative f) with hgdef
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f (derivative f)
  by_cases hu : IsUnit g
  · obtain ⟨u, hu'⟩ := hu
    refine ⟨↑u⁻¹ * EuclideanDomain.gcdA f (derivative f),
      ↑u⁻¹ * EuclideanDomain.gcdB f (derivative f), ?_⟩
    have h1 : (↑u⁻¹ : ℚ[X]) * ↑u = 1 := Units.inv_mul u
    rw [← hgdef, ← hu'] at hbez
    linear_combination (-(↑u⁻¹ : ℚ[X])) * hbez + h1
  · exfalso
    have hg0 : g ≠ 0 := fun h ↦ hf0 (EuclideanDomain.gcd_eq_zero_iff.mp h).1
    have hdeg : 0 < g.natDegree := by
      rcases Nat.eq_zero_or_pos g.natDegree with h | h
      · exact absurd ((isUnit_iff_degree_eq_zero).mpr (by rw [degree_eq_natDegree hg0, h]; rfl)) hu
      · exact h
    obtain ⟨hGd, hGdvd⟩ := prim_dvd hg0
    set G := (IsLocalization.integerNormalization (nonZeroDivisors ℤ) g).primPart
    have h1 : G ∣ F := hGdvd F hF0 (EuclideanDomain.gcd_dvd_left _ _)
    have h2 : G ∣ derivative F := by
      by_cases hd : derivative F = 0
      · rw [hd]; exact dvd_zero _
      · refine hGdvd _ hd ?_
        rw [← derivative_map]; exact EuclideanDomain.gcd_dvd_right _ _
    have hlcG : Int.castRingHom (ZMod p) G.leadingCoeff ≠ 0 := by
      obtain ⟨H, hH⟩ := h1
      intro h0; apply hlc
      rw [hH, leadingCoeff_mul, map_mul, h0, zero_mul]
    have hGm := natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod p)) hlcG
    have hu2 : IsUnit (G.map (Int.castRingHom (ZMod p))) :=
      hcop.isUnit_of_dvd' (Polynomial.map_dvd _ h1)
        (by rw [derivative_map]; exact Polynomial.map_dvd _ h2)
    have := natDegree_eq_zero_of_isUnit hu2
    omega

/-! ### Lists -/

lemma toPoly_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (l : List A) :
    toPoly (l.map φ) = (toPoly l).map φ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [toPoly_cons, ih]

lemma leadingCoeff_toPoly {A : Type*} [CommRing A] (l : List A) (h : l.getLastD 0 ≠ 0) :
    (toPoly l).leadingCoeff = l.getLastD 0 := by
  have hne : l ≠ [] := by rintro rfl; exact h rfl
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  have hlast : l.getD (l.length - 1) 0 = l.getLastD 0 := by
    rw [List.getLastD_eq_getLast? , List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have hc : (toPoly l).coeff (l.length - 1) = l.getLastD 0 := by rw [coeff_toPoly, hlast]
  have hle : (toPoly l).natDegree ≤ l.length - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toPoly]
    exact List.getD_eq_default _ _ (by omega)
  have hdeg : (toPoly l).natDegree = l.length - 1 :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact h))
  rw [leadingCoeff, hdeg, hc]

/-! ### The test -/

/-- A common multiple of the denominators. -/
def denL (s : CPoly ℚ) : ℕ := s.foldl (fun l q ↦ Nat.lcm l q.den) 1

/-- The reduction test modulo `p`: `t = L s` integral (checked), leading coefficient nonzero
modulo `p`, and `t mod p` squarefree by the Euclidean test over `ZMod p`. -/
def modTest (p : ℕ) [Fact p.Prime] (s : CPoly ℚ) : Bool :=
  let t := smul (denL s : ℚ) s
  let S : CPoly (ZMod p) := t.map fun q ↦ ((q.num : ℤ) : ZMod p)
  t.all (fun q ↦ q.den == 1) && S.getLastD 0 != 0 && squarefreeCheck S

/-- Over a field, `squarefreeCheck` passes on every polynomial coprime to its derivative. -/
theorem squarefreeCheck_of_coprime {R : Type*} [Field R] [DecidableEq R] {s : CPoly R}
    (h : IsCoprime (toPoly s) (derivative (toPoly s))) : squarefreeCheck s = true := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨h1, h2⟩ := egcd_dvd s (deriv s)
  rw [toPoly_deriv] at h2
  have hG1 : toPoly (egcd s (deriv s)).1 ∣ 1 :=
    hab ▸ dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  have hG0 : toPoly (egcd s (deriv s)).1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hG1; exact one_ne_zero hG1
  have hdeg := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hG1)
  have hne : trim (egcd s (deriv s)).1 ≠ [] := fun h ↦ hG0 ((trim_eq_nil_iff _).mp h)
  rw [squarefreeCheck, beq_iff_eq, length_trim hne, hdeg]

/-- `squarefreeCheck` passing means coprime to the derivative. -/
theorem coprime_of_squarefreeCheck {R : Type*} [Field R] [DecidableEq R] {s : CPoly R}
    (h : squarefreeCheck s = true) : IsCoprime (toPoly s) (derivative (toPoly s)) := by
  rw [squarefreeCheck, beq_iff_eq] at h
  obtain ⟨γ, hγ⟩ := List.length_eq_one_iff.mp h
  obtain ⟨hγ0, hg⟩ := trim_singleton hγ
  have hbez := egcd_spec s (deriv s)
  rw [hg, toPoly_deriv] at hbez
  refine ⟨C γ⁻¹ * toPoly (egcd s (deriv s)).2.1, C γ⁻¹ * toPoly (egcd s (deriv s)).2.2, ?_⟩
  have : C γ⁻¹ * C γ = (1 : R[X]) := by rw [← C_mul, inv_mul_cancel₀ hγ0, C_1]
  linear_combination C γ⁻¹ * hbez + this

/-- **Soundness of the modular test.** -/
theorem modTest_sound (p : ℕ) [Fact p.Prime] {s : CPoly ℚ} (h : modTest p s = true) :
    squarefreeCheck s = true := by
  simp only [modTest, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hint, hlc⟩, hsq⟩ := h
  set t := smul (denL s : ℚ) s with ht
  set tZ : List ℤ := t.map (·.num)
  have htZ : tZ.map (Int.castRingHom ℚ) = t := by
    simp only [tZ, List.map_map]
    conv_rhs => rw [← List.map_id t]
    refine List.map_congr_left fun q hq ↦ ?_
    simp [Rat.coe_int_num_of_den_eq_one (hint q hq)]
  have hS : (t.map fun q ↦ ((q.num : ℤ) : ZMod p)) = tZ.map (Int.castRingHom (ZMod p)) := by
    simp [tZ, List.map_map, Function.comp_def]
  set F := toPoly tZ
  have hFQ : F.map (Int.castRingHom ℚ) = C (denL s : ℚ) * toPoly s := by
    rw [← toPoly_map, htZ, ht, toPoly_smul]
  have hFp : F.map (Int.castRingHom (ZMod p)) = toPoly (tZ.map (Int.castRingHom (ZMod p))) :=
    (toPoly_map _ _).symm
  rw [hS] at hlc hsq
  have hlast : (tZ.map (Int.castRingHom (ZMod p))).getLastD 0 =
      Int.castRingHom (ZMod p) (tZ.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
    cases tZ.getLast? <;> simp
  have hlast0 : tZ.getLastD 0 ≠ 0 := by
    intro h0; apply hlc; rw [hlast, h0, map_zero]
  have hlcF : Int.castRingHom (ZMod p) F.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_toPoly _ hlast0, ← hlast]; exact hlc
  have hcop := coprime_of_mod p hlcF (by rw [hFp]; exact coprime_of_squarefreeCheck hsq)
  rw [hFQ] at hcop
  apply squarefreeCheck_of_coprime
  have hL : (denL s : ℚ) ≠ 0 := by
    intro h0
    apply hlcF
    have : F.map (Int.castRingHom ℚ) = 0 := by rw [hFQ, h0, C_0, zero_mul]
    have hF0 : F = 0 := (Polynomial.map_eq_zero_iff Int.cast_injective).mp this
    rw [hF0, leadingCoeff_zero, map_zero]
  rw [derivative_mul, derivative_C, zero_mul, zero_add] at hcop
  exact hcop.of_mul_left_right.of_mul_right_right

/-! ### The fast test -/

/-- Two primes for the reduction (a third of a chance of failure for each is negligible; a
failure only costs the exact fallback). -/
abbrev p1 : ℕ := 1000003
/-- The second prime. -/
abbrev p2 : ℕ := 999983

instance fact_p1 : Fact (Nat.Prime p1) := ⟨by norm_num⟩
instance fact_p2 : Fact (Nat.Prime p2) := ⟨by norm_num⟩

/-- **The fast squarefreeness test**: modulo `p1`, then modulo `p2`, then the exact test. -/
def sqfQ (s : CPoly ℚ) : Bool :=
  modTest p1 (trim s) || modTest p2 (trim s) || squarefreeCheck s

/-- The modular tests alone (a sufficient condition: `modQ_sound`). -/
def modQ (s : CPoly ℚ) : Bool := modTest p1 (trim s) || modTest p2 (trim s)

/-- The modular test on the trimmed list decides for the list. -/
theorem modTest_trim_sound (p : ℕ) [Fact p.Prime] {s : CPoly ℚ} (h : modTest p (trim s) = true) :
    squarefreeCheck s = true := by
  apply squarefreeCheck_of_coprime
  have := coprime_of_squarefreeCheck (modTest_sound p h)
  rwa [toPoly_trim] at this

theorem modQ_sound {s : CPoly ℚ} (h : modQ s = true) : squarefreeCheck s = true := by
  unfold modQ at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact modTest_trim_sound p1 h1
  · exact modTest_trim_sound p2 h2

/-- `sqfQ` is `squarefreeCheck`. -/
theorem sqfQ_eq (s : CPoly ℚ) : sqfQ s = squarefreeCheck s := by
  unfold sqfQ
  by_cases h1 : modTest p1 (trim s) = true
  · rw [h1, modTest_trim_sound p1 h1]; rfl
  by_cases h2 : modTest p2 (trim s) = true
  · rw [h2, modTest_trim_sound p2 h2]; simp
  simp only [Bool.not_eq_true] at h1 h2
  rw [h1, h2]; rfl

end CPoly.SqfFast
