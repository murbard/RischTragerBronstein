import RischTragerBronstein.Mixed.TrigExp2Sum

/-!
# Sums of exponentials with complex characters `q + i s` over `ℚ(i)(x, v₁, v₂)` (a188)

`Mixed/TrigExp2Sum.lean` (a173) decides Laurent polynomials in top exponentials `exp(i r)`,
`r ∈ ℚ[x, v₁, v₂]`, over the two-level real exponential base `v₁ = exp(a₁(x))`,
`v₂ = exp(a₂(x, v₁))`: the characters are purely imaginary there, and the group
`A = i · ℚ[x, v₁, v₂]` of admissible logarithmic derivatives meets the logarithmic derivatives
of the base field only in `0`.

Here the top exponents are `r = q + i s` with `q, s ∈ ℚ[x, v₁, v₂]`
(`exp(exp(exp x)) cos x`, `exp(eˣ + exp(eˣ)) sin 2x`).  The group `i · ℚ[x, v₁, v₂] + ℚ[x, v₁, v₂]`
is **not** admissible (`lv₂ = a₂′` is the logarithmic derivative of `v₂`), so:

1. `Differential.XB.hom_exp2Base_gen`: `e′ = (q + κ s) e` (`q, s ∈ ℚ[x, v₁, v₂]`) has no non-zero
   solution in `Fl x [v₂, v₁]` as soon as `q + κ s ∉ ℤ lv₂ + ℤ lv₁`.
2. The group used is `A = ℤ q⋆ + i · ℚ[x, v₁, v₂]`, where `q⋆` is the common real part of the
   logarithmic derivatives of the top nodes with a real part (`xe2ReGate`: every real part is `0`
   or `q⋆`, and `deg_{v₂} q⋆ ≥ 1`); `m q⋆ + κ s ∈ ℤ lv₂ + ℤ lv₁` forces `s = 0`
   (`kappa_zero_SQ3`) and `m = 0` (degree in `v₂`).
3. In the polynomial reduction of `y′ + χ y = A` (`xe2_no_rde_gen`), the coefficient
   `χ₀ = q₀ + i s₀` of `v₂⁰` must not be `r lv₂ − k lv₁` (`r > 0`): this holds when `s₀ ≠ 0` or
   `q₀ = 0` (`xe2TermNonElemC` tests it on the codes of the real and imaginary parts).  Without
   this test the statement is false: `∫ eˣ exp(eˣ + exp(eˣ)) = exp(exp(eˣ)) = v₂⁻¹ exp(eˣ + exp eˣ)`
   has a denominator in `v₂`.

`Uni.xe2DecideC` (`xe2DecideC_ok : UOK xe2DecideC`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Base2C

variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

set_option maxHeartbeats 3200000 in
-- degree comparison and top-coefficient reduction in Fl x [v₂, v₁] = (Fl x [v₁])(v₂)
/-- **No exponential of `q + κ s` (`q, s ∈ ℚ[x, v₁, v₂]`) in `Fl x [v₂, v₁]`** unless
`q + κ s ∈ ℤ lv₂ + ℤ lv₁`: `e′ = (q + κ * s) * e` forces `e = 0`. -/
theorem hom_exp2Base_gen (x : E) (hx : x′ = 1) (v₁ lv₁ : E) (hv₁0 : v₁ ≠ 0)
    (hv₁ : v₁′ = lv₁ * v₁) (hl₁ : lv₁ ∈ PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ PX x, p′ = lv₁)
    (v₂ lv₂ : E) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₂ : lv₂ ∈ PXV x v₁) (hl₂_out : lv₂ ∉ (Fl x [] : Set E))
    (κ : E) (hκ' : κ′ = 0)
    (q s : E) (hq : q ∈ Uni.SQ ({x, v₁, v₂} : Set E)) (hs : s ∈ Uni.SQ ({x, v₁, v₂} : Set E))
    (hΛ : ∀ m k : ℤ, q + κ * s ≠ (m : E) * lv₂ + (k : E) * lv₁)
    (e : E) (he : e ∈ Fl x [v₂, v₁]) (h : e′ = (q + κ * s) * e) : e = 0 := by
  classical
  have htr2 := transcendental_exp2Base x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁
    v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have hgen₁ : GenP x [(v₁, lv₁)] := fun g hg ↦ by
    rw [List.mem_singleton.mp hg]
    exact ⟨hv₁0, hv₁, hl₁, hlp₁⟩
  have hcl : DerivClosed (Fl x [v₁]) := derivClosed_Fl' x [(v₁, lv₁)] hgen₁ hx
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [v₁] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr2
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have hinjM : Function.Injective (aeval v₂ : M[X] →ₐ[M] E) :=
    transcendental_iff_injective.mp htr2
  have hSQM : ∀ a : Uni.SQ ({x, v₁} : Set E), (a : E) ∈ M := fun a ↦ by
    rw [hMdef]; exact PXV_le_Fl x v₁ (SQ2_le_PXV x v₁ a.2)
  let φs : Uni.SQ ({x, v₁} : Set E) →+* M :=
    (Uni.SQ ({x, v₁} : Set E)).subtype.codRestrict M hSQM
  set η₂ : M := ⟨lv₂, by rw [hMdef]; exact PXV_le_Fl x v₁ hl₂⟩
  set κM : M := ⟨κ, by rw [hMdef]; exact const_mem_Fl x [v₁] hκ'⟩
  have hw₂ : v₂′ = aeval v₂ (C η₂ * X) := by
    rw [map_mul, aeval_C, aeval_X]; exact hv₂
  obtain ⟨Qq, rfl⟩ := SQ3_eval_v2 x v₁ v₂ hq
  obtain ⟨Qs, rfl⟩ := SQ3_eval_v2 x v₁ v₂ hs
  set Qm : M[X] := Qq.map φs + C κM * Qs.map φs
  have hQmv : aeval v₂ Qm = eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Qq +
      κ * eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Qs := by
    have hcomp : (algebraMap M E).comp φs = (Uni.SQ ({x, v₁} : Set E)).subtype :=
      RingHom.ext fun _ ↦ rfl
    have h1 : ∀ Q : (Uni.SQ ({x, v₁} : Set E))[X],
        aeval v₂ (Q.map φs) = eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Q := fun Q ↦ by
      rw [aeval_def, eval₂_map, hcomp]
    rw [map_add, map_mul, aeval_C, h1, h1]
    rfl
  have he' : e ∈ (M⟮v₂⟯ : IntermediateField M E) := by
    have h1 : e ∈ Fl x [v₁] ⊔ (constants E)⟮v₂⟯ := he
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨P, D, hPD⟩ := (mem_adjoin_simple_iff M e).mp he'
  by_cases hD0 : aeval v₂ D = 0
  · rw [hPD, hD0, div_zero]
  have hDne : D ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  by_cases hP0 : P = 0
  · rw [hPD, hP0, map_zero, zero_div]
  exfalso
  have hdP := deriv_aeval_eq_implicitDeriv v₂ (C η₂ * X) hw₂ P
  have hdD := deriv_aeval_eq_implicitDeriv v₂ (C η₂ * X) hw₂ D
  let _ : Differential M[X] := polynomialOfDeriv (C η₂ * X)
  have hdeg : ∀ Y : M[X], (implicitDeriv (C η₂ * X) Y).natDegree ≤ Y.natDegree := fun Y ↦
    Tower.natDegree_implicitDeriv_C_mul_X_le η₂ Y
  have hpoly : D * implicitDeriv (C η₂ * X) P - P * implicitDeriv (C η₂ * X) D =
      Qm * P * D := by
    apply hinjM
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, ← hdP, ← hdD, hQmv]
    rw [hPD, Derivation.leibniz_div] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    linear_combination h
  by_cases hd : Qm.natDegree = 0
  · set μM : M := Qm.coeff 0
    have hQmC : Qm = C μM := eq_C_of_natDegree_eq_zero hd
    have hμval : (μM : E) = eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Qq +
        κ * eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Qs := by
      rw [← hQmv, hQmC, aeval_C]
      rfl
    have hμ0PXV : (μM : E) ∈ PXV x v₁ := by
      have h1 : μM = φs (Qq.coeff 0) + κM * φs (Qs.coeff 0) := by
        simp only [μM, Qm, coeff_add, coeff_C_mul, coeff_map]
      rw [h1]
      exact add_mem (SQ2_le_PXV x v₁ (Qq.coeff 0).2)
        (mul_mem (PX_le_PXV x v₁ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ')))
          (SQ2_le_PXV x v₁ (Qs.coeff 0).2))
    have htop : ∀ Y : M[X], (implicitDeriv (C η₂ * X) Y).coeff Y.natDegree =
        (Y.leadingCoeff)′ + (Y.natDegree : M) * η₂ * Y.leadingCoeff := fun Y ↦ by
      rw [coeff_implicitDeriv_C_mul_X, coeff_natDegree]
      ring
    have hc1 : (D * implicitDeriv (C η₂ * X) P).coeff (D.natDegree + P.natDegree) =
        D.leadingCoeff * ((P.leadingCoeff)′ + (P.natDegree : M) * η₂ * P.leadingCoeff) := by
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdeg P), htop, coeff_natDegree]
    have hc2 : (P * implicitDeriv (C η₂ * X) D).coeff (P.natDegree + D.natDegree) =
        P.leadingCoeff * ((D.leadingCoeff)′ + (D.natDegree : M) * η₂ * D.leadingCoeff) := by
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdeg D), htop, coeff_natDegree]
    have hc3 : (Qm * P * D).coeff (P.natDegree + D.natDegree) =
        μM * (P.leadingCoeff * D.leadingCoeff) := by
      rw [hQmC, mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,
        coeff_natDegree, coeff_natDegree]
    have hc4 : D.leadingCoeff * (P.leadingCoeff)′ - P.leadingCoeff * (D.leadingCoeff)′ =
        (μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂) *
          (P.leadingCoeff * D.leadingCoeff) := by
      have h0 : (D * implicitDeriv (C η₂ * X) P - P * implicitDeriv (C η₂ * X) D).coeff
          (P.natDegree + D.natDegree) = (Qm * P * D).coeff (P.natDegree + D.natDegree) :=
        congrArg (fun R : M[X] ↦ R.coeff (P.natDegree + D.natDegree)) hpoly
      rw [coeff_sub, hc2, add_comm P.natDegree D.natDegree, hc1,
        add_comm D.natDegree P.natDegree, hc3] at h0
      linear_combination h0
    have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hlD : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hDne
    have hy : (P.leadingCoeff / D.leadingCoeff)′ =
        (μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂) *
          (P.leadingCoeff / D.leadingCoeff) := by
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
      linear_combination hc4
    have hyE := congrArg Subtype.val hy
    rw [coe_deriv_of_derivClosed] at hyE
    set m : ℤ := (P.natDegree : ℤ) - (D.natDegree : ℤ)
    have hmulE : ((μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂ : M) : E) =
        (μM : E) - (m : E) * lv₂ := by
      change (μM : E) - ((P.natDegree : E) - (D.natDegree : E)) * lv₂ =
        (μM : E) - (m : E) * lv₂
      push_cast [m]
      rfl
    have hμPXV : (μM : E) - (m : E) * lv₂ ∈ PXV x v₁ :=
      sub_mem hμ0PXV (mul_mem (intCast_mem _ m) hl₂)
    have hout : ∀ k : ℤ, (μM : E) - (m : E) * lv₂ ≠ (k : E) * lv₁ := by
      intro k hk
      exact hΛ m k (by rw [← hμval]; linear_combination hk)
    have hy0 := hom_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ _ hμPXV hout
      (P.leadingCoeff / D.leadingCoeff).val
      (by rw [← hMdef]; exact (P.leadingCoeff / D.leadingCoeff).2)
      (by
        rw [hyE]
        change ((μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂ : M) : E) * _ = _
        rw [hmulE])
    have hy1 : P.leadingCoeff / D.leadingCoeff = 0 := Subtype.ext hy0
    rcases div_eq_zero_iff.mp hy1 with h1 | h1
    · exact hlP h1
    · exact hlD h1
  · have hQ0 : Qm ≠ 0 := fun h0 ↦ hd (by rw [h0, natDegree_zero])
    have h1 : (Qm * P * D).natDegree = Qm.natDegree + P.natDegree + D.natDegree := by
      rw [natDegree_mul (mul_ne_zero hQ0 hP0) hDne, natDegree_mul hQ0 hP0]
    have h2 : (D * implicitDeriv (C η₂ * X) P - P * implicitDeriv (C η₂ * X) D).natDegree ≤
        P.natDegree + D.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := hdeg P; exact natDegree_mul_le.trans (by omega)
      · have := hdeg D; exact natDegree_mul_le.trans (by omega)
    rw [hpoly, h1] at h2
    omega

end Base2C

end XB

end Differential

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-! ### Executable codes -/

/-- Split `r ∈ ℚ(i)[x, rv₁, rv₂]` as `re + i · im` with `re`, `im` free of `i`. -/
def reImUE (rv₁ rv₂ : UE) : UE → Option (UE × UE)
  | .x => some (.x, .cst 0)
  | .cst q => some (.cst q, .cst 0)
  | .add a b => (reImUE rv₁ rv₂ a).bind fun u ↦ (reImUE rv₁ rv₂ b).map fun w ↦
      (.add u.1 w.1, .add u.2 w.2)
  | .mul a b => (reImUE rv₁ rv₂ a).bind fun u ↦ (reImUE rv₁ rv₂ b).map fun w ↦
      (.add (.mul u.1 w.1) (.neg (.mul u.2 w.2)), .add (.mul u.1 w.2) (.mul u.2 w.1))
  | .neg a => (reImUE rv₁ rv₂ a).map fun u ↦ (.neg u.1, .neg u.2)
  | .exp a =>
    if UE.exp a = rv₁ ∨ UE.exp a = rv₂ then some (.exp a, .cst 0) else none
  | .root n a => if UE.root n a = UT.kap then some (.cst 0, .cst 1) else none
  | .inv (.cst q) => if q = 0 then none else some (.inv (.cst q), .cst 0)
  | _ => none

lemma reImUE_val {L : Type} [Field L] [CharZero L] (x : L) (ρ : UE → L)
    (hκ2 : ρ UT.kap ^ 2 = -1) (rv₁ rv₂ : UE) :
    ∀ (r : UE) (p : UE × UE), reImUE rv₁ rv₂ r = some p →
      UE.val x ρ r = UE.val x ρ p.1 + ρ UT.kap * UE.val x ρ p.2
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val]
  | .add a b, p, h => by
    obtain ⟨u, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := reImUE_val x ρ hκ2 rv₁ rv₂ a u ha
    have hvb := reImUE_val x ρ hκ2 rv₁ rv₂ b w hb
    simp only [UE.val] at hva hvb ⊢
    rw [hva, hvb]
    ring
  | .mul a b, p, h => by
    obtain ⟨u, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := reImUE_val x ρ hκ2 rv₁ rv₂ a u ha
    have hvb := reImUE_val x ρ hκ2 rv₁ rv₂ b w hb
    simp only [UE.val] at hva hvb ⊢
    rw [hva, hvb]
    linear_combination (UE.val x ρ u.2 * UE.val x ρ w.2) * hκ2
  | .neg a, p, h => by
    obtain ⟨u, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := reImUE_val x ρ hκ2 rv₁ rv₂ a u ha
    simp only [UE.val] at hva ⊢
    rw [hva]
    ring
  | .exp a, p, h => by
    unfold reImUE at h
    split_ifs at h with he
    obtain rfl := Option.some.inj h
    simp [UE.val]
  | .root n a, p, h => by
    unfold reImUE at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    simp only [UE.val, Rat.cast_zero, Rat.cast_one, zero_add, mul_one]
    rw [hr]
  | .inv (.cst q), p, h => by
    unfold reImUE at h
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    simp [UE.val]
  | .inv .x, _, h | .inv (.add _ _), _, h | .inv (.mul _ _), _, h | .inv (.neg _), _, h
  | .inv (.inv _), _, h | .inv (.root _ _), _, h | .inv (.exp _), _, h | .inv (.log _), _, h
  | .inv (.atan _), _, h | .log _, _, h | .atan _, _, h => by cases h

section ExecC

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The code of `r′` for `r ∈ ℚ[x, rv₁, rv₂]` (free of `i`), as a polynomial in `v₂`. -/
def partCode (p₁ : CPoly (NFC.NF f)) (w₃ : XE2P2 f) (rv₁ rv₂ : UE) (r : UE) :
    Option (XE2P2 f) :=
  (poly2Q rv₁ rv₂ r).bind fun cs ↦
    (xe2MapM (poly1Of f rv₁) cs).map fun cps ↦
      GPoly.derivT (xe2O2 f p₁) w₃ (cps.map fun cp ↦ (cp, [(xe2O1 f).one]))

/-- A top node `exp(re + i · im)`: `(re, im, code of re′, code of im′)`. -/
def topNodeInfoC (p₁ : CPoly (NFC.NF f)) (w₃ : XE2P2 f) (rv₁ rv₂ : UE) :
    UE → Option (UE × UE × XE2P2 f × XE2P2 f)
  | .exp a =>
    (reImUE rv₁ rv₂ a).bind fun p ↦
      (partCode f p₁ w₃ rv₁ rv₂ p.1).bind fun lRe ↦
        (partCode f p₁ w₃ rv₁ rv₂ p.2).map fun lIm ↦ (p.1, p.2, lRe, lIm)
  | _ => none

/-- The code of the logarithmic derivative `re′ + i · im′` of a top node. -/
def xe2LC (p₁ : CPoly (NFC.NF f)) (i : UE × UE × XE2P2 f × XE2P2 f) : XE2P2 f :=
  GPoly.add (xe2O2 f p₁) i.2.2.1
    (GPoly.mul (xe2O2 f p₁) [xe2Cst2 f (NFC.mk f [0, 1])] i.2.2.2)

/-- The node information in the shape of `xe2Gs`. -/
def xe2Conv (p₁ : CPoly (NFC.NF f)) (i : UE × UE × XE2P2 f × XE2P2 f) : UE × UE × XE2P2 f :=
  (i.1, i.2.1, xe2LC f p₁ i)

/-- The real parts of the logarithmic derivatives of the top nodes are `0` or one common
polynomial `q⋆` of degree `≥ 1` in `v₂`. -/
def xe2ReGate (O₂ : COps (XE2C2 f)) (lsRe : List (XE2P2 f)) : Bool :=
  match lsRe.filter fun l ↦ !GPoly.isZero O₂ l with
  | [] => true
  | q :: rest =>
    (q :: rest).all (fun l ↦ GPoly.isZero O₂ (GPoly.sub O₂ l q)) &&
      decide (2 ≤ (GPoly.trim O₂ q).length)

/-- Non-elementary witness on one term: `deg_{v₂} χ ≥ 1`, `rdeNC == none`, and the coefficient
`q₀ + i s₀` of `v₂⁰` in `χ` has `s₀ ≠ 0` or `q₀ = 0`. -/
def xe2TermNonElemC (p₁ : CPoly (NFC.NF f)) (w₃ : XE2P2 f) (ls lsRe lsIm : List (XE2P2 f))
    (t : List ℤ × XE2P2 f) : Bool :=
  let O₂ := xe2O2 f p₁
  let χ := xe2Char f O₂ ls t.1
  decide (2 ≤ (GPoly.trim O₂ χ).length) &&
    (GPoly.rdeNC O₂ w₃ χ t.2 [O₂.one]).isNone &&
    (!O₂.isZero ((xe2Char f O₂ lsIm t.1).headD O₂.zero) ||
      O₂.isZero ((xe2Char f O₂ lsRe t.1).headD O₂.zero))

end ExecC

/-- Try a candidate pair `(a₁, a₂)` for the two-level real exponential base, with top nodes
`exp(q + i s)`. -/
def xe2TryBasesC (a₁ a₂ e : UE) : Option Bool :=
  let rv₁ := UE.exp a₁
  let rv₂ := UE.exp a₂
  let ns := (expNodes e).filter fun s ↦ !(s == rv₁) && !(s == rv₂)
  if hf : Kron.irredQ fIae = true then
    let _ : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if decide (UT.kap ∈ e.nodes) && decide (rv₁ ∈ e.nodes) && decide (rv₂ ∈ e.nodes) &&
        decide (rv₁ ≠ rv₂) && !ns.isEmpty &&
        e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = rv₁) ||
          decide (s = rv₂) || decide (s ∈ ns)) &&
        kfreeP .x a₁ && kfreeP rv₁ a₂ then
      (polyK fIae UT.kap a₁).bind fun p₁ ↦
        if CPoly.isZero (CPoly.deriv p₁) then none
        else
          (poly1Of fIae rv₁ a₂).bind fun a₂P ↦
            let η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
            if 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length then
              let O₂ := xe2O2 fIae p₁
              let w₃ : XE2P2 fIae := [O₂.zero, (η₂P, [(xe2O1 fIae).one])]
              (xe2MapM (topNodeInfoC fIae p₁ w₃ rv₁ rv₂) ns).bind fun infos ↦
                let ls := infos.map fun i ↦ (xe2Conv fIae p₁ i).2.2
                let lsRe := infos.map fun i ↦ i.2.2.1
                let lsIm := infos.map fun i ↦ i.2.2.2
                (xparB rv₁ (rv₂ :: ns) e).bind fun rawX ↦
                  (xe2MapM (xtOne2 fIae p₁ rv₁) rawX).bind fun raw ↦
                    let terms := xe2Grp fIae O₂ raw
                    let nzTerms := terms.filter fun p ↦ !GPoly.isZero O₂ p.2
                    if nzTerms.all (xe2TermElem fIae p₁ w₃ ls) then
                      some true
                    else if xe2ReGate fIae O₂ lsRe && xe2CharsNodup fIae O₂ ls nzTerms &&
                        nzTerms.any (xe2TermNonElemC fIae p₁ w₃ ls lsRe lsIm) then
                      some false
                    else none
            else none
    else none
  else none

/-- Core decider: all pairs of exponential nodes as the base. -/
def xe2DecideC0 (e : UE) : Option Bool :=
  let exps := (expNodes e).filterMap fun s ↦ match s with | .exp a => some a | _ => none
  exps.findSome? fun a₁ ↦
    exps.findSome? fun a₂ ↦
      if a₁ == a₂ then none else xe2TryBasesC a₁ a₂ e

/-- **Decider for sums of exponentials `exp(q + i s)` over `ℚ(i)(x, v₁, v₂)`**
(`exp(exp(exp x)) cos x`), padded with `i` via `padKRun`. -/
def xe2DecideC (e : UE) : Option Bool :=
  padKRun xe2DecideC0 (-1) e

/-! ### Soundness -/

section SoundnessC

lemma xe2MapM_mem_right {α β : Type*} (g : α → Option β) :
    ∀ (as : List α) (bs : List β), xe2MapM g as = some bs →
      ∀ b ∈ bs, ∃ a ∈ as, g a = some b
  | [], bs, h, b, hb => by obtain rfl := Option.some.inj h; cases hb
  | a :: as, bs, h, b, hb => by
    obtain ⟨b₀, hb₀, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., hb₀⟩
    · obtain ⟨a', ha', h'⟩ := xe2MapM_mem_right g as rest hrest b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

lemma xe2MapM_mem_left {α β : Type*} (g : α → Option β) :
    ∀ (as : List α) (bs : List β), xe2MapM g as = some bs →
      ∀ a ∈ as, ∃ b ∈ bs, g a = some b
  | [], bs, _, a, ha => by cases ha
  | a₀ :: as, bs, h, a, ha => by
    obtain ⟨b₀, hb₀, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b₀, List.mem_cons_self .., hb₀⟩
    · obtain ⟨b', hb', h'⟩ := xe2MapM_mem_left g as rest hrest a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- `SQ {x, v₁}` is closed under the derivation when `v₁ = exp(a₁)`, `a₁ ∈ ℚ[x]`. -/
lemma xe2_SQ2_deriv {F : Type} [Field F] [CharZero F] [Differential F] (xF : F) (ρF : UE → F)
    (hxF : xF′ = 1) (a₁ : UE) (hkf₁ : kfreeP .x a₁ = true) (v₁ : F)
    (hv₁ : v₁′ = (UE.val xF ρF a₁)′ * v₁) :
    ∀ z ∈ SQ ({xF, v₁} : Set F), z′ ∈ SQ ({xF, v₁} : Set F) := by
  have ha1 : UE.val xF ρF a₁ ∈ SQ ({xF} : Set F) :=
    kfreeP_mem xF ρF .x ({xF} : Set F) rfl (fun a ha ↦ by cases ha) a₁ hkf₁
  have h2 := SQ_deriv ({xF} : Set F)
    (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxF]; exact one_mem _) ha1
  have h3 : (UE.val xF ρF a₁)′ ∈ SQ ({xF, v₁} : Set F) :=
    SQ_mono (by intro t ht; exact Or.inl ht) h2
  intro z hz
  exact SQ_deriv ({xF, v₁} : Set F) (fun t ht ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [hxF]; exact one_mem _
    · rw [hv₁]
      exact mul_mem h3
        (Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl))))) hz

section EvalBMC

variable [Fact (Irreducible (toPoly fIae))] {p₁ : CPoly (NFC.NF fIae)}
  {L : Type} [Field L] [CharZero L] [Differential L]
  {ι : NFC.NF fIae →+* L} {x v₁ : L}
  (BM : XE2BaseModel p₁ L ι x v₁)

lemma partCode_spec (ρ : UE → L) (rv₁ rv₂ : UE) (hrv₁ : ρ rv₁ = v₁)
    (v₂ : L) (hrv₂ : ρ rv₂ = v₂) (η₂P : GPoly (XE2C1 fIae)) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (hSQ2d : ∀ z ∈ SQ ({x, v₁} : Set L), z′ ∈ SQ ({x, v₁} : Set L))
    (r : UE) (l : XE2P2 fIae)
    (h : partCode fIae p₁ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] rv₁ rv₂ r =
      some l) :
    xe2Ev2 BM v₂ l = (UE.val x ρ r)′ ∧ UE.val x ρ r ∈ SQ ({x, v₁, v₂} : Set L) ∧
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ l).coeff 0) ∈ SQ ({x, v₁} : Set L) := by
  unfold partCode at h
  obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cps, hcps, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hr_poly, hcs_kf⟩ := poly2Q_spec (x := x) ρ rv₁ rv₂ hrv₂ r cs hcs
  obtain ⟨hr_ev2, hr_c0⟩ := mapM_poly1Of_ev2 BM ρ rv₁ hrv₁ v₂ cs cps hcps
  refine ⟨?_, ?_, ?_⟩
  · rw [← deriv_ev2 BM η₂P v₂ hv₂d, hr_ev2, hr_poly]
  · rw [← hr_poly]
    exact uePolyVal_mem_SQ3 ρ rv₁ hrv₁ v₂ cs hcs_kf
  · have hc₀_kf : kfreeP rv₁ (cs.headD (.cst 0)) = true := by
      cases cs with
      | nil => rfl
      | cons c cs' => exact hcs_kf c (List.mem_cons_self ..)
    have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
    have hw₃ : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] =
        C (BM.M₂.sem (η₂P, [(xe2O1 fIae).one])) * X := by
      simp [hO₂0]
    have h1 : algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂
        (GPoly.derivT (xe2O2 fIae p₁) [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
          (cps.map fun cp ↦ (cp, [(xe2O1 fIae).one])))).coeff 0) =
        (UE.val x ρ (cs.headD (.cst 0)))′ := by
      simp only [GPoly.toPoly_derivT, hw₃, coeff_implicitDeriv_C_mul_X,
        Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [← deriv_algebraMap, hr_c0]
    rw [h1]
    exact hSQ2d _ (kfreeP_mem x ρ rv₁ ({x, v₁} : Set L) (Or.inl rfl)
      (fun a' ha' ↦ by
        rw [ha', hrv₁]
        exact Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl))))
      _ hc₀_kf)

lemma xe2Ev2_LC (v₂ : L) (i : UE × UE × XE2P2 fIae × XE2P2 fIae) :
    xe2Ev2 BM v₂ (xe2LC fIae p₁ i) =
      xe2Ev2 BM v₂ i.2.2.1 + ι (NFC.mk fIae [0, 1]) * xe2Ev2 BM v₂ i.2.2.2 := by
  simp only [xe2LC, xe2Ev2, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_cons,
    GPoly.toPoly_nil, mul_zero, add_zero, map_add, map_mul, aeval_C]
  rw [← BM.sem₂_cst (NFC.mk fIae [0, 1])]

lemma topNodeInfoC_spec (ρ : UE → L) (rv₁ rv₂ : UE) (hrv₁ : ρ rv₁ = v₁)
    (v₂ : L) (hrv₂ : ρ rv₂ = v₂) (η₂P : GPoly (XE2C1 fIae)) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (hκ : ι (NFC.mk fIae [0, 1]) = ρ UT.kap) (hκ2 : ρ UT.kap ^ 2 = -1)
    (hκ' : (ρ UT.kap)′ = 0)
    (hSQ2d : ∀ z ∈ SQ ({x, v₁} : Set L), z′ ∈ SQ ({x, v₁} : Set L))
    (N : UE) (hNexp : ∀ a, N = .exp a → (ρ N)′ = (UE.val x ρ a)′ * ρ N ∧ ρ N ≠ 0)
    (info : UE × UE × XE2P2 fIae × XE2P2 fIae)
    (h : topNodeInfoC fIae p₁ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] rv₁ rv₂ N =
      some info) :
    ρ N ≠ 0 ∧ (ρ N)′ = xe2Ev2 BM v₂ (xe2LC fIae p₁ info) * ρ N ∧
      xe2Ev2 BM v₂ (xe2LC fIae p₁ info) =
        (UE.val x ρ info.1)′ + ρ UT.kap * (UE.val x ρ info.2.1)′ ∧
      xe2Ev2 BM v₂ info.2.2.1 = (UE.val x ρ info.1)′ ∧
      xe2Ev2 BM v₂ info.2.2.2 = (UE.val x ρ info.2.1)′ ∧
      UE.val x ρ info.1 ∈ SQ ({x, v₁, v₂} : Set L) ∧
      UE.val x ρ info.2.1 ∈ SQ ({x, v₁, v₂} : Set L) ∧
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ info.2.2.1).coeff 0) ∈ SQ ({x, v₁} : Set L) ∧
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ info.2.2.2).coeff 0) ∈ SQ ({x, v₁} : Set L) := by
  unfold topNodeInfoC at h
  split at h; swap
  · cases h
  rename_i a
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lRe, hRe, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lIm, hIm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hNd, hN0⟩ := hNexp a rfl
  have hval := reImUE_val x ρ hκ2 rv₁ rv₂ a p hp
  obtain ⟨hRe1, hRe2, hRe3⟩ := partCode_spec BM ρ rv₁ rv₂ hrv₁ v₂ hrv₂ η₂P hv₂d hSQ2d p.1 lRe hRe
  obtain ⟨hIm1, hIm2, hIm3⟩ := partCode_spec BM ρ rv₁ rv₂ hrv₁ v₂ hrv₂ η₂P hv₂d hSQ2d p.2 lIm hIm
  have hl : xe2Ev2 BM v₂ (xe2LC fIae p₁ (p.1, p.2, lRe, lIm)) =
      (UE.val x ρ p.1)′ + ρ UT.kap * (UE.val x ρ p.2)′ := by
    rw [xe2Ev2_LC, hκ, hRe1, hIm1]
  have hd : (UE.val x ρ a)′ = (UE.val x ρ p.1)′ + ρ UT.kap * (UE.val x ρ p.2)′ := by
    rw [hval, map_add, Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  exact ⟨hN0, by rw [hNd, hd, hl], hl, hRe1, hIm1, hRe2, hIm2, hRe3, hIm3⟩

lemma xe2Char_split :
    ∀ (infos : List (UE × UE × XE2P2 fIae × XE2P2 fIae)) (ek : List ℤ),
      GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁)
          (infos.map fun i ↦ (xe2Conv fIae p₁ i).2.2) ek) =
        GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) (infos.map fun i ↦ i.2.2.1) ek) +
          C (BM.M₂.sem (xe2Cst2 fIae (NFC.mk fIae [0, 1]))) *
            GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) (infos.map fun i ↦ i.2.2.2) ek)
  | [], ek => by cases ek <;> simp [xe2Char]
  | _ :: _, [] => by simp [xe2Char]
  | i :: is, k :: ks => by
    have ih := xe2Char_split is ks
    simp only [List.map_cons, xe2Char, xe2ZSmul, xe2Conv, xe2LC, GPoly.toPoly_add,
      GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero] at ih ⊢
    rw [ih]
    ring

lemma xe2Char_coeff0R :
    ∀ (ls : List (XE2P2 fIae)) (ek : List ℤ),
      (∀ l ∈ ls,
        algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ l).coeff 0) ∈ SQ ({x, v₁} : Set L)) →
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls ek)).coeff 0) ∈
        SQ ({x, v₁} : Set L)
  | [], ek, _ => by
    have h0 : GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) [] ek) = 0 := by
      cases ek <;> simp [xe2Char]
    rw [h0, coeff_zero, map_zero]
    exact zero_mem _
  | _ :: _, [], _ => by
    simp only [xe2Char, GPoly.toPoly_nil, coeff_zero, map_zero]
    exact zero_mem _
  | l :: ls, k :: ks, hls => by
    have h₁ := hls l (List.mem_cons_self ..)
    have h₂ := xe2Char_coeff0R ls ks (fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))
    simp only [xe2Char, xe2ZSmul, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_cons,
      GPoly.toPoly_nil, mul_zero, add_zero, coeff_add, coeff_C_mul, map_add, map_mul]
    rw [BM.sem₂_cst, map_intCast]
    exact add_mem (mul_mem (intCast_mem _ k) h₁) h₂

lemma xe2_sem_headD (P : XE2P2 fIae) :
    BM.M₂.sem (P.headD (xe2O2 fIae p₁).zero) = (GPoly.toPoly BM.M₂ P).coeff 0 := by
  have h0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  cases P with
  | nil => simp [h0]
  | cons c P' =>
    simp only [List.headD_cons, GPoly.toPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero,
      add_zero]

lemma xe2ReGate_spec (lsRe : List (XE2P2 fIae))
    (h : xe2ReGate fIae (xe2O2 fIae p₁) lsRe = true) :
    ∃ Qs : BM.K₂[X], (Qs = 0 ∨ 1 ≤ Qs.natDegree) ∧
      (∀ l ∈ lsRe, GPoly.toPoly BM.M₂ l = 0 ∨ GPoly.toPoly BM.M₂ l = Qs) ∧
      (Qs = 0 ∨ ∃ l ∈ lsRe, GPoly.toPoly BM.M₂ l = Qs) := by
  unfold xe2ReGate at h
  generalize hnz : lsRe.filter (fun l ↦ !GPoly.isZero (xe2O2 fIae p₁) l) = nz at h
  have hmem : ∀ l ∈ lsRe, GPoly.toPoly BM.M₂ l = 0 ∨ l ∈ nz := fun l hl ↦ by
    by_cases hz : GPoly.isZero (xe2O2 fIae p₁) l = true
    · exact Or.inl ((GPoly.isZero_iff BM.M₂ l).mp hz)
    · right
      rw [← hnz]
      exact List.mem_filter.mpr ⟨hl, by simpa using hz⟩
  cases nz with
  | nil =>
    exact ⟨0, Or.inl rfl, fun l hl ↦ (hmem l hl).elim Or.inl (fun h' ↦ by cases h'), Or.inl rfl⟩
  | cons q rest =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hall, hlen⟩ := h
    have htr : GPoly.trim (xe2O2 fIae p₁) q ≠ [] := fun h0 ↦ by rw [h0] at hlen; cases hlen
    have hdeg : 1 ≤ (GPoly.toPoly BM.M₂ q).natDegree := by
      have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr).1; omega
    have hq_mem : q ∈ lsRe := by
      have h1 : q ∈ lsRe.filter (fun l ↦ !GPoly.isZero (xe2O2 fIae p₁) l) := by
        rw [hnz]; exact List.mem_cons_self ..
      exact List.mem_of_mem_filter h1
    refine ⟨GPoly.toPoly BM.M₂ q, Or.inr hdeg, fun l hl ↦ ?_, Or.inr ⟨q, hq_mem, rfl⟩⟩
    rcases hmem l hl with h0 | h1
    · exact Or.inl h0
    · right
      have h2 := (GPoly.isZero_iff BM.M₂ _).mp (hall l h1)
      rw [GPoly.toPoly_sub] at h2
      exact sub_eq_zero.mp h2

lemma mem_xe2Gs_conv (ρ : UE → L) (v₂ : L)
    (g : UE → Option (UE × UE × XE2P2 fIae × XE2P2 fIae)) :
    ∀ (ns : List UE) (infos : List (UE × UE × XE2P2 fIae × XE2P2 fIae)),
      xe2MapM g ns = some infos →
      ∀ gg ∈ xe2Gs BM ρ v₂ ns (infos.map (xe2Conv fIae p₁)),
        ∃ N ∈ ns, ∃ info, g N = some info ∧
          gg = (ρ N, xe2Ev2 BM v₂ (xe2LC fIae p₁ info))
  | [], infos, h, gg, hgg => by
    obtain rfl := Option.some.inj h
    cases hgg
  | N₀ :: ns, infos, h, gg, hgg => by
    obtain ⟨i₀, hi₀, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.map_cons] at hgg
    rcases List.mem_cons.mp hgg with rfl | hgg
    · exact ⟨N₀, List.mem_cons_self .., i₀, hi₀, rfl⟩
    · obtain ⟨N, hN, info, hinfo, rfl⟩ := mem_xe2Gs_conv ρ v₂ g ns rest hrest gg hgg
      exact ⟨N, List.mem_cons_of_mem _ hN, info, hinfo, rfl⟩

set_option maxHeartbeats 3200000 in
-- single monomial step K₃ = (BM.K₂)⟮v₂⟯ for rde_denominator_exp_poly + rdeNC_complete
/-- When `deg_{v₂} χ ≥ 1`, `rdeNC` returns `none` and the coefficient `q₀ + i s₀` of `v₂⁰` in `χ`
has `s₀ ≠ 0` or `q₀ = 0`, the equation `y′ + χ y = A` has no solution `y ∈ Fl x [v₂, v₁]`. -/
lemma xe2_no_rde_gen (hx : x′ = 1) (lv₁ : L) (hv₁0 : v₁ ≠ 0) (hv₁ : v₁′ = lv₁ * v₁)
    (hl₁ : lv₁ ∈ Differential.XP.PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ Differential.XP.PX x, p′ = lv₁)
    (v₂ lv₂ : L) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₁S : lv₁ ∈ SQ ({x, v₁, v₂} : Set L))
    (hl₂ : lv₂ ∈ Differential.XB.PXV x v₁) (hl₂_out : lv₂ ∉ (Differential.Fl x [] : Set L))
    (hl₂S : lv₂ ∈ SQ ({x, v₁, v₂} : Set L))
    (η₂P : GPoly (XE2C1 fIae)) (hη₂_deg : 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length)
    (hη₂_ev : ev1 BM η₂P = lv₂)
    (hκ2 : ι (NFC.mk fIae [0, 1]) ^ 2 = -1)
    (hκ' : (ι (NFC.mk fIae [0, 1]))′ = 0)
    (χ A : XE2P2 fIae) (hχ_len : 2 ≤ (GPoly.trim (xe2O2 fIae p₁) χ).length)
    (hrde_none : GPoly.rdeNC (xe2O2 fIae p₁) [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
      χ A [(xe2O2 fIae p₁).one] = none)
    (q₀ s₀ : L) (hq₀ : q₀ ∈ SQ ({x, v₁} : Set L)) (hs₀ : s₀ ∈ SQ ({x, v₁} : Set L))
    (hχ0 : algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ χ).coeff 0) =
      q₀ + ι (NFC.mk fIae [0, 1]) * s₀)
    (hgate : s₀ ≠ 0 ∨ q₀ = 0)
    (y : L) (hy_mem : y ∈ Differential.Fl x [v₂, v₁])
    (hy_ode : y′ + xe2Ev2 BM v₂ χ * y = xe2Ev2 BM v₂ A) :
    False := by
  classical
  have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by rw [h0] at hη₂_deg; cases hη₂_deg
  have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
  obtain ⟨η₂_K₂, hη₂_def⟩ : ∃ η : BM.K₂,
      η = algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P) := ⟨_, rfl⟩
  have hη₂_L : algebraMap BM.K₂ L η₂_K₂ = lv₂ := by
    rw [hη₂_def, BM.hcoe₁]; exact hη₂_ev
  have htr_v₂ : Transcendental BM.K₂ v₂ :=
    Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0
      (by rw [← hη₂_def, hη₂_L, hv₂])
  have hwv₂ : v₂′ = aeval v₂ (C η₂_K₂ * X : BM.K₂[X]) := by
    rw [map_mul, aeval_C, aeval_X, hη₂_L, hv₂]
  let _ := algebraAdjoinSimple (F := BM.K₂) v₂
  let _ : Differential BM.K₂[X] := polynomialOfDeriv (C η₂_K₂ * X)
  let _ : Differential ((BM.K₂)⟮v₂⟯) :=
    differentialOfDerivClosed (derivClosed_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂)
  have _ : IsFractionRing BM.K₂[X] ((BM.K₂)⟮v₂⟯) := isFractionRing_adjoin_simple v₂ htr_v₂
  have _ : DifferentialAlgebra BM.K₂[X] ((BM.K₂)⟮v₂⟯) :=
    differentialAlgebra_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂
  have _ : DifferentialAlgebra ((BM.K₂)⟮v₂⟯) L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂)
  have hD₃ : ∀ P : BM.K₂[X], P′ = implicitDeriv (C η₂_K₂ * X) P := fun _ ↦ rfl
  have hsem_η₂ : BM.M₂.sem (η₂P, [(xe2O1 fIae).one]) = η₂_K₂ := by
    rw [hη₂_def, BM.sem_M₂_eq, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      BM.M₁.sem_one, map_one, map_one, div_one]
  have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  have hw₃_eq : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] =
      C η₂_K₂ * X := by
    simp [hO₂0, hsem_η₂]
  have hDW₃ : ∀ P : BM.K₂[X],
      P′ = implicitDeriv (GPoly.toPoly BM.M₂
        [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]) P := fun P ↦ by
    rw [hw₃_eq]; rfl
  have hconst₃ := Differential.exp_arg_no_new_constants BM.hder₁ (GPoly.toPoly BM.M₁ η₂P)
    hdeg_η₂ (by rw [← hη₂_def]; exact hD₃)
  have hnorm₃ := Tower.normal_of_hconst η₂_K₂ hD₃ hconst₃
  have hy_K₃ : ∃ y₃ : (BM.K₂)⟮v₂⟯, algebraMap ((BM.K₂)⟮v₂⟯) L y₃ = y := by
    have hFl_le : (Differential.Fl x [v₂, v₁]).toSubfield ≤ ((BM.K₂)⟮v₂⟯).toSubfield := by
      change (Differential.Fl x [v₁] ⊔ (constants L)⟮v₂⟯).toSubfield ≤ _
      rw [IntermediateField.sup_toSubfield]
      refine sup_le ?_ ?_
      · intro z hz
        obtain ⟨b, rfl⟩ := BM.mem_Fl₁ z hz
        exact ((BM.K₂)⟮v₂⟯).algebraMap_mem b
      · change (adjoin (constants L) ({v₂} : Set L)).toSubfield ≤ _
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr ?_
        rintro z (⟨c, rfl⟩ | hz)
        · obtain ⟨b, hb⟩ := BM.mem_Fl₁ (c : L) (Differential.const_mem_Fl x [v₁] c.2)
          change (c : L) ∈ ((BM.K₂)⟮v₂⟯).toSubfield
          rw [← hb]
          exact ((BM.K₂)⟮v₂⟯).algebraMap_mem b
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_adjoin_simple_self BM.K₂ v₂
    exact ⟨⟨y, hFl_le hy_mem⟩, rfl⟩
  obtain ⟨y₃, rfl⟩ := hy_K₃
  have hcoe₃ : ∀ P : BM.K₂[X],
      algebraMap ((BM.K₂)⟮v₂⟯) L (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) P) = aeval v₂ P :=
    fun P ↦ algebraMap_adjoinSimple v₂ P
  have hy₃_ode : y₃′ + algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) (GPoly.toPoly BM.M₂ χ) * y₃ =
      algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) (GPoly.toPoly BM.M₂ A) /
        (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) X ^ 0 * algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) 1) := by
    apply (algebraMap ((BM.K₂)⟮v₂⟯) L).injective
    rw [pow_zero, one_mul, map_one, div_one, map_add, map_mul, ← deriv_algebraMap, hcoe₃, hcoe₃]
    exact hy_ode
  have hinj3 := Differential.XB.ev3_inj x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁
    v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have hsub23 : ({x, v₁} : Set L) ⊆ ({x, v₁, v₂} : Set L) := by
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
  have hg₀ : ∀ r : ℕ, 0 < r → ∀ e : BM.K₂, e ≠ 0 →
      e′ + ((GPoly.toPoly BM.M₂ χ).coeff 0 - r * η₂_K₂) * e ≠ 0 := by
    intro r hr e he h0
    apply he
    apply (algebraMap BM.K₂ L).injective
    rw [map_zero]
    have hL := congrArg (algebraMap BM.K₂ L) h0
    rw [map_add, map_mul, map_sub, map_mul, map_natCast, ← deriv_algebraMap, hχ0, hη₂_L,
      map_zero] at hL
    have he' : (algebraMap BM.K₂ L e)′ =
        ((r : L) * lv₂ - (q₀ + ι (NFC.mk fIae [0, 1]) * s₀)) * algebraMap BM.K₂ L e := by
      linear_combination hL
    have hμ_PXV : (r : L) * lv₂ - (q₀ + ι (NFC.mk fIae [0, 1]) * s₀) ∈
        Differential.XB.PXV x v₁ :=
      sub_mem (mul_mem (natCast_mem _ r) hl₂)
        (add_mem (Differential.XB.SQ2_le_PXV x v₁ hq₀)
          (mul_mem (Differential.XB.PX_le_PXV x v₁
            (Subring.subset_closure (Set.mem_insert_of_mem _ hκ')))
            (Differential.XB.SQ2_le_PXV x v₁ hs₀)))
    have hout : ∀ m : ℤ,
        (r : L) * lv₂ - (q₀ + ι (NFC.mk fIae [0, 1]) * s₀) ≠ (m : L) * lv₁ := by
      intro m hm
      have hs₀3 : s₀ ∈ SQ ({x, v₁, v₂} : Set L) := SQ_mono hsub23 hs₀
      have hq3 : (r : L) * lv₂ - q₀ - (m : L) * lv₁ ∈ SQ ({x, v₁, v₂} : Set L) :=
        sub_mem (sub_mem (mul_mem (natCast_mem _ r) hl₂S) (SQ_mono hsub23 hq₀))
          (mul_mem (intCast_mem _ m) hl₁S)
      obtain ⟨hs0, hreal0⟩ := Differential.XB.kappa_zero_SQ3 x v₁ v₂ (ι (NFC.mk fIae [0, 1]))
        hκ2 hinj3 s₀ _ hs₀3 hq3 (by linear_combination -hm)
      rcases hgate with hg | hg
      · exact hg hs0
      · have hrmem : ((r : ℤ) : L) * lv₂ ∈ Differential.Fl x [] := by
          have h1 : ((r : ℤ) : L) * lv₂ = (m : L) * lv₁ := by
            rw [Int.cast_natCast]; rw [hg] at hreal0; linear_combination hreal0
          rw [h1]
          exact mul_mem (Differential.const_mem_Fl x [] (Differential.XB.deriv_intCast_zero m))
            (Differential.XP.PX_le_Fl x [] hl₁)
        exact Differential.XB.not_int_mul_mem_Fl0 x lv₂ hl₂_out (r : ℤ) (by omega) hrmem
    exact Differential.XB.hom_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ _ hμ_PXV hout
      (algebraMap BM.K₂ L e) (BM.to_Fl₁ e) he'
  have hXD₁ : ¬(X : BM.K₂[X]) ∣ 1 := by
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp at this
  obtain ⟨Y, -, hYode⟩ := Differential.rde_denominator_exp_poly (K := (BM.K₂)⟮v₂⟯) η₂_K₂ hD₃ hnorm₃
    (GPoly.toPoly BM.M₂ χ) 0 hg₀ (GPoly.toPoly BM.M₂ A) 1 hXD₁ y₃ hy₃_ode
  have htr_χ : GPoly.trim (xe2O2 fIae p₁) χ ≠ [] :=
    fun h0 ↦ by rw [h0] at hχ_len; cases hχ_len
  have hdeg_χ : 1 ≤ (GPoly.toPoly BM.M₂ χ).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr_χ).1; omega
  have hχ0_ne : GPoly.toPoly BM.M₂ χ ≠ 0 :=
    fun h0 ↦ by rw [h0, natDegree_zero] at hdeg_χ; omega
  have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
  have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
  have hD0_ne : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] ≠ 0 := by rw [hone]; exact one_ne_zero
  have hder₂ : ∀ P : BM.K₂[X], (P′).natDegree ≤ P.natDegree := fun P ↦
    Tower.natDegree_implicitDeriv_C_mul_X_le η₂_K₂ P
  obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete BM.M₂
    [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] χ A
    [(xe2O2 fIae p₁).one] hDW₃ hder₂ hdeg_χ hχ0_ne hD0_ne Y (by
      rw [hone]
      simpa using hYode)
  rw [hrde_none] at hY'
  cases hY'

end EvalBMC

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4800000 in
-- wires mkXE2BaseModel, xe2_elem_sum (in E), and liou_split_dep + xe2_no_rde_gen (in K')
theorem xe2TryBasesC_spec (a₁ a₂ e : UE) (ans : Bool)
    (h : xe2TryBasesC a₁ a₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold xe2TryBasesC at h
  dsimp only at h
  set rv₁ := UE.exp a₁
  set rv₂ := UE.exp a₂
  set ns := (expNodes e).filter fun s ↦ !(s == rv₁) && !(s == rv₂)
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hgate, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at hgate
  obtain ⟨⟨⟨⟨⟨⟨⟨hκm, hrv₁m⟩, hrv₂m⟩, hrv12⟩, hns_ne⟩, hnodes⟩, hkf₁⟩, hkf₂⟩ := hgate
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hdp₁, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨a₂P, ha₂P, h⟩ := Option.bind_eq_some_iff.mp h
  set η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
  obtain ⟨hη₂_deg, h⟩ := Option.ite_none_right_eq_some.mp h
  set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
  obtain ⟨infos, hinfos, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rawX, hrawX, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨raw, hraw, h⟩ := Option.bind_eq_some_iff.mp h
  set infos' : List (UE × UE × XE2P2 fIae) := infos.map (xe2Conv fIae p₁)
  have hls_eq : (infos.map fun i ↦ (xe2Conv fIae p₁ i).2.2) = infos'.map fun i ↦ i.2.2 := by
    rw [List.map_map]; rfl
  rw [hls_eq] at h
  set ls := infos'.map fun i ↦ i.2.2
  set lsRe := infos.map fun i ↦ i.2.2.1
  set lsIm := infos.map fun i ↦ i.2.2.2
  set terms := xe2Grp fIae (xe2O2 fIae p₁) raw
  set nzTerms := terms.filter fun p ↦ !GPoly.isZero (xe2O2 fIae p₁) p.2
  have hns_mem : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    have h1 := List.mem_of_mem_filter hN
    rw [expNodes, List.mem_dedup] at h1
    exact List.mem_of_mem_filter h1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by push_cast at hκn; exact hκn
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; linear_combination hκ2
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  -- Base `v₁` and `v₂` in `E`
  obtain ⟨hv₁dE, hv₁0E⟩ := hR.2.1 a₁ hrv₁m
  obtain ⟨hv₂dE, hv₂0E⟩ := hR.2.1 a₂ hrv₂m
  have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
    polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
  set lv₁E := eval₂ ι x (derivative (toPoly p₁))
  have ha₁d : (UE.val x ρ a₁)′ = lv₁E := by
    rw [ha₁v, deriv_eval₂_const ι hιc x hx]
  have hv₁E : (ρ rv₁)′ = lv₁E * ρ rv₁ := by rw [hv₁dE, ha₁d]
  have hl₁E : lv₁E ∈ Differential.XP.PX x := eval₂_mem_PX ι hιc x _
  have hl₁0E : lv₁E ≠ 0 := by
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    exact hdp₁ ((CPoly.isZero_iff _).mpr h1)
  have hinfos_len : infos'.length = ns.length := by
    rw [List.length_map]; exact map_xe2MapM_len _ ns infos hinfos
  split_ifs at h with helem hnelem
  · -- `ans = true`: construct `BM_E` in `E` and differentiate explicit sum
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have BM_E : XE2BaseModel p₁ E ι x (ρ rv₁) :=
      mkXE2BaseModel p₁ E ι hιc x (ρ rv₁) lv₁E hx hv₁0E hv₁E rfl hl₁E hl₁0E
    have ha₂_evE : ev1 BM_E a₂P = UE.val x ρ a₂ := poly1Of_val BM_E ρ rv₁ rfl a₂ a₂P ha₂P
    have hη₂_evE : ev1 BM_E η₂P = (UE.val x ρ a₂)′ := by
      change ev1 BM_E (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
      rw [← deriv_ev1 BM_E a₂P, ha₂_evE]
    have hv₂E : (ρ rv₂)′ = ev1 BM_E η₂P * ρ rv₂ := by rw [hη₂_evE, hv₂dE]
    have hSQ2dE := xe2_SQ2_deriv x ρ hx a₁ hkf₁ (ρ rv₁) hv₁dE
    have hnodeE : ∀ N ∈ ns, ∀ info, topNodeInfoC fIae p₁ w₃ rv₁ rv₂ N = some info →
        ρ N ≠ 0 ∧ (ρ N)′ = xe2Ev2 BM_E (ρ rv₂) (xe2LC fIae p₁ info) * ρ N := by
      intro N hN info hinfo
      have hsp := topNodeInfoC_spec BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl η₂P hv₂E hιg hκ2 hκ' hSQ2dE N
        (fun a ha ↦ by
          have hm0 : UE.exp a ∈ e.nodes := ha ▸ hns_mem N hN
          simpa [ha] using hR.2.1 a hm0) info hinfo
      exact ⟨hsp.1, hsp.2.1⟩
    have hgs_E : ∀ g ∈ xe2Gs BM_E ρ (ρ rv₂) ns infos', g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := by
      intro g hg
      obtain ⟨N, hN, info, hinfo, rfl⟩ :=
        mem_xe2Gs_conv BM_E ρ (ρ rv₂) _ ns infos hinfos g hg
      exact hnodeE N hN info hinfo
    have hns0_E : ∀ N ∈ rv₂ :: ns, ρ N ≠ 0 := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact hv₂0E
      · obtain ⟨info, -, hinfo⟩ := xe2MapM_mem_left _ ns infos hinfos N hN
        exact (hnodeE N hN info hinfo).1
    obtain ⟨hxok, hval_rawX⟩ := xparB_spec x ρ rv₁ (rv₂ :: ns) hns0_E e rawX hrawX
    obtain ⟨hraw_len, hval_raw⟩ := mapM_xtOne2_val BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl hιg ns
      rawX raw hxok hraw
    obtain ⟨_, hval_grp⟩ := xe2Grp_spec BM_E (ρ rv₂) (ns.map ρ) raw
      (fun p hp ↦ by rw [List.length_map]; exact hraw_len p hp)
    have hval_nz : (nzTerms.map fun p ↦ xe2Ev2 BM_E (ρ rv₂) p.2 * monoV (ns.map ρ) p.1).sum =
        UE.val x ρ e := by
      rw [filter_nz_sum, hval_grp, hval_raw, ← hval_rawX]
    obtain ⟨F, hF⟩ := xe2_elem_sum BM_E ρ (ρ rv₂) η₂P hv₂E ns infos' hinfos_len hgs_E nzTerms helem
    rw [← hval_nz, ← hF]
    exact hasElementaryIntegral_of_deriv F
  · -- `ans = false`: embed into `K'` via `hasElementaryIntegral_iff_liouvilleIn`
    obtain rfl := Option.some.inj h
    simp only [Bool.false_eq_true, false_iff]
    intro hEl
    simp only [Bool.and_eq_true, List.any_eq_true] at hnelem
    obtain ⟨⟨hregate, hnodup_b⟩, w_term, hw_mem, hw_nelem⟩ := hnelem
    obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
      (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
    set ψ := algebraMap E K'
    have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
    have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
    set xK := ψ x
    set ρK : UE → K' := fun n ↦ ψ (ρ n)
    set ιK : NFC.NF fIae →+* K' := ψ.comp ι
    have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
    have hιKc : ∀ r, (ιK r)′ = 0 := fun r ↦ by change (ψ (ι r))′ = 0; rw [hψd, hιc, map_zero]
    have hιKg : ιK (NFC.mk fIae [0, 1]) = ρK UT.kap := congrArg ψ hιg
    have hκK2 : ιK (NFC.mk fIae [0, 1]) ^ 2 = -1 := by
      change (ψ (ι (NFC.mk fIae [0, 1]))) ^ 2 = -1
      rw [hιg, ← map_pow, hκ2, map_neg, map_one]
    have hκK2' : ρK UT.kap ^ 2 = -1 := by rw [← hιKg]; exact hκK2
    have hκK' : (ρK UT.kap)′ = 0 := by change (ψ (ρ UT.kap))′ = 0; rw [hψd, hκ', map_zero]
    set v₁K := ρK rv₁
    set v₂K := ρK rv₂
    set lv₁K := ψ lv₁E
    have hv₁0K : v₁K ≠ 0 := (map_ne_zero ψ).mpr hv₁0E
    have hv₂0K : v₂K ≠ 0 := (map_ne_zero ψ).mpr hv₂0E
    have hv₁K : v₁K′ = lv₁K * v₁K := by
      change (ψ (ρ rv₁))′ = _; rw [hψd, hv₁E, map_mul]
    have hlv₁K_eq : lv₁K = eval₂ ιK xK (derivative (toPoly p₁)) := by
      change ψ (eval₂ ι x (derivative (toPoly p₁))) = _
      rw [hom_eval₂]
    have hl₁K : lv₁K ∈ Differential.XP.PX xK := by
      rw [hlv₁K_eq]; exact eval₂_mem_PX ιK hιKc xK _
    have hl₁0K : lv₁K ≠ 0 := (map_ne_zero ψ).mpr hl₁0E
    have hlp₁K : ∃ q ∈ Differential.XP.PX xK, q′ = lv₁K :=
      ⟨eval₂ ιK xK (toPoly p₁), eval₂_mem_PX ιK hιKc xK _,
        by rw [deriv_eval₂_const ιK hιKc xK hxK, hlv₁K_eq]⟩
    have BM : XE2BaseModel p₁ K' ιK xK v₁K :=
      mkXE2BaseModel p₁ K' ιK hιKc xK v₁K lv₁K hxK hv₁0K hv₁K hlv₁K_eq hl₁K hl₁0K
    have ha₂_evK : ev1 BM a₂P = UE.val xK ρK a₂ := poly1Of_val BM ρK rv₁ rfl a₂ a₂P ha₂P
    set lv₂K := ev1 BM η₂P
    have hlv₂_eq : lv₂K = (UE.val xK ρK a₂)′ := by
      change ev1 BM (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
      rw [← deriv_ev1 BM a₂P, ha₂_evK]
    have hv₂K : v₂K′ = lv₂K * v₂K := by
      change (ψ (ρ rv₂))′ = _
      rw [hψd, hv₂dE, map_mul, hlv₂_eq, ← xe2_val_map_hom ψ x ρ a₂, hψd]
    have ha₁dK : (UE.val xK ρK a₁)′ = lv₁K := by
      rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
    have hSQ2dK : ∀ z ∈ SQ ({xK, v₁K} : Set K'), z′ ∈ SQ ({xK, v₁K} : Set K') :=
      xe2_SQ2_deriv xK ρK hxK a₁ hkf₁ v₁K (by rw [ha₁dK]; exact hv₁K)
    -- `lv₁K`, `lv₂K` in `SQ` and `PXV`, and `lv₂K ∉ Fl xK []`
    have hlv₁S : lv₁K ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
      have h1 : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
        kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
      have h2 := SQ_deriv ({xK} : Set K')
        (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) h1
      rw [ha₁dK] at h2
      exact SQ_mono (by intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact Or.inl rfl) h2
    have hlv₂S2 : lv₂K ∈ SQ ({xK, v₁K} : Set K') := by
      have h1 : UE.val xK ρK a₂ ∈ SQ ({xK, v₁K} : Set K') :=
        kfreeP_mem xK ρK rv₁ ({xK, v₁K} : Set K') (Or.inl rfl)
          (fun a ha ↦ by rw [ha]; exact Subring.subset_closure (Or.inl (Or.inr rfl))) a₂ hkf₂
      have h2 := hSQ2dK _ h1
      rwa [← hlv₂_eq] at h2
    have hsub23 : ({xK, v₁K} : Set K') ⊆ ({xK, v₁K, v₂K} : Set K') := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    have hlv₂S : lv₂K ∈ SQ ({xK, v₁K, v₂K} : Set K') := SQ_mono hsub23 hlv₂S2
    have hl₂K : lv₂K ∈ Differential.XB.PXV xK v₁K :=
      Differential.XB.SQ2_le_PXV xK v₁K hlv₂S2
    have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by
      rw [h0] at hη₂_deg; cases hη₂_deg
    have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
      have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
    have hlv₂_out : lv₂K ∉ (Differential.Fl xK [] : Set K') := by
      intro hmem
      obtain ⟨c₁, hc₁⟩ := BM.mem_Fl₀ lv₂K hmem
      have heqP : GPoly.toPoly BM.M₁ η₂P = C c₁ := by
        apply IsFractionRing.injective BM.K₁[X] BM.K₂
        apply (algebraMap BM.K₂ K').injective
        rw [BM.hcoe₁, BM.hcoe₁, eval₂_C, hc₁]
        rfl
      rw [heqP, natDegree_C] at hdeg_η₂
      omega
    -- Transcendence of `v₂K` over `BM.K₂`
    set η₂_K₂ : BM.K₂ := algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P)
    have hη₂_L : algebraMap BM.K₂ K' η₂_K₂ = lv₂K := BM.hcoe₁ _
    have htr_v₂ : Transcendental BM.K₂ v₂K :=
      Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0K
        (by rw [hη₂_L, hv₂K])
    have hinj_v₂ : Function.Injective (aeval v₂K : BM.K₂[X] →ₐ[BM.K₂] K') :=
      transcendental_iff_injective.mp htr_v₂
    have hinj3 := Differential.XB.ev3_inj xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
      v₂K lv₂K hv₂0K hv₂K hl₂K hlv₂_out
    have hSQ3_Fl2 : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z ∈ Differential.Fl xK [v₂K, v₁K] := by
      have hle : SQ ({xK, v₁K, v₂K} : Set K') ≤ (Differential.Fl xK [v₂K, v₁K]).toSubring := by
        rw [SQ, Subring.closure_le]
        intro w hw
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
        rcases hw with (rfl | rfl | rfl) | ⟨q, rfl⟩
        · exact Differential.x_mem_Fl xK [v₂K, v₁K]
        · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
        · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
        · exact SubfieldClass.ratCast_mem (Differential.Fl xK [v₂K, v₁K]) q
      exact fun z hz ↦ hle hz
    have hSQ3_deriv : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z′ ∈ SQ ({xK, v₁K, v₂K} : Set K') :=
      fun z hz ↦ SQ_deriv _ (fun t ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · rw [hxK]; exact one_mem _
        · rw [hv₁K]; exact mul_mem hlv₁S (Subring.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
        · rw [hv₂K]
          exact mul_mem hlv₂S
            (Subring.subset_closure (Or.inl (Or.inr (Or.inr (Set.mem_singleton_iff.mpr rfl)))))) hz
    -- the facts on every top node
    have hNdK : ∀ N ∈ ns, ∀ a, N = .exp a → (ρK N)′ = (UE.val xK ρK a)′ * ρK N ∧ ρK N ≠ 0 := by
      intro N hN a ha
      have hm0 : UE.exp a ∈ e.nodes := ha ▸ hns_mem N hN
      obtain ⟨hdE, h0E⟩ := hR.2.1 a hm0
      refine ⟨?_, (map_ne_zero ψ).mpr (by rw [ha]; exact h0E)⟩
      rw [ha]
      change (ψ (ρ (.exp a)))′ = _
      rw [hψd, hdE, map_mul, ← xe2_val_map_hom ψ x ρ a, hψd]
    have hnodeK := fun (N : UE) (hN : N ∈ ns) (info : UE × UE × XE2P2 fIae × XE2P2 fIae)
        (hinfo : topNodeInfoC fIae p₁ w₃ rv₁ rv₂ N = some info) ↦
      topNodeInfoC_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK2' hκK' hSQ2dK N
        (hNdK N hN) info hinfo
    -- the common real part `q⋆`
    obtain ⟨Qstar, hQdeg, hQall, hQex⟩ := xe2ReGate_spec BM lsRe hregate
    set qs : K' := aeval v₂K Qstar
    have hqsS : qs ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
      rcases hQex with h0 | ⟨l, hl, hlq⟩
      · change aeval v₂K Qstar ∈ _
        rw [h0, map_zero]; exact zero_mem _
      · obtain ⟨info, hinfo_mem, rfl⟩ := List.mem_map.mp hl
        obtain ⟨N, hN, hinfo⟩ := xe2MapM_mem_right _ ns infos hinfos info hinfo_mem
        have hsp := hnodeK N hN info hinfo
        have h1 : qs = (UE.val xK ρK info.1)′ := by
          rw [← hsp.2.2.2.1]
          change aeval v₂K Qstar = aeval v₂K (GPoly.toPoly BM.M₂ info.2.2.1)
          rw [hlq]
        rw [h1]
        exact hSQ3_deriv _ hsp.2.2.2.2.2.1
    have hreval : ∀ info ∈ infos, xe2Ev2 BM v₂K info.2.2.1 = 0 ∨
        xe2Ev2 BM v₂K info.2.2.1 = qs := by
      intro info hinfo
      rcases hQall info.2.2.1 (List.mem_map_of_mem hinfo) with h0 | h1
      · left; change aeval v₂K (GPoly.toPoly BM.M₂ info.2.2.1) = 0; rw [h0, map_zero]
      · right; change aeval v₂K (GPoly.toPoly BM.M₂ info.2.2.1) = aeval v₂K Qstar; rw [h1]
    -- `BaseOK` on `Fl xK [v₂K, v₁K]` with `A = ℤ q⋆ + κ · SQ {xK, v₁K, v₂K}`
    let A : AddSubgroup K' :=
      { carrier := {μ | ∃ m : ℤ, ∃ s₃ ∈ SQ ({xK, v₁K, v₂K} : Set K'),
          μ = (m : K') * qs + ρK UT.kap * s₃}
        add_mem' := by
          rintro _ _ ⟨m₁, s₁, hs₁, rfl⟩ ⟨m₂, s₂, hs₂, rfl⟩
          exact ⟨m₁ + m₂, s₁ + s₂, add_mem hs₁ hs₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
        neg_mem' := by
          rintro _ ⟨m₁, s₁, hs₁, rfl⟩
          exact ⟨-m₁, -s₁, neg_mem hs₁, by push_cast; ring⟩ }
    obtain ⟨b₁, hb₁⟩ := BM.mem_Fl₁ lv₁K (Differential.XP.PX_le_Fl xK [v₁K] hl₁K)
    have hB : Differential.XB.BaseOK xK [v₂K, v₁K] A :=
      { closed := by
          have hgen₁ : Differential.XP.GenP xK [(v₁K, lv₁K)] := fun g hg ↦ by
            rw [List.mem_singleton.mp hg]
            exact ⟨hv₁0K, hv₁K, hl₁K, hlp₁K⟩
          have hcl₁ : DerivClosed (Differential.Fl xK [v₁K]) :=
            Differential.XP.derivClosed_Fl' xK [(v₁K, lv₁K)] hgen₁ hxK
          change DerivClosed (Differential.Fl xK [v₁K] ⊔ (constants K')⟮v₂K⟯)
          refine hcl₁.adjoin v₂K ?_
          rw [hv₂K]
          exact mul_mem
            ((le_sup_left : Differential.Fl xK [v₁K] ≤ _)
              (Differential.XB.PXV_le_Fl xK v₁K hl₂K))
            ((le_sup_right : _ ≤ Differential.Fl xK [v₁K] ⊔ _)
              (mem_adjoin_simple_self _ v₂K))
        sub := by
          rintro _ ⟨m, s₃, hs₃, rfl⟩
          exact add_mem (hSQ3_Fl2 _ (mul_mem (intCast_mem _ m) hqsS))
            (mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 s₃ hs₃))
        hom := by
          rintro _ ⟨m, s₃, hs₃, rfl⟩ hμ0 e' he' hde'
          refine Differential.XB.hom_exp2Base_gen xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
            v₂K lv₂K hv₂0K hv₂K hl₂K hlv₂_out (ρK UT.kap) hκK' ((m : K') * qs) s₃
            (mul_mem (intCast_mem _ m) hqsS) hs₃ ?_ e' he' hde'
          intro n k hnk
          have hq3 : (n : K') * lv₂K + (k : K') * lv₁K - (m : K') * qs ∈
              SQ ({xK, v₁K, v₂K} : Set K') :=
            sub_mem (add_mem (mul_mem (intCast_mem _ n) hlv₂S) (mul_mem (intCast_mem _ k) hlv₁S))
              (mul_mem (intCast_mem _ m) hqsS)
          obtain ⟨hs0, hre0⟩ := Differential.XB.kappa_zero_SQ3 xK v₁K v₂K (ρK UT.kap) hκK2' hinj3
            s₃ _ hs₃ hq3 (by linear_combination hnk)
          have hmq : (m : K') * qs = 0 := by
            by_cases hm : m = 0
            · rw [hm, Int.cast_zero, zero_mul]
            rcases hQdeg with h0 | hdeg
            · change (m : K') * aeval v₂K Qstar = 0
              rw [h0, map_zero, mul_zero]
            · exfalso
              have hmK : (m : BM.K₂) ≠ 0 := Int.cast_ne_zero.mpr hm
              have h1 : aeval v₂K (C (m : BM.K₂) * Qstar) =
                  aeval v₂K (C ((n : BM.K₂) * η₂_K₂ + (k : BM.K₂) * b₁)) := by
                rw [map_mul, aeval_C, aeval_C, map_add, map_mul, map_mul, map_intCast,
                  map_intCast, map_intCast, hη₂_L, hb₁]
                change (m : K') * qs = _
                linear_combination -hre0
              have h2 := congrArg natDegree (hinj_v₂ h1)
              rw [natDegree_C_mul hmK, natDegree_C] at h2
              omega
          apply hμ0
          rw [hmq, hs0, mul_zero, add_zero] }
    -- `gs`, `GenB`
    set gs := xe2Gs BM ρK v₂K ns infos'
    have hgsB : Differential.XB.GenB xK [v₂K, v₁K] A gs := by
      intro g hg
      obtain ⟨N, hN, info, hinfo, rfl⟩ := mem_xe2Gs_conv BM ρK v₂K _ ns infos hinfos g hg
      obtain ⟨hN0, hNd, hl, hRe1, hIm1, hRe2, hIm2, -, -⟩ := hnodeK N hN info hinfo
      obtain ⟨info', hinfo'_mem, hinfo'⟩ := xe2MapM_mem_left _ ns infos hinfos N hN
      have hinfo_mem : info ∈ infos := by
        rw [hinfo] at hinfo'
        rw [Option.some.inj hinfo']; exact hinfo'_mem
      refine ⟨hN0, hNd, ?_, UE.val xK ρK info.1 + ρK UT.kap * UE.val xK ρK info.2.1,
        add_mem (hSQ3_Fl2 _ hRe2)
          (mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 _ hIm2)), ?_⟩
      · change xe2Ev2 BM v₂K (xe2LC fIae p₁ info) ∈ A
        rw [hl, ← hRe1]
        rcases hreval info hinfo_mem with h0 | h1
        · exact ⟨0, (UE.val xK ρK info.2.1)′, hSQ3_deriv _ hIm2, by rw [h0]; simp⟩
        · exact ⟨1, (UE.val xK ρK info.2.1)′, hSQ3_deriv _ hIm2, by rw [h1]; simp⟩
      · change _ = xe2Ev2 BM v₂K (xe2LC fIae p₁ info)
        rw [hl, map_add, Derivation.leibniz, hκK', smul_zero, add_zero, smul_eq_mul]
    -- Laurent polynomial sum in `K'`
    have hns0_K : ∀ N ∈ rv₂ :: ns, ρK N ≠ 0 := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact hv₂0K
      · obtain ⟨info, -, hinfo⟩ := xe2MapM_mem_left _ ns infos hinfos N hN
        exact (hnodeK N hN info hinfo).1
    obtain ⟨hxokK, hval_rawXK⟩ := xparB_spec xK ρK rv₁ (rv₂ :: ns) hns0_K e rawX hrawX
    obtain ⟨hraw_lenK, hval_rawK⟩ := mapM_xtOne2_val BM ρK rv₁ rv₂ rfl v₂K rfl hιKg ns
      rawX raw hxokK hraw
    obtain ⟨_, hval_grpK⟩ := xe2Grp_spec BM v₂K (ns.map ρK) raw
      (fun p hp ↦ by rw [List.length_map]; exact hraw_lenK p hp)
    have hval_nzK : (nzTerms.map fun p ↦ xe2Ev2 BM v₂K p.2 * monoV (ns.map ρK) p.1).sum =
        ψ (UE.val x ρ e) := by
      rw [filter_nz_sum, hval_grpK, hval_rawK, ← hval_rawXK, xe2_val_map_hom]
    set kterms : List (List ℤ × K') := nzTerms.map fun p ↦ (p.1, xe2Ev2 BM v₂K p.2)
    have hev2_mem : ∀ P : XE2P2 fIae, xe2Ev2 BM v₂K P ∈ Differential.Fl xK [v₂K, v₁K] := by
      intro P
      induction P with
      | nil => simp [xe2Ev2]
      | cons c P' ih =>
        simp only [xe2Ev2, GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X]
        exact add_mem ((le_sup_left : Differential.Fl xK [v₁K] ≤ _) (BM.to_Fl₁ (BM.M₂.sem c)))
          (mul_mem (Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)) ih)
    have hkterms_mem : ∀ q ∈ kterms, q.2 ∈ Differential.Fl xK [v₂K, v₁K] := by
      intro q hq
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
      exact hev2_mem p.2
    have hkterms_nd : (kterms.map fun q ↦ Differential.lin gs q.1).Nodup := by
      rw [List.map_map]
      have hfn : ((fun q : List ℤ × K' ↦ Differential.lin gs q.1) ∘
          fun p : List ℤ × XE2P2 fIae ↦ (p.1, xe2Ev2 BM v₂K p.2)) =
          fun p : List ℤ × XE2P2 fIae ↦ xe2Ev2 BM v₂K (xe2Char fIae (xe2O2 fIae p₁) ls p.1) := by
        funext p
        exact lin_xe2Gs BM ρK v₂K ns infos' hinfos_len p.1
      rw [hfn]
      exact xe2CharsNodup_spec BM v₂K hinj_v₂ ls nzTerms hnodup_b
    have hkterms_sum : (kterms.map (Differential.XP.termVal' gs)).sum =
        ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
      rw [List.map_map]
      have hfn : (Differential.XP.termVal' gs ∘
          fun p : List ℤ × XE2P2 fIae ↦ (p.1, xe2Ev2 BM v₂K p.2)) =
          fun p : List ℤ × XE2P2 fIae ↦ xe2Ev2 BM v₂K p.2 * monoV (ns.map ρK) p.1 := by
        funext p
        simp only [Function.comp, Differential.XP.termVal']
        rw [mono_xe2Gs BM ρK v₂K ns infos' hinfos_len p.1, mul_comm]
      rw [hfn, hval_nzK, heq]
    -- `constField E K' ≤ Fl xK (gs.map Prod.fst ++ [v₂K, v₁K])`
    set Fl_all := Differential.Fl xK (gs.map Prod.fst ++ [v₂K, v₁K])
    have hcf_Fl : ∀ z ∈ constField E K', z ∈ Fl_all := by
      have hE_Fl : ∀ z : E, ψ z ∈ Fl_all := fun z ↦ by
        have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
            insert x (ρ '' {n | n ∈ e.nodes})) := hG z
        refine (Subfield.closure_le (t := Fl_all.toSubfield.comap ψ)).mpr ?_ hz
        rintro w (⟨k, rfl⟩ | rfl | ⟨n, hn, rfl⟩)
        · exact Differential.const_mem_Fl xK _
            (by rw [hψd, deriv_algebraMap, hC, map_zero, map_zero])
        · exact Differential.x_mem_Fl xK _
        · rcases hnodes n hn with ((rfl | rfl) | rfl) | hns'
          · exact Differential.const_mem_Fl xK _ hκK'
          · exact Differential.mem_Fl_of_mem xK _ (by simp [v₁K, ρK])
          · exact Differential.mem_Fl_of_mem xK _ (by simp [v₂K, ρK])
          · refine Differential.mem_Fl_of_mem xK _ (List.mem_append_left _ ?_)
            rw [xe2Gs_fst BM ρK v₂K ns infos' hinfos_len]
            exact List.mem_map_of_mem hns'
      let N_field : IntermediateField E K' := { Fl_all.toSubfield with algebraMap_mem' := hE_Fl }
      have hle : constField E K' ≤ N_field := adjoin_le_iff.mpr fun z hz ↦
        Differential.const_mem_Fl xK _ hz
      exact fun z hz ↦ hle hz
    -- Witness term `w_term ∈ nzTerms`
    simp only [xe2TermNonElemC, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      Bool.or_eq_true, Bool.not_eq_true'] at hw_nelem
    obtain ⟨⟨hw_len, hw_none⟩, hw_gate⟩ := hw_nelem
    have hw_kmem : (w_term.1, xe2Ev2 BM v₂K w_term.2) ∈ kterms :=
      List.mem_map_of_mem hw_mem
    have hw_lin0 : Differential.lin gs w_term.1 ≠ 0 := by
      rw [lin_xe2Gs BM ρK v₂K ns infos' hinfos_len w_term.1]
      have htr_w : GPoly.trim (xe2O2 fIae p₁)
          (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) ≠ [] := fun h0 ↦ by
        rw [h0] at hw_len; cases hw_len
      have hdeg_w : 1 ≤
          (GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1)).natDegree := by
        have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr_w).1; omega
      have hpoly_ne : GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) ≠ 0 :=
        fun h0 ↦ by rw [h0, natDegree_zero] at hdeg_w; omega
      exact fun h0 ↦ hpoly_ne (hinj_v₂ (by rw [map_zero]; exact h0))
    obtain ⟨y, hy_mem, hy_ode⟩ := Differential.XB.liou_split_dep hB s cc
      (fun i hi ↦ (hd i hi).1) gs hgsB kterms hkterms_mem hkterms_nd u v
      (fun i hi ↦ ⟨hcf_Fl _ (hd i hi).2.1, (hd i hi).2.2⟩) (hcf_Fl _ hv)
      hkterms_sum (w_term.1, xe2Ev2 BM v₂K w_term.2) hw_kmem hw_lin0
    rw [lin_xe2Gs BM ρK v₂K ns infos' hinfos_len w_term.1] at hy_ode
    -- the coefficient of `v₂⁰` in the character of the witness term
    have hcRe : ∀ l ∈ lsRe,
        algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) ∈ SQ ({xK, v₁K} : Set K') := by
      intro l hl
      obtain ⟨info, hinfo_mem, rfl⟩ := List.mem_map.mp hl
      obtain ⟨N, hN, hinfo⟩ := xe2MapM_mem_right _ ns infos hinfos info hinfo_mem
      exact (hnodeK N hN info hinfo).2.2.2.2.2.2.2.1
    have hcIm : ∀ l ∈ lsIm,
        algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) ∈ SQ ({xK, v₁K} : Set K') := by
      intro l hl
      obtain ⟨info, hinfo_mem, rfl⟩ := List.mem_map.mp hl
      obtain ⟨N, hN, hinfo⟩ := xe2MapM_mem_right _ ns infos hinfos info hinfo_mem
      exact (hnodeK N hN info hinfo).2.2.2.2.2.2.2.2
    have hq₀ := xe2Char_coeff0R BM lsRe w_term.1 hcRe
    have hs₀ := xe2Char_coeff0R BM lsIm w_term.1 hcIm
    have hχ0 : algebraMap BM.K₂ K'
        ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1)).coeff 0) =
        algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsRe w_term.1)).coeff 0) +
        ιK (NFC.mk fIae [0, 1]) * algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsIm w_term.1)).coeff 0) := by
      have h1 := xe2Char_split BM infos w_term.1
      rw [hls_eq] at h1
      rw [h1, coeff_add, coeff_C_mul, map_add, map_mul, BM.sem₂_cst]
    have hgate' : algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsIm w_term.1)).coeff 0) ≠ 0 ∨
        algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsRe w_term.1)).coeff 0) = 0 := by
      rcases hw_gate with hg | hg
      · left
        intro h0
        have h1 := (map_eq_zero (algebraMap BM.K₂ K')).mp h0
        rw [← xe2_sem_headD BM] at h1
        rw [(BM.M₂.isZero_iff _).mpr h1] at hg
        exact Bool.noConfusion hg
      · right
        rw [← xe2_sem_headD BM, (BM.M₂.isZero_iff _).mp hg, map_zero]
    exact xe2_no_rde_gen BM hxK lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K v₂K lv₂K hv₂0K hv₂K hlv₁S
      hl₂K hlv₂_out hlv₂S η₂P hη₂_deg rfl hκK2 (by rw [hιKg]; exact hκK')
      (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) w_term.2 hw_len hw_none _ _ hq₀ hs₀ hχ0 hgate'
      y hy_mem hy_ode

theorem xe2DecideC0_spec (e : UE) (ans : Bool) (h : xe2DecideC0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xe2DecideC0 at h
  obtain ⟨a₁, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a₂, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h
  exact xe2TryBasesC_spec a₁ a₂ e ans h hC hconst x ρ hx hR hG

theorem xe2DecideC0_ok : UOK xe2DecideC0 := fun e ans h _ _ ↦ xe2DecideC0_spec e ans h

/-- **`xe2DecideC` is a correct decider** (`UOK`). -/
theorem xe2DecideC_ok : UOK xe2DecideC := padKRun_ok xe2DecideC0 xe2DecideC0_ok (-1)

theorem xe2DecideC_spec (e : UE) (ans : Bool) (h : xe2DecideC e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  xe2DecideC_ok e ans h Kc E hC hconst x ρ hx hR hG

end SoundnessC

end Uni
