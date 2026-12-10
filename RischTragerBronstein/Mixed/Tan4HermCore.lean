import RischTragerBronstein.Mixed.Tan4Core
import RischTragerBronstein.Mixed.Tan4HermCodes

/-!
# Hermite reduction at the top of `C(x)(v)(τ₁)(τ₂)`: the two answers (a114)

* `res_coreS`: `res_core` for an integrand `B / (c τᵏ sd)` with a scalar `c` of the level below
  (the certificate of `nChkS`: `B` replaced by `c⁻¹ B`, `c₂` by `c₂ c`);
* `hTest`: the chain of Hermite steps (`hChain`: one identity of polynomial codes per step)
  from the reading `B/D` of the tree, then `nChkS` on the last remainder;
* **`hCore`**: `hTest = true` ⇒ no Liouville form over `C(x)(v)(τ₁)(τ₂)` (the integrand minus the
  derivative of the rational part, an element of `C(x)(v)(τ₁)(τ₂)`, is the last remainder, whose
  residue at `sd` is not constant);
* **`t4_notH`**: no elementary integral (the strong Liouville theorem, as `t4_not`);
* **`hElCore`**, **`t4_elH`**: `hTestE = true` (the chain, then the last remainder
  `c₀ (Pₙ′/Pₙ − P_d′/P_d)` with a constant `c₀`) ⇒ an elementary integral
  (`y + c₀ log(Pₙ/P_d)`).
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace T4

open GenAnti GPoly

section CoreS

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- **`res_core` with a scalar in the denominator**: `B / (c τᵏ sd)`. -/
theorem res_coreS (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F E))
    (B sd u0 u1 u2 Q0 Q1 Q2 Qr Rm : F[X]) (k e0 e1 e2 er : ℕ) (ℓ c c0 c1 c2 : F)
    (hℓ : ℓ ≠ 0) (hc : c ≠ 0) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hX : sd.coeff 0 ≠ 0)
    (h0 : C ℓ ^ e0 * (u0 * (mapCoeffs sd + C η * X * derivative sd) - C c0) = Q0 * sd)
    (h1 : C ℓ ^ e1 * (u1 * X ^ k - C c1) = Q1 * sd)
    (h2 : C ℓ ^ e2 * (u2 * (mapCoeffs sd + C η * X * derivative sd) - C c2 * (u1 * B)) =
      Q2 * sd)
    (hr : C ℓ ^ er * ((C (c2 * c * c1) * mapCoeffs u2 - C (c2 * c * c1)′ * u2) *
      derivative sd - C (c2 * c * c1) * (derivative u2 * mapCoeffs sd)) = Qr * sd + Rm)
    (hdeg : Rm.degree < sd.degree) (hRm : Rm ≠ 0)
    {ι : Type*} (s : Finset ι) (cs : ι → F) (u : ι → E) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hcs : ∀ i ∈ s, (cs i)′ = 0) (v : E) (hv : v ∈ F⟮t⟯)
    (h : aeval t B / (algebraMap F E c * (aeval t sd * t ^ k)) =
      ∑ i ∈ s, algebraMap F E (cs i) * logDeriv (u i) + v′) : False := by
  have hcc : C c * C c⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  refine res_core t htr η ht hconst (C c⁻¹ * B) sd u0 u1 u2 Q0 Q1 Q2 Qr Rm k e0 e1 e2 er ℓ c0 c1
    (c2 * c) hℓ hc0 hc1 (mul_ne_zero hc2 hc) hX h0 h1 ?_ hr hdeg hRm s cs u hu hcs v hv ?_
  · rw [C_mul]
    linear_combination h2 - (C ℓ ^ e2 * C c2 * u1 * B) * hcc
  · have hc' : algebraMap F E c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc
    rw [← h, map_mul, aeval_C, map_inv₀, div_mul_eq_div_div_swap]
    field_simp

end CoreS

section Codes

variable {R : Type} [Field R] [DecidableEq R]

/-- The summands of the tree, each with its chain (`ds`: `kᵢ` and the steps): the sum of the last
remainders `B / (c τᴷ sd)` and the checks (`hPreG`). -/
def hPreT (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ tf : ME) (sd : GPoly (GFrac (GFrac (GFrac R)))) (K : ℕ)
    (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R)))))) :
    GPoly (GFrac (GFrac (GFrac R))) × GFrac (GFrac (GFrac R)) × Bool :=
  hPreG (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) sd K (rd4 iR pq tb₁) (meAdds tf) ds

/-- **The test with Hermite reduction** (*not elementary*): the chains of the summands, then the
certificate of a non-constant residue of the sum of the last remainders (`nChkS`). -/
def hTest (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ tf : ME)
    (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R)))))) (cc : NCert (GFrac (GFrac (GFrac R)))) :
    Bool :=
  let r := hPreT iR pq tb₁ tb₂ tf cc.sd cc.k ds
  r.2.2 && nChkS (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) r.1 r.2.1 cc

/-- **The test with Hermite reduction** (*elementary*): the chains of the summands, then the sum
of the last remainders is `c₀ (Pₙ′/Pₙ − P_d′/P_d)` with a constant `c₀` (a tree; `remLogOK`). -/
def hTestE (iR : R) (pq : CPoly ℚ) (tb₁ tb₂ tf : ME) (sd : GPoly (GFrac (GFrac (GFrac R)))) (K : ℕ)
    (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R)))))) (c0 : ME)
    (Pn Pd : GPoly (GFrac (GFrac (GFrac R)))) : Bool :=
  let r := hPreT iR pq tb₁ tb₂ tf sd K ds
  let c := c0.comp (O3 iR pq tb₁) (at3 iR pq)
  r.2.2 && !isZero (O3 iR pq tb₁) sd && (O3 iR pq tb₁).isZero ((O3 iR pq tb₁).deriv c) &&
    remLogOK (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) r.1 r.2.1 K sd c Pn Pd

end Codes

section HCore

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

set_option maxHeartbeats 6400000 in
-- the chain read in `C(x)(v)(τ₁)[τ₂]`, the certificate of the last remainder, `res_coreS`
/-- **No Liouville form** after Hermite reduction: an integrand `tf` with `hTest = true` is not
`∑ cᵢ uᵢ′/uᵢ + w′` with constants `cᵢ` and `uᵢ`, `w` in `C(x)(v)(τ₁)(τ₂)`. -/
theorem hCore (ι : R →+* constants E) (iR : R) (x κ : E) (hx : x′ = 1)
    (hι : ((ι iR : constants E) : E) = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : E) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : E) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ E) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₂)
    (tf : ME) (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R))))))
    (cc : NCert (GFrac (GFrac (GFrac R)))) (hN : hTest iR pq tb₁ tb₂ tf ds cc = true)
    {ιs : Type*} (s : Finset ιs) (c : ιs → E) (u : ιs → E)
    (hu : ∀ i ∈ s, u i ∈ Fl x [t₂, t₁, v] ∧ u i ≠ 0) (hc : ∀ i ∈ s, (c i)′ = 0)
    (w : E) (hw : w ∈ Fl x [t₂, t₁, v])
    (h : tf.ev (g4 x v t₁ κ t₂) = ∑ i ∈ s, c i * logDeriv (u i) + w′) : False := by
  classical
  have hκ' : κ′ = 0 := by rw [← hι]; exact (ι iR).2
  obtain ⟨-, hcl2, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : E, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, hcst, hηc⟩ := models3 ι iR x κ hx hι pq v hv t₁ tb₁ ht₁' htrv htr1
  set T := Fl x [t₁, v] with hTdef
  letI : Differential T := differentialOfDerivClosed hcl2
  haveI : DifferentialAlgebra T E := differentialAlgebra_of_derivClosed hcl2
  haveI : CharZero T := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set MT := restrictT T hcl2 M3 hT3 with hMT
  have hsemT : ∀ c, ((MT.sem c : T) : E) = M3.sem c := fun c ↦ rfl
  have hcoe : ∀ a : T, algebraMap T E a = (a : E) := fun a ↦ rfl
  -- evaluation at `τ₂`
  have hinj : Function.Injective (aeval t₂ : T[X] →ₐ[T] E) :=
    transcendental_iff_injective.mp htr2
  set ev : T[X] →+* E := (aeval t₂ : T[X] →ₐ[T] E).toRingHom with hev
  have hevp : ∀ p, ev (GPoly.toPoly MT p) = 0 → GPoly.toPoly MT p = 0 := fun p h0 ↦
    hinj (by rw [map_zero]; exact h0)
  have hevC : ∀ a : T, ev (Polynomial.C a) = (a : E) := fun a ↦ by
    rw [hev]
    exact aeval_C _ _
  have hevX : ev X = t₂ := by rw [hev]; exact aeval_X _
  have hone : GPoly.toPoly MT [(O3 iR pq tb₁).one] = 1 := by
    simp [GPoly.toPoly_cons, MT.sem_one]
  have hatP : ∀ n, GPoly.toPoly MT (atP iR pq tb₁ n).2 ≠ 0 ∧
      g4 x v t₁ κ t₂ n = ev (GPoly.toPoly MT (atP iR pq tb₁ n).1) /
        ev (GPoly.toPoly MT (atP iR pq tb₁ n).2) := by
    intro n
    unfold atP
    split_ifs with h4
    · subst h4
      refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one]
      simp [GPoly.toPoly_cons, MT.sem_zero, MT.sem_one, hevX, g4]
    · refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one, g4_ne _ _ _ _ _ n h4, ← hat3 n]
      simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, hevC]
      rfl
  have hcsP : ∀ q : ℚ, GPoly.toPoly MT (cstP iR pq tb₁ q).2 ≠ 0 ∧
      (q : E) = ev (GPoly.toPoly MT (cstP iR pq tb₁ q).1) /
        ev (GPoly.toPoly MT (cstP iR pq tb₁ q).2) := by
    intro q
    have hc1 : ∀ r : ℚ, GPoly.toPoly MT [cstC (R := R) pq r] = Polynomial.C (MT.sem (cstC pq r)) :=
      fun r ↦ by simp [GPoly.toPoly_cons]
    have hc2 : ∀ r : ℚ, ((MT.sem (cstC (R := R) pq r) : T) : E) = (r : E) := fun r ↦ by
      rw [hsemT, hcst]
    unfold cstP
    rw [hc1, hc1, hevC, hevC, hc2, hc2]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rw [Polynomial.C_eq_zero] at h0
      have h1 := congrArg Subtype.val h0
      rw [hc2] at h1
      have : ((q.den : ℚ) : E) ≠ 0 := by exact_mod_cast q.den_nz
      exact this h1
    · rw [Rat.cast_natCast, Rat.cast_intCast]
      exact Rat.cast_def q
  have hrd := rdC_spec MT ev hevp (atP iR pq tb₁) (cstP iR pq tb₁) (g4 x v t₁ κ t₂) hatP hcsP tf
  -- the chain of Hermite steps, then the certificate of the last remainder
  have hrdA := rdC_spec MT ev hevp (atP iR pq tb₁) (cstP iR pq tb₁) (g4 x v t₁ κ t₂) hatP hcsP
  unfold hTest at hN
  simp only [Bool.and_eq_true] at hN
  obtain ⟨hch, hS⟩ := hN
  have hnz : ∀ a, (O3 iR pq tb₁).isZero a = false → MT.sem a ≠ 0 := fun a ha h0 ↦ by
    rw [(MT.isZero_iff a).mpr h0] at ha
    exact Bool.noConfusion ha
  -- `η`
  set η : T := MT.sem (lift (O2 pq) (etaC iR pq tb₂)) with hηdef
  have hηE : (η : E) = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ := by
    rw [hηdef, hsemT, hηc, hb₂, hd]
  have hw4 : GPoly.toPoly MT (w4 iR pq tb₁ tb₂) = Polynomial.C η * X := by
    rw [w4, GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, MT.sem_zero, ← hηdef,
      map_zero, zero_add, mul_zero, add_zero, mul_comm]
  have hdT : ∀ p, GPoly.toPoly MT (derivT (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) p) =
      mapCoeffs (GPoly.toPoly MT p) + Polynomial.C η * X * derivative (GPoly.toPoly MT p) :=
    fun p ↦ by rw [toPoly_derivT, hw4, implicitDeriv_apply']
  have ht₂w : t₂′ = aeval t₂ (GPoly.toPoly MT (w4 iR pq tb₁ tb₂)) := by
    rw [hw4, map_mul, aeval_C, aeval_X, hcoe, hηE, ht₂]
  have hevA : ∀ p : T[X], ev p = aeval t₂ p := fun p ↦ rfl
  -- the last certificate
  simp only [nChkS, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRm, hcS⟩, hX⟩, hc0⟩, h0⟩, hc1⟩, h1⟩, hc2⟩, h2⟩, hr⟩, hdeg⟩ := hS
  have hsd0 : GPoly.toPoly MT cc.sd ≠ 0 := fun h0 ↦ by
    have := hnz _ hX
    rw [← coeff0_toPoly, h0, Polynomial.coeff_zero] at this
    exact this rfl
  -- the chains of the summands
  obtain ⟨y, hy, hfy, hc₁⟩ := hPreG_spec MT t₂ (w4 iR pq tb₁ tb₂) cc.sd cc.k ht₂w
    (fun p h0 ↦ hevp p h0) ht₂0 hsd0 (rd4 iR pq tb₁) (ME.ev (g4 x v t₁ κ t₂)) hrdA
    (meAdds tf) ds hch
  rw [meAdds_ev] at hfy
  unfold hPreT at hcS h2 hr
  generalize hR : hPreG (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) cc.sd cc.k (rd4 iR pq tb₁) (meAdds tf)
    ds = r at hfy hc₁ hcS h2 hr
  set ℓ := MT.sem (lead (O3 iR pq tb₁) (trim (O3 iR pq tb₁) cc.sd)) with hℓ
  have hℓ0 : ℓ ≠ 0 := lead_ne_zero MT hsd0
  have e0 := congChk_spec MT h0
  have e1 := congChk_spec MT h1
  have e2 := congChk_spec MT h2
  have er := remChk_spec MT hr
  simp only [toPoly_sub, toPoly_mul, toPoly_smul, hdT, toPoly_shiftX, GPoly.toPoly_cons,
    GPoly.toPoly_nil, mul_zero, add_zero, MT.sem_one, map_one, mul_one] at e0 e1 e2
  rw [toPoly_tTil, MT.sem_mul, MT.sem_mul] at er
  have hadj : ∀ z ∈ Fl x [t₂, t₁, v], z ∈ (↥T)⟮t₂⟯ := by
    intro z hz
    let S : IntermediateField (constants E) E :=
      { ((↥T)⟮t₂⟯).toSubfield with
        algebraMap_mem' := fun r ↦ ((↥T)⟮t₂⟯).algebraMap_mem ⟨(r : E), const_mem_Fl x _ r.2⟩ }
    have hle : Fl x [t₂, t₁, v] ≤ S := by
      show Fl x [t₁, v] ⊔ (constants E)⟮t₂⟯ ≤ S
      refine sup_le (fun y hy ↦ ((↥T)⟮t₂⟯).algebraMap_mem ⟨y, hy⟩) ?_
      rw [adjoin_simple_le_iff]
      exact mem_adjoin_simple_self (↥T) t₂
    exact hle hz
  refine res_coreS (F := T) t₂ htr2 η (by rw [hcoe, hηE, ht₂])
    (fun z _ hz ↦ ⟨⟨z, const_mem_Fl x _ hz⟩, rfl⟩)
    (GPoly.toPoly MT r.1) (GPoly.toPoly MT cc.sd) (GPoly.toPoly MT cc.u0)
    (GPoly.toPoly MT cc.u1) (GPoly.toPoly MT cc.u2) (GPoly.toPoly MT cc.Q0)
    (GPoly.toPoly MT cc.Q1) (GPoly.toPoly MT cc.Q2) (GPoly.toPoly MT cc.Qr)
    (GPoly.toPoly MT cc.Rm) cc.k cc.e0 cc.e1 cc.e2 cc.er ℓ (MT.sem r.2.1) (MT.sem cc.c0)
    (MT.sem cc.c1) (MT.sem cc.c2) hℓ0 hc₁ (hnz _ hc0) (hnz _ hc1) (hnz _ hc2)
    (by rw [coeff0_toPoly]; exact hnz _ hX)
    (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
    (by linear_combination er)
    (degree_lt_of_trim_length_lt MT hdeg)
    (fun h0 ↦ by rw [(GPoly.isZero_iff MT _).mpr h0] at hRm; exact Bool.noConfusion hRm)
    s (fun i ↦ if hi : i ∈ s then (⟨c i, const_mem_Fl x _ (hc i hi)⟩ : T) else 0) u
    (fun i hi ↦ ⟨?_, (hu i hi).2⟩)
    (fun i hi ↦ by
      rw [dif_pos hi]
      exact Subtype.ext (hc i hi))
    (w - y) (sub_mem (hadj w hw) hy) ?_
  · exact hadj _ (hu i hi).1
  · have hsum : ∑ i ∈ s, algebraMap T E
        (if hi : i ∈ s then (⟨c i, const_mem_Fl x _ (hc i hi)⟩ : T) else 0) * logDeriv (u i) =
        ∑ i ∈ s, c i * logDeriv (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [dif_pos hi]; rfl
    rw [hsum, Derivation.map_sub, show algebraMap T E (MT.sem r.2.1) *
      (aeval t₂ (GPoly.toPoly MT cc.sd) * t₂ ^ cc.k) = algebraMap T E (MT.sem r.2.1) * t₂ ^ cc.k *
        aeval t₂ (GPoly.toPoly MT cc.sd) by ring, ← hfy, h]
    ring

set_option maxHeartbeats 6400000 in
-- the chain read in `C(x)(v)(τ₁)[τ₂]`, the last remainder a constant times a logarithmic derivative
/-- **Elementary** after Hermite reduction: an integrand `tf` with `hTestE = true` is
`y′ + c₀ (Pₙ/P_d)′/(Pₙ/P_d)`, `y` in `C(x)(v)(τ₁)(τ₂)`. -/
theorem hElCore (ι : R →+* constants E) (iR : R) (x κ : E) (hx : x′ = 1)
    (hι : ((ι iR : constants E) : E) = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : E) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : E) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ E) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ E) x v l₂)
    (tf : ME) (sd : GPoly (GFrac (GFrac (GFrac R)))) (k : ℕ)
    (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R)))))) (c0 : ME)
    (Pn Pd : GPoly (GFrac (GFrac (GFrac R)))) (hE : hTestE iR pq tb₁ tb₂ tf sd k ds c0 Pn Pd = true) :
    HasElementaryIntegral (tf.ev (g4 x v t₁ κ t₂)) := by
  classical
  have hκ' : κ′ = 0 := by rw [← hι]; exact (ι iR).2
  obtain ⟨-, hcl2, htrv, htr1, htr2⟩ := tower_cert x hx κ hκ hκ' pq hpq v hv0 hv l₁ l₂ t₁ t₂
    ht₁0 ht₂0 ht₁ ht₂ hcert
  have hd : ∀ e : E, (κ * e)′ = κ * e′ := fun e ↦ by
    rw [Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  have ht₁' : t₁′ = (κ * tb₁.ev (g2 x v κ))′ * t₁ := by rw [ht₁, hb₁, hd]
  obtain ⟨M3, hT3, hat3, hcst, hηc⟩ := models3 ι iR x κ hx hι pq v hv t₁ tb₁ ht₁' htrv htr1
  set T := Fl x [t₁, v] with hTdef
  letI : Differential T := differentialOfDerivClosed hcl2
  haveI : DifferentialAlgebra T E := differentialAlgebra_of_derivClosed hcl2
  haveI : CharZero T := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set MT := restrictT T hcl2 M3 hT3 with hMT
  have hsemT : ∀ c, ((MT.sem c : T) : E) = M3.sem c := fun c ↦ rfl
  have hcoe : ∀ a : T, algebraMap T E a = (a : E) := fun a ↦ rfl
  -- evaluation at `τ₂`
  have hinj : Function.Injective (aeval t₂ : T[X] →ₐ[T] E) :=
    transcendental_iff_injective.mp htr2
  set ev : T[X] →+* E := (aeval t₂ : T[X] →ₐ[T] E).toRingHom with hev
  have hevp : ∀ p, ev (GPoly.toPoly MT p) = 0 → GPoly.toPoly MT p = 0 := fun p h0 ↦
    hinj (by rw [map_zero]; exact h0)
  have hevC : ∀ a : T, ev (Polynomial.C a) = (a : E) := fun a ↦ by
    rw [hev]
    exact aeval_C _ _
  have hevX : ev X = t₂ := by rw [hev]; exact aeval_X _
  have hone : GPoly.toPoly MT [(O3 iR pq tb₁).one] = 1 := by
    simp [GPoly.toPoly_cons, MT.sem_one]
  have hatP : ∀ n, GPoly.toPoly MT (atP iR pq tb₁ n).2 ≠ 0 ∧
      g4 x v t₁ κ t₂ n = ev (GPoly.toPoly MT (atP iR pq tb₁ n).1) /
        ev (GPoly.toPoly MT (atP iR pq tb₁ n).2) := by
    intro n
    unfold atP
    split_ifs with h4
    · subst h4
      refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one]
      simp [GPoly.toPoly_cons, MT.sem_zero, MT.sem_one, hevX, g4]
    · refine ⟨by rw [hone]; exact one_ne_zero, ?_⟩
      rw [hone, map_one, div_one, g4_ne _ _ _ _ _ n h4, ← hat3 n]
      simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, hevC]
      rfl
  have hcsP : ∀ q : ℚ, GPoly.toPoly MT (cstP iR pq tb₁ q).2 ≠ 0 ∧
      (q : E) = ev (GPoly.toPoly MT (cstP iR pq tb₁ q).1) /
        ev (GPoly.toPoly MT (cstP iR pq tb₁ q).2) := by
    intro q
    have hc1 : ∀ r : ℚ, GPoly.toPoly MT [cstC (R := R) pq r] = Polynomial.C (MT.sem (cstC pq r)) :=
      fun r ↦ by simp [GPoly.toPoly_cons]
    have hc2 : ∀ r : ℚ, ((MT.sem (cstC (R := R) pq r) : T) : E) = (r : E) := fun r ↦ by
      rw [hsemT, hcst]
    unfold cstP
    rw [hc1, hc1, hevC, hevC, hc2, hc2]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rw [Polynomial.C_eq_zero] at h0
      have h1 := congrArg Subtype.val h0
      rw [hc2] at h1
      have : ((q.den : ℚ) : E) ≠ 0 := by exact_mod_cast q.den_nz
      exact this h1
    · rw [Rat.cast_natCast, Rat.cast_intCast]
      exact Rat.cast_def q
  have hrd := rdC_spec MT ev hevp (atP iR pq tb₁) (cstP iR pq tb₁) (g4 x v t₁ κ t₂) hatP hcsP tf
  -- the chain of Hermite steps, then the last remainder
  have hrdA := rdC_spec MT ev hevp (atP iR pq tb₁) (cstP iR pq tb₁) (g4 x v t₁ κ t₂) hatP hcsP
  unfold hTestE at hE
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hE
  obtain ⟨⟨⟨hch, hsdz⟩, hc0⟩, hrem⟩ := hE
  -- `η`
  set η : T := MT.sem (lift (O2 pq) (etaC iR pq tb₂)) with hηdef
  have hηE : (η : E) = κ * (Uni.evV (algebraMap ℚ E) x v l₂)′ := by
    rw [hηdef, hsemT, hηc, hb₂, hd]
  have hw4 : GPoly.toPoly MT (w4 iR pq tb₁ tb₂) = Polynomial.C η * X := by
    rw [w4, GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, MT.sem_zero, ← hηdef,
      map_zero, zero_add, mul_zero, add_zero, mul_comm]
  have ht₂w : t₂′ = aeval t₂ (GPoly.toPoly MT (w4 iR pq tb₁ tb₂)) := by
    rw [hw4, map_mul, aeval_C, aeval_X, hcoe, hηE, ht₂]
  have hd2 : ∀ p, aeval t₂ (GPoly.toPoly MT (derivT (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) p)) =
      (aeval t₂ (GPoly.toPoly MT p))′ := fun p ↦ by
    rw [toPoly_derivT, deriv_aeval_eq_implicitDeriv t₂ _ ht₂w]
  have hevA : ∀ p : T[X], ev p = aeval t₂ p := fun p ↦ rfl
  have hsd0 : GPoly.toPoly MT sd ≠ 0 := fun h0 ↦ by
    rw [(GPoly.isZero_iff MT _).mpr h0] at hsdz
    cases hsdz
  obtain ⟨y, hy, hfy, hc₁⟩ := hPreG_spec MT t₂ (w4 iR pq tb₁ tb₂) sd k ht₂w
    (fun p h0 ↦ hevp p h0) ht₂0 hsd0 (rd4 iR pq tb₁) (ME.ev (g4 x v t₁ κ t₂)) hrdA
    (meAdds tf) ds hch
  rw [meAdds_ev] at hfy
  unfold hPreT at hrem
  generalize hR : hPreG (O3 iR pq tb₁) (w4 iR pq tb₁ tb₂) sd k (rd4 iR pq tb₁) (meAdds tf)
    ds = r at hfy hc₁ hrem
  simp only [remLogOK, Bool.and_eq_true, Bool.not_eq_true'] at hrem
  obtain ⟨⟨hPn, hPd⟩, hz⟩ := hrem
  have hne : ∀ p, isZero (O3 iR pq tb₁) p = false → aeval t₂ (GPoly.toPoly MT p) ≠ 0 :=
    fun p hp h0 ↦ by rw [(GPoly.isZero_iff MT _).mpr (hevp p h0)] at hp; cases hp
  have e := (GPoly.isZero_iff MT _).mp hz
  rw [toPoly_sub, sub_eq_zero] at e
  have e' := congrArg (aeval t₂) e
  simp only [toPoly_mul, toPoly_smul, toPoly_shiftX, toPoly_sub, map_mul, map_sub, map_pow,
    aeval_C, aeval_X, hd2, MT.sem_mul] at e'
  -- the constant
  set C0 : E := algebraMap T E (MT.sem (c0.comp (O3 iR pq tb₁) (at3 iR pq))) with hC0
  have hC0d : C0′ = 0 := by
    rw [hC0, deriv_algebraMap, ← MT.sem_deriv, (MT.isZero_iff _).mp hc0, map_zero]
  have hpn := hne _ hPn
  have hpd := hne _ hPd
  have hcE : algebraMap T E (MT.sem r.2.1) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap T E).injective).mpr hc₁
  have hsE : aeval t₂ (GPoly.toPoly MT sd) ≠ 0 := hne _ hsdz
  have hR' : aeval t₂ (GPoly.toPoly MT r.1) / (algebraMap T E (MT.sem r.2.1) * t₂ ^ k *
      aeval t₂ (GPoly.toPoly MT sd)) = C0 * ((aeval t₂ (GPoly.toPoly MT Pn))′ /
        aeval t₂ (GPoly.toPoly MT Pn) - (aeval t₂ (GPoly.toPoly MT Pd))′ /
          aeval t₂ (GPoly.toPoly MT Pd)) := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hcE (pow_ne_zero _ ht₂0)) hsE)]
    field_simp
    linear_combination e'
  have hval : tf.ev (g4 x v t₁ κ t₂) = y′ + C0 * logDeriv (aeval t₂ (GPoly.toPoly MT Pn) /
      aeval t₂ (GPoly.toPoly MT Pd)) := by
    rw [logDeriv_div _ _ hpn hpd]
    unfold logDeriv
    rw [← hR']
    linear_combination hfy
  rw [hval]
  have := hasElementaryIntegral_of_liouville_form y
    [(C0, aeval t₂ (GPoly.toPoly MT Pn) / aeval t₂ (GPoly.toPoly MT Pd))] (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hC0d, div_ne_zero hpn hpd⟩)
  simpa using this

end HCore

section Answers

variable {R : Type} [Field R] [DecidableEq R] [CharZero R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

/-- **The elementary side after Hermite reduction**: in a differential field with the tower of
`tower_cert`, an integrand with `hTestE = true` has an elementary integral. -/
theorem t4_elH (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (tf : ME) (sd : GPoly (GFrac (GFrac (GFrac R)))) (k : ℕ)
    (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R)))))) (c0 : ME)
    (Pn Pd : GPoly (GFrac (GFrac (GFrac R)))) (hE : hTestE iR pq tb₁ tb₂ tf sd k ds c0 Pn Pd = true) :
    HasElementaryIntegral (tf.ev (g4 x v t₁ κ t₂)) :=
  hElCore (toConst ι hιc) iR x κ hx hι hκ pq hpq v hv0 hv l₁ l₂ t₁ t₂ ht₁0 ht₂0 ht₁ ht₂ hcert
    tb₁ tb₂ hb₁ hb₂ tf sd k ds c0 Pn Pd hE

set_option maxHeartbeats 3200000 in
-- the strong Liouville theorem in an elementary extension, then `nCore` there
/-- **The not-elementary side after Hermite reduction**: in a differential field generated over
its constants by `x`, `v`, `τ₁`, `τ₂`, an integrand with `hTest = true` has no elementary
integral. -/
theorem t4_notH (ι : R →+* L) (hιc : ∀ r, (ι r)′ = 0) (iR : R) (x κ : L) (hx : x′ = 1)
    (hι : ι iR = κ) (hκ : κ ^ 2 = -1)
    (pq : CPoly ℚ) (hpq : CPoly.toPoly (CPoly.deriv pq) ≠ 0)
    (v : L) (hv0 : v ≠ 0) (hv : v′ = aeval x (CPoly.toPoly (CPoly.deriv pq)) * v)
    (l₁ l₂ : List (CPoly ℚ)) (t₁ t₂ : L) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (ht₁ : t₁′ = κ * (Uni.evV (algebraMap ℚ L) x v l₁)′ * t₁)
    (ht₂ : t₂′ = κ * (Uni.evV (algebraMap ℚ L) x v l₂)′ * t₂)
    (hcert : indOK (Uni.dVx (CPoly.deriv pq) 0 l₁) (Uni.dVx (CPoly.deriv pq) 0 l₂) = true)
    (tb₁ tb₂ : ME) (hb₁ : tb₁.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₁)
    (hb₂ : tb₂.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l₂)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v (insert t₁ (insert t₂ {c : L | c′ = 0})))))
    (tf : ME) (ds : List (ℕ × List (HStep (GFrac (GFrac (GFrac R))))))
    (cc : NCert (GFrac (GFrac (GFrac R)))) (hN : hTest iR pq tb₁ tb₂ tf ds cc = true) :
    ¬HasElementaryIntegral (tf.ev (g4 x v t₁ κ t₂)) := by
  classical
  rintro ⟨E, _, _, _, _, hE, G, hG⟩
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  have hκ' : κ′ = 0 := by rw [← hι]; exact hιc iR
  -- the data in `E`
  have hιE : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ hψc _ (hιc r)
  have hevV : ∀ l : List (CPoly ℚ), ψ (Uni.evV (algebraMap ℚ L) x v l) =
      Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l := fun l ↦ by
    rw [Uni.evV_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hg2 : ∀ n, g2 (ψ x) (ψ v) (ψ κ) n = ψ (g2 x v κ n) := fun n ↦ by
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl
  have hg4 : ∀ n, g4 (ψ x) (ψ v) (ψ t₁) (ψ κ) (ψ t₂) n = ψ (g4 x v t₁ κ t₂ n) := fun n ↦ by
    unfold g4
    split_ifs
    · rfl
    · rfl
    · exact hg2 n
  have hbE : ∀ (tb : ME) (l : List (CPoly ℚ)), tb.ev (g2 x v κ) = Uni.evV (algebraMap ℚ L) x v l →
      tb.ev (g2 (ψ x) (ψ v) (ψ κ)) = Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l := fun tb l hb ↦ by
    rw [show g2 (ψ x) (ψ v) (ψ κ) = fun n ↦ ψ (g2 x v κ n) from funext hg2, ME_ev_map, hb,
      hevV]
  have htE : ∀ (t : L) (l : List (CPoly ℚ)), t′ = κ * (Uni.evV (algebraMap ℚ L) x v l)′ * t →
      (ψ t)′ = ψ κ * (Uni.evV (algebraMap ℚ E) (ψ x) (ψ v) l)′ * ψ t := fun t l ht ↦ by
    rw [hψd, ht, ← hevV, hψd, map_mul, map_mul]
  have hvE : (ψ v)′ = aeval (ψ x) (CPoly.toPoly (CPoly.deriv pq)) * ψ v := by
    rw [hψd, hv, map_mul, aeval_def, aeval_def, hom_eval₂]
    congr 2
    exact RingHom.ext_rat _ _
  -- the strong Liouville theorem
  obtain ⟨ιs, s, c, u, w, hdata, hw, heq⟩ := liouville_strong hE _ G hG
  -- `L` and the constant field land in `C(x)(v)(τ₁)(τ₂)`
  set Ftop := Fl (ψ x) [ψ t₂, ψ t₁, ψ v] with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have hle : Subfield.closure (insert x (insert v (insert t₁ (insert t₂ {c : L | c′ = 0})))) ≤
        Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      intro z hz
      change ψ z ∈ Ftop
      rcases hz with h | h | h | h | hz
      · rw [h]; exact x_mem_Fl (ψ x) _
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · rw [h]; exact mem_Fl_of_mem (ψ x) _ (by simp)
      · exact const_mem_Fl (ψ x) _ (hψc z hz)
    exact hle (gen a)
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl (ψ x) _ hz
    exact fun z hz ↦ this hz
  refine hCore (toConst (ψ.comp ι) hιE) iR (ψ x) (ψ κ) (by rw [hψd, hx, map_one])
    (by change ψ (ι iR) = ψ κ; rw [hι]) (by rw [← map_pow, hκ, map_neg, map_one]) pq hpq (ψ v)
    ((map_ne_zero_iff _ ψ.injective).mpr hv0) hvE l₁ l₂ (ψ t₁) (ψ t₂)
    ((map_ne_zero_iff _ ψ.injective).mpr ht₁0) ((map_ne_zero_iff _ ψ.injective).mpr ht₂0)
    (htE t₁ l₁ ht₁) (htE t₂ l₂ ht₂) hcert tb₁ tb₂ (hbE tb₁ l₁ hb₁) (hbE tb₂ l₂ hb₂) tf ds cc hN s c u
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩) (fun i hi ↦ (hdata i hi).1) w
    (hcf _ hw) ?_
  rw [show g4 (ψ x) (ψ v) (ψ t₁) (ψ κ) (ψ t₂) = fun n ↦ ψ (g4 x v t₁ κ t₂ n) from funext hg4,
    ME_ev_map]
  exact heq

end Answers

end T4

end Differential
