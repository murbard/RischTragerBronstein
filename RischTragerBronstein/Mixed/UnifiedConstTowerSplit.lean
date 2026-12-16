import RischTragerBronstein.Mixed.UnifiedConstScale
import RischTragerBronstein.Mixed.UnifiedSupG
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.OneRad
import RischTragerBronstein.Algebraic.SuperEmbed
import RischTragerBronstein.Liouville.Transcendence

/-!
# Tower constant-split (`CS2.split_gen`) over transcendental & radical towers and higher even roots

This module proves linear disjointness of constant quadratic radicals `κ = √d` (`d ∈ ℚ` non-square)
from transcendental and radical towers over `ℚ(x)`, and wires `CS2.split_gen` together with a
generalized shifted-logarithm reading (`lsgDecide`) allowing bare and shifted logarithm occurrences
in the same expression:

1. **`CTS.nsq_transc`**: if `κ ∉ k` (`k : IntermediateField ℚ E`) and `t` is transcendental over
   `k`, then `κ ∉ k⟮t⟯` (leading-coefficient descent in `k[X]`).
2. **`CTS.transc_adjoin_kappa`**: if `t` is transcendental over `k` and `κ² = d ∈ ℚ`, then `t`
   remains transcendental over `k⟮κ⟯`.
3. **`CTS.kappa_notin_rad_over`**: for **any** `n ≥ 1` (including **all higher even roots**
   `y^{2m} = a(t)`, `n = 4, 6, 8, …`) and any squarefree non-constant `a ∈ ℚ[X]`, if `κ ∉ k`,
   `Transcendental k t`, and `yⁿ = a(t)`, then `κ ∉ ℚ(k, t, y)` — proved via Eisenstein–Gauss
   (`minpoly_superelliptic` over `k` and over `k⟮κ⟯`) comparing `[F⟮κ, y⟯ : F] = 2 n` against
   `[F⟮y⟯ : F] = n` (`F = k⟮t⟯`).
4. **`csEvenDecide D`** (`csEvenDecide_ok : UOK D → UOK (csEvenDecide D)`): constant split beside
   higher even (or arbitrary index `n ≥ 2`) roots `yⁿ = a(x)` (`(x + √2)/(x³ + 1)^{1/6}`,
   `(x + √3)/(x⁴ + 1)^{1/6}`, `(x + √2)/(x² + 1)^{1/8}`).
5. **`ctsDecide D`** (`ctsDecide_ok : UOK D → UOK (ctsDecide D)`): constant split over
   transcendental + radical towers `N = ℚ(x, t, ⁿ√a(t))` (`t = log u`, `atan u`, or `exp p`).
6. **`lsgDecide D`** (`lsgDecide_ok : UOK D → UOK (lsgDecide D)`): generalized logarithm shift
   rewriting `log a + K ↦ ℓ` and bare `log a ↦ ℓ − K`, turning `log(x) √(log(x) + √2)` into
   `(ℓ − √2) √ℓ` and deciding it via `ctsDecide` (`uDecideConstTowerSplit_ok : UOK`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Uni.CTS

open Curves.MT.Front Biquad CPoly Uni.CS

attribute [local instance] Uni.CS.instDiffQ Uni.CS.instDiffAlgQ

section Disjoint

variable {E : Type} [Field E] [CharZero E]

/-- **Transcendental step preserves constant non-membership**: if `κ² = d ∈ ℚ` (non-square),
`κ ∉ k`, and `t` is transcendental over `k`, then `κ ∉ k⟮t⟯`. -/
theorem nsq_transc (k : IntermediateField ℚ E) (κ t : E) (d : ℚ)
    (hκ : κ ^ 2 = (d : E)) (hd : ∀ q : ℚ, q * q ≠ d) (hnot : κ ∉ k)
    (htr : Transcendental k t) : κ ∉ k⟮t⟯ := by
  intro hmem
  have hd0 : d ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; ring)
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hκ
    exact hd0 (by exact_mod_cast hκ.symm)
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k κ).mp hmem
  by_cases hs : aeval t s = 0
  · rw [hs, div_zero] at hrs
    exact hκ0 hrs
  · have hs0 : s ≠ 0 := fun h0 ↦ hs (by rw [h0, map_zero])
    set dk : k := algebraMap ℚ k d
    have hdk : (dk : E) = (d : E) := by
      show algebraMap ℚ E d = (d : E)
      exact eq_ratCast (algebraMap ℚ E) d
    have h2 : aeval t (r ^ 2) = aeval t (C dk * s ^ 2) := by
      rw [map_pow, map_mul, map_pow, aeval_C]
      change (aeval t r) ^ 2 = (dk : E) * (aeval t s) ^ 2
      rw [hdk, ← hκ, hrs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
    have h3 : r ^ 2 = C dk * s ^ 2 := (transcendental_iff_injective.mp htr) h2
    have hlc := congrArg leadingCoeff h3
    rw [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow] at hlc
    have hls : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hs0
    set w : k := r.leadingCoeff / s.leadingCoeff
    have hw2 : (w : E) ^ 2 = κ ^ 2 := by
      have hwk : w ^ 2 = dk := by
        dsimp only [w]
        field_simp
        linear_combination hlc
      have hwE := congrArg (algebraMap k E) hwk
      rw [map_pow] at hwE
      change (w : E) ^ 2 = (dk : E) at hwE
      rw [hwE, hdk, hκ]
    have hfac : ((w : E) - κ) * ((w : E) + κ) = 0 := by linear_combination hw2
    rcases mul_eq_zero.mp hfac with h1 | h1
    · have : κ = (w : E) := (sub_eq_zero.mp h1).symm
      exact hnot (this ▸ w.2)
    · have : κ = -(w : E) := eq_neg_of_add_eq_zero_right h1
      exact hnot (this ▸ neg_mem w.2)

/-- **Adjoining an algebraic constant preserves transcendence**: if `t` is transcendental over `k`
and `κ² = d ∈ ℚ`, then `t` is transcendental over `k⟮κ⟯`. -/
theorem transc_adjoin_kappa (k : IntermediateField ℚ E) (κ t : E) (d : ℚ)
    (hκ : κ ^ 2 = (d : E)) (htr : Transcendental k t) : Transcendental k⟮κ⟯ t := by
  intro halg
  set dk : k := algebraMap ℚ k d
  have hdk : (dk : E) = (d : E) := eq_ratCast (algebraMap ℚ E) d
  have hκ_int : IsIntegral k κ := ⟨X ^ 2 - C dk, monic_X_pow_sub_C _ two_ne_zero, by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change κ ^ 2 - (dk : E) = 0
    rw [hκ, hdk, sub_self]⟩
  let K₁ := k⟮κ⟯
  let K₂ := K₁⟮t⟯
  have hfd₁ : FiniteDimensional k K₁ := adjoin.finiteDimensional hκ_int
  have ht_int : IsIntegral K₁ t := halg.isIntegral
  have hfd₂ : FiniteDimensional K₁ K₂ := adjoin.finiteDimensional ht_int
  let alg : Algebra k K₂ := ((algebraMap K₁ K₂).comp (algebraMap k K₁)).toAlgebra
  letI : Algebra k K₂ := alg
  have hst : IsScalarTower k K₁ K₂ :=
    @IsScalarTower.of_algebraMap_eq k K₁ K₂ _ _ _ _ _ alg fun _ ↦ rfl
  have hfin : @Module.Finite k K₂ _ _ alg.toModule :=
    @Module.Finite.trans k K₁ K₂ _ _ _ _ alg.toModule _ hst hfd₁ hfd₂
  let t₂ : K₂ := AdjoinSimple.gen K₁ t
  have ht₂_int : IsIntegral k t₂ := @IsIntegral.of_finite k K₂ _ _ alg hfin t₂
  set Q : k[X] := minpoly k t₂
  have hQ0 : Q ≠ 0 := (minpoly.monic ht₂_int).ne_zero
  have hQt : aeval t Q = 0 := by
    have h1 : aeval t₂ Q = 0 := minpoly.aeval k t₂
    have h2 := congrArg (K₂.val : K₂ →+* E) h1
    rw [map_zero] at h2
    have heq : (K₂.val : K₂ →+* E) (aeval t₂ Q) = aeval t Q := by
      rw [aeval_def, hom_eval₂, aeval_def]
      congr 1
    rwa [heq] at h2
  exact htr ⟨Q, hQ0, hQt⟩

/-- Minimal polynomial and degree `[C⟮t⟯⟮y⟯ : C⟮t⟯] = n` for `yⁿ = a(t)` (`a ∈ ℚ[X]` squarefree,
non-constant) over any `ℚ`-field `C` inside `E` with `Transcendental C t`. -/
lemma finrank_rad_over {C : Type} [Field C] [CharZero C] [Algebra ℚ C] [Algebra C E]
    [IsScalarTower ℚ C E] (t y : E) (htr : Transcendental C t) (n : ℕ) (hn : 0 < n)
    (a : CPoly ℚ) (hsq : squarefreeCheck a = true) (hlen : 1 < (trim a).length)
    (hy : y ^ n = P t a) :
    IsIntegral C⟮t⟯ y ∧
      (minpoly C⟮t⟯ y).Monic ∧
      Irreducible (minpoly C⟮t⟯ y) ∧
      (minpoly C⟮t⟯ y).natDegree = n ∧
      Module.finrank C⟮t⟯ C⟮t⟯⟮y⟯ = n := by
  set p : C[X] := (toPoly a).map (algebraMap ℚ C)
  have hsq_q : Squarefree (toPoly a) := squarefreeCheck_sound hsq
  have hsq_p : Squarefree p :=
    ((PerfectField.separable_iff_squarefree.mpr hsq_q).map).squarefree
  have htr' : trim a ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg_q : 0 < (toPoly a).natDegree := by
    have hL := length_trim htr'; omega
  have hdeg_p : 0 < p.natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ C).injective]; exact hdeg_q
  have hy_p : y ^ n = aeval t p := by
    rw [hy]; exact (Polynomial.aeval_map_algebraMap C t (toPoly a)).symm
  letI := algebraAdjoinSimple (F := C) t
  have hmin := minpoly_superelliptic t y htr n hn p hsq_p hdeg_p hy_p
  have haF : P t a ∈ C⟮t⟯ := by
    change aeval t (toPoly a) ∈ C⟮t⟯
    rw [← Polynomial.aeval_map_algebraMap C t (toPoly a)]
    have : aeval t p = ((algebraMap C[X] C⟮t⟯ p : C⟮t⟯) : E) := (algebraMap_adjoinSimple t p).symm
    rw [this]; exact SetLike.coe_mem _
  have hint : IsIntegral C⟮t⟯ y := ⟨X ^ n - Polynomial.C ⟨P t a, haF⟩,
    monic_X_pow_sub_C _ hn.ne', by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      change y ^ n - P t a = 0
      rw [hy, sub_self]⟩
  have hdeg_m : (minpoly C⟮t⟯ y).natDegree = n := by
    rw [hmin, natDegree_X_pow_sub_C]
  refine ⟨hint, minpoly.monic hint, minpoly.irreducible hint, hdeg_m, ?_⟩
  rw [adjoin.finrank hint, hdeg_m]

set_option maxHeartbeats 3200000 in
/-- **Master linear-disjointness theorem over transcendental & radical towers**:
for any `ℚ`-subfield `k ⊆ E` with `κ = √d ∉ k` (`d ∈ ℚ` non-square), any `t` transcendental over
`k`, any `n ≥ 1` (including all higher even roots `n = 2 m`), and any squarefree non-constant
`a ∈ ℚ[X]` with `yⁿ = a(t)`, `κ ∉ ℚ(k, t, y)`. -/
theorem kappa_notin_rad_over (k : IntermediateField ℚ E) (κ t y : E) (d : ℚ)
    (n : ℕ) (hn : 0 < n) (a : CPoly ℚ)
    (hκ : κ ^ 2 = (d : E)) (hd : ∀ q : ℚ, q * q ≠ d) (hnot_k : κ ∉ k)
    (htr : Transcendental k t)
    (hsq : squarefreeCheck a = true) (hlen : 1 < (trim a).length)
    (hy : y ^ n = P t a) :
    κ ∉ IntermediateField.adjoin ℚ ((k : Set E) ∪ {t, y}) := by
  intro hmem
  -- 1. Over `F := k⟮t⟯`, `[F⟮y⟯ : F] = n` and `[F⟮κ⟯ : F] = 2`.
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  obtain ⟨hint_y, -, -, -, hfin_y⟩ :=
    finrank_rad_over (C := k) t y htr n hn a hsq hlen hy
  have hnot_F : κ ∉ k⟮t⟯ := nsq_transc k κ t d hκ hd hnot_k htr
  set dF : k⟮t⟯ := algebraMap ℚ k⟮t⟯ d
  have hdF : (dF : E) = (d : E) := eq_ratCast (algebraMap ℚ E) d
  have hirr_κ : Irreducible (X ^ 2 - C dF : (k⟮t⟯)[X]) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb ↦ ?_
    have hbE : (b : E) ^ 2 = κ ^ 2 := by
      have h1 := congrArg (fun z : k⟮t⟯ ↦ (z : E)) hb
      change (b : E) ^ 2 = (dF : E) at h1
      rw [h1, hdF, hκ]
    have hfac : ((b : E) - κ) * ((b : E) + κ) = 0 := by linear_combination hbE
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact hnot_F ((sub_eq_zero.mp h1).symm ▸ b.2)
    · exact hnot_F ((eq_neg_of_add_eq_zero_right h1) ▸ neg_mem b.2)
  have hroot_κ : aeval κ (X ^ 2 - C dF : (k⟮t⟯)[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    change κ ^ 2 - (dF : E) = 0
    rw [hκ, hdF, sub_self]
  have hmon_κ : (X ^ 2 - C dF : (k⟮t⟯)[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hint_κ : IsIntegral k⟮t⟯ κ := ⟨_, hmon_κ, hroot_κ⟩
  have hmin_κ : minpoly k⟮t⟯ κ = X ^ 2 - C dF :=
    (minpoly.eq_of_irreducible_of_monic hirr_κ hroot_κ hmon_κ).symm
  have hfin_κ : Module.finrank k⟮t⟯ k⟮t⟯⟮κ⟯ = 2 := by
    rw [adjoin.finrank hint_κ, hmin_κ, natDegree_X_pow_sub_C]
  -- 2. Over `k⟮κ⟯⟮t⟯`, `minpoly` of `y` has degree `n`; transport along `k⟮κ⟯⟮t⟯ ≃+* k⟮t⟯⟮κ⟯`.
  let Kκ := k⟮κ⟯
  haveI : IsScalarTower ℚ Kκ E := IsScalarTower.of_algebraMap_eq fun q ↦ by
    simp [eq_ratCast]
  haveI : CharZero Kκ := charZero_of_injective_algebraMap (algebraMap ℚ Kκ).injective
  have htr_κ : Transcendental Kκ t := transc_adjoin_kappa k κ t d hκ htr
  obtain ⟨-, hmon₁, hirr₁, hdeg₁, -⟩ :=
    finrank_rad_over (C := Kκ) t y htr_κ n hn a hsq hlen hy
  -- Carrier equality between `k⟮κ⟯⟮t⟯` and `k⟮t⟯⟮κ⟯` in `E`
  have h_fwd : ∀ z : k⟮κ⟯⟮t⟯, (z : E) ∈ k⟮t⟯⟮κ⟯ := by
    intro z
    have hz : (z : E) ∈ Subfield.closure (Set.range (algebraMap k⟮κ⟯ E) ∪ {t}) := by
      have h1 : (k⟮κ⟯⟮t⟯).toSubfield = Subfield.closure (Set.range (algebraMap k⟮κ⟯ E) ∪ {t}) :=
        rfl
      exact h1 ▸ z.2
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨u, rfl⟩ | hw)
    · have hu : (u : E) ∈ Subfield.closure (Set.range (algebraMap k E) ∪ {κ}) := u.2
      refine Subfield.closure_le.mpr ?_ hu
      rintro v (⟨c, rfl⟩ | hv)
      · exact (k⟮t⟯⟮κ⟯).algebraMap_mem ((k⟮t⟯).algebraMap_mem c)
      · rw [Set.mem_singleton_iff.mp hv]
        exact mem_adjoin_simple_self k⟮t⟯ κ
    · rw [Set.mem_singleton_iff.mp hw]
      exact (k⟮t⟯⟮κ⟯).algebraMap_mem (mem_adjoin_simple_self k t)
  have h_rev : ∀ z : k⟮t⟯⟮κ⟯, (z : E) ∈ k⟮κ⟯⟮t⟯ := by
    intro z
    have hz : (z : E) ∈ Subfield.closure (Set.range (algebraMap k⟮t⟯ E) ∪ {κ}) := z.2
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨u, rfl⟩ | hw)
    · have hu : (u : E) ∈ Subfield.closure (Set.range (algebraMap k E) ∪ {t}) := u.2
      refine Subfield.closure_le.mpr ?_ hu
      rintro v (⟨c, rfl⟩ | hv)
      · exact (k⟮κ⟯⟮t⟯).algebraMap_mem ((k⟮κ⟯).algebraMap_mem c)
      · rw [Set.mem_singleton_iff.mp hv]
        exact mem_adjoin_simple_self k⟮κ⟯ t
    · rw [Set.mem_singleton_iff.mp hw]
      exact (k⟮κ⟯⟮t⟯).algebraMap_mem (mem_adjoin_simple_self k κ)
  let φ : k⟮κ⟯⟮t⟯ ≃+* k⟮t⟯⟮κ⟯ :=
    { toFun := fun z ↦ ⟨z.1, h_fwd z⟩
      invFun := fun z ↦ ⟨z.1, h_rev z⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  set Q₁ := minpoly k⟮κ⟯⟮t⟯ y
  set Q₂ : (k⟮t⟯⟮κ⟯)[X] := Q₁.map (φ : k⟮κ⟯⟮t⟯ →+* k⟮t⟯⟮κ⟯)
  have hmon₂ : Q₂.Monic := hmon₁.map _
  have hdeg₂ : Q₂.natDegree = n := (hmon₁.natDegree_map _).trans hdeg₁
  have hirr₂ : Irreducible Q₂ := (Polynomial.mapEquiv φ).irreducible_iff.mpr hirr₁
  have haev₂ : aeval y Q₂ = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap (k⟮t⟯⟮κ⟯) E).comp (φ : k⟮κ⟯⟮t⟯ →+* k⟮t⟯⟮κ⟯) =
        algebraMap (k⟮κ⟯⟮t⟯) E := by ext z; rfl
    rw [hcomp, ← aeval_def]
    exact minpoly.aeval k⟮κ⟯⟮t⟯ y
  have hint₂ : IsIntegral k⟮t⟯⟮κ⟯ y := ⟨Q₂, hmon₂, haev₂⟩
  have hmin₂ : minpoly k⟮t⟯⟮κ⟯ y = Q₂ :=
    (minpoly.eq_of_irreducible_of_monic hirr₂ haev₂ hmon₂).symm
  have hfin₂ : Module.finrank k⟮t⟯⟮κ⟯ k⟮t⟯⟮κ⟯⟮y⟯ = n := by
    rw [adjoin.finrank hint₂, hmin₂, hdeg₂]
  -- 3. `κ ∈ adjoin ℚ (k ∪ {t, y})` implies `κ ∈ k⟮t⟯⟮y⟯`, contradicting `2 n = n`.
  have hκ_in : κ ∈ k⟮t⟯⟮y⟯ := by
    have hle : IntermediateField.adjoin ℚ ((k : Set E) ∪ {t, y}) ≤
        (k⟮t⟯⟮y⟯).restrictScalars ℚ := by
      rw [adjoin_le_iff]
      rintro w (hw | rfl | hw)
      · exact (k⟮t⟯⟮y⟯).algebraMap_mem ((k⟮t⟯).algebraMap_mem ⟨w, hw⟩)
      · exact (k⟮t⟯⟮y⟯).algebraMap_mem (mem_adjoin_simple_self k t)
      · rw [Set.mem_singleton_iff.mp hw]
        exact mem_adjoin_simple_self k⟮t⟯ y
    exact hle hmem
  -- Compare `M := (k⟮t⟯⟮κ⟯⟮y⟯).restrictScalars k⟮t⟯` and `k⟮t⟯⟮y⟯` over `F := k⟮t⟯`
  let F := k⟮t⟯
  let L₁ := F⟮κ⟯
  let L₁₂ := L₁⟮y⟯
  set M : IntermediateField F E := L₁₂.restrictScalars F
  have hM_eq : M = F⟮y⟯ := by
    apply le_antisymm
    · intro z hz
      have hz' : z ∈ Subfield.closure (Set.range (algebraMap L₁ E) ∪ {y}) := hz
      refine Subfield.closure_le.mpr ?_ hz'
      rintro w (⟨u, rfl⟩ | hw)
      · have hu : (u : E) ∈ Subfield.closure (Set.range (algebraMap F E) ∪ {κ}) := u.2
        refine Subfield.closure_le.mpr ?_ hu
        rintro v (⟨c, rfl⟩ | hv)
        · exact (F⟮y⟯).algebraMap_mem c
        · rw [Set.mem_singleton_iff.mp hv]; exact hκ_in
      · rw [Set.mem_singleton_iff.mp hw]
        exact mem_adjoin_simple_self F y
    · rw [adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact mem_adjoin_simple_self L₁ y
  letI : Algebra F L₁₂ := ((algebraMap L₁ L₁₂).comp (algebraMap F L₁)).toAlgebra
  haveI : IsScalarTower F L₁ L₁₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eL : M ≃ₗ[F] L₁₂ :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩
      invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmul : Module.finrank F M = 2 * n := by
    rw [LinearEquiv.finrank_eq eL, ← Module.finrank_mul_finrank F L₁ L₁₂, hfin_κ, hfin₂]
  rw [hM_eq, hfin_y] at hmul
  omega

/-- Special case `k = ⊥` (`= ℚ`), `t = x`: **`κ = √d ∉ ℚ(x, y)` for EVERY `n ≥ 1`** (including all
higher even roots `y^{2m} = a(x)`, `n = 4, 6, 8, …`). -/
theorem kappa_notin_any_rad [Differential E] (x y κ : E) (hx : x′ = 1) (d : ℚ)
    (n : ℕ) (hn : 0 < n) (a : CPoly ℚ)
    (hy : y ^ n = P x a) (hκ : κ ^ 2 = (d : E)) (hd : ∀ q : ℚ, q * q ≠ d)
    (hsq : squarefreeCheck a = true) (hlen : 1 < (trim a).length) :
    κ ∉ Rad2 ℚ x y := by
  have hnot_bot : κ ∉ (⊥ : IntermediateField ℚ E) := by
    rintro ⟨q, hq⟩
    have hqE : (q : E) = κ := hq
    apply hd q
    have : ((q * q : ℚ) : E) = (d : E) := by push_cast; rw [hqE, ← sq, hκ]
    exact_mod_cast this
  have htr_bot : Transcendental (⊥ : IntermediateField ℚ E) x := by
    have htrQ : Transcendental ℚ x :=
      transcendental_of_deriv_ne_zero hCQ (by rw [hx]; exact one_ne_zero)
    intro halg
    obtain ⟨Q, hQ0, hQx⟩ := halg
    let ψ : (⊥ : IntermediateField ℚ E) ≃+* ℚ :=
      (IntermediateField.botEquiv ℚ E).toRingEquiv
    set Q' : ℚ[X] := Q.map (ψ : (⊥ : IntermediateField ℚ E) →+* ℚ)
    have hQ'0 : Q' ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr hQ0
    refine htrQ ⟨Q', hQ'0, ?_⟩
    rw [aeval_def, eval₂_map]
    have hcomp' : ∀ u : (⊥ : IntermediateField ℚ E),
        algebraMap ℚ E (ψ u) = (u : E) := fun u ↦
      congrArg (fun v : (⊥ : IntermediateField ℚ E) ↦ (v : E))
        ((IntermediateField.botEquiv ℚ E).symm_apply_apply u)
    have hfun : (algebraMap ℚ E).comp (ψ : (⊥ : IntermediateField ℚ E) →+* ℚ) =
        algebraMap (⊥ : IntermediateField ℚ E) E := by ext u; exact hcomp' u
    rw [hfun, ← aeval_def]
    exact hQx
  have hmain := kappa_notin_rad_over (⊥ : IntermediateField ℚ E) κ x y d n hn a hκ hd hnot_bot
    htr_bot hsq hlen hy
  intro hmem
  apply hmain
  refine (adjoin_le_iff.mpr ?_) hmem
  rintro w (hw | hw)
  · rw [Set.mem_singleton_iff.mp hw]
    exact subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
  · rw [Set.mem_singleton_iff.mp hw]
    exact subset_adjoin ℚ _ (Or.inr (Or.inr rfl))

end Disjoint

/-! ### Transcendence and derivation-closure of `ℚ(x, t)` and `ℚ(x, t, ⁿ√a(t))` -/

section TowerBase

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- Extract transcendence `Transcendental (adjoin ℚ {x}) t` from `inj₂` over `RatFunc ℚ`. -/
lemma transc_of_inj₂ (x t : E) (hx : x′ = 1)
    (inj₁ : ∀ P : ℚ[X], eval₂ (algebraMap ℚ E) x P = 0 → P = 0)
    (inj₂ : ∀ P : (RatFunc ℚ)[X],
      eval₂ (Differential.liftT (algebraMap ℚ E) x inj₁) t P = 0 → P = 0) :
    Transcendental (adjoin ℚ ({x} : Set E)) t := by
  intro halg
  obtain ⟨Q, hQ0, hQt⟩ := halg
  have htr_x : Transcendental ℚ x :=
    transcendental_of_deriv_ne_zero hCQ (by rw [hx]; exact one_ne_zero)
  let e0 : RatFunc ℚ ≃+* ℚ⟮x⟯ := (RatFunc.algEquivOfTranscendental x htr_x).toRingEquiv
  let eqv : ℚ⟮x⟯ ≃+* RatFunc ℚ := e0.symm
  set P : (RatFunc ℚ)[X] := Q.map (eqv : ℚ⟮x⟯ →+* RatFunc ℚ)
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff eqv.injective).mpr hQ0
  apply hP0
  apply inj₂
  rw [eval₂_map]
  have hhom : (Differential.liftT (algebraMap ℚ E) x inj₁).comp
      (eqv : ℚ⟮x⟯ →+* RatFunc ℚ) =
      algebraMap ℚ⟮x⟯ E := by
    have hval_gen : ∀ r : ℚ[X],
        ((aeval (AdjoinSimple.gen ℚ x) r : ℚ⟮x⟯) : E) = eval₂ (algebraMap ℚ E) x r := by
      intro r
      rw [← aeval_def]
      exact aeval_algHom_apply (ℚ⟮x⟯).val (AdjoinSimple.gen ℚ x) r
    have hboth : ∀ u : RatFunc ℚ,
        Differential.liftT (algebraMap ℚ E) x inj₁ u = ((e0 u : ℚ⟮x⟯) : E) := by
      intro u
      induction u using RatFunc.induction_on' with
      | _pq p q hq =>
        have h1 : algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q =
            RatFunc.mk p q := (RatFunc.mk_eq_div p q).symm
        rw [← h1, map_div₀, Differential.liftT_algebraMap, Differential.liftT_algebraMap, map_div₀]
        dsimp only [e0]
        change eval₂ (algebraMap ℚ E) x p / eval₂ (algebraMap ℚ E) x q =
          ((RatFunc.algEquivOfTranscendental x htr_x (algebraMap ℚ[X] (RatFunc ℚ) p) : ℚ⟮x⟯) : E) /
            ((RatFunc.algEquivOfTranscendental x htr_x (algebraMap ℚ[X] (RatFunc ℚ) q) : ℚ⟮x⟯) : E)
        rw [RatFunc.algEquivOfTranscendental_algebraMap,
          RatFunc.algEquivOfTranscendental_algebraMap, hval_gen, hval_gen]
    ext z
    change Differential.liftT (algebraMap ℚ E) x inj₁ (eqv z) = (z : E)
    rw [hboth (eqv z), e0.apply_symm_apply z]
  rw [hhom, ← aeval_def]
  exact hQt

/-- Certified primitive `t` (`t′ = P x En / P x Ed`): transcendental over `ℚ(x)` and `t′ ∈ ℚ(x)`. -/
lemma transc_prim_Q (x t : E) (hx : x′ = 1) (En Ed : CPoly ℚ) (Iη : CPoly.RationalIntegral ℚ)
    (hrc : CPoly.rationalCheck En Ed Iη = true) (hr0 : CPoly.isZero Iη.r = false)
    (ht : t′ = P x En / P x Ed) :
    Transcendental (adjoin ℚ ({x} : Set E)) t ∧
      t′ ∈ adjoin ℚ ({x, t} : Set E) := by
  have hιc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact Differential.deriv_ratCast_L r
  have ht' : t′ = eval₂ (algebraMap ℚ E) x (toPoly En) / eval₂ (algebraMap ℚ E) x (toPoly Ed) :=
    ht
  -- Restrict to `L₀ = ℚ(x, t)` so `gen` holds trivially for `integratePrim_decides_field`
  set L₀ : IntermediateField ℚ E := adjoin ℚ ({x, t} : Set E)
  have hxL : x ∈ L₀ := subset_adjoin ℚ _ (Or.inl rfl)
  have htL : t ∈ L₀ := subset_adjoin ℚ _ (Or.inr rfl)
  have ht'L : t′ ∈ L₀ := by
    rw [ht]
    exact div_mem (P_mem L₀ x hxL En) (P_mem L₀ x hxL Ed)
  have hL₀c : DerivClosed L₀ := by
    have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ({x, t} : Set E) (by
      rintro w (rfl | hw)
      · rw [hx]; exact one_mem _
      · rw [Set.mem_singleton_iff.mp hw]
        exact (le_sup_right : L₀ ≤ ⊥ ⊔ L₀) ht'L)
    rwa [bot_sup_eq] at h
  letI : Differential L₀ := differentialOfDerivClosed hL₀c
  haveI : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ L₀).injective
  set x₀ : L₀ := ⟨x, hxL⟩
  set t₀ : L₀ := ⟨t, htL⟩
  have hx₀ : x₀′ = 1 := Subtype.ext hx
  have ht₀ : t₀′ = eval₂ (algebraMap ℚ L₀) x₀ (toPoly En) /
      eval₂ (algebraMap ℚ L₀) x₀ (toPoly Ed) := by
    apply Subtype.ext
    change t′ = (L₀.val : L₀ →+* E)
      (eval₂ (algebraMap ℚ L₀) x₀ (toPoly En) / eval₂ (algebraMap ℚ L₀) x₀ (toPoly Ed))
    rw [map_div₀, hom_eval₂, hom_eval₂]
    exact ht'
  have hgen₀ : ∀ z : L₀, z ∈ Subfield.closure (({x₀, t₀} : Set L₀) ∪ {c : L₀ | c′ = 0}) := by
    intro z
    have hz : (z : E) ∈ Subfield.closure (Set.range (algebraMap ℚ E) ∪ {x, t}) := z.2
    set S : Subfield L₀ := Subfield.closure (({x₀, t₀} : Set L₀) ∪ {c : L₀ | c′ = 0})
    have hle : Subfield.closure (Set.range (algebraMap ℚ E) ∪ {x, t}) ≤
        S.map L₀.val.toRingHom := by
      rw [Subfield.closure_le]
      rintro w (⟨q, rfl⟩ | rfl | hw)
      · exact Subfield.mem_map.mpr ⟨algebraMap ℚ L₀ q,
          Subfield.subset_closure (Or.inr (by
            apply Subtype.ext
            change (algebraMap ℚ E q)′ = 0
            rw [eq_ratCast]; exact Differential.deriv_ratCast_L q)), rfl⟩
      · exact Subfield.mem_map.mpr ⟨x₀, Subfield.subset_closure (Or.inl (Or.inl rfl)), rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact Subfield.mem_map.mpr ⟨t₀, Subfield.subset_closure (Or.inl (Or.inr rfl)), rfl⟩
    obtain ⟨u, hu, huz⟩ := Subfield.mem_map.mp (hle hz)
    have : u = z := Subtype.ext huz
    rwa [← this]
  obtain ⟨T, e1, e2, e3, -⟩ :=
    Tower.integratePrim_decides_field (R := ℚ) (L := L₀) (fun _ ↦ rfl) En Ed Iη hrc hr0
      (algebraMap ℚ L₀) x₀ t₀
      (fun r ↦ Subtype.ext (by change (algebraMap ℚ E r)′ = 0; rw [eq_ratCast]; exact Differential.deriv_ratCast_L r))
      hx₀ ht₀ hgen₀
  have hinj₁E : ∀ P : ℚ[X], eval₂ (algebraMap ℚ E) x P = 0 → P = 0 := fun P hP ↦ by
    apply T.inj₁ P
    apply Subtype.ext
    change (L₀.val : L₀ →+* E) (eval₂ T.ι T.x P) = 0
    rw [e1, e2, hom_eval₂]
    exact hP
  have hinj₂E : ∀ P : (RatFunc ℚ)[X],
      eval₂ (Differential.liftT (algebraMap ℚ E) x hinj₁E) t P = 0 → P = 0 := fun P hP ↦ by
    apply T.inj₂ P
    apply Subtype.ext
    change (L₀.val : L₀ →+* E) (eval₂ (Differential.liftT T.ι T.x T.inj₁) T.t₁ P) = 0
    rw [hom_eval₂]
    have hcomp : (L₀.val : L₀ →+* E).comp (Differential.liftT T.ι T.x T.inj₁) =
        Differential.liftT (algebraMap ℚ E) x hinj₁E := by
      ext u
      induction u using RatFunc.induction_on' with
      | _pq p q hq =>
        have h1 : algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q =
            RatFunc.mk p q := (RatFunc.mk_eq_div p q).symm
        rw [← h1, RingHom.comp_apply, map_div₀, map_div₀, map_div₀,
          Differential.liftT_algebraMap, Differential.liftT_algebraMap,
          Differential.liftT_algebraMap, Differential.liftT_algebraMap,
          hom_eval₂, hom_eval₂, e1, e2]
        rfl
    rw [hcomp, e3]
    exact hP
  exact ⟨transc_of_inj₂ x t hx hinj₁E hinj₂E, ht'L⟩

/-- Certified polynomial exponential `t = exp(P x p)` (`p′ ≠ 0`): transcendental over `ℚ(x)` and
`t′ ∈ ℚ(x, t)`. -/
lemma transc_exp_Q (x t : E) (hx : x′ = 1) (p : CPoly ℚ)
    (hp : trim (CPoly.deriv p) ≠ [])
    (ht : t′ = eval₂ (algebraMap ℚ E) x (derivative (toPoly p)) * t) (ht0 : t ≠ 0) :
    Transcendental (adjoin ℚ ({x} : Set E)) t ∧
      t′ ∈ adjoin ℚ ({x, t} : Set E) := by
  set L₀ : IntermediateField ℚ E := adjoin ℚ ({x, t} : Set E)
  have hxL : x ∈ L₀ := subset_adjoin ℚ _ (Or.inl rfl)
  have htL : t ∈ L₀ := subset_adjoin ℚ _ (Or.inr rfl)
  have ht'L : t′ ∈ L₀ := by
    rw [ht, ← toPoly_deriv]
    exact mul_mem (P_mem L₀ x hxL (CPoly.deriv p)) htL
  have hL₀c : DerivClosed L₀ := by
    have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ({x, t} : Set E) (by
      rintro w (rfl | hw)
      · rw [hx]; exact one_mem _
      · rw [Set.mem_singleton_iff.mp hw]
        exact (le_sup_right : L₀ ≤ ⊥ ⊔ L₀) ht'L)
    rwa [bot_sup_eq] at h
  letI : Differential L₀ := differentialOfDerivClosed hL₀c
  haveI : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ L₀).injective
  set x₀ : L₀ := ⟨x, hxL⟩
  set t₀ : L₀ := ⟨t, htL⟩
  have hx₀ : x₀′ = 1 := Subtype.ext hx
  have ht₀0 : t₀ ≠ 0 := fun h0 ↦ ht0 (congrArg Subtype.val h0)
  have ht₀ : t₀′ = eval₂ (algebraMap ℚ L₀) x₀ (derivative (toPoly p)) * t₀ := by
    apply Subtype.ext
    change t′ = (L₀.val : L₀ →+* E) (eval₂ (algebraMap ℚ L₀) x₀ (derivative (toPoly p))) * t
    rw [hom_eval₂]; exact ht
  have hgen₀ : ∀ z : L₀, z ∈ Subfield.closure (({x₀, t₀} : Set L₀) ∪ {c : L₀ | c′ = 0}) := by
    intro z
    have hz : (z : E) ∈ Subfield.closure (Set.range (algebraMap ℚ E) ∪ {x, t}) := z.2
    set S : Subfield L₀ := Subfield.closure (({x₀, t₀} : Set L₀) ∪ {c : L₀ | c′ = 0})
    have hle : Subfield.closure (Set.range (algebraMap ℚ E) ∪ {x, t}) ≤
        S.map L₀.val.toRingHom := by
      rw [Subfield.closure_le]
      rintro w (⟨q, rfl⟩ | rfl | hw)
      · exact Subfield.mem_map.mpr ⟨algebraMap ℚ L₀ q,
          Subfield.subset_closure (Or.inr (by
            apply Subtype.ext
            change (algebraMap ℚ E q)′ = 0
            rw [eq_ratCast]; exact Differential.deriv_ratCast_L q)), rfl⟩
      · exact Subfield.mem_map.mpr ⟨x₀, Subfield.subset_closure (Or.inl (Or.inl rfl)), rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact Subfield.mem_map.mpr ⟨t₀, Subfield.subset_closure (Or.inl (Or.inr rfl)), rfl⟩
    obtain ⟨u, hu, huz⟩ := Subfield.mem_map.mp (hle hz)
    have : u = z := Subtype.ext huz
    rwa [← this]
  obtain ⟨T, e1, e2, e3, -⟩ :=
    Tower.integrateExp_decides_field (R := ℚ) (L := L₀) (fun _ ↦ rfl) p hp
      (algebraMap ℚ L₀) x₀ t₀
      (fun r ↦ Subtype.ext (by change (algebraMap ℚ E r)′ = 0; rw [eq_ratCast]; exact Differential.deriv_ratCast_L r))
      hx₀ ht₀ ht₀0 hgen₀
  have hinj₁E : ∀ P : ℚ[X], eval₂ (algebraMap ℚ E) x P = 0 → P = 0 := fun P hP ↦ by
    apply T.inj₁ P
    apply Subtype.ext
    change (L₀.val : L₀ →+* E) (eval₂ T.ι T.x P) = 0
    rw [e1, e2, hom_eval₂]; exact hP
  have hinj₂E : ∀ P : (RatFunc ℚ)[X],
      eval₂ (Differential.liftT (algebraMap ℚ E) x hinj₁E) t P = 0 → P = 0 := fun P hP ↦ by
    apply T.inj₂ P
    apply Subtype.ext
    change (L₀.val : L₀ →+* E) (eval₂ (Differential.liftT T.ι T.x T.inj₁) T.t₁ P) = 0
    rw [hom_eval₂]
    have hcomp : (L₀.val : L₀ →+* E).comp (Differential.liftT T.ι T.x T.inj₁) =
        Differential.liftT (algebraMap ℚ E) x hinj₁E := by
      ext u
      induction u using RatFunc.induction_on' with
      | _pq p' q' hq =>
        have h1 : algebraMap ℚ[X] (RatFunc ℚ) p' / algebraMap ℚ[X] (RatFunc ℚ) q' =
            RatFunc.mk p' q' := (RatFunc.mk_eq_div p' q').symm
        rw [← h1, RingHom.comp_apply, map_div₀, map_div₀, map_div₀,
          Differential.liftT_algebraMap, Differential.liftT_algebraMap,
          Differential.liftT_algebraMap, Differential.liftT_algebraMap,
          hom_eval₂, hom_eval₂, e1, e2]
        rfl
    rw [hcomp, e3]; exact hP
  exact ⟨transc_of_inj₂ x t hx hinj₁E hinj₂E, ht'L⟩

/-- Chain rule `(P t a)′ = a′(t) · t′` for a rational polynomial `a` in any element `t : E`. -/
lemma deriv_P_any (t : E) (a : CPoly ℚ) :
    (P t a)′ = aeval t (derivative (toPoly a)) * t′ := by
  unfold P
  induction (toPoly a) using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add, add_mul]
  | monomial m q =>
    rw [aeval_monomial, Derivation.leibniz, eq_ratCast, Differential.deriv_ratCast_L,
      derivative_monomial, aeval_monomial]
    cases m with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, eq_ratCast,
        Rat.cast_mul, Rat.cast_natCast]
      ring

/-- `ℚ(x, t, y)` is derivation-closed when `x′ = 1`, `t′ ∈ ℚ(x, t)`, `yⁿ = P t a`, `y ≠ 0`. -/
lemma derivClosed_tower_rad (x t y : E) (hx : x′ = 1)
    (ht' : t′ ∈ adjoin ℚ ({x, t} : Set E)) (n : ℕ) (hn : 0 < n) (a : CPoly ℚ)
    (hy : y ^ n = P t a) (hy0 : y ≠ 0) :
    DerivClosed (adjoin ℚ ({x, t, y} : Set E)) := by
  set N : IntermediateField ℚ E := adjoin ℚ ({x, t, y} : Set E)
  have hxN : x ∈ N := subset_adjoin ℚ _ (Or.inl rfl)
  have htN : t ∈ N := subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
  have hyN : y ∈ N := subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have ht'N : t′ ∈ N := by
    refine (adjoin_le_iff.mpr ?_) ht'
    rintro w (rfl | hw)
    · exact hxN
    · rw [Set.mem_singleton_iff.mp hw]; exact htN
  have hy'N : y′ ∈ N := by
    have h1 : (y ^ n)′ = (P t a)′ := by rw [hy]
    rw [Derivation.leibniz_pow, deriv_P_any] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have hyn : (n : E) * y ^ (n - 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hy0)
    have h2 : y′ = (aeval t (derivative (toPoly a)) * t′) / ((n : E) * y ^ (n - 1)) := by
      rw [eq_div_iff hyn]; linear_combination h1
    rw [h2]
    have h3 : aeval t (derivative (toPoly a)) ∈ N :=
      Algebra.adjoin_le (S := N.toSubalgebra)
        (Set.singleton_subset_iff.mpr htN) (Polynomial.aeval_mem_adjoin_singleton ℚ t)
    have h4 : (n : E) ∈ N := by simp
    exact div_mem (mul_mem h3 ht'N) (mul_mem h4 (pow_mem hyN _))
  have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ({x, t, y} : Set E) (by
    rintro w (rfl | rfl | hw)
    · rw [hx]; exact one_mem _
    · exact (le_sup_right : N ≤ ⊥ ⊔ N) ht'N
    · rw [Set.mem_singleton_iff.mp hw]; exact (le_sup_right : N ≤ ⊥ ⊔ N) hy'N)
  rwa [bot_sup_eq] at h

end TowerBase

end Uni.CTS

namespace Uni

open UE Curves.MT.Front Biquad CPoly

attribute [local instance] CS.instDiffQ CS.instDiffAlgQ

/-! ### Decider 1: Constant split beside higher even (and general index `n ≥ 2`) roots `yⁿ = a(x)` -/

/-- Find a non-constant polynomial radical `root n A` (`n ≥ 2`) and a square-root constant
`root 2 C` (`polyOf C = [d]`). -/
def csAnyRadFind (e : UE) : Option (ℕ × UE × CPoly ℚ × UE × ℚ) := do
  let nA ← e.nodes.findSome? fun t ↦ match t with
    | .root n A => if 2 ≤ n && (polyOf A).isSome && !(akcC A) then some (n, A) else none
    | _ => none
  let Cd ← e.nodes.findSome? fun t ↦ match t with
    | .root 2 C => if akcC C then
        match polyOf C with
        | some [d] => some (C, d)
        | _ => none
      else none
    | _ => none
  let a ← polyOf nA.2
  pure (nA.1, nA.2, a, Cd.1, Cd.2)

def csEvenOK (e : UE) (n : ℕ) (A : UE) (a : CPoly ℚ) (C : UE) (d : ℚ) : Bool :=
  decide (2 ≤ n) && polyOf A == some a && polyOf C == some [d] &&
    decide (UE.root n A ∈ e.nodes) && decide (UE.root 2 C ∈ e.nodes) &&
    e.nodes.all (fun t ↦ t == UE.root n A || t == UE.root 2 C) &&
    nsqQ d && squarefreeCheck a && decide (1 < (trim a).length) && isZero a == false

/-- **A quadratic constant `√d` beside any higher even (or general `n ≥ 2`) root `yⁿ = a(x)`**,
split via `CTS.kappa_notin_any_rad` and `CS2.split_gen`, parts decided by `D`. -/
def csEvenDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  (csAnyRadFind e).bind fun ⟨n, A, a, C, d⟩ ↦
    if cs2Gate e && csEvenOK e n A a C d then
      (kspl (.root 2 C) d e).bind fun r ↦
        csComb (D (padY n A r.1)) fun _ ↦ D (padY n A r.2)
    else none

set_option maxHeartbeats 1600000 in
theorem csEvenDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (csEvenDecide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold csEvenDecide at h
  obtain ⟨⟨n, A, a, C, d⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hok
  rw [Bool.and_eq_true] at hok
  replace hok := hok.2
  obtain ⟨⟨e₀, e₁⟩, hsp, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [csEvenOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hA⟩, hC'⟩, hrA⟩, hrd⟩, hall⟩, hnsq⟩, hsq⟩, hlen⟩, ha0⟩ := hok
  have hn : 0 < n := by omega
  have hd := nsqQ_spec d hnsq
  have hAn := polyOf_nodes_nil A a hA
  have hnode : ∀ t ∈ e.nodes, t = .root n A ∨ t = .root 2 C := fun t ht ↦ by
    simpa using hall t ht
  set y := ρ (.root n A)
  set κ := ρ (.root 2 C)
  have hy : y ^ n = P x a := by rw [← polyOf_val x ρ A a hA]; exact hR.1 n A hrA
  have hκ : κ ^ 2 = (d : F') := by
    rw [← P_cst x d, ← polyOf_val x ρ C [d] hC']; exact hR.1 2 C hrd
  obtain ⟨-, hκ'⟩ := CS2.kappa_const κ d hκ hd
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn.ne'] at hy
    exact P_ne_zero CS.hCQ x hx a ha0 hy.symm
  set N : IntermediateField ℚ F' := Rad2 ℚ x y
  have hnot : κ ∉ N := CTS.kappa_notin_any_rad x y κ hx d n hn a hy hκ hd hsq hlen
  have hxN : x ∈ N := subset_adjoin ℚ _ (Or.inl rfl)
  have hyN : y ∈ N := subset_adjoin ℚ _ (Or.inr rfl)
  obtain ⟨hval, h0N, h1N, hn0, hn1⟩ := kspl_spec x ρ (.root 2 C) d N.toSubfield hxN hκ hnot
    e e₀ e₁ hsp (fun t ht htk ↦ by
      rcases hnode t ht with rfl | rfl
      · exact hyN
      · exact absurd rfl htk)
  have hgen : ∀ w : F', w ∈ Subfield.closure ((N : Set F') ∪ {c : F' | c′ = 0}) := by
    intro w
    refine Subfield.closure_le.mpr ?_ (hG w)
    rintro s (⟨k, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (by
        change (algebraMap K' F' k)′ = 0; rw [deriv_algebraMap, hC, map_zero]))
    · exact Subfield.subset_closure (Or.inl hxN)
    · rcases hnode t ht with rfl | rfl
      · exact Subfield.subset_closure (Or.inl hyN)
      · exact Subfield.subset_closure (Or.inr hκ')
  have key := CS2.split_gen N (CSP.derivClosed_radP x y hx n hn a hy hy0) κ d hκ hd hnot hgen
    _ _ h0N h1N
  rw [hval, mul_comm κ, key]
  have hcst : ∀ t ∈ e.nodes, t ≠ UE.root n A → (ρ t)′ = 0 := fun t ht hty ↦ by
    rcases hnode t ht with rfl | rfl
    · exact absurd rfl hty
    · exact hκ'
  exact csComb_spec _ _ _ _ ans h
    (part_dec D hD hC hconst x ρ hx e hR hG n A hAn hrA hcst _ fun t ht ↦ (hn0 t ht).1)
    (part_dec D hD hC hconst x ρ hx e hR hG n A hAn hrA hcst _ fun t ht ↦ (hn1 t ht).1)

/-! ### Decider 2: Constant split over a transcendental + radical tower `ℚ(x, t, ⁿ√a(t))` -/

/-- Read `A` as a polynomial with rational coefficients in a fixed generator node `tNode`
(`tNode` is a `.log`, `.atan`, or `.exp` node). -/
def polyInNode (tNode : UE) : UE → Option (CPoly ℚ)
  | .cst q => some [q]
  | .add u v => (polyInNode tNode u).bind fun p ↦ (polyInNode tNode v).map (CPoly.add p)
  | .mul u v => (polyInNode tNode u).bind fun p ↦ (polyInNode tNode v).map (CPoly.mul p)
  | .neg u => (polyInNode tNode u).map CPoly.neg
  | .log u => if UE.log u = tNode then some [0, 1] else none
  | .atan u => if UE.atan u = tNode then some [0, 1] else none
  | .exp u => if UE.exp u = tNode then some [0, 1] else none
  | _ => none

lemma polyInNode_nodes (tNode : UE) : ∀ (A : UE) (p : CPoly ℚ),
    polyInNode tNode A = some p → ∀ nd ∈ A.nodes, nd ∈ tNode.nodes
  | .cst _, _, _, _, h => by simp [UE.nodes] at h
  | .add u v, p, h, nd, hnd => by
    simp only [polyInNode] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hnd with hnd | hnd
    exacts [polyInNode_nodes tNode u p₁ h₁ nd hnd, polyInNode_nodes tNode v p₂ h₂ nd hnd]
  | .mul u v, p, h, nd, hnd => by
    simp only [polyInNode] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, _⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hnd with hnd | hnd
    exacts [polyInNode_nodes tNode u p₁ h₁ nd hnd, polyInNode_nodes tNode v p₂ h₂ nd hnd]
  | .neg u, p, h, nd, hnd => by
    simp only [polyInNode] at h
    obtain ⟨p₁, h₁, _⟩ := Option.map_eq_some_iff.mp h
    exact polyInNode_nodes tNode u p₁ h₁ nd hnd
  | .log u, p, h, nd, hnd => by
    simp only [polyInNode] at h
    split_ifs at h with heq
    rwa [← heq]
  | .atan u, p, h, nd, hnd => by
    simp only [polyInNode] at h
    split_ifs at h with heq
    rwa [← heq]
  | .exp u, p, h, nd, hnd => by
    simp only [polyInNode] at h
    split_ifs at h with heq
    rwa [← heq]
  | .x, _, h, _, _ | .inv _, _, h, _, _ | .root _ _, _, h, _, _ => by simp [polyInNode] at h

lemma polyInNode_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (tNode : UE) :
    ∀ (A : UE) (p : CPoly ℚ), polyInNode tNode A = some p → UE.val x ρ A = P (ρ tNode) p
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h; simp [UE.val, P, CPoly.toPoly]
  | .add u v, p, h => by
    simp only [polyInNode] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, polyInNode_val x ρ tNode u p₁ h₁, polyInNode_val x ρ tNode v p₂ h₂, P_add]
  | .mul u v, p, h => by
    simp only [polyInNode] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, polyInNode_val x ρ tNode u p₁ h₁, polyInNode_val x ρ tNode v p₂ h₂, P_mul]
  | .neg u, p, h => by
    simp only [polyInNode] at h
    obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, polyInNode_val x ρ tNode u p₁ h₁, P_neg]
  | .log u, p, h => by
    simp only [polyInNode] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [UE.val, heq]; simp [P, CPoly.toPoly]
  | .atan u, p, h => by
    simp only [polyInNode] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [UE.val, heq]; simp [P, CPoly.toPoly]
  | .exp u, p, h => by
    simp only [polyInNode] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [UE.val, heq]; simp [P, CPoly.toPoly]
  | .x, _, h | .inv _, _, h | .root _ _, _, h => by simp [polyInNode] at h

/-- Unreduced rational derivative `(N′ D − N D′)` and denominator for `log u` / `atan u` over `ℚ`. -/
def etaQ (isA : Bool) (w : CPoly ℚ × CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  (CPoly.sub (CPoly.mul (CPoly.deriv w.1) w.2) (CPoly.mul w.1 (CPoly.deriv w.2)),
    if isA then CPoly.add (CPoly.mul w.1 w.1) (CPoly.mul w.2 w.2) else CPoly.mul w.1 w.2)

def etaQR (isA : Bool) (w : CPoly ℚ × CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let η := etaQ isA w
  let g := CPoly.gcd η.1 η.2
  if (trim g).length ≤ 1 then (trim η.1, trim η.2)
  else (trim (CPoly.divMod η.1 g).1, trim (CPoly.divMod η.2 g).1)

def etaQOK (isA : Bool) (w η : CPoly ℚ × CPoly ℚ) : Bool :=
  !CPoly.isZero η.2 &&
    CPoly.isZero (CPoly.sub (CPoly.mul η.1 (etaQ isA w).2) (CPoly.mul η.2 (etaQ isA w).1))

/-- Check that `tNode` is a certified transcendental primitive (`log u`, `atan u`) or polynomial
exponential (`exp u`) over `ℚ(x)`, with `u.nodes = []`. -/
def tower1OK (tNode : UE) : Bool :=
  match tNode with
  | .log u =>
    match ratOf u with
    | some w =>
      let η := etaQR false w
      let Iη := CPoly.integrateRational η.1 η.2
      u.nodes.isEmpty && etaQOK false w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r
    | none => false
  | .atan u =>
    match ratOf u with
    | some w =>
      let η := etaQR true w
      let Iη := CPoly.integrateRational η.1 η.2
      u.nodes.isEmpty && etaQOK true w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r
    | none => false
  | .exp u =>
    match polyOf u with
    | some p => u.nodes.isEmpty && decide (trim (CPoly.deriv p) ≠ [])
    | none => false
  | _ => false

set_option maxHeartbeats 1600000 in
lemma tower1OK_spec {E : Type} [Field E] [CharZero E] [Differential E]
    (x : E) (ρ : UE → E) (hx : x′ = 1) (e tNode : UE)
    (hR : Realizes x ρ e) (ht_mem : tNode ∈ e.nodes) (hok : tower1OK tNode = true) :
    (∀ nd ∈ tNode.nodes, nd = tNode) ∧
      Transcendental (adjoin ℚ ({x} : Set E)) (ρ tNode) ∧
      (ρ tNode)′ ∈ adjoin ℚ ({x, ρ tNode} : Set E) := by
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero CS.hCQ x hx q hq
  have hιc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact Differential.deriv_ratCast_L r
  have hinj : ∀ Q : ℚ[X], eval₂ (algebraMap ℚ E) x Q = 0 → Q = 0 :=
    fun Q hQ ↦ Tower.transc_x (R := ℚ) (fun _ ↦ rfl) (algebraMap ℚ E) hιc x hx Q hQ
  cases tNode with
  | log u =>
    unfold tower1OK at hok
    dsimp only at hok
    rcases hw : ratOf u with _ | w <;> rw [hw] at hok
    · cases hok
    dsimp only at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hun, heta⟩, hrc⟩, hr0⟩ := hok
    have hnd : ∀ nd ∈ (UE.log u).nodes, nd = .log u := by
      intro nd hnd; simp [UE.nodes, hun] at hnd; exact hnd
    have hu_val : UE.val x ρ u = eval₂ (algebraMap ℚ E) x (toPoly w.1) /
        eval₂ (algebraMap ℚ E) x (toPoly w.2) := ratOf_val x ρ hP u w hw
    have hw20 : toPoly w.2 ≠ 0 := fun h0 ↦ by
      have h1 := ratOf_den u w hw
      rw [(CPoly.isZero_iff _).mpr h0] at h1; cases h1
    -- Cross-multiplication matches `etaQOK`
    unfold etaQOK at heta
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at heta
    obtain ⟨hEd, hcross⟩ := heta
    set η := etaQR false w
    have hEd0 : P x η.2 ≠ 0 := hP _ hEd
    have hl := hR.2.2.1 u ht_mem
    have hD0 : P x w.2 ≠ 0 := hP _ (ratOf_den u w hw)
    have hN0 : P x w.1 ≠ 0 := fun h0 ↦ hl.2 (by rw [ratOf_val x ρ hP u w hw, h0, zero_div])
    have hdN : (P x w.1)′ = P x (CPoly.deriv w.1) := by
      unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
    have hdD : (P x w.2)′ = P x (CPoly.deriv w.2) := by
      unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
    have hq : (P x w.1 / P x w.2)′ =
        (P x (CPoly.deriv w.1) * P x w.2 - P x w.1 * P x (CPoly.deriv w.2)) / P x w.2 ^ 2 := by
      rw [Derivation.leibniz_div, hdN, hdD]
      simp only [smul_eq_mul]
      rw [eq_div_iff (pow_ne_zero 2 hD0)]
      field_simp; try ring
    have h3 := (CPoly.isZero_iff _).mp hcross
    rw [toPoly_sub, sub_eq_zero] at h3
    have h4 : P x (CPoly.mul η.1 (etaQ false w).2) = P x (CPoly.mul η.2 (etaQ false w).1) := by
      unfold P; rw [h3]
    simp only [etaQ, Bool.false_eq_true, ↓reduceIte, P_mul, P_sub] at h4
    have htd : (ρ (.log u))′ = P x η.1 / P x η.2 := by
      rw [hl.1, ratOf_val x ρ hP u w hw, hq]
      have hdd : (P x (CPoly.deriv w.1) * P x w.2 - P x w.1 * P x (CPoly.deriv w.2)) /
          P x w.2 ^ 2 / (P x w.1 / P x w.2) =
          (P x (CPoly.deriv w.1) * P x w.2 - P x w.1 * P x (CPoly.deriv w.2)) /
            (P x w.1 * P x w.2) := by field_simp
      rw [hdd, div_eq_div_iff (mul_ne_zero hN0 hD0) hEd0]
      linear_combination -h4
    exact ⟨hnd, CTS.transc_prim_Q x (ρ (.log u)) hx η.1 η.2 _ hrc hr0 htd⟩
  | atan u =>
    unfold tower1OK at hok
    dsimp only at hok
    rcases hw : ratOf u with _ | w <;> rw [hw] at hok
    · cases hok
    dsimp only at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hun, heta⟩, hrc⟩, hr0⟩ := hok
    have hnd : ∀ nd ∈ (UE.atan u).nodes, nd = .atan u := by
      intro nd hnd; simp [UE.nodes, hun] at hnd; exact hnd
    unfold etaQOK at heta
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at heta
    obtain ⟨hEd, hcross⟩ := heta
    set η := etaQR true w
    have hEd0 : P x η.2 ≠ 0 := hP _ hEd
    have hat := hR.2.2.2.1 u ht_mem
    have hD0 : P x w.2 ≠ 0 := hP _ (ratOf_den u w hw)
    have hdN : (P x w.1)′ = P x (CPoly.deriv w.1) := by
      unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
    have hdD : (P x w.2)′ = P x (CPoly.deriv w.2) := by
      unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
    have hq : (P x w.1 / P x w.2)′ =
        (P x (CPoly.deriv w.1) * P x w.2 - P x w.1 * P x (CPoly.deriv w.2)) / P x w.2 ^ 2 := by
      rw [Derivation.leibniz_div, hdN, hdD]
      simp only [smul_eq_mul]
      rw [eq_div_iff (pow_ne_zero 2 hD0)]
      field_simp; try ring
    have hone : 1 + (P x w.1 / P x w.2) ^ 2 = (P x w.1 ^ 2 + P x w.2 ^ 2) / P x w.2 ^ 2 := by
      field_simp; ring
    have hsum : P x w.1 ^ 2 + P x w.2 ^ 2 ≠ 0 :=
      fun h0 ↦ hat.2 (by rw [ratOf_val x ρ hP u w hw, hone, h0, zero_div])
    have h3 := (CPoly.isZero_iff _).mp hcross
    rw [toPoly_sub, sub_eq_zero] at h3
    have h4 : P x (CPoly.mul η.1 (etaQ true w).2) = P x (CPoly.mul η.2 (etaQ true w).1) := by
      unfold P; rw [h3]
    simp only [etaQ, ↓reduceIte, P_mul, P_add, P_sub] at h4
    have htd : (ρ (.atan u))′ = P x η.1 / P x η.2 := by
      rw [hat.1, ratOf_val x ρ hP u w hw, hq, hone,
        div_div_div_cancel_right₀ (pow_ne_zero 2 hD0), div_eq_div_iff hsum hEd0]
      linear_combination -h4
    exact ⟨hnd, CTS.transc_prim_Q x (ρ (.atan u)) hx η.1 η.2 _ hrc hr0 htd⟩
  | exp u =>
    unfold tower1OK at hok
    dsimp only at hok
    rcases hp : polyOf u with _ | p <;> rw [hp] at hok
    · cases hok
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hok
    obtain ⟨hun, hdp⟩ := hok
    have hnd : ∀ nd ∈ (UE.exp u).nodes, nd = .exp u := by
      intro nd hnd; simp [UE.nodes, hun] at hnd; exact hnd
    have hexp := hR.2.1 u ht_mem
    have htd : (ρ (.exp u))′ = eval₂ (algebraMap ℚ E) x (derivative (toPoly p)) * ρ (.exp u) := by
      rw [hexp.1, polyOf_val x ρ u p hp]
      unfold P
      rw [Differential.deriv_aeval_rat x hx, aeval_def]
    exact ⟨hnd, CTS.transc_exp_Q x (ρ (.exp u)) hx p hdp htd hexp.2⟩
  | _ => simp [tower1OK] at hok

/-- Pad a part `f` with `0 · tNode + 0 · yNode` so it retains all non-constant generators. -/
def padTY (tNode yNode f : UE) : UE :=
  .add f (.add (.mul (.cst 0) tNode) (.mul (.cst 0) yNode))

/-- Candidate `(tNode, n, A, a, C, d)` for a radical `y = ⁿ√a(t)` over a tower node `t` beside
a quadratic constant `κ = √d`. -/
def ctsFind (e : UE) : Option (UE × ℕ × UE × CPoly ℚ × UE × ℚ) := do
  let ns := e.nodes.eraseDups
  let tNode ← ns.find? tower1OK
  let (n, A, a) ← ns.findSome? fun s ↦ match s with
    | .root n A =>
      if 2 ≤ n && !(akcC A) then
        (polyInNode tNode A).map fun a ↦ (n, A, a)
      else none
    | _ => none
  let (C, d) ← ns.findSome? fun s ↦ match s with
    | .root 2 C => if akcC C then
        match polyOf C with
        | some [d] => some (C, d)
        | _ => none
      else none
    | _ => none
  pure (tNode, n, A, a, C, d)

def ctsOK (e tNode : UE) (n : ℕ) (A : UE) (a : CPoly ℚ) (C : UE) (d : ℚ) : Bool :=
  tower1OK tNode && decide (2 ≤ n) && polyInNode tNode A == some a && polyOf C == some [d] &&
    decide (tNode ∈ e.nodes) && decide (UE.root n A ∈ e.nodes) && decide (UE.root 2 C ∈ e.nodes) &&
    e.nodes.all (fun s ↦ s == tNode || s == UE.root n A || s == UE.root 2 C) &&
    nsqQ d && squarefreeCheck a && decide (1 < (trim a).length) && isZero a == false

/-- **Tower constant-split decider**: splits `e = e₀ + √d e₁` over `N = ℚ(x, t, ⁿ√a(t))` via
`CTS.kappa_notin_rad_over` and `CS2.split_gen`, deciding each constant-free part by `D`. -/
def ctsDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  (ctsFind e).bind fun ⟨tNode, n, A, a, C, d⟩ ↦
    if ctsOK e tNode n A a C d then
      (kspl (.root 2 C) d e).bind fun r ↦
        csComb (D (padTY tNode (.root n A) r.1)) fun _ ↦ D (padTY tNode (.root n A) r.2)
    else none

set_option maxHeartbeats 3200000 in
theorem ctsDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (ctsDecide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold ctsDecide at h
  obtain ⟨⟨tNode, n, A, a, C, d⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hok
  obtain ⟨⟨e₀, e₁⟩, hsp, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [ctsOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht_ok, hn2⟩, hA⟩, hC'⟩, ht_mem⟩, hrA⟩, hrd⟩, hall⟩, hnsq⟩, hsq⟩, hlen⟩, ha0⟩ :=
    hok
  have hn : 0 < n := by omega
  have hd := nsqQ_spec d hnsq
  have hnode : ∀ s ∈ e.nodes, s = tNode ∨ s = .root n A ∨ s = .root 2 C := fun s hs ↦ by
    simpa [or_assoc] using hall s hs
  obtain ⟨ht_nd, htr_t, ht'_mem⟩ := tower1OK_spec x ρ hx e tNode hR ht_mem ht_ok
  set t := ρ tNode
  set y := ρ (.root n A)
  set κ := ρ (.root 2 C)
  have hy : y ^ n = P t a := by
    rw [← polyInNode_val x ρ tNode A a hA]; exact hR.1 n A hrA
  have hκ : κ ^ 2 = (d : F') := by
    rw [← P_cst x d, ← polyOf_val x ρ C [d] hC']; exact hR.1 2 C hrd
  obtain ⟨-, hκ'⟩ := CS2.kappa_const κ d hκ hd
  -- `κ ∉ k₀ := ℚ(x)`
  set k₀ : IntermediateField ℚ F' := adjoin ℚ ({x} : Set F')
  have hnot_k₀ : κ ∉ k₀ := fun hk₀ ↦ CS.nsq_const x hx d hd κ hk₀ hκ
  -- `y ≠ 0` since `a ≠ 0` and `t` is transcendental over `k₀`
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn.ne'] at hy
    have hpa0 : toPoly a ≠ 0 := fun h1 ↦ by
      rw [(CPoly.isZero_iff _).mpr h1] at ha0; cases ha0
    set pa : k₀[X] := (toPoly a).map (algebraMap ℚ k₀)
    have hpa_ne : pa ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ k₀).injective).mpr hpa0
    have haev : aeval t pa = 0 := by
      rw [Polynomial.aeval_map_algebraMap k₀ t (toPoly a)]; exact hy.symm
    exact htr_t ⟨pa, hpa_ne, haev⟩
  -- `N := ℚ(x, t, y)`: `κ ∉ N` and `DerivClosed N`
  set N : IntermediateField ℚ F' := adjoin ℚ ({x, t, y} : Set F')
  have hnot : κ ∉ N := by
    have hmain := CTS.kappa_notin_rad_over k₀ κ t y d n hn a hκ hd hnot_k₀ htr_t hsq hlen hy
    intro hmem
    apply hmain
    refine (adjoin_le_iff.mpr ?_) hmem
    rintro w (hw | hw | hw)
    · rw [hw]; exact subset_adjoin ℚ _ (Or.inl (mem_adjoin_simple_self ℚ x))
    · rw [hw]; exact subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp hw]
      exact subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have hxN : x ∈ N := subset_adjoin ℚ _ (Or.inl rfl)
  have htN : t ∈ N := subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
  have hyN : y ∈ N := subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  obtain ⟨hval, h0N, h1N, hn0, hn1⟩ := kspl_spec x ρ (.root 2 C) d N.toSubfield hxN hκ hnot
    e e₀ e₁ hsp (fun s hs hsk ↦ by
      rcases hnode s hs with rfl | rfl | rfl
      · exact htN
      · exact hyN
      · exact absurd rfl hsk)
  have hgen : ∀ w : F', w ∈ Subfield.closure ((N : Set F') ∪ {c : F' | c′ = 0}) := by
    intro w
    refine Subfield.closure_le.mpr ?_ (hG w)
    rintro s (⟨k, rfl⟩ | rfl | ⟨nd, hnd, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (by
        change (algebraMap K' F' k)′ = 0; rw [deriv_algebraMap, hC, map_zero]))
    · exact Subfield.subset_closure (Or.inl hxN)
    · rcases hnode nd hnd with rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inl htN)
      · exact Subfield.subset_closure (Or.inl hyN)
      · exact Subfield.subset_closure (Or.inr hκ')
  have key := CS2.split_gen N (CTS.derivClosed_tower_rad x t y hx ht'_mem n hn a hy hy0)
    κ d hκ hd hnot hgen _ _ h0N h1N
  rw [hval, mul_comm κ, key]
  -- Each padded part `padTY tNode (.root n A) f` generates the same field `F'` over `K'`
  have hAn : ∀ nd ∈ A.nodes, nd = tNode :=
    fun nd hnd ↦ ht_nd nd (polyInNode_nodes tNode A a hA nd hnd)
  have hpart : ∀ f : UE, (∀ s ∈ f.nodes, s ∈ e.nodes ∧ s ≠ .root 2 C) →
      ∀ b : Bool, D (padTY tNode (.root n A) f) = some b →
        (b = true ↔ HasElementaryIntegral (UE.val x ρ f)) := by
    intro f hf b hb
    set fp := padTY tNode (.root n A) f
    have hpn : ∀ s ∈ fp.nodes, s ∈ e.nodes := by
      intro s hs
      simp only [fp, padTY, UE.nodes, List.mem_append, List.nil_append] at hs
      rcases hs with hs | hs | hs | hs
      · exact (hf s hs).1
      · rw [ht_nd s hs]; exact ht_mem
      · rw [hAn s hs]; exact ht_mem
      · rw [List.mem_singleton.mp hs]; exact hrA
    have hval' : UE.val x ρ fp = UE.val x ρ f := by simp [fp, padTY, UE.val]
    rw [← hval']
    refine hD fp b hb K' F' hC hconst x ρ hx (realizes_mono hpn hR) ?_
    intro w
    refine (adjoin_le_iff.mpr ?_) (hG w)
    rintro s (hs | ⟨nd, hnd, rfl⟩)
    · rw [hs]; exact subset_adjoin K' _ (Set.mem_insert _ _)
    · rcases hnode nd hnd with h1 | h1 | h1
      · rw [h1]
        have h_in : tNode ∈ fp.nodes := by
          have ht_self : tNode ∈ tNode.nodes := by
            cases tNode <;> simp [tower1OK] at ht_ok <;> simp [UE.nodes]
          simp only [fp, padTY, UE.nodes, List.mem_append, List.nil_append]
          exact Or.inr (Or.inl ht_self)
        exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨_, h_in, rfl⟩)
      · rw [h1]
        have h_in : UE.root n A ∈ fp.nodes := by
          simp [fp, padTY, UE.nodes]
        exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨_, h_in, rfl⟩)
      · rw [h1]
        obtain ⟨c, hc⟩ := hconst _ hκ'
        change κ ∈ _
        rw [← hc]; exact IntermediateField.algebraMap_mem _ c
  exact csComb_spec _ _ _ _ ans h (hpart _ hn0) (hpart _ hn1)

/-! ### Decider 3: Generalized log-shift `lsgDecide` (both `log a + K` and bare `log a`) -/

/-- Untrusted generalized forward shift: replaces `log a + K` / `K + log a` with `log a`, and
replaces any remaining bare `log a` (when `a` itself is unchanged) with `log a + (−K)`. -/
def lsgFwd (a K : UE) (sw : Bool) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add b c =>
    if (!sw && b == .log a && c == K) || (sw && b == K && c == .log a) then .log a
    else .add (lsgFwd a K sw b) (lsgFwd a K sw c)
  | .mul b c => .mul (lsgFwd a K sw b) (lsgFwd a K sw c)
  | .neg b => .neg (lsgFwd a K sw b)
  | .inv b => .inv (lsgFwd a K sw b)
  | .root n b => .root n (lsgFwd a K sw b)
  | .exp b => .exp (lsgFwd a K sw b)
  | .log b => if b == a then .add (.log a) (.neg K) else .log (lsgFwd a K sw b)
  | .atan b => .atan (lsgFwd a K sw b)

/-- Collect all candidate `(a, K, sw)` constant shifts `log a + K` or `K + log a` occurring in an
expression (shifts inside `.root` nodes first, so e.g. `(log x + 2√2) √(log x + √2)` tries `K = √2`
first). -/
def lsgCandsIn (inRoot : Bool) : UE → List (UE × UE × Bool) × List (UE × UE × Bool)
  | .x | .cst _ => ([], [])
  | .add b c =>
    let here : List (UE × UE × Bool) :=
      match b, c with
      | .log a, K => if lsK K then [(a, K, false)] else []
      | K, .log a => if lsK K then [(a, K, true)] else []
      | _, _ => []
    let rb := lsgCandsIn inRoot b
    let rc := lsgCandsIn inRoot c
    if inRoot then (here ++ rb.1 ++ rc.1, rb.2 ++ rc.2)
    else (rb.1 ++ rc.1, here ++ rb.2 ++ rc.2)
  | .mul b c =>
    let rb := lsgCandsIn inRoot b
    let rc := lsgCandsIn inRoot c
    (rb.1 ++ rc.1, rb.2 ++ rc.2)
  | .neg b | .inv b | .exp b | .log b | .atan b => lsgCandsIn inRoot b
  | .root _ b => lsgCandsIn true b

def lsgCands (e : UE) : List (UE × UE × Bool) :=
  let r := lsgCandsIn false e
  (r.1 ++ r.2).eraseDups

/-- Syntactic value-equivalence checking `(u + K) + (−K) = u` and `(K + u) + (−K) = u` at arithmetic
positions while requiring exact equality on node constructors. -/
def eqModAddNeg : UE → UE → Bool
  | .x, .x => true
  | .cst q₁, .cst q₂ => q₁ == q₂
  | .add a b, v =>
    (match a, b with
     | .add u₁ k₁, .neg k₂ =>
       (if k₁ == k₂ then eqModAddNeg u₁ v else false) ||
       (if u₁ == k₂ then eqModAddNeg k₁ v else false)
     | _, _ => false) ||
    (match v with
     | .add v₁ v₂ => eqModAddNeg a v₁ && eqModAddNeg b v₂
     | _ => false)
  | .mul u₁ u₂, .mul v₁ v₂ => eqModAddNeg u₁ v₁ && eqModAddNeg u₂ v₂
  | .neg u, .neg v => eqModAddNeg u v
  | .inv u, .inv v => eqModAddNeg u v
  | .root n₁ u₁, .root n₂ u₂ => n₁ == n₂ && u₁ == u₂
  | .exp u₁, .exp u₂ => u₁ == u₂
  | .log u₁, .log u₂ => u₁ == u₂
  | .atan u₁, .atan u₂ => u₁ == u₂
  | _, _ => false

lemma eqModAddNeg_val {E : Type*} [Field E] (x : E) (ρ : UE → E) :
    ∀ (m₁ m₂ : UE), eqModAddNeg m₁ m₂ = true → UE.val x ρ m₁ = UE.val x ρ m₂
  | .x, m₂, h => by cases m₂ <;> simp [eqModAddNeg] at h; rfl
  | .cst q₁, m₂, h => by cases m₂ <;> simp [eqModAddNeg] at h; rw [h]
  | .neg u, m₂, h => by
    cases m₂ <;> simp [eqModAddNeg] at h
    rename_i v; simp [UE.val, eqModAddNeg_val x ρ u v h]
  | .inv u, m₂, h => by
    cases m₂ <;> simp [eqModAddNeg] at h
    rename_i v; simp [UE.val, eqModAddNeg_val x ρ u v h]
  | .mul u₁ u₂, m₂, h => by
    cases m₂ <;> simp [eqModAddNeg] at h
    rename_i v₁ v₂; simp [UE.val, eqModAddNeg_val x ρ u₁ v₁ h.1, eqModAddNeg_val x ρ u₂ v₂ h.2]
  | .root n₁ u₁, m₂, h => by
    cases m₂ <;> simp [eqModAddNeg] at h; rw [h.1, h.2]
  | .exp u₁, m₂, h => by cases m₂ <;> simp [eqModAddNeg] at h; rw [h]
  | .log u₁, m₂, h => by cases m₂ <;> simp [eqModAddNeg] at h; rw [h]
  | .atan u₁, m₂, h => by cases m₂ <;> simp [eqModAddNeg] at h; rw [h]
  | .add a b, m₂, h => by
    unfold eqModAddNeg at h
    simp only [Bool.or_eq_true] at h
    rcases h with hcancel | hpair
    · cases ha : a <;> rw [ha] at hcancel <;> try simp at hcancel
      rename_i u₁ k₁
      cases hb : b <;> rw [hb] at hcancel <;> try simp at hcancel
      rename_i k₂
      simp only [Bool.or_eq_true] at hcancel
      rcases hcancel with h1 | h1
      · split_ifs at h1 with heq
        replace heq := beq_iff_eq.mp heq
        subst heq
        have ih := eqModAddNeg_val x ρ u₁ m₂ h1
        simp [UE.val, ← ih]
      · split_ifs at h1 with heq
        replace heq := beq_iff_eq.mp heq
        subst heq
        have ih := eqModAddNeg_val x ρ k₁ m₂ h1
        simp [UE.val, ← ih]
    · cases m₂ <;> simp at hpair
      rename_i v₁ v₂
      simp [UE.val, eqModAddNeg_val x ρ a v₁ hpair.1, eqModAddNeg_val x ρ b v₂ hpair.2]
termination_by m₁ _ _ => sizeOf m₁
decreasing_by
  subst_vars; simp_wf; omega

/-- **Generalized shifted-logarithm decider** allowing both `log a + K` and bare `log a`. -/
def lsgDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  (lsgCands e).findSome? fun ⟨a, K, sw⟩ ↦
    let e' := lsgFwd a K sw e
    let e₁ := lsBack a K sw e'
    if eqModAddNeg e₁ e &&
        e₁.nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        e.nodes.all (fun s ↦ decide (s ∈ e₁.nodes)) &&
        lsBack a K sw a == a && akcC K && lsNotCst a then
      D e'
    else none

/-- **`lsgDecide` is sound (`UOK`) whenever `D` is (`UOK`).** -/
theorem lsgDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (lsgDecide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold lsgDecide at h
  obtain ⟨⟨a, K, sw⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨heq, hsub₁⟩, hsub₂⟩, hA⟩, hK⟩, ha⟩ := hok
  set e' := lsgFwd a K sw e
  set e₁ := lsBack a K sw e'
  have hR₁ : Realizes x ρ e₁ :=
    ⟨fun k b hn ↦ hR.1 k b (hsub₁ _ hn),
     fun b hn ↦ hR.2.1 b (hsub₁ _ hn),
     fun b hn ↦ hR.2.2.1 b (hsub₁ _ hn),
     fun b hn ↦ hR.2.2.2.1 b (hsub₁ _ hn),
     fun c hn hc ↦ hR.2.2.2.2 c (hsub₁ _ hn) hc⟩
  have hG₁ : Gen K' x ρ e₁ := fun z ↦ by
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin K' _ (Set.mem_insert _ _)
    · exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨s, hsub₂ s hs, rfl⟩)
  have key := lsCore D hD a K sw e' ans h hA hK ha K' F' hC hconst x ρ hx hR₁ hG₁
  rwa [eqModAddNeg_val x ρ e₁ e heq] at key

/-! ### Combined top-level tower constant-split & higher-even-root decider -/

/-- Inner decider for constant-free tower/radical parts after splitting `√d`:
tries `uDecideOR` (genus-1/2 radical curves), `uDecideSG` (`KumFastG` for general index `n ≥ 2`),
`twrRead (chainC search cert)` (`u = log x`, `v = exp x`, shifted logarithms over `ℚ`),
and `partD search cert`. -/
def ctsPartD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr uDecideOR
    (uOr SG_ok_fun
      (uOr (twrRead (chainC search cert))
        (uOr (uDecideLGw (chainC search cert))
          (partD search cert))))
where
  SG_ok_fun : UE → Option Bool := uDecideSG

theorem ctsPartD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (ctsPartD search cert) :=
  uOr_ok _ _ uDecideOR_ok
    (uOr_ok _ _ SG_ok
      (uOr_ok _ _ (twrRead_ok _ (chainC_ok search cert))
        (uOr_ok _ _ (uDecideLGw_ok _ (chainC_ok search cert))
          (partD_ok search cert))))

/-- Core split decider (without log-shift): tower constant-split `ctsDecide`, higher-even/general
root constant-split `csEvenDecide`, and existing `acsDecide3`. -/
def ctsCore (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  let D := ctsPartD search cert
  uOr (ctsDecide D) (uOr (csEvenDecide D) (acsDecide3 search cert))

theorem ctsCore_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (ctsCore search cert) :=
  uOr_ok _ _ (ctsDecide_ok _ (ctsPartD_ok search cert))
    (uOr_ok _ _ (csEvenDecide_ok _ (ctsPartD_ok search cert))
      (acsDecide3_ok search cert))

/-- **Top-level tower constant-split, higher-even-root split, and generalized log-shift decider**
(`Uni.UOK`). Decides e.g. `log(x) * √(log(x) + √2)`, `(x + √2) / ⁶√(x⁵ + 1)`,
`(eˣ + √2) / √(e³ˣ + 1)`, etc. -/
def uDecideConstTowerSplit (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr (ctsCore search cert)
    (lsgDecide (uOr (ctsCore search cert) (ctsPartD search cert)))

/-- **`uDecideConstTowerSplit` is unconditionally sound (`Uni.UOK`).** -/
theorem uDecideConstTowerSplit_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (uDecideConstTowerSplit search cert) :=
  uOr_ok _ _ (ctsCore_ok search cert)
    (lsgDecide_ok _ (uOr_ok _ _ (ctsCore_ok search cert) (ctsPartD_ok search cert)))

/-- **`uDecideConstTowerSplit` on the dependent-exponential power reading `e.read a`**
(`exp(k a)` read as `(exp a)ᵏ`, e.g. `(eˣ + √2) / √(e³ˣ + 1)`). -/
def uDecideConstTowerSplitP (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (a : UE) (e : TWP) : Option Bool :=
  uDecideConstTowerSplit search cert (e.read a)

theorem uDecideConstTowerSplitP_spec
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (a : UE) (e : TWP) (ans : Bool)
    (h : uDecideConstTowerSplitP search cert a e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ (e.read a))
    (hG : Gen Kc x ρ (e.read a)) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ a) :=
  twpRun_spec (uDecideConstTowerSplit search cert)
    (uDecideConstTowerSplit_ok search cert) a e ans h hC hconst x ρ hx hR hG

end Uni
