import RischTragerBronstein.Mixed.UnifiedConstSplitN

/-!
# A quadratic constant beside a root of odd prime order: the split by conjugation

`(x + √2)/∛(x³ + 1)`: an expression in `x`, `y = ᵖ√a(x)` (`p` an odd prime, `a ∈ ℚ[x]`
squarefree, not constant) and one constant `κ = √d` (`d ∈ ℚ` not a square).

* `CSP.kappa_notinP`: `κ ∉ ℚ(x, y)`. `Xᵖ − a` is irreducible over `ℚ(x)` (`a` has no `p`-th
  root there: `no_root`, a descent on the degree as `no_sqrt`; `X_pow_sub_C_irreducible_of_prime`),
  so `[ℚ(x, y) : ℚ(x)] = p`; `[ℚ(x, κ) : ℚ(x)] = 2` (`nsq_const`), and `2 ∤ p`.
* `CSP.split_mainP`: `∫ (f₀ + f₁ κ)` is elementary iff `∫ f₀` and `∫ f₁` are, `f₀, f₁ ∈ ℚ(x, y)`
  (the proof of `CS.split_main` with `y^p = a`).
* The parts without a normal form: `kspl` reads `e` as `e₀ + κ e₁` syntactically (products
  expanded with `κ² = d`, `(a₀ + κ a₁)⁻¹ = (a₀ − κ a₁)/(a₀² − d a₁²)`, which needs `κ ∉ ℚ(x, y)`
  when the norm vanishes); `kspl_spec`.
* `csDecideP D`, **`csDecideP_ok`**: `UOK D → UOK (csDecideP D)`; the parts are padded with
  `0 · y` so that they generate the same field.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.CSP

open Curves.MT.Front Biquad CPoly Uni.CS

attribute [local instance] Uni.CS.instDiffQ Uni.CS.instDiffAlgQ

/-- `Aⁿ = p Bⁿ` with `p` squarefree and not constant, `n ≥ 2`: `B = 0` (descent on the
degree). -/
lemma no_pow_poly {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n) (p : K[X]) (hsq : Squarefree p)
    (hdeg : 0 < p.natDegree) :
    ∀ (d : ℕ) (B A : K[X]), B.natDegree ≤ d → A ^ n = p * B ^ n → B = 0 := by
  have hp0 : p ≠ 0 := fun h ↦ by rw [h] at hdeg; simp at hdeg
  have hpu : ¬IsUnit p := fun h ↦ by
    rw [natDegree_eq_zero_of_isUnit h] at hdeg; exact lt_irrefl _ hdeg
  obtain ⟨π, hπ, p', rfl⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
  have hπp : Prime π := hπ.prime
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hnd : ¬π ∣ p' := fun ⟨q, hq⟩ ↦ hπ.not_isUnit (hsq π ⟨q, by rw [hq]; ring⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have step : ∀ B A : K[X], A ^ (m + 2) = π * p' * B ^ (m + 2) →
      ∃ A' B', B = π * B' ∧ A' ^ (m + 2) = π * p' * B' ^ (m + 2) := by
    intro B A hAB
    have hA2 : π ∣ A ^ (m + 2) := by rw [hAB, mul_assoc]; exact dvd_mul_right _ _
    obtain ⟨A', rfl⟩ : π ∣ A := hπp.dvd_of_dvd_pow hA2
    have h1 : π ^ (m + 1) * A' ^ (m + 2) = p' * B ^ (m + 2) :=
      mul_left_cancel₀ hπ0 (by rw [mul_pow] at hAB; linear_combination hAB)
    obtain ⟨B', rfl⟩ : π ∣ B := by
      have h2 : π ∣ p' * B ^ (m + 2) := by
        rw [← h1]; exact Dvd.intro (π ^ m * A' ^ (m + 2)) (by ring)
      exact hπp.dvd_of_dvd_pow ((hπp.dvd_or_dvd h2).resolve_left hnd)
    refine ⟨A', B', rfl, ?_⟩
    have h3 : π ^ (m + 1) * (A' ^ (m + 2) - π * p' * B' ^ (m + 2)) = 0 := by
      rw [mul_pow] at h1; linear_combination h1
    have := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hπ0)
    linear_combination this
  intro d
  induction d with
  | zero =>
    intro B A hB hAB
    by_contra hB0
    obtain ⟨A', B', rfl, -⟩ := step B A hAB
    have hB'0 : B' ≠ 0 := fun h ↦ hB0 (by rw [h, mul_zero])
    have hπd : 0 < π.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hπ)
    rw [natDegree_mul hπ0 hB'0] at hB
    omega
  | succ d ih =>
    intro B A hB hAB
    by_contra hB0
    obtain ⟨A', B', rfl, h'⟩ := step B A hAB
    have hB'0 : B' ≠ 0 := fun h ↦ hB0 (by rw [h, mul_zero])
    have hπd : 0 < π.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hπ)
    rw [natDegree_mul hπ0 hB'0] at hB
    exact hB'0 (ih B' A' (by omega) h')

section Field

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- **A squarefree polynomial that is not constant has no `n`-th root in `ℚ(x)`**, `n ≥ 2`. -/
lemma no_root (x : E) (hx : x′ = 1) (n : ℕ) (hn : 2 ≤ n) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length) (u : E)
    (hu : u ∈ adjoin ℚ ({x} : Set E)) : u ^ n ≠ P x p := by
  intro h
  have htr : Transcendental ℚ x :=
    transcendental_of_deriv_ne_zero hCQ (by rw [hx]; exact one_ne_zero)
  have hinj := transcendental_iff_injective.mp htr
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff ℚ u).mp hu
  have hPp : P x p = aeval x (toPoly p) := rfl
  rw [hPp] at h
  by_cases hs : aeval x s = 0
  · rw [hs, div_zero, zero_pow hn0] at h
    have h0 : toPoly p = 0 := hinj (by rw [← h, map_zero])
    rw [h0] at hdeg
    simp at hdeg
  · have h2 : aeval x (r ^ n) = aeval x (toPoly p * s ^ n) := by
      rw [map_pow, map_mul, map_pow, ← h, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hs)]
    have hs0 := no_pow_poly n hn _ hsq hdeg s.natDegree s r le_rfl (hinj h2)
    exact hs (by rw [hs0, map_zero])

/-- `ℚ(x, y)` is closed under the derivation, `yⁿ = a(x)`. -/
lemma derivClosed_radP (x v : E) (hx : x′ = 1) (n : ℕ) (hn : 0 < n) (p : CPoly ℚ)
    (hv2 : v ^ n = P x p) (hv0 : v ≠ 0) : DerivClosed (Rad2 ℚ x v) := by
  have hxN : x ∈ Rad2 ℚ x v := subset_adjoin ℚ _ (Or.inl rfl)
  have hvN : v ∈ Rad2 ℚ x v := subset_adjoin ℚ _ (Or.inr rfl)
  have hv' : v′ ∈ Rad2 ℚ x v := by
    have h1 : (v ^ n)′ = (P x p)′ := by rw [hv2]
    rw [Derivation.leibniz_pow, P, deriv_aeval_rat x hx] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have hvn : (n : E) * v ^ (n - 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hv0)
    have h2 : v′ = aeval x (derivative (toPoly p)) / ((n : E) * v ^ (n - 1)) := by
      rw [eq_div_iff hvn]
      linear_combination h1
    rw [h2]
    have h3 : aeval x (derivative (toPoly p)) ∈ Rad2 ℚ x v :=
      Algebra.adjoin_le (S := (Rad2 ℚ x v).toSubalgebra)
        (Set.singleton_subset_iff.mpr hxN) (Polynomial.aeval_mem_adjoin_singleton ℚ x)
    have h4 : (n : E) ∈ Rad2 ℚ x v := by simpa using (Rad2 ℚ x v).algebraMap_mem (n : ℚ)
    exact div_mem h3 (mul_mem h4 (pow_mem hvN _))
  have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ({x} ∪ {v}) (by
    rintro w (hw | hw)
    · rw [Set.mem_singleton_iff.mp hw, hx]; exact one_mem _
    · rw [Set.mem_singleton_iff.mp hw]
      exact (le_sup_right : adjoin ℚ ({x} ∪ {v} : Set E) ≤
        ⊥ ⊔ adjoin ℚ ({x} ∪ {v} : Set E)) hv')
  rwa [bot_sup_eq] at h

variable {a : CPoly ℚ} {d : ℚ}

/-- **`κ = √d` is not in `ℚ(x, y)`**, `yᵖ = a(x)`, `p` an odd prime: the degrees `2` and `p`. -/
lemma kappa_notinP (x y κ : E) (hx : x′ = 1) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hy : y ^ p = P x a) (hκ : κ ^ 2 = (d : E))
    (hd : ∀ q : ℚ, q * q ≠ d) (hsq : squarefreeCheck a = true) (hlen : 1 < (trim a).length) :
    κ ∉ Rad2 ℚ x y := by
  intro hmem
  set F : IntermediateField ℚ E := adjoin ℚ ({x} : Set E)
  have hxF : x ∈ F := mem_adjoin_simple_self ℚ x
  have haF : P x a ∈ F := P_mem F x hxF a
  have hdF : (d : E) ∈ F := by
    rw [← eq_ratCast (algebraMap ℚ E)]; exact F.algebraMap_mem d
  set a' : F := ⟨P x a, haF⟩
  set d' : F := ⟨(d : E), hdF⟩
  -- `Xᵖ − a` is irreducible over `F`
  have hirr : Irreducible (X ^ p - C a' : F[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb ↦ ?_
    have hb' : (b : E) ^ p = P x a := by
      have := congrArg (fun z : F ↦ (z : E)) hb
      simpa using this
    exact no_root x hx p hp.two_le a hsq hlen b b.2 hb'
  have hroot : aeval y (X ^ p - C a' : F[X]) = 0 := by
    simp [a', hy]
  have hmon : (X ^ p - C a' : F[X]).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hint : IsIntegral F y := ⟨_, hmon, hroot⟩
  have hmin : minpoly F y = X ^ p - C a' :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hdy : Module.finrank F F⟮y⟯ = p := by
    rw [adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  -- `Xᵖ − d` for `κ`
  have hirr2 : Irreducible (X ^ 2 - C d' : F[X]) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb ↦ ?_
    have hb' : (b : E) ^ 2 = (d : E) := by
      have := congrArg (fun z : F ↦ (z : E)) hb
      simpa using this
    exact nsq_const x hx d hd b b.2 hb'
  have hroot2 : aeval κ (X ^ 2 - C d' : F[X]) = 0 := by
    simp [d', hκ]
  have hmon2 : (X ^ 2 - C d' : F[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hint2 : IsIntegral F κ := ⟨_, hmon2, hroot2⟩
  have hmin2 : minpoly F κ = X ^ 2 - C d' :=
    (minpoly.eq_of_irreducible_of_monic hirr2 hroot2 hmon2).symm
  have hdκ : Module.finrank F F⟮κ⟯ = 2 := by
    rw [adjoin.finrank hint2, hmin2, natDegree_X_pow_sub_C]
  -- `κ ∈ F(y)`
  have hκy : κ ∈ F⟮y⟯ := by
    have h1 : (F⟮y⟯.restrictScalars ℚ : IntermediateField ℚ E) = Rad2 ℚ x y :=
      adjoin_adjoin_left ℚ {x} {y}
    rw [← h1] at hmem
    exact hmem
  have hle : F⟮κ⟯ ≤ F⟮y⟯ := adjoin_simple_le_iff.mpr hκy
  have hdvd := finrank_dvd_of_le_right hle
  rw [hdκ, hdy] at hdvd
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h
  · omega
  · exact hp2 h.symm

set_option maxHeartbeats 1600000 in
-- instances on two nested subfields
/-- **The split**, `yᵖ = a`. -/
theorem split_mainP (x y κ : E) (hx : x′ = 1) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hy : y ^ p = P x a) (hκ : κ ^ 2 = (d : E))
    (hd : ∀ q : ℚ, q * q ≠ d) (hsq : squarefreeCheck a = true) (hlen : 1 < (trim a).length)
    (ha0 : isZero a = false)
    (hgen : ∀ z : E, z ∈ Subfield.closure (({x, y} : Set E) ∪ {c : E | c′ = 0}))
    (f₀ f₁ : E) (h₀ : f₀ ∈ Rad2 ℚ x y) (h₁ : f₁ ∈ Rad2 ℚ x y) :
    HasElementaryIntegral (f₀ + f₁ * κ) ↔ HasElementaryIntegral f₀ ∧ HasElementaryIntegral f₁ := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; ring)
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hκ
    exact hd0 (by exact_mod_cast hκ.symm)
  have hκ' : κ′ = 0 := by
    have h1 : (κ ^ 2)′ = ((d : E))′ := by rw [hκ]
    rw [Derivation.leibniz_pow, Differential.deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h2 : (2 * κ) * κ′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hκ0)
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.ne_zero] at hy
    exact P_ne_zero hCQ x hx a ha0 hy.symm
  have hNc : DerivClosed (Rad2 ℚ x y) := derivClosed_radP x y hx p hp.pos a hy hy0
  set L : IntermediateField ℚ E := adjoin ℚ ({x, y, κ} : Set E) with hL
  have hxL : x ∈ L := subset_adjoin ℚ _ (Or.inl rfl)
  have hyL : y ∈ L := subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
  have hκL : κ ∈ L := subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have hNL : Rad2 ℚ x y ≤ L := by
    rw [adjoin_le_iff]
    rintro t (ht | ht)
    · rw [Set.mem_singleton_iff.mp ht]; exact hxL
    · rw [Set.mem_singleton_iff.mp ht]; exact hyL
  have hLc : DerivClosed L := by
    have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ({x, y, κ} : Set E) (by
      rintro w (rfl | rfl | rfl)
      · rw [hx]; exact one_mem _
      · exact (le_sup_right : L ≤ ⊥ ⊔ L) (hNL (hNc w (subset_adjoin ℚ _ (Or.inr rfl))))
      · rw [hκ']; exact zero_mem _)
    rwa [bot_sup_eq] at h
  letI : Differential L := differentialOfDerivClosed hLc
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  set xL : L := ⟨x, hxL⟩
  set yL : L := ⟨y, hyL⟩
  set κL : L := ⟨κ, hκL⟩
  have hxL' : xL′ = 1 := Subtype.ext hx
  have hyL2 : yL ^ p = P xL a := by
    apply Subtype.ext
    have h1 : ((P xL a : L) : E) = P x a := P_map L.val xL a
    rw [h1, ← hy]
    exact SubmonoidClass.coe_pow yL p
  have hκL2 : κL ^ 2 = (d : L) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hκ.trans (map_ratCast L.val d).symm
  have hyL0 : yL ≠ 0 := fun h0 ↦ hy0 (congrArg Subtype.val h0)
  have hNLc : DerivClosed (Rad2 ℚ xL yL) := derivClosed_radP xL yL hxL' p hp.pos a hyL2 hyL0
  letI : Differential (Rad2 ℚ xL yL) := differentialOfDerivClosed hNLc
  haveI : CharZero (Rad2 ℚ xL yL) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (Rad2 ℚ xL yL)).injective
  have hny : κL ∉ Rad2 ℚ xL yL :=
    kappa_notinP xL yL κL hxL' p hp hp2 hyL2 hκL2 hd hsq hlen
  have hy2 : κL ^ 2 ∈ Rad2 ℚ xL yL := by
    rw [hκL2, ← eq_ratCast (algebraMap ℚ L)]; exact (Rad2 ℚ xL yL).algebraMap_mem d
  have hgenL : ∀ z : L,
      z ∈ Subfield.closure (Set.range (algebraMap (Rad2 ℚ xL yL) L) ∪ {κL}) := fun z ↦
    gen_closure (Rad2 ℚ xL yL) κL ({xL, yL, κL}) (by
      rintro s (hs | hs | hs)
      · left; rw [hs]; exact subset_adjoin ℚ _ (Or.inl rfl)
      · left; rw [hs]; exact subset_adjoin ℚ _ (Or.inr rfl)
      · right; exact hs) z (mem_adjoin_sub3 L x y κ hxL hyL hκL z (by
        rw [← hL]; exact z.2))
  have hf₀ : (⟨f₀, hNL h₀⟩ : L) ∈ Rad2 ℚ xL yL := mem_adjoin_sub L x y hxL hyL _ h₀
  have hf₁ : (⟨f₁, hNL h₁⟩ : L) ∈ Rad2 ℚ xL yL := mem_adjoin_sub L x y hxL hyL _ h₁
  set u : Rad2 ℚ xL yL := ⟨⟨f₀, hNL h₀⟩, hf₀⟩
  set v : Rad2 ℚ xL yL := ⟨⟨f₁, hNL h₁⟩, hf₁⟩
  have hsplit := split_sub (Rad2 ℚ xL yL) hNLc κL hy2 hny hgenL u v
  have hcE : ∀ S : Set E, ({x, y} : Set E) ⊆ S →
      ∀ z : E, z ∈ Subfield.closure (S ∪ {c : E | c′ = 0}) := fun S hS z ↦
    Subfield.closure_mono (Set.union_subset_union_left _ hS) (hgen z)
  let jL : L →+* E := L.val.toRingHom
  have hjL : ∀ w : L, (jL w)′ = jL w′ := fun _ ↦ rfl
  have hgL : ∀ z : E, z ∈ Subfield.closure (Set.range jL ∪ {c : E | c′ = 0}) :=
    hcE _ (by
      rintro t (rfl | rfl)
      · exact ⟨xL, rfl⟩
      · exact ⟨yL, rfl⟩)
  let jN : Rad2 ℚ xL yL →+* E := jL.comp (algebraMap (Rad2 ℚ xL yL) L)
  have hjN : ∀ w : Rad2 ℚ xL yL, (jN w)′ = jN w′ := fun _ ↦ rfl
  have hgN : ∀ z : E, z ∈ Subfield.closure (Set.range jN ∪ {c : E | c′ = 0}) :=
    hcE _ (by
      rintro t (rfl | rfl)
      · exact ⟨⟨xL, subset_adjoin ℚ _ (Or.inl rfl)⟩, rfl⟩
      · exact ⟨⟨yL, subset_adjoin ℚ _ (Or.inr rfl)⟩, rfl⟩)
  have mL := hasElementaryIntegral_map_iff jL hjL hgL
  have mN := hasElementaryIntegral_map_iff jN hjN hgN
  have e0 : f₀ + f₁ * κ = jL ((u : L) + (v : L) * κL) := rfl
  have e1 : f₀ = jN u := rfl
  have e2 : f₁ = jL (v : L) := rfl
  have hκL' : κL′ = 0 := Subtype.ext hκ'
  have hκL0 : κL ≠ 0 := fun h0 ↦ hκ0 (congrArg Subtype.val h0)
  have hvk : HasElementaryIntegral ((v : L) * κL) ↔ HasElementaryIntegral (v : L) := by
    constructor
    · intro h
      have := h.const_mul κL⁻¹ (by rw [Derivation.leibniz_inv, hκL', smul_zero])
      rwa [mul_comm, mul_assoc, mul_inv_cancel₀ hκL0, mul_one] at this
    · intro h
      have := h.const_mul κL hκL'
      rwa [mul_comm] at this
  rw [e0, mL, hsplit, hvk, e1, e2, mN, mL]

end Field

end Uni.CSP

namespace Uni

open UE Curves.MT.Front Biquad CPoly

attribute [local instance] CS.instDiffQ CS.instDiffAlgQ

/-! ### The syntactic split `e = e₀ + κ e₁` -/

/-- `e` read as `e₀ + κ e₁`, `κ` the node `k` with `κ² = d`; `none` when `k` occurs inside
another node. -/
def kspl (k : UE) (d : ℚ) : UE → Option (UE × UE)
  | .x => some (.x, .cst 0)
  | .cst q => some (.cst q, .cst 0)
  | .add a b => (kspl k d a).bind fun ra ↦ (kspl k d b).map fun rb ↦
      (.add ra.1 rb.1, .add ra.2 rb.2)
  | .neg a => (kspl k d a).map fun ra ↦ (.neg ra.1, .neg ra.2)
  | .mul a b => (kspl k d a).bind fun ra ↦ (kspl k d b).map fun rb ↦
      (.add (.mul ra.1 rb.1) (.mul (.cst d) (.mul ra.2 rb.2)),
        .add (.mul ra.1 rb.2) (.mul ra.2 rb.1))
  | .inv a => (kspl k d a).map fun ra ↦
      let nr := UE.add (.mul ra.1 ra.1) (.neg (.mul (.cst d) (.mul ra.2 ra.2)))
      (.mul ra.1 (.inv nr), .neg (.mul ra.2 (.inv nr)))
  | .root n a => if UE.root n a = k then some (.cst 0, .cst 1)
      else if k ∈ (UE.root n a).nodes then none else some (.root n a, .cst 0)
  | .exp a => if k ∈ (UE.exp a).nodes then none else some (.exp a, .cst 0)
  | .log a => if k ∈ (UE.log a).nodes then none else some (.log a, .cst 0)
  | .atan a => if k ∈ (UE.atan a).nodes then none else some (.atan a, .cst 0)

section Kspl

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

/-- The inverse through the norm. -/
lemma inv_norm (N : Subfield E) (κ : E) (d : ℚ) (hκ : κ ^ 2 = (d : E)) (hκN : κ ∉ N)
    (a₀ a₁ : E) (h₀ : a₀ ∈ N) (h₁ : a₁ ∈ N) :
    (a₀ + κ * a₁)⁻¹ = a₀ * (a₀ * a₀ + -((d : E) * (a₁ * a₁)))⁻¹ +
      κ * -(a₁ * (a₀ * a₀ + -((d : E) * (a₁ * a₁)))⁻¹) := by
  have hn : (a₀ + κ * a₁) * (a₀ - κ * a₁) = a₀ * a₀ + -((d : E) * (a₁ * a₁)) := by
    rw [← hκ]; ring
  by_cases hN : a₀ * a₀ + -((d : E) * (a₁ * a₁)) = 0
  · rw [hN] at hn ⊢
    have ha1 : a₁ = 0 := by
      by_contra h1
      rcases mul_eq_zero.mp hn with h | h
      · exact hκN (by
          have : κ = -a₀ / a₁ := by field_simp; linear_combination h
          rw [this]; exact div_mem (neg_mem h₀) h₁)
      · exact hκN (by
          have : κ = a₀ / a₁ := by field_simp; linear_combination -h
          rw [this]; exact div_mem h₀ h₁)
    have ha0 : a₀ = 0 := by
      rw [ha1] at hN; simpa using hN
    simp [ha0, ha1]
  · have hne : a₀ + κ * a₁ ≠ 0 := fun h0 ↦ hN (by rw [← hn, h0, zero_mul])
    have hne2 : a₀ - κ * a₁ ≠ 0 := fun h0 ↦ hN (by rw [← hn, h0, mul_zero])
    have e1 : a₀ * (a₀ * a₀ + -((d : E) * (a₁ * a₁)))⁻¹ +
        κ * -(a₁ * (a₀ * a₀ + -((d : E) * (a₁ * a₁)))⁻¹) =
        (a₀ - κ * a₁) * (a₀ * a₀ + -((d : E) * (a₁ * a₁)))⁻¹ := by ring
    rw [e1, ← hn]
    field_simp

lemma kspl_spec (k : UE) (d : ℚ) (N : Subfield E) (hxN : x ∈ N) (hκ : ρ k ^ 2 = (d : E))
    (hκN : ρ k ∉ N) :
    ∀ (e e₀ e₁ : UE), kspl k d e = some (e₀, e₁) → (∀ t ∈ e.nodes, t ≠ k → ρ t ∈ N) →
      UE.val x ρ e = UE.val x ρ e₀ + ρ k * UE.val x ρ e₁ ∧ UE.val x ρ e₀ ∈ N ∧
        UE.val x ρ e₁ ∈ N ∧ (∀ t ∈ e₀.nodes, t ∈ e.nodes ∧ t ≠ k) ∧
        (∀ t ∈ e₁.nodes, t ∈ e.nodes ∧ t ≠ k) := by
  intro e
  induction e with
  | x =>
    intro e₀ e₁ h _
    simp only [kspl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [UE.val], hxN, by simp [UE.val], by simp [UE.nodes], by simp [UE.nodes]⟩
  | cst q =>
    intro e₀ e₁ h _
    simp only [kspl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [UE.val], ?_, by simp [UE.val], by simp [UE.nodes], by simp [UE.nodes]⟩
    simpa [UE.val] using SubfieldClass.ratCast_mem N q
  | add a b iha ihb =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨va, a0, a1, na0, na1⟩ := iha ra.1 ra.2 hra (fun t ht ↦ hN t (by simp [UE.nodes, ht]))
    obtain ⟨vb, b0, b1, nb0, nb1⟩ := ihb rb.1 rb.2 hrb (fun t ht ↦ hN t (by simp [UE.nodes, ht]))
    refine ⟨by simp only [UE.val]; rw [va, vb]; ring, by simp only [UE.val]; exact add_mem a0 b0,
      by simp only [UE.val]; exact add_mem a1 b1, ?_, ?_⟩
    · intro t ht
      simp only [UE.nodes, List.mem_append] at ht ⊢
      rcases ht with ht | ht
      · exact ⟨Or.inl (na0 t ht).1, (na0 t ht).2⟩
      · exact ⟨Or.inr (nb0 t ht).1, (nb0 t ht).2⟩
    · intro t ht
      simp only [UE.nodes, List.mem_append] at ht ⊢
      rcases ht with ht | ht
      · exact ⟨Or.inl (na1 t ht).1, (na1 t ht).2⟩
      · exact ⟨Or.inr (nb1 t ht).1, (nb1 t ht).2⟩
  | mul a b iha ihb =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rb, hrb, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨va, a0, a1, na0, na1⟩ := iha ra.1 ra.2 hra (fun t ht ↦ hN t (by simp [UE.nodes, ht]))
    obtain ⟨vb, b0, b1, nb0, nb1⟩ := ihb rb.1 rb.2 hrb (fun t ht ↦ hN t (by simp [UE.nodes, ht]))
    have hdN : ((d : ℚ) : E) ∈ N := SubfieldClass.ratCast_mem N d
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [UE.val]; rw [va, vb]
      linear_combination (UE.val x ρ ra.2 * UE.val x ρ rb.2) * hκ
    · simp only [UE.val]
      exact add_mem (mul_mem a0 b0) (mul_mem hdN (mul_mem a1 b1))
    · simp only [UE.val]
      exact add_mem (mul_mem a0 b1) (mul_mem a1 b0)
    · intro t ht
      simp only [UE.nodes, List.mem_append, List.nil_append] at ht ⊢
      rcases ht with h | h <;> (try rcases h with h | h) <;> (try rcases h with h | h) <;>
        (try rcases h with h | h) <;>
        first
        | exact na0 t h | exact na1 t h
        | exact ⟨Or.inl (na0 t h).1, (na0 t h).2⟩ | exact ⟨Or.inr (nb0 t h).1, (nb0 t h).2⟩
        | exact ⟨Or.inl (na1 t h).1, (na1 t h).2⟩ | exact ⟨Or.inr (nb1 t h).1, (nb1 t h).2⟩
        | simp at h
    · intro t ht
      simp only [UE.nodes, List.mem_append] at ht ⊢
      rcases ht with h | h <;> (try rcases h with h | h) <;> (try rcases h with h | h) <;>
        (try rcases h with h | h) <;>
        first
        | exact na0 t h | exact na1 t h
        | exact ⟨Or.inl (na0 t h).1, (na0 t h).2⟩ | exact ⟨Or.inr (nb0 t h).1, (nb0 t h).2⟩
        | exact ⟨Or.inl (na1 t h).1, (na1 t h).2⟩ | exact ⟨Or.inr (nb1 t h).1, (nb1 t h).2⟩
        | simp at h
  | neg a iha =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨va, a0, a1, na0, na1⟩ := iha ra.1 ra.2 hra (fun t ht ↦ hN t (by simpa [UE.nodes] using ht))
    refine ⟨by simp only [UE.val]; rw [va]; ring, by simp only [UE.val]; exact neg_mem a0,
      by simp only [UE.val]; exact neg_mem a1, ?_, ?_⟩
    · intro t ht; simp only [UE.nodes] at ht ⊢; exact na0 t ht
    · intro t ht; simp only [UE.nodes] at ht ⊢; exact na1 t ht
  | inv a iha =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    obtain ⟨ra, hra, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨va, a0, a1, na0, na1⟩ := iha ra.1 ra.2 hra (fun t ht ↦ hN t (by simpa [UE.nodes] using ht))
    have hdN : ((d : ℚ) : E) ∈ N := SubfieldClass.ratCast_mem N d
    have hnr : UE.val x ρ ra.1 * UE.val x ρ ra.1 + -((d : E) * (UE.val x ρ ra.2 * UE.val x ρ ra.2))
        ∈ N := add_mem (mul_mem a0 a0) (neg_mem (mul_mem hdN (mul_mem a1 a1)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [UE.val]; rw [va]
      exact inv_norm N (ρ k) d hκ hκN _ _ a0 a1
    · simp only [UE.val]; exact mul_mem a0 (inv_mem hnr)
    · simp only [UE.val]; exact neg_mem (mul_mem a1 (inv_mem hnr))
    · intro t ht
      simp only [UE.nodes, List.mem_append, List.nil_append] at ht ⊢
      rcases ht with h | h <;> (try rcases h with h | h) <;> (try rcases h with h | h) <;>
        (try rcases h with h | h) <;>
        first
        | exact na0 t h | exact na1 t h
        | simp at h
    · intro t ht
      simp only [UE.nodes, List.mem_append, List.nil_append] at ht ⊢
      rcases ht with h | h <;> (try rcases h with h | h) <;> (try rcases h with h | h) <;>
        (try rcases h with h | h) <;>
        first
        | exact na0 t h | exact na1 t h
        | simp at h
  | root n a _ =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [UE.val, h1], by simp [UE.val], by simpa [UE.val] using one_mem N,
        by simp [UE.nodes], by simp [UE.nodes]⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hm : UE.root n a ∈ (UE.root n a).nodes := by simp [UE.nodes]
      refine ⟨by simp [UE.val], by simpa [UE.val] using hN _ hm h1, by simp [UE.val], ?_,
        by simp [UE.nodes]⟩
      intro t ht
      refine ⟨ht, fun htk ↦ h2 (htk ▸ ht)⟩
  | exp a _ =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    split_ifs at h with h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm : UE.exp a ∈ (UE.exp a).nodes := by simp [UE.nodes]
    refine ⟨by simp [UE.val], by simpa [UE.val] using hN _ hm (fun h ↦ h2 (h ▸ hm)),
      by simp [UE.val], fun t ht ↦ ⟨ht, fun htk ↦ h2 (htk ▸ ht)⟩, by simp [UE.nodes]⟩
  | log a _ =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    split_ifs at h with h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm : UE.log a ∈ (UE.log a).nodes := by simp [UE.nodes]
    refine ⟨by simp [UE.val], by simpa [UE.val] using hN _ hm (fun h ↦ h2 (h ▸ hm)),
      by simp [UE.val], fun t ht ↦ ⟨ht, fun htk ↦ h2 (htk ▸ ht)⟩, by simp [UE.nodes]⟩
  | atan a _ =>
    intro e₀ e₁ h hN
    simp only [kspl] at h
    split_ifs at h with h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm : UE.atan a ∈ (UE.atan a).nodes := by simp [UE.nodes]
    refine ⟨by simp [UE.val], by simpa [UE.val] using hN _ hm (fun h ↦ h2 (h ▸ hm)),
      by simp [UE.val], fun t ht ↦ ⟨ht, fun htk ↦ h2 (htk ▸ ht)⟩, by simp [UE.nodes]⟩

end Kspl

/-! ### The decision -/

/-- The candidate root `root p A` (`p ≥ 3`) and constant `root 2 C` (untrusted). -/
def cspFind (e : UE) : Option (ℕ × UE × CPoly ℚ × UE × ℚ) := do
  let pA ← e.nodes.findSome? fun t ↦ match t with
    | .root p A => if 3 ≤ p && (polyOf A).isSome && !(akcC A) then some (p, A) else none
    | _ => none
  let Cd ← e.nodes.findSome? fun t ↦ match t with
    | .root 2 C => if akcC C then
        match polyOf C with
        | some [d] => some (C, d)
        | _ => none
      else none
    | _ => none
  let a ← polyOf pA.2
  pure (pA.1, pA.2, a, Cd.1, Cd.2)

/-- The checks of the class. -/
def cspOK (e : UE) (p : ℕ) (A : UE) (a : CPoly ℚ) (C : UE) (d : ℚ) : Bool :=
  decide (Nat.Prime p) && p != 2 && polyOf A == some a && polyOf C == some [d] &&
    decide (UE.root p A ∈ e.nodes) && decide (UE.root 2 C ∈ e.nodes) &&
    e.nodes.all (fun t ↦ t == UE.root p A || t == UE.root 2 C) &&
    squarefreeCheck a && decide (1 < (trim a).length) && isZero a == false &&
    !(Rat.sqrt d * Rat.sqrt d == d)

/-- A part padded with `0 · y`. -/
def cspPad (p : ℕ) (A f : UE) : UE := .add f (.mul (.cst 0) (.root p A))

/-- No `x` outside the nodes. -/
def cspXFree : UE → Bool
  | .x => false
  | .cst _ => true
  | .add a b => cspXFree a && cspXFree b
  | .mul a b => cspXFree a && cspXFree b
  | .neg a => cspXFree a
  | .inv a => cspXFree a
  | _ => true

/-- **The gate** (untrusted): every denominator is a product of nodes and constants (no pole at
a finite `x` outside the branch points: `uDecideX` ran over 40 s on `1/((x − √2)∛(x³ + 1))`);
in `csDecideP` also a radicand of degree at most `2` or a binomial (`x ∛(x³ + x + 1)` alone
takes 8 s). -/
def cspGate : UE → Bool
  | .add a b => cspGate a && cspGate b
  | .mul a b => cspGate a && cspGate b
  | .neg a => cspGate a
  | .inv a => cspXFree a
  | _ => true

/-- **The decision through the split `e₀ + √d e₁`**, `y = ᵖ√a`. -/
def csDecideP (D : UE → Option Bool) (e : UE) : Option Bool :=
  (cspFind e).bind fun q ↦
    if (cspGate e && (decide ((trim q.2.2.1).length ≤ 3) ||
          decide ((q.2.2.1.filter (· ≠ 0)).length ≤ 2))) &&
        cspOK e q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 then
      (kspl (.root 2 q.2.2.2.1) q.2.2.2.2 e).bind fun r ↦
        csComb (D (cspPad q.1 q.2.1 r.1)) fun _ ↦ D (cspPad q.1 q.2.1 r.2)
    else none

/-- **`csDecideP` is correct** whenever `D` is. -/
theorem csDecideP_ok (D : UE → Option Bool) (hD : UOK D) : UOK (csDecideP D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold csDecideP at h
  obtain ⟨⟨p, A, a, C, d⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split_ifs at h with hok
  rw [Bool.and_eq_true] at hok
  replace hok := hok.2
  obtain ⟨⟨e₀, e₁⟩, hsp, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [cspOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hp2⟩, hA⟩, hC'⟩, hrA⟩, hrd⟩, hall⟩, hsq⟩, hlen⟩, ha0⟩, hdq⟩ := hok
  have hd : ∀ q : ℚ, q * q ≠ d := fun q hq ↦ hdq ((Rat.exists_mul_self d).mp ⟨q, hq⟩)
  have hAn := polyOf_nodes_nil A a hA
  set y := ρ (.root p A)
  set κ := ρ (.root 2 C)
  have hy : y ^ p = P x a := by
    rw [← polyOf_val x ρ A a hA]; exact hR.1 p A hrA
  have hκ : κ ^ 2 = (d : F') := by
    rw [← P_cst x d, ← polyOf_val x ρ C [d] hC']; exact hR.1 2 C hrd
  have hd0 : d ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; ring)
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hκ
    exact hd0 (by exact_mod_cast hκ.symm)
  have hκ' : κ′ = 0 := by
    have h1 : (κ ^ 2)′ = ((d : F'))′ := by rw [hκ]
    rw [Derivation.leibniz_pow, Differential.deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h2 : (2 * κ) * κ′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hκ0)
  have hκc : κ ∈ Set.range (algebraMap K' F') := hconst κ hκ'
  -- `κ ∉ ℚ(x, y)` and the syntactic split
  have hnot : κ ∉ Rad2 ℚ x y := CSP.kappa_notinP x y κ hx p hp hp2 hy hκ hd hsq hlen
  have hxN : x ∈ Rad2 ℚ x y := subset_adjoin ℚ _ (Or.inl rfl)
  have hyN : y ∈ Rad2 ℚ x y := subset_adjoin ℚ _ (Or.inr rfl)
  have hnode : ∀ t ∈ e.nodes, t = .root p A ∨ t = .root 2 C := fun t ht ↦ by
    have := hall t ht
    simpa using this
  obtain ⟨hval, h0N, h1N, hn0, hn1⟩ := kspl_spec x ρ (.root 2 C) d (Rad2 ℚ x y).toSubfield hxN hκ
    hnot e e₀ e₁ hsp (fun t ht htk ↦ by
      rcases hnode t ht with rfl | rfl
      · exact hyN
      · exact absurd rfl htk)
  -- the field is generated by `x`, `y` and constants
  have hgen : ∀ w : F', w ∈ Subfield.closure (({x, y} : Set F') ∪ {c : F' | c′ = 0}) := by
    intro w
    have hw : w ∈ Subfield.closure (Set.range (algebraMap K' F') ∪
        insert x (ρ '' {t | t ∈ e.nodes})) := hG w
    refine Subfield.closure_le.mpr ?_ hw
    rintro s (⟨k, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (by
        change (algebraMap K' F' k)′ = 0
        rw [deriv_algebraMap, hC, map_zero]))
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnode t ht with rfl | rfl
      · exact Subfield.subset_closure (Or.inl (Or.inr rfl))
      · exact Subfield.subset_closure (Or.inr hκ')
  have key := CSP.split_mainP x y κ hx p hp hp2 hy hκ hd hsq hlen ha0 hgen _ _ h0N h1N
  rw [hval, mul_comm κ, key]
  -- the two decisions
  have hpart : ∀ f : UE, (∀ t ∈ f.nodes, t ∈ e.nodes ∧ t ≠ .root 2 C) → ∀ b,
      D (cspPad p A f) = some b → (b = true ↔ HasElementaryIntegral (UE.val x ρ f)) := by
    intro f hf b hb
    have hpn : ∀ t ∈ (cspPad p A f).nodes, t = .root p A := by
      intro t ht
      simp only [cspPad, UE.nodes, List.mem_append, List.nil_append, hAn] at ht
      rcases ht with ht | ht
      · obtain ⟨h1, h2⟩ := hf t ht
        exact (hnode t h1).resolve_right h2
      · simpa using ht
    have hval' : UE.val x ρ (cspPad p A f) = UE.val x ρ f := by simp [cspPad, UE.val]
    rw [← hval']
    refine hD _ b hb K' F' hC hconst x ρ hx ?_ ?_
    · exact realizes_mono (fun t ht ↦ by rw [hpn t ht]; exact hrA) hR
    · intro w
      have hw := hG w
      refine (adjoin_le_iff.mpr ?_) hw
      rintro s (rfl | ⟨t, ht, rfl⟩)
      · exact subset_adjoin K' _ (Set.mem_insert _ _)
      · rcases hnode t ht with rfl | rfl
        · exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨_, by simp [cspPad, UE.nodes, hAn], rfl⟩)
        · obtain ⟨k, hk⟩ := hκc
          have hk' : ρ (.root 2 C) = algebraMap K' F' k := hk.symm
          rw [hk']; exact IntermediateField.algebraMap_mem _ k
  exact csComb_spec _ _ _ _ ans h (hpart _ hn0) (hpart _ hn1)

end Uni

namespace Uni

/-- **The routes for algebraic constants outside the radicals** (`acsDecideN`), then the split
beside a root of odd prime order (`csDecideP` on `uDecideX`). -/
def acsDecideP (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr (acsDecideN search cert) (csDecideP (uDecideX search cert))

/-- **`acsDecideP` is correct**, for every search and every certificate function. -/
theorem acsDecideP_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (acsDecideP search cert) :=
  uOr_ok _ _ (acsDecideN_ok search cert) (csDecideP_ok _ (akzUX_ok search cert))

end Uni
