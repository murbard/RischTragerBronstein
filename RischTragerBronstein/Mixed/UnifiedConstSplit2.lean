import RischTragerBronstein.Mixed.UnifiedConstPrim
import RischTragerBronstein.Mixed.UnifiedCheb
import RischTragerBronstein.Mixed.UnifiedKK
import RischTragerBronstein.Mixed.UnifiedTrigN

/-!
# The split by conjugation over any differential subfield: two constants, a fourth root

* `CS2.split_gen`: `N` an intermediate field over `ℚ` closed under the derivation, `E` generated
  by `N` and constants, `κ² = d` (`d ∈ ℚ` not a square), `κ ∉ N`: for `f₀, f₁ ∈ N`,
  `∫ (f₀ + f₁ κ)` is elementary iff `∫ f₀` and `∫ f₁` are. The proof of `CS.split_main` with
  `N` abstract: `L = N(κ)` inside `E`, `N` restricted to `L` (`IntermediateField.restrict`).
* `CS2.kappa_notin3`: `κ = √d ∉ ℚ(x, y, κ₂)`, `y² = a(x)`, `κ₂ = √d₂`, when `d`, `d₂`, `d d₂`
  are not squares in `ℚ` and `a`, `d a`, `d₂ a`, `d d₂ a` are squarefree and not constant
  (`indep_aux` twice: over `ℚ(x)` for `ℚ(x, κ₂)`, then over `ℚ(x, κ₂)` for `y`).
* `CS2.kappa_notin4`: `κ ∉ ℚ(x, y)`, `y⁴ = a(x)`: `ℚ(x, y) = ℚ(x, z)(y)`, `z = y²`; `d` and `z`
  have no square root in `ℚ(x, z)` (`d z` neither: `(s + t z)² = c z` gives `(s/t)² = −a`).
* Deciders: `cs2Decide D` (**`cs2Decide_ok`**: `√2 x/√(x³ + 1) + √3/√(x³ + 1)`,
  `(x + √2 + √3)/√(x³ + 1)`), `cs4Decide D` (**`cs4Decide_ok`**: `(x + √2)/∜(x⁴ + 1)`), the parts
  of the syntactic split `kspl` padded with `0 · y` and decided by `D`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.CS2

open Curves.MT.Front Biquad CPoly Uni.CS

attribute [local instance] Uni.CS.instDiffQ Uni.CS.instDiffAlgQ

section Field

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- A constant square root of a non-square rational number. -/
lemma kappa_const (κ : E) (d : ℚ) (hκ : κ ^ 2 = (d : E)) (hd : ∀ q : ℚ, q * q ≠ d) :
    κ ≠ 0 ∧ κ′ = 0 := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; ring)
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hκ
    exact hd0 (by exact_mod_cast hκ.symm)
  refine ⟨hκ0, ?_⟩
  have h1 : (κ ^ 2)′ = ((d : E))′ := by rw [hκ]
  rw [Derivation.leibniz_pow, Differential.deriv_ratCast_L] at h1
  simp only [smul_eq_mul, nsmul_eq_mul] at h1
  have h2 : (2 * κ) * κ′ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hκ0)

set_option maxHeartbeats 1600000 in
-- instances on two nested subfields
/-- **The split over any differential subfield** `N` (over `ℚ`) with `κ ∉ N`. -/
theorem split_gen (N : IntermediateField ℚ E) (hNc : DerivClosed N) (κ : E) (d : ℚ)
    (hκ : κ ^ 2 = (d : E)) (hd : ∀ q : ℚ, q * q ≠ d) (hnot : κ ∉ N)
    (hgen : ∀ z : E, z ∈ Subfield.closure ((N : Set E) ∪ {c : E | c′ = 0}))
    (f₀ f₁ : E) (h₀ : f₀ ∈ N) (h₁ : f₁ ∈ N) :
    HasElementaryIntegral (f₀ + f₁ * κ) ↔ HasElementaryIntegral f₀ ∧ HasElementaryIntegral f₁ := by
  obtain ⟨hκ0, hκ'⟩ := kappa_const κ d hκ hd
  set L : IntermediateField ℚ E := adjoin ℚ ((N : Set E) ∪ {κ}) with hL
  have hNL : N ≤ L := fun z hz ↦ subset_adjoin ℚ _ (Or.inl hz)
  have hκL : κ ∈ L := subset_adjoin ℚ _ (Or.inr rfl)
  have hLc : DerivClosed L := by
    have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ((N : Set E) ∪ {κ}) (by
      rintro w (hw | hw)
      · exact (le_sup_right : L ≤ ⊥ ⊔ L) (hNL (hNc w hw))
      · rw [Set.mem_singleton_iff.mp hw, hκ']; exact zero_mem _)
    rwa [bot_sup_eq] at h
  letI : Differential L := differentialOfDerivClosed hLc
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  set NL : IntermediateField ℚ L := IntermediateField.restrict hNL with hNLdef
  have hmemNL : ∀ z : L, z ∈ NL ↔ (z : E) ∈ N := fun z ↦ IntermediateField.mem_restrict hNL z
  have hNLc : DerivClosed NL := fun z hz ↦ (hmemNL _).mpr (hNc _ ((hmemNL z).mp hz))
  letI : Differential NL := differentialOfDerivClosed hNLc
  haveI : CharZero NL := charZero_of_injective_algebraMap (algebraMap ℚ NL).injective
  set κL : L := ⟨κ, hκL⟩ with hκLdef
  have hny : κL ∉ NL := fun h ↦ hnot ((hmemNL κL).mp h)
  have hy2 : κL ^ 2 ∈ NL := by
    rw [hmemNL, SubmonoidClass.coe_pow]
    change κ ^ 2 ∈ N
    rw [hκ, ← eq_ratCast (algebraMap ℚ E)]
    exact N.algebraMap_mem d
  have hgenL : ∀ z : L, z ∈ Subfield.closure (Set.range (algebraMap NL L) ∪ {κL}) := by
    intro z
    set T : Subfield L := Subfield.closure (Set.range (algebraMap NL L) ∪ {κL})
    have hz : (z : E) ∈ Subfield.closure (Set.range (algebraMap ℚ E) ∪ ((N : Set E) ∪ {κ})) :=
      z.2
    have hle : Subfield.closure (Set.range (algebraMap ℚ E) ∪ ((N : Set E) ∪ {κ})) ≤
        T.map L.val.toRingHom := by
      refine Subfield.closure_le.mpr ?_
      rintro w (⟨q, rfl⟩ | hw | hw)
      · refine Subfield.mem_map.mpr ⟨algebraMap ℚ L q, ?_, ?_⟩
        · rw [eq_ratCast]; exact SubfieldClass.ratCast_mem T q
        · simp
      · exact Subfield.mem_map.mpr ⟨⟨w, hNL hw⟩,
          Subfield.subset_closure (Or.inl ⟨⟨⟨w, hNL hw⟩, (hmemNL _).mpr hw⟩, rfl⟩), rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact Subfield.mem_map.mpr ⟨κL, Subfield.subset_closure (Or.inr rfl), rfl⟩
    obtain ⟨t, ht, htz⟩ := Subfield.mem_map.mp (hle hz)
    have : t = z := Subtype.ext htz
    rwa [← this]
  set u : NL := ⟨⟨f₀, hNL h₀⟩, (hmemNL _).mpr h₀⟩
  set v : NL := ⟨⟨f₁, hNL h₁⟩, (hmemNL _).mpr h₁⟩
  have hsplit := split_sub NL hNLc κL hy2 hny hgenL u v
  let jL : L →+* E := L.val.toRingHom
  have hjL : ∀ w : L, (jL w)′ = jL w′ := fun _ ↦ rfl
  have hsL : (N : Set E) ⊆ Set.range jL := fun w hw ↦ ⟨⟨w, hNL hw⟩, rfl⟩
  have hgL : ∀ z : E, z ∈ Subfield.closure (Set.range jL ∪ {c : E | c′ = 0}) := fun z ↦
    Subfield.closure_mono (Set.union_subset_union_left _ hsL) (hgen z)
  let jN : NL →+* E := jL.comp (algebraMap NL L)
  have hjN : ∀ w : NL, (jN w)′ = jN w′ := fun _ ↦ rfl
  have hsN : (N : Set E) ⊆ Set.range jN := fun w hw ↦ ⟨⟨⟨w, hNL hw⟩, (hmemNL _).mpr hw⟩, rfl⟩
  have hgN : ∀ z : E, z ∈ Subfield.closure (Set.range jN ∪ {c : E | c′ = 0}) := fun z ↦
    Subfield.closure_mono (Set.union_subset_union_left _ hsN) (hgen z)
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

/-- A square root of `c` cannot come from adjoining `κ₂` (`indep_aux`). -/
lemma nsq_up (N₀ : IntermediateField ℚ E) (κ₂ : E) (hB : κ₂ ^ 2 ∈ N₀)
    (h2 : ∀ w ∈ N₀, w ^ 2 ≠ κ₂ ^ 2) (c : E) (hc : c ∈ N₀) (h1 : ∀ w ∈ N₀, w ^ 2 ≠ c)
    (h3 : ∀ w ∈ N₀, w ^ 2 ≠ c * κ₂ ^ 2) (u : E)
    (hu : u ∈ Subfield.closure (Set.range (algebraMap N₀ E) ∪ {κ₂})) : u ^ 2 ≠ c := fun h ↦
  indep_aux N₀ u κ₂ (by rw [h]; exact hc) hB (by rw [h]; exact h1) h2 (by rw [h]; exact h3) hu

variable {a : CPoly ℚ}

/-- The facts over `ℚ(x)` for a constant multiple `c a` of the radicand. -/
lemma no_sqrt_smul (x : E) (hx : x′ = 1) (c : ℚ) (hsq : squarefreeCheck (CPoly.smul c a) = true)
    (hlen : 1 < (trim (CPoly.smul c a)).length) (w : E) (hw : w ∈ adjoin ℚ ({x} : Set E)) :
    w ^ 2 ≠ (c : E) * P x a := by
  rw [← P_smul]; exact no_sqrt hCQ x hx _ hsq hlen w hw

/-- **`κ = √d` is not in `ℚ(x, y, κ₂)`**, `y² = a`, `κ₂ = √d₂`. -/
lemma kappa_notin3 (x y κ₂ κ : E) (hx : x′ = 1) (d d₂ : ℚ) (hy : y ^ 2 = P x a)
    (hκ₂ : κ₂ ^ 2 = (d₂ : E)) (hκ : κ ^ 2 = (d : E))
    (hd : ∀ q : ℚ, q * q ≠ d) (hd₂ : ∀ q : ℚ, q * q ≠ d₂) (hdd : ∀ q : ℚ, q * q ≠ d * d₂)
    (hs1 : squarefreeCheck (CPoly.smul 1 a) = true) (hl1 : 1 < (trim (CPoly.smul 1 a)).length)
    (hs2 : squarefreeCheck (CPoly.smul d a) = true) (hl2 : 1 < (trim (CPoly.smul d a)).length)
    (hs3 : squarefreeCheck (CPoly.smul d₂ a) = true)
    (hl3 : 1 < (trim (CPoly.smul d₂ a)).length)
    (hs4 : squarefreeCheck (CPoly.smul (d * d₂) a) = true)
    (hl4 : 1 < (trim (CPoly.smul (d * d₂) a)).length) :
    κ ∉ adjoin ℚ ({x, y, κ₂} : Set E) := by
  set N₀ : IntermediateField ℚ E := adjoin ℚ ({x} : Set E)
  set N₁ : IntermediateField ℚ E := adjoin ℚ ({x, κ₂} : Set E)
  have hxN₀ : x ∈ N₀ := mem_adjoin_simple_self ℚ x
  have hxN₁ : x ∈ N₁ := subset_adjoin ℚ _ (Or.inl rfl)
  have hκ₂N₁ : κ₂ ∈ N₁ := subset_adjoin ℚ _ (Or.inr rfl)
  have hrat : ∀ (M : IntermediateField ℚ E) (q : ℚ), (q : E) ∈ M := fun M q ↦ by
    rw [← eq_ratCast (algebraMap ℚ E)]; exact M.algebraMap_mem q
  have haN₀ : P x a ∈ N₀ := P_mem N₀ x hxN₀ a
  have hP1 : P x a = ((1 : ℚ) : E) * P x a := by simp
  -- the facts over `ℚ(x)`
  have hB : κ₂ ^ 2 ∈ N₀ := by rw [hκ₂]; exact hrat N₀ d₂
  have n2 : ∀ w ∈ N₀, w ^ 2 ≠ κ₂ ^ 2 := fun w hw ↦ by rw [hκ₂]; exact nsq_const x hx d₂ hd₂ w hw
  have hcl : ∀ u ∈ N₁, u ∈ Subfield.closure (Set.range (algebraMap N₀ E) ∪ {κ₂}) := fun u hu ↦
    gen_closure N₀ κ₂ ({x, κ₂}) (by
      rintro s (rfl | hs)
      · left; exact hxN₀
      · right; exact hs) u hu
  -- no square root of `d`, `a`, `d a` in `ℚ(x, κ₂)`
  have m1 : ∀ u ∈ N₁, u ^ 2 ≠ (d : E) := fun u hu ↦
    nsq_up N₀ κ₂ hB n2 _ (hrat N₀ d) (fun w hw ↦ nsq_const x hx d hd w hw)
      (fun w hw ↦ by rw [hκ₂, ← Rat.cast_mul]; exact nsq_const x hx _ hdd w hw) u (hcl u hu)
  have m2 : ∀ u ∈ N₁, u ^ 2 ≠ P x a := fun u hu ↦
    nsq_up N₀ κ₂ hB n2 _ haN₀ (fun w hw ↦ by rw [hP1]; exact no_sqrt_smul x hx 1 hs1 hl1 w hw)
      (fun w hw ↦ by rw [hκ₂, mul_comm]; exact no_sqrt_smul x hx d₂ hs3 hl3 w hw) u (hcl u hu)
  have m3 : ∀ u ∈ N₁, u ^ 2 ≠ (d : E) * P x a := fun u hu ↦
    nsq_up N₀ κ₂ hB n2 _ (mul_mem (hrat N₀ d) haN₀)
      (fun w hw ↦ no_sqrt_smul x hx d hs2 hl2 w hw)
      (fun w hw ↦ by
        rw [hκ₂, show (d : E) * P x a * (d₂ : E) = ((d * d₂ : ℚ) : E) * P x a by push_cast; ring]
        exact no_sqrt_smul x hx _ hs4 hl4 w hw) u (hcl u hu)
  -- `κ` over `ℚ(x, κ₂)` and `y`
  have hA : κ ^ 2 ∈ N₁ := by rw [hκ]; exact hrat N₁ d
  have hB' : y ^ 2 ∈ N₁ := by rw [hy]; exact P_mem N₁ x hxN₁ a
  have hnot := indep_aux N₁ κ y hA hB' (fun u hu ↦ by rw [hκ]; exact m1 u hu)
    (fun u hu ↦ by rw [hy]; exact m2 u hu) (fun u hu ↦ by rw [hκ, hy]; exact m3 u hu)
  intro hmem
  exact hnot (gen_closure N₁ y ({x, y, κ₂}) (by
    rintro s (rfl | rfl | hs)
    · left; exact hxN₁
    · right; rfl
    · left; rw [Set.mem_singleton_iff.mp hs]; exact hκ₂N₁) κ hmem)

/-- `ℚ(x, y, κ₂)` is closed under the derivation. -/
lemma derivClosed3 (x y κ₂ : E) (hx : x′ = 1) (hy : y ^ 2 = P x a) (hy0 : y ≠ 0)
    (hκ₂' : κ₂′ = 0) : DerivClosed (adjoin ℚ ({x, y, κ₂} : Set E)) := by
  have hc := derivClosed_rad (Kc := ℚ) x y hx a hy hy0
  have hyN : y′ ∈ adjoin ℚ ({x, y, κ₂} : Set E) := by
    have h1 : y′ ∈ Rad2 ℚ x y := hc y (subset_adjoin ℚ _ (Or.inr rfl))
    refine (adjoin_le_iff.mpr ?_) h1
    rintro s (hs | hs)
    · rw [Set.mem_singleton_iff.mp hs]; exact subset_adjoin ℚ _ (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp hs]; exact subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
  have h := (derivClosed_bot (F := ℚ) (K := E)).adjoin_set ({x, y, κ₂} : Set E) (by
    rintro w (hw | hw | hw)
    · rw [hw, hx]; exact one_mem _
    · rw [hw]; exact (le_sup_right : adjoin ℚ ({x, y, κ₂} : Set E) ≤ ⊥ ⊔ _) hyN
    · rw [Set.mem_singleton_iff.mp hw, hκ₂']; exact zero_mem _)
  rwa [bot_sup_eq] at h

/-- `(s + t z)² = c z` is impossible over `N₀(z)`, `z² = a`, `−a` not a square in `N₀`. -/
lemma no_sqrt_cz (N₀ : IntermediateField ℚ E) (z A : E) (hA : A ∈ N₀) (hz : z ^ 2 = A)
    (hzN : z ∉ N₀) (hna : ∀ w ∈ N₀, w ^ 2 ≠ -A) (c : ℚ) (hc : c ≠ 0) (u : E)
    (hu : u ∈ Subfield.closure (Set.range (algebraMap N₀ E) ∪ {z})) : u ^ 2 ≠ (c : E) * z := by
  intro h
  have hy : z ^ 2 = algebraMap N₀ E ⟨A, hA⟩ := hz
  have hny : z ∉ Set.range (algebraMap N₀ E) := by
    rintro ⟨w, hw⟩
    exact hzN (by rw [← hw]; exact w.2)
  obtain ⟨s, t, hst⟩ := quad_decomp_mem z hy hny hu
  have hsE : algebraMap N₀ E s = (s : E) := rfl
  have htE : algebraMap N₀ E t = (t : E) := rfl
  rw [hsE, htE] at hst
  rw [hst] at h
  have h2 : ((s : E) ^ 2 + (t : E) ^ 2 * A) + (2 * (s : E) * (t : E) - c) * z = 0 := by
    rw [← hz]; linear_combination h
  have hcoef : 2 * (s : E) * (t : E) - c = 0 := by
    by_contra hne
    apply hzN
    have : z = -((s : E) ^ 2 + (t : E) ^ 2 * A) / (2 * (s : E) * (t : E) - c) :=
      eq_div_of_mul_eq hne (by linear_combination h2)
    rw [this]
    have hcN : (c : E) ∈ N₀ := by rw [← eq_ratCast (algebraMap ℚ E)]; exact N₀.algebraMap_mem c
    exact div_mem (neg_mem (add_mem (pow_mem s.2 2) (mul_mem (pow_mem t.2 2) hA)))
      (sub_mem (mul_mem (mul_mem (by simpa using N₀.algebraMap_mem (2 : ℚ)) s.2) t.2) hcN)
  have h3 : (s : E) ^ 2 + (t : E) ^ 2 * A = 0 := by
    rw [hcoef, zero_mul, add_zero] at h2; exact h2
  have ht0 : (t : E) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at hcoef
    exact hc (by exact_mod_cast hcoef)
  exact hna ((s : E) / t) (div_mem s.2 t.2) (by field_simp; linear_combination h3)

/-- **`κ = √d` is not in `ℚ(x, y)`**, `y⁴ = a`. -/
lemma kappa_notin4 (x y κ : E) (hx : x′ = 1) (d : ℚ) (hy : y ^ 4 = P x a)
    (hκ : κ ^ 2 = (d : E)) (hd : ∀ q : ℚ, q * q ≠ d)
    (hs1 : squarefreeCheck (CPoly.smul 1 a) = true) (hl1 : 1 < (trim (CPoly.smul 1 a)).length)
    (hs2 : squarefreeCheck (CPoly.smul d a) = true) (hl2 : 1 < (trim (CPoly.smul d a)).length)
    (hs3 : squarefreeCheck (CPoly.smul (-1) a) = true)
    (hl3 : 1 < (trim (CPoly.smul (-1) a)).length) :
    κ ∉ Rad2 ℚ x y := by
  set z := y ^ 2 with hzdef
  have hz : z ^ 2 = P x a := by rw [hzdef, ← pow_mul]; exact hy
  set N₀ : IntermediateField ℚ E := adjoin ℚ ({x} : Set E)
  set N₁ : IntermediateField ℚ E := adjoin ℚ ({x, z} : Set E)
  have hxN₀ : x ∈ N₀ := mem_adjoin_simple_self ℚ x
  have hxN₁ : x ∈ N₁ := subset_adjoin ℚ _ (Or.inl rfl)
  have hzN₁ : z ∈ N₁ := subset_adjoin ℚ _ (Or.inr rfl)
  have hrat : ∀ (M : IntermediateField ℚ E) (q : ℚ), (q : E) ∈ M := fun M q ↦ by
    rw [← eq_ratCast (algebraMap ℚ E)]; exact M.algebraMap_mem q
  have haN₀ : P x a ∈ N₀ := P_mem N₀ x hxN₀ a
  have hP1 : P x a = ((1 : ℚ) : E) * P x a := by simp
  have na : ∀ w ∈ N₀, w ^ 2 ≠ P x a := fun w hw ↦ by
    rw [hP1]; exact no_sqrt_smul x hx 1 hs1 hl1 w hw
  have hzN₀ : z ∉ N₀ := fun h ↦ na z h hz
  have hcl : ∀ u ∈ N₁, u ∈ Subfield.closure (Set.range (algebraMap N₀ E) ∪ {z}) := fun u hu ↦
    gen_closure N₀ z ({x, z}) (by
      rintro s (rfl | hs)
      · left; exact hxN₀
      · right; exact hs) u hu
  have hna : ∀ w ∈ N₀, w ^ 2 ≠ -P x a := fun w hw ↦ by
    rw [show -P x a = ((-1 : ℚ) : E) * P x a by push_cast; ring]
    exact no_sqrt_smul x hx (-1) hs3 hl3 w hw
  have m1 : ∀ u ∈ N₁, u ^ 2 ≠ (d : E) := fun u hu ↦
    nsq_up N₀ z (by rw [hz]; exact haN₀) (fun w hw ↦ by rw [hz]; exact na w hw) _ (hrat N₀ d)
      (fun w hw ↦ nsq_const x hx d hd w hw)
      (fun w hw ↦ by rw [hz]; exact no_sqrt_smul x hx d hs2 hl2 w hw) u (hcl u hu)
  have hd0 : d ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; ring)
  have m2 : ∀ u ∈ N₁, u ^ 2 ≠ z := fun u hu ↦ by
    have := no_sqrt_cz N₀ z _ haN₀ hz hzN₀ hna 1 one_ne_zero u (hcl u hu)
    simpa using this
  have m3 : ∀ u ∈ N₁, u ^ 2 ≠ (d : E) * z := fun u hu ↦
    no_sqrt_cz N₀ z _ haN₀ hz hzN₀ hna d hd0 u (hcl u hu)
  have hA : κ ^ 2 ∈ N₁ := by rw [hκ]; exact hrat N₁ d
  have hB : y ^ 2 ∈ N₁ := hzN₁
  have hnot := indep_aux N₁ κ y hA hB (fun u hu ↦ by rw [hκ]; exact m1 u hu)
    (fun u hu ↦ m2 u hu) (fun u hu ↦ by rw [hκ]; exact m3 u hu)
  intro hmem
  exact hnot (gen_closure N₁ y ({x} ∪ {y}) (by
    rintro s (hs | hs)
    · left; rw [Set.mem_singleton_iff.mp hs]; exact hxN₁
    · right; exact Set.mem_singleton_iff.mp hs) κ hmem)

end Field

end Uni.CS2

namespace Uni

open UE Curves.MT.Front Biquad CPoly

attribute [local instance] CS.instDiffQ CS.instDiffAlgQ

/-! ### The deciders -/

/-- A non-square rational number (checked). -/
def nsqQ (d : ℚ) : Bool := !(Rat.sqrt d * Rat.sqrt d == d)

lemma nsqQ_spec (d : ℚ) (h : nsqQ d = true) : ∀ q : ℚ, q * q ≠ d := by
  intro q hq
  unfold nsqQ at h
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  exact h ((Rat.exists_mul_self d).mp ⟨q, hq⟩)

/-- `c a` squarefree and not constant (checked). -/
def sqfOK (c : ℚ) (a : CPoly ℚ) : Bool :=
  squarefreeCheck (CPoly.smul c a) && decide (1 < (trim (CPoly.smul c a)).length)

/-- The square-root constants `root 2 C`, `polyOf C = [d]`, among the nodes. -/
def sqConsts (e : UE) : List (UE × ℚ) :=
  e.nodes.eraseDups.filterMap fun t ↦ match t with
    | .root 2 C => if akcC C then
        match polyOf C with
        | some [d] => some (C, d)
        | _ => none
      else none
    | _ => none

/-- The radical `root k A` (`A` a polynomial expression, not constant) among the nodes. -/
def radOf (k : ℕ) (e : UE) : Option (UE × CPoly ℚ) :=
  e.nodes.findSome? fun t ↦ match t with
    | .root k' A => if k' = k && !(akcC A) then (polyOf A).map fun a ↦ (A, a) else none
    | _ => none

/-- A part padded with `0 · y`. -/
def padY (k : ℕ) (A f : UE) : UE := .add f (.mul (.cst 0) (.root k A))

section Parts

variable {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K']
  [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']

/-- **A part decided in the whole field**: the nodes of the part are `y` and constants. -/
lemma part_dec (D : UE → Option Bool) (hD : UOK D) (hC : ∀ c : K', c′ = 0)
    (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) (x : F') (ρ : UE → F')
    (hx : x′ = 1) (e : UE) (hR : Realizes x ρ e) (hG : Gen K' x ρ e) (k : ℕ) (A : UE)
    (hAn : A.nodes = []) (hrA : UE.root k A ∈ e.nodes)
    (hcst : ∀ t ∈ e.nodes, t ≠ UE.root k A → (ρ t)′ = 0)
    (f : UE) (hf : ∀ t ∈ f.nodes, t ∈ e.nodes) (b : Bool) (hb : D (padY k A f) = some b) :
    b = true ↔ HasElementaryIntegral (UE.val x ρ f) := by
  have hpn : ∀ t ∈ (padY k A f).nodes, t ∈ e.nodes := by
    intro t ht
    simp only [padY, UE.nodes, List.mem_append, List.nil_append, hAn] at ht
    rcases ht with ht | ht
    · exact hf t ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rw [ht]; exact hrA
  have hval' : UE.val x ρ (padY k A f) = UE.val x ρ f := by simp [padY, UE.val]
  rw [← hval']
  refine hD _ b hb K' F' hC hconst x ρ hx (realizes_mono hpn hR) ?_
  intro w
  have hw := hG w
  refine (adjoin_le_iff.mpr ?_) hw
  rintro s (rfl | ⟨t, ht, rfl⟩)
  · exact subset_adjoin K' _ (Set.mem_insert _ _)
  · by_cases hty : t = UE.root k A
    · rw [hty]
      exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨_, by simp [padY, UE.nodes, hAn], rfl⟩)
    · obtain ⟨c, hc⟩ := hconst _ (hcst t ht hty)
      rw [← hc]; exact IntermediateField.algebraMap_mem _ c

end Parts

/-- The checks of `cs2Decide`: nodes `y = √A`, `κ = √C`, `κ₂ = √C₂`, three square classes. -/
def cs2OK (e A : UE) (a : CPoly ℚ) (C : UE) (d : ℚ) (C₂ : UE) (d₂ : ℚ) : Bool :=
  polyOf A == some a && polyOf C == some [d] && polyOf C₂ == some [d₂] &&
    decide (UE.root 2 A ∈ e.nodes) && decide (UE.root 2 C ∈ e.nodes) &&
    decide (UE.root 2 C₂ ∈ e.nodes) &&
    e.nodes.all (fun t ↦ t == UE.root 2 A || t == UE.root 2 C || t == UE.root 2 C₂) &&
    nsqQ d && nsqQ d₂ && nsqQ (d * d₂) && sqfOK 1 a && sqfOK d a && sqfOK d₂ a &&
    sqfOK (d * d₂) a && isZero a == false

/-- **Two square-root constants beside a square root**: the split by `κ = √d` over
`ℚ(x, y, √d₂)`, the parts decided by `D`. -/
def cs2Decide (D : UE → Option Bool) (e : UE) : Option Bool :=
  match sqConsts e, radOf 2 e with
  | [(C, d), (C₂, d₂)], some (A, a) =>
    if cs2OK e A a C d C₂ d₂ then
      (kspl (.root 2 C) d e).bind fun r ↦
        csComb (D (padY 2 A r.1)) fun _ ↦ D (padY 2 A r.2)
    else none
  | _, _ => none

set_option maxHeartbeats 1600000 in
-- the checks unfolded
/-- **`cs2Decide` is correct** whenever `D` is. -/
theorem cs2Decide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (cs2Decide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cs2Decide at h
  split at h
  rotate_left
  · cases h
  rename_i C d C₂ d₂ A a _ _
  split_ifs at h with hok
  obtain ⟨⟨e₀, e₁⟩, hsp, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [cs2OK, sqfOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    beq_eq_false_iff_ne, List.all_eq_true, Bool.or_eq_true, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hC'⟩, hC₂⟩, hrA⟩, hrd⟩, hrd₂⟩, hall⟩, hn1⟩, hn2⟩, hn3⟩, ⟨hs1, hl1⟩⟩,
    ⟨hs2, hl2⟩⟩, ⟨hs3, hl3⟩⟩, ⟨hs4, hl4⟩⟩, ha0⟩ := hok
  have hd := nsqQ_spec d hn1
  have hd₂ := nsqQ_spec d₂ hn2
  have hdd := nsqQ_spec _ hn3
  have hAn := polyOf_nodes_nil A a hA
  have hnode : ∀ t ∈ e.nodes, t = .root 2 A ∨ t = .root 2 C ∨ t = .root 2 C₂ := fun t ht ↦ by
    have := hall t ht
    simpa [or_assoc] using this
  set y := ρ (.root 2 A)
  set κ := ρ (.root 2 C)
  set κ₂ := ρ (.root 2 C₂)
  have hy : y ^ 2 = P x a := by
    rw [← polyOf_val x ρ A a hA]; exact hR.1 2 A hrA
  have hκ : κ ^ 2 = (d : F') := by
    rw [← P_cst x d, ← polyOf_val x ρ C [d] hC']; exact hR.1 2 C hrd
  have hκ₂ : κ₂ ^ 2 = (d₂ : F') := by
    rw [← P_cst x d₂, ← polyOf_val x ρ C₂ [d₂] hC₂]; exact hR.1 2 C₂ hrd₂
  obtain ⟨-, hκ'⟩ := CS2.kappa_const κ d hκ hd
  obtain ⟨-, hκ₂'⟩ := CS2.kappa_const κ₂ d₂ hκ₂ hd₂
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hy
    exact P_ne_zero CS.hCQ x hx a ha0 hy.symm
  set N : IntermediateField ℚ F' := adjoin ℚ ({x, y, κ₂} : Set F')
  have hnot : κ ∉ N := CS2.kappa_notin3 x y κ₂ κ hx d d₂ hy hκ₂ hκ hd hd₂ hdd hs1 hl1 hs2 hl2
    hs3 hl3 hs4 hl4
  have hxN : x ∈ N := subset_adjoin ℚ _ (Or.inl rfl)
  have hyN : y ∈ N := subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
  have hκ₂N : κ₂ ∈ N := subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  obtain ⟨hval, h0N, h1N, hn0, hn1⟩ := kspl_spec x ρ (.root 2 C) d N.toSubfield hxN hκ
    hnot e e₀ e₁ hsp (fun t ht htk ↦ by
      rcases hnode t ht with rfl | rfl | rfl
      · exact hyN
      · exact absurd rfl htk
      · exact hκ₂N)
  have hgen : ∀ w : F', w ∈ Subfield.closure ((N : Set F') ∪ {c : F' | c′ = 0}) := by
    intro w
    have hw : w ∈ Subfield.closure (Set.range (algebraMap K' F') ∪
        insert x (ρ '' {t | t ∈ e.nodes})) := hG w
    refine Subfield.closure_le.mpr ?_ hw
    rintro s (⟨k, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (by
        change (algebraMap K' F' k)′ = 0
        rw [deriv_algebraMap, hC, map_zero]))
    · exact Subfield.subset_closure (Or.inl hxN)
    · rcases hnode t ht with rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inl hyN)
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inl hκ₂N)
  have key := CS2.split_gen N (CS2.derivClosed3 x y κ₂ hx hy hy0 hκ₂') κ d hκ hd hnot hgen
    _ _ h0N h1N
  rw [hval, mul_comm κ, key]
  have hcst : ∀ t ∈ e.nodes, t ≠ UE.root 2 A → (ρ t)′ = 0 := fun t ht hty ↦ by
    rcases hnode t ht with rfl | rfl | rfl
    · exact absurd rfl hty
    · exact hκ'
    · exact hκ₂'
  exact csComb_spec _ _ _ _ ans h
    (part_dec D hD hC hconst x ρ hx e hR hG 2 A hAn hrA hcst _ fun t ht ↦ (hn0 t ht).1)
    (part_dec D hD hC hconst x ρ hx e hR hG 2 A hAn hrA hcst _ fun t ht ↦ (hn1 t ht).1)

/-- The checks of `cs4Decide`: nodes `y = ∜A`, `κ = √C`. -/
def cs4OK (e A : UE) (a : CPoly ℚ) (C : UE) (d : ℚ) : Bool :=
  polyOf A == some a && polyOf C == some [d] &&
    decide (UE.root 4 A ∈ e.nodes) && decide (UE.root 2 C ∈ e.nodes) &&
    e.nodes.all (fun t ↦ t == UE.root 4 A || t == UE.root 2 C) &&
    nsqQ d && sqfOK 1 a && sqfOK d a && sqfOK (-1) a && isZero a == false

/-- **A square-root constant beside a fourth root**: the split by `κ = √d` over `ℚ(x, y)`,
`y⁴ = a`, the parts decided by `D`. -/
def cs4Decide (D : UE → Option Bool) (e : UE) : Option Bool :=
  match sqConsts e, radOf 4 e with
  | [(C, d)], some (A, a) =>
    if cs4OK e A a C d then
      (kspl (.root 2 C) d e).bind fun r ↦
        csComb (D (padY 4 A r.1)) fun _ ↦ D (padY 4 A r.2)
    else none
  | _, _ => none

set_option maxHeartbeats 1600000 in
-- the checks unfolded
/-- **`cs4Decide` is correct** whenever `D` is. -/
theorem cs4Decide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (cs4Decide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cs4Decide at h
  split at h
  rotate_left
  · cases h
  rename_i C d A a _ _
  split_ifs at h with hok
  obtain ⟨⟨e₀, e₁⟩, hsp, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [cs4OK, sqfOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    beq_eq_false_iff_ne, List.all_eq_true, Bool.or_eq_true, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hC'⟩, hrA⟩, hrd⟩, hall⟩, hn1⟩, ⟨hs1, hl1⟩⟩, ⟨hs2, hl2⟩⟩,
    ⟨hs3, hl3⟩⟩, ha0⟩ := hok
  have hd := nsqQ_spec d hn1
  have hAn := polyOf_nodes_nil A a hA
  have hnode : ∀ t ∈ e.nodes, t = .root 4 A ∨ t = .root 2 C := fun t ht ↦ by
    have := hall t ht
    simpa using this
  set y := ρ (.root 4 A)
  set κ := ρ (.root 2 C)
  have hy : y ^ 4 = P x a := by
    rw [← polyOf_val x ρ A a hA]; exact hR.1 4 A hrA
  have hκ : κ ^ 2 = (d : F') := by
    rw [← P_cst x d, ← polyOf_val x ρ C [d] hC']; exact hR.1 2 C hrd
  obtain ⟨-, hκ'⟩ := CS2.kappa_const κ d hκ hd
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num : (4 : ℕ) ≠ 0)] at hy
    exact P_ne_zero CS.hCQ x hx a ha0 hy.symm
  set N : IntermediateField ℚ F' := Rad2 ℚ x y
  have hnot : κ ∉ N := CS2.kappa_notin4 x y κ hx d hy hκ hd hs1 hl1 hs2 hl2 hs3 hl3
  have hxN : x ∈ N := subset_adjoin ℚ _ (Or.inl rfl)
  have hyN : y ∈ N := subset_adjoin ℚ _ (Or.inr rfl)
  obtain ⟨hval, h0N, h1N, hn0, hn1⟩ := kspl_spec x ρ (.root 2 C) d N.toSubfield hxN hκ
    hnot e e₀ e₁ hsp (fun t ht htk ↦ by
      rcases hnode t ht with rfl | rfl
      · exact hyN
      · exact absurd rfl htk)
  have hgen : ∀ w : F', w ∈ Subfield.closure ((N : Set F') ∪ {c : F' | c′ = 0}) := by
    intro w
    have hw : w ∈ Subfield.closure (Set.range (algebraMap K' F') ∪
        insert x (ρ '' {t | t ∈ e.nodes})) := hG w
    refine Subfield.closure_le.mpr ?_ hw
    rintro s (⟨k, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (by
        change (algebraMap K' F' k)′ = 0
        rw [deriv_algebraMap, hC, map_zero]))
    · exact Subfield.subset_closure (Or.inl hxN)
    · rcases hnode t ht with rfl | rfl
      · exact Subfield.subset_closure (Or.inl hyN)
      · exact Subfield.subset_closure (Or.inr hκ')
  have key := CS2.split_gen N (CSP.derivClosed_radP x y hx 4 (by norm_num) a hy hy0) κ d hκ hd
    hnot hgen _ _ h0N h1N
  rw [hval, mul_comm κ, key]
  have hcst : ∀ t ∈ e.nodes, t ≠ UE.root 4 A → (ρ t)′ = 0 := fun t ht hty ↦ by
    rcases hnode t ht with rfl | rfl
    · exact absurd rfl hty
    · exact hκ'
  exact csComb_spec _ _ _ _ ans h
    (part_dec D hD hC hconst x ρ hx e hR hG 4 A hAn hrA hcst _ fun t ht ↦ (hn0 t ht).1)
    (part_dec D hD hC hconst x ρ hx e hR hG 4 A hAn hrA hcst _ fun t ht ↦ (hn1 t ht).1)

/-- `chebDecide` in the shape `UOK`. -/
theorem chebDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (chebDecide search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    chebDecide_spec search cert e ans h hC hc x ρ hx hR hG

/-- `kkDecide` in the shape `UOK`. -/
theorem kkDecide_ok : UOK kkDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ kkDecide_spec e ans h hC x ρ hx hR hG

/-- The decider of the parts: the routes for one algebraic constant (`acsDecideP`), then
`uDecideX`, then the Chebyshev route. -/
def partD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  uOr (acsDecideP search cert) (uOr (uDecideX search cert) (chebDecide search cert))

theorem partD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (partD search cert) :=
  uOr_ok _ _ (acsDecideP_ok search cert)
    (uOr_ok _ _ (akzUX_ok search cert) (chebDecide_ok search cert))

/-- **The gate** (untrusted): no denominator with `x` outside the nodes (`cspGate`). -/
def cs2Gate (e : UE) : Bool := cspGate e

/-- **Algebraic constants beside towers and radicals** (a121): one constant beside logarithms,
arctangents and an exponential (`pkDecide`); two square-root constants beside a square root
(`cs2Decide`); a square-root constant beside a fourth root (`cs4Decide`), the parts decided by
`partD`. -/
def acsDecide2 (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (pkDecide e).orElse fun _ ↦
    if cs2Gate e then
      (cs2Decide (partD search cert) e).orElse fun _ ↦ cs4Decide (partD search cert) e
    else none

/-- **`acsDecide2` is correct**, for every search and every certificate function. -/
theorem acsDecide2_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (acsDecide2 search cert) := by
  intro e ans h
  unfold acsDecide2 at h
  rcases h1 : pkDecide e with _ | b
  · rw [h1] at h
    simp only [Option.orElse_none] at h
    split_ifs at h
    rcases h2 : cs2Decide (partD search cert) e with _ | b'
    · rw [h2] at h
      exact cs4Decide_ok _ (partD_ok search cert) e ans h
    · rw [h2] at h
      cases h
      exact cs2Decide_ok _ (partD_ok search cert) e _ h2
  · rw [h1] at h
    cases h
    exact pkDecide_ok e _ h1

/-- **Sines and cosines of several arguments with a second algebraic constant**
(`sin(√2 x) cos x`): `runTrigN` on `kkDecide` (the nodes `i`, `√2`, `exp(i √2 x)`, `exp(i x)`). -/
def tDecideKKN (bs : List UE) (e : UTN) : Option Bool := runTrigN kkDecide bs e

end Uni
