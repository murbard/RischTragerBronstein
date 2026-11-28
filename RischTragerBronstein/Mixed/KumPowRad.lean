import RischTragerBronstein.Mixed.KumGen
import RischTragerBronstein.Mixed.Biquad4

/-!
# A root of a constant times a power of a squarefree polynomial

`wⁿ = c q(x)ᵏ` with `a k = b n + 1` (so `gcd(k, n) = 1`): `v = wᵃ/qᵇ` has `vⁿ = cᵃ q` and
`w = vᵏ/cᵇ`, so the field of `x`, `w` is the field of `x`, `v`, a root of a squarefree
polynomial when `q` is one. `powRad_specG`: a sound decision on `vⁿ = cᵃ q` decides the
expressions in `x` and `w`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Biquad

universe u

/-- `qᵏ`. -/
def cpowQ (q : CPoly ℚ) (k : ℕ) : CPoly ℚ :=
  (List.range k).foldl (fun acc _ ↦ CPoly.mul acc q) [1]

/-- The checks: `p = c qᵏ`, `a k = b n + 1`. -/
def powRadOK (n k a b : ℕ) (c : ℚ) (q p : CPoly ℚ) : Bool :=
  decide (0 < n) && decide (a * k = b * n + 1) && decide (c ≠ 0) && !isZero q &&
    isZero (CPoly.sub p (CPoly.smul c (cpowQ q k)))

/-- The tree with `y = vᵏ/cᵇ`. -/
def powRadTree (k b : ℕ) (c : ℚ) (e : EE) : EE :=
  subst2 EE.x (EE.mul (EE.cst ((c ^ b)⁻¹)) (EE.pow EE.y k)) e

/-- The run of a decision for a root of `c qᵏ`: on `vⁿ = cᵃ q`. -/
def powRadRunG (R : ℕ → CPoly ℚ → EE → Option Bool) (n k a b : ℕ) (c : ℚ) (q p : CPoly ℚ)
    (e : EE) : Option Bool :=
  if powRadOK n k a b c q p && e.nf then
    R n (CPoly.smul (c ^ a) q) (powRadTree k b c e)
  else none

lemma powRadRunG_mono (R₁ R₂ : ℕ → CPoly ℚ → EE → Option Bool)
    (hmono : ∀ n p t, (R₁ n p t).isSome = true → (R₂ n p t).isSome = true) (n k a b : ℕ)
    (c : ℚ) (q p : CPoly ℚ) (e : EE) (h : (powRadRunG R₁ n k a b c q p e).isSome = true) :
    (powRadRunG R₂ n k a b c q p e).isSome = true := by
  unfold powRadRunG at h ⊢
  split_ifs at h ⊢ with hok
  · exact hmono _ _ _ h
  · cases h

/-- **A sound decision on `vⁿ = cᵃ q` decides the expression in `x` and `w = ⁿ√(c qᵏ)`.** -/
theorem powRad_specG (R : ℕ → CPoly ℚ → EE → Option Bool) (hR : RawSoundN.{u} R)
    (n k a b : ℕ) (c : ℚ) (q p : CPoly ℚ) (e : EE) (ans : Bool)
    (h : powRadRunG R n k a b c q p e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold powRadRunG at h
  split_ifs at h with hok
  simp only [powRadOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn, hab⟩, hc0⟩, hqz⟩, hp⟩, hnf⟩ := hok
  have hq : toPoly q ≠ 0 := fun h0 ↦ by rw [(isZero_iff q).mpr h0] at hqz; cases hqz
  have htrx : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hPq0 : P x q ≠ 0 := by
    intro h0
    refine htrx ⟨(toPoly q).map (algebraMap ℚ Kc),
      (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hq, ?_⟩
    rw [aeval_map_algebraMap]
    exact h0
  have hpe : P x p = (c : E) * P x q ^ k := by
    have h0 := (isZero_iff _).mp hp
    rw [toPoly_sub, sub_eq_zero] at h0
    have h1 : P x p = P x (CPoly.smul c (cpowQ q k)) := by unfold P; rw [h0]
    rw [h1, P_smul]
    congr 1
    unfold P cpowQ
    rw [toPoly_foldl_mul]
    simp [CPoly.toPoly]
  have hy' : y ^ n = (c : E) * P x q ^ k := by
    rw [hy, aeval_map_algebraMap]
    exact hpe
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc0
  obtain ⟨Q, hQ⟩ : ∃ Q : E, Q = P x q := ⟨_, rfl⟩
  rw [← hQ] at hPq0 hy'
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = y ^ a / Q ^ b := ⟨_, rfl⟩
  have hvn : v ^ n = aeval x ((toPoly (CPoly.smul (c ^ a) q)).map (algebraMap ℚ Kc)) := by
    rw [aeval_map_algebraMap]
    change v ^ n = P x (CPoly.smul (c ^ a) q)
    have e1 : (y ^ a) ^ n = (c : E) ^ a * Q ^ (b * n + 1) := by
      rw [← pow_mul, mul_comm a n, pow_mul, hy', mul_pow, ← pow_mul, mul_comm k a, hab]
    rw [P_smul, ← hQ, hvdef, div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hPq0)), e1]
    push_cast
    ring
  have hvk : v ^ k = y * (c : E) ^ b := by
    have e2 : (y ^ a) ^ k = y * ((c : E) * Q ^ k) ^ b := by
      rw [← pow_mul, hab, pow_succ, mul_comm b n, pow_mul, hy', mul_comm]
    rw [hvdef, div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hPq0)), e2]
    ring
  have hyv : y = (((c ^ b)⁻¹ : ℚ) : E) * v ^ k := by
    rw [hvk]
    push_cast
    field_simp
  have hgen' : ∀ z : E, z ∈ Kc⟮x⟯⟮v⟯ := by
    have hr : (((c ^ b)⁻¹ : ℚ) : E) ∈ Kc⟮x⟯⟮v⟯ := by
      have hr' : (((c ^ b)⁻¹ : ℚ) : E) = algebraMap Kc⟮x⟯ E (((c ^ b)⁻¹ : ℚ) : Kc⟮x⟯) :=
        (map_ratCast (algebraMap Kc⟮x⟯ E) _).symm
      rw [hr']
      exact (Kc⟮x⟯⟮v⟯).algebraMap_mem _
    have hvm : v ^ k ∈ Kc⟮x⟯⟮v⟯ := pow_mem (mem_adjoin_simple_self _ v) k
    have hle : Kc⟮x⟯⟮y⟯ ≤ Kc⟮x⟯⟮v⟯ := by
      rw [adjoin_simple_le_iff, hyv]
      exact mul_mem hr hvm
    exact fun z ↦ hle (hgen z)
  have key := hR n (CPoly.smul (c ^ a) q) (powRadTree k b c e) ans h hC hconst x v hx hvn hgen'
  have hval : evRaw x v (powRadTree k b c e) = evRaw x y e := by
    unfold powRadTree
    rw [evRaw_subst2 x v _ _ e hnf]
    simp only [evRaw, evRaw_pow]
    rw [← hyv]
  rw [← hval]
  exact key

end Curves.MT.Front
