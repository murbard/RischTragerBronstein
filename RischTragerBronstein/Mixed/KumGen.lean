import RischTragerBronstein.Mixed.KumLinRad
import RischTragerBronstein.Mixed.KumRatRad

/-!
# Reductions to one radical curve, for any sound decision on the curve

`RawSoundN R`: `R n p t` is a partial decision for the tree `t` on `yⁿ = p(x)`, sound in every
differential field generated over its constants by `x`, `y`. Two instances: the run of a
certificate (`certRN`, `KumCert.sound_raw`) and the total decision (`totalRN`: the zero test,
then `kumDecideTotal`), which answers on the decidable class `partOKN`.

`ratRad_specG`, `linRad_specG`: the theorems `ratRad_spec`, `linRad_spec` for any sound `R`
(the same proofs: the certificate enters them in one line).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

universe u

/-- **A partial decision for the trees on `yⁿ = p(x)`**, sound in every differential field
generated over its constants by `x` and `y`. -/
def RawSoundN (R : ℕ → CPoly ℚ → EE → Option Bool) : Prop :=
  ∀ (n : ℕ) (p : CPoly ℚ) (t : EE) (d : Bool), R n p t = some d →
    ∀ {K F : Type u} [Field K] [Field F] [Algebra K F] [Differential K] [Differential F]
      [DifferentialAlgebra K F] [CharZero K] [CharZero F],
      (∀ c : K, c′ = 0) → (∀ z : F, z′ = 0 → z ∈ Set.range (algebraMap K F)) →
      ∀ (x y : F), x′ = 1 → y ^ n = aeval x ((toPoly p).map (algebraMap ℚ K)) →
        (∀ z : F, z ∈ K⟮x⟯⟮y⟯) → (d = true ↔ HasElementaryIntegral (evRaw x y t))

/-- **The decision by a certificate.** -/
def certRN (c : KumCert) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    c.run n p t
  else none

theorem rawSoundN_cert (c : KumCert) : RawSoundN.{u} (certRN c) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRN at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsq⟩, hlen⟩, hnf⟩ := hok
  exact KumCert.sound_raw c n p t d hn hsq hlen hnf h hC hconst x y hx hy hgen

/-- The check of a tree on `yⁿ = p` for the total decision. -/
def partOKN (n : ℕ) (p : CPoly ℚ) (t : EE) : Bool :=
  kumOK n p && frontOKc (kumC n p) t && t.nf && t.nodesOf.isEmpty

/-- **The total decision** (a tree that is zero on the curve, by the zero test `zeroE`; then
`kumDecideTotal`: the certificates, then the total integrator `integrateKum`): an answer for
every tree that passes `partOKN`. -/
def totalRN (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if hk : kumOK n p = true then
    if h : frontOKc (kumC n p) t = true then
      if t.nf && t.nodesOf.isEmpty then
        some (zeroE n p (ksOf (kumC n p) t) t || kumDecideTotal cs n p hk t h)
      else none
    else none
  else none

lemma totalRN_isSome (cs : List KumCert) (n : ℕ) (p : CPoly ℚ) (t : EE)
    (h : partOKN n p t = true) : (totalRN cs n p t).isSome = true := by
  simp only [partOKN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk, hF⟩, hnf⟩, hno⟩ := h
  unfold totalRN
  rw [dif_pos hk, dif_pos hF, if_pos (by rw [hnf, hno]; rfl)]
  rfl

theorem rawSoundN_total (cs : List KumCert) : RawSoundN.{u} (totalRN cs) := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold totalRN at h
  split_ifs at h with hk hF hok
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨hnf, hnil⟩ := hok
  have hk' := hk
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hn, hsqc⟩, hlen⟩ := hk'
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  refine raw_of_tree n hn p hsq hdeg t hnf _ (fun T hn' hg ↦ ?_) hC hconst x y hx hy hgen
  by_cases hz : zeroE n p (ksOf (kumC n p) t) t = true
  · have hz0 := zeroE_spec n p t hz T t.nodesOf
    have h0 := hasElementaryIntegral_of_deriv (evE (kumC n p) T t.nodesOf t)
    rw [hz0, map_zero] at h0
    rw [hz, Bool.true_or, hz0]
    exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · rw [Bool.not_eq_true] at hz
    rw [hz, Bool.false_or]
    exact kumDecideTotal_spec cs n p hk t hF T (by rw [hnil]; exact hn') (by rw [hnil]; exact hg)

/-- The value of a substituted tree. -/
lemma evRaw_subst2 {M : Type*} [Field M] (X Y : M) (U V : EE) : ∀ e : EE, e.nf = true →
    evRaw X Y (subst2 U V e) = evRaw (evRaw X Y U) (evRaw X Y V) e
  | EE.x, _ => rfl
  | EE.y, _ => rfl
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp only [subst2, evRaw, evRaw_subst2 X Y U V a h.1, evRaw_subst2 X Y U V b h.2]
  | EE.mul a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp only [subst2, evRaw, evRaw_subst2 X Y U V a h.1, evRaw_subst2 X Y U V b h.2]
  | EE.neg a, h => by
    simp only [EE.nf] at h
    simp only [subst2, evRaw, evRaw_subst2 X Y U V a h]
  | EE.inv a, h => by
    simp only [EE.nf] at h
    simp only [subst2, evRaw, evRaw_subst2 X Y U V a h]
  | EE.exp _, h => by simp [EE.nf] at h
  | EE.log _, h => by simp [EE.nf] at h

/-! ### A radical of a rational function -/

/-- The run of a decision for a radical of `N/D`: on `vⁿ = N D^{n-1}`, `v = y D`. -/
def ratRadRunG (R : ℕ → CPoly ℚ → EE → Option Bool) (n : ℕ) (N D p' : CPoly ℚ) (e : EE) :
    Option Bool :=
  if ratRadOK n N D p' && e.nf then R n p' (ratRadTree D e) else none

/-- **A sound decision on `vⁿ = N D^{n-1}` decides the expression in `x` and `y = ⁿ√(N/D)`.** -/
theorem ratRad_specG (R : ℕ → CPoly ℚ → EE → Option Bool) (hR : RawSoundN.{u} R) (n : ℕ)
    (N D p' : CPoly ℚ) (e : EE) (ans : Bool) (h : ratRadRunG R n N D p' e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1)
    (hy : y ^ n * aeval x ((toPoly D).map (algebraMap ℚ Kc)) =
      aeval x ((toPoly N).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold ratRadRunG at h
  split_ifs at h with hok
  simp only [ratRadOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn, hDz⟩, hsqc⟩, hlen⟩, hp'⟩, hnf⟩ := hok
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hsq : Squarefree (toPoly p') := squarefreeCheck_sound hsqc
  have htr' : trim p' ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p').natDegree := by
    have hL := length_trim htr'
    omega
  have hp'e : toPoly p' = toPoly N * toPoly D ^ (n - 1) := by
    have h0 := (isZero_iff _).mp hp'
    rw [toPoly_sub, toPoly_mul, toPoly_foldl_mul, sub_eq_zero] at h0
    rw [h0]
    simp [CPoly.toPoly]
  have htrx : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set Dx := aeval x ((toPoly D).map (algebraMap ℚ Kc)) with hDx
  have hDx0 : Dx ≠ 0 := fun h0 ↦ htrx ⟨_,
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hD, h0⟩
  set v := y * Dx with hv
  have hvn : v ^ n = aeval x ((toPoly p').map (algebraMap ℚ Kc)) := by
    rw [hp'e, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, ← hDx, ← hy, hv, mul_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hDmem : Dx ∈ Kc⟮x⟯ := by
    rw [hDx]
    exact IntermediateField.algebra_adjoin_le_adjoin Kc {x}
      (Polynomial.aeval_mem_adjoin_singleton Kc x)
  have hgen' : ∀ z : E, z ∈ Kc⟮x⟯⟮v⟯ := by
    have hle : Kc⟮x⟯⟮y⟯ ≤ Kc⟮x⟯⟮v⟯ := by
      rw [adjoin_simple_le_iff]
      have hyv : y = v * Dx⁻¹ := by rw [hv, mul_assoc, mul_inv_cancel₀ hDx0, mul_one]
      rw [hyv]
      exact mul_mem (mem_adjoin_simple_self _ v)
        (inv_mem ((Kc⟮x⟯⟮v⟯).algebraMap_mem ⟨Dx, hDmem⟩))
    exact fun z ↦ hle (hgen z)
  have key := hR n p' (ratRadTree D e) ans h hC hconst x v hx hvn hgen'
  have hval : evRaw x v (ratRadTree D e) = evRaw x y e := by
    have h2 : ratRadTree D e = subst2 EE.x (EE.mul EE.y (EE.inv (polyE D))) e := rfl
    rw [h2, evRaw_subst2 x v _ _ e hnf]
    simp only [evRaw, evRaw_polyE]
    congr 1
    rw [aeval_map_algebraMap] at hDx
    rw [← hDx, hv, mul_assoc, mul_inv_cancel₀ hDx0, mul_one]
  rwa [hval] at key

/-! ### A radical of a polynomial in `x` and a root of a linear polynomial -/

/-- The run of a decision for a radical `y` of a polynomial in `x` and `u = ᵏ√(αx + β)`: on
the curve in `u`. -/
def linRadRunG (R : ℕ → CPoly ℚ → EE → Option Bool) (k n : ℕ) (α β : ℚ) (rad e : ME) :
    Option Bool :=
  (meToEE (linXi k α β) e).bind fun e' ↦
    (linRadP k α β rad).bind fun P ↦
      if decide (0 < k) && decide (α ≠ 0) then R n P (EE.mul (linRadC k α) e') else none

set_option maxHeartbeats 800000 in
-- two differential structures on the same field
/-- **A sound decision on the curve in `u` decides the tree in `x`, `u`, `y`.** -/
theorem linRad_specG (R : ℕ → CPoly ℚ → EE → Option Bool) (hR : RawSoundN.{u} R) (k n : ℕ)
    (α β : ℚ) (rad e : ME) (ans : Bool) (h : linRadRunG R k n α β rad e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (g : ℕ → E) (hx : (g 0)′ = 1) (hu : g 1 ^ k = (α : E) * g 0 + (β : E))
    (hy : g 2 ^ n = rad.ev g)
    (hgen : ∀ z : E, z ∈ Kc⟮g 1⟯⟮g 2⟯) :
    ans = true ↔ HasElementaryIntegral (e.ev g) := by
  unfold linRadRunG at h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hk, hα⟩ := hok
  set x := g 0 with hxdef
  set uu := g 1 with hudef
  set y := g 2 with hydef
  have hαE : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
  have hkE : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  -- `x = ξ(u)`
  have hξ : aeval uu (toPoly (linXi k α β)) = x := by
    rw [toPoly_linXi k hk, map_add, map_mul, aeval_C, aeval_C, map_pow, aeval_X, hu]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_one]
    field_simp
    ring
  -- `u ≠ 0`
  have htrx : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hu0 : uu ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne'] at hu
    apply htrx
    refine ⟨C (algebraMap ℚ Kc α) * X + C (algebraMap ℚ Kc β), ?_, ?_⟩
    · intro hz
      have := congrArg (fun q : Kc[X] ↦ q.coeff 1) hz
      simp at this
      exact hα this
    · simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast, map_ratCast]
      exact hu.symm
  -- `c = (k/α) u^{k-1}`, `c u′ = 1`
  set cc : E := ((k : ℚ) / α : ℚ) * uu ^ (k - 1) with hcc
  have hcc0 : cc ≠ 0 := by
    rw [hcc]
    refine mul_ne_zero ?_ (pow_ne_zero _ hu0)
    exact Rat.cast_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hα)
  have hdu : (k : E) * uu ^ (k - 1) * uu′ = (α : E) := by
    have h1 : (uu ^ k)′ = ((α : E) * x + (β : E))′ := by rw [hu]
    rw [Derivation.leibniz_pow, map_add, Derivation.leibniz] at h1
    have hα' : ((α : E))′ = 0 := by
      have : ((α : E)) = algebraMap Kc E (α : Kc) := by simp
      rw [this, deriv_algebraMap, hC, map_zero]
    have hβ' : ((β : E))′ = 0 := by
      have : ((β : E)) = algebraMap Kc E (β : Kc) := by simp
      rw [this, deriv_algebraMap, hC, map_zero]
    rw [hα', hβ', hx] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one] at h1
    linear_combination h1
  have hcu : cc * uu′ = 1 := by
    rw [hcc]
    simp only [Rat.cast_div, Rat.cast_natCast]
    field_simp
    linear_combination hdu
  -- the rescaled derivation
  have hCk : ∀ c : Kc, (algebraMap Kc E c)′ = 0 := fun c ↦ by
    rw [deriv_algebraMap, hC, map_zero]
  have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE cc) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE cc) fun c ↦ by
      change cc * dE.deriv (algebraMap Kc E c) = algebraMap Kc E c′
      rw [hC c, map_zero]
      have h0 : dE.deriv (algebraMap Kc E c) = 0 := hCk c
      rw [h0, mul_zero]
  have hconst' : ∀ z : E, (rescale dE cc).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z (by
      have h1 : cc * dE.deriv z = 0 := hz
      exact (mul_eq_zero.mp h1).resolve_left hcc0)
  -- the curve in `u`
  have hyP : y ^ n = aeval uu ((toPoly P).map (algebraMap ℚ Kc)) := by
    obtain ⟨P0, hP0, rfl⟩ := Option.map_eq_some_iff.mp hP
    rw [hy, aeval_map_algebraMap, toPoly_trim, aeval_mePoly g (linXi k α β) hξ rad P0 hP0]
  have key := @hR n P (EE.mul (linRadC k α) e') ans h Kc E _ _ _ _ (rescale dE cc) hDA' _ _ hC
    hconst' uu y (show (rescale dE cc).deriv uu = 1 from hcu) hyP hgen
  have hval : evRaw uu y (EE.mul (linRadC k α) e') = cc * e.ev g := by
    simp only [evRaw, linRadC, evRaw_pow]
    rw [evRaw_meToEE g (linXi k α β) hξ e e' he']
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE cc _ hcc0)

/-- The reductions keep "there is an answer" along a decision that answers more. -/
lemma ratRadRunG_mono (R₁ R₂ : ℕ → CPoly ℚ → EE → Option Bool)
    (hmono : ∀ n p t, (R₁ n p t).isSome = true → (R₂ n p t).isSome = true) (n : ℕ)
    (N D p' : CPoly ℚ) (e : EE) (h : (ratRadRunG R₁ n N D p' e).isSome = true) :
    (ratRadRunG R₂ n N D p' e).isSome = true := by
  unfold ratRadRunG at h ⊢
  split_ifs at h ⊢ with hok
  · exact hmono _ _ _ h
  · cases h

lemma linRadRunG_mono (R₁ R₂ : ℕ → CPoly ℚ → EE → Option Bool)
    (hmono : ∀ n p t, (R₁ n p t).isSome = true → (R₂ n p t).isSome = true) (k n : ℕ)
    (α β : ℚ) (rad e : ME) (h : (linRadRunG R₁ k n α β rad e).isSome = true) :
    (linRadRunG R₂ k n α β rad e).isSome = true := by
  obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp h
  unfold linRadRunG at h ⊢
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨P, hP, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  rw [he', Option.bind_some, hP, Option.bind_some, if_pos hok]
  exact hmono _ _ _ (by rw [h]; rfl)

end Curves.MT.Front
