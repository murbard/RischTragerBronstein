import RischTragerBronstein.Jacobian.CertCheckK

/-!
# One pole independent of the others, certified at one prime (a104)

On `y² = f(x)` with the poles `a₁, …, a_m` (all the roots of `S`) and ordinates `bᵢ`
(`bᵢ² = f(aᵢ)`), the residue of `y · (…)` at `(aᵢ, bᵢ)` is `cᵢ bᵢ` with `cᵢ ∈ ℚ(a₁, …, a_m)`. One of
them, `c_{i₀} b_{i₀}`, is outside the `ℚ`-span of the others as soon as `b_{i₀}` is outside the
field `ℚ(a₁, …, a_m, bᵢ (i ≠ i₀))`. This is certified at one prime `p` (`pCert`): `S` splits
modulo `p` into distinct roots, `f` is a nonzero square at all of them but one root `r₀` of the
irreducible factor `S_T` of `a_{i₀}`, where it is not a square. Then the field embeds into `ℚ_p`
with `a_{i₀} ↦ z₀` (the Hensel lift of `r₀`; Mathlib's extension of embeddings along splitting
polynomials, `exists_algHom_adjoin_of_splits_of_aeval`, then
`exists_algHom_adjoin_of_splits'`), and `b_{i₀}` would map to a square root of `f(z₀)`.

* `pCert`, **`pCert_sound`**: the facts in `ℚ_p` (Hensel's lemma, Euler's criterion);
* **`indep_of_padic`**: the residue outside the span.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup.PC

/-! ### The certificate at `p` -/

/-- **The certificate** at the prime `p` for `S` (`SZ`, over `ℤ`), its factor `S_T` (`STZ`) and `f`
(`fZ`): the roots `rs` of `S` modulo `p` (distinct, simple, as many as the degree), the root `r₀`
of `S_T` (simple) where `f` is a nonzero non-square, `f` a nonzero square at the other roots
(Euler's criterion). -/
def pCert (p : ℕ) (SZ STZ fZ : List ℤ) (rs : List ℕ) (r0 : ℕ) : Bool :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    let Sp := Jac.castL p SZ
    let Tp := Jac.castL p STZ
    let fp := Jac.castL p fZ
    let rz : List (ZMod p) := rs.map fun r : ℕ ↦ (r : ZMod p)
    let z0 : ZMod p := (r0 : ZMod p)
    p != 2 && decide (((SZ.getD (SZ.length - 1) 0 : ℤ) : ZMod p) ≠ 0) &&
      decide (rs.length + 1 = SZ.length) && decide rz.Nodup &&
      rz.all (fun r ↦ evalC Sp r == 0 && evalC (CPoly.deriv Sp) r != 0) &&
      evalC Tp z0 == 0 && evalC (CPoly.deriv Tp) z0 != 0 &&
      evalC fp z0 != 0 && evalC fp z0 ^ (p / 2) != 1 &&
      rz.all (fun r ↦ r == z0 || (evalC fp r != 0 && evalC fp r ^ (p / 2) == 1))
  else false

lemma pCert_prime {p : ℕ} {SZ STZ fZ : List ℤ} {rs : List ℕ} {r0 : ℕ}
    (h : pCert p SZ STZ fZ rs r0 = true) : p.Prime := by
  unfold pCert at h
  split_ifs at h with hp
  exact hp

section PAdic

variable {p : ℕ} [hp : Fact p.Prime]

lemma eval_castL (l : List ℤ) (s : ZMod p) :
    evalC (Jac.castL p l) s = ((toPoly l).map (Int.castRingHom (ZMod p))).eval s := by
  rw [evalC_eq, Jac.castL_eq]

lemma eval_castL_deriv (l : List ℤ) (s : ZMod p) :
    evalC (CPoly.deriv (Jac.castL p l)) s =
      ((derivative (toPoly l)).map (Int.castRingHom (ZMod p))).eval s := by
  rw [evalC_eq, CPoly.toPoly_deriv, Jac.castL_eq, Polynomial.derivative_map]

/-- The value at a `p`-adic integer, reduced. -/
lemma toZMod_aeval (l : List ℤ) (z : ℤ_[p]) :
    PadicInt.toZMod (aeval z (toPoly l)) =
      ((toPoly l).map (Int.castRingHom (ZMod p))).eval (PadicInt.toZMod z) := by
  rw [aeval_def, eval_map, hom_eval₂]
  congr 1
  ext n
  simp

lemma aeval_coe (l : List ℤ) (z : ℤ_[p]) :
    aeval (z : ℚ_[p]) (toPoly l) = ((aeval z (toPoly l) : ℤ_[p]) : ℚ_[p]) := by
  rw [show (z : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] z from rfl, aeval_algebraMap_apply]
  rfl

/-- **Hensel for a square root**: a unit of `ℤ_p` whose residue is a nonzero square. -/
lemma sq_of_res (hp2 : p ≠ 2) (u : ℤ_[p]) (t : ZMod p) (ht0 : t ≠ 0)
    (ht : t * t = PadicInt.toZMod u) : ∃ s : ℤ_[p], s * s = u := by
  set F : ℤ_[p][X] := X ^ 2 - Polynomial.C u with hF
  set a : ℤ_[p] := (t.val : ℤ_[p]) with ha_def
  have ha : PadicInt.toZMod a = t := by
    simp only [a, map_natCast, ZMod.natCast_zmod_val]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have hev : ∀ G : ℤ_[p][X], PadicInt.toZMod (G.aeval a) =
      (G.map PadicInt.toZMod).eval t := by
    intro G
    rw [Polynomial.aeval_def, Algebra.algebraMap_self, ← Polynomial.eval, ← ha, eval_map,
      eval₂_at_apply]
  have h1 : ‖(F.aeval a : ℚ_[p])‖ < 1 := by
    rw [EllDV.norm_lt_one_iff_toZMod, hev, hF]
    simp [Polynomial.map_sub, sq, ht]
  have h3 : ‖((derivative F).aeval a : ℚ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [EllDV.norm_lt_one_iff_toZMod, hev, hF]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_pow, eval_X]
    simp only [Nat.cast_ofNat, Polynomial.map_ofNat, eval_ofNat, pow_one, Polynomial.map_C,
      eval_C, map_ofNat]
    exact mul_ne_zero h2 (by simpa using ht0)
  obtain ⟨z, hz, -, -⟩ := hensels_lemma (F := F) (a := a) (by
    change ‖(F.aeval a : ℚ_[p])‖ < ‖((derivative F).aeval a : ℚ_[p])‖ ^ 2
    rw [h3, one_pow]; exact h1)
  refine ⟨z, ?_⟩
  rw [hF, Polynomial.aeval_def, Algebra.algebraMap_self, ← Polynomial.eval] at hz
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
  rw [← hz, sq]

/-- **No square root**: an element of `ℤ_p` whose residue is not a square. -/
lemma not_sq_of_res (u : ℤ_[p]) (hu0 : PadicInt.toZMod u ≠ 0)
    (hns : ¬ IsSquare (PadicInt.toZMod u)) (s : ℚ_[p]) : s * s ≠ (u : ℚ_[p]) := by
  intro hs
  have hu1 : ‖(u : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (Jac.isUnit_of_toZMod hu0)
  have hs1 : ‖s‖ = 1 := by
    have h2 : ‖s‖ * ‖s‖ = 1 := by rw [← norm_mul, hs, hu1]
    have h0 : 0 ≤ ‖s‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖s‖ - 1), sq_nonneg (‖s‖ + 1)]
  set w : ℤ_[p] := ⟨s, hs1.le⟩
  have hw : w * w = u := by
    apply Subtype.ext
    simp only [PadicInt.coe_mul]
    exact hs
  exact hns ⟨PadicInt.toZMod w, by rw [← map_mul, hw]⟩

/-- All the roots of a polynomial of degree `m` with `m` distinct known roots are known. -/
lemma root_mem_of_card {K : Type*} [Field K] (P : K[X]) (hP : P ≠ 0) {m : ℕ}
    (hdeg : P.natDegree = m) (z : Fin m → K) (hz : Function.Injective z)
    (hr : ∀ j, P.eval (z j) = 0) (w : K) (hw : P.eval w = 0) : ∃ j, w = z j := by
  classical
  by_contra hne
  push_neg at hne
  have hsub : insert w (Finset.univ.image z) ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hw
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      exact hr j
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h; exact hne j hj.symm),
    Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
  omega

/-- **The facts in `ℚ_p` behind `pCert`.** -/
theorem pCert_sound (SZ STZ fZ : List ℤ) (rs : List ℕ) (r0 : ℕ)
    (h : pCert p SZ STZ fZ rs r0 = true)
    (hdiv : ∀ w : ℚ_[p], aeval w (toPoly STZ) = 0 → aeval w (toPoly SZ) = 0) :
    ∃ z0 : ℚ_[p], aeval z0 (toPoly STZ) = 0 ∧ (∀ s : ℚ_[p], s * s ≠ aeval z0 (toPoly fZ)) ∧
      (∀ w : ℚ_[p], aeval w (toPoly SZ) = 0 → w ≠ z0 → ∃ s, s * s = aeval w (toPoly fZ)) ∧
      ((toPoly SZ).map (algebraMap ℤ ℚ_[p])).Splits := by
  classical
  unfold pCert at h
  rw [dif_pos hp.out] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, List.mem_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp2, hlc⟩, hlen⟩, hnd⟩, hroots⟩, hT0⟩, hT1⟩, hf0⟩, hf1⟩, hsq⟩ := h
  set m := rs.length with hm
  -- the lifts of the roots of `S`
  have hlift : ∀ j : Fin m, ∃ z : ℤ_[p], aeval z (toPoly SZ) = 0 ∧
      PadicInt.toZMod z = ((rs.get j : ℕ) : ZMod p) := by
    intro j
    obtain ⟨h1, h2⟩ := hroots _ ⟨rs.get j, List.get_mem rs j, rfl⟩
    exact Jac.hensel_root_red (toPoly SZ) _ (by rw [← eval_castL]; exact h1)
      (by rw [← eval_castL_deriv]; exact h2)
  choose zz hzz using hlift
  set Z : Fin m → ℚ_[p] := fun j ↦ (zz j : ℚ_[p]) with hZ
  have hres_inj : Function.Injective fun j : Fin m ↦ ((rs.get j : ℕ) : ZMod p) := by
    intro i j hij
    have hnd' : (rs.map fun r : ℕ ↦ (r : ZMod p)).Nodup := hnd
    have := (List.Nodup.get_inj_iff hnd' (i := Fin.cast (by simp [hm]) i)
      (j := Fin.cast (by simp [hm]) j)).mp (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hZinj : Function.Injective Z := by
    intro i j hij
    apply hres_inj
    have : zz i = zz j := Subtype.ext hij
    simp only
    rw [← (hzz i).2, ← (hzz j).2, this]
  set P : ℚ_[p][X] := (toPoly SZ).map (algebraMap ℤ ℚ_[p]) with hP
  have hPev : ∀ w : ℚ_[p], P.eval w = aeval w (toPoly SZ) := fun w ↦ by
    rw [hP, eval_map, aeval_def]
  have hZr : ∀ j, P.eval (Z j) = 0 := fun j ↦ by
    rw [hPev, hZ, aeval_coe, (hzz j).1]; rfl
  -- the degree
  have hlcZ : SZ.getD (SZ.length - 1) 0 ≠ 0 := fun h0 ↦ hlc (by rw [h0]; simp)
  have hdegZ : (toPoly SZ).natDegree = m := by
    have : (toPoly SZ).natDegree = SZ.length - 1 := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [coeff_toPoly]; exact hlcZ))
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_toPoly, List.getD_eq_default _ _ (by omega)]
    omega
  have hinjQ : Function.Injective (algebraMap ℤ ℚ_[p]) := (algebraMap ℤ ℚ_[p]).injective_int
  have hdegP : P.natDegree = m := by rw [hP, natDegree_map_eq_of_injective hinjQ, hdegZ]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [hP, Polynomial.map_eq_zero_iff hinjQ] at h0
    apply hlcZ
    rw [← coeff_toPoly, h0, coeff_zero]
  have hall : ∀ w : ℚ_[p], aeval w (toPoly SZ) = 0 → ∃ j, w = Z j := fun w hw ↦
    root_mem_of_card P hP0 hdegP Z hZinj hZr w (by rw [hPev]; exact hw)
  -- the lift of `r₀`
  obtain ⟨z0, hz0, hz0r⟩ := Jac.hensel_root_red (toPoly STZ) (r0 : ZMod p)
    (by rw [← eval_castL]; exact hT0) (by rw [← eval_castL_deriv]; exact hT1)
  have hz0T : aeval (z0 : ℚ_[p]) (toPoly STZ) = 0 := by rw [aeval_coe, hz0]; rfl
  obtain ⟨j0, hj0⟩ := hall _ (hdiv _ hz0T)
  have hr0 : ((rs.get j0 : ℕ) : ZMod p) = (r0 : ZMod p) := by
    rw [← (hzz j0).2, ← hz0r]
    congr 1
    exact (Subtype.ext hj0).symm
  refine ⟨z0, hz0T, ?_, ?_, ?_⟩
  · -- `f(z₀)` is not a square
    intro s hs
    rw [aeval_coe] at hs
    refine not_sq_of_res _ ?_ ?_ s hs
    · rw [toZMod_aeval, hz0r, ← eval_castL]; exact hf0
    · rw [toZMod_aeval, hz0r, ← eval_castL]
      intro hsqr
      exact hf1 ((ZMod.euler_criterion p hf0).mp hsqr)
  · -- a square at the other roots
    intro w hw hne
    obtain ⟨j, rfl⟩ := hall w hw
    have hj : j ≠ j0 := fun h ↦ hne (by rw [h, hj0])
    have hrj : ((rs.get j : ℕ) : ZMod p) ≠ (r0 : ZMod p) := by
      rw [← hr0]; exact fun h ↦ hj (hres_inj h)
    obtain h3 | ⟨h4, h5⟩ := hsq _ ⟨rs.get j, List.get_mem rs j, rfl⟩
    · exact absurd h3 hrj
    · obtain ⟨t, ht⟩ := (ZMod.euler_criterion p h4).mpr h5
      have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact h4 ht
      obtain ⟨s, hs⟩ := sq_of_res hp2 (aeval (zz j) (toPoly fZ)) t ht0 (by
        rw [toZMod_aeval, (hzz j).2, ← eval_castL, ht])
      refine ⟨(s : ℚ_[p]), ?_⟩
      rw [hZ, aeval_coe, ← hs]
      push_cast
      rfl
  · -- `S` splits in `ℚ_p`
    rw [splits_iff_card_roots]
    refine le_antisymm (card_roots' _) ?_
    rw [hdegP]
    have hsub : (Finset.univ.image Z).val ≤ P.roots := by
      rw [Multiset.le_iff_subset (Finset.univ.image Z).nodup]
      intro t ht
      rw [Finset.mem_val] at ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      rw [mem_roots hP0]; exact hZr j
    have := Multiset.card_le_card hsub
    rwa [Finset.card_val, Finset.card_image_of_injective _ hZinj, Finset.card_univ,
      Fintype.card_fin] at this

end PAdic

/-! ### The residue outside the span -/

section Indep

open IntermediateField

variable {F : Type*} [Field F] [CharZero F]

/-- **One residue outside the span of the others**, from the facts in `ℚ_p`. -/
theorem indep_of_padic (S ST f : ℚ[X]) (hS0 : S ≠ 0) {m : ℕ} (a : Fin m → F)
    (ha : Function.Injective a) (hSa : ∀ i, aeval (a i) S = 0) (b : Fin m → F)
    (hb : ∀ i, b i * b i = aeval (a i) f) (i₀ : Fin m) (hT : aeval (a i₀) ST = 0)
    (hirr : Irreducible ST) (p : ℕ) [Fact p.Prime] (z0 : ℚ_[p]) (hz0 : aeval z0 ST = 0)
    (hns : ∀ s : ℚ_[p], s * s ≠ aeval z0 f)
    (hsq : ∀ w : ℚ_[p], aeval w S = 0 → w ≠ z0 → ∃ s, s * s = aeval w f)
    (hsplit : (S.map (algebraMap ℚ ℚ_[p])).Splits)
    (c : Fin m → F) (hc : ∀ i, c i ∈ adjoin ℚ (Set.range a)) (hc0 : c i₀ ≠ 0) :
    c i₀ * b i₀ ∉ Submodule.span ℚ (Set.range fun i : {i // i ≠ i₀} ↦ c i * b i) := by
  classical
  set K₁ := adjoin ℚ (Set.range a) with hK₁
  have hamem : ∀ i, a i ∈ K₁ := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  have hint : ∀ i, IsIntegral ℚ (a i) := fun i ↦
    (IsAlgebraic.isIntegral ⟨S, hS0, hSa i⟩)
  -- step 1: `ℚ(a₁, …, a_m) → ℚ_p`, `a_{i₀} ↦ z₀`
  have hK : ∀ s ∈ Set.range a, IsIntegral ℚ s ∧
      ((minpoly ℚ s).map (algebraMap ℚ ℚ_[p])).Splits := by
    rintro s ⟨i, rfl⟩
    refine ⟨hint i, Splits.of_dvd hsplit ?_ (Polynomial.map_dvd _ (minpoly.dvd ℚ (a i) (hSa i)))⟩
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p]).injective).mpr hS0
  have hy : aeval z0 (minpoly ℚ (a i₀)) = 0 := by
    rw [← minpoly.eq_of_irreducible hirr hT, map_mul, hz0, zero_mul]
  obtain ⟨φ₁, hφ₁⟩ := exists_algHom_adjoin_of_splits_of_aeval hK (hamem i₀) hy
  -- step 2: the ordinates other than `b_{i₀}`
  set Sb : Set F := {t | ∃ i, i ≠ i₀ ∧ t = b i} with hSb
  have hfa : ∀ i, ((aeval (⟨a i, hamem i⟩ : K₁) f : K₁) : F) = aeval (a i) f := fun i ↦ by
    show K₁.val (aeval _ f) = _
    rw [← aeval_algHom_apply]; rfl
  have hK2 : ∀ s ∈ Sb, IsIntegral K₁ s ∧ ((minpoly K₁ s).map φ₁.toRingHom).Splits := by
    rintro s ⟨i, hi, rfl⟩
    set Q : K₁[X] := X ^ 2 - Polynomial.C (aeval (⟨a i, hamem i⟩ : K₁) f) with hQ
    have hQm : Q.Monic := monic_X_pow_sub_C _ (by norm_num)
    have hQb : aeval (b i) Q = 0 := by
      rw [hQ, map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply, hfa, sq,
        hb, sub_self]
    have hbi : IsIntegral K₁ (b i) := ⟨Q, hQm, by rwa [← aeval_def]⟩
    refine ⟨hbi, ?_⟩
    have hdvd := minpoly.dvd K₁ (b i) hQb
    have hQ0 : Q.map φ₁.toRingHom ≠ 0 := (hQm.map _).ne_zero
    refine Splits.of_dvd ?_ hQ0 (Polynomial.map_dvd _ hdvd)
    -- the image is `X² − f(w)`, `w = φ₁(aᵢ)` a root of `S` other than `z₀`
    set w : ℚ_[p] := φ₁ ⟨a i, hamem i⟩ with hw
    have hfw : φ₁ (aeval (⟨a i, hamem i⟩ : K₁) f) = aeval w f := by
      rw [hw, aeval_algHom_apply]
    have hSw : aeval w S = 0 := by
      rw [hw, aeval_algHom_apply]
      have : aeval (⟨a i, hamem i⟩ : K₁) S = 0 := by
        apply Subtype.ext
        show K₁.val (aeval _ S) = K₁.val 0
        rw [← aeval_algHom_apply, map_zero]
        exact hSa i
      rw [this, map_zero]
    have hwz : w ≠ z0 := by
      intro hwz
      rw [← hφ₁, hw] at hwz
      have := φ₁.injective hwz
      exact hi (ha (congrArg Subtype.val this))
    obtain ⟨s, hs⟩ := hsq w hSw hwz
    have : Q.map φ₁.toRingHom = (X - Polynomial.C s) * (X - Polynomial.C (-s)) := by
      rw [hQ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfw, ← hs, map_neg, sub_neg_eq_add]
      rw [Polynomial.C_mul]; ring
    rw [this]
    exact (Splits.X_sub_C s).mul (Splits.X_sub_C (-s))
  obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits' φ₁ hK2
  have hK₁E : ∀ t : K₁, (t : F) ∈ (adjoin K₁ Sb) := fun t ↦ by
    have := ((adjoin K₁ Sb).algebraMap_mem t)
    simpa using this
  have hbE : ∀ i, i ≠ i₀ → b i ∈ (adjoin K₁ Sb) := fun i hi ↦ subset_adjoin K₁ Sb ⟨i, hi, rfl⟩
  intro hmem
  -- `c_{i₀} b_{i₀}`, hence `b_{i₀}`, lies in `(adjoin K₁ Sb)`
  have hspan : ∀ t ∈ Submodule.span ℚ (Set.range fun i : {i // i ≠ i₀} ↦ c i * b i), t ∈ (adjoin K₁ Sb) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := ht
      exact (adjoin K₁ Sb).mul_mem (hK₁E ⟨c i, hc i⟩) (hbE i hi)
    | zero => exact (adjoin K₁ Sb).zero_mem
    | add t u _ _ ht hu => exact (adjoin K₁ Sb).add_mem ht hu
    | smul q t _ ht =>
      rw [Rat.smul_def]
      exact (adjoin K₁ Sb).mul_mem (hK₁E (q : K₁)) ht
  have hb0 : b i₀ ∈ (adjoin K₁ Sb) := by
    have h1 := hspan _ hmem
    have h2 : b i₀ = (c i₀)⁻¹ * (c i₀ * b i₀) := by field_simp
    rw [h2]
    exact (adjoin K₁ Sb).mul_mem ((adjoin K₁ Sb).inv_mem (hK₁E ⟨c i₀, hc i₀⟩)) h1
  -- its image would be a square root of `f(z₀)`
  apply hns (φ ⟨b i₀, hb0⟩)
  rw [← map_mul]
  have hsqE : (⟨b i₀, hb0⟩ : (adjoin K₁ Sb)) * ⟨b i₀, hb0⟩ =
      algebraMap K₁ (adjoin K₁ Sb) (aeval (⟨a i₀, hamem i₀⟩ : K₁) f) := by
    apply Subtype.ext
    simp only [MulMemClass.mk_mul_mk]
    rw [hb, ← hfa]
    rfl
  rw [hsqE]
  have := congrArg (fun g : K₁ →ₐ[ℚ] ℚ_[p] ↦ g (aeval (⟨a i₀, hamem i₀⟩ : K₁) f)) hφ
  rw [show φ (algebraMap K₁ (adjoin K₁ Sb) (aeval (⟨a i₀, hamem i₀⟩ : K₁) f)) =
    (φ.domRestrict K₁) (aeval (⟨a i₀, hamem i₀⟩ : K₁) f) from rfl, this, ← aeval_algHom_apply,
    hφ₁]

end Indep

end Sup.PC
