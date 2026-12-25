import RischTragerBronstein.Mixed.Ell3Twist
import RischTragerBronstein.Mixed.Ell3Abel
import RischTragerBronstein.Mixed.Ell3Rel

/-!
# From a principal divisor to the relation of `twist_indep` (a242)

The curve is `y³ = A(t) = a₂t² + a₁t + a₀` with rational coefficients, Jacobian
`W_B : Y² = X³ + B`. `Ell3Twist.twist_indep` excludes a relation
`n (u + v [ζ]) P₀ + (a + b [ζ]) e = 0` in `W_B(K)`, `K ∋ ζ, δ` a field with an endomorphism
`σ ζ = ζ`, `σ δ = ζ δ`; `Ell3Abel.abel3_points` turns a principal divisor on the curve over a
field `F` into a vanishing sum in `W_B(F̄)`. This file joins them.

* `mapP B f`: the map `W_B(K) → W_B(M)` of a homomorphism `f : K →ₐ[ℚ] M` (`mapP_some`,
  `mapP_injective`).
* `exists_sigma_lift`: the field `ℚ(ζ)(δ)` of `Ell3.exists_sigma` with its endomorphism, **and**
  a homomorphism to every field `M` with elements `ζ′² + ζ′ + 1 = 0`, `δ′³ = d`, sending
  `ζ ↦ ζ′`, `δ ↦ δ′`.
* **`twist_glue`**: `c ∈ ℚ` with `d = A(c)` not a rational cube, `a₀ = r₀³` with `r₀ ∈ ℚ`,
  `r₀ ≠ 0`; `F` any field of characteristic `0` with `ζ_F² + ζ_F + 1 = 0`, `δ_F³ = d`. The
  points are `(c, ζ_Fᵏ δ_F)` (`s i = true`) and `(0, r₀ ζ_Fᵏ)` (`s i = false`), distinct, with
  multiplicities `mᵢ`. If the rational point `P′ = (a₂ d, d (a₂² c + a₂a₁/2))` of the twist
  `Y² = X³ + B d²` is not torsion and `∑ mᵢ (pointᵢ) − (∑ mᵢ) ∞` is principal
  (`Sup.PrincipalMulN` over `F`), then the part over `t = c` is a multiple of the whole fibre:
  with `[ζ]ᵏ = u_k + v_k [ζ]` (`cUV`), `∑_{over c} mᵢ u_{kᵢ} = 0` and `∑_{over c} mᵢ v_{kᵢ} = 0`.
* `twist_glue_fibre`: with one point for each `k ∈ {0, 1, 2}` over `c` this says that the three
  multiplicities over `c` are equal.
* `twistPt_ns`: `P′` is a point of the twist (the hypothesis of `twist_glue` on `P′` is met).
* `certT`, **`twistRel_sound`** (the shape of `Ell3Rel.rel3_sound`): the Boolean certificate
  `certT kmax a₂ a₁ a₀ c s k md` — the height certificate `recQ1` of `P′` on the twist
  (`nt_of_recQ1`) and `(∑ mdᵢ u_{kᵢ}, ∑ mdᵢ v_{kᵢ}) ≠ (0, 0)` over the pole — excludes every
  relation `N D + ∑ aₖ Eₖ ∼ 0`, `N ≥ 1`, between the divisor `D = ∑ mdᵢ (c, ζᵏⁱ δ)` and the
  points `Eₖ` over `t = 0`.

Not here (see the report of a242): the reading of the points of `kyDecideRC` (elements of
`Kₘ ⊗ N`) as `(c, ζᵏ δ)`, the cube test of `d`, the branch in `kyDecideRC3` and the change of
`ky_decided_rel3` (completeness: `P′` torsion gives a relation).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Differential Differential.SuperData
  FFHeight

open scoped Classical

namespace Ell3

universe u

/-! ### The map of points of a homomorphism of fields -/

section MapP

variable {K : Type*} {M : Type*} [Field K] [CharZero K] [Field M] [CharZero M]

/-- **The map `W_B(K) → W_B(M)`** of a homomorphism `K → M` (`B` rational). -/
noncomputable def mapP (B : ℚ) (f : K →ₐ[ℚ] M) :
    (WS (algebraMap ℚ K B)).Point →+ (WS (algebraMap ℚ M B)).Point :=
  (FFHeight.castHom (ws_baseChange (K := M) B)).comp
    ((Point.map (W' := WS B) f).comp (FFHeight.castHom (ws_baseChange (K := K) B).symm))

lemma mapP_injective (B : ℚ) (f : K →ₐ[ℚ] M) : Function.Injective (mapP B f) :=
  (FFHeight.castHom_injective _).comp ((Point.map_injective _).comp (FFHeight.castHom_injective _))

lemma mapP_some (B : ℚ) (f : K →ₐ[ℚ] M) {x y : K}
    (h : (WS (algebraMap ℚ K B)).Nonsingular x y) :
    ∃ h', mapP B f (.some x y h) = .some (f x) (f y) h' := by
  have h0 : ((WS B)⁄K).Nonsingular x y := by rw [ws_baseChange]; exact h
  have h1 : ((WS B)⁄M).Nonsingular (f x) (f y) :=
    (baseChange_nonsingular (W := WS B) (f := f) f.toRingHom.injective x y).mpr h0
  rw [ws_baseChange] at h1
  refine ⟨h1, ?_⟩
  simp only [mapP, AddMonoidHom.comp_apply, FFHeight.castHom_some, Point.map_some]

end MapP

/-- Two points with equal coordinates. -/
lemma some_eq_of {M : Type*} [Field M] {B : M} {X X' Y Y' : M} (h3 : (WS B).Nonsingular X' Y')
    (hx : X' = X) (hy : Y' = Y) : ∃ hh, Point.some X' Y' h3 = Point.some X Y hh := by
  subst hx hy
  exact ⟨h3, rfl⟩

/-! ### The field `ℚ(ζ)(δ)` with its endomorphism and its homomorphisms -/

section Exists

private lemma irr2' : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  have hm : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro q hq
  rw [mem_roots hm.ne_zero, IsRoot.def] at hq
  simp only [eval_add, eval_pow, eval_X, eval_one] at hq
  nlinarith [sq_nonneg (2 * q + 1)]

/-- **`Ell3.exists_sigma` with the homomorphisms**: for `d` not a cube in `ℚ`, the field
`ℚ(ζ)(δ)`, `δ³ = d`, has an endomorphism fixing `ζ` with `δ ↦ ζ δ`, and maps to every field with
a primitive cube root of unity `ζ′` and a cube root `δ′` of `d`, by `ζ ↦ ζ′`, `δ ↦ δ′`. -/
theorem exists_sigma_lift (d : ℚ) (hd : ∀ q : ℚ, q ^ 3 ≠ d) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ζ δ : K) (σ : K →ₐ[ℚ] K),
      ζ ^ 2 + ζ + 1 = 0 ∧ δ ^ 3 = algebraMap ℚ K d ∧ δ ≠ 0 ∧ σ ζ = ζ ∧ σ δ = ζ * δ ∧
      ∀ (M : Type u) [Field M] [CharZero M] (ζ' δ' : M), ζ' ^ 2 + ζ' + 1 = 0 →
        δ' ^ 3 = algebraMap ℚ M d → ∃ j : K →+* M, j ζ = ζ' ∧ j δ = δ' := by
  have : Fact (Irreducible (X ^ 2 + X + 1 : ℚ[X])) := ⟨irr2'⟩
  let L := AdjoinRoot (X ^ 2 + X + 1 : ℚ[X])
  have h2 : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := irr2'.ne_zero
  have hfr : Module.finrank ℚ L = 2 := by
    rw [(AdjoinRoot.powerBasis h2).finrank, AdjoinRoot.powerBasis_dim]; compute_degree!
  have : Module.Finite ℚ L := (AdjoinRoot.powerBasis h2).finite
  have hirrQ : Irreducible (X ^ 3 - C d : ℚ[X]) :=
    (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_three).mpr hd
  have hnc : ∀ b : L, b ^ 3 ≠ algebraMap ℚ L d := by
    intro b hb
    have hmin : (X ^ 3 - C d : ℚ[X]) = minpoly ℚ b :=
      minpoly.eq_of_irreducible_of_monic hirrQ (by simp [hb])
        (monic_X_pow_sub_C d (by norm_num))
    have hle := minpoly.natDegree_le (A := ℚ) b
    rw [← hmin, hfr, natDegree_X_pow_sub_C] at hle
    omega
  have : Fact (Irreducible (X ^ 3 - C (algebraMap ℚ L d) : L[X])) :=
    ⟨(X_pow_sub_C_irreducible_iff_of_prime Nat.prime_three).mpr hnc⟩
  let K := AdjoinRoot (X ^ 3 - C (algebraMap ℚ L d) : L[X])
  let ζL : L := AdjoinRoot.root _
  have hζL : ζL ^ 2 + ζL + 1 = 0 := by
    have := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : ℚ[X])
    simpa [eval₂_add, eval₂_pow] using this
  let ζ : K := AdjoinRoot.of _ ζL
  let δ : K := AdjoinRoot.root _
  have hδ : δ ^ 3 = AdjoinRoot.of _ (algebraMap ℚ L d) := by
    have := AdjoinRoot.eval₂_root (X ^ 3 - C (algebraMap ℚ L d) : L[X])
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at this
    exact sub_eq_zero.mp this
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have := congrArg (AdjoinRoot.of (X ^ 3 - C (algebraMap ℚ L d) : L[X])) hζL
    simpa using this
  have hK0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hζ3 : ζ ^ 3 = 1 := zeta_cube hζ
  have hσ0 : (X ^ 3 - C (algebraMap ℚ L d) : L[X]).eval₂ (AdjoinRoot.of _) (ζ * δ) = 0 := by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, mul_pow, hζ3, one_mul, hδ, sub_self]
  let σL : K →+* K := AdjoinRoot.lift (AdjoinRoot.of _) (ζ * δ) hσ0
  have hdK : AdjoinRoot.of (X ^ 3 - C (algebraMap ℚ L d) : L[X]) (algebraMap ℚ L d) =
      algebraMap ℚ K d := by
    simp only [eq_ratCast, map_ratCast]
  refine ⟨K, inferInstance, hK0, ζ, δ, σL.toRatAlgHom, hζ, hδ.trans hdK, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h3 : algebraMap ℚ K d = 0 := by rw [← hδ.trans hdK, h0]; ring
    have hd0 : d = 0 := (map_eq_zero _).mp h3
    exact hd 0 (by rw [hd0]; ring)
  · exact AdjoinRoot.lift_of hσ0
  · exact AdjoinRoot.lift_root hσ0
  · intro M _ _ ζ' δ' hζ' hδ'
    have h1 : (X ^ 2 + X + 1 : ℚ[X]).eval₂ (algebraMap ℚ M) ζ' = 0 := by
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      exact hζ'
    let jL : L →+* M := AdjoinRoot.lift (algebraMap ℚ M) ζ' h1
    have hjd : jL (algebraMap ℚ L d) = algebraMap ℚ M d := by
      simp only [eq_ratCast, map_ratCast]
    have h2' : (X ^ 3 - C (algebraMap ℚ L d) : L[X]).eval₂ jL δ' = 0 := by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hjd, hδ', sub_self]
    refine ⟨AdjoinRoot.lift jL δ' h2', ?_, ?_⟩
    · have e1 : AdjoinRoot.lift jL δ' h2' ζ = jL ζL := AdjoinRoot.lift_of h2'
      rw [e1]
      exact AdjoinRoot.lift_root h1
    · exact AdjoinRoot.lift_root h2'

end Exists

/-! ### The glue -/

section Glue

variable {F : Type u} [Field F] [CharZero F]

local notation "Kb" => AlgebraicClosure F

/-- The point `P′ = (a₂ d, d (a₂² c + a₂a₁/2))` is on the twist `Y² = X³ + B d²`,
`d = A(c)`. -/
lemma twistPt_eq (a2 a1 a0 c d : ℚ) (hdd : d = a2 * c ^ 2 + a1 * c + a0) :
    (d * (a2 ^ 2 * c + SuperData.hC3 a2 a1)) ^ 2 =
      (a2 * d) ^ 3 + SuperData.B3 a2 a1 a0 * d ^ 2 := by
  subst hdd
  simp only [SuperData.B3, SuperData.hC3]; ring

/-- `P′` is a (nonsingular) point of the twist when `B ≠ 0` and `d ≠ 0`. -/
lemma twistPt_ns (a2 a1 a0 c d : ℚ) (hdd : d = a2 * c ^ 2 + a1 * c + a0)
    (hB : SuperData.B3 a2 a1 a0 ≠ 0) (hd0 : d ≠ 0) :
    (WS (SuperData.B3 a2 a1 a0 * d ^ 2)).Nonsingular (a2 * d)
      (d * (a2 ^ 2 * c + SuperData.hC3 a2 a1)) :=
  ws_ns (mul_ne_zero hB (pow_ne_zero 2 hd0)) (twistPt_eq a2 a1 a0 c d hdd)

set_option maxHeartbeats 1600000 in
-- Abel's theorem on `F̄`, the pull-back to `ℚ(ζ)(δ)` and the Galois step
/-- **A principal divisor supported over a pole with irrational ordinates and over `t = 0`** has
equal multiplicities along `[ζ]` over the pole, when the rational point of the cubic twist is not
torsion. -/
theorem twist_glue (ζF δF : F) (hζF : ζF ^ 2 + ζF + 1 = 0) (a2 a1 a0 : ℚ) (ha2 : a2 ≠ 0)
    (hB : SuperData.B3 a2 a1 a0 ≠ 0) (c r0 d : ℚ) (hr0 : r0 ≠ 0) (hr3 : r0 ^ 3 = a0)
    (hdd : d = a2 * c ^ 2 + a1 * c + a0) (hd : ∀ q : ℚ, q ^ 3 ≠ d) (hδF : δF ^ 3 = (d : F))
    (P' : (WS (SuperData.B3 a2 a1 a0 * d ^ 2)).Point)
    (hP'c : ∃ hc, P' = Point.some (a2 * d) (d * (a2 ^ 2 * c + SuperData.hC3 a2 a1)) hc)
    (hP' : ∀ n : ℤ, n • P' = 0 → n = 0)
    {R : ℕ} (s : Fin R → Bool) (k : Fin R → ℕ)
    (hinj : Function.Injective fun i ↦
      ((if s i then (c : F) else 0), (if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i)))
    (m : Fin R → ℕ)
    (h : Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 (fun i ↦ if s i then (c : F) else 0)
      (fun i ↦ if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i) m 1) :
    (∑ i, if s i then (m i : ℤ) * (cUV (k i)).1 else 0) = 0 ∧
      (∑ i, if s i then (m i : ℤ) * (cUV (k i)).2 else 0) = 0 := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; norm_num)
  have hζF3 : ζF ^ 3 = 1 := zeta_cube hζF
  have hζF0 : ζF ≠ 0 := zeta_ne hζF
  have hδF0 : δF ≠ 0 := by
    intro h0
    rw [h0] at hδF
    have h1 : ((d : ℚ) : F) = 0 := by rw [← hδF]; ring
    exact hd0 (by exact_mod_cast h1)
  have hβ0 : ∀ i, (if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i) ≠ 0 := fun i ↦ by
    split_ifs
    · exact mul_ne_zero (pow_ne_zero _ hζF0) hδF0
    · exact mul_ne_zero (by exact_mod_cast hr0) (pow_ne_zero _ hζF0)
  have hon : ∀ i, (if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i) ^ 3 =
      (a2 : F) * (if s i then (c : F) else 0) ^ 2 + (a1 : F) * (if s i then (c : F) else 0) +
        (a0 : F) := fun i ↦ by
    have hz : (ζF ^ k i) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζF3, one_pow]
    split_ifs
    · rw [mul_pow, hz, one_mul, hδF, hdd]; push_cast; ring
    · rw [mul_pow, hz, mul_one, ← hr3]; push_cast; ring
  obtain ⟨ψ, hψ, hsum⟩ := abel3_points a2 a1 a0 ha2 hB (fun i ↦ if s i then (c : F) else 0)
    (fun i ↦ if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i) hβ0 hon hinj m h
  -- the field `ℚ(ζ)(δ)` and its map to `F̄`
  have hζM : (algebraMap F Kb ζF) ^ 2 + algebraMap F Kb ζF + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (algebraMap F Kb), ← map_add, hζF, map_zero]
  have hδM : (algebraMap F Kb δF) ^ 3 = algebraMap ℚ Kb d := by
    rw [← map_pow, hδF, eq_ratCast, map_ratCast]
  have hδM0 : algebraMap F Kb δF ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F Kb).injective).mpr hδF0
  have hdKb : ((d : ℚ) : Kb) = (algebraMap F Kb δF) ^ 3 := by
    rw [hδM, eq_ratCast]
  obtain ⟨K, instK, instC, ζ, δ, σ, hζ, hδ, hδ0, hσζ, hσδ, hlift⟩ := exists_sigma_lift.{u} d hd
  obtain ⟨j, hjζ, hjδ⟩ := hlift Kb (algebraMap F Kb ζF) (algebraMap F Kb δF) hζM hδM
  have hjA : ∀ x : K, j.toRatAlgHom x = j x := fun _ ↦ rfl
  have hBK : algebraMap ℚ K (SuperData.B3 a2 a1 a0) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hB
  -- the two base points in `W_B(ℚ(ζ)(δ))`
  obtain ⟨hc, hP'e⟩ := hP'c
  have hon0 : r0 ^ 3 = a2 * (0 : ℚ) ^ 2 + a1 * 0 + a0 := by rw [hr3]; ring
  have hP0e : ∃ h', twHom (B := SuperData.B3 a2 a1 a0) hδ hδ0 P' =
      .some (δ⁻¹ ^ 2 * algebraMap ℚ K (a2 * d))
        (δ⁻¹ ^ 3 * algebraMap ℚ K (d * (a2 ^ 2 * c + SuperData.hC3 a2 a1))) h' := by
    rw [hP'e]
    exact twHom_some hδ hδ0 hc
  have heKe : ∃ h', iotaQ K (SuperData.B3 a2 a1 a0) (p0 a2 a1 a0 hB 0 r0 hon0) =
      .some (algebraMap ℚ K (a2 * r0)) (algebraMap ℚ K (a2 ^ 2 * 0 + SuperData.hC3 a2 a1)) h' :=
    iotaQ_some (K := K) (SuperData.B3 a2 a1 a0) (ws_ns hB (p0_eq a2 a1 a0 0 r0 hon0))
  -- every point of the divisor is the image of a point of `W_B(ℚ(ζ)(δ))`
  have hQc : ∀ i, ∃ hh, mapP (SuperData.B3 a2 a1 a0) j.toRatAlgHom
      ((mulZ hζ)^[k i] (if s i then twHom (B := SuperData.B3 a2 a1 a0) hδ hδ0 P'
        else iotaQ K (SuperData.B3 a2 a1 a0) (p0 a2 a1 a0 hB 0 r0 hon0))) =
      Point.some ((a2 : Kb) * algebraMap F Kb (if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i))
        ((a2 : Kb) ^ 2 * algebraMap F Kb (if s i then (c : F) else 0) +
          SuperData.hC3 (a2 : Kb) (a1 : Kb)) hh := fun i ↦ by
    rcases hsi : s i with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, e1⟩ := heKe
      rw [e1]
      obtain ⟨h2, e2⟩ := mulZ_iter_some hζ h1 (k i)
      rw [e2]
      obtain ⟨h3, e3⟩ := mapP_some (SuperData.B3 a2 a1 a0) j.toRatAlgHom h2
      rw [e3]
      refine some_eq_of h3 ?_ ?_
      · simp only [hjA, map_mul, map_pow, hjζ, eq_ratCast, map_ratCast]
        ring
      · simp only [hjA, map_zero, eq_ratCast, map_ratCast, SuperData.hC3]
        push_cast; ring
    · simp only [↓reduceIte]
      obtain ⟨h1, e1⟩ := hP0e
      rw [e1]
      obtain ⟨h2, e2⟩ := mulZ_iter_some hζ h1 (k i)
      rw [e2]
      obtain ⟨h3, e3⟩ := mapP_some (SuperData.B3 a2 a1 a0) j.toRatAlgHom h2
      rw [e3]
      refine some_eq_of h3 ?_ ?_
      · simp only [hjA, map_mul, map_pow, map_inv₀, hjζ, hjδ, eq_ratCast, map_ratCast]
        rw [hdKb]
        field_simp
      · simp only [hjA, map_mul, map_pow, map_inv₀, hjδ, eq_ratCast, map_ratCast,
          SuperData.hC3]
        push_cast
        rw [hdKb]
        field_simp
  -- the sum vanishes in `W_B(ℚ(ζ)(δ))`
  have hsumK : ∑ i, (m i : ℤ) • (mulZ hζ)^[k i]
      (if s i then twHom (B := SuperData.B3 a2 a1 a0) hδ hδ0 P'
        else iotaQ K (SuperData.B3 a2 a1 a0) (p0 a2 a1 a0 hB 0 r0 hon0)) = 0 := by
    apply mapP_injective (SuperData.B3 a2 a1 a0) j.toRatAlgHom
    rw [map_sum, map_zero, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hns, e1⟩ := hψ i
    obtain ⟨hh, e2⟩ := hQc i
    rw [map_zsmul, e1, e2]
  -- the decomposition along `[ζ]`
  have hQd : ∀ i, (m i : ℤ) • (mulZ hζ)^[k i]
      (if s i then twHom (B := SuperData.B3 a2 a1 a0) hδ hδ0 P'
        else iotaQ K (SuperData.B3 a2 a1 a0) (p0 a2 a1 a0 hB 0 r0 hon0)) =
      ((if s i then (m i : ℤ) * (cUV (k i)).1 else 0) •
          twHom (B := SuperData.B3 a2 a1 a0) hδ hδ0 P' +
        (if s i then (m i : ℤ) * (cUV (k i)).2 else 0) •
          mulZ hζ (twHom (B := SuperData.B3 a2 a1 a0) hδ hδ0 P')) +
      ((if s i then 0 else (m i : ℤ) * (cUV (k i)).1) •
          iotaQ K (SuperData.B3 a2 a1 a0) (p0 a2 a1 a0 hB 0 r0 hon0) +
        (if s i then 0 else (m i : ℤ) * (cUV (k i)).2) •
          mulZ hζ (iotaQ K (SuperData.B3 a2 a1 a0) (p0 a2 a1 a0 hB 0 r0 hon0))) := fun i ↦ by
    rw [mulZ_iter hζ hBK]
    rcases hsi : s i with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, zero_add, smul_add, smul_smul]
    · simp only [↓reduceIte, zero_smul, add_zero, smul_add, smul_smul]
  simp only [hQd, Finset.sum_add_distrib, ← Finset.sum_smul] at hsumK
  by_contra hne
  refine twist_indep hζ hB hδ hδ0 σ hσζ hσδ P' hP' (p0 a2 a1 a0 hB 0 r0 hon0) 1
    (∑ i, if s i then (m i : ℤ) * (cUV (k i)).1 else 0)
    (∑ i, if s i then (m i : ℤ) * (cUV (k i)).2 else 0)
    (∑ i, if s i then 0 else (m i : ℤ) * (cUV (k i)).1)
    (∑ i, if s i then 0 else (m i : ℤ) * (cUV (k i)).2)
    one_ne_zero (not_and_or.mp hne) ?_
  rw [one_smul]
  exact hsumK

/-- **One point for each `k = 0, 1, 2` over the pole**: the three multiplicities are equal. With
the points `(c, δ)`, `(c, ζδ)`, `(c, ζ²δ)` first (multiplicities `m 0`, `m 1`, `m 2`) and points
`(0, r₀ ζᵏ)` after them. -/
theorem twist_glue_fibre (ζF δF : F) (hζF : ζF ^ 2 + ζF + 1 = 0) (a2 a1 a0 : ℚ) (ha2 : a2 ≠ 0)
    (hB : SuperData.B3 a2 a1 a0 ≠ 0) (c r0 d : ℚ) (hr0 : r0 ≠ 0) (hr3 : r0 ^ 3 = a0)
    (hdd : d = a2 * c ^ 2 + a1 * c + a0) (hd : ∀ q : ℚ, q ^ 3 ≠ d) (hδF : δF ^ 3 = (d : F))
    (P' : (WS (SuperData.B3 a2 a1 a0 * d ^ 2)).Point)
    (hP'c : ∃ hc, P' = Point.some (a2 * d) (d * (a2 ^ 2 * c + SuperData.hC3 a2 a1)) hc)
    (hP' : ∀ n : ℤ, n • P' = 0 → n = 0)
    {R : ℕ} (k : Fin (3 + R) → ℕ) (hk : ∀ i : Fin (3 + R), (i : ℕ) < 3 → k i = i)
    (hinj : Function.Injective fun i : Fin (3 + R) ↦
      ((if decide ((i : ℕ) < 3) then (c : F) else 0),
        (if decide ((i : ℕ) < 3) then ζF ^ k i * δF else (r0 : F) * ζF ^ k i)))
    (m : Fin (3 + R) → ℕ)
    (h : Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2
      (fun i : Fin (3 + R) ↦ if decide ((i : ℕ) < 3) then (c : F) else 0)
      (fun i : Fin (3 + R) ↦
        if decide ((i : ℕ) < 3) then ζF ^ k i * δF else (r0 : F) * ζF ^ k i) m 1) :
    m ⟨0, by omega⟩ = m ⟨1, by omega⟩ ∧ m ⟨1, by omega⟩ = m ⟨2, by omega⟩ := by
  obtain ⟨hu, hv⟩ := twist_glue ζF δF hζF a2 a1 a0 ha2 hB c r0 d hr0 hr3 hdd hd hδF P' hP'c hP'
    (fun i : Fin (3 + R) ↦ decide ((i : ℕ) < 3)) k hinj m h
  have hsplit : ∀ g : Fin (3 + R) → ℤ, (∀ i : Fin (3 + R), ¬ (i : ℕ) < 3 → g i = 0) →
      ∑ i, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
    intro g hg
    rw [Fin.sum_univ_add]
    have hz : ∑ i : Fin R, g (Fin.natAdd 3 i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hg _ (by simp [Fin.natAdd])
    rw [hz, add_zero, Fin.sum_univ_three]
    rfl
  rw [hsplit _ (fun i hi ↦ by simp [hi])] at hu hv
  have k0 := hk ⟨0, by omega⟩ (by norm_num)
  have k1 := hk ⟨1, by omega⟩ (by norm_num)
  have k2 := hk ⟨2, by omega⟩ (by norm_num)
  simp only [k0, k1, k2, cUV, Nat.zero_lt_succ, Nat.one_lt_ofNat, decide_true,
    ↓reduceIte, show (2 : ℕ) < 3 by norm_num] at hu hv
  constructor <;> omega

end Glue

/-! ### The certificate -/

section Cert

variable {F : Type u} [Field F] [CharZero F]

/-- **The independence certificate of a pole `t = c` with irrational ordinates** at height
level `kmax`: the rational point `P′` of the cubic twist is not torsion (`recQ1`), and the
divisor `∑ mdᵢ (c, ζᵏⁱ δ)` (the points with `s i = true`) is not a multiple of the fibre. -/
def certT (kmax : ℕ) (a2 a1 a0 c : ℚ) {R : ℕ} (s : Fin R → Bool) (k : Fin R → ℕ)
    (md : Fin R → ℕ) : Bool :=
  recQ1 kmax 0 (SuperData.B3 a2 a1 a0 * (a2 * c ^ 2 + a1 * c + a0) ^ 2)
    (some (a2 * (a2 * c ^ 2 + a1 * c + a0),
      (a2 * c ^ 2 + a1 * c + a0) * (a2 ^ 2 * c + SuperData.hC3 a2 a1))) &&
  (decide ((∑ i, if s i then (md i : ℤ) * (cUV (k i)).1 else 0) ≠ 0) ||
    decide ((∑ i, if s i then (md i : ℤ) * (cUV (k i)).2 else 0) ≠ 0))

/-- **Soundness**: a passing certificate excludes every relation `N D + ∑ aₖ Eₖ ∼ 0`, `N ≥ 1`
(the multiplicities `N mdᵢ` over the pole, any `avᵢ` over `t = 0`). -/
theorem twistRel_sound (ζF δF : F) (hζF : ζF ^ 2 + ζF + 1 = 0) (a2 a1 a0 : ℚ) (ha2 : a2 ≠ 0)
    (hB : SuperData.B3 a2 a1 a0 ≠ 0) (c r0 : ℚ) (hr0 : r0 ≠ 0) (hr3 : r0 ^ 3 = a0)
    (hd : ∀ q : ℚ, q ^ 3 ≠ a2 * c ^ 2 + a1 * c + a0)
    (hδF : δF ^ 3 = ((a2 * c ^ 2 + a1 * c + a0 : ℚ) : F))
    {R : ℕ} (s : Fin R → Bool) (k : Fin R → ℕ)
    (hinj : Function.Injective fun i ↦
      ((if s i then (c : F) else 0), (if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i)))
    (md : Fin R → ℕ) {kmax : ℕ} (hc : certT kmax a2 a1 a0 c s k md = true)
    (N : ℕ) (hN : 1 ≤ N) (av : Fin R → ℕ) :
    ¬ Sup.PrincipalMulN (quadF F a2 a1 a0) 3 2 (fun i ↦ if s i then (c : F) else 0)
      (fun i ↦ if s i then ζF ^ k i * δF else (r0 : F) * ζF ^ k i)
      (fun i ↦ if s i then N * md i else av i) 1 := by
  intro hpm
  unfold certT at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hrec, hne⟩ := hc
  have hd0 : a2 * c ^ 2 + a1 * c + a0 ≠ 0 := fun h0 ↦ hd 0 (by rw [h0]; norm_num)
  have hBd : SuperData.B3 a2 a1 a0 * (a2 * c ^ 2 + a1 * c + a0) ^ 2 ≠ 0 :=
    mul_ne_zero hB (pow_ne_zero 2 hd0)
  have hns := twistPt_ns a2 a1 a0 c _ rfl hB hd0
  have hP' : ∀ n : ℤ, n • (Point.some _ _ hns) = 0 → n = 0 :=
    nt_of_recQ1 hBd (p := some (a2 * (a2 * c ^ 2 + a1 * c + a0),
      (a2 * c ^ 2 + a1 * c + a0) * (a2 ^ 2 * c + SuperData.hC3 a2 a1)))
      (P := Point.some _ _ hns) ⟨rfl, rfl⟩ hrec
  obtain ⟨hu, hv⟩ := twist_glue ζF δF hζF a2 a1 a0 ha2 hB c r0 _ hr0 hr3 rfl hd hδF
    (Point.some _ _ hns) ⟨hns, rfl⟩ hP' s k hinj _ hpm
  have e1 : ∀ w : ℕ → ℤ,
      (∑ i, if s i then (((if s i then N * md i else av i : ℕ) : ℕ) : ℤ) * w (k i) else 0) =
        (N : ℤ) * ∑ i, if s i then (md i : ℤ) * w (k i) else 0 := by
    intro w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hsi : s i = true
    · simp only [hsi, ↓reduceIte]
      push_cast
      ring
    · simp [hsi]
  rw [e1 fun j ↦ (cUV j).1] at hu
  rw [e1 fun j ↦ (cUV j).2] at hv
  have hN0 : (N : ℤ) ≠ 0 := by
    have : (0 : ℤ) < N := by exact_mod_cast hN
    exact this.ne'
  rcases hne with h1 | h1
  · exact h1 ((mul_eq_zero.mp hu).resolve_left hN0)
  · exact h1 ((mul_eq_zero.mp hv).resolve_left hN0)

end Cert

end Ell3
