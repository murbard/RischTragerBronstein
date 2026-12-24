import RischTragerBronstein.Mixed.Ell3CM
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Cube roots at a pole whose ordinate is irrational: the cubic twist and the Galois step

`kyIndep3` (`KYIndep3.lean`) certifies the independence of a residue class of `y³ = A(t)`
(`A` a quadratic with rational coefficients, Jacobian `W_B : Y² = X³ + B`) from the classes
over `t = 0` only when the points over the poles have ordinates in `ℚ · ζʲ`. For a pole `t = c`
(`c ∈ ℚ`) with `d = A(c)` not a cube the points are `(c, ζᵏ δ)`, `δ³ = d`, i.e. `[ζ]ᵏ P₀` with
`P₀ = (a₂ δ, Y₀) ∈ W_B(ℚ(δ))`, and `P₀` is the image of the **rational** point
`P′ = (a₂ d, d Y₀)` of the cubic twist `W_{B d²} : Y² = X³ + B d²` under
`(X, Y) ↦ (X/δ², Y/d)` (`twHom`).

* `eis_norm`, `galois_step` (abelian groups with an endomorphism `z`, `1 + z + z² = 0`, and an
  endomorphism `s` commuting with `z`): if `s P = z P`, `s e = e` and
  `n (u + v z) P + (a + b z) e = 0`, then `3 n (u² − u v + v²) P = 0`.
* `galP B σ`: the action of a field automorphism on `W_B(K)`; `galP_mulZ`, `galP_iotaQ`,
  `galP_twHom` (`σ δ = ζ δ` gives `σ P₀ = [ζ] P₀`).
* **`twist_indep`**: let `σ` be an automorphism of `K` with `σ ζ = ζ`, `σ δ = ζ δ`. If the
  rational point `P′` of the twist is not torsion, then for every rational point `e` of `W_B`
  and all integers `n ≠ 0`, `(u, v) ≠ (0, 0)`, `a`, `b`:
  `n (u + v [ζ]) P₀ + (a + b [ζ]) e ≠ 0` in `W_B(K)`. So a class `(u + v [ζ]) P₀` supported
  over such a pole is independent of the classes over `t = 0` as soon as `P′` is not torsion
  (a one-point height certificate over `ℚ`, `recQ1`, on the twist).

* **`exists_sigma`**: for `d` not a cube in `ℚ` such a field exists: `K = ℚ(ζ)(δ)`, with an
  endomorphism `σ` fixing `ζ` and sending `δ` to `ζ δ` (`X³ − d` stays irreducible over `ℚ(ζ)`
  by degrees). So the hypotheses of `twist_indep` are not empty.

Not here: the transport of `σ` to the field of the points of the decider, the reading of the
data of `kyDecideRC` (points `(c, ζᵏ δ)` in `Kₘ ⊗ N`), the link with `PrincipalMulN` (Abel's
theorem for such points is `Ell3Abel.abel3_points`), several poles.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical

namespace Ell3

/-! ### The Galois step in an abelian group -/

section Abstract

variable {G : Type*} [AddCommGroup G] (z : G →+ G) (hz : ∀ P, P + z P + z (z P) = 0)
include hz

/-- `(c + d z) P = 0` gives `(c² − c d + d²) P = 0`. -/
lemma eis_norm (P : G) (c d : ℤ) (h : c • P + d • z P = 0) :
    (c ^ 2 - c * d + d ^ 2) • P = 0 := by
  have hzz : z (z P) = -P - z P := by rw [← sub_eq_zero, ← hz P]; abel
  have h2 : (-d) • P + (c - d) • z P = 0 := by
    have h' := congrArg z h
    rw [map_add, map_zsmul, map_zsmul, map_zero, hzz] at h'
    rw [← h']; module
  have e : (c ^ 2 - c * d + d ^ 2) • P =
      (c - d) • (c • P + d • z P) - d • ((-d) • P + (c - d) • z P) := by module
  rw [e, h, h2, smul_zero, smul_zero, sub_zero]

/-- **The Galois step**: `s` commutes with `z`, `s P = z P`, `s e = e`; a relation
`n (u + v z) P + (a + b z) e = 0` gives `3 n (u² − u v + v²) P = 0`. -/
lemma galois_step (s : G →+ G) (hs : ∀ P, s (z P) = z (s P)) (P e : G) (hP : s P = z P)
    (he : s e = e) (n u v a b : ℤ)
    (h : n • (u • P + v • z P) + (a • e + b • z e) = 0) :
    (n * ((u + v) ^ 2 + (u + v) * (u - 2 * v) + (u - 2 * v) ^ 2)) • P = 0 := by
  have hzz : z (z P) = -P - z P := by rw [← sub_eq_zero, ← hz P]; abel
  have h' := congrArg s h
  simp only [map_add, map_zsmul, map_zero, hs, hP, he] at h'
  rw [hzz] at h'
  have hd : (-(u + v)) • (n • P) + (u - 2 * v) • z (n • P) = 0 := by
    rw [map_zsmul]
    have e1 : (-(u + v)) • (n • P) + (u - 2 * v) • (n • z P) =
        (n • (u • z P + v • (-P - z P)) + (a • e + b • z e)) -
          (n • (u • P + v • z P) + (a • e + b • z e)) := by module
    rw [e1, h', h, sub_zero]
  have key := eis_norm z hz (n • P) _ _ hd
  rw [smul_smul] at key
  have e2 : n * ((u + v) ^ 2 + (u + v) * (u - 2 * v) + (u - 2 * v) ^ 2) =
      ((-(u + v)) ^ 2 - -(u + v) * (u - 2 * v) + (u - 2 * v) ^ 2) * n := by ring
  rw [e2]; exact key

end Abstract

/-- The norm form of the step does not vanish. -/
lemma eis3_ne {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0) :
    (u + v) ^ 2 + (u + v) * (u - 2 * v) + (u - 2 * v) ^ 2 ≠ 0 := by
  intro h0
  have hv2 : v ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * u - v)]
  have hu2 : u ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * v - u)]
  have hv : v = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hv2 (sq_nonneg v))
  have hu : u = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hu2 (sq_nonneg u))
  rcases huv with h | h
  · exact h hu
  · exact h hv

/-! ### The action of an automorphism, and the cubic twist -/

section Curve

variable {K : Type*} [Field K] [CharZero K]

/-- **The action of an automorphism of `K` on `W_B(K)`** (`B` rational). -/
noncomputable def galP (B : ℚ) (σ : K →ₐ[ℚ] K) :
    (WS (algebraMap ℚ K B)).Point →+ (WS (algebraMap ℚ K B)).Point :=
  (FFHeight.castHom (ws_baseChange (K := K) B)).comp
    ((Point.map (W' := WS B) σ).comp (FFHeight.castHom (ws_baseChange (K := K) B).symm))

lemma galP_some (B : ℚ) (σ : K →ₐ[ℚ] K) {x y : K}
    (h : (WS (algebraMap ℚ K B)).Nonsingular x y) :
    ∃ h', galP B σ (.some x y h) = .some (σ x) (σ y) h' := by
  have h0 : ((WS B)⁄K).Nonsingular x y := by rw [ws_baseChange]; exact h
  have h1 : ((WS B)⁄K).Nonsingular (σ x) (σ y) :=
    (baseChange_nonsingular (W := WS B) (f := σ) σ.toRingHom.injective x y).mpr h0
  rw [ws_baseChange] at h1
  refine ⟨h1, ?_⟩
  simp only [galP, AddMonoidHom.comp_apply, FFHeight.castHom_some, Point.map_some]

variable {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)

include hζ in
lemma galP_mulZ (B : ℚ) (σ : K →ₐ[ℚ] K) (hσζ : σ ζ = ζ) (P : (WS (algebraMap ℚ K B)).Point) :
    galP B σ (mulZ hζ P) = mulZ hζ (galP B σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · change galP B σ (mulZ hζ 0) = mulZ hζ (galP B σ 0)
    rw [map_zero, map_zero, map_zero]
  · rw [mulZ_some]
    obtain ⟨h1, e1⟩ := galP_some B σ (ns_mulZ hζ h)
    obtain ⟨h2, e2⟩ := galP_some B σ h
    rw [e1, e2, mulZ_some, Point.some.injEq]
    exact ⟨by rw [map_mul, hσζ], rfl⟩

lemma galP_iotaQ (B : ℚ) (σ : K →ₐ[ℚ] K) (e : (WS B).Point) :
    galP B σ (iotaQ K B e) = iotaQ K B e := by
  rcases e with _ | ⟨x, y, h⟩
  · change galP B σ (iotaQ K B 0) = iotaQ K B 0
    rw [iotaQ_zero, map_zero]
  · obtain ⟨h1, e1⟩ := iotaQ_some (K := K) B h
    rw [e1]
    obtain ⟨h2, e2⟩ := galP_some B σ h1
    rw [e2, Point.some.injEq]
    exact ⟨σ.commutes x, σ.commutes y⟩

variable {δ : K} {B d : ℚ}

/-- **The cubic twist**: `W_{B d²}(ℚ) →+ W_B(K)`, `(X, Y) ↦ (X/δ², Y/δ³)`, `δ³ = d`. -/
noncomputable def twHom (hδ : δ ^ 3 = algebraMap ℚ K d) (hδ0 : δ ≠ 0) :
    (WS (B * d ^ 2)).Point →+ (WS (algebraMap ℚ K B)).Point :=
  (FFHeight.scaleHomEq 0 (algebraMap ℚ K (B * d ^ 2)) 0 (algebraMap ℚ K B) δ⁻¹
    (inv_ne_zero hδ0) (by simp) (by rw [map_mul, map_pow, ← hδ]; field_simp)).comp
    (iotaQ K (B * d ^ 2))

lemma twHom_injective (hδ : δ ^ 3 = algebraMap ℚ K d) (hδ0 : δ ≠ 0) :
    Function.Injective (twHom (B := B) hδ hδ0) :=
  (FFHeight.scaleHomEq_injective _ _ _ _ _ _ _ _).comp (iotaQ_injective _)

lemma twHom_some (hδ : δ ^ 3 = algebraMap ℚ K d) (hδ0 : δ ≠ 0) {x y : ℚ}
    (h : (WS (B * d ^ 2)).Nonsingular x y) :
    ∃ h', twHom (B := B) hδ hδ0 (.some x y h) =
      .some (δ⁻¹ ^ 2 * algebraMap ℚ K x) (δ⁻¹ ^ 3 * algebraMap ℚ K y) h' := by
  obtain ⟨h1, e1⟩ := iotaQ_some (K := K) (B * d ^ 2) h
  simp only [twHom, AddMonoidHom.comp_apply]
  rw [e1]
  exact FFHeight.scaleHomEq_some _ _ _ _ _ _ _ _ h1

include hζ in
/-- `σ δ = ζ δ` gives `σ P₀ = [ζ] P₀` on the image of the twist. -/
lemma galP_twHom (hδ : δ ^ 3 = algebraMap ℚ K d) (hδ0 : δ ≠ 0) (σ : K →ₐ[ℚ] K)
    (hσδ : σ δ = ζ * δ) (P : (WS (B * d ^ 2)).Point) :
    galP B σ (twHom hδ hδ0 P) = mulZ hζ (twHom hδ hδ0 P) := by
  have hK0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hζ3 : ζ ^ 3 = 1 := zeta_cube hζ
  have hinv2 : ζ⁻¹ ^ 2 = ζ := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_left (by rw [← hζ3]; ring)
  rcases P with _ | ⟨x, y, h⟩
  · change galP B σ (twHom hδ hδ0 0) = mulZ hζ (twHom hδ hδ0 0)
    rw [map_zero, map_zero, map_zero]
  · obtain ⟨h1, e1⟩ := twHom_some (B := B) hδ hδ0 h
    rw [e1]
    obtain ⟨h2, e2⟩ := galP_some B σ h1
    rw [e2, mulZ_some, Point.some.injEq]
    constructor
    · rw [map_mul, map_pow, map_inv₀, hσδ, AlgHom.commutes, mul_inv, mul_pow, hinv2]
      ring
    · rw [map_mul, map_pow, map_inv₀, hσδ, AlgHom.commutes, mul_inv, mul_pow, inv_pow ζ, hζ3,
        inv_one, one_mul]

include hζ in
/-- **Independence from the classes over `t = 0` by the cubic twist**: `P′` a rational point of
`Y² = X³ + B d²` that is not torsion, `P₀` its image in `W_B(K)`, `σ` an automorphism of `K`
with `σ ζ = ζ`, `σ δ = ζ δ`. Then no relation `n (u + v [ζ]) P₀ + (a + b [ζ]) e = 0` holds with
`e` a rational point of `W_B`, `n ≠ 0` and `(u, v) ≠ (0, 0)`. -/
theorem twist_indep (hB : B ≠ 0) (hδ : δ ^ 3 = algebraMap ℚ K d) (hδ0 : δ ≠ 0)
    (σ : K →ₐ[ℚ] K) (hσζ : σ ζ = ζ) (hσδ : σ δ = ζ * δ)
    (P' : (WS (B * d ^ 2)).Point) (hP' : ∀ n : ℤ, n • P' = 0 → n = 0)
    (e : (WS B).Point) (n u v a b : ℤ) (hn : n ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    n • (u • twHom hδ hδ0 P' + v • mulZ hζ (twHom hδ hδ0 P')) +
      (a • iotaQ K B e + b • mulZ hζ (iotaQ K B e)) ≠ 0 := by
  intro h
  have hBK : algebraMap ℚ K B ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hB
  have key := galois_step (mulZ hζ) (fun P ↦ sum3 hζ hBK P) (galP B σ)
    (fun P ↦ galP_mulZ hζ B σ hσζ P) _ _ (galP_twHom hζ hδ hδ0 σ hσδ P') (galP_iotaQ B σ e)
    n u v a b h
  rw [← map_zsmul] at key
  have h0 := twHom_injective (B := B) hδ hδ0 (key.trans (map_zero _).symm)
  rcases mul_eq_zero.mp (hP' _ h0) with h1 | h1
  · exact hn h1
  · exact eis3_ne huv h1

end Curve

/-! ### The field `ℚ(ζ)(δ)` and its endomorphism -/

section Exists

private lemma irr2 : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  have hm : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro q hq
  rw [mem_roots hm.ne_zero, IsRoot.def] at hq
  simp only [eval_add, eval_pow, eval_X, eval_one] at hq
  nlinarith [sq_nonneg (2 * q + 1)]

/-- **The hypotheses of `twist_indep` can be met**: for `d` not a cube in `ℚ`, the field
`ℚ(ζ)(δ)`, `δ³ = d`, has an endomorphism fixing `ζ` with `δ ↦ ζ δ`. -/
theorem exists_sigma (d : ℚ) (hd : ∀ q : ℚ, q ^ 3 ≠ d) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ζ δ : K) (σ : K →ₐ[ℚ] K),
      ζ ^ 2 + ζ + 1 = 0 ∧ δ ^ 3 = algebraMap ℚ K d ∧ δ ≠ 0 ∧ σ ζ = ζ ∧ σ δ = ζ * δ := by
  have : Fact (Irreducible (X ^ 2 + X + 1 : ℚ[X])) := ⟨irr2⟩
  let L := AdjoinRoot (X ^ 2 + X + 1 : ℚ[X])
  have h2 : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := irr2.ne_zero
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
  refine ⟨K, inferInstance, hK0, ζ, δ, σL.toRatAlgHom, hζ, hδ.trans hdK, ?_, ?_, ?_⟩
  · intro h0
    have h3 : algebraMap ℚ K d = 0 := by rw [← hδ.trans hdK, h0]; ring
    have hd0 : d = 0 := (map_eq_zero _).mp h3
    exact hd 0 (by rw [hd0]; ring)
  · exact AdjoinRoot.lift_of hσ0
  · exact AdjoinRoot.lift_root hσ0

end Exists

end Ell3
