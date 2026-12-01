import RischTragerBronstein.Mixed.NatCurve
import RischTragerBronstein.Liouville.StepResidueTestExp
import RischTragerBronstein.RDE.HomogeneousPolyPart
import RischTragerBronstein.Elementary.ConstExt

/-!
# The residue criterion at a constant point of an exponential over an algebraic function field

Let `F = C(x, y)` be the function field of a curve `yⁿ = p(x)` and `θ` an exponential over it with
`θ′ = c θ`, `c` a non-zero constant (`θ = exp(c x)`; with `c = i q` this is the field of
`sin(q x)`, `cos(q x)` over the curve). For `g ∈ F`, constants `α ≠ 0`, `a₁`, `a₂` and a rational
function `P/Q` with constant coefficients, `Q(α) ≠ 0`, put

  `f = g · (a₂/(θ − α)² + a₁/(θ − α) + P(θ)/Q(θ))`,  `w = a₁ g + a₂ (g′ − c g)/(c α)`.

Hermite reduction at `θ = α` (`hermite_exp_point`) gives `f = v₀′ + w/(θ − α) + g P(θ)/Q(θ)`, and
the residue criterion at the normal prime `θ − α` (`residue_exp_point`) forces `w/(c α)` to be a
constant when `f` has a Liouville form in `F(θ)`. Hence

* `no_liouville_exp_curve`: if `w′ ≠ 0`, `f` has no Liouville form in `F(θ)`, the field `F` being
  the level `0` of a realization of the curve over the constants of the ambient field;
* **`not_elementary_exp_curve`**: if `w′ ≠ 0`, `f` has no elementary integral over
  `E = Kc(x, y, θ)`, whatever the constants `Kc` (the constants of the elementary extension are
  adjoined first, by the strong Liouville theorem).

The exponential is transcendental over `F` because a non-zero solution of `b′ = n c b` in `F`
would be an exponential over `C(x)` that is algebraic over `C(x)`
(`transcendental_exponential` twice, `no_rde_homogeneous_of_polyPart` at the bottom).

No torsion question arises: the tower is over a curve with constant coefficients, and the
obstruction is a non-constant residue at the top level.
-/

open IntermediateField Polynomial Finset Differential

set_option linter.unusedSectionVars false

namespace Differential

section Point

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- **The residue criterion at a constant point** `t = α` of an exponential monomial
(`t′ = η t`): if `b(t)/((t − α) s₁(t))`, `s₁(α) ≠ 0`, has a Liouville form in `F(t)` with
constant coefficients in `F`, then `b(α) = N η α s₁(α)` for a constant `N`. -/
theorem residue_exp_point (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → E) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : E) (hv : v ∈ F⟮t⟯) (α : F) (hα : α′ = 0)
    (hηα : η * α ≠ 0) (b s₁ : F[X]) (hs₁ : s₁.eval α ≠ 0)
    (h : aeval t b / aeval t ((X - C α) * s₁) =
      ∑ i ∈ s, algebraMap F E (c i) * logDeriv (u i) + v′) :
    ∃ N : F, N′ = 0 ∧ b.eval α = N * (η * α * s₁.eval α) := by
  classical
  have hw : t′ = aeval t (C η * X) := by rw [map_mul, aeval_C, aeval_X, ht]
  let _ := algebraAdjoinSimple (F := F) t
  let _ : Differential F[X] := polynomialOfDeriv (C η * X)
  let _ : Differential F⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  have hFR : IsFractionRing F[X] F⟮t⟯ := isFractionRing_adjoin_simple t htr
  have hDA : DifferentialAlgebra F[X] F⟮t⟯ := differentialAlgebra_adjoin_simple t _ hw
  let u' : ι → F⟮t⟯ := fun i ↦ if hi : i ∈ s then ⟨u i, (hu i hi).1⟩ else 1
  let v' : F⟮t⟯ := ⟨v, hv⟩
  have hu' : ∀ i ∈ s, u' i ≠ 0 := fun i hi h0 ↦ by
    simp only [u', dif_pos hi] at h0
    exact (hu i hi).2 (congrArg Subtype.val h0)
  have hcoeC : ∀ a : F, ((algebraMap F[X] F⟮t⟯ (C a) : F⟮t⟯) : E) = algebraMap F E a := fun a ↦ by
    rw [algebraMap_adjoinSimple, aeval_C]
  have hlog : ∀ i ∈ s, ((logDeriv (u' i) : F⟮t⟯) : E) = logDeriv (u i) := fun i hi ↦ by
    simp only [u', dif_pos hi, logDeriv, IntermediateField.coe_div]
    rfl
  have h' : algebraMap F[X] F⟮t⟯ b / algebraMap F[X] F⟮t⟯ ((X - C α) * s₁) =
      ∑ i ∈ s, algebraMap F[X] F⟮t⟯ (C (c i)) * logDeriv (u' i) + v'′ := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple, h,
      IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [IntermediateField.coe_mul, hcoeC, hlog i hi]
  have hD : ∀ P : F[X], P′ = implicitDeriv (C η * X) P := fun _ ↦ rfl
  have hp : Prime (X - C α : F[X]) := prime_X_sub_C α
  have hp' : (X - C α : F[X])′ = C η * X := by
    rw [hD, map_sub, implicitDeriv_X, implicitDeriv_C, hα, C_0, sub_zero]
  have hnorm : ¬(X - C α : F[X]) ∣ (X - C α : F[X])′ := by
    rw [hp', dvd_iff_isRoot]
    simp only [IsRoot.def, eval_mul, eval_C, eval_X]
    exact hηα
  have hs₁' : ¬(X - C α : F[X]) ∣ s₁ := by rw [dvd_iff_isRoot]; exact hs₁
  obtain ⟨N, hN, hdvd⟩ :=
    residue_criterion (K := F⟮t⟯) hp hnorm b s₁ hs₁' s c hc u' hu' v' h'
  refine ⟨N, hN, ?_⟩
  rw [dvd_iff_isRoot, IsRoot.def, Derivation.leibniz, hp'] at hdvd
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_X, smul_eq_mul, sub_self, zero_mul,
    zero_add] at hdvd
  linear_combination hdvd

end Point

/-- **Hermite reduction at a constant point** `θ = α` of an exponential `θ′ = c θ`, for a double
pole with coefficients `a₂ g`, `a₁ g`. -/
theorem hermite_exp_point {E : Type*} [Field E] [Differential E] (g θ c α a₁ a₂ : E)
    (hc : c′ = 0) (hα : α′ = 0) (ha₂ : a₂′ = 0) (hθ : θ′ = c * θ)
    (hcα : c * α ≠ 0) (hθα : θ - α ≠ 0) :
    g * (a₂ / (θ - α) ^ 2 + a₁ / (θ - α)) =
      (-(a₂ / (c * α)) * (g / (θ - α)))′ + (a₁ * g + a₂ * (g′ - c * g) / (c * α)) / (θ - α) := by
  have hc0 : c ≠ 0 := fun h ↦ hcα (by rw [h, zero_mul])
  have hα0 : α ≠ 0 := fun h ↦ hcα (by rw [h, mul_zero])
  have hk : (-(a₂ / (c * α)))′ = 0 := by
    rw [map_neg, Derivation.leibniz_div, Derivation.leibniz, hc, hα, ha₂]
    simp
  have hd : (θ - α)′ = c * θ := by rw [map_sub, hθ, hα, sub_zero]
  rw [Derivation.leibniz, hk, Derivation.leibniz_div, hd]
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp
  ring

end Differential

namespace Curves.MT

open CPoly Sup Curves.LT

universe u

section Level

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

/-- A non-zero element of the function field of the curve is not an exponential of a non-zero
constant multiple of `x`: `b′ = e b` with `e` a non-zero constant forces `b = 0`. -/
theorem MTower.no_exp_const (T : MTower Fc ks Cc L) (e : Cc) (he : e ≠ 0) (b : L)
    (hb : b ∈ T.F 0) (hbe : b′ = algebraMap Cc L e * b) : b = 0 := by
  classical
  by_contra hb0
  have hx1 : T.S.x′ = aeval T.S.x (1 : Cc[X]) := by rw [T.hx, map_one]
  let _ : Differential Cc⟮T.S.x⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple T.S.x 1 hx1)
  have hDA0 : DifferentialAlgebra Cc⟮T.S.x⟯ L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple T.S.x 1 hx1)
  let _ := algebraAdjoinSimple (F := Cc) T.S.x
  let _ : Differential Cc[X] := polynomialOfDeriv 1
  have hFR : IsFractionRing Cc[X] Cc⟮T.S.x⟯ := isFractionRing_adjoin_simple T.S.x T.S.htr
  have hDA : DifferentialAlgebra Cc[X] Cc⟮T.S.x⟯ := differentialAlgebra_adjoin_simple T.S.x 1 hx1
  have hD : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial T.hC P
  have hchar0 : CharZero Cc⟮T.S.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap Cc Cc⟮T.S.x⟯).injective
  have hcoeC : ∀ a : Cc, algebraMap Cc[X] Cc⟮T.S.x⟯ (C a) = algebraMap Cc Cc⟮T.S.x⟯ a :=
    fun a ↦ Subtype.ext (by rw [algebraMap_adjoinSimple, aeval_C]; rfl)
  -- `b` is an exponential over `Cc(x)`, hence transcendental over it
  have htr : Transcendental Cc⟮T.S.x⟯ b := by
    refine transcendental_exponential (algebraMap Cc Cc⟮T.S.x⟯ e) hb0 hbe fun m hm u hu ↦ ?_
    by_contra hu0
    refine no_rde_homogeneous_of_polyPart (K := Cc⟮T.S.x⟯) hD (C (-((m : Cc) * e))) 0 1
      (C_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm) he))) one_ne_zero
      (Or.inr rfl) u hu0 ?_
    rw [hu, map_zero, zero_div, add_zero, hcoeC, map_neg, map_mul, map_natCast]
    ring
  -- but it is algebraic
  have halg : Algebra.IsAlgebraic Cc⟮T.S.x⟯ (Cc⟮T.S.x⟯⟮T.S.y⟯) :=
    IntermediateField.isAlgebraic_adjoin_simple T.S.isIntegral
  have hb' : b ∈ Cc⟮T.S.x⟯⟮T.S.y⟯ := hb
  have h1 : IsAlgebraic Cc⟮T.S.x⟯ (⟨b, hb'⟩ : Cc⟮T.S.x⟯⟮T.S.y⟯) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact htr (IntermediateField.isAlgebraic_iff.mp h1)

/-- **No Liouville form** in `F(θ)`, `F = Cc(x, y)` the function field of the curve and
`θ′ = c θ`, when the residue coefficient at `θ = α` is not a constant. -/
theorem MTower.no_liouville_exp_curve (T : MTower Fc ks Cc L) (θ : L) (c α a₁ a₂ : Cc)
    (hc0 : c ≠ 0) (hθ : θ′ = algebraMap Cc L c * θ) (hθ0 : θ ≠ 0) (hα0 : α ≠ 0)
    (g : L) (hg : g ∈ T.F 0) (P Q : Cc[X]) (hQα : Q.eval α ≠ 0)
    (hw : (algebraMap Cc L a₁ * g + algebraMap Cc L a₂ * (g′ - algebraMap Cc L c * g) /
      (algebraMap Cc L c * algebraMap Cc L α))′ ≠ 0)
    {ι : Type*} (s : Finset ι) (cc u : ι → L) (v : L)
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ (T.F 0)⟮θ⟯ ∧ u i ≠ 0) (hv : v ∈ (T.F 0)⟮θ⟯) :
    g * (algebraMap Cc L a₂ / (θ - algebraMap Cc L α) ^ 2 +
        algebraMap Cc L a₁ / (θ - algebraMap Cc L α) + aeval θ P / aeval θ Q) ≠
      ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
  classical
  intro heq
  set ψ := algebraMap Cc L with hψ
  have hψc : ∀ a : Cc, (ψ a)′ = 0 := fun a ↦ by rw [hψ, deriv_algebraMap, T.hC, map_zero]
  -- `θ` is transcendental over `F`
  have ht : θ′ = algebraMap (T.F 0) L (algebraMap Cc (T.F 0) c) * θ := hθ
  have htr : Transcendental (T.F 0) θ := by
    refine transcendental_exponential (algebraMap Cc (T.F 0) c) hθ0 ht fun n hn b hb ↦ ?_
    have hbL : (b : L)′ = ψ ((n : Cc) * c) * (b : L) := by
      have := congrArg (fun z : T.F 0 ↦ (z : L)) hb
      simp only [MTower.coe_deriv] at this
      rw [this, map_mul, map_natCast]
      rfl
    have := T.no_exp_const ((n : Cc) * c) (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hc0) (b : L)
      b.2 hbL
    exact Subtype.ext this
  have hθα : θ - ψ α ≠ 0 := by
    intro h0
    have h1 : θ = ψ α := sub_eq_zero.mp h0
    have h2 : θ′ = 0 := by rw [h1]; exact hψc α
    rw [hθ] at h2
    exact (mul_ne_zero ((map_ne_zero ψ).mpr hc0) hθ0) h2
  have hcα : ψ c * ψ α ≠ 0 := mul_ne_zero ((map_ne_zero ψ).mpr hc0) ((map_ne_zero ψ).mpr hα0)
  have hher := hermite_exp_point g θ (ψ c) (ψ α) (ψ a₁) (ψ a₂) (hψc c) (hψc α) (hψc a₂) hθ hcα hθα
  -- the data in `F`
  set φ := algebraMap Cc (T.F 0) with hφ
  let gF : T.F 0 := ⟨g, hg⟩
  let wF : T.F 0 := φ a₁ * gF + φ a₂ * (gF′ - φ c * gF) / (φ c * φ α)
  have hwF : (wF : L) = ψ a₁ * g + ψ a₂ * (g′ - ψ c * g) / (ψ c * ψ α) := rfl
  have hφc : ∀ a : Cc, (φ a)′ = 0 := fun a ↦ Subtype.ext (hψc a)
  have hθF : θ ∈ (T.F 0)⟮θ⟯ := mem_adjoin_simple_self _ θ
  have hFm : ∀ z : T.F 0, (z : L) ∈ (T.F 0)⟮θ⟯ := fun z ↦ ((T.F 0)⟮θ⟯).algebraMap_mem z
  -- the constant coefficients, in `F`
  have hex : ∀ i, ∃ e : Cc, i ∈ s → cc i = ψ e := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨e, he⟩ := T.hconst (cc i) (hd i hi).1
      exact ⟨e, fun _ ↦ he.symm⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose ce hce using hex
  set v₀ : L := -(ψ a₂ / (ψ c * ψ α)) * (g / (θ - ψ α)) with hv₀
  have hv₀m : v₀ ∈ (T.F 0)⟮θ⟯ :=
    mul_mem (neg_mem (div_mem (hFm (φ a₂)) (mul_mem (hFm (φ c)) (hFm (φ α)))))
      (div_mem (hFm gF) (sub_mem hθF (hFm (φ α))))
  have hQ0 : Q ≠ 0 := fun h ↦ hQα (by rw [h, eval_zero])
  have htrC : Transcendental Cc θ :=
    transcendental_of_deriv_ne_zero T.hC (by
      rw [hθ]; exact mul_ne_zero ((map_ne_zero ψ).mpr hc0) hθ0)
  have hQθ : aeval θ Q ≠ 0 := fun h ↦ hQ0 (transcendental_iff_injective.mp htrC (by
    rw [h, map_zero]))
  have haev : ∀ R : Cc[X], aeval θ (R.map φ) = aeval θ R := fun R ↦ by
    rw [aeval_def, eval₂_map, aeval_def]
    rfl
  -- the polynomial form of the integrand without its double pole
  set b : (T.F 0)[X] := C wF * Q.map φ + C gF * P.map φ * (X - C (φ α)) with hb
  have key : aeval θ b / aeval θ ((X - C (φ α)) * Q.map φ) =
      ∑ i ∈ s, algebraMap (T.F 0) L (φ (ce i)) * logDeriv (u i) + (v - v₀)′ := by
    have h1 : aeval θ b / aeval θ ((X - C (φ α)) * Q.map φ) =
        (wF : L) / (θ - ψ α) + g * (aeval θ P / aeval θ Q) := by
      rw [hb, map_add, map_mul, map_mul, map_mul, map_mul, map_sub, aeval_C, aeval_C, aeval_C,
        aeval_X, haev, haev]
      change ((wF : L) * aeval θ Q + g * aeval θ P * (θ - ψ α)) / ((θ - ψ α) * aeval θ Q) = _
      field_simp
    have h2 : ∑ i ∈ s, algebraMap (T.F 0) L (φ (ce i)) * logDeriv (u i) =
        ∑ i ∈ s, cc i * logDeriv (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hce i hi]
        rfl
    rw [h1, h2, map_sub, hwF]
    have h3 : g * (ψ a₂ / (θ - ψ α) ^ 2 + ψ a₁ / (θ - ψ α) + aeval θ P / aeval θ Q) =
        g * (ψ a₂ / (θ - ψ α) ^ 2 + ψ a₁ / (θ - ψ α)) + g * (aeval θ P / aeval θ Q) := by ring
    rw [h3, hher] at heq
    linear_combination heq
  obtain ⟨N, hN, hres⟩ := residue_exp_point (F := T.F 0) θ htr (φ c) ht s (fun i ↦ φ (ce i)) u
    (fun i hi ↦ ⟨(hd i hi).2.1, (hd i hi).2.2⟩) (fun i _ ↦ hφc (ce i)) (v - v₀)
    (sub_mem hv hv₀m) (φ α) (hφc α)
    (mul_ne_zero ((map_ne_zero φ).mpr hc0) ((map_ne_zero φ).mpr hα0)) b (Q.map φ)
    (by rw [eval_map, eval₂_at_apply]
        exact (map_ne_zero φ).mpr hQα) key
  have hQe : (Q.map φ).eval (φ α) = φ (Q.eval α) := by
    rw [eval_map, eval₂_at_apply]
  have hbe : b.eval (φ α) = wF * φ (Q.eval α) := by
    rw [hb, eval_add, eval_mul, eval_mul, eval_mul, eval_C, eval_C, eval_sub, eval_X, eval_C,
      sub_self, mul_zero, add_zero, hQe]
  rw [hbe, hQe] at hres
  have hQφ : φ (Q.eval α) ≠ 0 := (map_ne_zero φ).mpr hQα
  have hwN : wF = N * (φ c * φ α) := by
    have := mul_right_cancel₀ hQφ (by rw [hres]; ring : wF * φ (Q.eval α) =
      N * (φ c * φ α) * φ (Q.eval α))
    exact this
  have hw0 : wF′ = 0 := by
    rw [hwN, Derivation.leibniz, Derivation.leibniz, hN, hφc, hφc]
    simp
  apply hw
  rw [← hwF]
  exact congrArg (fun z : T.F 0 ↦ (z : L)) hw0

end Level

end Curves.MT

namespace Differential

open Curves Curves.MT Curves.MT.Front CPoly Sup

universe u

/-- **Not elementary, by a non-constant residue at a constant point of an exponential over a
radical curve.** `E = Kc(x, y, θ)` with `yⁿ = p(x)` (`p` squarefree of positive degree),
`θ′ = c θ`, the constants `c ≠ 0`, `α ≠ 0`, `a₁`, `a₂` and the coefficients of `P`, `Q` being the
images of a field `A` of constants (`j : A → E`), `Q(α) ≠ 0`, `g ∈ Kc(x, y)`. If
`w = a₁ g + a₂ (g′ − c g)/(c α)` is not a constant, then
`g · (a₂/(θ − α)² + a₁/(θ − α) + P(θ)/Q(θ))` has no elementary integral over `E`. -/
theorem not_elementary_exp_curve {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y θ : E) (hx : x′ = 1) (n : ℕ) (hn : 0 < n) (p : CPoly ℚ)
    (hsq : Squarefree (toPoly p)) (hp : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x (toPoly p))
    {A : Type*} [Field A] (j : A →+* E) (hj : ∀ a, (j a)′ = 0) (c α a₁ a₂ : A)
    (hc0 : c ≠ 0) (hα0 : α ≠ 0) (hθ : θ′ = j c * θ) (hθ0 : θ ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θ} : Set E))
    (g : E) (hg : g ∈ adjoin Kc ({x, y} : Set E)) (P Q : A[X]) (hQα : Q.eval α ≠ 0)
    (hw : (j a₁ * g + j a₂ * (g′ - j c * g) / (j c * j α))′ ≠ 0) :
    ¬HasElementaryIntegral
      (g * (j a₂ / (θ - j α) ^ 2 + j a₁ / (θ - j α) + eval₂ j θ P / eval₂ j θ Q)) := by
  classical
  intro hEl
  obtain ⟨K, _, _, _, _, ι, s, cc, u, v, hd, hv, heq⟩ :=
    (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
  set ψ := algebraMap E K with hψ
  have hcharK : CharZero K := charZero_of_injective_algebraMap ψ.injective
  -- the constants of `K`, as a base field with the trivial derivation
  let Cc := constants K
  let _ : Differential Cc := ⟨0⟩
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have hDAc : DifferentialAlgebra Cc K := ⟨fun c ↦ c.2⟩
  have hcharC : CharZero Cc := ⟨fun m n h ↦ by
    have := congrArg (fun z : Cc ↦ (z : K)) h
    simpa using this⟩
  have hconstK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap Cc K) := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ by rw [hψ, deriv_algebraMap]
  -- `A → Const K`
  let κ : A →+* Cc :=
    { toFun := fun a ↦ ⟨ψ (j a), by rw [mem_constants, hψd, hj, map_zero]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hκ : ∀ a : A, algebraMap Cc K (κ a) = ψ (j a) := fun _ ↦ rfl
  -- the curve in `K`
  have hxK : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
  have hyK : ψ y ^ n = aeval (ψ x) ((toPoly p).map (algebraMap ℚ Cc)) := by
    rw [← map_pow, hy, aeval_map_algebraMap, hψ, aeval_algebraMap_apply]
  obtain ⟨T, hT0, hSx, hSy⟩ := exists_kumBase (Cc := Cc) (L := K) hCc0 hconstK (ψ x) (ψ y) hxK
    n hn p hsq hp hyK (fun m ↦ KindC.prim (zeroL m))
  set B : IntermediateField (T.F 0) K := (T.F 0)⟮ψ θ⟯ with hB
  have hBc : ∀ z : K, z′ = 0 → z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap Cc (T.F 0) ⟨z, hz⟩)
  have hBx : ψ x ∈ B := by
    have h0 : ψ x ∈ T.F 0 := by
      rw [← hSx]
      exact (Cc⟮T.S.x⟯⟮T.S.y⟯).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩
    exact B.algebraMap_mem ⟨ψ x, h0⟩
  have hy0 : ψ y ∈ T.F 0 := by
    rw [← hSy]
    change T.S.y ∈ (Cc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Cc
    exact mem_adjoin_simple_self _ T.S.y
  have hx0 : ψ x ∈ T.F 0 := by
    rw [← hSx]
    exact (Cc⟮T.S.x⟯⟮T.S.y⟯).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩
  have hBy : ψ y ∈ B := B.algebraMap_mem ⟨ψ y, hy0⟩
  have hBθ : ψ θ ∈ B := mem_adjoin_simple_self _ (ψ θ)
  -- `ψ` maps `Kc(x, y)` into `F` and `E` into `F(θ)`
  have hKc : ∀ k : Kc, (ψ (algebraMap Kc E k))′ = 0 := fun k ↦ by
    rw [hψd, deriv_algebraMap, hC, map_zero, map_zero]
  let M0 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ T.F 0}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ T.F 0; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ T.F 0; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ T.F 0; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ T.F 0; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ (T.F 0).algebraMap_mem (⟨_, hKc k⟩ : Cc)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ T.F 0; rw [map_inv₀]; exact inv_mem hk }
  have hgK : ψ g ∈ T.F 0 := by
    have : adjoin Kc ({x, y} : Set E) ≤ M0 := adjoin_le_iff.mpr (by
      rintro w (rfl | rfl)
      · exact hx0
      · exact hy0)
    exact this hg
  let M1 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ B}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ B; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ B; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ B; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ B; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hBc _ (hKc k)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ B; rw [map_inv₀]; exact inv_mem hk }
  have hEB : ∀ z : E, ψ z ∈ B := fun z ↦ by
    have : adjoin Kc ({x, y, θ} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro w (rfl | rfl | rfl)
      · exact hBx
      · exact hBy
      · exact hBθ)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the transported equation
  have hev : ∀ R : A[X], ψ (eval₂ j θ R) = aeval (ψ θ) (R.map κ) := fun R ↦ by
    rw [aeval_def, eval₂_map, hom_eval₂]
    rfl
  have hθK : (ψ θ)′ = algebraMap Cc K (κ c) * ψ θ := by rw [hψd, hθ, map_mul, hκ]
  have hQκ : (Q.map κ).eval (κ α) ≠ 0 := by
    rw [eval_map, eval₂_at_apply]
    exact (map_ne_zero κ).mpr hQα
  refine T.no_liouville_exp_curve (ψ θ) (κ c) (κ α) (κ a₁) (κ a₂) ((map_ne_zero κ).mpr hc0) hθK
    ((map_ne_zero ψ).mpr hθ0) ((map_ne_zero κ).mpr hα0) (ψ g) hgK (P.map κ) (Q.map κ) hQκ ?_ s cc u
    v (fun i hi ↦ ⟨(hd i hi).1, hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) (hcf _ hv) ?_
  · have h1 : ψ (j a₁) * ψ g + ψ (j a₂) * ((ψ g)′ - ψ (j c) * ψ g) / (ψ (j c) * ψ (j α)) =
        ψ (j a₁ * g + j a₂ * (g′ - j c * g) / (j c * j α)) := by
      rw [hψd]
      simp only [map_mul, map_add, map_div₀, map_sub]
    simp only [hκ]
    rw [h1, hψd]
    exact fun h0 ↦ hw ((map_eq_zero ψ).mp h0)
  · simp only [hκ]
    rw [← hev, ← hev, ← heq]
    simp only [map_mul, map_add, map_div₀, map_pow, map_sub]

end Differential
