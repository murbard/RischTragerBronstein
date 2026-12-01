import RischTragerBronstein.Mixed.ResAlg
import RischTragerBronstein.Rational.RationalPart
import RischTragerBronstein.Liouville.StepResidue

/-!
# The residue criterion at a constant point of a primitive over an algebraic function field

The analogue of `Mixed/ResAlg.lean` for a primitive `θ′ = η`, `η = r(x)/s(x)` a proper fraction
with squarefree denominator (`θ = atan x`: `η = 1/(1 + x²)`), over the function field
`F = C(x, y)` of a curve `yⁿ = p(x)`. For `h ∈ F`, constants `α`, `a₁`, `a₂` and `P/Q` with
constant coefficients, `Q(α) ≠ 0`,

  `f = h η · (a₂/(θ − α)² + a₁/(θ − α) + P(θ)/Q(θ))`,  `w = a₁ h η + a₂ h′`:

`f = (−a₂ h/(θ − α))′ + w/(θ − α) + h η P(θ)/Q(θ)` (`hermite_prim_point`), and a Liouville form
in `F(θ)` forces `w/η` to be a constant (`residue_prim_point`).

* `MTower.no_prim_ratfunc`: `η` is not a derivative in `F` (an antiderivative would be a
  primitive over `C(x)` that is algebraic over `C(x)`; `eq_zero_of_deriv_eq_proper_fraction`).
* **`not_elementary_prim_curve`**: if `(w/η)′ ≠ 0`, `f` has no elementary integral over
  `E = Kc(x, y, θ)`.
-/

open IntermediateField Polynomial Finset Differential

set_option linter.unusedSectionVars false

namespace Differential

section Point

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- **The residue criterion at a constant point** `t = α` of a primitive monomial (`t′ = η`):
if `b(t)/((t − α) s₁(t))`, `s₁(α) ≠ 0`, has a Liouville form in `F(t)` with constant
coefficients in `F`, then `b(α) = N η s₁(α)` for a constant `N`. -/
theorem residue_prim_point (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η)
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → E) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : E) (hv : v ∈ F⟮t⟯) (α : F) (hα : α′ = 0)
    (hη : η ≠ 0) (b s₁ : F[X]) (hs₁ : s₁.eval α ≠ 0)
    (h : aeval t b / aeval t ((X - C α) * s₁) =
      ∑ i ∈ s, algebraMap F E (c i) * logDeriv (u i) + v′) :
    ∃ N : F, N′ = 0 ∧ b.eval α = N * (η * s₁.eval α) := by
  classical
  have hw : t′ = aeval t (C η) := by rw [aeval_C, ht]
  let _ := algebraAdjoinSimple (F := F) t
  let _ : Differential F[X] := polynomialOfDeriv (C η)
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
  have hD : ∀ P : F[X], P′ = implicitDeriv (C η) P := fun _ ↦ rfl
  have hp : Prime (X - C α : F[X]) := prime_X_sub_C α
  have hp' : (X - C α : F[X])′ = C η := by
    rw [hD, map_sub, implicitDeriv_X, implicitDeriv_C, hα, C_0, sub_zero]
  have hnorm : ¬(X - C α : F[X]) ∣ (X - C α : F[X])′ := by
    rw [hp', dvd_iff_isRoot]
    simp only [IsRoot.def, eval_C]
    exact hη
  have hs₁' : ¬(X - C α : F[X]) ∣ s₁ := by rw [dvd_iff_isRoot]; exact hs₁
  obtain ⟨N, hN, hdvd⟩ :=
    residue_criterion (K := F⟮t⟯) hp hnorm b s₁ hs₁' s c hc u' hu' v' h'
  refine ⟨N, hN, ?_⟩
  rw [dvd_iff_isRoot, IsRoot.def, Derivation.leibniz, hp'] at hdvd
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_X, smul_eq_mul, sub_self, zero_mul,
    zero_add] at hdvd
  linear_combination hdvd

end Point

/-- **Hermite reduction at a constant point** `θ = α` of a primitive `θ′ = η`, for a double pole
with coefficients `a₂ h η`, `a₁ h η`. -/
theorem hermite_prim_point {E : Type*} [Field E] [Differential E] (h θ η α a₁ a₂ : E)
    (hα : α′ = 0) (ha₂ : a₂′ = 0) (hθ : θ′ = η) (hθα : θ - α ≠ 0) :
    h * η * (a₂ / (θ - α) ^ 2 + a₁ / (θ - α)) =
      (-a₂ * (h / (θ - α)))′ + (a₁ * (h * η) + a₂ * h′) / (θ - α) := by
  have hk : (-a₂)′ = 0 := by rw [map_neg, ha₂, neg_zero]
  have hd : (θ - α)′ = η := by rw [map_sub, hθ, hα, sub_zero]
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

/-- A non-zero proper fraction `r(x)/s(x)` with squarefree denominator is not a derivative in
the function field of the curve. -/
theorem MTower.no_prim_ratfunc (T : MTower Fc ks Cc L) (r s : Cc[X]) (hs : Squarefree s)
    (hdeg : r.degree < s.degree) (hr : r ≠ 0) (b : L) (hb : b ∈ T.F 0) :
    b′ ≠ aeval T.S.x r / aeval T.S.x s := by
  classical
  intro hbe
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
  set η₀ : Cc⟮T.S.x⟯ := algebraMap Cc[X] Cc⟮T.S.x⟯ r / algebraMap Cc[X] Cc⟮T.S.x⟯ s with hη₀
  have hη₀L : algebraMap Cc⟮T.S.x⟯ L η₀ = aeval T.S.x r / aeval T.S.x s := by
    change ((η₀ : Cc⟮T.S.x⟯) : L) = _
    rw [hη₀, IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
  have htr : Transcendental Cc⟮T.S.x⟯ b :=
    transcendental_primitive η₀ (by rw [hbe, hη₀L]) fun u hu ↦
      hr (eq_zero_of_deriv_eq_proper_fraction (K := Cc⟮T.S.x⟯) hD r s hs hdeg u hu)
  have halg : Algebra.IsAlgebraic Cc⟮T.S.x⟯ (Cc⟮T.S.x⟯⟮T.S.y⟯) :=
    IntermediateField.isAlgebraic_adjoin_simple T.S.isIntegral
  have hb' : b ∈ Cc⟮T.S.x⟯⟮T.S.y⟯ := hb
  have h1 : IsAlgebraic Cc⟮T.S.x⟯ (⟨b, hb'⟩ : Cc⟮T.S.x⟯⟮T.S.y⟯) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact htr (IntermediateField.isAlgebraic_iff.mp h1)

/-- **No Liouville form** in `F(θ)`, `F = Cc(x, y)` the function field of the curve and
`θ′ = η ∈ F` not a derivative in `F`, when the residue coefficient at `θ = α` divided by `η` is
not a constant. -/
theorem MTower.no_liouville_prim_curve (T : MTower Fc ks Cc L) (θ η : L) (α a₁ a₂ : Cc)
    (hηm : η ∈ T.F 0) (hη0 : η ≠ 0) (hθ : θ′ = η) (hnd : ∀ b ∈ T.F 0, b′ ≠ η)
    (h : L) (hh : h ∈ T.F 0) (P Q : Cc[X]) (hQα : Q.eval α ≠ 0)
    (hw : ((algebraMap Cc L a₁ * (h * η) + algebraMap Cc L a₂ * h′) / η)′ ≠ 0)
    {ι : Type*} (s : Finset ι) (cc u : ι → L) (v : L)
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ (T.F 0)⟮θ⟯ ∧ u i ≠ 0) (hv : v ∈ (T.F 0)⟮θ⟯) :
    h * η * (algebraMap Cc L a₂ / (θ - algebraMap Cc L α) ^ 2 +
        algebraMap Cc L a₁ / (θ - algebraMap Cc L α) + aeval θ P / aeval θ Q) ≠
      ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
  classical
  intro heq
  set ψ := algebraMap Cc L with hψ
  have hψc : ∀ a : Cc, (ψ a)′ = 0 := fun a ↦ by rw [hψ, deriv_algebraMap, T.hC, map_zero]
  let ηF : T.F 0 := ⟨η, hηm⟩
  have ht : θ′ = algebraMap (T.F 0) L ηF := hθ
  have htr : Transcendental (T.F 0) θ :=
    transcendental_primitive ηF ht fun b hb ↦
      hnd (b : L) b.2 (congrArg (fun z : T.F 0 ↦ (z : L)) hb)
  have hθα : θ - ψ α ≠ 0 := by
    intro h0
    have h1 : θ = ψ α := sub_eq_zero.mp h0
    have h2 : θ′ = 0 := by rw [h1]; exact hψc α
    rw [hθ] at h2
    exact hη0 h2
  have hher := hermite_prim_point h θ η (ψ α) (ψ a₁) (ψ a₂) (hψc α) (hψc a₂) hθ hθα
  set φ := algebraMap Cc (T.F 0) with hφ
  let hF : T.F 0 := ⟨h, hh⟩
  let wF : T.F 0 := φ a₁ * (hF * ηF) + φ a₂ * hF′
  have hwF : (wF : L) = ψ a₁ * (h * η) + ψ a₂ * h′ := rfl
  have hφc : ∀ a : Cc, (φ a)′ = 0 := fun a ↦ Subtype.ext (hψc a)
  have hθF : θ ∈ (T.F 0)⟮θ⟯ := mem_adjoin_simple_self _ θ
  have hFm : ∀ z : T.F 0, (z : L) ∈ (T.F 0)⟮θ⟯ := fun z ↦ ((T.F 0)⟮θ⟯).algebraMap_mem z
  have hex : ∀ i, ∃ e : Cc, i ∈ s → cc i = ψ e := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨e, he⟩ := T.hconst (cc i) (hd i hi).1
      exact ⟨e, fun _ ↦ he.symm⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose ce hce using hex
  set v₀ : L := -ψ a₂ * (h / (θ - ψ α)) with hv₀
  have hv₀m : v₀ ∈ (T.F 0)⟮θ⟯ :=
    mul_mem (neg_mem (hFm (φ a₂))) (div_mem (hFm hF) (sub_mem hθF (hFm (φ α))))
  have hQ0 : Q ≠ 0 := fun h ↦ hQα (by rw [h, eval_zero])
  have htrC : Transcendental Cc θ :=
    transcendental_of_deriv_ne_zero T.hC (by rw [hθ]; exact hη0)
  have hQθ : aeval θ Q ≠ 0 := fun h ↦ hQ0 (transcendental_iff_injective.mp htrC (by
    rw [h, map_zero]))
  have haev : ∀ R : Cc[X], aeval θ (R.map φ) = aeval θ R := fun R ↦ by
    rw [aeval_def, eval₂_map, aeval_def]
    rfl
  set b : (T.F 0)[X] := C wF * Q.map φ + C (hF * ηF) * P.map φ * (X - C (φ α)) with hb
  have key : aeval θ b / aeval θ ((X - C (φ α)) * Q.map φ) =
      ∑ i ∈ s, algebraMap (T.F 0) L (φ (ce i)) * logDeriv (u i) + (v - v₀)′ := by
    have h1 : aeval θ b / aeval θ ((X - C (φ α)) * Q.map φ) =
        (wF : L) / (θ - ψ α) + h * η * (aeval θ P / aeval θ Q) := by
      have e1 : algebraMap (T.F 0) L wF = (wF : L) := rfl
      have e2 : algebraMap (T.F 0) L hF = h := rfl
      have e3 : algebraMap (T.F 0) L ηF = η := rfl
      have e4 : algebraMap (T.F 0) L (φ α) = ψ α := rfl
      simp only [hb, map_add, map_mul, map_sub, aeval_C, aeval_X, haev, e1, e2, e3, e4]
      field_simp
    have h2 : ∑ i ∈ s, algebraMap (T.F 0) L (φ (ce i)) * logDeriv (u i) =
        ∑ i ∈ s, cc i * logDeriv (u i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hce i hi]
        rfl
    rw [h1, h2, map_sub, hwF]
    have h3 : h * η * (ψ a₂ / (θ - ψ α) ^ 2 + ψ a₁ / (θ - ψ α) + aeval θ P / aeval θ Q) =
        h * η * (ψ a₂ / (θ - ψ α) ^ 2 + ψ a₁ / (θ - ψ α)) + h * η * (aeval θ P / aeval θ Q) := by
      ring
    rw [h3, hher] at heq
    linear_combination heq
  have hηF0 : ηF ≠ 0 := fun h0 ↦ hη0 (congrArg (fun z : T.F 0 ↦ (z : L)) h0)
  obtain ⟨N, hN, hres⟩ := residue_prim_point (F := T.F 0) θ htr ηF ht s (fun i ↦ φ (ce i)) u
    (fun i hi ↦ ⟨(hd i hi).2.1, (hd i hi).2.2⟩) (fun i _ ↦ hφc (ce i)) (v - v₀)
    (sub_mem hv hv₀m) (φ α) (hφc α) hηF0 b (Q.map φ)
    (by rw [eval_map, eval₂_at_apply]
        exact (map_ne_zero φ).mpr hQα) key
  have hQe : (Q.map φ).eval (φ α) = φ (Q.eval α) := by
    rw [eval_map, eval₂_at_apply]
  have hbe : b.eval (φ α) = wF * φ (Q.eval α) := by
    rw [hb, eval_add, eval_mul, eval_mul, eval_mul, eval_C, eval_C, eval_sub, eval_X, eval_C,
      sub_self, mul_zero, add_zero, hQe]
  rw [hbe, hQe] at hres
  have hQφ : φ (Q.eval α) ≠ 0 := (map_ne_zero φ).mpr hQα
  have hwN : wF = N * ηF :=
    mul_right_cancel₀ hQφ (by rw [hres]; ring : wF * φ (Q.eval α) = N * ηF * φ (Q.eval α))
  have hw0 : (wF / ηF)′ = 0 := by
    rw [hwN, mul_div_assoc, div_self hηF0, mul_one]
    exact hN
  apply hw
  rw [← hwF]
  exact congrArg (fun z : T.F 0 ↦ (z : L)) hw0

end Level

end Curves.MT

namespace Differential

open Curves Curves.MT Curves.MT.Front CPoly Sup

universe u

/-- **Not elementary, by a non-constant residue at a constant point of a primitive over a
radical curve.** `E = Kc(x, y, θ)` with `yⁿ = p(x)`, `θ′ = η = r(x)/s(x)` (`r ≠ 0`,
`deg r < deg s`, `s` squarefree, rational coefficients), the constants `α`, `a₁`, `a₂` and the
coefficients of `P`, `Q` being the images of a field `A` of constants, `Q(α) ≠ 0`,
`h ∈ Kc(x, y)`. If `(a₁ h η + a₂ h′)/η` is not a constant, then
`h η · (a₂/(θ − α)² + a₁/(θ − α) + P(θ)/Q(θ))` has no elementary integral over `E`. -/
theorem not_elementary_prim_curve {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y θ : E) (hx : x′ = 1) (n : ℕ) (hn : 0 < n) (p : CPoly ℚ)
    (hsq : Squarefree (toPoly p)) (hp : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x (toPoly p))
    (r s : ℚ[X]) (hs : Squarefree s) (hdeg : r.degree < s.degree) (hr : r ≠ 0)
    (hθ : θ′ = aeval x r / aeval x s)
    {A : Type*} [Field A] (j : A →+* E) (hj : ∀ a, (j a)′ = 0) (α a₁ a₂ : A)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θ} : Set E))
    (h : E) (hh : h ∈ adjoin Kc ({x, y} : Set E)) (P Q : A[X]) (hQα : Q.eval α ≠ 0)
    (hw : ((j a₁ * (h * (aeval x r / aeval x s)) + j a₂ * h′) /
      (aeval x r / aeval x s))′ ≠ 0) :
    ¬HasElementaryIntegral
      (h * (aeval x r / aeval x s) *
        (j a₂ / (θ - j α) ^ 2 + j a₁ / (θ - j α) + eval₂ j θ P / eval₂ j θ Q)) := by
  classical
  intro hEl
  obtain ⟨K, _, _, _, _, ι, sI, cc, u, v, hd, hv, heq⟩ :=
    (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
  set ψ := algebraMap E K with hψ
  have hcharK : CharZero K := charZero_of_injective_algebraMap ψ.injective
  let Cc := constants K
  let _ : Differential Cc := ⟨0⟩
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have hDAc : DifferentialAlgebra Cc K := ⟨fun c ↦ c.2⟩
  have hcharC : CharZero Cc := ⟨fun m n h ↦ by
    have := congrArg (fun z : Cc ↦ (z : K)) h
    simpa using this⟩
  have hconstK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap Cc K) := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ by rw [hψ, deriv_algebraMap]
  let κ : A →+* Cc :=
    { toFun := fun a ↦ ⟨ψ (j a), by rw [mem_constants, hψd, hj, map_zero]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hκ : ∀ a : A, algebraMap Cc K (κ a) = ψ (j a) := fun _ ↦ rfl
  have hxK : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
  have hyK : ψ y ^ n = aeval (ψ x) ((toPoly p).map (algebraMap ℚ Cc)) := by
    rw [← map_pow, hy, aeval_map_algebraMap, hψ, aeval_algebraMap_apply]
  obtain ⟨T, hT0, hSx, hSy⟩ := exists_kumBase (Cc := Cc) (L := K) hCc0 hconstK (ψ x) (ψ y) hxK
    n hn p hsq hp hyK (fun m ↦ KindC.prim (zeroL m))
  set B : IntermediateField (T.F 0) K := (T.F 0)⟮ψ θ⟯ with hB
  have hBc : ∀ z : K, z′ = 0 → z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap Cc (T.F 0) ⟨z, hz⟩)
  have hy0 : ψ y ∈ T.F 0 := by
    rw [← hSy]
    change T.S.y ∈ (Cc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Cc
    exact mem_adjoin_simple_self _ T.S.y
  have hx0 : ψ x ∈ T.F 0 := by
    rw [← hSx]
    exact (Cc⟮T.S.x⟯⟮T.S.y⟯).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩
  have hBx : ψ x ∈ B := B.algebraMap_mem ⟨ψ x, hx0⟩
  have hBy : ψ y ∈ B := B.algebraMap_mem ⟨ψ y, hy0⟩
  have hBθ : ψ θ ∈ B := mem_adjoin_simple_self _ (ψ θ)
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
  have hhK : ψ h ∈ T.F 0 := by
    have : adjoin Kc ({x, y} : Set E) ≤ M0 := adjoin_le_iff.mpr (by
      rintro w (rfl | rfl)
      · exact hx0
      · exact hy0)
    exact this hh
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
  have hev : ∀ R : A[X], ψ (eval₂ j θ R) = aeval (ψ θ) (R.map κ) := fun R ↦ by
    rw [aeval_def, eval₂_map, hom_eval₂]
    rfl
  -- `η` in `K`
  set rC : Cc[X] := r.map (algebraMap ℚ Cc) with hrC
  set sC : Cc[X] := s.map (algebraMap ℚ Cc) with hsC
  have hrK : aeval (ψ x) rC = ψ (aeval x r) := by
    rw [hrC, aeval_map_algebraMap, hψ, aeval_algebraMap_apply]
  have hsK : aeval (ψ x) sC = ψ (aeval x s) := by
    rw [hsC, aeval_map_algebraMap, hψ, aeval_algebraMap_apply]
  have hηK : ψ (aeval x r / aeval x s) = aeval T.S.x rC / aeval T.S.x sC := by
    rw [map_div₀, hSx, hrK, hsK]
  have hinjQ : Function.Injective (algebraMap ℚ Cc) := (algebraMap ℚ Cc).injective
  have hrC0 : rC ≠ 0 := (Polynomial.map_ne_zero_iff hinjQ).mpr hr
  have hsC0 : sC ≠ 0 := (Polynomial.map_ne_zero_iff hinjQ).mpr hs.ne_zero
  have hsqC : Squarefree sC :=
    ((PerfectField.separable_iff_squarefree.mpr hs).map (f := algebraMap ℚ Cc)).squarefree
  have hdegC : rC.degree < sC.degree := by
    rw [hrC, hsC, degree_map, degree_map]; exact hdeg
  have hinjx : Function.Injective (aeval T.S.x : Cc[X] →ₐ[Cc] K) :=
    transcendental_iff_injective.mp T.S.htr
  have hη0 : ψ (aeval x r / aeval x s) ≠ 0 := by
    rw [hηK]
    exact div_ne_zero (fun h0 ↦ hrC0 (hinjx (by rw [h0, map_zero])))
      (fun h0 ↦ hsC0 (hinjx (by rw [h0, map_zero])))
  have hpolm : ∀ R : Cc[X], aeval T.S.x R ∈ T.F 0 := fun R ↦ by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ ↦ (T.F 0).smul_mem (pow_mem (hSx ▸ hx0) i)
  have hηm : ψ (aeval x r / aeval x s) ∈ T.F 0 := by
    rw [hηK]
    exact div_mem (hpolm rC) (hpolm sC)
  have hθK : (ψ θ)′ = ψ (aeval x r / aeval x s) := by rw [hψd, hθ]
  have hQκ : (Q.map κ).eval (κ α) ≠ 0 := by
    rw [eval_map, eval₂_at_apply]
    exact (map_ne_zero κ).mpr hQα
  refine T.no_liouville_prim_curve (ψ θ) (ψ (aeval x r / aeval x s)) (κ α) (κ a₁) (κ a₂) hηm hη0
    hθK (fun b hb ↦ by rw [hηK]; exact T.no_prim_ratfunc rC sC hsqC hdegC hrC0 b hb) (ψ h) hhK
    (P.map κ) (Q.map κ) hQκ ?_ sI cc u v
    (fun i hi ↦ ⟨(hd i hi).1, hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) (hcf _ hv) ?_
  · have h1 : (ψ (j a₁) * (ψ h * ψ (aeval x r / aeval x s)) + ψ (j a₂) * (ψ h)′) /
        ψ (aeval x r / aeval x s) =
        ψ ((j a₁ * (h * (aeval x r / aeval x s)) + j a₂ * h′) / (aeval x r / aeval x s)) := by
      rw [hψd]
      simp only [map_mul, map_add, map_div₀]
    simp only [hκ]
    rw [h1, hψd]
    exact fun h0 ↦ hw ((map_eq_zero ψ).mp h0)
  · simp only [hκ]
    rw [← hev, ← hev, ← heq]
    simp only [map_mul, map_add, map_div₀, map_pow, map_sub]

end Differential
