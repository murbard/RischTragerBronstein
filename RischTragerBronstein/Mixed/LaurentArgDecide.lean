import RischTragerBronstein.Mixed.ExpLaurentRDE
import RischTragerBronstein.Computable.ExpHexpLaurentStrong
import RischTragerBronstein.Computable.Tree3All
import RischTragerBronstein.Computable.IntegrateExpArgHexpConcrete
import RischTragerBronstein.Mixed.UnifiedTrigArg

/-!
# An exponential of a Laurent polynomial in a hyperexponential: the decision (a141)

`K = R(x)(t₁)(t₂)`, `t₁′ = η t₁` (`η = Hn/Hd ∈ R(x)`, a monomial by `hyperexpMonomialCheck`),
`t₂′ = (G/t₁ᵏ) t₂` with `G ∈ R(x)[t₁]`, `k ≥ 1`, `t₁ ∤ G`, `deg G > k`: `t₂ = exp a`, `a` a
Laurent polynomial in `t₁` with both negative and positive powers (`exp(i sin(sin x))` over
`ℚ(i)(v)(exp(i sin x))`, `v = exp(i x)`; `exp(eˣ + e⁻ˣ)` over `ℚ(x)(eˣ)`).

* `not_elementary_EL`: for `∑_{j ≠ n} Aⱼ t₂ʲ/t₂ⁿ + A₀`, if one Risch equation
  `y′ + (j₀ − n)(G/t₁ᵏ) y = A_{j₀}` has no solution in `R(x)(t₁)` (`rdeEL` fails, complete by
  `rdeEL_complete`), there is no elementary integral (Liouville's theorem at `t₂`);
* `integrateEL` (an `Option Bool`: integrands whose denominator is a monomial in `t₂`;
  `none` when every Risch equation is solvable but the `t₂⁰` part is not zero),
  `integrateEL_decides` (abstract tower), `integrateEL_decides_concrete` (the canonical tower);
* `tr3_EL` (no solution of `u′ = n (G/t₁ᵏ) u` in the canonical `R(x)(t₁)`), and the decision on
  expression trees in any differential field: `decideEL_nat`, under a logarithm of the variable
  `decideEL_log`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Tower

open Differential CPoly

section Certs

variable {R : Type*} [Field R] [DecidableEq R]

/-- The certificates of `G`, `k`: `k ≥ 1`, `t₁ ∤ G`, `deg G > k`. -/
def elCerts (G : GPoly (GFrac R)) (k : ℕ) : Bool :=
  decide (1 ≤ k) && !(ops₁g R).isZero (GPoly.coeffAt (ops₁g R) G 0) &&
    decide (k + 2 ≤ (GPoly.trim (ops₁g R) G).length)

variable {K₁ : Type*} [Field K₁] [Differential K₁] [Differential K₁[X]]

lemma elCerts_spec (M : CField (GFrac R) K₁ (ops₁g R)) (G : GPoly (GFrac R)) (k : ℕ)
    (hG0 : (ops₁g R).isZero (GPoly.coeffAt (ops₁g R) G 0) = false)
    (hGdeg : k + 2 ≤ (GPoly.trim (ops₁g R) G).length) :
    ¬X ∣ GPoly.toPoly M G ∧ k < (GPoly.toPoly M G).natDegree := by
  constructor
  · intro hd
    have hc := X_dvd_iff.mp hd
    rw [← GPoly.sem_coeffAt M] at hc
    rw [(M.isZero_iff _).mpr hc] at hG0
    exact Bool.noConfusion hG0
  · have htr : GPoly.trim (ops₁g R) G ≠ [] := fun h ↦ by rw [h] at hGdeg; simp at hGdeg
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil M htr).1
    omega

end Certs

end Tower

namespace CPoly

open Differential

variable {R F₀ K : Type*} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R] [Field F₀]
variable [Field K]
variable [Algebra R F₀] [Algebra F₀ K] [Algebra R K] [IsScalarTower R F₀ K]
variable [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K]
variable [CPoly.HasRatRoots R] [HasNatTest R]

set_option maxHeartbeats 3200000 in
theorem not_elementary_EL (hR : ∀ r : R, (algebraMap R F₀ r)′ = 0)
    (x₀ t₁ : F₀) (hx₀ : x₀′ = 1) (Hn Hd μ : CPoly R) (hHn0 : toPoly Hn ≠ 0) (hHd0 : toPoly Hd ≠ 0)
    (hcop : IsCoprime (toPoly Hn) (toPoly Hd)) (hcert : CPoly.hyperexpMonomialCheck Hn Hd μ = true)
    (ht₁0 : t₁ ≠ 0) (ht₁ : t₁′ = aeval x₀ (toPoly Hn) / aeval x₀ (toPoly Hd) * t₁)
    (hgen₀ : adjoin R {x₀, t₁} = (⊤ : IntermediateField R F₀))
    (G : GPoly (GFrac R)) (k : ℕ) (hk : 1 ≤ k)
    (hG0 : (Tower.ops₁g R).isZero (GPoly.coeffAt (Tower.ops₁g R) G 0) = false)
    (hGdeg : k + 2 ≤ (GPoly.trim (Tower.ops₁g R) G).length)
    (t : K) (ht0 : t ≠ 0) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K))
    (ht : t′ = algebraMap F₀ K (Tower.valP x₀ t₁ G / t₁ ^ k) * t)
    (N n : ℕ) (A : ℕ → GFrac (GFrac R)) (A₀ : F₀)
    (hD0 : ∀ j < N, GPoly.isZero (Tower.ops₁g R) (A j).2 = false)
    (j₀ : ℕ) (hj₀ : j₀ < N) (hj₀n : j₀ ≠ n)
    (hnone : Tower.rdeEL Hn Hd G k ((j₀ : ℤ) - n) (A j₀).1 (A j₀).2 = none)
    (E : Type*) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]
    [CharZero K] (hE : IsElementaryExtension K E) (g : E) :
    g′ ≠ algebraMap K E (algebraMap F₀ K A₀ + ∑ j ∈ (Finset.range N).erase n,
      algebraMap F₀ K (Tower.valG x₀ t₁ (A j)) * t ^ j / t ^ n) := by
  intro hg
  classical
  set ψ := algebraMap K E with hψ
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hcharF₀ : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap R F₀).injective
  -- the field of constants of `E`, as a base field with the trivial derivation
  let Cc := constants E
  let _ : Differential Cc := ⟨0⟩
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have hDAc : DifferentialAlgebra Cc E := ⟨fun c ↦ c.2⟩
  have hcharC : CharZero Cc := ⟨fun m n h ↦ by
    have := congrArg (fun z : Cc ↦ (z : E)) h
    simpa using this⟩
  -- `F₀ → E`
  let j₀' : F₀ →+* E := ψ.comp (algebraMap F₀ K)
  have hj₀' : ∀ f : F₀, (j₀' f)′ = j₀' f′ := fun f ↦ by
    change (ψ (algebraMap F₀ K f))′ = ψ (algebraMap F₀ K f′)
    rw [hψ, deriv_algebraMap, deriv_algebraMap]
  have hRE : ∀ r : R, (j₀' (algebraMap R F₀ r))′ = 0 := fun r ↦ by
    rw [hj₀', hR, map_zero]
  -- `R → Const E`
  let ι : R →+* Cc :=
    { toFun := fun r ↦ ⟨j₀' (algebraMap R F₀ r), by rw [mem_constants]; exact hRE r⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hι : ∀ (P : R[X]) (z : F₀), aeval (j₀' z) (P.map ι) = j₀' (aeval z P) := fun P z ↦ by
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
    rfl
  set xE := j₀' x₀ with hxE
  set tE := ψ t with htE
  have hxE' : xE′ = 1 := by rw [hxE, hj₀', hx₀, map_one]
  -- (1) `x` is transcendental over the constants
  have htrx : Transcendental Cc xE :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hxE']; exact one_ne_zero)
  -- the field `F₁ = C'(x)`
  have hw : xE′ = aeval xE (1 : Cc[X]) := by rw [hxE', map_one]
  let _ := algebraAdjoinSimple (F := Cc) xE
  let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
  let _ : Differential Cc⟮xE⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple xE 1 hw)
  have hFR : IsFractionRing Cc[X] Cc⟮xE⟯ := isFractionRing_adjoin_simple xE htrx
  have hDA1 : DifferentialAlgebra Cc[X] Cc⟮xE⟯ := differentialAlgebra_adjoin_simple xE 1 hw
  have hDA1E : DifferentialAlgebra Cc⟮xE⟯ E :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple xE 1 hw)
  have hchar1 : CharZero Cc⟮xE⟯ :=
    charZero_of_injective_algebraMap (algebraMap Cc Cc⟮xE⟯).injective
  have hD : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hCc0 P
  have hvalE : ∀ P : R[X], algebraMap Cc⟮xE⟯ E (algebraMap Cc[X] Cc⟮xE⟯ (P.map ι)) =
      j₀' (aeval x₀ P) := fun P ↦ (algebraMap_adjoinSimple xE _).trans (hι _ x₀)
  have hKconst₁ : ∀ y : Cc⟮xE⟯, y′ = 0 → ∃ b : Cc, y = algebraMap Cc[X] Cc⟮xE⟯ (C b) :=
    fun y hy ↦ by
      have hyE : ((y : Cc⟮xE⟯) : E)′ = 0 := congrArg Subtype.val hy
      refine ⟨⟨(y : E), hyE⟩, ?_⟩
      apply Subtype.ext
      rw [algebraMap_adjoinSimple, aeval_C]
      rfl
  -- `η₁`, `η₂` in `F₁ = C'(x)`
  set η₁' : Cc⟮xE⟯ := algebraMap Cc[X] Cc⟮xE⟯ ((toPoly Hn).map ι) /
    algebraMap Cc[X] Cc⟮xE⟯ ((toPoly Hd).map ι) with hη₁'
  set t1E := j₀' t₁ with ht1E
  have hη₁E : algebraMap Cc⟮xE⟯ E η₁' = j₀' (aeval x₀ (toPoly Hn) / aeval x₀ (toPoly Hd)) := by
    rw [hη₁', map_div₀, hvalE, hvalE, map_div₀]
  have ht1E' : t1E′ = algebraMap Cc⟮xE⟯ E η₁' * t1E := by
    rw [ht1E, hj₀', ht₁, hη₁E, map_mul]
  have ht1E0 : t1E ≠ 0 := fun h ↦ ht₁0 ((map_eq_zero_iff j₀' j₀'.injective).mp h)
  -- (2) `t₁` is transcendental over `F₁`
  have htr1 : Transcendental Cc⟮xE⟯ t1E := by
    refine transcendental_exponential η₁' ht1E0 ht1E' fun n hn b hb ↦ ?_
    refine CPoly.hyperexpW_homogeneous (K := Cc⟮xE⟯) ι hD hHn0 hHd0 hcop hcert (n : ℤ)
      (by exact_mod_cast hn) b (by
        rw [hb, hη₁', show algebraMap Cc[X] Cc⟮xE⟯ (C (((n : ℕ) : ℤ) : Cc)) = (n : Cc⟮xE⟯) by
          rw [Int.cast_natCast, show (C (n : Cc) : Cc[X]) = (n : Cc[X]) from map_natCast C n,
            map_natCast]])
  -- the field `F₂ = F₁(t₁)`
  have hw1 : t1E′ = aeval t1E (C η₁' * X : (Cc⟮xE⟯)[X]) := by
    rw [map_mul, aeval_C, aeval_X, ht1E']
  let _ := algebraAdjoinSimple (F := Cc⟮xE⟯) t1E
  let _ : Differential (Cc⟮xE⟯)[X] := polynomialOfDeriv (C η₁' * X)
  let _ : Differential (Cc⟮xE⟯)⟮t1E⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple t1E (C η₁' * X) hw1)
  have hFR2 : IsFractionRing (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ := isFractionRing_adjoin_simple t1E htr1
  have hDA2 : DifferentialAlgebra (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ :=
    differentialAlgebra_adjoin_simple t1E (C η₁' * X) hw1
  have hDA2E : DifferentialAlgebra (Cc⟮xE⟯)⟮t1E⟯ E :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple t1E (C η₁' * X) hw1)
  have hchar2 : CharZero (Cc⟮xE⟯)⟮t1E⟯ :=
    charZero_of_injective_algebraMap (algebraMap Cc⟮xE⟯ (Cc⟮xE⟯)⟮t1E⟯).injective
  have hconst1 : ∀ z ∈ (Cc⟮xE⟯)⟮t1E⟯, z′ = 0 → z ∈ Set.range (algebraMap Cc⟮xE⟯ E) :=
    fun z _ hz ↦ ⟨algebraMap Cc Cc⟮xE⟯ ⟨z, hz⟩, rfl⟩
  have hconst2 : ∀ z ∈ ((Cc⟮xE⟯)⟮t1E⟯)⟮tE⟯, z′ = 0 →
      z ∈ Set.range (algebraMap (Cc⟮xE⟯)⟮t1E⟯ E) :=
    fun z _ hz ↦ ⟨algebraMap Cc⟮xE⟯ (Cc⟮xE⟯)⟮t1E⟯ (algebraMap Cc Cc⟮xE⟯ ⟨z, hz⟩), rfl⟩
  -- (4) the strong Liouville theorem
  obtain ⟨κ, s, c, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
  set B₂ : IntermediateField (Cc⟮xE⟯)⟮t1E⟯ E := ((Cc⟮xE⟯)⟮t1E⟯)⟮tE⟯ with hB₂
  have hBconst : ∀ z : E, z′ = 0 → z ∈ B₂ := fun z hz ↦
    B₂.algebraMap_mem (algebraMap Cc⟮xE⟯ (Cc⟮xE⟯)⟮t1E⟯ (algebraMap Cc Cc⟮xE⟯ ⟨z, hz⟩))
  -- `F₀ = R(x₀, t₁)` maps into `F₂`
  have hxF₂ : xE ∈ (Cc⟮xE⟯)⟮t1E⟯ :=
    ((Cc⟮xE⟯)⟮t1E⟯).algebraMap_mem ⟨xE, mem_adjoin_simple_self Cc xE⟩
  have ht₁F₂ : t1E ∈ (Cc⟮xE⟯)⟮t1E⟯ := mem_adjoin_simple_self _ t1E
  have hF₀ : ∀ f : F₀, j₀' f ∈ (Cc⟮xE⟯)⟮t1E⟯ := by
    let T₀ : IntermediateField R F₀ :=
      { carrier := {f | j₀' f ∈ (Cc⟮xE⟯)⟮t1E⟯}
        mul_mem' := fun {k l} hk hl ↦ by
          change j₀' (k * l) ∈ (Cc⟮xE⟯)⟮t1E⟯; rw [map_mul]; exact mul_mem hk hl
        one_mem' := by change j₀' 1 ∈ (Cc⟮xE⟯)⟮t1E⟯; rw [map_one]; exact one_mem _
        add_mem' := fun {k l} hk hl ↦ by
          change j₀' (k + l) ∈ (Cc⟮xE⟯)⟮t1E⟯; rw [map_add]; exact add_mem hk hl
        zero_mem' := by change j₀' 0 ∈ (Cc⟮xE⟯)⟮t1E⟯; rw [map_zero]; exact zero_mem _
        algebraMap_mem' := fun r ↦
          ((Cc⟮xE⟯)⟮t1E⟯).algebraMap_mem (algebraMap Cc Cc⟮xE⟯ (ι r))
        inv_mem' := fun k hk ↦ by
          change j₀' k⁻¹ ∈ (Cc⟮xE⟯)⟮t1E⟯; rw [map_inv₀]; exact inv_mem hk }
    have hT₀ : T₀ = ⊤ := by
      rw [eq_top_iff, ← hgen₀, adjoin_le_iff]
      rintro k (rfl | rfl)
      · exact hxF₂
      · exact ht₁F₂
    intro f
    have : f ∈ T₀ := hT₀ ▸ IntermediateField.mem_top
    exact this
  let j : F₀ →+* (Cc⟮xE⟯)⟮t1E⟯ := j₀'.codRestrict _ hF₀
  let T : IntermediateField F₀ K :=
    { carrier := {k | ψ k ∈ B₂}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ B₂; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ B₂; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ B₂; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ B₂; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun f ↦ B₂.algebraMap_mem (j f)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ B₂; rw [map_inv₀]; exact inv_mem hk }
  have hT' : T = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro k rfl
    exact mem_adjoin_simple_self _ tE
  have hKB : ∀ k : K, ψ k ∈ B₂ := fun k ↦ by
    have : k ∈ T := hT' ▸ IntermediateField.mem_top
    exact this
  have hcf : ∀ z ∈ constField K E, z ∈ B₂ := by
    let N : IntermediateField K E := { B₂.toSubfield with algebraMap_mem' := hKB }
    have : constField K E ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBconst z hz
    exact fun z hz ↦ this hz
  -- (5) the limited-integration criterion over `F₂`
  let c' : κ → (Cc⟮xE⟯)⟮t1E⟯ := fun i ↦
    if hi : i ∈ s then algebraMap Cc⟮xE⟯ (Cc⟮xE⟯)⟮t1E⟯
      (algebraMap Cc Cc⟮xE⟯ ⟨c i, (hdata i hi).1⟩) else 0
  -- (6) the two-level model `F₁ ⊆ F₂`
  have hST : IsScalarTower Cc⟮xE⟯ (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      apply Subtype.ext
      rw [Polynomial.algebraMap_eq, algebraMap_adjoinSimple, aeval_C]
      rfl
  have hDA12 : DifferentialAlgebra Cc⟮xE⟯ (Cc⟮xE⟯)⟮t1E⟯ := ⟨fun a ↦ Subtype.ext rfl⟩
  have hηa : Tower.ηh (K₁ := Cc⟮xE⟯) ι Hn Hd = η₁' := rfl
  have hD₂ : ∀ P : (Cc⟮xE⟯)[X], P′ = implicitDeriv (C (Tower.ηh (K₁ := Cc⟮xE⟯) ι Hn Hd) * X) P :=
    fun P ↦ by rw [hηa]; rfl
  have hconst : ∀ (P : (Cc⟮xE⟯)[X]) (n : ℕ), P′ * X ^ n = P * (X ^ n)′ →
      ∃ e : Cc⟮xE⟯, P = C e * X ^ n :=
    hyperexp_no_new_constants_W ((toPoly Hn).map ι) ((toPoly Hd).map ι)
      (fun c hc y hy ↦ CPoly.hyperexpW_homogeneous (K := Cc⟮xE⟯) ι hD hHn0 hHd0 hcop hcert c hc y hy)
      (fun P ↦ by rw [hD₂, hηa, hη₁'])
  have hK₂const : ∀ y : (Cc⟮xE⟯)⟮t1E⟯, y′ = 0 → ∃ b : Cc,
      y = algebraMap Cc⟮xE⟯ (Cc⟮xE⟯)⟮t1E⟯ (algebraMap Cc[X] Cc⟮xE⟯ (C b)) := fun y hy ↦ by
    have hyE : ((y : (Cc⟮xE⟯)⟮t1E⟯) : E)′ = 0 := congrArg Subtype.val hy
    refine ⟨⟨(y : E), hyE⟩, ?_⟩
    apply Subtype.ext
    change (y : E) = ((algebraMap Cc[X] Cc⟮xE⟯ (C (⟨(y : E), hyE⟩ : Cc)) : Cc⟮xE⟯) : E)
    rw [algebraMap_adjoinSimple, aeval_C]
    rfl
  -- values of codes in `F₂`
  have hvalP : ∀ q : GPoly (GFrac R), algebraMap (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯
      (GPoly.toPoly (Tower.M₁In (K₁ := Cc⟮xE⟯) ι hCc0 hD) q) = j (Tower.valP x₀ t₁ q) := fun q ↦ by
    apply Subtype.ext
    rw [algebraMap_adjoinSimple, GPoly.toPoly_eq_sum_range _ q ([], [1])]
    change _ = j₀' (Tower.valP x₀ t₁ q)
    simp only [Tower.valP, map_sum, map_mul, map_pow, map_div₀, aeval_C, aeval_X,
      Tower.sem_M₁In, ev, hvalE]
    rfl
  let M₂E : CField (GFrac (GFrac R)) (Cc⟮xE⟯)⟮t1E⟯ ((Tower.ops₁g R).monomial (Tower.hexpW Hn Hd)) :=
    (Tower.M₁In (K₁ := Cc⟮xE⟯) ι hCc0 hD).monomialIn (Tower.hexpW Hn Hd) (Cc⟮xE⟯)⟮t1E⟯ fun P ↦ by
      rw [Tower.toPoly_hexpW_In]; exact hD₂ P
  have hsemG : ∀ q : GFrac (GFrac R), M₂E.sem q = j (Tower.valG x₀ t₁ q) := fun q ↦ by
    change algebraMap (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ (GPoly.toPoly (Tower.M₁In (K₁ := Cc⟮xE⟯) ι hCc0 hD) q.1) /
      algebraMap (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ (GPoly.toPoly (Tower.M₁In (K₁ := Cc⟮xE⟯) ι hCc0 hD) q.2) = _
    rw [hvalP, hvalP, Tower.valG, map_div₀]
  -- (3) `t₂ = exp a` is transcendental over `F₂`: `a′ = G/t₁ᵏ`, `deg G > k`
  set M₁ := Tower.M₁In (K₁ := Cc⟮xE⟯) ι hCc0 hD with hM₁
  have hjt₁ : j t₁ = algebraMap (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ X := by
    apply Subtype.ext
    rw [algebraMap_adjoinSimple, aeval_X]
    rfl
  set η₂'' : (Cc⟮xE⟯)⟮t1E⟯ := j (Tower.valP x₀ t₁ G / t₁ ^ k) with hη₂''
  have hη₂'' : η₂'' = algebraMap (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ (GPoly.toPoly M₁ G) /
      algebraMap (Cc⟮xE⟯)[X] (Cc⟮xE⟯)⟮t1E⟯ X ^ k := by
    rw [hη₂'', map_div₀, map_pow, hjt₁, ← hvalP G]
  have htE0 : tE ≠ 0 := fun h ↦ ht0 ((map_eq_zero_iff ψ (algebraMap K E).injective).mp h)
  have htE'' : tE′ = algebraMap (Cc⟮xE⟯)⟮t1E⟯ E η₂'' * tE := by
    rw [htE, hψ, deriv_algebraMap, ht, map_mul]
    rfl
  have hder : ∀ P : (Cc⟮xE⟯)[X], (P′).natDegree ≤ P.natDegree := fun P ↦ by
    rw [hD₂]; exact Tower.natDegree_implicitDeriv_C_mul_X_le _ P
  obtain ⟨hGX, hGd⟩ := Tower.elCerts_spec M₁ G k hG0 hGdeg
  have htr2 : Transcendental (Cc⟮xE⟯)⟮t1E⟯ tE :=
    transcendental_exp_laurent (K₂ := (Cc⟮xE⟯)⟮t1E⟯) hder (GPoly.toPoly M₁ G) k hGd htE0
      (by rw [htE'', hη₂''])
  -- (5) the Laurent step
  let fr : GFrac (GFrac R) → (Cc⟮xE⟯)⟮t1E⟯ := fun q ↦ j (Tower.valG x₀ t₁ q)
  let Ap : ((Cc⟮xE⟯)⟮t1E⟯)[X] := C (j A₀) * X ^ n +
    ∑ k ∈ (Finset.range N).erase n, C (fr (A k)) * X ^ k
  have htn : tE ^ n ≠ 0 := pow_ne_zero _ htE0
  have hjE : ∀ f : F₀, algebraMap (Cc⟮xE⟯)⟮t1E⟯ E (j f) = ψ (algebraMap F₀ K f) := fun f ↦ rfl
  have hAp : aeval tE Ap / tE ^ n = ψ (algebraMap F₀ K A₀ + ∑ k ∈ (Finset.range N).erase n,
      algebraMap F₀ K (Tower.valG x₀ t₁ (A k)) * t ^ k / t ^ n) := by
    simp only [Ap, map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, hjE, fr]
    rw [add_div, Finset.sum_div, mul_div_assoc, div_self htn, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_div₀, map_mul, map_pow]
    rfl
  have hcoeff : Ap.coeff j₀ = fr (A j₀) := by
    simp only [Ap, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [if_neg hj₀n, mul_zero, zero_add, Finset.sum_eq_single j₀]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h'
      exact absurd (Finset.mem_erase.mpr ⟨hj₀n, Finset.mem_range.mpr hj₀⟩) h'
  obtain ⟨y, hy⟩ := (rde_step_exponential_laurent (F := (Cc⟮xE⟯)⟮t1E⟯) tE htr2 η₂'' htE'' hconst2
    s c' u (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩) v (hcf _ hv) Ap n (by
      rw [hAp, heq]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [c', dif_pos hi]
      rfl)).1 j₀ hj₀n
  rw [hcoeff] at hy  -- (6) `rdeEL` is complete
  have hz : ((j₀ : ℤ) - n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj₀n)
  have hA0' : GPoly.toPoly M₁ (A j₀).2 ≠ 0 := fun hz' ↦ by
    have := hD0 j₀ hj₀
    rw [(GPoly.isZero_iff M₁ _).mpr hz'] at this
    exact Bool.noConfusion this
  have hsome := Tower.rdeEL_complete (K₁ := Cc⟮xE⟯) (K₂ := (Cc⟮xE⟯)⟮t1E⟯) ι hCc0 hD Hn Hd
    hD₂ hconst G k hk hGX hGd ((j₀ : ℤ) - n) hz (A j₀).1 (A j₀).2 hA0' y (by
      change _ = M₂E.sem (A j₀)
      rw [hsemG]
      change _ = fr (A j₀)
      rw [← hy, ← hη₂'']
      push_cast
      ring)
  rw [hnone] at hsome
  exact Bool.noConfusion hsome

end CPoly

namespace Tower

open Differential CPoly

section Defs

variable {R : Type*} [Field R] [DecidableEq R] [HasNatTest R]

/-- The code of `t₂′/t₂ = G/t₁ᵏ` in `R(x)(t₁)`. -/
def gCodeEL (G : GPoly (GFrac R)) (k : ℕ) : GFrac (GFrac R) :=
  (G, GPoly.monomial (ops₁g R) k (ops₁g R).one)

/-- The coefficient `Aⱼ / c` (a fraction code with a non-zero denominator). -/
def elCoef (Hn Hd : CPoly R) (A : GPoly (GFrac (GFrac R))) (c : GFrac (GFrac R)) (j : ℕ) :
    GFrac (GFrac R) :=
  normF₂ ((ops₂h Hn Hd).mul (A.getD j (ops₂h Hn Hd).zero) ((ops₂h Hn Hd).inv c))

/-- **The decision for `A/D`, `D = c t₂ˢ`** (`c ∈ R(x)(t₁)`): `some false` when a Risch
equation `y′ + (j − s)(G/t₁ᵏ) y = Aⱼ/c` has no solution, `some true` when all have one and the
`t₂ˢ` coefficient of `A` is zero, `none` otherwise (or when `D` is not a monomial in `t₂`). -/
def integrateEL (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ) (A D : GPoly (GFrac (GFrac R))) :
    Option Bool :=
  match GPoly.trim (ops₂h Hn Hd) (GPoly.splitX (ops₂h Hn Hd) D).2 with
  | [c] =>
    if (List.range A.length).all (fun j ↦ decide (j = (GPoly.splitX (ops₂h Hn Hd) D).1) ||
        (rdeEL Hn Hd G k ((j : ℤ) - (GPoly.splitX (ops₂h Hn Hd) D).1) (elCoef Hn Hd A c j).1
          (elCoef Hn Hd A c j).2).isSome) then
      if (ops₂h Hn Hd).isZero (A.getD (GPoly.splitX (ops₂h Hn Hd) D).1 (ops₂h Hn Hd).zero) then
        some true
      else none
    else some false
  | _ => none

end Defs

/-- `(u tʲ / tˢ)′ = (u′ + (j − s) g u) tʲ / tˢ` when `t′ = g t`, `t ≠ 0`. -/
lemma deriv_mono_ts {L : Type*} [Field L] [Differential L] (t g u : L) (ht0 : t ≠ 0)
    (ht : t′ = g * t) (j s : ℕ) :
    (u * t ^ j / t ^ s)′ = (u′ + ((j : L) - s) * g * u) * t ^ j / t ^ s := by
  have hpow : ∀ n : ℕ, (t ^ n)′ = (n : L) * g * t ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, ht]
      simp only [smul_eq_mul]
      push_cast
      ring
  have hts : t ^ s ≠ 0 := pow_ne_zero _ ht0
  rw [Derivation.leibniz_div, Derivation.leibniz, hpow, hpow]
  simp only [smul_eq_mul]
  field_simp
  ring

universe u

variable {R K₁ K₂ : Type*} {K₃ : Type u} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R]
variable [Differential R] [Differential R[X]] [Field K₁] [CharZero K₁] [Algebra R[X] K₁]
variable [IsFractionRing R[X] K₁] [Differential K₁] [DifferentialAlgebra R[X] K₁]
variable [Differential K₁[X]] [Field K₂] [Differential K₂] [Algebra K₁[X] K₂]
variable [IsFractionRing K₁[X] K₂] [DifferentialAlgebra K₁[X] K₂]
variable [Algebra K₁ K₂] [IsScalarTower K₁ K₁[X] K₂] [DifferentialAlgebra K₁ K₂]
variable [Differential K₂[X]] [Field K₃] [Differential K₃] [Algebra K₂[X] K₃]
variable [IsFractionRing K₂[X] K₃] [DifferentialAlgebra K₂[X] K₃]
variable [Algebra K₂ K₃] [IsScalarTower K₂ K₂[X] K₃] [DifferentialAlgebra K₂ K₃]

variable [CPoly.HasRatRoots R]
variable (h0 : ∀ r : R, r′ = 0) {Hn Hd μ : CPoly R}
  (M : ModelHW (K₁ := K₁) (K₂ := K₂) (RingHom.id R) Hn Hd μ)

set_option maxHeartbeats 3200000 in
/-- **`integrateEL` is correct** whenever it answers. -/
theorem integrateEL_decides (G : GPoly (GFrac R)) (k : ℕ) (hc : elCerts G k = true)
    (hD₃ : ∀ P : K₂[X],
      P′ = implicitDeriv (C ((M.cf (RingHom.id R) h0).sem (gCodeEL G k)) * X) P)
    (A D : GPoly (GFrac (GFrac R))) (hD0 : GPoly.isZero (ops₂h Hn Hd) D = false) (b : Bool)
    (hb : integrateEL Hn Hd G k A D = some b) :
    HasElementaryIntegral
        (algebraMap K₂[X] K₃ (GPoly.toPoly (M.cf (RingHom.id R) h0) A) /
          algebraMap K₂[X] K₃ (GPoly.toPoly (M.cf (RingHom.id R) h0) D)) ↔ b = true := by
  classical
  simp only [elCerts, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hk, hG0⟩, hGdeg⟩ := hc
  set φ₁ := algebraMap R[X] K₁ with hφ₁
  set φ₂ := algebraMap K₁[X] K₂ with hφ₂
  set φ₃ := algebraMap K₂[X] K₃ with hφ₃
  have hchar2 : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap K₁ K₂).injective
  have hchar3 : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap K₂ K₃).injective
  -- `R`-algebra structures
  let ψ : R[X] →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let _ : Algebra R K₂ := (ψ.comp C).toAlgebra
  let _ : Algebra R K₃ := ((algebraMap K₂ K₃).comp (ψ.comp C)).toAlgebra
  have hST : IsScalarTower R K₂ K₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hCφ₂ : ∀ e : K₁, φ₂ (C e) = algebraMap K₁ K₂ e := fun e ↦ by
    rw [IsScalarTower.algebraMap_apply K₁ K₁[X] K₂, Polynomial.algebraMap_eq]
  have hCφ₃ : ∀ e : K₂, φ₃ (C e) = algebraMap K₂ K₃ e := fun e ↦ by
    rw [IsScalarTower.algebraMap_apply K₂ K₂[X] K₃, Polynomial.algebraMap_eq]
  set x₀ : K₂ := ψ X with hx₀d
  set t₁ : K₂ := φ₂ X with ht₁d
  set t : K₃ := φ₃ X with htd
  have haev : ∀ P : R[X], aeval x₀ P = ψ P := fun P ↦ by
    rw [aeval_def]
    conv_rhs => rw [← eval₂_C_X (p := P)]
    rw [hom_eval₂]
    rfl
  have hev : ∀ q : CPoly R × CPoly R, algebraMap K₁ K₂ (ev K₁ (RingHom.id R) q) =
      aeval x₀ (toPoly q.1) / aeval x₀ (toPoly q.2) := fun q ↦ by
    rw [haev, haev, ev, Polynomial.map_id, Polynomial.map_id, map_div₀]
    rfl
  have hR : ∀ r : R, (algebraMap R K₂ r)′ = 0 := fun r ↦ by
    change (algebraMap K₁ K₂ (φ₁ (C r)))′ = 0
    rw [deriv_algebraMap, deriv_algebraMap, M.hD, derivative_C, map_zero, map_zero]
  have hx₀ : x₀′ = 1 := by
    change (algebraMap K₁ K₂ (φ₁ X))′ = 1
    rw [deriv_algebraMap, deriv_algebraMap, M.hD, derivative_X, map_one, map_one]
  have ht₁0 : t₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K₁[X] K₂)).mpr X_ne_zero
  have ht₁ : t₁′ = aeval x₀ (toPoly Hn) / aeval x₀ (toPoly Hd) * t₁ := by
    rw [haev, haev, ht₁d, deriv_algebraMap, M.hD₂, implicitDeriv_X, map_mul, hCφ₂]
    congr 1
    rw [ηh, Polynomial.map_id, Polynomial.map_id, map_div₀]
    rfl
  -- generation
  have hgen₀ : adjoin R {x₀, t₁} = (⊤ : IntermediateField R K₂) := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    refine mem_subfield_of_isFractionRing (F := K₁) (adjoin R {x₀, t₁}).toSubfield (fun a ↦ ?_)
      (subset_adjoin R _ (Or.inr rfl)) y
    rw [hCφ₂]
    refine mem_subfield_of_isFractionRing (F := R)
      ((adjoin R {x₀, t₁}).toSubfield.comap (algebraMap K₁ K₂)) (fun r ↦ ?_) ?_ a
    · exact (adjoin R {x₀, t₁}).algebraMap_mem r
    · exact subset_adjoin R _ (Or.inl rfl)
  have hgen : adjoin K₂ {t} = (⊤ : IntermediateField K₂ K₃) := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    refine mem_subfield_of_isFractionRing (F := K₂) (adjoin K₂ {t}).toSubfield (fun a ↦ ?_)
      (mem_adjoin_simple_self K₂ t) y
    rw [hCφ₃]
    exact (adjoin K₂ {t}).algebraMap_mem a
  -- the model of `R(x)(t₁)` and its values
  set M₁ := M₁In (K₁ := K₁) (RingHom.id R) h0 M.hD with hM₁
  set M₂ := M.cf (K₂ := K₂) (RingHom.id R) h0 with hM₂
  have hvalP : ∀ q : GPoly (GFrac R), valP x₀ t₁ q = φ₂ (GPoly.toPoly M₁ q) := fun q ↦ by
    rw [GPoly.toPoly_eq_sum_range _ q ([], [1])]
    simp only [valP, map_sum, map_mul, map_pow, hCφ₂, hM₁, sem_M₁In, hev]
    rfl
  have hvalG : ∀ q : GFrac (GFrac R), valG x₀ t₁ q = M₂.sem q := fun q ↦ by
    rw [hM₂, ModelHW.cf, sem_M₂H, valG, hvalP, hvalP]
  have hsemg : M₂.sem (gCodeEL G k) = valP x₀ t₁ G / t₁ ^ k := by
    rw [hM₂, ModelHW.cf, sem_M₂H, gCodeEL, hvalP, toPoly_monomial_one (RingHom.id R) h0 M.hD,
      map_pow]
  have ht : t′ = algebraMap K₂ K₃ (valP x₀ t₁ G / t₁ ^ k) * t := by
    rw [← hsemg, htd, deriv_algebraMap, hD₃, ← hCφ₃]
    simp [implicitDeriv]
    rfl
  have ht0 : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K₂[X] K₃)).mpr X_ne_zero
  have hDne : GPoly.toPoly M₂ D ≠ 0 := fun hz ↦ by
    rw [(GPoly.isZero_iff M₂ D).mpr hz] at hD0
    exact Bool.noConfusion hD0
  have hφX : φ₃ X = t := rfl
  -- the shape of `D`
  have hsp := GPoly.toPoly_splitX M₂ D
  unfold integrateEL at hb
  generalize hspd : GPoly.splitX (ops₂h Hn Hd) D = sp at hb hsp
  obtain ⟨s, D₁⟩ := sp
  simp only at hb hsp
  generalize htr : GPoly.trim (ops₂h Hn Hd) D₁ = tr at hb
  match tr, htr, hb with
  | [c], htr, hb =>
  have hD₁c : GPoly.toPoly M₂ D₁ = C (M₂.sem c) := by
    rw [← GPoly.toPoly_trim M₂ D₁, htr, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero]
  have hc0 : M₂.sem c ≠ 0 := fun h ↦ hDne (by rw [hsp, hD₁c, h, C_0, mul_zero])
  set N := A.length with hN
  have hcoef : ∀ j, M₂.sem (elCoef Hn Hd A c j) =
      M₂.sem (A.getD j (ops₂h Hn Hd).zero) / M₂.sem c := fun j ↦ by
    unfold elCoef normF₂
    split_ifs with hz
    · have hz' := (GPoly.isZero_iff M₁ _).mp hz
      have h1 : M₂.sem ((ops₂h Hn Hd).mul (A.getD j (ops₂h Hn Hd).zero) ((ops₂h Hn Hd).inv c)) = 0 := by
        rw [hM₂, ModelHW.cf, sem_M₂H, hz']
        simp
      rw [div_eq_mul_inv, ← CField.sem_inv, ← CField.sem_mul, h1, hM₂, ModelHW.cf, sem_M₂H]
      simp
    · rw [CField.sem_mul, CField.sem_inv, div_eq_mul_inv]
  have hcoef0 : ∀ j, GPoly.isZero (ops₁g R) (elCoef Hn Hd A c j).2 = false := fun j ↦ by
    unfold elCoef normF₂
    split_ifs with hz
    · exact Bool.eq_false_iff.mpr fun h' ↦ by
        have := (GPoly.isZero_iff M₁ _).mp h'
        simp [CField.sem_one] at this
    · exact Bool.eq_false_iff.mpr fun h' ↦ hz (by simpa using h')
  -- the integrand as a Laurent polynomial in `t`
  have hform : φ₃ (GPoly.toPoly M₂ A) / φ₃ (GPoly.toPoly M₂ D) =
      ∑ j ∈ Finset.range N, algebraMap K₂ K₃ (M₂.sem (elCoef Hn Hd A c j)) * t ^ j / t ^ s := by
    rw [GPoly.toPoly_eq_sum_range M₂ A (ops₂h Hn Hd).zero, hsp, hD₁c, map_sum, map_mul, map_pow,
      hφX, ← hN, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoef, map_mul, map_pow, hφX, hCφ₃, hCφ₃, map_div₀]
    have hts : t ^ s ≠ 0 := pow_ne_zero _ ht0
    have hc' : algebraMap K₂ K₃ (M₂.sem c) ≠ 0 := (map_ne_zero_iff _ (algebraMap K₂ K₃).injective).mpr hc0
    field_simp
  rw [hform]
  dsimp only at hb
  split_ifs at hb with hall hz
  · -- every equation is solvable and the `tˢ` coefficient is zero
    obtain rfl := Option.some.inj hb
    simp only [iff_true]
    have hzs : M₂.sem (elCoef Hn Hd A c s) = 0 := by
      rw [hcoef, (M₂.isZero_iff _).mp hz, zero_div]
    let Yf : ℕ → GPoly (GFrac R) := fun j ↦ (rdeEL Hn Hd G k ((j : ℤ) - s)
      (elCoef Hn Hd A c j).1 (elCoef Hn Hd A c j).2).getD []
    have hY : ∀ j ∈ (Finset.range N).erase s, rdeEL Hn Hd G k ((j : ℤ) - s)
        (elCoef Hn Hd A c j).1 (elCoef Hn Hd A c j).2 = some (Yf j) := fun j hj ↦ by
      obtain ⟨hjs, hjN⟩ := Finset.mem_erase.mp hj
      have := List.all_eq_true.mp hall j (List.mem_range.mpr (Finset.mem_range.mp hjN))
      rw [Bool.or_eq_true, decide_eq_true_eq] at this
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp (this.resolve_left hjs)
      simp only [Yf, hY, Option.getD_some]
    let u : ℕ → K₂ := fun j ↦ φ₂ (GPoly.toPoly M₁ (Yf j)) /
      φ₂ (GPoly.toPoly M₁ (elCoef Hn Hd A c j).2)
    have hu : ∀ j ∈ (Finset.range N).erase s,
        (u j)′ + ((j : K₂) - s) * (valP x₀ t₁ G / t₁ ^ k) * u j = M₂.sem (elCoef Hn Hd A c j) :=
      fun j hj ↦ by
        have hd0 : GPoly.toPoly M₁ (elCoef Hn Hd A c j).2 ≠ 0 := fun h' ↦ by
          have := hcoef0 j
          rw [(GPoly.isZero_iff M₁ _).mpr h'] at this
          exact Bool.noConfusion this
        have := rdeEL_sound (K₁ := K₁) (K₂ := K₂) (RingHom.id R) h0 M.hD Hn Hd M.hD₂ G k
          ((j : ℤ) - s) _ _ hd0 (hY j hj)
        rw [hM₂, ModelHW.cf, sem_M₂H, ← this, hvalP, ht₁d]
        push_cast
        ring
    have hsum : ∑ j ∈ Finset.range N, algebraMap K₂ K₃ (M₂.sem (elCoef Hn Hd A c j)) * t ^ j /
        t ^ s = (∑ j ∈ (Finset.range N).erase s, algebraMap K₂ K₃ (u j) * t ^ j / t ^ s)′ := by
      rw [← Finset.sum_erase (Finset.range N) (a := s)
        (by rw [hzs, map_zero, zero_mul, zero_div])]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [deriv_mono_ts t (algebraMap K₂ K₃ (valP x₀ t₁ G / t₁ ^ k)) _ ht0 ht, deriv_algebraMap,
        ← hu j hj]
      simp only [map_add, map_mul, map_sub, map_natCast]
    rw [hsum]
    exact hasElementaryIntegral_of_deriv _
  · -- a Risch equation without solution
    obtain rfl := Option.some.inj hb
    simp only [Bool.false_eq_true, iff_false]
    obtain ⟨j₀, hj₀m, hj₀⟩ : ∃ j₀ ∈ List.range N, ¬(decide (j₀ = s) || (rdeEL Hn Hd G k
        ((j₀ : ℤ) - s) (elCoef Hn Hd A c j₀).1 (elCoef Hn Hd A c j₀).2).isSome) = true := by
      by_contra hne
      push_neg at hne
      exact hall (List.all_eq_true.mpr hne)
    rw [Bool.or_eq_true, decide_eq_true_eq, not_or] at hj₀
    obtain ⟨hj₀s, hnone⟩ := hj₀
    rw [Option.not_isSome_iff_eq_none] at hnone
    have hj₀N := List.mem_range.mp hj₀m
    rintro ⟨E, _, _, _, _, hE, g, hg⟩
    by_cases hsN : s < N
    · refine CPoly.not_elementary_EL hR x₀ t₁ hx₀ Hn Hd μ M.hHn0 M.hHd0 M.hcop M.hcert ht₁0 ht₁
        hgen₀ G k hk hG0 hGdeg t ht0 hgen ht N s (elCoef Hn Hd A c)
        (M₂.sem (elCoef Hn Hd A c s)) (fun j _ ↦ hcoef0 j) j₀ hj₀N hj₀s hnone E hE g ?_
      rw [hg]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hsN), mul_div_assoc,
        div_self (pow_ne_zero _ ht0), mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvalG]
    · refine CPoly.not_elementary_EL hR x₀ t₁ hx₀ Hn Hd μ M.hHn0 M.hHd0 M.hcop M.hcert ht₁0 ht₁
        hgen₀ G k hk hG0 hGdeg t ht0 hgen ht N s (elCoef Hn Hd A c) 0
        (fun j _ ↦ hcoef0 j) j₀ hj₀N hj₀s hnone E hE g ?_
      rw [hg]
      congr 1
      rw [map_zero, zero_add, Finset.erase_eq_of_notMem (by simpa using hsN)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvalG]
  | [], _, hb => exact absurd hb (by simp)
  | _ :: _ :: _, _, hb => exact absurd hb (by simp)

end Tower

namespace Tower

open Differential CPoly

universe u

variable {R K₁ K₂ : Type*} {K₃ : Type u} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R]
variable [Differential R] [Differential R[X]] [Field K₁] [CharZero K₁] [Algebra R[X] K₁]
variable [IsFractionRing R[X] K₁] [Differential K₁] [DifferentialAlgebra R[X] K₁]
variable [Differential K₁[X]] [Field K₂] [Differential K₂] [Algebra K₁[X] K₂]
variable [IsFractionRing K₁[X] K₂] [DifferentialAlgebra K₁[X] K₂]
variable [Algebra K₁ K₂] [IsScalarTower K₁ K₁[X] K₂] [DifferentialAlgebra K₁ K₂]
variable [Differential K₂[X]] [Field K₃] [Differential K₃] [Algebra K₂[X] K₃]
variable [IsFractionRing K₂[X] K₃] [DifferentialAlgebra K₂[X] K₃]
variable [Algebra K₂ K₃] [IsScalarTower K₂ K₂[X] K₃] [DifferentialAlgebra K₂ K₃]
variable [CPoly.HasRatRoots R]

/-- **`integrateEL`**, model-free statement. -/
theorem integrateEL_decides_val (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R)
    (hHn0 : toPoly Hn ≠ 0) (hHd0 : toPoly Hd ≠ 0)
    (hcop : IsCoprime (toPoly Hn) (toPoly Hd)) (hcert : CPoly.hyperexpMonomialCheck Hn Hd μ = true)
    (G : GPoly (GFrac R)) (k : ℕ) (hc : elCerts G k = true)
    (hD : ∀ P : R[X], P′ = derivative P)
    (hD₂ : ∀ P : K₁[X], P′ = implicitDeriv (C (algebraMap R[X] K₁ (toPoly Hn) /
      algebraMap R[X] K₁ (toPoly Hd)) * X) P)
    (hD₃ : ∀ P : K₂[X], P′ = implicitDeriv (C (val₂ K₁ K₂ (gCodeEL G k)) * X) P)
    (A D : GPoly (GFrac (GFrac R))) (hD0 : GPoly.isZero (ops₂h Hn Hd) D = false) (b : Bool)
    (hb : integrateEL Hn Hd G k A D = some b) :
    HasElementaryIntegral (val₃ K₁ K₂ K₃ A D) ↔ b = true := by
  have hval₁ : ∀ q : GFrac R, ev K₁ (RingHom.id R) q = val₁ K₁ q := fun q ↦ by
    rw [ev, val₁, Polynomial.map_id, Polynomial.map_id]
  have M : ModelHW (K₁ := K₁) (K₂ := K₂) (RingHom.id R) Hn Hd μ :=
    ModelHW.of (RingHom.id R) hD hHn0 hHd0 hcop hcert fun P ↦ by
      rw [ηh, Polynomial.map_id, Polynomial.map_id]; exact hD₂ P
  have hp₁ : ∀ p : GPoly (GFrac R),
      GPoly.toPoly (M₁In (K₁ := K₁) (RingHom.id R) h0 M.hD) p = polyVal (val₁ K₁) p :=
    toPoly_eq_polyVal _ _ fun a ↦ by rw [sem_M₁In, hval₁]
  have hs₂ : ∀ a : GFrac (GFrac R), (M.cf (K₂ := K₂) (RingHom.id R) h0).sem a = val₂ K₁ K₂ a :=
    fun a ↦ by rw [ModelHW.cf, sem_M₂H, hp₁, hp₁, val₂]
  have hp₂ : ∀ p : GPoly (GFrac (GFrac R)),
      GPoly.toPoly (M.cf (K₂ := K₂) (RingHom.id R) h0) p = polyVal (val₂ K₁ K₂) p :=
    toPoly_eq_polyVal _ _ hs₂
  rw [val₃, ← hp₂, ← hp₂]
  exact integrateEL_decides h0 M G k hc (fun P ↦ by rw [hs₂]; exact hD₃ P) A D hD0 b hb

end Tower

namespace Tower

open Differential CPoly GenAnti

section DefsEL

variable {R : Type} [Field R] [DecidableEq R] [HasNatTest R] [CPoly.HasRatRoots R]

/-- `(tA)′ = G/t₁ᵏ` on codes of `R(x)(t₁)`. -/
def elArgChk (Hn Hd : CPoly R) (cs : ℕ → R) (tA : ME) (G : GPoly (GFrac R)) (k : ℕ) : Bool :=
  (ops₂h Hn Hd).isZero ((ops₂h Hn Hd).add
    ((ops₂h Hn Hd).deriv (tA.comp ((ops₁g R).monomial (hexpW Hn Hd)) (atom2 cs)))
    ((ops₂h Hn Hd).neg (gCodeEL G k)))

/-- The hyperexponential certificates of `t₁′ = (Hn/Hd) t₁`. -/
def hexpCerts (Hn Hd μ : CPoly R) : Bool :=
  !isZero Hn && !isZero Hd && Tower2Spec.coprimeCheck Hn Hd && hyperexpMonomialCheck Hn Hd μ

/-- **The decision on the expression tree** for the shape: `t₁′ = (Hn/Hd) t₁`,
`t₂′ = (G/t₁ᵏ) t₂`. -/
def decideEL (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ) (cs : ℕ → R) (e : ME) :
    Option Bool :=
  if GPoly.isZero ((ops₁g R).monomial (hexpW Hn Hd))
      (e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
        (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs)).2 then some true
  else integrateEL Hn Hd G k
    (e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
      (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs)).1
    (e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
      (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs)).2

end DefsEL

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R] [Differential R]
variable [CPoly.HasRatRoots R]

set_option maxHeartbeats 1000000 in
/-- **The canonical tower** `RatFunc (RatFunc (RatFunc R))`, `t₁′ = η t₁`, `t₂′ = (G/t₁ᵏ) t₂`. -/
theorem integrateEL_decides_concrete (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R)
    (hHn0 : toPoly Hn ≠ 0) (hHd0 : toPoly Hd ≠ 0)
    (hcop : IsCoprime (toPoly Hn) (toPoly Hd)) (hcert : CPoly.hyperexpMonomialCheck Hn Hd μ = true)
    (G : GPoly (GFrac R)) (k : ℕ) (hc : elCerts G k = true)
    (A D : GPoly (GFrac (GFrac R))) (hD0 : GPoly.isZero (ops₂h Hn Hd) D = false) (b : Bool)
    (hb : integrateEL Hn Hd G k A D = some b) :
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    letI : Differential (RatFunc (RatFunc R)) :=
      ratFuncOfDeriv (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
        algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
    letI : Differential (RatFunc (RatFunc (RatFunc R))) :=
      ratFuncOfDeriv (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k)) * X)
    HasElementaryIntegral
        (val₃ (RatFunc R) (RatFunc (RatFunc R)) (RatFunc (RatFunc (RatFunc R))) A D) ↔
      b = true := by
  let _ : Differential R[X] := polynomialOfDeriv (1 : R[X])
  let _ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  let _ : Differential (RatFunc R)[X] :=
    polynomialOfDeriv (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
      algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
  let _ : Differential (RatFunc (RatFunc R)) :=
    ratFuncOfDeriv (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
      algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
  have hDA1 : DifferentialAlgebra (RatFunc R) (RatFunc (RatFunc R)) :=
    differentialAlgebra_ratFuncOfDeriv _
  have hDA1' : DifferentialAlgebra (RatFunc R)[X] (RatFunc (RatFunc R)) :=
    differentialAlgebra_ofFractionRing _ _
  let _ : Differential (RatFunc (RatFunc R))[X] :=
    polynomialOfDeriv (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k)) * X)
  let _ : Differential (RatFunc (RatFunc (RatFunc R))) :=
    ratFuncOfDeriv (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k)) * X)
  have hDA2 : DifferentialAlgebra (RatFunc (RatFunc R)) (RatFunc (RatFunc (RatFunc R))) :=
    differentialAlgebra_ratFuncOfDeriv _
  have hDA2' : DifferentialAlgebra (RatFunc (RatFunc R))[X] (RatFunc (RatFunc (RatFunc R))) :=
    differentialAlgebra_ofFractionRing _ _
  exact integrateEL_decides_val (K₁ := RatFunc R) (K₂ := RatFunc (RatFunc R))
    (K₃ := RatFunc (RatFunc (RatFunc R))) h0 Hn Hd μ hHn0 hHd0 hcop hcert G k hc
    (fun P ↦ implicitDeriv_one_of_trivial h0 P) (fun P ↦ rfl) (fun P ↦ rfl) A D hD0 b hb

set_option maxHeartbeats 1600000 in
/-- In the canonical `R(x)(t₁)`: `u′ = n (G/t₁ᵏ) u`, `n ≥ 1`, has only the zero solution. -/
theorem tr3_EL (h0 : ∀ r : R, r′ = 0) (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ)
    (hc : elCerts G k = true) :
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    letI : Differential (RatFunc (RatFunc R)) :=
      ratFuncOfDeriv (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
        algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
    ∀ n : ℕ, 0 < n → ∀ u : RatFunc (RatFunc R),
      u′ = n * val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k) * u → u = 0 := by
  simp only [elCerts, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hk, hG0⟩, hGdeg⟩ := hc
  let _ : Differential R[X] := polynomialOfDeriv (1 : R[X])
  let _ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  let _ : Differential (RatFunc R)[X] :=
    polynomialOfDeriv (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
      algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
  let _ : Differential (RatFunc (RatFunc R)) :=
    ratFuncOfDeriv (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
      algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
  have hDA1' : DifferentialAlgebra (RatFunc R)[X] (RatFunc (RatFunc R)) :=
    differentialAlgebra_ofFractionRing _ _
  let _ : Differential (RatFunc (RatFunc R))[X] :=
    polynomialOfDeriv (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k)) * X)
  have hval₁ : ∀ q : GFrac R, ev (RatFunc R) (RingHom.id R) q = val₁ (RatFunc R) q :=
    fun q ↦ by rw [ev, val₁, Polynomial.map_id, Polynomial.map_id]
  have hD : ∀ P : R[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial h0 P
  set M₁ := M₁In (K₁ := RatFunc R) (RingHom.id R) h0 hD with hM₁
  have hp₁ : ∀ p : GPoly (GFrac R), GPoly.toPoly M₁ p = polyVal (val₁ (RatFunc R)) p :=
    toPoly_eq_polyVal _ _ fun a ↦ by rw [hM₁, sem_M₁In, hval₁]
  have hval : val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k) =
      algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ G) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) X ^ k := by
    rw [val₂, gCodeEL, ← hp₁, ← hp₁, toPoly_monomial_one (RingHom.id R) h0 hD, map_pow]
  obtain ⟨-, hGd⟩ := elCerts_spec M₁ G k hG0 hGdeg
  have hconst := exp_laurent_no_new_constants (K₁ := RatFunc R) (K₂ := RatFunc (RatFunc R))
    (fun P ↦ natDegree_implicitDeriv_C_mul_X_le _ P) (GPoly.toPoly M₁ G) k hGd
    (fun P ↦ by rw [← hval]; rfl)
  exact fun n hn u hu ↦ eq_zero_of_hconst_exp _ (fun P ↦ rfl) hconst n hn u hu

section Arg

variable {L : Type} [Field L] [Differential L] [CharZero L]

set_option maxHeartbeats 3200000 in
/-- **`t₂ = exp v`, `v` the value of a tree with `v′ = G/t₁ᵏ`** (checked on codes): through
every pair of embeddings of the canonical levels, `t₂′` is the image of `G/t₁ᵏ`. -/
theorem arg_w₃EL (h0 : ∀ r : R, r′ = 0) (Hn Hd : CPoly R) (cs : ℕ → R) (tA : ME)
    (G : GPoly (GFrac R)) (k : ℕ) (hchk : elArgChk Hn Hd cs tA G k = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0)
    (ht₁ : t₁′ = eval₂ (liftT ι x inj₁) t₁
      (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X))
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ * t₂) :
    t₂′ = liftT (liftT ι x inj₁) t₁ inj₂
      (val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k)) * t₂ := by
  classical
  let _ : Differential R[X] := polynomialOfDeriv (1 : R[X])
  let _ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ P : R[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial h0 P
  have hval₁ : ∀ q : GFrac R, CPoly.ev (RatFunc R) (RingHom.id R) q = val₁ (RatFunc R) q :=
    fun q ↦ by rw [CPoly.ev, val₁, Polynomial.map_id, Polynomial.map_id]
  set M₁ := M₁In (K₁ := RatFunc R) (RingHom.id R) h0 hD with hM₁
  let _ : Differential (RatFunc R)[X] := polynomialOfDeriv (GPoly.toPoly M₁ (hexpW Hn Hd))
  let _ : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv (GPoly.toPoly M₁ (hexpW Hn Hd))
  have hDA1' : DifferentialAlgebra (RatFunc R)[X] (RatFunc (RatFunc R)) :=
    differentialAlgebra_ofFractionRing _ _
  set M₂ := M₁.monomialIn (hexpW Hn Hd) (RatFunc (RatFunc R)) (fun _ ↦ rfl) with hM₂
  have hs₁ : ∀ q : GFrac R, M₁.sem q = val₁ (RatFunc R) q := fun q ↦ by
    rw [hM₁, sem_M₁In, hval₁]
  have hp₁ : ∀ p : GPoly (GFrac R), GPoly.toPoly M₁ p = polyVal (val₁ (RatFunc R)) p :=
    toPoly_eq_polyVal _ _ hs₁
  have hs₂ : ∀ q : GFrac (GFrac R), M₂.sem q =
      algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ q.1) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ q.2) := fun _ ↦ rfl
  set φ₁ := liftT ι x inj₁ with hφ₁
  set φ₂ := liftT φ₁ t₁ inj₂ with hφ₂
  have hφ₁d : ∀ z : RatFunc R, (φ₁ z)′ = φ₁ z′ :=
    liftT_deriv ι x inj₁ (fun r ↦ by rw [hι, h0, map_zero]) (1 : R[X])
      (by rw [eval₂_one]; exact hx)
  have hw : GPoly.toPoly M₁ (hexpW Hn Hd) = C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
      algebraMap R[X] (RatFunc R) (toPoly Hd)) * X := by
    rw [hM₁, toPoly_hexpW_In, ηh, Polynomial.map_id, Polynomial.map_id]
  have ht₁' : t₁′ = eval₂ φ₁ t₁ (GPoly.toPoly M₁ (hexpW Hn Hd)) := by rw [hw]; exact ht₁
  have hφ₂d : ∀ z : RatFunc (RatFunc R), (φ₂ z)′ = φ₂ z′ :=
    liftT_deriv φ₁ t₁ inj₂ hφ₁d (GPoly.toPoly M₁ (hexpW Hn Hd)) ht₁'
  obtain ⟨q, hq⟩ : ∃ q, q = tA.comp ((ops₁g R).monomial (hexpW Hn Hd)) (atom2 cs) := ⟨_, rfl⟩
  have hsemq : M₂.sem q = tA.ev (fun i ↦ M₂.sem (atom2 cs i)) := by
    rw [hq]
    exact @sem_comp _ _ _ _
      (charZero_of_injective_algebraMap (algebraMap R (RatFunc (RatFunc R))).injective) _ M₂
      (atom2 cs) _ (fun _ ↦ rfl) tA
  have hlift : ∀ c : GFrac R, φ₂ (M₂.sem (liftC (ops₁g R) c)) = φ₁ (M₁.sem c) := fun c ↦ by
    rw [hs₂]
    simp only [liftC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, mul_zero, add_zero,
      map_one, div_one, hφ₂, liftT_algebraMap, eval₂_C]
  have hcst : ∀ p : CPoly R, φ₁ (M₁.sem (p, [1])) = eval₂ ι x (toPoly p) := fun p ↦ by
    rw [hs₁, val₁, map_div₀, hφ₁, liftT_algebraMap, liftT_algebraMap]
    simp [CPoly.toPoly]
  have hatoms : (fun i ↦ φ₂ (M₂.sem (atom2 cs i))) = envA ι x t₁ cs := by
    funext i
    match i with
    | 0 =>
      change φ₂ (M₂.sem (liftC _ _)) = x
      rw [hlift, hcst]
      simp [CPoly.toPoly]
    | 1 =>
      change φ₂ (M₂.sem (tC _)) = t₁
      rw [hs₂]
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | 2 =>
      change φ₂ (M₂.sem (tC _)) = t₁
      rw [hs₂]
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | n + 3 =>
      change φ₂ (M₂.sem (liftC _ _)) = ι (cs n)
      rw [hlift, hcst]
      simp [CPoly.toPoly]
  have hvq : φ₂ (M₂.sem q) = tA.ev (envA ι x t₁ cs) := by
    rw [hsemq, ME.map_ev, hatoms]
  -- the check: `(M₂.sem q)′ = M₂.sem (gCodeEL G k)`
  unfold elArgChk at hchk
  rw [← hq] at hchk
  have h1 := (M₂.isZero_iff ((ops₂h Hn Hd).add ((ops₂h Hn Hd).deriv q)
    ((ops₂h Hn Hd).neg (gCodeEL G k)))).mp hchk
  change M₂.sem (((ops₁g R).monomial (hexpW Hn Hd)).add (((ops₁g R).monomial (hexpW Hn Hd)).deriv q)
    (((ops₁g R).monomial (hexpW Hn Hd)).neg (gCodeEL G k))) = 0 at h1
  rw [M₂.sem_add, M₂.sem_neg, M₂.sem_deriv, add_neg_eq_zero] at h1
  have hg : M₂.sem (gCodeEL G k) = val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k) := by
    rw [hs₂, val₂, hp₁, hp₁]
  rw [ht₂, ← hvq, hφ₂d, h1, hg]

set_option maxHeartbeats 3200000 in
/-- **An exponential of a Laurent polynomial in a hyperexponential, in any differential field**:
`L` generated by `x`, `t₁`, `t₂` and its constants, `x′ = 1`, `t₁′ = (Hn/Hd) t₁`,
`t₂′ = (tA)′ t₂` with `(tA)′ = G/t₁ᵏ` (checked on codes): `decideEL` is correct when it
answers. -/
theorem decideEL_nat (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R) (hh : hexpCerts Hn Hd μ = true)
    (G : GPoly (GFrac R)) (k : ℕ) (hc : elCerts G k = true) (cs : ℕ → R) (tA : ME)
    (hA : elArgChk Hn Hd cs tA G k = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ * t₂) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) (b : Bool) (hb : decideEL Hn Hd G k cs e = some b) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔ b = true := by
  classical
  simp only [hexpCerts, Bool.and_eq_true, Bool.not_eq_true'] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  have hHn0 := ne_zero_of_isZero_false h1
  have hHd0 := ne_zero_of_isZero_false h2
  have hcop := coprimeCheck_sound h3
  letI iK₁ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  letI iK₂ : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv
    (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
  have ht₁' : ∀ inj₁, t₁′ = eval₂ (liftT ι x inj₁) t₁
      (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X) :=
    fun inj₁ ↦ by
      rw [eval₂_mul, eval₂_C, eval₂_X, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁
  have ht₂' : ∀ inj₁ inj₂, t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂
      (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (gCodeEL G k)) * X) := fun inj₁ inj₂ ↦ by
    rw [eval₂_mul, eval₂_C, eval₂_X]
    exact arg_w₃EL h0 Hn Hd cs tA G k hA ι x t₁ t₂ hι hx inj₁ inj₂ (ht₁' inj₁) ht₂
  obtain ⟨T, e1, e2, e3, e4⟩ := exists_towerReal h0 _ _ ι x t₁ t₂ hι hx ht₁' ht₂'
    (Or.inr ⟨_, rfl, h₁, tr2_hexp h0 Hn Hd μ hHn0 hHd0 hcop h4⟩)
    (Or.inr ⟨_, rfl, h₂, tr3_EL h0 Hn Hd G k hc⟩) gen
  set q := e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
    (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs) with hq
  have key := tree3_spec h0 (hexpW Hn Hd) [(ops₂h Hn Hd).zero, gCodeEL G k]
    (fun A D ↦ if A = q.1 ∧ D = q.2 then b else
      decide (HasElementaryIntegral (T.j (val₃ (RatFunc R) (RatFunc (RatFunc R))
        (RatFunc (RatFunc (RatFunc R))) A D))))
    ι x t₁ t₂ cs _ _ T e1 e2 e3 e4 (fun A D hD ↦ by
      by_cases hAD : A = q.1 ∧ D = q.2
      · rw [if_pos hAD]
        obtain ⟨rfl, rfl⟩ := hAD
        have hb' : integrateEL Hn Hd G k q.1 q.2 = some b := by
          unfold decideEL at hb
          rw [← hq, if_neg (by rw [hD]; exact Bool.false_ne_true)] at hb
          exact hb
        rw [T.hasElementaryIntegral_iff h0]
        exact integrateEL_decides_concrete h0 Hn Hd μ hHn0 hHd0 hcop h4 G k hc q.1 q.2 hD b hb'
      · rw [if_neg hAD, decide_eq_true_eq]) e
  rw [key, ← hq]
  by_cases hz : GPoly.isZero ((ops₁g R).monomial (hexpW Hn Hd)) q.2 = true
  · unfold decideEL at hb
    rw [← hq, if_pos hz] at hb
    rw [if_pos hz, ← Option.some.inj hb]
  · rw [if_neg hz]
    have hz' : (q.1 = q.1 ∧ q.2 = q.2) := ⟨rfl, rfl⟩
    simp only [hz', and_self, if_true]

end Arg

end Tower
