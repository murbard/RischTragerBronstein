import RischTragerBronstein.Mixed.KumGen
import RischTragerBronstein.Mixed.KumBiquad
import RischTragerBronstein.Elementary.AlgDeriv

/-!
# A root of `N/(αx + β)`, any exponent

Let `E = C(x, y)` with `yⁿ (αx + β) = N(x)`. In an algebraic closure of `E` take `u` with
`uⁿ = αx + β`; `M = E(u)` is a finite differential extension of `E`, and `Y = y u` has
`Yⁿ = N(x)`: `M` is generated over its constants by `u` and `Y`, and it is the field of
`linRad_spec` (a root of a linear polynomial, and a root of a polynomial in `x`). A tree `t` over
the atoms `0 ↦ x`, `1 ↦ u`, `2 ↦ Y` whose value is the image of `f ∈ E` (`y = Y/u`) is decided
there, and integrability is the same over `E` and over its finite extension `M`.

**`ratSplit_spec`**: a sound decision on the curve in `u` decides `f` over `E`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti Biquad

universe u

/-- A polynomial in `x` as a tree over the atom `0`. -/
def polyME : CPoly ℚ → ME
  | [] => .cst 0
  | c :: p => .add (.cst c) (.mul (.atom 0) (polyME p))

lemma polyME_ev {M : Type*} [Field M] [CharZero M] (g : ℕ → M) : ∀ p : CPoly ℚ,
    (polyME p).ev g = P (g 0) p
  | [] => by simp [polyME, ME.ev, P_nil]
  | c :: p => by
    rw [polyME, ME.ev, ME.ev, ME.ev, ME.ev, polyME_ev g p]
    simp [P, CPoly.toPoly]

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- a finite extension inside the algebraic closure
/-- **A root of `N/(αx + β)`.** -/
theorem ratSplit_spec (R : ℕ → CPoly ℚ → EE → Option Bool) (hR : RawSoundN.{u} R) (n : ℕ)
    (hn : 0 < n) (α β : ℚ) (hα : α ≠ 0) (N : CPoly ℚ) (t : ME) (ans : Bool)
    (h : linRadRunG R n n α β (polyME N) t = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : y ^ n * ((α : E) * x + (β : E)) = P x N)
    (hgen : ∀ z : E, z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪ {x, y}))
    (f : E)
    (hval : ∀ {M : Type u} [Field M] (φ : E →+* M) (g : ℕ → M), g 0 = φ x →
      g 2 * (g 1)⁻¹ = φ y → t.ev g = φ f) :
    ans = true ↔ HasElementaryIntegral f := by
  classical
  have htrx : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hα' : ((α : E))′ = 0 := by
    have : ((α : E)) = algebraMap Kc E (α : Kc) := by simp
    rw [this, deriv_algebraMap, hC, map_zero]
  have hβ' : ((β : E))′ = 0 := by
    have : ((β : E)) = algebraMap Kc E (β : Kc) := by simp
    rw [this, deriv_algebraMap, hC, map_zero]
  have hD0 : (α : E) * x + (β : E) ≠ 0 := by
    intro h0
    apply htrx
    refine ⟨C (algebraMap ℚ Kc α) * X + C (algebraMap ℚ Kc β), ?_, ?_⟩
    · intro hz
      have := congrArg (fun q : Kc[X] ↦ q.coeff 1) hz
      simp at this
      exact hα this
    · simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast, map_ratCast]
      exact h0
  -- a root `u` of `αx + β` in the algebraic closure
  obtain ⟨u, hu⟩ : ∃ u : AlgebraicClosure E, u ^ n =
      algebraMap E (AlgebraicClosure E) ((α : E) * x + (β : E)) :=
    IsAlgClosed.exists_pow_nat_eq _ hn
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hu
    exact hD0 ((algebraMap E (AlgebraicClosure E)).injective (by rw [← hu, map_zero]))
  have huM : u ∈ adjoin E ({u} : Set (AlgebraicClosure E)) := mem_adjoin_simple_self E u
  have hu' : u′ ∈ adjoin E ({u} : Set (AlgebraicClosure E)) := by
    have h1 : (u ^ n)′ = (algebraMap E (AlgebraicClosure E) ((α : E) * x + (β : E)))′ := by
      rw [hu]
    have h2 : ((α : E) * x + (β : E))′ = (α : E) := by
      rw [map_add, Derivation.leibniz, hα', hβ', hx]
      simp
    rw [Derivation.leibniz_pow, deriv_algebraMap, h2] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have hnu : (n : AlgebraicClosure E) * u ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hu0)
    have h3 : u′ = algebraMap E (AlgebraicClosure E) (α : E) /
        ((n : AlgebraicClosure E) * u ^ (n - 1)) := by
      rw [eq_div_iff hnu]
      linear_combination h1
    rw [h3]
    have hnM : (n : AlgebraicClosure E) ∈ adjoin E ({u} : Set (AlgebraicClosure E)) := by
      simpa using (adjoin E ({u} : Set (AlgebraicClosure E))).algebraMap_mem (n : E)
    exact div_mem ((adjoin E ({u} : Set (AlgebraicClosure E))).algebraMap_mem _)
      (mul_mem hnM (pow_mem huM _))
  have hMc : DerivClosed (adjoin E ({u} : Set (AlgebraicClosure E))) := by
    have h := (derivClosed_bot (F := E) (K := AlgebraicClosure E)).adjoin_set {u} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact (le_sup_right : adjoin E ({u} : Set (AlgebraicClosure E)) ≤
        ⊥ ⊔ adjoin E ({u} : Set (AlgebraicClosure E))) hu')
    rwa [bot_sup_eq] at h
  -- the differential field `M = E(u)`
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField E (AlgebraicClosure E),
      M = adjoin E ({u} : Set (AlgebraicClosure E)) := ⟨_, rfl⟩
  rw [← hMdef] at huM hMc
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M (AlgebraicClosure E) := differentialAlgebra_of_derivClosed hMc
  haveI : DifferentialAlgebra E M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure E) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  haveI : FiniteDimensional E M := by
    rw [hMdef]
    exact adjoin.finiteDimensional (IsIntegral.of_pow hn (by rw [hu]; exact isIntegral_algebraMap))
  -- the generators
  obtain ⟨uM, huMdef⟩ : ∃ uM : M, uM = ⟨u, huM⟩ := ⟨_, rfl⟩
  have huM0 : uM ≠ 0 := fun h0 ↦ hu0 (by
    have := congrArg Subtype.val h0
    rw [huMdef] at this
    exact this)
  have huMn : uM ^ n = (α : M) * algebraMap E M x + (β : M) := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [huMdef, map_pow, map_add, map_mul, map_ratCast, map_ratCast]
    change u ^ n = (α : AlgebraicClosure E) * algebraMap E (AlgebraicClosure E) x +
      (β : AlgebraicClosure E)
    rw [hu, map_add, map_mul, map_ratCast, map_ratCast]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → M, g = fun i ↦
      if i = 0 then algebraMap E M x else if i = 1 then uM else algebraMap E M y * uM :=
    ⟨_, rfl⟩
  have g0 : g 0 = algebraMap E M x := by rw [hg]; rfl
  have g1 : g 1 = uM := by rw [hg]; rfl
  have g2 : g 2 = algebraMap E M y * uM := by rw [hg]; rfl
  have hC' : ∀ c : constants M, c′ = 0 := fun _ ↦ rfl
  have hconst' : ∀ z : M, z′ = 0 → z ∈ Set.range (algebraMap (constants M) M) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hx' : (g 0)′ = 1 := by rw [g0, deriv_algebraMap, hx, map_one]
  have hu'' : g 1 ^ n = (α : M) * g 0 + (β : M) := by rw [g1, g0]; exact huMn
  have hPmap : ∀ q : CPoly ℚ, algebraMap E M (P x q) = P (algebraMap E M x) q := fun q ↦
    (aeval_algebraMap_apply M x (toPoly q)).symm
  have hy' : g 2 ^ n = (polyME N).ev g := by
    rw [polyME_ev, g0, g2, mul_pow, huMn, ← hPmap, ← hy, map_mul, map_pow, map_add, map_mul,
      map_ratCast, map_ratCast]
  -- generation
  have hgen' : ∀ z : M, z ∈ (constants M)⟮g 1⟯⟮g 2⟯ := by
    obtain ⟨Ts, hTs⟩ : ∃ Ts : Subfield M, Ts = ((constants M)⟮g 1⟯⟮g 2⟯).toSubfield := ⟨_, rfl⟩
    have h1T : g 1 ∈ Ts := by
      rw [hTs]
      exact ((constants M)⟮g 1⟯⟮g 2⟯).algebraMap_mem ⟨g 1, mem_adjoin_simple_self _ (g 1)⟩
    have h2T : g 2 ∈ Ts := by
      rw [hTs]
      exact mem_adjoin_simple_self _ (g 2)
    have hcT : ∀ c : M, c′ = 0 → c ∈ Ts := fun c hc ↦ by
      rw [hTs]
      exact ((constants M)⟮g 1⟯⟮g 2⟯).algebraMap_mem (algebraMap (constants M) _ ⟨c, hc⟩)
    have hαT : ((α : M)) ∈ Ts := by
      have : ((α : M)) = algebraMap E M (α : E) := by simp
      exact hcT _ (by rw [this, deriv_algebraMap, hα', map_zero])
    have hβT : ((β : M)) ∈ Ts := by
      have : ((β : M)) = algebraMap E M (β : E) := by simp
      exact hcT _ (by rw [this, deriv_algebraMap, hβ', map_zero])
    have hαM : (α : M) ≠ 0 := Rat.cast_ne_zero.mpr hα
    have hxT : algebraMap E M x ∈ Ts := by
      have hxe : algebraMap E M x = (g 1 ^ n - (β : M)) / (α : M) := by
        rw [hu'', g0, add_sub_cancel_right, mul_div_cancel_left₀ _ hαM]
      rw [hxe]
      exact div_mem (sub_mem (pow_mem h1T n) hβT) hαT
    have hyT : algebraMap E M y ∈ Ts := by
      have hye : algebraMap E M y = g 2 * (g 1)⁻¹ := by
        rw [g2, g1, mul_assoc, mul_inv_cancel₀ huM0, mul_one]
      rw [hye]
      exact mul_mem h2T (inv_mem h1T)
    -- the image of `E`
    have hET : ∀ z : E, algebraMap E M z ∈ Ts := by
      intro z
      have hz := hgen z
      have hle : Subfield.closure (Set.range (algebraMap Kc E) ∪ {x, y}) ≤
          Ts.comap (algebraMap E M) := by
        rw [Subfield.closure_le]
        rintro w (⟨k, rfl⟩ | hw | hw)
        · exact hcT _ (by rw [deriv_algebraMap, deriv_algebraMap, hC, map_zero, map_zero])
        · rw [hw]; exact hxT
        · rw [Set.mem_singleton_iff.mp hw]; exact hyT
      exact hle hz
    -- every element of `M = E(u)`
    rintro ⟨zv, hzv⟩
    have hzM : zv ∈
        Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {u}) := by
      have h2 : zv ∈ adjoin E ({u} : Set (AlgebraicClosure E)) := by rw [← hMdef]; exact hzv
      exact h2
    have hle : Subfield.closure (Set.range (algebraMap E (AlgebraicClosure E)) ∪ {u}) ≤
        Ts.map (algebraMap M (AlgebraicClosure E)) := by
      rw [Subfield.closure_le]
      rintro w (⟨k, rfl⟩ | hw)
      · exact ⟨algebraMap E M k, hET k, rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨g 1, h1T, by rw [g1, huMdef]; rfl⟩
    obtain ⟨z', hz'T, hz'⟩ := hle hzM
    have hzz : z' = ⟨zv, hzv⟩ := Subtype.ext hz'
    rw [hzz, hTs] at hz'T
    exact hz'T
  have key := linRad_specG R hR n n α β (polyME N) t ans h hC' hconst' g hx' hu'' hy' hgen'
  have hv : t.ev g = algebraMap E M f :=
    hval (algebraMap E M) g g0 (by rw [g2, g1, mul_assoc, mul_inv_cancel₀ huM0, mul_one])
  rw [hv] at key
  exact key.trans
    (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional f)

end Curves.MT.Front
