import RischTragerBronstein.Mixed.NKNormalPre253
import RischTragerBronstein.Mixed.NKDecidesTR
import RischTragerBronstein.Mixed.NKExpDecide

/-!
# (a253) The candidates of `preTRE` are complete on smooth constant curves of the shape

`preTRE_complete_nk`: in the setting of the decision theorems for constant curves over an
exponential (`nk_decidesTREP`, `nk_decidesTREPQ`: the code `Pp` of the curve with
`nkShape`, `nkShape0`, the coefficients `aᵢ = F₀.coeff i` at `t`, `F₀ ∈ ℚ[t][Y]` monic), and
when moreover **the affine curve has no singular point with `t ≠ 0`**, in the form

  `U F₀ + V ∂F₀/∂Y = tᵏ S₁`,  `S₁ ∈ ℚ[t]` squarefree, `S₁(0) ≠ 0`, for some `U, V ∈ ℚ[t][Y]`,

the exact test `exactTRE` answers on a candidate of `preTRE Fc ks m Pp` (the first one), for
every integrand `f`. Hence `searchTREP` (a230) **answers at every bound**, by its candidates
(`searchTREP_normal`): on this class the bound of the decision theorem is the bound of `elM`
alone.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Polynomial IntermediateField Differential

namespace RTB.Lat253

lemma natTrailingDegree_map_inj {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S)
    (hg : Function.Injective g) (p : R[X]) :
    (p.map g).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · rw [hp, Polynomial.map_zero, natTrailingDegree_zero, natTrailingDegree_zero]
  have hp' : p.map g ≠ 0 := (Polynomial.map_ne_zero_iff hg).mpr hp
  apply le_antisymm
  · refine natTrailingDegree_le_of_ne_zero ?_
    rw [coeff_map]
    exact fun h ↦ (trailingCoeff_nonzero_iff_nonzero.mpr hp) (hg (h.trans (map_zero g).symm))
  · refine le_natTrailingDegree hp' fun k hk ↦ ?_
    rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hk, map_zero]

end RTB.Lat253

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX RTB.Lat253

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **Some candidate of `preTRE` is accepted by `exactTRE`**, on the code of a constant curve of
the shape `nkShape`, `nkShape0` without singular point at `t ≠ 0` (see the header). -/
theorem preTRE_complete_nk (m : ℕ) (h1 : T.Tr (m + 1)) (hm : m < T.n) {a : LC m}
    (hk : ks m = .exp a) (htr : Transcendental (T.F m) (T.ts m))
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (hb0 : (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) ≠ 0)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true)
    (hsh0 : nkShape0 Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (F0 : ℚ[X][X]) (hF0 : F0.Monic) (hlen : Pp.length = F0.natDegree)
    (hcoef : ∀ i < Pp.length, T.evP m (Pp.getD i []) = aeval (T.ts m) (F0.coeff i))
    (U V : ℚ[X][X]) (k : ℕ) (S1 : ℚ[X]) (hS1 : S1.coeff 0 ≠ 0) (hS1sq : Squarefree S1)
    (hUV : U * F0 + V * derivative F0 = C (X ^ k * S1))
    (f : List (LC (m + 1))) :
    ∃ c ∈ preTRE Fc ks m Pp,
      (exactTRE Fc ks m a rdeD c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 (nkPC Fc ks m Pp)
        c.1 c.2.1 f).isSome := by
  classical
  have h0 : T.Tr m := h1.of_succ
  have hinj := (algebraMap ℚ (T.F m)).injective
  have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m h0) q) := fun q ↦
    (T.aeval_toPoly (T.MP m h0) (T.sem_MP m h0) q).symm
  have hpoly : ∀ i < Pp.length, GPoly.toPoly (T.MP m h0) (Pp.getD i []) =
      (F0.coeff i).map (algebraMap ℚ (T.F m)) := fun i hi ↦ by
    apply transcendental_iff_injective.mp htr
    rw [← haev, hcoef i hi, aeval_map_algebraMap]
  obtain ⟨hn0, hc0ne, hdeg0, hwI, -⟩ := T.nkShape_spec m h0 Pp hsh
  obtain ⟨htr0, hwO, -⟩ := T.nkShape0_spec m h0 Pp hsh0
  rw [polyF_coeff _ _ _ hn0, hpoly 0 hn0] at hc0ne hdeg0 htr0
  rw [natDegree_map_eq_of_injective hinj] at hdeg0
  rw [natTrailingDegree_map_inj _ hinj] at htr0
  have ha0 : F0.coeff 0 ≠ 0 := fun h ↦ hc0ne (by rw [h, Polynomial.map_zero])
  have hPlen : (nkPC Fc ks m Pp).length = F0.natDegree + 1 := by
    have := length_nkPC (Fc := Fc) (ks := ks) m Pp; omega
  have hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  have hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range F0.natDegree, (a j : L) * θ ^ j = 0 →
      ∀ j < F0.natDegree, a j = 0 := by
    rw [← hlen]; exact T.nkCurve_ind m h1 Pp hsh θ hθ
  refine T.preTRE_complete m h1 hm hk htr rdeD hb0 F0 hF0 (by omega) (nkPC Fc ks m Pp) hPlen
    (T.nkPC_sem_const m h1 Pp F0 hF0 hlen hcoef) θ hP hind ha0 ?_ ?_ U V k S1 hS1 hS1sq hUV Pp
    hlen htr0.symm hdeg0.symm f
  · intro i hi hin
    rcases hwO i hi (by omega) with h | h
    · left
      rw [polyF_coeff _ _ _ (by omega), hpoly i (by omega)] at h
      exact (Polynomial.map_eq_zero_iff hinj).mp h
    · right
      rw [polyF_coeff _ _ _ (by omega), hpoly i (by omega), natTrailingDegree_map_inj _ hinj,
        hlen] at h
      rw [htr0]; exact h
  · intro i hi hin
    rcases hwI i hi (by omega) with h | h
    · left
      rw [polyF_coeff _ _ _ (by omega), hpoly i (by omega)] at h
      exact (Polynomial.map_eq_zero_iff hinj).mp h
    · right
      rw [polyF_coeff _ _ _ (by omega), hpoly i (by omega), natDegree_map_eq_of_injective hinj,
        hlen] at h
      rw [hdeg0]; exact h

/-- **`searchTREP` on the candidates `preTRE` answers at every bound** on the class of
`preTRE_complete_nk`. -/
theorem searchTREP_normal (m : ℕ) (h1 : T.Tr (m + 1)) (hm : m < T.n) {a : LC m}
    (hk : ks m = .exp a) (htr : Transcendental (T.F m) (T.ts m))
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (hb0 : (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) ≠ 0)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true)
    (hsh0 : nkShape0 Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (F0 : ℚ[X][X]) (hF0 : F0.Monic) (hlen : Pp.length = F0.natDegree)
    (hcoef : ∀ i < Pp.length, T.evP m (Pp.getD i []) = aeval (T.ts m) (F0.coeff i))
    (U V : ℚ[X][X]) (k : ℕ) (S1 : ℚ[X]) (hS1 : S1.coeff 0 ≠ 0) (hS1sq : Squarefree S1)
    (hUV : U * F0 + V * derivative F0 = C (X ^ k * S1))
    (f : List (LC (m + 1))) (B : ℕ) :
    (searchTREP Fc ks m a rdeD (nkPC Fc ks m Pp) f (preTRE Fc ks m Pp) B).isSome := by
  obtain ⟨c, hc, hex⟩ := T.preTRE_complete_nk m h1 hm hk htr rdeD hb0 Pp hsh hsh0 θ hθ F0 hF0 hlen
    hcoef U V k S1 hS1 hS1sq hUV f
  unfold searchTREP
  have : (List.findSome? (fun c ↦ exactTRE Fc ks m a rdeD c.2.2.1 c.2.2.2.1 c.2.2.2.2.1
      c.2.2.2.2.2 (nkPC Fc ks m Pp) c.1 c.2.1 f) (preTRE Fc ks m Pp)).isSome := by
    rw [List.findSome?_isSome_iff]
    exact ⟨c, hc, hex⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
  rw [hb]
  rfl

end MTower

end Curves.MT
