import Mathlib.LinearAlgebra.Lagrange
import RischTragerBronstein.Elementary.CommonExt
import RischTragerBronstein.Elementary.LiouvilleForm
import RischTragerBronstein.Elementary.Algebraic
import RischTragerBronstein.Mixed.KYBack

/-!
# Sums over the roots of a polynomial

`partial_fractions`: for `s` split with simple roots and `deg r < deg s`,
`r(z)/s(z) = ∑_{s(a)=0} r(a) / (s′(a) (z − a))`.

`hasElementaryIntegral_rootSum`: in a differential field `L` of characteristic zero, for
`r, s ∈ ℚ[X]`, `s` squarefree, `deg r < deg s`, and `w ∈ L` with `s(w) ≠ 0`,
`w′ · r(w)/s(w)` has an elementary integral: it is the derivative of
`∑_{s(a)=0} r(a)/s′(a) · log(w − a)` over the splitting field of `s`, a finite extension of `L`
in which the roots are constants.
-/

open Polynomial

namespace Differential

/-- **Partial fractions** for a split denominator with simple roots. -/
theorem partial_fractions {K : Type*} [Field K] [DecidableEq K] (r s : K[X]) (hs : s.Splits)
    (hsep : s.Separable) (hdeg : r.degree < s.degree) (z : K) (hz : s.eval z ≠ 0) :
    r.eval z / s.eval z =
      ∑ a ∈ s.roots.toFinset, r.eval a / (s.derivative.eval a * (z - a)) := by
  set S := s.roots.toFinset with hS
  have hnd : s.roots.Nodup := nodup_roots hsep
  have hs0 : s ≠ 0 := hsep.ne_zero
  have hlc : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hs0
  have hnodal : s = C s.leadingCoeff * Lagrange.nodal S id := by
    conv_lhs => rw [hs.eq_prod_roots]
    congr 1
    simp only [Lagrange.nodal, hS, Finset.prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnd, id]
  have hcard : S.card = s.natDegree := by
    rw [hs.natDegree_eq_card_roots, hS, Multiset.toFinset_card_of_nodup hnd]
  have hrdeg : r.degree < S.card := by
    rw [hcard, ← degree_eq_natDegree hs0]; exact hdeg
  have hr := Lagrange.eq_interpolate (v := id) (s := S) (Set.injOn_id _) hrdeg
  have hzS : ∀ a ∈ S, z ≠ id a := by
    intro a ha h
    rw [hS, Multiset.mem_toFinset, mem_roots hs0] at ha
    exact hz (by rw [h]; exact ha)
  have hev := Lagrange.eval_interpolate_not_at_node (r := fun i ↦ r.eval (id i)) hzS
  rw [← hr] at hev
  have hsz : s.eval z = s.leadingCoeff * (Lagrange.nodal S id).eval z := by
    conv_lhs => rw [hnodal]
    rw [eval_mul, eval_C]
  have hn0 : (Lagrange.nodal S id).eval z ≠ 0 := fun h ↦ hz (by rw [hsz, h, mul_zero])
  have hsd : ∀ a ∈ S, s.derivative.eval a = s.leadingCoeff * (Lagrange.nodalWeight S id a)⁻¹ := by
    intro a ha
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal ha, inv_inv]
    conv_lhs => rw [hnodal]
    rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    rfl
  rw [hev, hsz, mul_comm s.leadingCoeff, mul_div_mul_left _ _ hn0, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hw0 : Lagrange.nodalWeight S id a ≠ 0 := Lagrange.nodalWeight_ne_zero (Set.injOn_id _) ha
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (hzS a ha)
  rw [hsd a ha]
  simp only [id]
  field_simp

universe u

variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **A sum of logarithms over the roots of `s`**: `w′ · r(w)/s(w)` has an elementary integral. -/
theorem hasElementaryIntegral_rootSum (r s : ℚ[X]) (hsq : Squarefree s)
    (hdeg : r.degree < s.degree) (w : L) (hw : aeval w s ≠ 0) :
    HasElementaryIntegral (w′ * (aeval w r / aeval w s)) := by
  classical
  set sL : L[X] := s.map (algebraMap ℚ L) with hsL
  letI : Differential sL.SplittingField := differentialFiniteDimensional L sL.SplittingField
  haveI hDA : DifferentialAlgebra L sL.SplittingField := differentialAlgebraFiniteDimensional
  haveI hCZ : CharZero sL.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap L sL.SplittingField).injective
  set sK : sL.SplittingField[X] := s.map (algebraMap ℚ sL.SplittingField) with hsK
  set rK : sL.SplittingField[X] := r.map (algebraMap ℚ sL.SplittingField) with hrK
  have hmap : sL.map (algebraMap L sL.SplittingField) = sK := by
    change (s.map (algebraMap ℚ L)).map (algebraMap L sL.SplittingField) =
      s.map (algebraMap ℚ sL.SplittingField)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsp : sK.Splits := hmap ▸ SplittingField.splits sL
  have hsep : sK.Separable := (PerfectField.separable_iff_squarefree.mpr hsq).map
  have hs0 : s ≠ 0 := hsq.ne_zero
  have hdegK : rK.degree < sK.degree := by rw [hrK, hsK, degree_map, degree_map]; exact hdeg
  set z : sL.SplittingField := algebraMap L sL.SplittingField w with hz
  have hsz : sK.eval z = algebraMap L sL.SplittingField (aeval w s) := by
    rw [hsK, eval_map_algebraMap, hz, aeval_algebraMap_apply]
  have hrz : rK.eval z = algebraMap L sL.SplittingField (aeval w r) := by
    rw [hrK, eval_map_algebraMap, hz, aeval_algebraMap_apply]
  have hz0 : sK.eval z ≠ 0 := by rw [hsz]; exact (_root_.map_ne_zero _).mpr hw
  have hpf := partial_fractions rK sK hsp hsep hdegK z hz0
  -- the roots are constants
  have hroot : ∀ a ∈ sK.roots.toFinset, sK.eval a = 0 := fun a ha ↦ by
    rw [Multiset.mem_toFinset, mem_roots (hsep.ne_zero)] at ha; exact ha
  have hconst : ∀ a ∈ sK.roots.toFinset, a′ = 0 := fun a ha ↦
    deriv_eq_zero_of_isAlgebraic a ⟨s, hs0, by rw [← eval_map_algebraMap]; exact hroot a ha⟩
  have hQ : ∀ q : ℚ, algebraMap ℚ sL.SplittingField q ∈ constants sL.SplittingField := fun q ↦ by
    rw [mem_constants, eq_ratCast]; exact Tower.NestP.deriv_ratCastK (K := sL.SplittingField) q
  have hpoly : ∀ (q : ℚ[X]) (a : sL.SplittingField), a′ = 0 →
      ((q.map (algebraMap ℚ sL.SplittingField)).eval a)′ = 0 := fun q a ha ↦ by
    rw [eval_map_algebraMap]
    exact aeval_mem_constants hQ q (mem_constants.mpr ha)
  have hform := hasElementaryIntegral_of_liouville_form (0 : sL.SplittingField)
    (sK.roots.toFinset.toList.map fun a ↦ (rK.eval a / sK.derivative.eval a, z - a)) (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      have ha' := Finset.mem_toList.mp ha
      refine ⟨?_, ?_⟩
      · have h1 : (rK.eval a)′ = 0 := hpoly r a (hconst a ha')
        have h2 : (sK.derivative.eval a)′ = 0 := by
          rw [hsK, derivative_map]; exact hpoly (derivative s) a (hconst a ha')
        exact (constants sL.SplittingField).div_mem h1 h2
      · intro h0
        apply hz0
        rw [sub_eq_zero.mp h0]
        exact hroot a ha')
  have hval : ((0 : sL.SplittingField))′ + ((sK.roots.toFinset.toList.map fun a ↦
      (rK.eval a / sK.derivative.eval a, z - a)).map fun p ↦ p.1 * logDeriv p.2).sum =
      algebraMap L sL.SplittingField (w′ * (aeval w r / aeval w s)) := by
    rw [map_zero, zero_add, List.map_map, Finset.sum_map_toList, map_mul, map_div₀, ← hrz, ← hsz,
      hpf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Function.comp, logDeriv, map_sub, hconst a ha, sub_zero]
    rw [hz, deriv_algebraMap]
    have hza : algebraMap L sL.SplittingField w - a ≠ 0 := fun h0 ↦ hz0 (by
      rw [hz, sub_eq_zero.mp h0]; exact hroot a ha)
    by_cases hd : sK.derivative.eval a = 0
    · simp [hd]
    · field_simp
  rw [hval] at hform
  exact (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional _).mp hform

end Differential
