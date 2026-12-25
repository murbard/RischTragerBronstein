import RischTragerBronstein.Mixed.TrigTopDecide231
import RischTragerBronstein.Mixed.MultiExp240
import RischTragerBronstein.Mixed.NormOps240
import RischTragerBronstein.Liouville.Strong

/-!
# `∑ c_m e^{i (m₁ u₁ + … + m_r u_r)}` over a tower: several trigonometric arguments (a240)

A realization `T` of height `k + 1` given over `ℚ`; a constant `κ`, `κ² = −1`; arguments
`u₁, …, u_r`, polynomials in the last generator `tₖ` (`bns`), and `τ_s` with
`τ_s′ = κ u_s′ τ_s`, `L = F (k+1)(τ₁, …, τ_r)` — `τ_s = e^{i u_s}`. The integrand
`c₀ + ∑ c_m τ^m` (`m ≠ 0` distinct integer vectors, `c_m = A_m / D_m` polynomials in `tₖ`
with pair coefficients, `c₀` a code of level `k + 1`): products of sines and cosines of
**different** arguments.

`trigMultiD` answers when
* the derivatives `u₁′, …, u_r′` and the derivatives of the generators have no rational
  relation involving a `u_s′` (`indepM`: one certificate for all the monomials — the `τ^m`,
  `m ≠ 0`, are then independent exponentials over the tower in every extension), and
* for every monomial of the integrand `(∑ m_s u_s)′` has positive degree in `tₖ` (`degOK`),
and then: **the integrand has an elementary integral iff every
`y′ + κ (∑ m_s u_s)′ y = c_m` is solvable in `F (k+1)` (`rdeTopB`: the solver of a231, or the same
with reduced coefficients, `Mixed/NormOps240.lean`) and `c₀` has an elementary integral (`elM`)** —
`trigMulti_sound`; both answers are proved.

Necessity is `RTB240.liouP` (the Liouville form in `F₁(τ₁, …, τ_r)`, `F₁` the tower over the
constants of the elementary extension) and `rdeTopB_iff'` in both realizations; sufficiency is
the antiderivative `∑ y_m τ^m` of the terms `m ≠ 0`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m)

/-- The polynomial `∑ m_s u_s` in `tₖ`. -/
def combP (k : ℕ) : List (GPoly (LC k)) → List ℤ → GPoly (LC k)
  | [], _ => []
  | _ :: _, [] => []
  | bn :: l, j :: m =>
    GPoly.add (MO Fc ks k) (GPoly.smul (MO Fc ks k) (mcst Fc ks k (j : ℚ)) bn) (combP k l m)

/-- A term `(A / D) τ^m`. -/
abbrev MTerm (k : ℕ) : Type := List ℤ × GPoly (LC k × LC k) × GPoly (LC k × LC k)

/-- The exponent vectors are distinct, of the right length and not zero; for each of them the
derivative of `∑ m_s u_s` has positive degree in `tₖ`; the denominators are not zero. -/
def mtermsOK (k : ℕ) (bns : List (GPoly (LC k))) (terms : List (MTerm k)) : Bool :=
  terms.all (fun p ↦ decide (p.1.length = bns.length) && p.1.any (fun j ↦ decide (j ≠ 0)) &&
      degOK Fc ks k (combP Fc ks k bns p.1) && !GPoly.isZero (MO Fc ks k).cplx p.2.2) &&
    decide (terms.map Prod.fst).Nodup

/-- The codes of the derivatives of the arguments. -/
def dCodes (k : ℕ) (bns : List (GPoly (LC k))) : List (LC (k + 1)) :=
  bns.map fun bn ↦ (MO Fc ks (k + 1)).deriv (bCode Fc ks k bn)

/-- **The certificate of the levels `τ_s`**: no rational relation among `u₁′, …, u_r′` and the
derivatives of the generators involves a `u_s′`. -/
def indepM (k : ℕ) (bns : List (GPoly (LC k))) : Bool :=
  (mrel Fc ks (k + 1) (dCodes Fc ks k bns ++ gensDC Fc ks (k + 1))).all
    fun u ↦ (List.range bns.length).all fun j ↦ u.getD j 0 == 0

/-- **The decision** of `c₀ + ∑ (A_m / D_m) τ^m`, `τ_s = e^{i u_s}`. -/
def trigMultiD (k : ℕ) (bns : List (GPoly (LC k))) (c0 : LC (k + 1)) (terms : List (MTerm k))
    (fast : Bool) (N : ℕ) : Option Bool :=
  if indepM Fc ks k bns && mtermsOK Fc ks k bns terms && curveShape Fc &&
      certC Fc ks lv (k + 1) then
    if terms.all (fun p ↦ (rdeTopB Fc ks fast k (combP Fc ks k bns p.1) 1 p.2.1 p.2.2).isSome) then
      elM Fc ks lv (k + 1) c0 N
    else some false
  else none

end Defs

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}

/-- The value at a key of a list with distinct keys. -/
lemma sum_ite_key {α M : Type*} [DecidableEq α] [AddCommMonoid M] (key : α → List ℤ)
    (f : α → M) : ∀ (l : List α), (l.map key).Nodup → ∀ p₀ ∈ l,
    (l.map fun p ↦ if key p = key p₀ then f p else 0).sum = f p₀
  | [], _, _, h => absurd h List.not_mem_nil
  | q :: l, hnd, p₀, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    have hzero : ∀ (l' : List α) (k₀ : List ℤ), k₀ ∉ l'.map key →
        (l'.map fun p ↦ if key p = k₀ then f p else 0).sum = 0 := by
      intro l' k₀
      induction l' with
      | nil => intro _; rfl
      | cons r l' ih =>
        intro hk
        rw [List.map_cons, List.mem_cons, not_or] at hk
        rw [List.map_cons, List.sum_cons, if_neg (fun h ↦ hk.1 h.symm), zero_add, ih hk.2]
    rcases List.mem_cons.mp hmem with rfl | hm
    · rw [if_pos rfl, hzero l (key p₀) hnd.1, add_zero]
    · rw [if_neg (fun hk ↦ hnd.1 (by rw [hk]; exact List.mem_map_of_mem hm)), zero_add]
      exact sum_ite_key key f l hnd.2 p₀ hm

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The pairs `(τ_s, κ u_s′)`. -/
noncomputable def pairs (κ : Cc) (k : ℕ) : List L → List (GPoly (LC k)) → List (L × L)
  | [], _ => []
  | _ :: _, [] => []
  | τ :: l, bn :: bl =>
    (τ, algebraMap Cc L κ * (T.ev (k + 1) (bCode Fc ks k bn))′) :: pairs κ k l bl

lemma length_pairs (κ : Cc) (k : ℕ) : ∀ (τs : List L) (bns : List (GPoly (LC k))),
    τs.length = bns.length → (T.pairs κ k τs bns).length = bns.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | τ :: l, bn :: bl, h => by
    rw [pairs, List.length_cons, List.length_cons, length_pairs κ k l bl (by simpa using h)]

lemma evP_nil (k : ℕ) : T.evP k [] = 0 := by simp [evP, evPL]

lemma evP_combP_cons (k : ℕ) (h : T.Tr k) (bn : GPoly (LC k)) (l : List (GPoly (LC k)))
    (j : ℤ) (m : List ℤ) :
    T.evP k (combP Fc ks k (bn :: l) (j :: m)) =
      (j : L) * T.evP k bn + T.evP k (combP Fc ks k l m) := by
  rw [combP, ← T.aeval_toPoly (T.MP k h) (T.sem_MP k h), GPoly.toPoly_add, GPoly.toPoly_smul,
    map_add, map_mul, aeval_C, T.aeval_toPoly (T.MP k h) (T.sem_MP k h),
    T.aeval_toPoly (T.MP k h) (T.sem_MP k h), T.sem_mcst, map_ratCast, Rat.cast_intCast]

/-- `∑ m_s η_s = κ (∑ m_s u_s)′`. -/
lemma om_pairs (κ : Cc) (k : ℕ) (h : T.Tr k) : ∀ (τs : List L) (bns : List (GPoly (LC k))),
    τs.length = bns.length → ∀ m : List ℤ,
    RTB240.om (T.pairs κ k τs bns) m =
      algebraMap Cc L κ * (T.ev (k + 1) (bCode Fc ks k (combP Fc ks k bns m)))′
  | [], [], _, m => by
    rw [pairs, RTB240.om, combP, T.ev_bCode k h, T.evP_nil, map_zero, mul_zero]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | τ :: l, bn :: bl, _, [] => by
    rw [pairs, RTB240.om, combP, T.ev_bCode k h, T.evP_nil, map_zero, mul_zero]
  | τ :: l, bn :: bl, hl, j :: m => by
    rw [pairs, RTB240.om, om_pairs κ k h l bl (by simpa using hl) m, T.ev_bCode k h,
      T.ev_bCode k h, T.ev_bCode k h, T.evP_combP_cons k h, map_add, Derivation.leibniz,
      Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul]
    ring

/-- The pairs are exponentials over `F (k+1)`. -/
lemma good_pairs (κ : Cc) (k : ℕ) : ∀ (τs : List L) (bns : List (GPoly (LC k))),
    (∀ p ∈ List.zip τs bns, p.1 ≠ 0 ∧
      p.1′ = algebraMap Cc L κ * (T.ev (k + 1) (bCode Fc ks k p.2))′ * p.1) →
    RTB240.Good (T.F (k + 1)) (T.pairs κ k τs bns)
  | [], _, _ => fun p hp ↦ by
    rw [pairs] at hp
    exact absurd hp List.not_mem_nil
  | _ :: _, [], _ => fun p hp ↦ by
    rw [pairs] at hp
    exact absurd hp List.not_mem_nil
  | τ :: l, bn :: bl, h => fun p hp ↦ by
    rw [pairs] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨h0, h1⟩ := h (τ, bn) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      have hK : (algebraMap Cc L κ)′ = 0 := by rw [deriv_algebraMap, T.hC, map_zero]
      refine ⟨h0, h1, mul_mem (T.const_mem (k + 1) κ)
        (T.derivClosed (k + 1) _ (T.ev_mem (k + 1) _)),
        algebraMap Cc L κ * T.ev (k + 1) (bCode Fc ks k bn),
        mul_mem (T.const_mem (k + 1) κ) (T.ev_mem (k + 1) _), ?_⟩
      rw [Derivation.leibniz, hK, smul_zero, add_zero, smul_eq_mul]
    · exact good_pairs κ k l bl (fun q hq ↦ h q (by
        rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hq)) p hp'

/-! ### The certificate: one for all the monomials -/

lemma sem_bCode_combP_nil (k : ℕ) (h : T.Tr (k + 1)) :
    (T.MP (k + 1) h).sem (bCode Fc ks k ([] : GPoly (LC k))) = 0 := by
  apply Subtype.ext
  rw [T.sem_MP, T.ev_bCode k h.of_succ, T.evP_nil]
  rfl

lemma sem_bCode_combP_cons (k : ℕ) (h : T.Tr (k + 1)) (bn : GPoly (LC k))
    (l : List (GPoly (LC k))) (j : ℤ) (m : List ℤ) :
    (T.MP (k + 1) h).sem (bCode Fc ks k (combP Fc ks k (bn :: l) (j :: m))) =
      (j : T.F (k + 1)) * (T.MP (k + 1) h).sem (bCode Fc ks k bn) +
        (T.MP (k + 1) h).sem (bCode Fc ks k (combP Fc ks k l m)) := by
  apply Subtype.ext
  rw [T.sem_MP, T.ev_bCode k h.of_succ, T.evP_combP_cons k h.of_succ]
  push_cast
  rw [T.sem_MP, T.ev_bCode k h.of_succ, T.sem_MP, T.ev_bCode k h.of_succ]

/-- The head of the relation on the long list. -/
lemma head_sum (k : ℕ) (h : T.Tr (k + 1)) (w₀ : ℚ) : ∀ (bns : List (GPoly (LC k)))
    (m : List ℤ), m.length = bns.length →
    (List.zipWith (fun c v ↦ algebraMap Cc (T.F (k + 1)) c * (T.MP (k + 1) h).sem v)
      (m.map fun (j : ℤ) ↦ algebraMap ℚ Cc (w₀ * (j : ℚ))) (dCodes Fc ks k bns)).sum =
      algebraMap Cc (T.F (k + 1)) (algebraMap ℚ Cc w₀) *
        ((T.MP (k + 1) h).sem (bCode Fc ks k (combP Fc ks k bns m)))′
  | [], [], _ => by
    rw [combP, T.sem_bCode_combP_nil k h]
    simp [dCodes]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | bn :: bl, j :: m, hl => by
    have ih := head_sum k h w₀ bl m (by simpa using hl)
    rw [dCodes] at ih ⊢
    rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih,
      T.sem_bCode_combP_cons k h, (T.MP (k + 1) h).sem_deriv, map_add, Derivation.leibniz,
      Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul, map_mul, map_mul,
      map_intCast, map_intCast]
    ring

set_option maxHeartbeats 1600000 in
/-- **The certificate holds for every monomial**: `indepM` gives the certificate of
`hom_const` for the code of `∑ m_s u_s`, `m ≠ 0`. -/
theorem indep_comb (k : ℕ) (h : T.Tr (k + 1)) (bns : List (GPoly (LC k)))
    (hind : indepM Fc ks k bns = true) (m : List ℤ) (hml : m.length = bns.length)
    (hm : ∃ j ∈ m, j ≠ 0) :
    ∀ u ∈ mrel Fc ks (k + 1) ((MO Fc ks (k + 1)).deriv
      (bCode Fc ks k (combP Fc ks k bns m)) :: gensDC Fc ks (k + 1)), u.getD 0 0 = 0 := by
  intro w hw
  set gens := gensDC Fc ks (k + 1) with hgens
  set a := bCode Fc ks k (combP Fc ks k bns m) with ha
  have hs := T.mrel_sound (k + 1) h ((MO Fc ks (k + 1)).deriv a :: gens) w hw
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.zipWith_cons_cons,
    List.sum_cons, List.map_map] at hs
  set tailc : List Cc := (List.range gens.length).map
    ((fun j ↦ algebraMap ℚ Cc (w.getD j 0)) ∘ Nat.succ) with htailc
  set f := fun (c : Cc) (v : LC (k + 1)) ↦
    algebraMap Cc (T.F (k + 1)) c * (T.MP (k + 1) h).sem v with hf
  -- the relation on the long list
  set cs : List Cc := (m.map fun (j : ℤ) ↦ algebraMap ℚ Cc (w.getD 0 0 * (j : ℚ))) ++ tailc with hcs
  have hlen1 : (m.map fun (j : ℤ) ↦ algebraMap ℚ Cc (w.getD 0 0 * (j : ℚ))).length =
      (dCodes Fc ks k bns).length := by
    rw [List.length_map, dCodes, List.length_map, hml]
  have hl : cs.length = (dCodes Fc ks k bns ++ gens).length := by
    rw [hcs, List.length_append, List.length_append, hlen1, htailc, List.length_map,
      List.length_range]
  have h0 : (List.zipWith f cs (dCodes Fc ks k bns ++ gens)).sum = 0 := by
    rw [hcs, List.zipWith_append hlen1, List.sum_append, hf, T.head_sum k h (w.getD 0 0) bns m hml,
      ← (T.MP (k + 1) h).sem_deriv]
    exact hs
  obtain ⟨β, hβ⟩ := T.mrel_complete (k + 1) h (dCodes Fc ks k bns ++ gens) cs hl h0
  obtain ⟨j, hj, hj0⟩ := hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have hib : i < bns.length := by omega
  have h1 := hβ i
  have hci : cs.getD i 0 = algebraMap ℚ Cc (w.getD 0 0 * (m[i] : ℚ)) := by
    rw [hcs, List.getD_eq_getElem _ _ (by
      rw [List.length_append, List.length_map]; omega),
      List.getElem_append_left (by rw [List.length_map]; exact hi), List.getElem_map]
  rw [hci, Finset.sum_eq_zero (fun n hn ↦ ?_)] at h1
  · have h2 : w.getD 0 0 * (m[i] : ℚ) = 0 := (map_eq_zero _).mp h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (by exact_mod_cast h3) hj0
  · have hmem : (mrel Fc ks (k + 1) (dCodes Fc ks k bns ++ gens)).getD n [] ∈
        mrel Fc ks (k + 1) (dCodes Fc ks k bns ++ gens) :=
      getD_memC _ _ (Finset.mem_range.mp hn)
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp hind _ hmem) i
      (List.mem_range.mpr hib)
    rw [beq_iff_eq] at h4
    rw [h4, map_zero, mul_zero]

/-- **The monomials are independent exponentials over the tower.** -/
theorem indep_pairs (k : ℕ) (hM : T.MixHyp (k + 1)) (κ : Cc) (hκ : κ ^ 2 = -1)
    (bns : List (GPoly (LC k))) (hind : indepM Fc ks k bns = true) (τs : List L)
    (hlen : τs.length = bns.length) :
    RTB240.Indep (T.F (k + 1)) (T.pairs κ k τs bns) := by
  intro m hml hm z hz hzz
  by_contra hz0
  rw [T.length_pairs κ k τs bns hlen] at hml
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    rw [h0] at hκ
    norm_num at hκ
  refine T.hom_const (k + 1) hM (T.indep_comb k hM.tr bns hind m hml hm) (-κ)
    (neg_ne_zero.mpr hκ0) z hz hz0 ?_
  rw [hzz, T.om_pairs κ k hM.tr.of_succ τs bns hlen m, map_neg]
  ring

/-! ### Transport to an extension -/

lemma map_mon {E : Type*} [Field E] (ψ : L →+* E) : ∀ (l : List (L × L)) (m : List ℤ),
    ψ (RTB240.mon l m) = RTB240.mon (l.map fun p ↦ (ψ p.1, ψ p.2)) m
  | [], _ => by simp [RTB240.mon]
  | _ :: _, [] => by simp [RTB240.mon]
  | p :: l, j :: m => by
    rw [List.map_cons, RTB240.mon, RTB240.mon, map_mul, map_zpow₀, map_mon ψ l m]

end MTower

end Curves.MT
