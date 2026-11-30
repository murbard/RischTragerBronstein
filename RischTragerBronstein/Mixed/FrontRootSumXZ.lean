import RischTragerBronstein.Mixed.FrontRootSumXR

/-!
# `frontRootSumXR` with the zero components answered at once

`frontRootSumXZ`: `frontRootSumXR` (the components with poles below an exponential decided by
`kyDecideR`, with the Mordell–Weil relation branch), except that a component `eⱼ` that is the
expression `0` is answered `elementary` at once instead of by `krDecide`, whose torsion test on
the zero integrand can take minutes (`(eˣ + 1)(5eˣ − 1)∛(5e²ˣ + 2eˣ + 1)/(2(eˣ − 1)(5e²ˣ + 2eˣ + 1))`:
its components are `0, e₁, 0`). `frontRootSumXZ_sound`: every answer is correct (the proof of
`frontRootSumXR_sound`, the zero components by `hasElementaryIntegral_of_deriv 0`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`, `θⁿ = a`, with poles, with the relation branch, the
zero components answered at once.** -/
def frontRootSumXZ (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (N : ℕ) :
    Option Bool :=
  match (rspE a es pls).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let E := rspE a es pls
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some f0 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ Nat.gcd n (degG O A) ≠ 1 ∨ n = 0 ∨
        n < es.length then none else
      let dj : ℕ → Option Bool := fun j ↦
        match comp Fc E.nodesOf K (m + 1) (es.getD j (EE.cst 0)),
          allSomeL ((pls.getD j []).map fun c ↦ comp Fc E.nodesOf K m c) with
        | some q, some cq =>
          if es.getD j (EE.cst 0) = EE.cst 0 then some true else
          match K m with
          | .prim η => rootComp Fc m K lv M n j zN (gss.getD j []) η A q cq ps bound rs
          | .exp g => rootCompER Fc m K lv M n j zN (gss.getD j []) g A q cq ps bound rs g0s cands
        | _, _ => none
      match elM Fc K lv (m + 1) f0 N,
        allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with
      | some b0, some bs => some (b0 && bs.all id)
      | _, _ => none
    | _, _ => none

universe u

variable {Fc} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontRootSumXZ` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ ∑_{j<n} eⱼ θʲ` is elementary
iff the answer is `true`. -/
theorem frontRootSumXZ_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (M : CPoly ℚ) [∀ m, Fact (Irreducible (toPoly (liftQ Fc m M)))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (zN : CPoly ℚ) (a : EE) (es : List EE) (pls : List (List EE)) (gss : List (List (CPoly ℚ)))
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (g0s : List (CPoly ℚ)) (cands : List (ℕ × List ℕ)) (N : ℕ)
    (b : Bool) (hb : frontRootSumXZ Fc M n zN a es pls gss ps bound rs g0s cands N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es pls)) Cc L) (hn : T.n = (rspE a es pls).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es pls).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es pls).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootSumXZ at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es pls).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es pls).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es pls)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  have hva := comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr a qa hqa
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc (rspE a es pls)) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc (rspE a es pls)) m).mul ((MO Fc (ksOf Fc (rspE a es pls)) m).inv
    (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es pls)) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m) A) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es pls)) m) A = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es pls)) m) A) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, hgcd, hn0, hlen'⟩ := hd2
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es pls)) m) A = true := by simpa using hsq
  have hdegpos' : 0 < degG (MO Fc (ksOf Fc (rspE a es pls)) m) A := by omega
  have hnpos : 0 < n := by omega
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  set dj : ℕ → Option Bool := fun j ↦
    match comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD j (EE.cst 0)),
      allSomeL ((pls.getD j []).map fun c ↦ comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) m c) with
    | some q, some cq =>
      if es.getD j (EE.cst 0) = EE.cst 0 then some true else
      match ksOf Fc (rspE a es pls) m with
      | .prim η => rootComp Fc m (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) M n j zN
          (gss.getD j []) η A q cq ps bound rs
      | .exp g => rootCompER Fc m (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) M n j zN
          (gss.getD j []) g A q cq ps bound rs g0s cands
    | _, _ => none with hdj
  rcases hb0 : elM Fc (ksOf Fc (rspE a es pls)) (lvOf Fc (rspE a es pls)) (m + 1) f0 N with _ | b0
  · rw [hb0] at hb; cases hb
  rcases hbs : allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j)
    with _ | bs
  · rw [hb0, hbs] at hb; cases hb
  rw [hb0, hbs] at hb
  obtain rfl := (Option.some.inj hb).symm
  obtain ⟨hbl, hbget⟩ := allSomeL_spec false _ bs hbs
  simp only [List.length_map, List.length_range] at hbl hbget
  have hdjs : ∀ j < n, j ≠ 0 → dj j = some (bs.getD j false) := by
    intro j hjn hj0
    simpa [List.getD_eq_getElem?_getD, List.getElem?_range hjn, hj0] using hbget j hjn
  have hbs0 : bs.getD 0 false = true := by
    have := hbget 0 hnpos
    simpa [List.getD_eq_getElem?_getD, List.getElem?_range hnpos] using this.symm
  -- the components
  have hcomp : ∀ j, 0 < j → j < n → ∃ bj, dj j = some bj ∧
      (HasElementaryIntegral (evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bj = true) := by
    intro j hj0 hjn
    have hbj := hdjs j hjn (by omega)
    refine ⟨_, hbj, ?_⟩
    have hbj' := hbj
    simp only [hdj] at hbj'
    rcases hq : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD j (EE.cst 0)) with _ | q
    · rw [hq] at hbj'; cases hbj'
    rcases hcq : allSomeL ((pls.getD j []).map fun c ↦ comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) m c)
      with _ | cq
    · rw [hq, hcq] at hbj'; cases hbj'
    rw [hq, hcq] at hbj'
    dsimp only at hbj'
    by_cases hz : es.getD j (EE.cst 0) = EE.cst 0
    · rw [if_pos hz] at hbj'
      rw [← Option.some.inj hbj', hz]
      simp only [evE, Rat.cast_zero, zero_mul, iff_true]
      simpa using hasElementaryIntegral_of_deriv (0 : L)
    rw [if_neg hz] at hbj'
    rw [← comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr _ q hq]
    rcases hkk : ksOf Fc (rspE a es pls) m with η | g
    · have hkη := hkk
      simp only [hkk] at hbj'
      exact (rootComp_spec T hmon hdeg m hn hc hkη M n j hj0 hjn zN _ A hsqc hdegpos' hgcd θ hθA
        hgen q cq ps bound rs _ hbj').1
    · have hkg := hkk
      simp only [hkk] at hbj'
      exact rootCompER_spec T hmon hdeg m hn hc hkg M n j zN _ A hsqc hdegpos' hgcd θ hθA
        hgen q cq ps bound rs g0s cands _ hbj'
  -- `L` is algebraic and elementary over `Fₘ₊₁`
  have hθmem : θ ^ n ∈ T.F (m + 1) := by
    rw [hθA, ← T.sem_poly_code m hTr]
    exact SetLike.coe_mem _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨X ^ n - C ⟨θ ^ n, hθmem⟩, monic_X_pow_sub_C _ hn0, ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  -- the part `e₀` in the subtower
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hs0 := elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen f0 N b0 hb0
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  have hv0 := comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr _ f0 hf0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b0 = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
    exact hs0.1
  rw [Bool.and_eq_true, all_id_iff, hbl]
  constructor
  · intro hf
    -- codes of all the components
    set cs : ℕ → LC (m + 1) := fun j ↦
      (comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD j (EE.cst 0))).getD f0 with hcsdef
    have hcsv : ∀ j < n, T.ev (m + 1) (cs j) = evE Fc T (rspE a es pls).nodesOf (es.getD j (EE.cst 0)) := by
      intro j hjn
      by_cases hj0 : j = 0
      · subst hj0
        simp only [hcsdef, hf0, Option.getD_some]
        exact hv0
      · have hbj' := hdjs j hjn hj0
        simp only [hdj] at hbj'
        rcases hq : comp Fc (rspE a es pls).nodesOf (ksOf Fc (rspE a es pls)) (m + 1) (es.getD j (EE.cst 0)) with _ | q
        · rw [hq] at hbj'; cases hbj'
        simp only [hcsdef, hq, Option.getD_some]
        exact comp_spec Fc T (rspE a es pls).nodesOf (m + 1) hTr _ q hq
    have hf' : HasElementaryIntegral (∑ j ∈ Finset.range n, T.ev (m + 1) (cs j) * θ ^ j) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcsv j (Finset.mem_range.mp hj)]]
      exact hf
    have hcomps := T.kl_componentsW hmon hdeg m hn hc A n hnpos hsqc hdegpos' θ hθA hgen cs hf'
    refine ⟨?_, fun j hjm ↦ ?_⟩
    · have := hcomps 0 hnpos
      rw [pow_zero, mul_one, hcsv 0 hnpos, ← hv0] at this
      exact h0.mp this
    · have hjn : j < n := hjm
      by_cases hj0 : j = 0
      · rw [hj0]; exact hbs0
      · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
        have := hcomps j hjn
        rw [hcsv j hjn] at this
        rw [hdjs j hjn hj0] at hbj
        rw [Option.some.inj hbj]
        exact hiff.mp this
  · rintro ⟨h0t, hall⟩
    refine HasElementaryIntegral.sum _ _ fun j hjm ↦ ?_
    have hjn := Finset.mem_range.mp hjm
    by_cases hj0 : j = 0
    · subst hj0
      rw [pow_zero, mul_one, ← hv0]
      exact h0.mpr h0t
    · obtain ⟨bj, hbj, hiff⟩ := hcomp j (by omega) hjn
      rw [hdjs j hjn hj0] at hbj
      exact hiff.mpr (Option.some.inj hbj ▸ hall j hjn)

end Curves.MT.Front
