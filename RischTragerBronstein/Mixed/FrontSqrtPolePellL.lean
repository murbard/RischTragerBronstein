import RischTragerBronstein.Mixed.FrontSqrtPolePellE
import RischTragerBronstein.Mixed.KXPellLDecide

/-!
# Square-root expressions with several poles: the Manin certificate for a combination

`frontSqrtPAnyWith`: the compilation of `frontSqrtPEvenWith` (`FrontSqrtPolePellE.lean`) without
the test of the parity of the degree of the radicand, for a solver whose correctness asks no
parity (`SqrtPoleExpSoundE`): one compilation serves both parities.
`frontSqrtPAnyWith_sound`, `frontSqrtPAnyWith_irr`.

`frontSqrtPellL`: with fewer than two poles, no answer, before any compilation; otherwise the
tower of `spE a e₁ cs` and the solver `kxDecidePellL` below an exponential. It answers only *not
elementary*, when a combination `∑_q ν_q (1, c_q, c_q², …)` of the poles is derivable and its
weighted sum on the residue divisor is not zero. `frontSqrtPellL_sound`.

It decides e.g. `eˣ √(e⁴ˣ − e²ˣ + x²)/(x (e²ˣ − 1))`: on `θ² = t⁴ − t² + x²` the points above
`t = ±1` satisfy `Δ₁ + Δ₋₁ + 2δ₀ ~ 0`, so no certificate reads one of them, and the residue
divisor is `Δ₁ − Δ₋₁`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

section Gen

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- The pole front end for a squarefree radicand of **any** positive degree over an exponential,
with a supplied exponential-level solver that needs no parity (`frontSqrtPEvenWith` without its
test of the parity: one compilation for both parities). -/
def frontSqrtPAnyWith (solve : SqrtPoleExpSolver) (E a e1 : EE) (cs : List EE) :
    Option Bool :=
  match E.nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) e1,
      allSomeL (cs.map fun c ↦ comp Fc E.nodesOf K m c) with
    | some qa, some q1, some cq =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 then none else
      let sA := stripG O A q1.2.length q1.2
      match divLins Fc m K cq sA.1 with
      | none => none
      | some D1 =>
        match K m with
        | .exp g =>
          let st := stripG O (tX Fc K m) D1.length D1
          if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
          solve K lv m g A (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero)))) st.2 sA.2 cq
        | .prim _ => none
    | _, _, _ => none


universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- A sound exponential solver gives a sound expression front end: for every realization and
square root `θ` of `a` generating the extension, `∫ e₁ θ` is elementary iff the answer is `true`. -/
theorem frontSqrtPAnyWith_sound (solve : SqrtPoleExpSolver) (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (E a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPAnyWith Fc solve E a e1 cs = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    SqrtPoleExpSoundE solve (lvOf Fc E) T →
    (HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ) ↔ b = true) := by
  intro hsolve
  classical
  unfold frontSqrtPAnyWith at hb
  obtain ⟨m, hlen⟩ : ∃ m, E.nodesOf.length = m + 1 := by
    rcases h0 : E.nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp Fc E.nodesOf (ksOf Fc E) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hq1 : comp Fc E.nodesOf (ksOf Fc E) (m + 1) e1 with _ | q1
  · rw [hqa, hq1] at hb; cases hb
  rcases hcq : allSomeL (cs.map fun c ↦ comp Fc E.nodesOf (ksOf Fc E) m c)
    with _ | cq
  · rw [hqa, hq1, hcq] at hb; cases hb
  rw [hqa, hq1, hcq] at hb
  dsimp only at hb
  have hva := comp_spec Fc T E.nodesOf (m + 1) hTr a qa hqa
  have hv1 := comp_spec Fc T E.nodesOf (m + 1) hTr e1 q1 hq1
  by_cases hd1 : degG (MO Fc (ksOf Fc E) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
    (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A) = true ∨
      degG (MO Fc (ksOf Fc E) m) A = 0
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  have hθA : θ ^ 2 = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A = true := by simpa using hd2.1
  have hdegpos : 0 < degG (MO Fc (ksOf Fc E) m) A := by omega
  have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
    (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
  have hsA := stripG_spec (MO Fc (ksOf Fc E) m) (T.MP m hTm) A q1.2.length q1.2
  rcases hD1 : divLins Fc m (ksOf Fc E) cq
    (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1 with _ | D1
  · rw [hD1] at hb; cases hb
  rw [hD1] at hb
  dsimp only at hb
  have hdl := divLins_spec T m hTm cq _ D1 hD1
  have hq2 : T.evP m q1.2 = T.evP m A ^ (stripG (MO Fc (ksOf Fc E) m) A q1.2.length
      q1.2).2 * (T.evP m (prodLinG Fc (ksOf Fc E) m cq) * T.evP m D1) := by
    rw [haev q1.2, hsA, map_mul, map_pow, ← haev, ← haev, hdl]
  split at hb
  · -- below an exponential
    rename_i g hkg
    by_cases hd3 : degG (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m)
        (tX Fc (ksOf Fc E) m) D1.length D1).1 ≠ 0 ∨ GPoly.isZero
        (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m)
        (tX Fc (ksOf Fc E) m) D1.length D1).1 = true
    · rw [if_pos hd3] at hb; cases hb
    rw [if_neg hd3] at hb
    push Not at hd3
    obtain ⟨hcv, hcne⟩ := evP_const T m hTm _ hd3.1 (by simpa using hd3.2)
    have hst := stripG_spec (MO Fc (ksOf Fc E) m) (T.MP m hTm)
      (tX Fc (ksOf Fc E) m) D1.length D1
    have hD1v : T.evP m D1 = T.ts m ^ (stripG (MO Fc (ksOf Fc E) m)
        (tX Fc (ksOf Fc E) m) D1.length D1).2 * T.ev m ((stripG
        (MO Fc (ksOf Fc E) m) (tX Fc (ksOf Fc E) m) D1.length D1).1.getD 0
        (MO Fc (ksOf Fc E) m).zero) := by
      rw [haev D1, hst, map_mul, map_pow, T.toPoly_tX m hTm, aeval_X, ← haev, hcv]
    have hdec := hsolve m hn hc hkg A hsqc hdegpos θ hθA hgen _ _ _ cq b hb
    rw [← hv1, ev_pair_scale T m hTm q1 (kxDen Fc (ksOf Fc E) m A
      (stripG (MO Fc (ksOf Fc E) m) (tX Fc (ksOf Fc E) m) D1.length D1).2
      (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).2 cq) _ hcne (by
      rw [hq2, hD1v]
      simp only [kxDen, haev (GPoly.mul _ _ _), GPoly.toPoly_mul, map_mul, ← haev,
        T.evP_monoG m hTm, T.evP_powG m hTm]
      ring)]
    exact hdec
  · cases hb

/-- **What an answer of `frontSqrtPAnyWith` certifies about its data.** -/
lemma frontSqrtPAnyWith_data (solve : SqrtPoleExpSolver) (E a e1 : EE) (cs : List EE)
    (b : Bool) (hb : frontSqrtPAnyWith Fc solve E a e1 cs = some b) :
    ∃ (m : ℕ) (qa : LC (m + 1)), E.nodesOf.length = m + 1 ∧
      certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
      comp Fc E.nodesOf (ksOf Fc E) (m + 1) a = some qa ∧
      degG (MO Fc (ksOf Fc E) m) qa.2 = 0 ∧ GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m)
        (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc E) m)
        (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) := by
  classical
  unfold frontSqrtPAnyWith at hb
  obtain ⟨m, hlen⟩ : ∃ m, E.nodesOf.length = m + 1 := by
    rcases h0 : E.nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp Fc E.nodesOf (ksOf Fc E) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hq1 : comp Fc E.nodesOf (ksOf Fc E) (m + 1) e1 with _ | q1
  · rw [hqa, hq1] at hb; cases hb
  rcases hcq : allSomeL (cs.map fun c ↦ comp Fc E.nodesOf (ksOf Fc E) m c) with _ | cq
  · rw [hqa, hq1, hcq] at hb; cases hb
  rw [hqa, hq1, hcq] at hb
  dsimp only at hb
  by_cases hd1 : degG (MO Fc (ksOf Fc E) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m)
      (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))))) = true ∨
      degG (MO Fc (ksOf Fc E) m) (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) = 0
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hd2.1, by omega⟩

/-- **`√a` is not in the tower** when `frontSqrtPAnyWith` answers. -/
lemma frontSqrtPAnyWith_irr (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (solve : SqrtPoleExpSolver) (E a e1 : EE) (cs : List EE) (b1 : Bool)
    (hb1 : frontSqrtPAnyWith Fc solve E a e1 cs = some b1)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T E.nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos⟩ :=
    frontSqrtPAnyWith_data solve E a e1 cs b1 hb1
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T E.nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ 2 = T.evP m (qa.1.map ((MO Fc (ksOf Fc E) m).mul
      ((MO Fc (ksOf Fc E) m).inv (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  have hnot := theta_notMem T m hTr _ hsqc hdegpos θ hθA
  intro u v hu hv huv
  by_contra hv0
  apply hnot
  have : θ = u / v := by rw [huv]; field_simp
  rw [this, ← hlen, ← hn]
  exact div_mem hu hv

end Gen

section Pell

universe u

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- **`e₁ √a` over an exponential with at least two poles, by the Manin certificate for a
combination of the poles**: it answers only *not elementary*. The number of poles is tested
before anything is compiled. -/
def frontSqrtPellL (a e1 : EE) (cs : List EE) : Option Bool :=
  if cs.length < 2 then none else
  frontSqrtPAnyWith [c0, [1]]
    (fun K _ m g A B kt l cq ↦ kxDecidePellL [c0, [1]] K m g A B kt l cq)
    (spE a e1 cs) a e1 cs

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

lemma frontSqrtPellL_any (a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellL c0 a e1 cs = some b) :
    frontSqrtPAnyWith [c0, [1]]
      (fun K _ m g A B kt l cq ↦ kxDecidePellL [c0, [1]] K m g A B kt l cq)
      (spE a e1 cs) a e1 cs = some b := by
  unfold frontSqrtPellL at hb
  split_ifs at hb
  exact hb

/-- **Every answer of `frontSqrtPellL` is correct.** -/
theorem frontSqrtPellL_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellL c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 cs).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 cs).nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPAnyWith_sound _ hmon hdeg _ a e1 cs b (frontSqrtPellL_any c0 a e1 cs b hb) T hn
    θ hθ hgen
  intro m hn hc g hk A hsq hp θ hθ hgen B kt l cq b hb
  exact T.kxDecidePellL_correct hmon hdeg m hn hc hk A hsq hp θ hθ hgen B kt l cq b hb

/-- **`√a` is not in the tower** when `frontSqrtPellL` answers. -/
lemma frontSqrtPellL_irr (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]])
    (a e1 : EE) (cs : List EE) (b : Bool) (hb : frontSqrtPellL c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 :=
  frontSqrtPAnyWith_irr hmon hdeg _ _ a e1 cs b (frontSqrtPellL_any c0 a e1 cs b hb) T hn θ hθ

end Pell

end Curves.MT.Front
