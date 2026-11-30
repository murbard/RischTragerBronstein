import RischTragerBronstein.Mixed.UnifiedTowerSearch
import RischTragerBronstein.Mixed.FrontSqrtSumP
import RischTragerBronstein.Mixed.FrontSqrtPoleNC

/-!
# A square root over an exponential or a logarithm, with poles: the complete cubic solver as a
unified decider

`frontSqrtPAuto` (`FrontSqrtPoleNC.lean`, the exponential levels decided by `kxDecideNC`, sound
without Manin's kernel theorem: `frontSqrtPAuto_sound`) decides `∫ e₁ √a` over a tower with the
poles `cs` of `e₁`; `rtb` runs it on the integrands `e₁ √a` with poles (the route `poleRoute`
of `integratePE`), e.g. `√(e³ˣ − eˣ + x²)/(x (eˣ − 1))`. Here it becomes a decider on unified
expressions, in the shape of `uDecideS_spec`:

* `frontSqrtPEWith_data`, `frontSqrtPEWith_irr`: an answer of the pole front end with any
  exponential solver certifies that `a` is squarefree of odd degree over the tower, so that `√a`
  is not in it; `frontSqrtPAuto_irr` for the automatic front end.
* `runSqrtPA aU cs N e`: the expression `e` with one node `√aU` over exponentials and
  logarithms (`towerOK`, the tower of `spE`), split as `e₀ + e₁ √a` (`SE.split`), `e₀ = 0`
  checked, then `frontSqrtPAuto [0, −1] a e₁ cs N`. `runSqrtPA_spec`: every answer is the
  decision for the value of `e`, in every differential field generated over its constants by `x`
  and the node values (`tower_core`, `SE.split_spec`, `frontSqrtPAuto_sound`).
* `uDecideSP e`: the poles `cs` computed by the library (`TW.polesOf` over the one exponential
  or logarithm `T`, as `towerSearch`), the bounds `N = 1, 2, 3`, then `runSqrtPA`; correct by
  `uDecideSP_spec`. The poles and bounds are only proposals: `runSqrtPA` checks them.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable {Fc : BPoly ℚ} [Fact (Irreducible (toPoly (fKc Fc)))]
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **What an answer of `frontSqrtPEWith` certifies about its data**, for any exponential
solver (the proof of `frontSqrtPE_data`). -/
lemma frontSqrtPEWith_data (solve : SqrtPoleExpSolver) (E a e1 : EE) (cs : List EE)
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ)
    (b : Bool) (hb : frontSqrtPEWith Fc solve E a e1 cs ps bound rs = some b) :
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
  unfold frontSqrtPEWith at hb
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
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) % 2 = 0
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hd2.1, by omega⟩

/-- **`√a` is not in the tower** when `frontSqrtPEWith` answers (the proof of
`frontSqrtAutoP_irr`). -/
lemma frontSqrtPEWith_irr (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (solve : SqrtPoleExpSolver) (E a e1 : EE) (cs : List EE) (ps : List ℕ) (bound : ℕ)
    (rs : ℕ → ℕ) (b1 : Bool) (hb1 : frontSqrtPEWith Fc solve E a e1 cs ps bound rs = some b1)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T E.nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos⟩ :=
    frontSqrtPEWith_data solve E a e1 cs ps bound rs b1 hb1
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

/-- **`√a` is not in the tower** when `frontSqrtPAuto` answers. -/
lemma frontSqrtPAuto_irr (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]
    (hmon : (toB [c0, [1]]).Monic) (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]])
    (a e1 : EE) (cs : List EE) (N : ℕ) (b : Bool) (hb : frontSqrtPAuto c0 a e1 cs N = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  unfold frontSqrtPAuto frontSqrtPAutoE at hb
  obtain ⟨i, -, hi⟩ := prefixSearch_sound hb
  unfold frontSqrtPAutoStage frontSqrtPNCE at hi
  exact frontSqrtPEWith_irr hmon hdeg _ _ a e1 cs _ _ _ b hi T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root over a tower with poles, by the complete cubic solver**: `e` has the one
node `√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0` checked) with
the poles `cs` of `e₁`; the decision `frontSqrtPAuto` at the bound `N`. -/
def runSqrtPA (aU : UE) (cs : List EE) (N : ℕ) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPAuto [0, -1] ae (s.split ae).2 cs N
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPA` is correct**: in every differential field `E` with
`x′ = 1`, in which `ρ` realizes the nodes of `e` and which is generated over its constants by
`x` and the node values, `⟦e⟧` has an elementary integral iff the answer is `true`. -/
theorem runSqrtPA_spec (aU : UE) (cs : List EE) (N : ℕ) (e : UE) (ans : Bool)
    (h : runSqrtPA aU cs N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPA at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPAuto_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs N ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPAuto_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs N ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- The candidates of `uDecideSP`: the node `√aU`, the poles of the coefficient of the root over
the one exponential or logarithm `T` (`TW.polesOf`, as `towerSearch`), the bounds `1, 2, 3`.
Untrusted: `runSqrtPA` checks them. -/
def sqrtPACands (e : UE) : List (UE × List EE × ℕ) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    if (e.nodes.any UE.isExpLog) = false then [] else
    match toEEt aU, toSEr (.root 2 aU) e, toEEr (.root 2 aU) e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [T] =>
        let isExp := match T with
          | .exp _ => true
          | _ => false
        match eeToT T ae with
        | some (An, _) =>
          let e01 := se.split ae
          if e01.1 ≠ EE.cst 0 then [] else
          let e1 := (reduceT T e01.2).getD e01.2
          match polesOf T isExp An e1 with
          | some (c :: cs) => [1, 2, 3].map fun N ↦ (aU, c :: cs, N)
          | _ => []
        | none => []
      | _ => []
    | _, _, _ => []
  | _ => []

/-- **The decision `frontSqrtPAuto` on a unified expression**, the poles and bounds proposed by
the library (`sqrtPACands`) and checked by `runSqrtPA`. -/
def uDecideSP (e : UE) : Option Bool :=
  (sqrtPACands e).findSome? fun c ↦ runSqrtPA c.1 c.2.1 c.2.2 e

/-- **`uDecideSP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSP_spec (e : UE) (ans : Bool) (h : uDecideSP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact runSqrtPA_spec c.1 c.2.1 c.2.2 e ans hc hC x ρ hx hR hG

end Uni
