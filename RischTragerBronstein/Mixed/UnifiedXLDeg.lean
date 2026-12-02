import RischTragerBronstein.Mixed.KEDeg
import RischTragerBronstein.Mixed.UnifiedSwapXL

/-!
# The pole-free odd family decided by the degree lemma

`∫ B √A / A` with `A` of odd degree in an exponential `t` on top of the tower, `A(0)` not a
constant times a square, `B ≠ 0` and `deg B < deg A` (or `deg B = deg A` and `t ∣ B`): not
elementary, by the degree lemma
(`Differential.halfRde_no_sol`, `MTower.keNeg_correct`), without solving the Risch equation over
the two transcendentals (`1/√(eˣ + 2 log x + x)`: 7 s by `uDecideXLG`).

* `frontSqrtENeg`: `frontSqrtE`'s reading with `keNeg` in place of `keDecide` (the exponential
  case only); **`frontSqrtENeg_sound`**, `frontSqrtENeg_data`;
* `frontSqrtSumNeg`, **`frontSqrtSumNeg_sound`** (an elementary `e₀ + e₁ θ` has an elementary
  `e₁ θ`, `kl_componentsW`), `frontSqrtAutoNeg`, **`frontSqrtAutoNeg_sound`**;
* `runSqrtNeg` (the tower of `runSqrtTower`), **`runSqrtNeg_spec`**; `uDecideNegS` (one square
  root), `uDecideXLD` (in the parsed order, then with the exponentials of the radicand last,
  `swapE`), **`uDecideXLD_spec`**; gated by the family of `xlFamily`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The negative front end for `∫ e₁ √a`**: `frontSqrtE` with `keNeg`. -/
def frontSqrtENeg (E a e1 : EE) : Option Bool :=
  match E.nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) e1 with
    | some qa, some q1 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A % 2 = 0 then none else
      let sA := stripG O A q1.2.length q1.2
      match K m with
      | .exp _ =>
        if O.isZero (A.getD 0 O.zero) = true then none else
        let st := stripG O (tX Fc K m) sA.1.length sA.1
        if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
        keNeg Fc K lv m A (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero)))) st.2 sA.2
      | .prim _ => none
    | _, _ => none

/-- **The negative front end for `∫ (e₀ + e₁ √a)`**: `some false` when `frontSqrtENeg` answers. -/
def frontSqrtSumNeg (a e0 e1 : EE) : Option Bool :=
  match (ssE a e0 e1).nodesOf.length with
  | 0 => none
  | m + 1 =>
    match comp Fc (ssE a e0 e1).nodesOf (ksOf Fc (ssE a e0 e1)) (m + 1) e0 with
    | none => none
    | some _ =>
      match frontSqrtENeg Fc (ssE a e0 e1) a e1 with
      | some false => some false
      | _ => none

/-- **The negative front end for `∫ s`.** -/
def frontSqrtAutoNeg (a : EE) (s : SE) : Option Bool :=
  frontSqrtSumNeg Fc a (s.split a).1 (s.split a).2

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **What an answer of `frontSqrtENeg` certifies about its data.** -/
lemma frontSqrtENeg_data (E a e1 : EE) (b : Bool) (hb : frontSqrtENeg Fc E a e1 = some b) :
    ∃ (m : ℕ) (qa q1 : LC (m + 1)), E.nodesOf.length = m + 1 ∧ curveShape Fc = true ∧
      certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
      comp Fc E.nodesOf (ksOf Fc E) (m + 1) a = some qa ∧
      comp Fc E.nodesOf (ksOf Fc E) (m + 1) e1 = some q1 ∧
      degG (MO Fc (ksOf Fc E) m) qa.2 = 0 ∧ GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m)
        (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc E) m)
        (qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) := by
  classical
  unfold frontSqrtENeg at hb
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
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp Fc E.nodesOf (ksOf Fc E) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hq1 : comp Fc E.nodesOf (ksOf Fc E) (m + 1) e1 with _ | q1
  · rw [hqa, hq1] at hb; cases hb
  rw [hqa, hq1] at hb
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
  exact ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd1.1, by simpa using hd1.2, by simpa using hd2.1,
    by omega⟩

/-- **Every answer of `frontSqrtENeg` is correct.** -/
theorem frontSqrtENeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (E a e1 : EE) (b : Bool) (hb : frontSqrtENeg Fc E a e1 = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ) ↔ b = true := by
  classical
  unfold frontSqrtENeg at hb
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
  rw [hqa, hq1] at hb
  dsimp only at hb
  have hva := comp_spec Fc T E.nodesOf (m + 1) hTr a qa hqa
  have hv1 := comp_spec Fc T E.nodesOf (m + 1) hTr e1 q1 hq1
  by_cases hd1 : degG (MO Fc (ksOf Fc E) m) qa.2 ≠ 0 ∨ GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
    (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A) = true ∨
      degG (MO Fc (ksOf Fc E) m) A % 2 = 0
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  have hθA : θ ^ 2 = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A = true := by simpa using hd2.1
  have hodd : degG (MO Fc (ksOf Fc E) m) A % 2 = 1 := by omega
  have hdegpos : 0 < degG (MO Fc (ksOf Fc E) m) A := by omega
  have hcop : Nat.Coprime 2 (degG (MO Fc (ksOf Fc E) m) A) :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  split at hb
  · rename_i g hkg
    by_cases hz : (MO Fc (ksOf Fc E) m).isZero (A.getD 0 (MO Fc (ksOf Fc E) m).zero) = true
    · rw [if_pos hz] at hb; cases hb
    rw [if_neg hz] at hb
    by_cases hd3 : degG (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m) (tX Fc (ksOf Fc E) m)
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1.length
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1).1 ≠ 0 ∨
        GPoly.isZero (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m) (tX Fc (ksOf Fc E) m)
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1.length
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1).1 = true
    · rw [if_pos hd3] at hb; cases hb
    rw [if_neg hd3] at hb
    push Not at hd3
    have ha0 : (MO Fc (ksOf Fc E) m).isZero (A.getD 0 (MO Fc (ksOf Fc E) m).zero) = false := by
      simpa using hz
    have hz3 : GPoly.isZero (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m)
        (tX Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1.length
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1).1 = false := by simpa using hd3.2
    have hdec := T.keNeg_correct hmon hdeg m hn hc hkg A hsqc hdegpos hcop ha0 θ hθA hgen _ _ _
      b hb
    rw [← hv1, ev_stripE T m hTm q1 A _ _ hd3.1 hz3]
    exact hdec
  · cases hb

/-- An answer of `frontSqrtSumNeg` is `false` and comes from `frontSqrtENeg`. -/
lemma frontSqrtSumNeg_e1 (a e0 e1 : EE) (b : Bool) (hb : frontSqrtSumNeg Fc a e0 e1 = some b) :
    b = false ∧ frontSqrtENeg Fc (ssE a e0 e1) a e1 = some false ∧
      ∃ m f0, (ssE a e0 e1).nodesOf.length = m + 1 ∧
        comp Fc (ssE a e0 e1).nodesOf (ksOf Fc (ssE a e0 e1)) (m + 1) e0 = some f0 := by
  unfold frontSqrtSumNeg at hb
  revert hb
  rcases hl : (ssE a e0 e1).nodesOf.length with _ | m
  · intro hb; cases hb
  dsimp only
  rcases hf : comp Fc (ssE a e0 e1).nodesOf (ksOf Fc (ssE a e0 e1)) (m + 1) e0 with _ | f0
  · intro hb; cases hb
  dsimp only
  rcases h1 : frontSqrtENeg Fc (ssE a e0 e1) a e1 with _ | _ | _
  · intro hb; cases hb
  · intro hb; cases hb; exact ⟨rfl, rfl, m, f0, rfl, hf⟩
  · intro hb; cases hb

/-- **Every answer of `frontSqrtSumNeg` is correct.** -/
theorem frontSqrtSumNeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (a e0 e1 : EE) (b : Bool) (hb : frontSqrtSumNeg Fc a e0 e1 = some b)
    (T : MTower Fc (ksOf Fc (ssE a e0 e1)) Cc L) (hn : T.n = (ssE a e0 e1).nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T (ssE a e0 e1).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (ssE a e0 e1).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T (ssE a e0 e1).nodesOf e0 +
      evE Fc T (ssE a e0 e1).nodesOf e1 * θ) ↔ b = true := by
  classical
  obtain ⟨rfl, hb1, -⟩ := frontSqrtSumNeg_e1 a e0 e1 b hb
  have hsound1 := frontSqrtENeg_sound hmon hdeg (ssE a e0 e1) a e1 false hb1 T hn θ hθ hgen
  obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
    frontSqrtENeg_data (ssE a e0 e1) a e1 false hb1
  obtain ⟨-, -, m', f0, hlen', hf0⟩ := frontSqrtSumNeg_e1 a e0 e1 false hb
  obtain rfl : m = m' := by omega
  rw [hlen] at hn hgen
  have MS := T.mspecs hmon hdeg (lvOf Fc (ssE a e0 e1)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (ssE a e0 e1).nodesOf (m + 1) hTr a qa hqa
  have hv0 := comp_spec Fc T (ssE a e0 e1).nodesOf (m + 1) hTr e0 f0 hf0
  have hv1 := comp_spec Fc T (ssE a e0 e1).nodesOf (m + 1) hTr e1 q1 hq1
  have hθA : θ ^ 2 = T.evP m (qa.1.map ((MO Fc (ksOf Fc (ssE a e0 e1)) m).mul
      ((MO Fc (ksOf Fc (ssE a e0 e1)) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (ssE a e0 e1)) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  rw [← hv0]
  constructor
  · intro hf
    set cs : ℕ → LC (m + 1) := fun j ↦ if j = 0 then f0 else q1 with hcs
    have hf' : HasElementaryIntegral (∑ j ∈ Finset.range 2, T.ev (m + 1) (cs j) * θ ^ j) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcs, zero_add, pow_zero, mul_one,
        pow_one, one_ne_zero, if_false]
      rw [← hv1] at hf
      exact hf
    have hcomp := T.kl_componentsW hmon hdeg m hn hc _ 2 two_pos hsqc hdegpos θ hθA hgen cs hf'
    have hc1 := hcomp 1 one_lt_two
    simp only [hcs, one_ne_zero, if_false, pow_one] at hc1
    rw [hv1] at hc1
    exact hsound1.mp hc1
  · intro h; cases h

/-- `θ ∉ Fₘ₊₁` and the splitting is correct, from an answer of `frontSqrtENeg`. -/
lemma frontSqrtAutoNeg_split (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (a e0 e1 : EE) (b1 : Bool) (hb1 : frontSqrtENeg Fc (ssE a e0 e1) a e1 = some b1)
    (T : MTower Fc (ksOf Fc (ssE a e0 e1)) Cc L) (hn : T.n = (ssE a e0 e1).nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T (ssE a e0 e1).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  classical
  obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
    frontSqrtENeg_data (ssE a e0 e1) a e1 b1 hb1
  have MS := T.mspecs hmon hdeg (lvOf Fc (ssE a e0 e1)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (ssE a e0 e1).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ 2 = T.evP m (qa.1.map ((MO Fc (ksOf Fc (ssE a e0 e1)) m).mul
      ((MO Fc (ksOf Fc (ssE a e0 e1)) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (ssE a e0 e1)) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  have hnot := theta_notMem T m hTr _ hsqc hdegpos θ hθA
  intro u v hu hv huv
  by_contra hv0
  apply hnot
  have : θ = u / v := by rw [huv]; field_simp
  rw [this, ← hlen, ← hn]
  exact div_mem hu hv

/-- **Every answer of `frontSqrtAutoNeg` is correct.** -/
theorem frontSqrtAutoNeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (a : EE) (s : SE) (b : Bool) (hb : frontSqrtAutoNeg Fc a s = some b)
    (T : MTower Fc (ksOf Fc (saE a s)) Cc L) (hn : T.n = (saE a s).nodesOf.length)
    (θ : L) (hθ : θ ^ 2 = evE Fc T (saE a s).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (saE a s).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (saE a s).nodesOf θ s) ↔ b = true := by
  classical
  have hs := frontSqrtSumNeg_sound hmon hdeg a _ _ b hb T hn θ hθ hgen
  obtain ⟨-, hb1, -⟩ := frontSqrtSumNeg_e1 a _ _ b hb
  have hirr := frontSqrtAutoNeg_split hmon hdeg a _ _ false hb1 T hn θ hθ
  rw [SE.split_spec T _ a θ hθ (T.F T.n : Set L) (evE_mem T _) hirr s]
  exact hs

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front UE

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A square root over a tower of exponentials and logarithms, by the degree lemma**: the
tower of `runSqrtTower`, then `frontSqrtAutoNeg`. -/
def runSqrtNeg (a e : UE) : Option Bool :=
  (toEEt a).bind fun ae ↦ (toSEr (.root 2 a) e).bind fun s ↦
    if towerOK 2 a e ae s (saE ae s) then frontSqrtAutoNeg (lineC [0, -1]) ae s else none

theorem runSqrtNeg_spec (a e : UE) (ans : Bool) (h : runSqrtNeg a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtNeg at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 a e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtAutoNeg_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae s ans h T hTn
    (ρ (.root 2 a)) hθ hgen
  rw [← hval]
  exact key.symm.trans ⟨fun h' ↦ h', fun h' ↦ h'⟩

/-- **One square root, by the degree lemma** (the tower in the parsed order). -/
def uDecideNegS (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => runSqrtNeg a e
  | _ => none

theorem uDecideNegS_ok : UOK uDecideNegS := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideNegS at h
  split at h
  · exact runSqrtNeg_spec _ e ans h hC x ρ hx hR hG
  · cases h

/-- **The family decided by the degree lemma** (`xlFamily`: one root over `x`, `log x` and the
`exp(k x)`, in a denominator): `uDecideNegS` in the parsed order, then with the exponentials of
the radicand last (`swapE`). -/
def uDecideXLD (e : UE) : Option Bool :=
  if (xlFamily e).isSome then
    match uDecideNegS e with
    | some b => some b
    | none => swapE uDecideNegS e
  else none

theorem uDecideXLD_ok : UOK uDecideXLD := by
  intro e ans h
  unfold uDecideXLD at h
  split_ifs at h
  split at h
  · rename_i b hb
    obtain rfl := Option.some.inj h
    exact uDecideNegS_ok e b hb
  · exact swapE_ok uDecideNegS uDecideNegS_ok e ans h

/-- **`uDecideXLD` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideXLD_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideXLD e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideXLD_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
