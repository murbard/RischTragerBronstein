import RischTragerBronstein.Mixed.KumTowerDeg
import RischTragerBronstein.Mixed.UnifiedXLDeg
import RischTragerBronstein.Mixed.FrontRootAutoX
import RischTragerBronstein.Mixed.UnifiedRtX

/-!
# A radical of any order over a tower of exponentials and logarithms: the negative side (a182)

Bronstein's Kummer case over a tower `F₀ = ℚ(x) ⊂ F₁ ⊂ … ⊂ Fₘ ⊂ Fₘ₊₁ = Fₘ(t)` of exponentials
and logarithms of **any height**: `θⁿ = A(t)`, `A ∈ Fₘ[t]` squarefree of positive degree, and an
integrand `∑_{j<n} eⱼ θʲ`, `eⱼ ∈ Fₘ₊₁`. The components decouple (`kl_componentsW`, the eigenspace
projection): the integral is elementary iff every `∫ eⱼ θʲ` is. **Not elementary** when one
component is not:

* `j ≥ 1` (`frontRootENeg`), the top level `t` an exponential, `deg A` prime to `n`, `A(0) ≠ 0`,
  `eⱼ = B/A` in lowest terms (`0 < j < n`, `gcd(j, n) = 1`, `B ∈ Fₘ[t]`, `B ≠ 0`,
  `deg B < deg A`, or `deg B = deg A` and `t ∣ B`) and `A(0)`, `A(0)ʲ` not constants times `n`-th
  powers in `Fₘ`: the logarithms of a Liouville form have no `θʲ`-part (`krDecideC_correct`:
  `ⁿ√A(0) ∉ Fₘ`), and the Risch equation `y′ + (j/n)(A′/A) y = B/A` has no solution by the
  degree lemma (`Differential.kumRde_no_sol`, `MTower.krNeg_correct`): no Risch equation over the
  tower is solved at the top level (`1/∛(eˣ + log x)`: 40 s by the solver, a few ms here);
* `j = 0` (`frontRoot0Neg`), the top level of either kind: `∫ e₀` is not elementary over the
  tower (`elM`, `elM_sound`), hence not over the algebraic extension by `θ`
  (`hasElementaryIntegral_isAlgebraic_iff`): `1/(∛(eˣ + log x) + 1)`.

Statements:

* `frontRootENeg`, **`frontRootENeg_sound`**; `frontRoot0Neg`, **`frontRoot0Neg_sound`**;
  `frontRootCNeg`, **`frontRootCNeg_sound`**: one component `eⱼ θʲ`;
* `frontRootSumNeg`, **`frontRootSumNeg_sound`**; `frontRootAutoNeg`,
  **`frontRootAutoNeg_sound`** (an expression rational in `θ`, split by `SE.splitN`);
* `Uni.runRootNeg`, **`Uni.runRootNeg_spec`**; `Uni.uDecideKumT` (one root over a tower, in the
  parsed order), `Uni.uDecideKumX` (then with the exponentials of the radicand last, `swapE`),
  **`Uni.uDecideKumX_ok : UOK uDecideKumX`**, **`Uni.uDecideKumX_spec`**;
* `Uni.uDecideKumR`, **`Uni.uDecideKumR_spec`**: the same after the reading `w = x^(1/k)`;
* `Uni.kumGate`, `Uni.kumGateR`: the (untrusted) gates of the route in `rtb`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The negative front end for `∫ e₁ θʲ`, `θⁿ = a`**, below an exponential: the reading of
`rootCompE` with `krNeg` in place of `krDecide`. -/
def frontRootENeg (n j : ℕ) (E a e1 : EE) : Option Bool :=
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
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ Nat.gcd n (degG O A) ≠ 1 then none else
      let sA := stripG O A q1.2.length q1.2
      match K m with
      | .exp _ =>
        let st := stripG O (tX Fc K m) sA.1.length sA.1
        if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
        -- the numerator in lowest terms against `A` (`SE.splitN` gives `θ⁻² = A θ/A²`)
        let sB := stripG O A (sA.2 - 1) (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero))))
        if sA.2 < sB.2 then none else
        krNeg Fc K lv m n j A sB.1 st.2 (sA.2 - sB.2)
      | .prim _ => none
    | _, _ => none

/-- **The negative front end for the component `e₀`** (without `θ`), the top level of either
kind and `A` squarefree of positive degree (no condition on `gcd(n, deg A)`): `some false` when
`elM` (the decision over the tower, bound `N`) answers that `∫ e₀` is not elementary. -/
def frontRoot0Neg (n : ℕ) (E a e0 : EE) (N : ℕ) : Option Bool :=
  match E.nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) e0 with
    | some qa, some f0 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ n = 0 then none else
      match elM Fc K lv (m + 1) f0 N with
      | some false => some false
      | _ => none
    | _, _ => none

/-- **The negative front end for the component `eⱼ θʲ`**: `frontRoot0Neg` for `j = 0`,
`frontRootENeg` for `j ≥ 1`. -/
def frontRootCNeg (n j : ℕ) (E a e : EE) (N : ℕ) : Option Bool :=
  if j = 0 then frontRoot0Neg Fc n E a e N else frontRootENeg Fc n j E a e

/-- **The negative front end for `∫ ∑_{j<n} eⱼ θʲ`**: `some false` when every component compiles
and `frontRootCNeg` answers `false` on one component. -/
def frontRootSumNeg (n : ℕ) (a : EE) (es : List EE) (N : ℕ) : Option Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => none
  | m + 1 =>
    if ((List.range n).all fun j ↦
          (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
            (es.getD j (EE.cst 0))).isSome) &&
        ((List.range n).any fun j ↦
          (frontRootCNeg Fc n j (rspE a es []) a (es.getD j (EE.cst 0)) N == some false)) then
      some false
    else none

/-- **The negative front end for `∫ s`**, `s` rational in `θ`, `θⁿ = a`. -/
def frontRootAutoNeg (n : ℕ) (a : EE) (s : SE) (N : ℕ) : Option Bool :=
  frontRootSumNeg Fc n a (s.splitN n a) N

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **What an answer of `frontRootENeg` certifies about its data.** -/
lemma frontRootENeg_data (n j : ℕ) (E a e1 : EE) (b : Bool)
    (hb : frontRootENeg Fc n j E a e1 = some b) :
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
  unfold frontRootENeg at hb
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
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc E) m) (qa.1.map ((MO Fc (ksOf Fc E) m).mul
        ((MO Fc (ksOf Fc E) m).inv (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))))) ≠ 1
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  exact ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd1.1, by simpa using hd1.2, by simpa using hd2.1,
    Nat.pos_of_ne_zero hd2.2.1⟩

/-- **Every answer of `frontRootENeg` is correct.** -/
theorem frontRootENeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (b : Bool) (hb : frontRootENeg Fc n j E a e1 = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootENeg at hb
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
  by_cases hd1 : degG (MO Fc (ksOf Fc E) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
    (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A) = true ∨
      degG (MO Fc (ksOf Fc E) m) A = 0 ∨ Nat.gcd n (degG (MO Fc (ksOf Fc E) m) A) ≠ 1
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A = true := by simpa using hd2.1
  have hdegpos : 0 < degG (MO Fc (ksOf Fc E) m) A := Nat.pos_of_ne_zero hd2.2.1
  have hcop : Nat.Coprime n (degG (MO Fc (ksOf Fc E) m) A) := hd2.2.2
  split at hb
  · rename_i g hkg
    by_cases hd3 : degG (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m) (tX Fc (ksOf Fc E) m)
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1.length
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1).1 ≠ 0 ∨
        GPoly.isZero (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m) (tX Fc (ksOf Fc E) m)
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1.length
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1).1 = true
    · rw [if_pos hd3] at hb; cases hb
    rw [if_neg hd3] at hb
    push Not at hd3
    have hz3 : GPoly.isZero (MO Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m)
        (tX Fc (ksOf Fc E) m) (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1.length
        (stripG (MO Fc (ksOf Fc E) m) A q1.2.length q1.2).1).1 = false := by simpa using hd3.2
    split_ifs at hb with hle
    have hdec := T.krNeg_correct hmon hdeg m hn hc hkg n j A hsqc hdegpos hcop θ hθA hgen _ _ _
      b hb
    have hA0 : T.evP m A ≠ 0 := MTower.evP_ne_zero T m hTr (by omega) A hdegpos
    have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
      (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
    have key : ∀ (Bq : GPoly (LC m)) (f k l : ℕ),
        ¬l < (stripG (MO Fc (ksOf Fc E) m) A f Bq).2 →
        T.evP m Bq / (T.ts m ^ k * T.evP m A ^ l) =
          T.evP m (stripG (MO Fc (ksOf Fc E) m) A f Bq).1 /
            (T.ts m ^ k * T.evP m A ^ (l - (stripG (MO Fc (ksOf Fc E) m) A f Bq).2)) := by
      intro Bq f k l hl
      have hsB := stripG_spec (MO Fc (ksOf Fc E) m) (T.MP m hTm) A f Bq
      have hBv : T.evP m Bq = T.evP m A ^ (stripG (MO Fc (ksOf Fc E) m) A f Bq).2 *
          T.evP m (stripG (MO Fc (ksOf Fc E) m) A f Bq).1 := by
        rw [haev Bq, hsB, map_mul, map_pow, ← haev, ← haev]
      have hpow : T.evP m A ^ l = T.evP m A ^ (stripG (MO Fc (ksOf Fc E) m) A f Bq).2 *
          T.evP m A ^ (l - (stripG (MO Fc (ksOf Fc E) m) A f Bq).2) := by
        rw [← pow_add, Nat.add_sub_cancel' (not_lt.mp hl)]
      rw [hBv, hpow, mul_left_comm (T.ts m ^ k), mul_div_mul_left _ _ (pow_ne_zero _ hA0)]
    rw [← hv1, ev_stripE T m hTm q1 A _ _ hd3.1 hz3, key _ _ _ _ hle]
    exact hdec
  · cases hb

/-- **What an answer of `frontRoot0Neg` certifies about its data.** -/
lemma frontRoot0Neg_data (n : ℕ) (E a e1 : EE) (N : ℕ) (b : Bool)
    (hb : frontRoot0Neg Fc n E a e1 N = some b) :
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
  unfold frontRoot0Neg at hb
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
        (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero)))) = 0 ∨ n = 0
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  exact ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd1.1, by simpa using hd1.2, by simpa using hd2.1,
    Nat.pos_of_ne_zero hd2.2.1⟩

/-- **Every answer of `frontRoot0Neg` is correct**: the field of `θ` is algebraic over the tower,
so `∫ e₀` is elementary there iff it is over the tower (`hasElementaryIntegral_isAlgebraic_iff`),
which `elM` decides (`elM_sound`). -/
theorem frontRoot0Neg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) (E a e0 : EE) (N : ℕ) (b : Bool) (hb : frontRoot0Neg Fc n E a e0 N = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e0) ↔ b = true := by
  classical
  unfold frontRoot0Neg at hb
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
  rcases hq1 : comp Fc E.nodesOf (ksOf Fc E) (m + 1) e0 with _ | f0
  · rw [hqa, hq1] at hb; cases hb
  rw [hqa, hq1] at hb
  dsimp only at hb
  have hva := comp_spec Fc T E.nodesOf (m + 1) hTr a qa hqa
  have hv0 := comp_spec Fc T E.nodesOf (m + 1) hTr e0 f0 hq1
  by_cases hd1 : degG (MO Fc (ksOf Fc E) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc E) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc E) m).mul ((MO Fc (ksOf Fc E) m).inv
    (qa.2.getD 0 (MO Fc (ksOf Fc E) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A) = true ∨
      degG (MO Fc (ksOf Fc E) m) A = 0 ∨ n = 0
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  have hn0 : n ≠ 0 := hd2.2.2
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  revert hb
  rcases hb0 : elM Fc (ksOf Fc E) (lvOf Fc E) (m + 1) f0 N with _ | _ | _
  · intro hb; cases hb
  swap
  · intro hb; cases hb
  intro hb
  obtain rfl := (Option.some.inj hb).symm
  -- `L` is algebraic over `Fₘ₊₁`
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
  have hs0 := elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen f0 N false hb0
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  rw [← hv0, ← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
  exact hs0.1

/-- **What an answer of `frontRootCNeg` certifies about its data.** -/
lemma frontRootCNeg_data (n j : ℕ) (E a e1 : EE) (N : ℕ) (b : Bool)
    (hb : frontRootCNeg Fc n j E a e1 N = some b) :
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
  unfold frontRootCNeg at hb
  split_ifs at hb with hj
  · exact frontRoot0Neg_data n E a e1 N b hb
  · exact frontRootENeg_data n j E a e1 b hb

/-- **Every answer of `frontRootCNeg` is correct.** -/
theorem frontRootCNeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (N : ℕ) (b : Bool) (hb : frontRootCNeg Fc n j E a e1 N = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  unfold frontRootCNeg at hb
  split_ifs at hb with hj
  · subst hj
    rw [pow_zero, mul_one]
    exact frontRoot0Neg_sound hmon hdeg n E a e1 N b hb T hn θ hθ hgen
  · exact frontRootENeg_sound hmon hdeg n j E a e1 b hb T hn θ hθ hgen

/-- An answer of `frontRootSumNeg` is `false`, comes from one component, and every component
compiles. -/
lemma frontRootSumNeg_e (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumNeg Fc n a es N = some b) :
    b = false ∧ ∃ j, j < n ∧
      frontRootCNeg Fc n j (rspE a es []) a (es.getD j (EE.cst 0)) N = some false ∧
      ∃ m, (rspE a es []).nodesOf.length = m + 1 ∧ ∀ i < n,
        (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
          (es.getD i (EE.cst 0))).isSome = true := by
  unfold frontRootSumNeg at hb
  revert hb
  rcases hl : (rspE a es []).nodesOf.length with _ | m
  · intro hb; cases hb
  dsimp only
  intro hb
  split_ifs at hb with hg
  obtain rfl := (Option.some.inj hb).symm
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at hg
  obtain ⟨hall, j, hjn, hbj⟩ := hg
  exact ⟨rfl, j, hjn, hbj, m, rfl, hall⟩

/-- **What an answer of `frontRootSumNeg` certifies about `a`** (the data of
`frontRootSumX_data`). -/
lemma frontRootSumNeg_data (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumNeg Fc n a es N = some b) :
    ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es []).nodesOf.length = m + 1 ∧
      certC Fc (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es [])) (m + 1) = true ∧
      comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1) a = some qa ∧
      degG (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = 0 ∧
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) = true ∧
      0 < degG (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) ∧ 0 < n := by
  obtain ⟨-, j, hjn, hbj, -⟩ := frontRootSumNeg_e n a es N b hb
  obtain ⟨m, qa, q1, hlen, -, hc, hqa, -, hd, hz, hsqc, hdegpos⟩ :=
    frontRootCNeg_data n j (rspE a es []) a _ N false hbj
  exact ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, by omega⟩

/-- **Every answer of `frontRootSumNeg` is correct**: an elementary `∑ⱼ eⱼ θʲ` has elementary
components (`kl_componentsW`), and one of them is not. -/
theorem frontRootSumNeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (es : List EE) (N : ℕ) (b : Bool) (hb : frontRootSumNeg Fc n a es N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  obtain ⟨rfl, j, hjn, hbj, m', hlen', hall⟩ := frontRootSumNeg_e n a es N b hb
  have hsound1 := frontRootCNeg_sound hmon hdeg n j (rspE a es []) a _ N false hbj T hn θ hθ hgen
  obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
    frontRootCNeg_data n j (rspE a es []) a _ N false hbj
  obtain rfl : m = m' := by omega
  rw [hlen] at hn hgen
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul
      ((MO Fc (ksOf Fc (rspE a es [])) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  set cs : ℕ → LC (m + 1) := fun i ↦
    (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
      (es.getD i (EE.cst 0))).getD q1 with hcs
  have hcsv : ∀ i < n, T.ev (m + 1) (cs i) =
      evE Fc T (rspE a es []).nodesOf (es.getD i (EE.cst 0)) := by
    intro i hi
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp (hall i hi)
    have : cs i = c := by simp only [hcs, hc', Option.getD_some]
    rw [this]
    exact comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ c hc'
  constructor
  · intro hf
    have hf' : HasElementaryIntegral (∑ i ∈ Finset.range n, T.ev (m + 1) (cs i) * θ ^ i) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hcsv i (Finset.mem_range.mp hi)]]
      exact hf
    have hcomp := T.kl_componentsW hmon hdeg m hn hc _ n (by omega) hsqc hdegpos θ hθA hgen cs hf'
    have hcj := hcomp j hjn
    rw [hcsv j hjn] at hcj
    exact hsound1.mp hcj
  · intro h; cases h

/-- The splitting `s = ∑ⱼ eⱼ θʲ` is correct for every realization (as `frontRootAutoX_split`). -/
lemma frontRootAutoNeg_split (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (n : ℕ)
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoNeg Fc n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE Fc T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumNeg_data n a (s.splitN n a) N b hb
  have hTn : T.n = m + 1 := by rw [hn]; exact hlen
  have MS := T.mspecs hmon hdeg (lvOf Fc (rapE n a s [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec Fc T (rapE n a s []).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO Fc (ksOf Fc (rapE n a s [])) m).mul
      ((MO Fc (ksOf Fc (rapE n a s [])) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rapE n a s [])) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  refine SE.splitN_spec T _ n hn0 a θ hθ (T.F T.n).toSubfield (evE_mem T _) ?_ s
  intro w hw h0
  exact theta_indep T m hTr _ hsqc hdegpos n hn0 θ hθA w (fun i ↦ by rw [← hTn]; exact hw i) h0

/-- **Every answer of `frontRootAutoNeg` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ s` is elementary iff the
answer is `true`. -/
theorem frontRootAutoNeg_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoNeg Fc n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rapE n a s []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rapE n a s []).nodesOf θ s) ↔ b = true := by
  rw [frontRootAutoNeg_split hmon hdeg n a s N b hb T hn θ hθ]
  exact frontRootSumNeg_sound hmon hdeg n a _ N b hb T hn θ hθ hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, the negative side**: the
tower of the nodes (`towerOK`), then `frontRootAutoNeg` (the component without the root by `elM`
at the bound `N`, the others by the degree lemma). -/
def runRootNeg (n : ℕ) (a e : UE) (N : ℕ) : Option Bool :=
  if 0 < n then
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then frontRootAutoNeg (lineC [0, -1]) n ae s N
      else none
  else none

/-- **Every answer of `runRootNeg` is the decision.** -/
theorem runRootNeg_spec (n : ℕ) (a e : UE) (N : ℕ) (ans : Bool)
    (h : runRootNeg n a e N = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootNeg at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  exact (frontRootAutoNeg_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s N ans h T hTn
    _ hθ hgen).symm

/-- **The gate of the route** (untrusted; the decider is correct without it): one root in a
denominator, over at least two exponentials or logarithms. -/
def kumGate (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    decide (2 ≤ (e.nodes.eraseDups.filter fun s ↦ s.isExpLog).length) &&
      (invArgs e).any fun b ↦ decide (UE.root n a ∈ b.nodes)
  | _ => false

/-- **One root over a tower, the negative side** (the tower in the parsed order). -/
def uDecideKumT (N : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] => runRootNeg n a e N
  | _ => none

theorem uDecideKumT_ok (N : ℕ) : UOK (uDecideKumT N) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideKumT at h
  split at h
  · exact runRootNeg_spec _ _ e N ans h hC x ρ hx hR hG
  · cases h

/-- **The Kummer case over a tower, negative side**: `uDecideKumT` in the parsed order, then
with the exponentials of the radicand last (`swapE`: the exponential on top of the tower). -/
def uDecideKumX (N : ℕ) (e : UE) : Option Bool :=
  match uDecideKumT N e with
  | some b => some b
  | none => swapE (uDecideKumT N) e

theorem uDecideKumX_ok (N : ℕ) : UOK (uDecideKumX N) := by
  intro e ans h
  unfold uDecideKumX at h
  split at h
  · rename_i b hb
    obtain rfl := Option.some.inj h
    exact uDecideKumT_ok N e b hb
  · exact swapE_ok (uDecideKumT N) (uDecideKumT_ok N) e ans h

/-- **`uDecideKumX` is correct** (the shape of `uDecideS_spec`): whenever it answers, the answer
is the decision of the elementary integrability of the value of `e`, in every differential field
realizing the nodes of `e` and generated by them over its constants. -/
theorem uDecideKumX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumX N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideKumX_ok N e ans h Kc E hC hconst x ρ hx hR hG

/-- **The same after the reading `w = x^(1/k)`** (`uDecideRtG`: `x = wᵏ`, the derivation
`k w^{k−1} d/dx`), for the orders `k` of the nodes `root(x, k)`: the tower over `ℚ(x)` with a root
of `x` becomes a tower over `ℚ(w)` (survey161 `g017`: `∛(e^{√x} eˣ + 1)` beside `log(√x + 2)`). -/
def uDecideKumR (N : ℕ) (e : UE) : Option Bool :=
  (rtXOrders e).findSome? fun k ↦ uDecideRtG (uDecideKumX N) k e

/-- **`uDecideKumR` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKumR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumR N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideKumR at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  exact uDecideRtG_spec (uDecideKumX N)
    (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideKumX_ok N e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG')
    k e ans hk hC hconst x ρ hx hR hG

/-- **The gate of `uDecideKumR`** (untrusted): `kumGate` on a reading in `w = x^(1/k)`. -/
def kumGateR (e : UE) : Bool :=
  (rtXOrders e).any fun k ↦
    match rtSigN k e with
    | some e' => kumGate (.mul (rtFac k) e')
    | none => false

theorem uDecideKumR_ok (N : ℕ) : UOK (uDecideKumR N) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKumR_spec N e ans h hC hc x ρ hx hR hG

end Uni
