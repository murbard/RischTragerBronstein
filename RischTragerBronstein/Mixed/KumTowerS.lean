import RischTragerBronstein.Mixed.KumSeriesAlg
import RischTragerBronstein.Mixed.KumSeriesPole

/-!
# A radical of any order over a tower: the coefficient criterion (a190)

The setting of `Mixed/KumTower.lean` (a182): `θⁿ = A(t)` over a tower of exponentials and
logarithms of any height, `A ∈ Fₘ[t]` squarefree of positive degree, the top level `t` an
exponential, the integrand `∑_{j<n} eⱼ θʲ`. The components decouple (`kl_componentsW`), so one
component that is not elementary decides "not elementary". Here a component
`eⱼ θʲ = B θʲ/(tᵏ Aˡ)`, `j ≥ 1`, is refuted by the **coefficient criterion** of
`Mixed/KumSeries.lean` (`krSerAuto2`): when `A(0)` is a constant times an `n`-th power one level
down (the kernel branch of `krDecideC`: `√(eˣ + log²x)`, `1/∛(eˣ + log³x)`), `θ` expands in
`Fₘ((t))`, the derivation is diagonal on the coefficients, and a coefficient equation
`V′ + (i − k) g′ V = Rᵢ` without solution one level down refutes the integral; the same along a
branch over `t = ∞` when `n ∣ deg A` and the leading coefficient is a constant times an `n`-th
power (`Mixed/KumSeriesInf.lean`: `1/√(e^{2x} + eˣ + log x)`). No torsion oracle, no condition
on `gcd(n, deg A)` or `gcd(j, n)`.

Statements: `frontRootESer_sound`, `frontRootCSer_sound`, `frontRootSumSer_sound`,
`frontRootAutoSer_sound`; `Uni.runRootSer_spec`, `Uni.uDecideKumST_ok`, `Uni.uDecideKumSX_ok`,
**`Uni.uDecideKumSX_spec`** (the shape of `uDecideS_spec`), `Uni.uDecideKumSR_spec` (after the
reading `w = x^(1/k)`). The answer is always "not elementary".
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The negative front end for `∫ e₁ θʲ`, `θⁿ = a`**, below an exponential: the reading of
`frontRootENeg` with the coefficient criterion `krSerAuto2` in place of `krNeg`, and no condition
on `gcd(n, deg A)`. -/
def frontRootESer (n j : ℕ) (E a e1 : EE) : Option Bool :=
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
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ n = 0 then none else
      let sA := stripG O A q1.2.length q1.2
      match K m with
      | .exp g =>
        let st := stripG O (tX Fc K m) sA.1.length sA.1
        if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
        -- the numerator in lowest terms against `A` (`SE.splitN` gives `θ⁻² = A θ/A²`)
        let sB := stripG O A (sA.2 - 1) (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero))))
        if sA.2 < sB.2 then none else
        krSerAuto3 Fc K lv m n j g A sB.1 st.2 (sA.2 - sB.2)
      | .prim _ => none
    | _, _ => none

/-- **The negative front end for `∫ e₁ θʲ` at a normal pole** (a213): `e₁ = B/D` with any
denominator `D`, refuted by the residue criterion `krPoleAuto` at a simple pole `t = τ` that
moves (`g′ τ ≠ τ′`): for `D` of degree `1` in `t`, its root `τ`, any element of the field one
level down (`−28 e^{−√x}` for `g017`); otherwise a non-zero rational root of `D`, when `D` divided
by its leading coefficient has rational coefficients and degree at most `11`. The branch over
the pole is rational and unramified: `A(τ)` is the `n`-th power of a non-zero rational (the
checker `krPole` accepts any `β` one level down; the proposer finds the rational ones). -/
def frontRootEPole (n j : ℕ) (E a e1 : EE) : Option Bool :=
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
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ n = 0 then none else
      match K m with
      | .exp g => krPoleAuto Fc K m n j g A q1.1 q1.2
      | .prim _ => none
    | _, _ => none

/-- **The negative front end for the component `eⱼ θʲ`**: `frontRootESer` for `j ≥ 1`; no answer
for `j = 0` (the component without the root is a182's, `frontRoot0Neg` in `frontRootCNeg`, run
under the same gate before this route: running it again cost 5 s on an elementary input). The
bound `N` is kept in the signature and not used. -/
def frontRootCSer (n j : ℕ) (E a e : EE) (_N : ℕ) : Option Bool :=
  if j = 0 then none else
    (frontRootEPole Fc n j E a e).orElse fun _ ↦ frontRootESer Fc n j E a e

/-- **The negative front end for `∫ ∑_{j<n} eⱼ θʲ`**: `some false` when every component compiles
and `frontRootCSer` answers `false` on one component. -/
def frontRootSumSer (n : ℕ) (a : EE) (es : List EE) (N : ℕ) : Option Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => none
  | m + 1 =>
    if ((List.range n).all fun j ↦
          (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
            (es.getD j (EE.cst 0))).isSome) &&
        ((List.range n).any fun j ↦
          (frontRootCSer Fc n j (rspE a es []) a (es.getD j (EE.cst 0)) N == some false)) then
      some false
    else none

/-- **The negative front end for `∫ s`**, `s` rational in `θ`, `θⁿ = a`. -/
def frontRootAutoSer (n : ℕ) (a : EE) (s : SE) (N : ℕ) : Option Bool :=
  frontRootSumSer Fc n a (s.splitN n a) N

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]


/-- **What an answer of `frontRootESer` certifies about its data.** -/
lemma frontRootESer_data (n j : ℕ) (E a e1 : EE) (b : Bool)
    (hb : frontRootESer Fc n j E a e1 = some b) :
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
  unfold frontRootESer at hb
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
      n = 0
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  exact ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd1.1, by simpa using hd1.2, by simpa using hd2.1,
    Nat.pos_of_ne_zero hd2.2.1⟩


/-- **Every answer of `frontRootESer` is correct.** -/
theorem frontRootESer_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (b : Bool) (hb : frontRootESer Fc n j E a e1 = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootESer at hb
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
      degG (MO Fc (ksOf Fc E) m) A = 0 ∨ n = 0
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A = true := by simpa using hd2.1
  have hdegpos : 0 < degG (MO Fc (ksOf Fc E) m) A := Nat.pos_of_ne_zero hd2.2.1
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
    have hdec := T.krSerAuto3_correct hmon hdeg m hn hc hkg n j A hsqc hdegpos θ hθA hgen _ _ _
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


/-- **What an answer of `frontRootEPole` certifies about its data.** -/
lemma frontRootEPole_data (n j : ℕ) (E a e1 : EE) (b : Bool)
    (hb : frontRootEPole Fc n j E a e1 = some b) :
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
  unfold frontRootEPole at hb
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
      n = 0
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  exact ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd1.1, by simpa using hd1.2, by simpa using hd2.1,
    Nat.pos_of_ne_zero hd2.2.1⟩


/-- **Every answer of `frontRootEPole` is correct.** -/
theorem frontRootEPole_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (b : Bool) (hb : frontRootEPole Fc n j E a e1 = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootEPole at hb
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
      degG (MO Fc (ksOf Fc E) m) A = 0 ∨ n = 0
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) A = true := by simpa using hd2.1
  have hdegpos : 0 < degG (MO Fc (ksOf Fc E) m) A := Nat.pos_of_ne_zero hd2.2.1
  split at hb
  · rename_i g hkg
    have hdec := T.krPoleAuto_correct (lv := lvOf Fc E) hmon hdeg m hn hc hkg n j A hsqc hdegpos
      θ hθA hgen q1.1 q1.2 b hb
    rw [← hv1]
    exact hdec
  · cases hb


/-- **What an answer of `frontRootCSer` certifies about its data.** -/
lemma frontRootCSer_data (n j : ℕ) (E a e1 : EE) (N : ℕ) (b : Bool)
    (hb : frontRootCSer Fc n j E a e1 N = some b) :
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
  unfold frontRootCSer at hb
  split_ifs at hb with hj
  rcases h0 : frontRootEPole Fc n j E a e1 with _ | b'
  · rw [h0] at hb
    exact frontRootESer_data n j E a e1 b hb
  · exact frontRootEPole_data n j E a e1 b' h0

/-- **Every answer of `frontRootCSer` is correct.** -/
theorem frontRootCSer_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (N : ℕ) (b : Bool) (hb : frontRootCSer Fc n j E a e1 N = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  unfold frontRootCSer at hb
  split_ifs at hb with hj
  rcases h0 : frontRootEPole Fc n j E a e1 with _ | b'
  · rw [h0] at hb
    exact frontRootESer_sound hmon hdeg n j E a e1 b hb T hn θ hθ hgen
  · rw [h0] at hb
    obtain rfl : b' = b := Option.some.inj hb
    exact frontRootEPole_sound hmon hdeg n j E a e1 b' h0 T hn θ hθ hgen

/-- An answer of `frontRootSumSer` is `false`, comes from one component, and every component
compiles. -/
lemma frontRootSumSer_e (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumSer Fc n a es N = some b) :
    b = false ∧ ∃ j, j < n ∧
      frontRootCSer Fc n j (rspE a es []) a (es.getD j (EE.cst 0)) N = some false ∧
      ∃ m, (rspE a es []).nodesOf.length = m + 1 ∧ ∀ i < n,
        (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
          (es.getD i (EE.cst 0))).isSome = true := by
  unfold frontRootSumSer at hb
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

/-- **What an answer of `frontRootSumSer` certifies about `a`** (the data of
`frontRootSumX_data`). -/
lemma frontRootSumSer_data (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumSer Fc n a es N = some b) :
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
  obtain ⟨-, j, hjn, hbj, -⟩ := frontRootSumSer_e n a es N b hb
  obtain ⟨m, qa, q1, hlen, -, hc, hqa, -, hd, hz, hsqc, hdegpos⟩ :=
    frontRootCSer_data n j (rspE a es []) a _ N false hbj
  exact ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, by omega⟩

/-- **Every answer of `frontRootSumSer` is correct**: an elementary `∑ⱼ eⱼ θʲ` has elementary
components (`kl_componentsW`), and one of them is not. -/
theorem frontRootSumSer_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (es : List EE) (N : ℕ) (b : Bool) (hb : frontRootSumSer Fc n a es N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  obtain ⟨rfl, j, hjn, hbj, m', hlen', hall⟩ := frontRootSumSer_e n a es N b hb
  have hsound1 := frontRootCSer_sound hmon hdeg n j (rspE a es []) a _ N false hbj T hn θ hθ hgen
  obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
    frontRootCSer_data n j (rspE a es []) a _ N false hbj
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
lemma frontRootAutoSer_split (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (n : ℕ)
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoSer Fc n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE Fc T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumSer_data n a (s.splitN n a) N b hb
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

/-- **Every answer of `frontRootAutoSer` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ s` is elementary iff the
answer is `true`. -/
theorem frontRootAutoSer_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoSer Fc n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rapE n a s []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rapE n a s []).nodesOf θ s) ↔ b = true := by
  rw [frontRootAutoSer_split hmon hdeg n a s N b hb T hn θ hθ]
  exact frontRootSumSer_sound hmon hdeg n a _ N b hb T hn θ hθ hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, the negative side**: the
tower of the nodes (`towerOK`), then `frontRootAutoSer` (the components `eⱼ θʲ`, `j ≥ 1`, by the
coefficient criterion). -/
def runRootSer (n : ℕ) (a e : UE) (N : ℕ) : Option Bool :=
  if 0 < n then
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then frontRootAutoSer (lineC [0, -1]) n ae s N
      else none
  else none

/-- **Every answer of `runRootSer` is the decision.** -/
theorem runRootSer_spec (n : ℕ) (a e : UE) (N : ℕ) (ans : Bool)
    (h : runRootSer n a e N = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootSer at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  exact (frontRootAutoSer_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s N ans h T hTn
    _ hθ hgen).symm

/-- **One root over a tower, the negative side** (the tower in the parsed order). -/
def uDecideKumST (N : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] => runRootSer n a e N
  | _ => none

theorem uDecideKumST_ok (N : ℕ) : UOK (uDecideKumST N) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideKumST at h
  split at h
  · exact runRootSer_spec _ _ e N ans h hC x ρ hx hR hG
  · cases h

/-- (a213) **The radicand with the outer nodes in front** (untrusted: checked by `swapRun`): the
exponentials and logarithms of `e` that are not nodes of the radicand `a` and do not contain
one, added to `expLast a` as terms `0 · u`. The tower read from this radicand has them below the
exponential of the radicand, which is then on top (`log x/(√(eˣ + 1) + 2)`, survey161 `g017`). -/
def outFirst (a e : UE) : UE :=
  ((e.nodes.eraseDups.filter fun u ↦ u.isExpLog && !decide (u ∈ a.nodes) &&
      !(a.nodes.any fun v ↦ decide (v ∈ u.nodes))).foldr
    (fun u acc ↦ UE.add (.mul (.cst 0) u) acc) (expLast a))

/-- `expLast` does not change the value: it only commutes sums and products. -/
lemma expLast_val {F : Type*} [Field F] (x : F) (ρ : UE → F) :
    ∀ a : UE, UE.val x ρ (expLast a) = UE.val x ρ a
  | .add a b => by
    unfold expLast
    split_ifs
    · simp only [UE.val]; rw [expLast_val x ρ a, expLast_val x ρ b, add_comm]
    · simp only [UE.val]; rw [expLast_val x ρ a, expLast_val x ρ b]
  | .mul a b => by
    unfold expLast
    split_ifs
    · simp only [UE.val]; rw [expLast_val x ρ a, expLast_val x ρ b, mul_comm]
    · simp only [UE.val]; rw [expLast_val x ρ a, expLast_val x ρ b]
  | .neg a => by unfold expLast; simp only [UE.val]; rw [expLast_val x ρ a]
  | .inv a => by unfold expLast; simp only [UE.val]; rw [expLast_val x ρ a]
  | .x => by simp [expLast]
  | .cst _ => by simp [expLast]
  | .root _ _ => by simp [expLast]
  | .exp _ => by simp [expLast]
  | .log _ => by simp [expLast]
  | .atan _ => by simp [expLast]

/-- `outFirst` does not change the value: it adds terms `0 · u`. -/
lemma outFirst_val {F : Type*} [Field F] (x : F) (ρ : UE → F) (a e : UE) :
    UE.val x ρ (outFirst a e) = UE.val x ρ a := by
  have h : ∀ (L : List UE) (b : UE),
      UE.val x ρ (L.foldr (fun u acc ↦ UE.add (.mul (.cst 0) u) acc) b) = UE.val x ρ b := by
    intro L b
    induction L with
    | nil => rfl
    | cons u L ih => simp only [List.foldr_cons, UE.val, ih, Rat.cast_zero, zero_mul, zero_add]
  unfold outFirst
  rw [h, expLast_val]

/-- (a213) **`swapRun` without its zero test**, for a rewriting of the radicand whose value is
the same by construction (`expLast_val`, `outFirst_val`): the zero test of `swapRun` in normal
forms took most of the time of the route over three levels. -/
def swapRunV (D : UE → Option Bool) (n : ℕ) (a a' e : UE) : Option Bool :=
  if decide (UE.root n a ∈ e.nodes) && decide (UE.root n a' ∉ e.nodes) &&
      a'.nodes.all (fun m ↦ decide (m ∈ e.nodes)) &&
      decide (UE.root n a' ∈ (UE.subR (.root n a) (.root n a') e).nodes) &&
      e.nodes.all (fun m ↦ decide (m = .root n a) ||
        decide (m ∈ (UE.subR (.root n a) (.root n a') e).nodes)) then
    D (UE.subR (.root n a) (.root n a') e)
  else none

set_option maxHeartbeats 1600000 in
-- the realization and the generation (`swap_core` with the equality of the values given)
/-- **`swapRunV` is correct** for every correct decider `D` and every `a'` with the value of
`a`. -/
theorem swapRunV_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (a a' : UE)
    (hval : ∀ (F : Type) [Field F] (x : F) (ρ : UE → F), UE.val x ρ a = UE.val x ρ a') :
    UOK (swapRunV D n a a') := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold swapRunV at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hg
  obtain ⟨⟨⟨⟨hr, hr'⟩, ha'⟩, hrE⟩, hall⟩ := hg
  classical
  set r : UE := UE.root n a with hrdef
  set r' : UE := UE.root n a' with hr'def
  set eh := UE.subR r r' e with hehdef
  set ρ' : UE → F := fun m ↦ if m = r' then ρ r else ρ m with hρ'
  have hnod : ∀ m ∈ e.nodes, ρ' m = (RingHom.id F) (ρ m) := fun m hm ↦ by
    have hm' : m ≠ r' := fun h' ↦ hr' (h' ▸ hm)
    simp [hρ', hm']
  have hρr' : ρ' r' = ρ r := by simp [hρ']
  have hva : UE.val x ρ' a' = UE.val x ρ a' :=
    UE.val_hom (RingHom.id F) x ρ ρ' a' fun m hm ↦ hnod m (ha' m hm)
  have haa : UE.val x ρ a = UE.val x ρ a' := hval F x ρ
  have hRh : Realizes x ρ' eh := by
    have := UE.realizes_hom (RingHom.id F) (fun _ ↦ rfl) x ρ ρ' e eh hR hnod fun m hm ↦ by
      rcases UE.nodes_subR r r' e m hm with h' | h'
      · exact Or.inl h'
      · simp only [hr'def, UE.nodes, List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | h'
        · exact Or.inl (ha' m h')
        · refine Or.inr ⟨n, a', h', ?_⟩
          change ρ' r' ^ n = UE.val x ρ' a'
          rw [hρr', hR.1 n a hr, haa, hva]
    exact this
  have hvale : UE.val x ρ' eh = UE.val x ρ e :=
    UE.val_subR (RingHom.id F) x ρ ρ' r r' (by change ρ' r' = ρ r; exact hρr') e
      fun m hm _ ↦ hnod m hm
  have hGh : Gen K x ρ' eh := by
    intro z
    have hle : IntermediateField.adjoin K (insert x (ρ '' {t | t ∈ e.nodes})) ≤
        IntermediateField.adjoin K (insert x (ρ' '' {t | t ∈ eh.nodes})) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨m, hm, rfl⟩)
      · rw [hw]; exact IntermediateField.subset_adjoin _ _ (Or.inl rfl)
      · rcases hall m hm with hmr | hm'
        · rw [hmr, ← hρr']
          exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨r', hrE, rfl⟩)
        · rw [show ρ m = ρ' m from (hnod m hm).symm]
          exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨m, hm', rfl⟩)
    exact hle (hG z)
  have key := hD eh ans h K F hC hconst x ρ' hx hRh hGh
  rw [key, hvale]

/-- **The decision with the exponentials of the radicand last**, by `swapRunV` (`swapE` without
the zero test). -/
def swapEV (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    if hasExpN a && hasLogN a && expLast a != a then swapRunV D n a (expLast a) e else none
  | _ => none

theorem swapEV_ok (D : UE → Option Bool) (hD : UOK D) : UOK (swapEV D) := by
  intro e ans h
  unfold swapEV at h
  split at h
  · rename_i n a _
    split_ifs at h
    exact swapRunV_ok D hD n a (expLast a)
      (fun F _ x ρ ↦ (expLast_val x ρ a).symm) e ans h
  · cases h

/-- **The decision with the outer nodes below the radicand**: one root node `root n a` whose
radicand has an exponential, rewritten by `outFirst` when that differs from `expLast a`. -/
def swapOut (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    if hasExpN a && outFirst a e != expLast a then swapRunV D n a (outFirst a e) e else none
  | _ => none

theorem swapOut_ok (D : UE → Option Bool) (hD : UOK D) : UOK (swapOut D) := by
  intro e ans h
  unfold swapOut at h
  split at h
  · rename_i n a _
    split_ifs at h
    exact swapRunV_ok D hD n a (outFirst a e)
      (fun F _ x ρ ↦ (outFirst_val x ρ a e).symm) e ans h
  · cases h

/-- (a213) **Is the top of the tower of the parsed order an exponential?** (untrusted gate: over
a logarithm on top the criteria of `frontRootAutoSer` give `none`, after the compilation of every
component). -/
def topExpU (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    match toEEt a, toSEr (.root n a) e with
    | some ae, some s =>
      let E := rspE ae (s.splitN n ae) []
      match E.nodesOf.length with
      | 0 => false
      | m + 1 =>
        match ksOf (lineC [0, -1]) E m with
        | .exp _ => true
        | .prim _ => false
    | _, _ => false
  | _ => false

/-- `uDecideKumST` behind the gate `topExpU`. -/
def uDecideKumSG (N : ℕ) (e : UE) : Option Bool :=
  if topExpU e then uDecideKumST N e else none

theorem uDecideKumSG_ok (N : ℕ) : UOK (uDecideKumSG N) := by
  intro e ans h
  unfold uDecideKumSG at h
  split_ifs at h
  exact uDecideKumST_ok N e ans h

/-- **The Kummer case over a tower, negative side**: `uDecideKumST` in the parsed order, then
with the exponentials of the radicand last (`swapE`: the exponential on top of the tower). -/
def uDecideKumSX (N : ℕ) (e : UE) : Option Bool :=
  match uDecideKumSG N e with
  | some b => some b
  | none =>
    match swapEV (uDecideKumSG N) e with
    | some b => some b
    | none => swapOut (uDecideKumSG N) e

theorem uDecideKumSX_ok (N : ℕ) : UOK (uDecideKumSX N) := by
  intro e ans h
  unfold uDecideKumSX at h
  split at h
  · rename_i b hb
    obtain rfl := Option.some.inj h
    exact uDecideKumSG_ok N e b hb
  · split at h
    · rename_i b hb
      obtain rfl := Option.some.inj h
      exact swapEV_ok (uDecideKumSG N) (uDecideKumSG_ok N) e b hb
    · exact swapOut_ok (uDecideKumSG N) (uDecideKumSG_ok N) e ans h

/-- **`uDecideKumSX` is correct** (the shape of `uDecideS_spec`): whenever it answers, the answer
is the decision of the elementary integrability of the value of `e`, in every differential field
realizing the nodes of `e` and generated by them over its constants. -/
theorem uDecideKumSX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumSX N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideKumSX_ok N e ans h Kc E hC hconst x ρ hx hR hG

/-- **The same after the reading `w = x^(1/k)`** (`uDecideRtG`: `x = wᵏ`, the derivation
`k w^{k−1} d/dx`), for the orders `k` of the nodes `root(x, k)`: the tower over `ℚ(x)` with a root
of `x` becomes a tower over `ℚ(w)` (survey161 `g017`: `∛(e^{√x} eˣ + 1)` beside `log(√x + 2)`). -/
def uDecideKumSR (N : ℕ) (e : UE) : Option Bool :=
  (rtXOrders e).findSome? fun k ↦ uDecideRtG (uDecideKumSX N) k e

/-- **`uDecideKumSR` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKumSR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumSR N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideKumSR at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  exact uDecideRtG_spec (uDecideKumSX N)
    (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideKumSX_ok N e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG')
    k e ans hk hC hconst x ρ hx hR hG

theorem uDecideKumSR_ok (N : ℕ) : UOK (uDecideKumSR N) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKumSR_spec N e ans h hC hc x ρ hx hR hG

end Uni
