import RischTragerBronstein.Mixed.KumPeel
import RischTragerBronstein.Mixed.KumTower

/-!
# A radical of any order over a tower of exponentials and logarithms: both answers (a187)

The setting of `Mixed/KumTower.lean` (a182): `θⁿ = A(t)` over a tower of exponentials and
logarithms of any height, `A ∈ Fₘ[t]` squarefree of positive degree, the integrand
`∑_{j<n} eⱼ θʲ`. Here every component is **decided**, and the answer is the conjunction
(`kl_componentsW`: the components decouple):

* `j = 0` (`frontRoot0K`): `∫ e₀` over the tower by `elM` (either answer);
* `j ≥ 1` (`frontRootEK`): the top level an exponential, `deg A` prime to `n`, `A(0) ≠ 0`,
  `gcd(j, n) = 1`, `eⱼ = B/(tᵏ Aˡ)` with `B ∈ Fₘ[t]` of **any degree**, and `A(0)` not a constant
  times an `n`-th power in `Fₘ`: the Risch equation `y′ + (j/n)(A′/A) y = B/(tᵏ Aˡ)` decided by
  `krAuto` (`Mixed/KumPeel.lean`: a certificate `y₀` proposed by untrusted code, checked exactly;
  the residual is `0`, or has no solution by the degree lemma or by the equation of its top
  coefficient one level down). **Elementary** when every equation has a solution
  (`(eˣ + 1/x)/(eˣ + log x)^{2/3}`), not elementary otherwise (`e^{2x}/(eˣ + log x)^{2/3}`,
  `1/(eˣ + log x)^{4/3}`: `deg B > deg A` or `l ≥ 2`, outside the degree lemma of a182).

Statements: `frontRootEK_sound`, `frontRoot0K_sound`, `frontRootCK_sound`,
`frontRootSumK_sound`, `frontRootAutoK_sound`; `Uni.runRootK_spec`, `Uni.uDecideKumK_ok`,
**`Uni.uDecideKumK_spec`** (the shape of `uDecideS_spec`), `Uni.uDecideKumKR_spec` (after the
reading `w = x^(1/k)`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The front end for `∫ e₁ θʲ`, `θⁿ = a`**, below an exponential: the reading of
`frontRootENeg` with `krAuto` in place of `krNeg` (either answer, `B` of any degree). -/
def frontRootEK (n j : ℕ) (E a e1 : EE) : Option Bool :=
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
      -- a component that is zero
      if (MO Fc K (m + 1)).isZero q1 then some true else
      let sA := stripG O A q1.2.length q1.2
      match K m with
      | .exp g =>
        let st := stripG O (tX Fc K m) sA.1.length sA.1
        if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
        -- the numerator in lowest terms against `A` (`SE.splitN` gives `θ⁻² = A θ/A²`)
        let sB := stripG O A (sA.2 - 1) (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero))))
        if sA.2 < sB.2 then none else
        krAuto Fc K lv m n j g A sB.1 st.2 (sA.2 - sB.2)
      | .prim _ => none
    | _, _ => none

/-- **The front end for the component `e₀`** (without `θ`), the top level of either kind and `A`
squarefree of positive degree: the answer of `elM` (the decision over the tower, bound `N`). -/
def frontRoot0K (n : ℕ) (E a e0 : EE) (N : ℕ) : Option Bool :=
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
      elM Fc K lv (m + 1) f0 N
    | _, _ => none

/-- **The front end for the component `eⱼ θʲ`**: `frontRoot0K` for `j = 0`,
`frontRootEK` for `j ≥ 1`. -/
def frontRootCK (n j : ℕ) (E a e : EE) (N : ℕ) : Option Bool :=
  if j = 0 then frontRoot0K Fc n E a e N else frontRootEK Fc n j E a e

/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`**: every component decided by `frontRootCK`; the
answer is their conjunction. -/
def frontRootSumK (n : ℕ) (a : EE) (es : List EE) (N : ℕ) : Option Bool :=
  if n = 0 then none else
    (allSomeL ((List.range n).map fun j ↦
      frontRootCK Fc n j (rspE a es []) a (es.getD j (EE.cst 0)) N)).map fun bs ↦ bs.all id

/-- **The front end for `∫ s`**, `s` rational in `θ`, `θⁿ = a`. -/
def frontRootAutoK (n : ℕ) (a : EE) (s : SE) (N : ℕ) : Option Bool :=
  frontRootSumK Fc n a (s.splitN n a) N

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **What an answer of `frontRootEK` certifies about its data.** -/
lemma frontRootEK_data (n j : ℕ) (E a e1 : EE) (b : Bool)
    (hb : frontRootEK Fc n j E a e1 = some b) :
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
  unfold frontRootEK at hb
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

/-- **Every answer of `frontRootEK` is correct.** -/
theorem frontRootEK_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (b : Bool) (hb : frontRootEK Fc n j E a e1 = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootEK at hb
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
  by_cases hz0 : (MO Fc (ksOf Fc E) (m + 1)).isZero q1 = true
  · rw [if_pos hz0] at hb
    obtain rfl := (Option.some.inj hb).symm
    have h0 := ((T.MP (m + 1) hTr).isZero_iff _).mp hz0
    have h0' : T.ev (m + 1) q1 = 0 := by rw [← T.sem_MP (m + 1) hTr, h0]; rfl
    rw [← hv1, h0', zero_mul]
    simpa using hasElementaryIntegral_of_deriv (0 : L)
  rw [if_neg hz0] at hb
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
    have hdec := T.krAuto_correct hmon hdeg m hn hc hkg n j A hsqc hdegpos hcop θ hθA hgen _ _ _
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

/-- **What an answer of `frontRoot0K` certifies about its data.** -/
lemma frontRoot0K_data (n : ℕ) (E a e1 : EE) (N : ℕ) (b : Bool)
    (hb : frontRoot0K Fc n E a e1 N = some b) :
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
  unfold frontRoot0K at hb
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

/-- **Every answer of `frontRoot0K` is correct**: the field of `θ` is algebraic over the tower,
so `∫ e₀` is elementary there iff it is over the tower (`hasElementaryIntegral_isAlgebraic_iff`),
which `elM` decides (`elM_sound`). -/
theorem frontRoot0K_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) (E a e0 : EE) (N : ℕ) (b : Bool) (hb : frontRoot0K Fc n E a e0 N = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e0) ↔ b = true := by
  classical
  unfold frontRoot0K at hb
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
  have hb0 : elM Fc (ksOf Fc E) (lvOf Fc E) (m + 1) f0 N = some b := hb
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
  have hs0 := elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen f0 N b hb0
  have hT'v : algebraMap (T.F (m + 1)) L (T'.ev (m + 1) f0) = T.ev (m + 1) f0 :=
    hT'ev (m + 1) le_rfl f0
  rw [← hv0, ← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
  exact hs0.1

/-- **What an answer of `frontRootCK` certifies about its data.** -/
lemma frontRootCK_data (n j : ℕ) (E a e1 : EE) (N : ℕ) (b : Bool)
    (hb : frontRootCK Fc n j E a e1 N = some b) :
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
  unfold frontRootCK at hb
  split_ifs at hb with hj
  · exact frontRoot0K_data n E a e1 N b hb
  · exact frontRootEK_data n j E a e1 b hb

/-- **Every answer of `frontRootCK` is correct.** -/
theorem frontRootCK_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (N : ℕ) (b : Bool) (hb : frontRootCK Fc n j E a e1 N = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  unfold frontRootCK at hb
  split_ifs at hb with hj
  · subst hj
    rw [pow_zero, mul_one]
    exact frontRoot0K_sound hmon hdeg n E a e1 N b hb T hn θ hθ hgen
  · exact frontRootEK_sound hmon hdeg n j E a e1 b hb T hn θ hθ hgen

/-- The answers behind an answer of `frontRootSumK`: one for each component. -/
lemma frontRootSumK_e (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumK Fc n a es N = some b) :
    ∃ bs : List Bool, 0 < n ∧ bs.length = n ∧ b = bs.all id ∧ ∀ j < n,
      frontRootCK Fc n j (rspE a es []) a (es.getD j (EE.cst 0)) N = some (bs.getD j false) := by
  unfold frontRootSumK at hb
  split_ifs at hb with hn
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨hbl, hbget⟩ := allSomeL_spec false _ bs hbs
  simp only [List.length_map, List.length_range] at hbl hbget
  refine ⟨bs, Nat.pos_of_ne_zero hn, hbl, rfl, fun j hj ↦ ?_⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_range hj] using hbget j hj

/-- **What an answer of `frontRootSumK` certifies about `a`** (the data of
`frontRootSumX_data`). -/
lemma frontRootSumK_data (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumK Fc n a es N = some b) :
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
  obtain ⟨bs, hn0, -, -, hbj⟩ := frontRootSumK_e n a es N b hb
  obtain ⟨m, qa, q1, hlen, -, hc, hqa, -, hd, hz, hsqc, hdegpos⟩ :=
    frontRootCK_data n 0 (rspE a es []) a _ N _ (hbj 0 hn0)
  exact ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩

/-- **Every answer of `frontRootSumK` is correct**: `∑ⱼ eⱼ θʲ` has an elementary integral iff
every component has one (`kl_componentsW`), and each component is decided. -/
theorem frontRootSumK_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (es : List EE) (N : ℕ) (b : Bool) (hb : frontRootSumK Fc n a es N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  obtain ⟨bs, hn0, hbl, rfl, hbj⟩ := frontRootSumK_e n a es N b hb
  have hsound : ∀ j < n, (HasElementaryIntegral
      (evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bs.getD j false = true) := fun j hj ↦
    frontRootCK_sound hmon hdeg n j (rspE a es []) a _ N _ (hbj j hj) T hn θ hθ hgen
  obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
    frontRootCK_data n 0 (rspE a es []) a _ N _ (hbj 0 hn0)
  have hall : ∀ i < n, (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
      (es.getD i (EE.cst 0))).isSome = true := by
    intro i hi
    obtain ⟨m', qa', q1', hlen', -, -, -, hq1', -⟩ :=
      frontRootCK_data n i (rspE a es []) a _ N _ (hbj i hi)
    obtain rfl : m' = m := by omega
    rw [hq1']; rfl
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
  rw [all_id_iff, hbl]
  constructor
  · intro hf j hj
    have hf' : HasElementaryIntegral (∑ i ∈ Finset.range n, T.ev (m + 1) (cs i) * θ ^ i) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hcsv i (Finset.mem_range.mp hi)]]
      exact hf
    have hcomp := T.kl_componentsW hmon hdeg m hn hc _ n hn0 hsqc hdegpos θ hθA hgen cs hf'
    have hcj := hcomp j hj
    rw [hcsv j hj] at hcj
    exact (hsound j hj).mp hcj
  · intro hall'
    exact HasElementaryIntegral.sum _ _ fun j hjm ↦
      (hsound j (Finset.mem_range.mp hjm)).mpr (hall' j (Finset.mem_range.mp hjm))

/-- The splitting `s = ∑ⱼ eⱼ θʲ` is correct for every realization (as `frontRootAutoX_split`). -/
lemma frontRootAutoK_split (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (n : ℕ)
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoK Fc n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE Fc T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumK_data n a (s.splitN n a) N b hb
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

/-- **Every answer of `frontRootAutoK` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ s` is elementary iff the
answer is `true`. -/
theorem frontRootAutoK_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoK Fc n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rapE n a s []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rapE n a s []).nodesOf θ s) ↔ b = true := by
  rw [frontRootAutoK_split hmon hdeg n a s N b hb T hn θ hθ]
  exact frontRootSumK_sound hmon hdeg n a _ N b hb T hn θ hθ hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, both answers**: the tower of
the nodes (`towerOK`), then `frontRootAutoK` (the component without the root by `elM` at the
bound `N`, the others by their Risch equations on reduced codes). -/
def runRootK (n : ℕ) (a e : UE) (N : ℕ) : Option Bool :=
  if 0 < n then
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then frontRootAutoK (lineC [0, -1]) n ae s N
      else none
  else none

/-- **Every answer of `runRootK` is the decision.** -/
theorem runRootK_spec (n : ℕ) (a e : UE) (N : ℕ) (ans : Bool)
    (h : runRootK n a e N = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootK at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  exact (frontRootAutoK_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s N ans h T hTn
    _ hθ hgen).symm

/-- **One root over a tower, both answers** (the tower in the parsed order). -/
def uDecideKumKT (N : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] => runRootK n a e N
  | _ => none

theorem uDecideKumKT_ok (N : ℕ) : UOK (uDecideKumKT N) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideKumKT at h
  split at h
  · exact runRootK_spec _ _ e N ans h hC x ρ hx hR hG
  · cases h

/-- **The Kummer case over a tower, the Risch equation on reduced codes**: `uDecideKumKT` in the
parsed order, then with the exponentials of the radicand last (`swapE`: the exponential on top of
the tower). -/
def uDecideKumK (N : ℕ) (e : UE) : Option Bool :=
  match uDecideKumKT N e with
  | some b => some b
  | none => swapE (uDecideKumKT N) e

theorem uDecideKumK_ok (N : ℕ) : UOK (uDecideKumK N) := by
  intro e ans h
  unfold uDecideKumK at h
  split at h
  · rename_i b hb
    obtain rfl := Option.some.inj h
    exact uDecideKumKT_ok N e b hb
  · exact swapE_ok (uDecideKumKT N) (uDecideKumKT_ok N) e ans h

/-- **`uDecideKumK` is correct** (the shape of `uDecideS_spec`): whenever it answers, the answer
is the decision of the elementary integrability of the value of `e`, in every differential field
realizing the nodes of `e` and generated by them over its constants. -/
theorem uDecideKumK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumK N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideKumK_ok N e ans h Kc E hC hconst x ρ hx hR hG

/-- **The same after the reading `w = x^(1/k)`** (`uDecideRtG`), for the orders `k` of the nodes
`root(x, k)`. -/
def uDecideKumKR (N : ℕ) (e : UE) : Option Bool :=
  (rtXOrders e).findSome? fun k ↦ uDecideRtG (uDecideKumK N) k e

/-- **`uDecideKumKR` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKumKR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumKR N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideKumKR at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  exact uDecideRtG_spec (uDecideKumK N)
    (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideKumK_ok N e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG')
    k e ans hk hC hconst x ρ hx hR hG

theorem uDecideKumKR_ok (N : ℕ) : UOK (uDecideKumKR N) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKumKR_spec N e ans h hC hc x ρ hx hR hG

/-- **The gate of the route in `rtb`** (untrusted; the decider is correct without it): exactly
one root, over at least two exponentials or logarithms. -/
def kumGateK (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root _ _] => decide (2 ≤ (e.nodes.eraseDups.filter fun s ↦ s.isExpLog).length)
  | _ => false

end Uni
