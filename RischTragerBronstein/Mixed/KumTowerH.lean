import RischTragerBronstein.Mixed.KumHerm
import RischTragerBronstein.Mixed.KumTowerS

/-!
# A radical of any order over a tower of exponentials and logarithms: the Hermite shift (a220)

The setting of `Mixed/KumTowerK.lean` (a187): `θⁿ = A(t)` over a tower of exponentials and
logarithms of any height, `A ∈ Fₘ[t]` squarefree of positive degree, the integrand
`∑_{j<n} eⱼ θʲ`; every component is decided and the answer is the conjunction
(`kl_componentsW`):

* every `j` (`frontRootEH`; `j = 0` included): the top level an exponential, `eⱼ = B/D` with
  **any** denominator,
  by `krHAuto` (`Mixed/KumHerm.lean`): a certificate `y = N/E` proposed by untrusted code and a
  shifted component `B₂/D₂` with `B/D − B₂/D₂ = y′ + (j/n)(A′/A) y` checked exactly;
  **elementary** when `B₂ = 0` (no condition on `gcd(n, deg A)`, on `gcd(j, n)`, on `A(0)`:
  `(y θʲ)′` is the component), **not elementary** when the shifted component has a simple pole
  at a moving `t = τ` with a non-constant residue (a213's `krPole_correct`: poles of any order
  at `τ`), or, `D = c tᵏ Aˡ` and `gcd(n, deg A) = 1`, by a187's `krCert` on the same proposal
  (`l ≤ cl`);
* `j = 0` without an answer of `frontRootEH`: a187's `frontRoot0K` (`elM` over the tower, bound
  `N`; left out when `N = 0`: it does not end in a reasonable time on some denominators);
* the components `j ≥ 1` first: when one of them is not elementary, the answer is "not
  elementary" without the component `j = 0` (`frontRootSumH`).

`Uni.kumGateH` is a gate for `rtb` (untrusted): one exponential, the radicand with `x` outside it.

Statements: `frontRootEH_sound`, `frontRootCH_sound`, `frontRootSumH_sound`,
`frontRootAutoH_sound`; `Uni.runRootH_spec`, `Uni.uDecideKumH_ok`, **`Uni.uDecideKumH_spec`**
(the shape of `uDecideS_spec`), `Uni.uDecideKumHR_spec` (after the reading `w = x^(1/k)`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- **The front end for `∫ e₁ θʲ`, `θⁿ = a`**, below an exponential: `e₁ = B/D` with any
denominator `D`, decided by `krHAuto` (a Hermite shift proposed and checked; either answer). No
condition on `gcd(n, deg A)`. `cl`: the largest order `l` of the pole at the zeros of `A` for
which a187's checker is called on a proposal with a non-zero residual. -/
def frontRootEH (cl n j : ℕ) (E a e1 : EE) : Option Bool :=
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
      | .exp g => krHAuto Fc K lv cl m n j g A q1.1 q1.2
      | .prim _ => none
    | _, _ => none

/-- **The front end for the component `eⱼ θʲ`**: `frontRootEH` (which is correct for `j = 0`
too); for `j = 0`, when it has no answer and `N ≠ 0`, `frontRoot0K` (`elM` over the tower with
the bound `N`, which does not end in a reasonable time on a denominator like
`(eˣ + log x − 8)³`: the caller passes `N = 0` to leave it out). -/
def frontRootCH (cl n j : ℕ) (E a e : EE) (N : ℕ) : Option Bool :=
  if j = 0 then
    match frontRootEH Fc cl n 0 E a e with
    | some b => some b
    | none => if N = 0 then none else frontRoot0K Fc n E a e N
  else frontRootEH Fc cl n j E a e

/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`**: the components `j ≥ 1` by `frontRootCH` first;
when one of them is not elementary (and every component compiles) the answer is `false`, without
the component `j = 0` (`elM` over the tower took 6 s on `log log x/(√(eˣ + 1) + 2)²`, refuted at
the pole in 0.9 s); when all are elementary, the answer is that of the component `j = 0`
(the conjunction of the components, `kl_componentsW`). -/
def frontRootSumH (cl n : ℕ) (a : EE) (es : List EE) (N : ℕ) : Option Bool :=
  if n = 0 then none else
  let rs : List (Option Bool) := (List.range n).map fun j ↦
    if j = 0 then none else frontRootCH Fc cl n j (rspE a es []) a (es.getD j (EE.cst 0)) N
  if rs.any (· == some false) then
    match (rspE a es []).nodesOf.length with
    | 0 => none
    | m + 1 =>
      if (List.range n).all fun j ↦
          (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
            (es.getD j (EE.cst 0))).isSome then some false
      else none
  else if !((List.range n).all fun j ↦ j == 0 || (rs.getD j none).isSome) then none
  else
    (allSomeL ((List.range n).map fun j ↦
      if j = 0 then frontRootCH Fc cl n 0 (rspE a es []) a (es.getD 0 (EE.cst 0)) N
      else rs.getD j none)).map fun bs ↦ bs.all id

/-- **The front end for `∫ s`**, `s` rational in `θ`, `θⁿ = a`. -/
def frontRootAutoH (cl n : ℕ) (a : EE) (s : SE) (N : ℕ) : Option Bool :=
  frontRootSumH Fc cl n a (s.splitN n a) N

universe u

variable {Fc} {ks : (m : ℕ) → KindC m} {cl : ℕ}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **What an answer of `frontRootEH` certifies about its data.** -/
lemma frontRootEH_data (n j : ℕ) (E a e1 : EE) (b : Bool)
    (hb : frontRootEH Fc cl n j E a e1 = some b) :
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
  unfold frontRootEH at hb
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

/-- **Every answer of `frontRootEH` is correct.** -/
theorem frontRootEH_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (b : Bool) (hb : frontRootEH Fc cl n j E a e1 = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootEH at hb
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
    have hdec := T.krHAuto_correct (lv := lvOf Fc E) hmon hdeg m hn hc hkg n j A hsqc hdegpos
      θ hθA hgen q1.1 q1.2 b cl hb
    rw [← hv1]
    exact hdec
  · cases hb

/-- **What an answer of `frontRootCH` certifies about its data.** -/
lemma frontRootCH_data (n j : ℕ) (E a e1 : EE) (N : ℕ) (b : Bool)
    (hb : frontRootCH Fc cl n j E a e1 N = some b) :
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
  unfold frontRootCH at hb
  by_cases hj : j = 0
  · rw [if_pos hj] at hb
    rcases h0 : frontRootEH Fc cl n 0 E a e1 with _ | b'
    · rw [h0] at hb
      dsimp only at hb
      by_cases hN : N = 0
      · rw [if_pos hN] at hb; cases hb
      · rw [if_neg hN] at hb
        exact frontRoot0K_data n E a e1 N b hb
    · exact frontRootEH_data n 0 E a e1 b' h0
  · rw [if_neg hj] at hb
    exact frontRootEH_data n j E a e1 b hb

/-- **Every answer of `frontRootCH` is correct.** -/
theorem frontRootCH_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n j : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (E a e1 : EE) (N : ℕ) (b : Bool) (hb : frontRootCH Fc cl n j E a e1 N = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ n = evE Fc T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE Fc T E.nodesOf e1 * θ ^ j) ↔ b = true := by
  unfold frontRootCH at hb
  by_cases hj : j = 0
  · rw [if_pos hj] at hb
    subst hj
    rcases h0 : frontRootEH Fc cl n 0 E a e1 with _ | b'
    · rw [h0] at hb
      dsimp only at hb
      by_cases hN : N = 0
      · rw [if_pos hN] at hb; cases hb
      · rw [if_neg hN] at hb
        rw [pow_zero, mul_one]
        exact frontRoot0K_sound hmon hdeg n E a e1 N b hb T hn θ hθ hgen
    · rw [h0] at hb
      obtain rfl : b' = b := Option.some.inj hb
      exact frontRootEH_sound hmon hdeg n 0 E a e1 b' h0 T hn θ hθ hgen
  · rw [if_neg hj] at hb
    exact frontRootEH_sound hmon hdeg n j E a e1 b hb T hn θ hθ hgen

/-- The answers behind an answer of `frontRootSumH`: `false` from one component `j`, every
component compiling; or one answer for each component. -/
lemma frontRootSumH_e (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumH Fc cl n a es N = some b) :
    (b = false ∧ ∃ j, j < n ∧
      frontRootCH Fc cl n j (rspE a es []) a (es.getD j (EE.cst 0)) N = some false ∧
      ∃ m, (rspE a es []).nodesOf.length = m + 1 ∧ ∀ i < n,
        (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
          (es.getD i (EE.cst 0))).isSome = true) ∨
    ∃ bs : List Bool, 0 < n ∧ bs.length = n ∧ b = bs.all id ∧ ∀ j < n,
      frontRootCH Fc cl n j (rspE a es []) a (es.getD j (EE.cst 0)) N = some (bs.getD j false) := by
  unfold frontRootSumH at hb
  dsimp only at hb
  split_ifs at hb with hn hany hgd
  · left
    revert hb
    rcases hl : (rspE a es []).nodesOf.length with _ | m
    · intro hb; cases hb
    dsimp only
    intro hb
    split_ifs at hb with hall
    obtain rfl := (Option.some.inj hb).symm
    simp only [List.any_eq_true, beq_iff_eq, List.mem_map, List.mem_range] at hany
    obtain ⟨_, ⟨j, hjn, rfl⟩, hj⟩ := hany
    split_ifs at hj with hj0
    simp only [List.all_eq_true, List.mem_range] at hall
    exact ⟨rfl, j, hjn, hj, m, rfl, hall⟩
  · right
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hbl, hbget⟩ := allSomeL_spec false _ bs hbs
    simp only [List.length_map, List.length_range] at hbl hbget
    refine ⟨bs, Nat.pos_of_ne_zero hn, hbl, rfl, fun j hj ↦ ?_⟩
    have h1 := hbget j hj
    by_cases hj0 : j = 0
    · subst hj0
      simpa [List.getD_eq_getElem?_getD, List.getElem?_range hj] using h1
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_range hj, hj0] using h1

/-- **What an answer of `frontRootSumH` certifies about `a`** (the data of
`frontRootSumX_data`). -/
lemma frontRootSumH_data (n : ℕ) (a : EE) (es : List EE) (N : ℕ) (b : Bool)
    (hb : frontRootSumH Fc cl n a es N = some b) :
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
  rcases frontRootSumH_e n a es N b hb with ⟨-, j, hjn, hbj, -⟩ | ⟨bs, hn0, -, -, hbj⟩
  · obtain ⟨m, qa, q1, hlen, -, hc, hqa, -, hd, hz, hsqc, hdegpos⟩ :=
      frontRootCH_data n j (rspE a es []) a _ N false hbj
    exact ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, by omega⟩
  · obtain ⟨m, qa, q1, hlen, -, hc, hqa, -, hd, hz, hsqc, hdegpos⟩ :=
      frontRootCH_data n 0 (rspE a es []) a _ N _ (hbj 0 hn0)
    exact ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩

/-- **Every answer of `frontRootSumH` is correct**: `∑ⱼ eⱼ θʲ` has an elementary integral iff
every component has one (`kl_componentsW`), and each component is decided. -/
theorem frontRootSumH_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (es : List EE) (N : ℕ) (b : Bool) (hb : frontRootSumH Fc cl n a es N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  rcases frontRootSumH_e n a es N b hb with
    ⟨rfl, j, hjn, hbj, m', hlen', hall⟩ | ⟨bs, hn0, hbl, rfl, hbj⟩
  · -- one component refuted
    have hsound1 := frontRootCH_sound hmon hdeg n j (rspE a es []) a _ N false hbj T hn θ hθ hgen
    obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
      frontRootCH_data n j (rspE a es []) a _ N false hbj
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
  · -- every component decided
    have hsound : ∀ j < n, (HasElementaryIntegral
        (evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
          bs.getD j false = true) := fun j hj ↦
      frontRootCH_sound hmon hdeg n j (rspE a es []) a _ N _ (hbj j hj) T hn θ hθ hgen
    obtain ⟨m, qa, q1, hlen, hsh, hc, hqa, hq1, hd, hz, hsqc, hdegpos⟩ :=
      frontRootCH_data n 0 (rspE a es []) a _ N _ (hbj 0 hn0)
    have hall : ∀ i < n, (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD i (EE.cst 0))).isSome = true := by
      intro i hi
      obtain ⟨m', qa', q1', hlen', -, -, -, hq1', -⟩ :=
        frontRootCH_data n i (rspE a es []) a _ N _ (hbj i hi)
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
lemma frontRootAutoH_split (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (n : ℕ)
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoH Fc cl n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE Fc T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootSumH_data n a (s.splitN n a) N b hb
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

/-- **Every answer of `frontRootAutoH` is correct**: for every realization `T` of the compiled
tower and every `n`-th root `θ` of `a` generating `L` over it, `∫ s` is elementary iff the
answer is `true`. -/
theorem frontRootAutoH_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (s : SE) (N : ℕ) (b : Bool) (hb : frontRootAutoH Fc cl n a s N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rapE n a s []).nodesOf.length) {θ}) :
    HasElementaryIntegral (evS T (rapE n a s []).nodesOf θ s) ↔ b = true := by
  rw [frontRootAutoH_split hmon hdeg n a s N b hb T hn θ hθ]
  exact frontRootSumH_sound hmon hdeg n a _ N b hb T hn θ hθ hgen

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, both answers**: the tower of
the nodes (`towerOK`), then `frontRootAutoH` (the component without the root by `elM` at the
bound `N`, the others by their Risch equations on reduced codes). -/
def runRootH (cl n : ℕ) (a e : UE) (N : ℕ) : Option Bool :=
  if 0 < n then
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then frontRootAutoH (lineC [0, -1]) cl n ae s N
      else none
  else none

/-- **Every answer of `runRootH` is the decision.** -/
theorem runRootH_spec {cl : ℕ} (n : ℕ) (a e : UE) (N : ℕ) (ans : Bool)
    (h : runRootH cl n a e N = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootH at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval]
  exact (frontRootAutoH_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s N ans h T hTn
    _ hθ hgen).symm

/-- `x` occurs outside the exponentials and logarithms. -/
def xOutU : UE → Bool
  | .x => true
  | .cst _ => false
  | .add a b => xOutU a || xOutU b
  | .mul a b => xOutU a || xOutU b
  | .neg a => xOutU a
  | .inv a => xOutU a
  | .root _ a => xOutU a
  | .exp _ => false
  | .log _ => false
  | .atan _ => false

/-- **A gate of the route in `rtb`** (untrusted; the decider is correct without it): exactly one
root, in a denominator, over exactly one exponential, the radicand containing the exponential
and `x` outside it (`∛(x + eˣ)`: the radicand mixes `x` with the monomial, item 7 of survey208;
the roots of polynomials in `exp(k x)` with constant coefficients are left to their routes). -/
def kumGateH (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] =>
    (match e.nodes.eraseDups.filter fun s ↦ s.isExpLog with
      | [.exp b] => decide (UE.exp b ∈ a.nodes) && xOutU a
      | _ => false) &&
      (invArgs e).any fun b ↦ decide (UE.root n a ∈ b.nodes)
  | _ => false

/-- **One root over a tower, both answers** (the tower in the parsed order). -/
def uDecideKumHT (cl N : ℕ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root n a] => runRootH cl n a e N
  | _ => none

theorem uDecideKumHT_ok (cl N : ℕ) : UOK (uDecideKumHT cl N) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uDecideKumHT at h
  split at h
  · exact runRootH_spec _ _ e N ans h hC x ρ hx hR hG
  · cases h

/-- `uDecideKumHT` behind the gate `topExpU` (an exponential on top of the tower in the parsed
order). -/
def uDecideKumHG (cl N : ℕ) (e : UE) : Option Bool :=
  if topExpU e then uDecideKumHT cl N e else none

theorem uDecideKumHG_ok (cl N : ℕ) : UOK (uDecideKumHG cl N) := by
  intro e ans h
  unfold uDecideKumHG at h
  split_ifs at h
  exact uDecideKumHT_ok cl N e ans h

/-- **The Kummer case over a tower by Hermite shifts**: `uDecideKumHT` in the parsed order, then
with the exponentials of the radicand last (`swapEV`), then with the nodes outside the radicand
first (`swapOut`): the exponential of the radicand on top of the tower. -/
def uDecideKumH (cl N : ℕ) (e : UE) : Option Bool :=
  match uDecideKumHG cl N e with
  | some b => some b
  | none =>
    match swapEV (uDecideKumHG cl N) e with
    | some b => some b
    | none => swapOut (uDecideKumHG cl N) e

theorem uDecideKumH_ok (cl N : ℕ) : UOK (uDecideKumH cl N) := by
  intro e ans h
  unfold uDecideKumH at h
  split at h
  · rename_i b hb
    obtain rfl := Option.some.inj h
    exact uDecideKumHG_ok cl N e b hb
  · split at h
    · rename_i b hb
      obtain rfl := Option.some.inj h
      exact swapEV_ok (uDecideKumHG cl N) (uDecideKumHG_ok cl N) e b hb
    · exact swapOut_ok (uDecideKumHG cl N) (uDecideKumHG_ok cl N) e ans h

/-- **`uDecideKumH` is correct** (the shape of `uDecideS_spec`): whenever it answers, the answer
is the decision of the elementary integrability of the value of `e`, in every differential field
realizing the nodes of `e` and generated by them over its constants. -/
theorem uDecideKumH_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (cl N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumH cl N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideKumH_ok cl N e ans h Kc E hC hconst x ρ hx hR hG

/-- **The same after the reading `w = x^(1/k)`** (`uDecideRtG`), for the orders `k` of the nodes
`root(x, k)`. -/
def uDecideKumHR (cl N : ℕ) (e : UE) : Option Bool :=
  (rtXOrders e).findSome? fun k ↦ uDecideRtG (uDecideKumH cl N) k e

/-- **`uDecideKumHR` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKumHR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (cl N : ℕ) (e : UE)
    (ans : Bool) (h : uDecideKumHR cl N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideKumHR at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  exact uDecideRtG_spec (uDecideKumH cl N)
    (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      uDecideKumH_ok cl N e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG')
    k e ans hk hC hconst x ρ hx hR hG

theorem uDecideKumHR_ok (cl N : ℕ) : UOK (uDecideKumHR cl N) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideKumHR_spec cl N e ans h hC hc x ρ hx hR hG

end Uni
