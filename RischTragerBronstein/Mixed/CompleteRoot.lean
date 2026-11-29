import RischTragerBronstein.Mixed.Complete
import RischTragerBronstein.Mixed.KRDecides
import RischTragerBronstein.Mixed.MTFinal
import RischTragerBronstein.Mixed.MTCanon

/-!
# Roots over a tower, total (no poles)

Missing lemma 1 of the README ("Where completeness stands") asks for
`∃ N, (runRootTowerX useP n a pls gss N e).isSome = true` on a decidable class. As stated it does
not follow from the library: in `runRootTowerX` the bound `N` only reaches `elM` (the part `e₀`);
the components `eⱼ θʲ` are decided by `krDecide`/`kyDecide` with the **fixed** primes
`[7, 13, …]`, bound `30`, residues `fun _ ↦ 2` and the certificates `searchCert`, while the
eventual-answer theorems (`kr_decided`, `ky_decided`) are about `krDecideL`/`kyDecideL` (local
torsion certificates `localCert`) at the primes below a growing bound `Bd` and at *some* residues
`rs`. With poles, moreover, `ky_decided` leaves the Mordell–Weil case open and the residue fields
are only known to exist (`ky_decided_linear`), and over a logarithm `kvDecide` has no
eventual-answer theorem.

This file proves the lemma **without poles**, for a new runner whose search argument controls all
the bounds:

* `frontRootNP Fc n a es rls N`: `∫ ∑_{j<n} eⱼ θʲ`, `θⁿ = a`, `a` compiling to a squarefree
  polynomial `A(t)` of degree prime to `n` in the top generator `t` (logarithm or exponential);
  `e₀` by `elM` at the bound `N`; a component `eⱼ` (`j ≥ 1`) over a logarithm by `kpDecideK`
  (denominator `c Aᵏ`), over an exponential by `krDecideL` (denominator `c tᵏ Aˡ`) at the primes
  below `N`, the bound `N` and the residues listed in `rls[j]`. `frontRootNP_sound`: every answer
  is correct.
* `chkNP`: the decidable checks of the run (shapes of `a` and of the denominators, `A(0) ≠ 0` and
  `gcd(j, n) = 1` over an exponential). **`frontRootNP_total`**: on `chkNP`, there are residues
  `rls` and a bound `N₀` from which `frontRootNP` answers (`kr_decided`'s `krDecideL_decides`,
  `elM_decides_any`, a realization by `MTower.exists_line`, and `redAtKF_congr`: the reductions
  only read the residues of `x, t₀, …, tₘ`, so finitely many residues suffice).
* On `UE`: `runRootNP n a rls N e` (`towerOK`, then `frontRootNP` on `SE.splitN`),
  `runRootNP_spec`; `clsNPAt n a e`; `runRootNP_total`: `∃ k, (runRootNPk n a k e).isSome` with
  `k` encoding `(rls, N)`; `decideNP` by `Nat.find`; `decideNP_spec`.
* `Problem.clsR`, `Problem.decideClassR`, **`Problem.decideClassR_spec`**: the class of
  `Mixed/Complete.lean` extended by one radical `ⁿ√a` over a tower of `exp`/`log` over `ℚ(x)`
  without poles (`x √(eˣ + 1)`, `∛(x + eˣ)`, `√(log x + x)`).
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT

/-! ### The reductions only read finitely many residues -/

lemma redKF_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (p : ℕ) [Fact p.Prime]
    (s0 : ZMod p) (rs rs' : ℕ → ZMod p) :
    ∀ m, (∀ j ≤ m, rs j = rs' j) → redKF Fc p s0 rs m = redKF Fc p s0 rs' m
  | 0, h => by simp only [redKF, h 0 le_rfl]
  | m + 1, h => by
    simp only [redKF]
    rw [redKF_congr Fc p s0 rs rs' m fun j hj ↦ h j (by omega), h (m + 1) le_rfl]

lemma redAtKF_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (m : ℕ)
    (rs rs' : ℕ → ℕ) (h : ∀ j ≤ m, rs j = rs' j) : redAtKF Fc m rs = redAtKF Fc m rs' := by
  funext p
  unfold redAtKF
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    rw [h 0 (Nat.zero_le _)]
    congr 1
    funext i
    exact redKF_congr Fc p _ _ _ m fun j hj ↦ by rw [h j hj]
  · rfl

lemma redAtNF_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (m n : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))] (rs rs' : ℕ → ℕ) (h : ∀ j ≤ m, rs j = rs' j) :
    redAtNF Fc m n rs = redAtNF Fc m n rs' := by
  funext p
  unfold redAtNF
  rw [redAtKF_congr Fc m rs rs' h]

lemma krDecideC_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]
    (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (m n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))] (A B : GPoly (LC m)) (kt l : ℕ)
    (cpf : CPoly (NFz Fc m n) → CertProv (NFz Fc m n)) (ps : List ℕ) (bound : ℕ)
    (rs rs' : ℕ → ℕ) (h : ∀ i ≤ m, rs i = rs' i) :
    krDecideC Fc ks lv m n j A B kt l cpf ps bound rs =
      krDecideC Fc ks lv m n j A B kt l cpf ps bound rs' := by
  unfold krDecideC krTorsC
  rw [redAtNF_congr Fc m n rs rs' h]

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-! ### One component without poles -/

/-- **The decision for one component `q₁ θʲ` without poles**: over a logarithm `kpDecideK`
(denominator `c Aᵏ`); over an exponential `krDecideL` (denominator `c tᵏ Aˡ`) at the primes below
`Bd`, the bound `Bd` and the residues `rl`. -/
def compNP (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))] (A : GPoly (LC m)) (q1 : LC (m + 1))
    (rl : List ℕ) (Bd : ℕ) : Option Bool :=
  match K m with
  | .prim _ => (denShape Fc m K A q1).map fun Bk ↦ kpDecideK Fc K lv m j n A Bk.1 Bk.2
  | .exp _ =>
    let O := MO Fc K m
    let sA := stripG O A q1.2.length q1.2
    let st := stripG O (tX Fc K m) sA.1.length sA.1
    if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
    krDecideL Fc K lv m n j A (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero)))) st.2 sA.2
      (primesBelow Bd) Bd (fun i ↦ rl.getD i 0)

/-- **The checks of `compNP`**: the shape of the denominator; over an exponential also
`1 < n`, `gcd(j, n) = 1` and `A(0) ≠ 0`. -/
def compChk (m : ℕ) (K : (m : ℕ) → KindC m) (n j : ℕ) (A : GPoly (LC m)) (q1 : LC (m + 1)) :
    Bool :=
  match K m with
  | .prim _ => (denShape Fc m K A q1).isSome
  | .exp _ =>
    let O := MO Fc K m
    let sA := stripG O A q1.2.length q1.2
    let st := stripG O (tX Fc K m) sA.1.length sA.1
    decide (degG O st.1 = 0) && !GPoly.isZero O st.1 && decide (1 < n) &&
      decide (Nat.Coprime j n) && !O.isZero (A.getD 0 O.zero)

universe u

variable {Fc} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `compNP` is correct.** -/
theorem compNP_spec (T : MTower Fc ks Cc L) (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK Fc m n)))] (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (rl : List ℕ) (Bd : ℕ) (b : Bool)
    (hb : compNP Fc m ks lv n j A q1 rl Bd = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  classical
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  unfold compNP at hb
  rcases hkk : ks m with η | g
  · simp only [hkk] at hb
    obtain ⟨Bk, hBk, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [denShape_spec T m hTm A q1 Bk hBk]
    exact T.kp_decides_pow hmon hdeg m hn hc hkk A n (by omega) hsqc hdegpos hcop θ hθ hgen j
      hj0 hjn Bk.1 Bk.2
  · simp only [hkk] at hb
    have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
      (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
    have hsA := stripG_spec (MO Fc ks m) (T.MP m hTm) A q1.2.length q1.2
    set sA := stripG (MO Fc ks m) A q1.2.length q1.2 with hsAdef
    have hq2 : T.evP m q1.2 = T.evP m A ^ sA.2 * T.evP m sA.1 := by
      rw [haev q1.2, hsA, map_mul, map_pow, ← haev, ← haev]
    set st := stripG (MO Fc ks m) (tX Fc ks m) sA.1.length sA.1 with hstdef
    by_cases hd3 : degG (MO Fc ks m) st.1 ≠ 0 ∨ GPoly.isZero (MO Fc ks m) st.1 = true
    · rw [if_pos hd3] at hb; cases hb
    rw [if_neg hd3] at hb
    push Not at hd3
    obtain ⟨hcv, hcne⟩ := evP_const T m hTm _ hd3.1 (by simpa using hd3.2)
    have hst := stripG_spec (MO Fc ks m) (T.MP m hTm) (tX Fc ks m) sA.1.length sA.1
    have hD1v : T.evP m sA.1 = T.ts m ^ st.2 * T.ev m (st.1.getD 0 (MO Fc ks m).zero) := by
      rw [haev sA.1, hst, map_mul, map_pow, T.toPoly_tX m hTm, aeval_X, ← haev, hcv]
    have hden : T.evP m (kxDen Fc ks m A st.2 sA.2 []) = T.ts m ^ st.2 * T.evP m A ^ sA.2 := by
      simp only [kxDen, haev (GPoly.mul _ _ _), GPoly.toPoly_mul, map_mul, ← haev,
        T.evP_monoG m hTm, T.evP_powG m hTm]
      rw [show prodLinG Fc ks m [] = [(MO Fc ks m).one] from rfl, evP_single Fc T m,
        T.ev_one_code m hTm, mul_one]
    have hscale := ev_pair_scale T m hTm q1 (kxDen Fc ks m A st.2 sA.2 []) _ hcne (by
      rw [hq2, hD1v, hden]; ring)
    rw [hscale]
    rw [show ∀ (B Dn : GPoly (LC m)), T.ev (m + 1) ((B, Dn) : LC (m + 1)) =
      T.evP m B / T.evP m Dn from fun _ _ ↦ rfl, hden]
    exact T.krDecideC_correct hmon hdeg m hn hc hkk n j A hsqc hdegpos hcop θ hθ hgen _ _ _
      (primesBelow Bd) Bd _ _ b hb

/-- **`compNP` answers on its checks**, at suitable residues and every large bound (in any
realization of the tower; `krDecideL_decides`). -/
theorem compNP_total (T : MTower Fc ks Cc L) (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true)
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK Fc m n)))] (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (q1 : LC (m + 1)) (hchk : compChk Fc m ks n j A q1 = true) :
    ∃ rl : List ℕ, ∃ B0, ∀ Bd, B0 ≤ Bd → (compNP Fc m ks lv n j A q1 rl Bd).isSome = true := by
  classical
  unfold compChk at hchk
  unfold compNP
  rcases hkk : ks m with η | g
  · simp only [hkk] at hchk ⊢
    refine ⟨[], 0, fun Bd _ ↦ ?_⟩
    obtain ⟨Bk, hBk⟩ := Option.isSome_iff_exists.mp hchk
    rw [hBk]; rfl
  · simp only [hkk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk ⊢
    obtain ⟨⟨⟨⟨hd0, hz⟩, hn1⟩, hjc⟩, ha0⟩ := hchk
    obtain ⟨rs, B0, h⟩ := T.krDecideL_decides hmon hdeg m hn hc n j A hsqc hdegpos hcop _ _ _
      hn1 hj0 hjn hjc ha0
    refine ⟨(List.range (m + 1)).map rs, B0, fun Bd hBd ↦ ?_⟩
    rw [if_neg (by push Not; exact ⟨hd0, by simpa using hz⟩)]
    unfold krDecideL
    rw [krDecideC_congr Fc ks lv m n j A _ _ _ _ _ _
      (fun i ↦ ((List.range (m + 1)).map rs).getD i 0) rs (fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp)]
    exact h Bd hBd

/-! ### The front end without poles -/

section Front

variable (Fc) in
/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`, `θⁿ = a`, without poles**, over a logarithm or an
exponential: `e₀` by `elM` at the bound `N`, the components by `compNP` with the residues
`rls[j]` and the bound `N`. -/
def frontRootNP (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))] (a : EE) (es : List EE)
    (rls : List (List ℕ)) (N : ℕ) : Option Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let E := rspE a es []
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
        match comp Fc E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compNP Fc m K lv n j A q (rls.getD j []) N
        | none => none
      match elM Fc K lv (m + 1) f0 N,
        allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with
      | some b0, some bs => some (b0 && bs.all id)
      | _, _ => none
    | _, _ => none

variable (Fc) in
/-- **The checks of `frontRootNP`** (a Boolean function of the input, no decision run). -/
def chkNP (n : ℕ) (a : EE) (es : List EE) : Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => false
  | m + 1 =>
    let E := rspE a es []
    let K := ksOf Fc E
    let lv := lvOf Fc E
    let O := MO Fc K m
    curveShape Fc && certC Fc K lv (m + 1) &&
    match comp Fc E.nodesOf K (m + 1) a, comp Fc E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some _ =>
      decide (degG O qa.2 = 0) && !GPoly.isZero O qa.2 &&
        GPoly.squarefreeCheck O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) &&
        decide (degG O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) ≠ 0) &&
        decide (Nat.gcd n (degG O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero))))) = 1) &&
        decide (n ≠ 0) && decide (es.length ≤ n) &&
        (List.range n).all fun j ↦ decide (j = 0) ||
          match comp Fc E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
          | some q => compChk Fc m K n j (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) q
          | none => false
    | _, _ => false

/-- **What an answer of `frontRootNP` certifies about `a`.** -/
lemma frontRootNP_data (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (es : List EE) (rls : List (List ℕ)) (N : ℕ) (b : Bool)
    (hb : frontRootNP Fc n a es rls N = some b) :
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
  classical
  unfold frontRootNP at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es []))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m)
      (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
        (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero))))) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero)))) = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es [])) m)
        (qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul ((MO Fc (ksOf Fc (rspE a es [])) m).inv
          (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero))))) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, -, hn0, -⟩ := hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hsq,
    Nat.pos_of_ne_zero hdegpos, Nat.pos_of_ne_zero hn0⟩

/-- **Every answer of `frontRootNP` is correct**: for every realization `T` of the compiled tower
and every `n`-th root `θ` of `a` generating `L` over it, `∫ ∑_{j<n} eⱼ θʲ` is elementary iff the
answer is `true`. -/
theorem frontRootNP_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))]
    (a : EE) (es : List EE) (rls : List (List ℕ)) (N : ℕ) (b : Bool)
    (hb : frontRootNP Fc n a es rls N = some b)
    (T : MTower Fc (ksOf Fc (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootNP at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es []))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (rspE a es [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  have hva := comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr a qa hqa
  by_cases hd1 : degG (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO Fc (ksOf Fc (rspE a es [])) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO Fc (ksOf Fc (rspE a es [])) m).mul
    ((MO Fc (ksOf Fc (rspE a es [])) m).inv
      (qa.2.getD 0 (MO Fc (ksOf Fc (rspE a es [])) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m) A) = true ∨
      degG (MO Fc (ksOf Fc (rspE a es [])) m) A = 0 ∨
      Nat.gcd n (degG (MO Fc (ksOf Fc (rspE a es [])) m) A) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, hgcd, hn0, hlen'⟩ := hd2
  have hsqc : GPoly.squarefreeCheck (MO Fc (ksOf Fc (rspE a es [])) m) A = true := by
    simpa using hsq
  have hdegpos' : 0 < degG (MO Fc (ksOf Fc (rspE a es [])) m) A := by omega
  have hnpos : 0 < n := by omega
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  set dj : ℕ → Option Bool := fun j ↦
    match comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0)) with
    | some q => compNP Fc m (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es [])) n j A q
        (rls.getD j []) N
    | none => none with hdj
  rcases hb0 : elM Fc (ksOf Fc (rspE a es [])) (lvOf Fc (rspE a es [])) (m + 1) f0 N with _ | b0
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
      (HasElementaryIntegral (evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bj = true) := by
    intro j hj0 hjn
    have hbj := hdjs j hjn (by omega)
    refine ⟨_, hbj, ?_⟩
    have hbj' := hbj
    simp only [hdj] at hbj'
    rcases hq : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
      (es.getD j (EE.cst 0)) with _ | q
    · rw [hq] at hbj'; cases hbj'
    rw [hq] at hbj'
    rw [← comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ q hq]
    exact compNP_spec T hmon hdeg m hn hc n j hj0 hjn A hsqc hdegpos' hgcd θ hθA hgen q _ N _
      hbj'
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
  have hv0 := comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ f0 hf0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b0 = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
    exact hs0.1
  rw [Bool.and_eq_true, all_id_iff, hbl]
  constructor
  · intro hf
    set cs : ℕ → LC (m + 1) := fun j ↦
      (comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0))).getD f0 with hcsdef
    have hcsv : ∀ j < n, T.ev (m + 1) (cs j) =
        evE Fc T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) := by
      intro j hjn
      by_cases hj0 : j = 0
      · subst hj0
        simp only [hcsdef, hf0, Option.getD_some]
        exact hv0
      · have hbj' := hdjs j hjn hj0
        simp only [hdj] at hbj'
        rcases hq : comp Fc (rspE a es []).nodesOf (ksOf Fc (rspE a es [])) (m + 1)
          (es.getD j (EE.cst 0)) with _ | q
        · rw [hq] at hbj'; cases hbj'
        simp only [hcsdef, hq, Option.getD_some]
        exact comp_spec Fc T (rspE a es []).nodesOf (m + 1) hTr _ q hq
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

lemma allSomeL_isSome {α : Type*} :
    ∀ l : List (Option α), (∀ o ∈ l, o.isSome = true) → (allSomeL l).isSome = true
  | [], _ => rfl
  | o :: l, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h o List.mem_cons_self)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (allSomeL_isSome l fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho'))
    simp [allSomeL, ha, hr]

/-- Residues for finitely many components at once (one list per component). -/
lemma exists_rls (n : ℕ) (P : ℕ → List ℕ → ℕ → Prop)
    (hP : ∀ j < n, j ≠ 0 → ∃ rl B0, ∀ Bd, B0 ≤ Bd → P j rl Bd) :
    ∃ rls : List (List ℕ), ∃ B0, ∀ Bd, B0 ≤ Bd → ∀ j < n, j ≠ 0 → P j (rls.getD j []) Bd := by
  classical
  have hP' : ∀ j, ∃ rl : List ℕ, ∃ B0 : ℕ, j < n → j ≠ 0 → ∀ Bd, B0 ≤ Bd → P j rl Bd := by
    intro j
    by_cases hj : j < n ∧ j ≠ 0
    · obtain ⟨rl, B0, h⟩ := hP j hj.1 hj.2
      exact ⟨rl, B0, fun _ _ ↦ h⟩
    · exact ⟨[], 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hj⟩
  choose f g hfg using hP'
  refine ⟨(List.range n).map f, ∑ j ∈ Finset.range n, g j, fun Bd hBd j hjn hj0 ↦ ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hjn)]
  simp only [List.getElem_map, List.getElem_range]
  exact hfg j hjn hj0 Bd (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr hjn)) hBd)

/-- **Roots over a tower without poles, total**: on the checks `chkNP`, there are residues and a
bound from which `frontRootNP` answers. -/
theorem frontRootNP_total (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc (lineC c0))))] (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (es : List EE)
    (h : chkNP (lineC c0) n a es = true) :
    ∃ rls : List (List ℕ), ∃ N₀, ∀ N, N₀ ≤ N →
      (frontRootNP (lineC c0) n a es rls N).isSome = true := by
  classical
  have hmon := lineC_monic c0
  have hdeg := lineC_deg c0
  unfold chkNP at h
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at h; cases h
    · exact ⟨m, rfl⟩
  rw [hlen] at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hsh, hc⟩, h⟩ := h
  rcases hqa : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a
    with _ | qa
  · rw [hqa] at h; cases h
  rcases hf0 : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at h; cases h
  rw [hqa, hf0] at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd0, hz⟩, hsq⟩, hdne⟩, hgcd⟩, hn0⟩, hlen'⟩, hall⟩ := h
  set K := ksOf (lineC c0) (rspE a es [])
  set lv := lvOf (lineC c0) (rspE a es [])
  set A := qa.1.map ((MO (lineC c0) K m).mul ((MO (lineC c0) K m).inv
    (qa.2.getD 0 (MO (lineC c0) K m).zero))) with hA
  -- a realization of the tower
  obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hTn, hgenT⟩ := MTower.exists_line c0 K (m + 1)
  have hgen' : ∀ z : L, z ∈ T.F (m + 1) := fun z ↦ by have := hgenT z; rwa [hTn] at this
  -- the part `e₀`
  obtain ⟨N₀, hN₀⟩ := elM_decides_any (lv := lv) hmon hdeg hsh T (m + 1) hTn hc hgen' f0
  -- the components
  have hcomp : ∀ j < n, j ≠ 0 → ∃ rl B0, ∀ Bd, B0 ≤ Bd →
      (match comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compNP (lineC c0) m K lv n j A q rl Bd
        | none => none).isSome = true := by
    intro j hjn hj0
    have hj := (hall j hjn).resolve_left hj0
    rcases hq : comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0))
      with _ | q
    · rw [hq] at hj; cases hj
    rw [hq] at hj
    exact compNP_total T hmon hdeg m hTn hc n j (Nat.pos_of_ne_zero hj0) hjn A hsq
      (Nat.pos_of_ne_zero hdne) hgcd q hj
  obtain ⟨rls, B0, hrls⟩ := exists_rls n _ hcomp
  refine ⟨rls, max N₀ B0, fun N hN ↦ ?_⟩
  have hall' : (allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else
      (match comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compNP (lineC c0) m K lv n j A q (rls.getD j []) N
        | none => none))).isSome = true := by
    refine allSomeL_isSome _ fun o ho ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    by_cases hj0 : j = 0
    · rw [if_pos hj0]; rfl
    · rw [if_neg hj0]
      exact hrls N (le_of_max_le_right hN) j (List.mem_range.mp hj) hj0
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hall'
  obtain ⟨b0, hb0, -⟩ := hN₀ N (le_of_max_le_left hN)
  unfold frontRootNP
  rw [hlen]
  dsimp only
  have hcs : (curveShape (lineC c0) && certC (lineC c0) (ksOf (lineC c0) (rspE a es []))
      (lvOf (lineC c0) (rspE a es [])) (m + 1)) = true := by rw [hsh]; exact hc
  rw [if_neg (by rw [hcs]; decide), hqa, hf0]
  dsimp only
  have hz' : ¬ GPoly.isZero (MO (lineC c0) K m) qa.2 = true := by rw [hz]; decide
  have hsq' : ¬ (!GPoly.squarefreeCheck (MO (lineC c0) K m) A) = true := by rw [hsq]; decide
  rw [if_neg (by push Not; exact ⟨hd0, hz'⟩),
    if_neg (by push Not; exact ⟨hsq', hdne, hgcd, hn0, by omega⟩)]
  rw [hb0, hbs]
  rfl

/-- The splitting `s = ∑ⱼ eⱼ θʲ` is correct for every realization (as `frontRootAutoX_split`). -/
lemma frontRootNP_split (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK Fc m n)))] (a : EE) (s : SE) (rls : List (List ℕ))
    (N : ℕ) (b : Bool) (hb : frontRootNP Fc n a (s.splitN n a) rls N = some b)
    (T : MTower Fc (ksOf Fc (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE Fc T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE Fc T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootNP_data n a (s.splitN n a) rls N b hb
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

end Front

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

/-! ### One radical over a tower without poles, on unified expressions -/

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, without poles**: `towerOK`,
then `frontRootNP` on the splitting of the expression, with the residues `rls` and the bound
`N`. -/
def runRootNP (n : ℕ) (a : UE) (rls : List (List ℕ)) (N : ℕ) (e : UE) : Option Bool :=
  if hn : 0 < n then
    haveI : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
      fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then
        frontRootNP (lineC [0, -1]) n ae (s.splitN n ae) rls N
      else none
  else none

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runRootNP` is the decision.** -/
theorem runRootNP_spec (n : ℕ) (a : UE) (rls : List (List ℕ)) (N : ℕ) (e : UE) (ans : Bool)
    (h : runRootNP n a rls N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootNP at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval, frontRootNP_split (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s rls N ans h T hTn
    _ hθ]
  exact (frontRootNP_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae (s.splitN n ae) rls N
    ans h T hTn _ hθ hgen).symm

/-- **The class of `runRootNP`** (a Boolean function of the expression): `0 < n`, the reading
of the expression as a radical over a tower (`towerOK`), and the checks `chkNP`. -/
def clsNPAt (n : ℕ) (a e : UE) : Bool :=
  decide (0 < n) &&
    match toEEt a, toSEr (.root n a) e with
    | some ae, some s =>
      towerOK n a e ae s (rapE n ae s []) && chkNP (lineC [0, -1]) n ae (s.splitN n ae)
    | _, _ => false

/-- **Roots over a tower, total (no poles)**: on the class, `runRootNP` answers at some
residues and bound. -/
theorem runRootNP_total (n : ℕ) (a e : UE) (h : clsNPAt n a e = true) :
    ∃ rls N, (runRootNP n a rls N e).isSome = true := by
  unfold clsNPAt at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  rcases hae : toEEt a with _ | ae
  · rw [hae] at h; cases h
  rcases hs : toSEr (.root n a) e with _ | s
  · rw [hae, hs] at h; cases h
  rw [hae, hs] at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hok, hchk⟩ := h
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨rls, N₀, hN⟩ := frontRootNP_total [0, -1] n ae _ hchk
  refine ⟨rls, N₀, ?_⟩
  unfold runRootNP
  rw [dif_pos hn, hae, hs]
  simp only [Option.bind_some]
  rw [if_pos hok]
  exact hN N₀ le_rfl

/-- `runRootNP` with residues and bound read from one natural number. -/
def runRootNPk (n : ℕ) (a : UE) (k : ℕ) (e : UE) : Option Bool :=
  match (Encodable.decode k : Option (List (List ℕ) × ℕ)) with
  | some c => runRootNP n a c.1 c.2 e
  | none => none

theorem runRootNPk_total (n : ℕ) (a e : UE) (h : clsNPAt n a e = true) :
    ∃ k, (runRootNPk n a k e).isSome = true := by
  obtain ⟨rls, N, h'⟩ := runRootNP_total n a e h
  refine ⟨Encodable.encode (rls, N), ?_⟩
  unfold runRootNPk
  rw [Encodable.encodek]
  exact h'

/-- **The total decision for one radical over a tower without poles**: the first code at which
`runRootNP` answers (`Nat.find`). No bound, no search argument. -/
def decideNP (n : ℕ) (a e : UE) (h : clsNPAt n a e = true) : Bool :=
  (runRootNPk n a (Nat.find (runRootNPk_total n a e h)) e).get
    (Nat.find_spec (runRootNPk_total n a e h))

/-- **`decideNP` is the decision**, in every realization. -/
theorem decideNP_spec (n : ℕ) (a e : UE) (h : clsNPAt n a e = true) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    decideNP n a e h = true ↔ HasElementaryIntegral (val x ρ e) := by
  have hs : runRootNPk n a (Nat.find (runRootNPk_total n a e h)) e = some (decideNP n a e h) :=
    (Option.some_get _).symm
  unfold runRootNPk at hs
  split at hs
  · exact runRootNP_spec n a _ _ e _ hs hC x ρ hx hR hG
  · cases hs

/-- The candidate radicals of an expression. -/
def rtCands (e : UE) : List (ℕ × UE) :=
  (e.nodes.filterMap fun u ↦ match u with
    | .root n a => some (n, a)
    | _ => none).eraseDups

/-- **The class of one radical over a tower without poles.** -/
def clsRT (e : UE) : Bool := (rtCands e).any fun c ↦ clsNPAt c.1 c.2 e

/-- The total decision at the first candidate in the class. -/
def decRT (e : UE) : Option Bool :=
  (rtCands e).findSome? fun c ↦
    if h : clsNPAt c.1 c.2 e = true then some (decideNP c.1 c.2 e h) else none

theorem decRT_total (e : UE) (h : clsRT e = true) : (decRT e).isSome = true :=
  findSome_isSome_of_any (fun c hc ↦ by rw [dif_pos hc]; rfl) h

theorem decRT_spec (e : UE) (ans : Bool) (h : decRT e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hc with h1
  cases hc
  exact decideNP_spec c.1 c.2 e h1 hC x ρ hx hR hG

/-- **The decision tried by the tool**: at each candidate radical, the first code of `decRT`
(`runRootNP n a [] 0`: no residue, bound `0`), then the residues `2` at the bound `30`. Every
answer is the decision (`rtDecideQ_spec`); it is not total (the total function is `decRT`, whose
search over the codes can be long). -/
def rtDecideQ (e : UE) : Option Bool :=
  (rtCands e).findSome? fun c ↦ (runRootNP c.1 c.2 [] 0 e).orElse fun _ ↦
    runRootNP c.1 c.2 ((List.range c.1).map fun _ ↦ List.replicate 8 2) 30 e

theorem rtDecideQ_spec (e : UE) (ans : Bool) (h : rtDecideQ e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  rcases orElse_eq_some hc with hc | hc
  · exact runRootNP_spec c.1 c.2 _ _ e ans hc hC x ρ hx hR hG
  · exact runRootNP_spec c.1 c.2 _ _ e ans hc hC x ρ hx hR hG

/-! ### The class of `Problem`, extended -/

namespace Problem

/-- **The class decided totally**, with one radical over a tower without poles
(`Problem.cls` and `clsRT`). -/
def clsR : Problem → Bool
  | .uni e => uClassC e || clsRT e
  | .trig e => tClassC e
  | .curve F e => clsCurve F e

theorem clsR_of_cls (p : Problem) (h : p.cls = true) : p.clsR = true := by
  cases p with
  | uni e => simp only [clsR, Bool.or_eq_true]; exact Or.inl h
  | trig e => exact h
  | curve F e => exact h

/-- The decision with `none` outside the class. -/
def runR : Problem → Option Bool
  | .uni e => (uDecideC e).orElse fun _ ↦ decRT e
  | .trig e => tDecideC e
  | .curve F e => decideCurve F e

theorem runR_total (p : Problem) (h : p.clsR = true) : p.runR.isSome = true := by
  cases p with
  | uni e =>
    simp only [clsR, Bool.or_eq_true] at h
    rcases h with h | h
    · exact isSome_orElse_left (uDecideC_total e h)
    · exact isSome_orElse_right (decRT_total e h)
  | trig e => exact tDecideC_total e h
  | curve F e => exact decideCurve_total F e h

/-- **The total decision on the extended class**: `elementary` (`true`) or `not elementary`
(`false`). No bound, no certificate, no search argument, no `Option`. -/
def decideClassR (p : Problem) (h : p.clsR = true) : Bool := p.runR.get (p.runR_total h)

/-- **The completeness theorem on the extended class**: in every model, the total decision is
`true` exactly when the value has an elementary integral. -/
theorem decideClassR_spec (p : Problem) (h : p.clsR = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClassR h = true ↔ HasElementaryIntegral v := by
  have hs : p.runR = some (p.decideClassR h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    rcases orElse_eq_some hs with hs | hs
    · exact uDecideC_spec e _ hs hC hconst x ρ hx hR hG
    · exact decRT_spec e _ hs hC x ρ hx hR hG
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact tDecideC_spec e _ hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e _ hs hC hconst x y hx hy hgen

end Problem

end Uni
