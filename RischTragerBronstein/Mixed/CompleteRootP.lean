import RischTragerBronstein.Mixed.CompleteRoot
import RischTragerBronstein.Mixed.KVDecides
import RischTragerBronstein.Mixed.FrontRootPole
import Mathlib.Data.Rat.Encodable

/-!
# Roots over a tower, total: ordinary poles

`Mixed/CompleteRoot.lean` decides one radical `ⁿ√a` over a tower of exponentials and logarithms
totally when no component `eⱼ θʲ` has a pole outside the zeros of `A` (and of `t` over an
exponential). This file adds **ordinary poles over a logarithm** and **ordinary poles over an
exponential outside the Mordell–Weil case**:

* `kv_decided` (`Mixed/KVDecides.lean`) is the eventual-answer theorem for `kvDecideL`; with
  `kvDecide_correct` it decides a component `B(t) θʲ / (∏ (t − c_q) Aˡ)` once the number field
  `ℚ[X]/(M)` (with `ζₙ` and the `n`-th roots of the residue invariants) and the residues are
  supplied.
* `polesL`: the poles, computed by library code from the denominator (rational roots from a
  fixed list, then the root of a remaining linear factor); a check (`divLins`, constant
  cofactor, `kqOK`) decides whether they are all the poles. Whether the poles are right is
  never trusted: `divLins_spec`.
* `fieldOK M`: `M` monic and `irredQ (primInt M)` — Kronecker's test, which is **complete**
  (`irredQ_complete`), so the field of `ky_field_exists` passes it (`fieldOK_exists`).
* `compLP`: a component without poles by `compNP`; with poles over a logarithm by `kvDecideL`,
  over an exponential by `kyDecideL`, with the field and residues of the search argument
  (`redQ` first cancels common factors `t − c` at the candidate poles, `ev_cancelLin`).
  `compLP_spec`, `compLP_total`. Over an exponential the class requires that `krZ` finds no
  `n`-th root of `A(0)` (up to a constant) and no `ℓ`-th root for a prime `ℓ ∣ n`: then the
  Mordell–Weil exception of `kyDecideL_decides` cannot occur (its two disjuncts both need one).
* `frontRootLP`, `frontRootLP_sound`, `frontRootLP_total`; on `UE`: `runRootP`, `runRootP_spec`,
  `clsPAt`, `runRootP_total`, `decideP` (by `Nat.find`), `decideP_spec`; `clsRTP`, `decRTP`.
* `Problem.clsRP`, `Problem.decideClassRP`, **`Problem.decideClassRP_spec`**: the class of
  `Problem.clsR` extended by one radical over a tower with simple poles
  (`√(log x + x)/(log x − 1)`, `√(eˣ + x)/(eˣ − 1)`, `∛(eˣ + x)/(eˣ − 2)`).
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false
set_option linter.style.maxHeartbeats false

namespace Curves.MT

open CPoly Sup Curves.LT

lemma redAtNFM_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (m : ℕ) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] (rs rs' : ℕ → ℕ) (h : ∀ j ≤ m, rs j = rs' j) :
    redAtNFM Fc m M rs = redAtNFM Fc m M rs' := by
  funext p
  unfold redAtNFM
  rw [redAtKF_congr Fc m rs rs' h]

lemma kvDecideC_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]
    (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (m n j : ℕ) (η : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m)) (l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ)
    (rs rs' : ℕ → ℕ) (h : ∀ i ≤ m, rs i = rs' i) :
    kvDecideC Fc ks lv m n j η M zN gs A B l cs cpf ps bound rs =
      kvDecideC Fc ks lv m n j η M zN gs A B l cs cpf ps bound rs' := by
  unfold kvDecideC kvSolveC kvTorsC
  rw [redAtNFM_congr Fc m M rs rs' h]

lemma kyDecideC_congr (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]
    (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (m n j : ℕ) (g : LC m) (M : CPoly ℚ)
    [Fact (Irreducible (toPoly (liftQ Fc m M)))] [Fact (Irreducible (toPoly (liftQ Fc (m + 1) M)))]
    (zN : CPoly ℚ) (gs : List (CPoly ℚ)) (A B : GPoly (LC m)) (kt l : ℕ) (cs : List (LC m))
    (cpf : CPoly (NFM Fc m M) → CertProv (NFM Fc m M)) (ps : List ℕ) (bound : ℕ)
    (rs rs' : ℕ → ℕ) (h : ∀ i ≤ m, rs i = rs' i) :
    kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs =
      kyDecideC Fc ks lv m n j g M zN gs A B kt l cs cpf ps bound rs' := by
  unfold kyDecideC kySolveC kyTorsC kyTorsPsiC kyZeroTorsC
  rw [redAtNFM_congr Fc m M rs rs' h]

/-! ### The number field, checked by a complete test -/

/-- **The check on a number field `ℚ[X]/(M)`**: `M` monic and irreducible by Kronecker's test on
its primitive integral multiple. -/
def fieldOK (M : CPoly ℚ) : Bool :=
  decide (M.getD (M.length - 1) 0 = 1) && CPoly.Kron.irredQ (CPoly.Kron.primInt M)

lemma fieldOK_spec {M : CPoly ℚ} (h : fieldOK M = true) :
    (toPoly M).Monic ∧ Irreducible (toPoly M) := by
  simp only [fieldOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hne : M.getD (M.length - 1) 0 ≠ 0 := by rw [h1]; exact one_ne_zero
  have hmon : (toPoly M).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Sup.natDegree_of_last hne, coeff_toPoly, h1]
  refine ⟨hmon, ?_⟩
  obtain ⟨-, -, k, hk0, hk⟩ := CPoly.Kron.primInt_spec M hmon.ne_zero
  have := CPoly.Kron.irredQ_sound _ h2
  rw [hk] at this
  exact (irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit hk0))).mp this

/-- The instances of a checked field over a linear base. -/
lemma fieldOK_inst (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))] (M : CPoly ℚ)
    (h : fieldOK M = true) : ∀ m, Fact (Irreducible (toPoly (liftQ [c0, [1]] m M))) :=
  fun m ↦ ⟨liftQ_irr_linear c0 M (fieldOK_spec h).1 (fieldOK_spec h).2 m⟩

/-- **The fields of `ky_field_exists` pass `fieldOK`** (`irredQ_complete`). -/
lemma fieldOK_of_monic {M : CPoly ℚ} (hmon : (toPoly M).Monic) (hirr : Irreducible (toPoly M))
    (htrim : CPoly.trim M = M) : fieldOK M = true := by
  have hM0 : toPoly M ≠ 0 := hmon.ne_zero
  have htne : CPoly.trim M ≠ [] := fun h0 ↦ hM0 ((CPoly.trim_eq_nil_iff M).mp h0)
  have hlen := CPoly.length_trim htne
  rw [htrim] at hlen
  have hlast : M.getD (M.length - 1) 0 = 1 := by
    rw [← coeff_toPoly, show M.length - 1 = (toPoly M).natDegree by omega]
    exact hmon
  obtain ⟨hint, hgcd, k, hk0, hk⟩ := CPoly.Kron.primInt_spec M hM0
  have hirr' : Irreducible (toPoly (CPoly.Kron.primInt M)) := by
    rw [hk]; exact (irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit hk0))).mpr hirr
  simp only [fieldOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlast, CPoly.Kron.irredQ_complete _ hint hgcd hirr'⟩

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

/-! ### The poles, by library code -/

section Poles

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- Rational candidates for the poles. -/
def poleCands : List ℚ := [0, 1, -1, 2, -2, 3, -3, 1 / 2, -1 / 2, 4, -4, 1 / 3, -1 / 3]

/-- Peel off the rational roots among the candidates. -/
def peelL (m : ℕ) (K : (m : ℕ) → KindC m) :
    ℕ → GPoly (LC m) → List (LC m) → GPoly (LC m) × List (LC m)
  | 0, P, acc => (P, acc)
  | f + 1, P, acc =>
    match poleCands.find? (fun c ↦ (MO Fc K m).isZero (evalGC Fc K m P (mcst Fc K m c))) with
    | some c => peelL m K f (GPoly.divMod (MO Fc K m) P (linG Fc K m (mcst Fc K m c))).1
        (acc ++ [mcst Fc K m c])
    | none => (P, acc)

/-- **The poles of a denominator `D(t)`** (library code, untrusted): rational roots, then the
root of a remaining linear factor. -/
def polesL (m : ℕ) (K : (m : ℕ) → KindC m) (D : GPoly (LC m)) : List (LC m) :=
  let O := MO Fc K m
  let pr := peelL Fc m K D.length (GPoly.trim O D) []
  let R := GPoly.trim O pr.1
  if degG O R = 1 then pr.2 ++ [O.neg (O.mul (R.getD 0 O.zero) (O.inv (R.getD 1 O.zero)))]
  else pr.2

end Poles

/-! ### One component, with poles -/

/-- The search data of one component: residues, and the field `(M, ζ, γ_q)`. -/
abbrev CData := List ℕ × CPoly ℚ × CPoly ℚ × List (CPoly ℚ)

section Comp

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc (lineC c0))))]

/-- **A component with poles**: the poles by `polesL`, checked by `divLins` with a constant
cofactor (over an exponential after stripping `tᵏ`), then `kvDecideL` (logarithm) or `kyDecideL`
(exponential) with the field and the residues of `d`. -/
def poleCore (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ) (A : GPoly (LC m))
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) : Option Bool :=
  match K m with
  | .exp g =>
    let O := MO (lineC c0) K m
    let sA := stripG O A q1.2.length q1.2
    let cq := polesL (lineC c0) m K (stripG O (tX (lineC c0) K m) sA.1.length sA.1).1
    match divLins (lineC c0) m K cq sA.1 with
    | none => none
    | some D1 =>
      let st := stripG O (tX (lineC c0) K m) D1.length D1
      if degG O st.1 ≠ 0 ∨ GPoly.isZero O st.1 = true then none else
      if hM : fieldOK d.2.1 = true then
        haveI := fieldOK_inst c0 d.2.1 hM
        kyDecideL (lineC c0) K lv m n j g d.2.1 d.2.2.1 d.2.2.2 A
          (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero)))) st.2 sA.2 cq (primesBelow Bd) Bd
          (fun i ↦ d.1.getD i 0)
      else none
  | .prim η =>
    let O := MO (lineC c0) K m
    let sA := stripG O A q1.2.length q1.2
    let cq := polesL (lineC c0) m K sA.1
    match divLins (lineC c0) m K cq sA.1 with
    | none => none
    | some D1 =>
      if degG O D1 ≠ 0 ∨ GPoly.isZero O D1 = true then none else
      if hM : fieldOK d.2.1 = true then
        haveI := fieldOK_inst c0 d.2.1 hM
        kvDecideL (lineC c0) K lv m n j η d.2.1 d.2.2.1 d.2.2.2 A
          (q1.1.map (O.mul (O.inv (D1.getD 0 O.zero)))) sA.2 cq (primesBelow Bd) Bd
          (fun i ↦ d.1.getD i 0)
      else none

/-- **The checks of `poleCore`.** -/
def poleChkCore (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ)
    (A : GPoly (LC m)) (q1 : LC (m + 1)) : Bool :=
  match K m with
  | .exp _ =>
    let O := MO (lineC c0) K m
    let sA := stripG O A q1.2.length q1.2
    let cq := polesL (lineC c0) m K (stripG O (tX (lineC c0) K m) sA.1.length sA.1).1
    match divLins (lineC c0) m K cq sA.1 with
    | none => false
    | some D1 =>
      let st := stripG O (tX (lineC c0) K m) D1.length D1
      decide (degG O st.1 = 0) && !GPoly.isZero O st.1 && decide (1 < n) &&
        decide (Nat.Coprime j n) && decide (cq.length ≠ 0) &&
        kxOK (lineC c0) K m A (q1.1.map (O.mul (O.inv (st.1.getD 0 O.zero)))) st.2 sA.2 cq &&
        (krZ (lineC c0) K lv m n A).isNone &&
        (List.range (n + 1)).all (fun ℓ ↦ !(decide (Nat.Prime ℓ ∧ ℓ ∣ n)) ||
          (krZ (lineC c0) K lv m ℓ A).isNone)
  | .prim _ =>
    let O := MO (lineC c0) K m
    let sA := stripG O A q1.2.length q1.2
    let cq := polesL (lineC c0) m K sA.1
    match divLins (lineC c0) m K cq sA.1 with
    | none => false
    | some D1 =>
      decide (degG O D1 = 0) && !GPoly.isZero O D1 && decide (1 < n) &&
        decide (Nat.Coprime j n) && decide (cq.length ≠ 0) &&
        kqOK (lineC c0) K m A (q1.1.map (O.mul (O.inv (D1.getD 0 O.zero)))) sA.2 cq

/-- Cancel the common linear factors `t − c` of a fraction, `c` in the list. -/
def cancelLin (m : ℕ) (K : (m : ℕ) → KindC m) : List (LC m) → LC (m + 1) → LC (m + 1)
  | [], q => q
  | c :: cs, q =>
    match divLins (lineC c0) m K [c] q.1, divLins (lineC c0) m K [c] q.2 with
    | some P, some D => cancelLin m K cs ((P, D) : LC (m + 1))
    | _, _ => cancelLin m K cs q

/-- The component, with the common factors at the candidate poles cancelled. -/
def redQ (m : ℕ) (K : (m : ℕ) → KindC m) (A : GPoly (LC m)) (q1 : LC (m + 1)) : LC (m + 1) :=
  cancelLin c0 m K
    (polesL (lineC c0) m K (stripG (MO (lineC c0) K m) A q1.2.length q1.2).1) q1

/-- **A component with poles** (after cancellation, `redQ`). -/
def poleLP (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ) (A : GPoly (LC m))
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) : Option Bool :=
  poleCore c0 m K lv n j A (redQ c0 m K A q1) d Bd

/-- **The checks of `poleLP`.** -/
def poleChk (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ) (A : GPoly (LC m))
    (q1 : LC (m + 1)) : Bool :=
  poleChkCore c0 m K lv n j A (redQ c0 m K A q1)

/-- **One component**: without poles by `compNP`, otherwise by `poleLP`. -/
def compLP (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (A : GPoly (LC m)) (q1 : LC (m + 1))
    (d : CData) (Bd : ℕ) : Option Bool :=
  if compChk (lineC c0) m K n j A q1 then compNP (lineC c0) m K lv n j A q1 d.1 Bd
  else poleLP c0 m K lv n j A q1 d Bd

/-- The checks of `compLP`. -/
def compChkP (m : ℕ) (K : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) (n j : ℕ) (A : GPoly (LC m))
    (q1 : LC (m + 1)) : Bool :=
  compChk (lineC c0) m K n j A q1 || poleChk c0 m K lv n j A q1

universe u

variable {c0} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

set_option maxHeartbeats 1600000 in
/-- **Every answer of `poleCore` is correct.** -/
theorem poleCore_spec (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) (b : Bool)
    (hb : poleCore c0 m ks lv n j A q1 d Bd = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  classical
  have hmon := lineC_monic c0
  have hdeg := lineC_deg c0
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  unfold poleCore at hb
  rcases hkk : ks m with η | g
  · simp only [hkk] at hb
    have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
      (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
    have hsA := stripG_spec (MO (lineC c0) ks m) (T.MP m hTm) A q1.2.length q1.2
    set sA := stripG (MO (lineC c0) ks m) A q1.2.length q1.2 with hsAdef
    set cq := polesL (lineC c0) m ks sA.1 with hcq
    rcases hD1 : divLins (lineC c0) m ks cq sA.1 with _ | D1
    · rw [hD1] at hb; cases hb
    rw [hD1] at hb
    dsimp only at hb
    have hdl := divLins_spec T m hTm cq _ D1 hD1
    have hq2 : T.evP m q1.2 = T.evP m A ^ sA.2 *
        (T.evP m (prodLinG (lineC c0) ks m cq) * T.evP m D1) := by
      rw [haev q1.2, hsA, map_mul, map_pow, ← haev, ← haev, hdl]
    by_cases hd3 : degG (MO (lineC c0) ks m) D1 ≠ 0 ∨ GPoly.isZero (MO (lineC c0) ks m) D1 = true
    · rw [if_pos hd3] at hb; cases hb
    rw [if_neg hd3] at hb
    push Not at hd3
    obtain ⟨hcv, hcne⟩ := evP_const T m hTm D1 hd3.1 (by simpa using hd3.2)
    by_cases hM : fieldOK d.2.1 = true
    swap
    · rw [dif_neg hM] at hb; cases hb
    rw [dif_pos hM] at hb
    haveI := fieldOK_inst c0 d.2.1 hM
    have hdec := T.kvDecide_correct hmon hdeg m hn hc hkk n j d.2.1 d.2.2.1 d.2.2.2 A hsqc hdegpos
      hcop θ hθ hgen _ _ cq _ _ _ b hb
    rw [ev_pair_scale T m hTm q1 (kvDen (lineC c0) ks m A sA.2 cq) _ hcne (by
      rw [hq2, hcv, kvDen, haev (GPoly.mul _ _ _), GPoly.toPoly_mul, map_mul, ← haev, ← haev,
        T.evP_powG m hTm]
      ring)]
    exact hdec
  · simp only [hkk] at hb
    have haev : ∀ q, T.evP m q = aeval (T.ts m) (GPoly.toPoly (T.MP m hTm) q) := fun q ↦
      (T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) q).symm
    have hsA := stripG_spec (MO (lineC c0) ks m) (T.MP m hTm) A q1.2.length q1.2
    set sA := stripG (MO (lineC c0) ks m) A q1.2.length q1.2 with hsAdef
    set cq := polesL (lineC c0) m ks
      (stripG (MO (lineC c0) ks m) (tX (lineC c0) ks m) sA.1.length sA.1).1 with hcq
    rcases hD1 : divLins (lineC c0) m ks cq sA.1 with _ | D1
    · rw [hD1] at hb; cases hb
    rw [hD1] at hb
    dsimp only at hb
    have hdl := divLins_spec T m hTm cq _ D1 hD1
    have hq2 : T.evP m q1.2 = T.evP m A ^ sA.2 *
        (T.evP m (prodLinG (lineC c0) ks m cq) * T.evP m D1) := by
      rw [haev q1.2, hsA, map_mul, map_pow, ← haev, ← haev, hdl]
    have hst := stripG_spec (MO (lineC c0) ks m) (T.MP m hTm) (tX (lineC c0) ks m) D1.length D1
    set st := stripG (MO (lineC c0) ks m) (tX (lineC c0) ks m) D1.length D1 with hstdef
    by_cases hd3 : degG (MO (lineC c0) ks m) st.1 ≠ 0 ∨
        GPoly.isZero (MO (lineC c0) ks m) st.1 = true
    · rw [if_pos hd3] at hb; cases hb
    rw [if_neg hd3] at hb
    push Not at hd3
    obtain ⟨hcv, hcne⟩ := evP_const T m hTm _ hd3.1 (by simpa using hd3.2)
    have hD1v : T.evP m D1 = T.ts m ^ st.2 * T.ev m (st.1.getD 0 (MO (lineC c0) ks m).zero) := by
      rw [haev D1, hst, map_mul, map_pow, T.toPoly_tX m hTm, aeval_X, ← haev, hcv]
    have hden : T.evP m (kxDen (lineC c0) ks m A st.2 sA.2 cq) =
        T.ts m ^ st.2 * T.evP m (prodLinG (lineC c0) ks m cq) * T.evP m A ^ sA.2 := by
      simp only [kxDen, haev (GPoly.mul _ _ _), GPoly.toPoly_mul, map_mul, ← haev,
        T.evP_monoG m hTm, T.evP_powG m hTm]
    by_cases hM : fieldOK d.2.1 = true
    swap
    · rw [dif_neg hM] at hb; cases hb
    rw [dif_pos hM] at hb
    haveI := fieldOK_inst c0 d.2.1 hM
    have hdec := T.kyDecide_correct hmon hdeg m hn hc hkk n j d.2.1 d.2.2.1 d.2.2.2 A hsqc hdegpos
      hcop θ hθ hgen _ _ _ cq _ _ _ b hb
    rw [ev_pair_scale T m hTm q1 (kxDen (lineC c0) ks m A st.2 sA.2 cq) _ hcne (by
      rw [hq2, hD1v, hden]; ring)]
    exact hdec

set_option maxHeartbeats 1600000 in
/-- **`poleCore` answers on its checks**, at a suitable field and residues and every large bound. -/
theorem poleCore_total (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (q1 : LC (m + 1)) (hchk : poleChkCore c0 m ks lv n j A q1 = true) :
    ∃ d : CData, ∃ B0, ∀ Bd, B0 ≤ Bd → (poleCore c0 m ks lv n j A q1 d Bd).isSome = true := by
  classical
  have hmon := lineC_monic c0
  have hdeg := lineC_deg c0
  unfold poleChkCore at hchk
  unfold poleCore
  rcases hkk : ks m with η | g
  · simp only [hkk] at hchk ⊢
    set sA := stripG (MO (lineC c0) ks m) A q1.2.length q1.2 with hsAdef
    set cq := polesL (lineC c0) m ks sA.1 with hcq
    rcases hD1 : divLins (lineC c0) m ks cq sA.1 with _ | D1
    · rw [hD1] at hchk; cases hchk
    rw [hD1] at hchk
    dsimp only at hchk ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨hd0, hz⟩, hn1⟩, hjc⟩, hr0⟩, hok⟩ := hchk
    set B' := q1.1.map ((MO (lineC c0) ks m).mul ((MO (lineC c0) ks m).inv
      (D1.getD 0 (MO (lineC c0) ks m).zero))) with hB'
    -- the field
    obtain ⟨M, hMmon, hMirr, htrim, hlen, zN, gs, h1, h2, hgl, hgn⟩ := ky_field_exists n (by omega)
      ((List.range cq.length).map fun q ↦ kvK (lineC c0) ks m n j η A B' sA.2 cq q)
    have hM : fieldOK M = true := fieldOK_of_monic hMmon hMirr htrim
    have := fieldOK_inst c0 M hM
    have hF : kvFieldOK (lineC c0) ks m n j η A B' sA.2 cq M zN gs = true := by
      refine kvFieldOK_of htrim hlen h1 h2 (by rw [hgl]; simp) fun q hq ↦ ?_
      have := hgn q (by simpa using hq)
      have hκ : ((List.range cq.length).map fun q ↦
          kvK (lineC c0) ks m n j η A B' sA.2 cq q).getD q 0 =
          kvK (lineC c0) ks m n j η A B' sA.2 cq q := by
        rw [List.getD_eq_getElem _ _ (by simpa using hq)]; simp
      rwa [hκ] at this
    obtain ⟨rs, B0, h⟩ := T.kvDecideL_decides hmon hdeg m hn hc hkk n j M zN gs A hsqc hdegpos hcop
      B' sA.2 cq hn1 hj0 hjn hjc hr0 hok (fun _ ↦ hF)
    refine ⟨((List.range (m + 1)).map rs, M, zN, gs), B0, fun Bd hBd ↦ ?_⟩
    rw [if_neg (by push Not; exact ⟨hd0, by simpa using hz⟩)]
    dsimp only
    rw [dif_pos hM]
    unfold kvDecideL
    rw [kvDecideC_congr (lineC c0) ks lv m n j η M zN gs A _ _ _ _ _ _
      (fun i ↦ ((List.range (m + 1)).map rs).getD i 0) rs (fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp)]
    exact h Bd hBd
  · simp only [hkk] at hchk ⊢
    set sA := stripG (MO (lineC c0) ks m) A q1.2.length q1.2 with hsAdef
    set cq := polesL (lineC c0) m ks
      (stripG (MO (lineC c0) ks m) (tX (lineC c0) ks m) sA.1.length sA.1).1 with hcq
    rcases hD1 : divLins (lineC c0) m ks cq sA.1 with _ | D1
    · rw [hD1] at hchk; cases hchk
    rw [hD1] at hchk
    dsimp only at hchk ⊢
    set st := stripG (MO (lineC c0) ks m) (tX (lineC c0) ks m) D1.length D1 with hstdef
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hd0, hz⟩, hn1⟩, hjc⟩, hr0⟩, hok⟩, hz1⟩, hz2⟩ := hchk
    set B' := q1.1.map ((MO (lineC c0) ks m).mul ((MO (lineC c0) ks m).inv
      (st.1.getD 0 (MO (lineC c0) ks m).zero))) with hB'
    -- the field
    obtain ⟨M, hMmon, hMirr, htrim, hlen, zN, gs, h1, h2, hgl, hgn⟩ := ky_field_exists n
      (by omega) ((List.range cq.length).map fun q ↦ kyK (lineC c0) ks m n j g A B' st.2 sA.2 cq q)
    have hM : fieldOK M = true := fieldOK_of_monic hMmon hMirr htrim
    haveI := fieldOK_inst c0 M hM
    have hF : kyFieldOK (lineC c0) ks m n j g A B' st.2 sA.2 cq M zN gs = true := by
      refine kyFieldOK_of htrim hlen h1 h2 (by rw [hgl]; simp) fun q hq ↦ ?_
      have := hgn q (by simpa using hq)
      have hκ : ((List.range cq.length).map fun q ↦
          kyK (lineC c0) ks m n j g A B' st.2 sA.2 cq q).getD q 0 =
          kyK (lineC c0) ks m n j g A B' st.2 sA.2 cq q := by
        rw [List.getD_eq_getElem _ _ (by simpa using hq)]; simp
      rwa [hκ] at this
    obtain ⟨rs, B0, h⟩ := T.kyDecideL_decides hmon hdeg m hn hc hkk n j M zN gs A hsqc hdegpos
      hcop B' st.2 sA.2 cq hn1 hj0 hjn hjc hr0 hok (fun _ ↦ hF)
    refine ⟨((List.range (m + 1)).map rs, M, zN, gs), B0, fun Bd hBd ↦ ?_⟩
    rw [if_neg (by push Not; exact ⟨hd0, by simpa using hz⟩)]
    dsimp only
    rw [dif_pos hM]
    unfold kyDecideL
    rw [kyDecideC_congr (lineC c0) ks lv m n j g M zN gs A _ _ _ _ _ _ _
      (fun i ↦ ((List.range (m + 1)).map rs).getD i 0) rs (fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp)]
    rcases h Bd hBd with h1 | ⟨-, h2⟩
    · exact h1
    · exfalso
      rcases h2 with ⟨-, ℓ, hℓp, hℓn, hs⟩ | ⟨z, hz', -⟩
      · have hℓle : ℓ ≤ n := Nat.le_of_dvd (by omega) hℓn
        have := List.all_eq_true.mp hz2 ℓ (List.mem_range.mpr (by omega))
        simp only [hℓp, hℓn, and_self, decide_true, Bool.not_true, Bool.false_or] at this
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at hs; exact absurd hs (by simp)
      · rw [hz'] at hz1; exact absurd hz1 (by simp)

/-- Cancelling common linear factors does not change the value. -/
lemma ev_cancelLin (T : MTower (lineC c0) ks Cc L) (m : ℕ) (hTr : T.Tr (m + 1)) :
    ∀ (cs : List (LC m)) (q : LC (m + 1)), T.ev (m + 1) (cancelLin c0 m ks cs q) = T.ev (m + 1) q
  | [], q => rfl
  | c :: cs, q => by
    unfold cancelLin
    rcases hP : divLins (lineC c0) m ks [c] q.1 with _ | P
    · exact ev_cancelLin T m hTr cs q
    rcases hD : divLins (lineC c0) m ks [c] q.2 with _ | D
    · exact ev_cancelLin T m hTr cs q
    dsimp only
    refine (ev_cancelLin T m hTr cs ((P, D) : LC (m + 1))).trans ?_
    have h1 := divLins_spec T m hTr.of_succ [c] _ P hP
    have h2 := divLins_spec T m hTr.of_succ [c] _ D hD
    have hne := T.evP_prodLin_ne m hTr [c]
    rw [show ∀ (B Dn : GPoly (LC m)), T.ev (m + 1) ((B, Dn) : LC (m + 1)) =
      T.evP m B / T.evP m Dn from fun _ _ ↦ rfl,
      show T.ev (m + 1) q = T.evP m q.1 / T.evP m q.2 from rfl, h1, h2,
      mul_div_mul_left _ _ hne]

/-- **Every answer of `poleLP` is correct.** -/
theorem poleLP_spec (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) (b : Bool)
    (hb : poleLP c0 m ks lv n j A q1 d Bd = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  have MS := T.mspecs (lineC_monic c0) (lineC_deg c0) lv (m + 1) (by omega) hc
  rw [← ev_cancelLin T m MS.hyp.tr _ q1]
  exact poleCore_spec T m hn hc n j A hsqc hdegpos hcop θ hθ hgen _ d Bd b hb

/-- **`poleLP` answers on its checks.** -/
theorem poleLP_total (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (q1 : LC (m + 1)) (hchk : poleChk c0 m ks lv n j A q1 = true) :
    ∃ d : CData, ∃ B0, ∀ Bd, B0 ≤ Bd → (poleLP c0 m ks lv n j A q1 d Bd).isSome = true :=
  poleCore_total T m hn hc n j hj0 hjn A hsqc hdegpos hcop _ hchk

/-- **Every answer of `compLP` is correct.** -/
theorem compLP_spec (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (q1 : LC (m + 1)) (d : CData) (Bd : ℕ) (b : Bool)
    (hb : compLP c0 m ks lv n j A q1 d Bd = some b) :
    HasElementaryIntegral (T.ev (m + 1) q1 * θ ^ j) ↔ b = true := by
  unfold compLP at hb
  split_ifs at hb
  · exact compNP_spec T (lineC_monic c0) (lineC_deg c0) m hn hc n j hj0 hjn A hsqc hdegpos hcop
      θ hθ hgen q1 _ Bd b hb
  · exact poleLP_spec T m hn hc n j A hsqc hdegpos hcop θ hθ hgen q1 d Bd b hb

/-- **`compLP` answers on its checks.** -/
theorem compLP_total (T : MTower (lineC c0) ks Cc L) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC (lineC c0) ks lv (m + 1) = true)
    (n j : ℕ) [Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (hj0 : 0 < j) (hjn : j < n)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO (lineC c0) ks m) A = true)
    (hdegpos : 0 < degG (MO (lineC c0) ks m) A)
    (hcop : Nat.Coprime n (degG (MO (lineC c0) ks m) A))
    (q1 : LC (m + 1)) (hchk : compChkP c0 m ks lv n j A q1 = true) :
    ∃ d : CData, ∃ B0, ∀ Bd, B0 ≤ Bd → (compLP c0 m ks lv n j A q1 d Bd).isSome = true := by
  unfold compLP
  by_cases h1 : compChk (lineC c0) m ks n j A q1 = true
  · obtain ⟨rl, B0, h⟩ := compNP_total T (lineC_monic c0) (lineC_deg c0) m hn hc n j hj0 hjn A
      hsqc hdegpos hcop q1 h1
    refine ⟨(rl, [], [], []), B0, fun Bd hBd ↦ ?_⟩
    rw [if_pos h1]; exact h Bd hBd
  · have h2 : poleChk c0 m ks lv n j A q1 = true := by
      unfold compChkP at hchk
      simpa [h1] using hchk
    obtain ⟨d, B0, h⟩ := poleLP_total T m hn hc n j hj0 hjn A hsqc hdegpos hcop q1 h2
    refine ⟨d, B0, fun Bd hBd ↦ ?_⟩
    rw [if_neg h1]; exact h Bd hBd

end Comp

/-! ### The front end -/

section FrontP

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc (lineC c0))))]

universe v

variable {c0} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type v} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]


variable (c0) in
/-- **The front end for `∫ ∑_{j<n} eⱼ θʲ`, `θⁿ = a`, with ordinary poles**: `e₀` by
`elM` at the bound `N`, the components by `compLP` with the data `ds[j]` and the bound `N`. -/
def frontRootLP (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (es : List EE)
    (ds : List CData) (N : ℕ) : Option Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let E := rspE a es []
    let K := ksOf (lineC c0) E
    let lv := lvOf (lineC c0) E
    let O := MO (lineC c0) K m
    if !(curveShape (lineC c0) && certC (lineC c0) K lv (m + 1)) then none else
    match comp (lineC c0) E.nodesOf K (m + 1) a, comp (lineC c0) E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some f0 =>
      if degG O qa.2 ≠ 0 ∨ GPoly.isZero O qa.2 = true then none else
      let A := qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))
      if !(GPoly.squarefreeCheck O A) ∨ degG O A = 0 ∨ Nat.gcd n (degG O A) ≠ 1 ∨ n = 0 ∨
        n < es.length then none else
      let dj : ℕ → Option Bool := fun j ↦
        match comp (lineC c0) E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compLP c0 m K lv n j A q (ds.getD j ([], [], [], [])) N
        | none => none
      match elM (lineC c0) K lv (m + 1) f0 N,
        allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else dj j) with
      | some b0, some bs => some (b0 && bs.all id)
      | _, _ => none
    | _, _ => none

variable (c0) in
/-- **The checks of `frontRootLP`** (a Boolean function of the input, no decision run). -/
def chkLP (n : ℕ) (a : EE) (es : List EE) : Bool :=
  match (rspE a es []).nodesOf.length with
  | 0 => false
  | m + 1 =>
    let E := rspE a es []
    let K := ksOf (lineC c0) E
    let lv := lvOf (lineC c0) E
    let O := MO (lineC c0) K m
    curveShape (lineC c0) && certC (lineC c0) K lv (m + 1) &&
    match comp (lineC c0) E.nodesOf K (m + 1) a, comp (lineC c0) E.nodesOf K (m + 1) (es.getD 0 (EE.cst 0)) with
    | some qa, some _ =>
      decide (degG O qa.2 = 0) && !GPoly.isZero O qa.2 &&
        GPoly.squarefreeCheck O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) &&
        decide (degG O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) ≠ 0) &&
        decide (Nat.gcd n (degG O (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero))))) = 1) &&
        decide (n ≠ 0) && decide (es.length ≤ n) &&
        (List.range n).all fun j ↦ decide (j = 0) ||
          match comp (lineC c0) E.nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
          | some q => compChkP c0 m K lv n j (qa.1.map (O.mul (O.inv (qa.2.getD 0 O.zero)))) q
          | none => false
    | _, _ => false

/-- **What an answer of `frontRootLP` certifies about `a`.** -/
lemma frontRootLP_data (n : ℕ) [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))]
    (a : EE) (es : List EE) (ds : List CData) (N : ℕ) (b : Bool)
    (hb : frontRootLP c0 n a es ds N = some b) :
    ∃ (m : ℕ) (qa : LC (m + 1)), (rspE a es []).nodesOf.length = m + 1 ∧
      certC (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es [])) (m + 1) = true ∧
      comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a = some qa ∧
      degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = 0 ∧
      GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = false ∧
      GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero)))) = true ∧
      0 < degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero)))) ∧ 0 < n := by
  classical
  unfold frontRootLP at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb
  dsimp only at hb
  by_cases hcs : (curveShape (lineC c0) && certC (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es []))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.mp hcs
  rcases hqa : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  by_cases hd1 : degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  by_cases hd2 : (!GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
      (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
        (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero))))) = true ∨
      degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero)))) = 0 ∨
      Nat.gcd n (degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m)
        (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
          (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero))))) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, -, hn0, -⟩ := hd2
  exact ⟨m, qa, hlen, hc, hqa, hd1.1, by simpa using hd1.2, by simpa using hsq,
    Nat.pos_of_ne_zero hdegpos, Nat.pos_of_ne_zero hn0⟩

/-- **Every answer of `frontRootLP` is correct**: for every realization `T` of the compiled tower
and every `n`-th root `θ` of `a` generating `L` over it, `∫ ∑_{j<n} eⱼ θʲ` is elementary iff the
answer is `true`. -/
theorem frontRootLP_sound (hmon : (toB (lineC c0)).Monic) (hdeg : (toB (lineC c0)).natDegree = cvN (lineC c0)) (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))]
    (a : EE) (es : List EE) (ds : List CData) (N : ℕ) (b : Bool)
    (hb : frontRootLP c0 n a es ds N = some b)
    (T : MTower (lineC c0) (ksOf (lineC c0) (rspE a es [])) Cc L) (hn : T.n = (rspE a es []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE (lineC c0) T (rspE a es []).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (rspE a es []).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range n,
      evE (lineC c0) T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontRootLP at hb
  obtain ⟨m, hlen⟩ : ∃ m, (rspE a es []).nodesOf.length = m + 1 := by
    rcases h0 : (rspE a es []).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape (lineC c0) && certC (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es []))
      (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf (lineC c0) (rspE a es [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  rcases hqa : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1) a with _ | qa
  · rw [hqa] at hb; cases hb
  rcases hf0 : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
    (es.getD 0 (EE.cst 0)) with _ | f0
  · rw [hqa, hf0] at hb; cases hb
  rw [hqa, hf0] at hb
  dsimp only at hb
  have hva := comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr a qa hqa
  by_cases hd1 : degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 ≠ 0 ∨
      GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  push Not at hd1
  have hd1' : GPoly.isZero (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) qa.2 = false := by simpa using hd1.2
  set A := qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).mul
    ((MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).inv
      (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m).zero))) with hA
  by_cases hd2 : (!GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A) = true ∨
      degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A = 0 ∨
      Nat.gcd n (degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A) ≠ 1 ∨ n = 0 ∨ n < es.length
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  push Not at hd2
  obtain ⟨hsq, hdegpos, hgcd, hn0, hlen'⟩ := hd2
  have hsqc : GPoly.squarefreeCheck (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A = true := by
    simpa using hsq
  have hdegpos' : 0 < degG (MO (lineC c0) (ksOf (lineC c0) (rspE a es [])) m) A := by omega
  have hnpos : 0 < n := by omega
  have hθA : θ ^ n = T.evP m A := by
    rw [hθ, ← hva, hA, ev_constDen T m hTm qa hd1.1 hd1']
  set dj : ℕ → Option Bool := fun j ↦
    match comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0)) with
    | some q => compLP c0 m (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es [])) n j A q
        (ds.getD j ([], [], [], [])) N
    | none => none with hdj
  rcases hb0 : elM (lineC c0) (ksOf (lineC c0) (rspE a es [])) (lvOf (lineC c0) (rspE a es [])) (m + 1) f0 N with _ | b0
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
      (HasElementaryIntegral (evE (lineC c0) T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔
        bj = true) := by
    intro j hj0 hjn
    have hbj := hdjs j hjn (by omega)
    refine ⟨_, hbj, ?_⟩
    have hbj' := hbj
    simp only [hdj] at hbj'
    rcases hq : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
      (es.getD j (EE.cst 0)) with _ | q
    · rw [hq] at hbj'; cases hbj'
    rw [hq] at hbj'
    rw [← comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr _ q hq]
    exact compLP_spec T m hn hc n j hj0 hjn A hsqc hdegpos' hgcd θ hθA hgen q _ N _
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
  have hv0 := comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr _ f0 hf0
  have h0 : HasElementaryIntegral (T.ev (m + 1) f0) ↔ b0 = true := by
    rw [← hT'v, hasElementaryIntegral_isAlgebraic_iff halg]
    exact hs0.1
  rw [Bool.and_eq_true, all_id_iff, hbl]
  constructor
  · intro hf
    set cs : ℕ → LC (m + 1) := fun j ↦
      (comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
        (es.getD j (EE.cst 0))).getD f0 with hcsdef
    have hcsv : ∀ j < n, T.ev (m + 1) (cs j) =
        evE (lineC c0) T (rspE a es []).nodesOf (es.getD j (EE.cst 0)) := by
      intro j hjn
      by_cases hj0 : j = 0
      · subst hj0
        simp only [hcsdef, hf0, Option.getD_some]
        exact hv0
      · have hbj' := hdjs j hjn hj0
        simp only [hdj] at hbj'
        rcases hq : comp (lineC c0) (rspE a es []).nodesOf (ksOf (lineC c0) (rspE a es [])) (m + 1)
          (es.getD j (EE.cst 0)) with _ | q
        · rw [hq] at hbj'; cases hbj'
        simp only [hcsdef, hq, Option.getD_some]
        exact comp_spec (lineC c0) T (rspE a es []).nodesOf (m + 1) hTr _ q hq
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

/-- Data for finitely many components at once. -/
lemma exists_ds (n : ℕ) (P : ℕ → CData → ℕ → Prop)
    (hP : ∀ j < n, j ≠ 0 → ∃ d B0, ∀ Bd, B0 ≤ Bd → P j d Bd) :
    ∃ ds : List CData, ∃ B0, ∀ Bd, B0 ≤ Bd → ∀ j < n, j ≠ 0 →
      P j (ds.getD j ([], [], [], [])) Bd := by
  classical
  have hP' : ∀ j, ∃ d : CData, ∃ B0 : ℕ, j < n → j ≠ 0 → ∀ Bd, B0 ≤ Bd → P j d Bd := by
    intro j
    by_cases hj : j < n ∧ j ≠ 0
    · obtain ⟨d, B0, h⟩ := hP j hj.1 hj.2
      exact ⟨d, B0, fun _ _ ↦ h⟩
    · exact ⟨([], [], [], []), 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hj⟩
  choose f g hfg using hP'
  refine ⟨(List.range n).map f, ∑ j ∈ Finset.range n, g j, fun Bd hBd j hjn hj0 ↦ ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hjn)]
  simp only [List.getElem_map, List.getElem_range]
  exact hfg j hjn hj0 Bd (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr hjn)) hBd)

/-- **Roots over a tower with ordinary poles, total**: on the checks `chkLP`, there are
component data and a bound from which `frontRootLP` answers. -/
theorem frontRootLP_total (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (es : List EE)
    (h : chkLP c0 n a es = true) :
    ∃ ds : List CData, ∃ N₀, ∀ N, N₀ ≤ N →
      (frontRootLP c0 n a es ds N).isSome = true := by
  classical
  have hmon := lineC_monic c0
  have hdeg := lineC_deg c0
  unfold chkLP at h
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
  have hcomp : ∀ j < n, j ≠ 0 → ∃ d B0, ∀ Bd, B0 ≤ Bd →
      (match comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compLP c0 m K lv n j A q d Bd
        | none => none).isSome = true := by
    intro j hjn hj0
    have hj := (hall j hjn).resolve_left hj0
    rcases hq : comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0))
      with _ | q
    · rw [hq] at hj; cases hj
    rw [hq] at hj
    exact compLP_total T m hTn hc n j (Nat.pos_of_ne_zero hj0) hjn A hsq
      (Nat.pos_of_ne_zero hdne) hgcd q hj
  obtain ⟨ds, B0, hrls⟩ := exists_ds n _ hcomp
  refine ⟨ds, max N₀ B0, fun N hN ↦ ?_⟩
  have hall' : (allSomeL ((List.range n).map fun j ↦ if j = 0 then some true else
      (match comp (lineC c0) (rspE a es []).nodesOf K (m + 1) (es.getD j (EE.cst 0)) with
        | some q => compLP c0 m K lv n j A q (ds.getD j ([], [], [], [])) N
        | none => none))).isSome = true := by
    refine allSomeL_isSome _ fun o ho ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    by_cases hj0 : j = 0
    · rw [if_pos hj0]; rfl
    · rw [if_neg hj0]
      exact hrls N (le_of_max_le_right hN) j (List.mem_range.mp hj) hj0
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hall'
  obtain ⟨b0, hb0, -⟩ := hN₀ N (le_of_max_le_left hN)
  unfold frontRootLP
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
lemma frontRootLP_split (hmon : (toB (lineC c0)).Monic) (hdeg : (toB (lineC c0)).natDegree = cvN (lineC c0)) (n : ℕ)
    [∀ m, Fact (Irreducible (toPoly (cycK (lineC c0) m n)))] (a : EE) (s : SE) (ds : List CData)
    (N : ℕ) (b : Bool) (hb : frontRootLP c0 n a (s.splitN n a) ds N = some b)
    (T : MTower (lineC c0) (ksOf (lineC c0) (rapE n a s [])) Cc L) (hn : T.n = (rapE n a s []).nodesOf.length)
    (θ : L) (hθ : θ ^ n = evE (lineC c0) T (rapE n a s []).nodesOf a) :
    evS T (rapE n a s []).nodesOf θ s = ∑ j ∈ Finset.range n,
      evE (lineC c0) T (rapE n a s []).nodesOf ((s.splitN n a).getD j (EE.cst 0)) * θ ^ j := by
  classical
  obtain ⟨m, qa, hlen, hc, hqa, hd, hz, hsqc, hdegpos, hn0⟩ :=
    frontRootLP_data n a (s.splitN n a) ds N b hb
  have hTn : T.n = m + 1 := by rw [hn]; exact hlen
  have MS := T.mspecs hmon hdeg (lvOf (lineC c0) (rapE n a s [])) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hva := comp_spec (lineC c0) T (rapE n a s []).nodesOf (m + 1) hTr a qa hqa
  have hθA : θ ^ n = T.evP m (qa.1.map ((MO (lineC c0) (ksOf (lineC c0) (rapE n a s [])) m).mul
      ((MO (lineC c0) (ksOf (lineC c0) (rapE n a s [])) m).inv
        (qa.2.getD 0 (MO (lineC c0) (ksOf (lineC c0) (rapE n a s [])) m).zero)))) := by
    rw [hθ, ← hva, ev_constDen T m hTm qa hd hz]
  refine SE.splitN_spec T _ n hn0 a θ hθ (T.F T.n).toSubfield (evE_mem T _) ?_ s
  intro w hw h0
  exact theta_indep T m hTr _ hsqc hdegpos n hn0 θ hθA w (fun i ↦ by rw [← hTn]; exact hw i) h0

end FrontP

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front Sup UE

/-! ### One radical over a tower with ordinary poles, on unified expressions -/

/-- **A radical `ⁿ√a` over a tower of exponentials and logarithms, with poles over a
logarithm**: `towerOK`, then `frontRootLP` on the splitting of the expression, with the component
data `ds` and the bound `N`. -/
def runRootP (n : ℕ) (a : UE) (ds : List CData) (N : ℕ) (e : UE) : Option Bool :=
  if hn : 0 < n then
    haveI : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
      fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
    (toEEt a).bind fun ae ↦ (toSEr (.root n a) e).bind fun s ↦
      if towerOK n a e ae s (rapE n ae s []) then
        frontRootLP [0, -1] n ae (s.splitN n ae) ds N
      else none
  else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runRootP` is the decision.** -/
theorem runRootP_spec (n : ℕ) (a : UE) (ds : List CData) (N : ℕ) (e : UE) (ans : Bool)
    (h : runRootP n a ds N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRootP at h
  split_ifs at h with hn
  have : ∀ m, Fact (Irreducible (toPoly (cycK (lineC [0, -1]) m n))) :=
    fun m ↦ ⟨cycK_irr_linear [0, -1] m n hn⟩
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core n a e ae s _ hae hs hok hC x ρ hx hR hG
  rw [← hval, frontRootLP_split (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae s ds N ans h T hTn
    _ hθ]
  exact (frontRootLP_sound (lineC_monic [0, -1]) (lineC_deg [0, -1]) n ae (s.splitN n ae) ds N
    ans h T hTn _ hθ hgen).symm

/-- **The class of `runRootP`** (a Boolean function of the expression): `0 < n`, the reading
of the expression as a radical over a tower (`towerOK`), and the checks `chkLP`. -/
def clsPAt (n : ℕ) (a e : UE) : Bool :=
  decide (0 < n) &&
    match toEEt a, toSEr (.root n a) e with
    | some ae, some s =>
      towerOK n a e ae s (rapE n ae s []) && chkLP [0, -1] n ae (s.splitN n ae)
    | _, _ => false

/-- **Roots over a tower with ordinary poles, total**: on the class, `runRootP` answers
at some component data and bound. -/
theorem runRootP_total (n : ℕ) (a e : UE) (h : clsPAt n a e = true) :
    ∃ ds N, (runRootP n a ds N e).isSome = true := by
  unfold clsPAt at h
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
  obtain ⟨ds, N₀, hN⟩ := frontRootLP_total n ae _ hchk
  refine ⟨ds, N₀, ?_⟩
  unfold runRootP
  rw [dif_pos hn, hae, hs]
  simp only [Option.bind_some]
  rw [if_pos hok]
  exact hN N₀ le_rfl

/-- `runRootP` with the component data and the bound read from one natural number. -/
def runRootPk (n : ℕ) (a : UE) (k : ℕ) (e : UE) : Option Bool :=
  match (Encodable.decode k : Option (List CData × ℕ)) with
  | some c => runRootP n a c.1 c.2 e
  | none => none

theorem runRootPk_total (n : ℕ) (a e : UE) (h : clsPAt n a e = true) :
    ∃ k, (runRootPk n a k e).isSome = true := by
  obtain ⟨ds, N, h'⟩ := runRootP_total n a e h
  refine ⟨Encodable.encode (ds, N), ?_⟩
  unfold runRootPk
  rw [Encodable.encodek]
  exact h'

/-- **The total decision for one radical over a tower with ordinary poles**: the first
code at which `runRootP` answers (`Nat.find`). No bound, no search argument. -/
def decideP (n : ℕ) (a e : UE) (h : clsPAt n a e = true) : Bool :=
  (runRootPk n a (Nat.find (runRootPk_total n a e h)) e).get
    (Nat.find_spec (runRootPk_total n a e h))

/-- **`decideP` is the decision**, in every realization. -/
theorem decideP_spec (n : ℕ) (a e : UE) (h : clsPAt n a e = true) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    decideP n a e h = true ↔ HasElementaryIntegral (val x ρ e) := by
  have hs : runRootPk n a (Nat.find (runRootPk_total n a e h)) e = some (decideP n a e h) :=
    (Option.some_get _).symm
  unfold runRootPk at hs
  split at hs
  · exact runRootP_spec n a _ _ e _ hs hC x ρ hx hR hG
  · cases hs

/-- **The class of one radical over a tower with ordinary poles.** -/
def clsRTP (e : UE) : Bool := (rtCands e).any fun c ↦ clsPAt c.1 c.2 e

/-- The total decision at the first candidate in the class. -/
def decRTP (e : UE) : Option Bool :=
  (rtCands e).findSome? fun c ↦
    if h : clsPAt c.1 c.2 e = true then some (decideP c.1 c.2 e h) else none

theorem decRTP_total (e : UE) (h : clsRTP e = true) : (decRTP e).isSome = true :=
  findSome_isSome_of_any (fun c hc ↦ by rw [dif_pos hc]; rfl) h

theorem decRTP_spec (e : UE) (ans : Bool) (h : decRTP e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hc with h1
  cases hc
  exact decideP_spec c.1 c.2 e h1 hC x ρ hx hR hG

/-- **The decision tried first** at each candidate radical: the fields `ℚ` (`M = X`), `ℚ(i)`,
`ℚ(ζ₃)`, with `γ_q = ±1` for `k ≤ 4` poles, no residue at bound `0`, then the residues `2` at
bound `30`. Every answer is the decision (`rtDecideP_spec`); not total (the total function is
`decRTP`). -/
def rtDecideP (e : UE) : Option Bool :=
  (rtCands e).findSome? fun c ↦
    let fs : List (CPoly ℚ × CPoly ℚ × List (CPoly ℚ)) :=
      ([([0, 1] : CPoly ℚ), [1, 0, 1], [1, 1, 1]]).flatMap fun M ↦
        ([([1] : CPoly ℚ), [-1]]).flatMap fun g ↦ ([1, 2, 3, 4] : List ℕ).map fun k ↦
          (M, (if M = [0, 1] then [-1] else [0, 1] : CPoly ℚ), List.replicate k g)
    fs.findSome? fun f ↦
      (runRootP c.1 c.2 ((List.range c.1).map fun _ ↦ ([], f)) 0 e).orElse
        fun _ ↦ runRootP c.1 c.2 ((List.range c.1).map fun _ ↦ (List.replicate 8 2, f)) 30 e

theorem rtDecideP_spec (e : UE) (ans : Bool) (h : rtDecideP e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨M, -, hM⟩ := List.exists_of_findSome?_eq_some hc
  rcases orElse_eq_some hM with hM | hM
  · exact runRootP_spec c.1 c.2 _ _ e ans hM hC x ρ hx hR hG
  · exact runRootP_spec c.1 c.2 _ _ e ans hM hC x ρ hx hR hG

/-! ### The class of `Problem`, extended -/

namespace Problem

/-- **The class decided totally**, with one radical over a tower, ordinary poles
allowed (`Problem.clsR` and `clsRTP`). -/
def clsRP : Problem → Bool
  | .uni e => uClassC e || clsRT e || clsRTP e
  | .trig e => tClassC e
  | .curve F e => clsCurve F e

theorem clsRP_of_clsR (p : Problem) (h : p.clsR = true) : p.clsRP = true := by
  cases p with
  | uni e =>
    simp only [clsR, Bool.or_eq_true] at h
    simp only [clsRP, Bool.or_eq_true]
    exact Or.inl h
  | trig e => exact h
  | curve F e => exact h

/-- The decision with `none` outside the class. -/
def runRP : Problem → Option Bool
  | .uni e => ((uDecideC e).orElse fun _ ↦ decRT e).orElse fun _ ↦ decRTP e
  | .trig e => tDecideC e
  | .curve F e => decideCurve F e

theorem runRP_total (p : Problem) (h : p.clsRP = true) : p.runRP.isSome = true := by
  cases p with
  | uni e =>
    simp only [clsRP, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact isSome_orElse_left (isSome_orElse_left (uDecideC_total e h))
    · exact isSome_orElse_left (isSome_orElse_right (decRT_total e h))
    · exact isSome_orElse_right (decRTP_total e h)
  | trig e => exact tDecideC_total e h
  | curve F e => exact decideCurve_total F e h

/-- **The total decision on the extended class**: `elementary` (`true`) or `not elementary`
(`false`). No bound, no certificate, no search argument, no `Option`. -/
def decideClassRP (p : Problem) (h : p.clsRP = true) : Bool := p.runRP.get (p.runRP_total h)

/-- **The completeness theorem on the extended class**: in every model, the total decision is
`true` exactly when the value has an elementary integral. -/
theorem decideClassRP_spec (p : Problem) (h : p.clsRP = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    p.decideClassRP h = true ↔ HasElementaryIntegral v := by
  have hs : p.runRP = some (p.decideClassRP h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    rcases orElse_eq_some hs with hs | hs
    · rcases orElse_eq_some hs with hs | hs
      · exact uDecideC_spec e _ hs hC hconst x ρ hx hR hG
      · exact decRT_spec e _ hs hC x ρ hx hR hG
    · exact decRTP_spec e _ hs hC x ρ hx hR hG
  | trig e =>
    obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
    exact tDecideC_spec e _ hs hC hconst x S C ρ hx hS hCd hSC hR hG
  | curve F e =>
    obtain ⟨x, y, hx, hy, hgen, rfl⟩ := hv
    exact decideCurve_spec F e _ hs hC hconst x y hx hy hgen

end Problem

end Uni
