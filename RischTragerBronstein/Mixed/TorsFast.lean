import RischTragerBronstein.Mixed.SupFrontHint
import RischTragerBronstein.Mixed.ColsFast

/-!
# The torsion oracle by proposal, with the principality tests checked on a proposed relation

`torsOracleH` (`TorsHint.lean`) checks the proposed orders `m_p`, `m_q` of the reduced divisor
by two tests `prinTestR` ("`m Γ̄` is principal modulo `p`"). `prinTestR` is the success of
`nullSearch` on the columns of the linear system of the test (`colsN`), and its compiled code
makes one elimination to see that the columns are dependent (`rankFull`), then one elimination
per tried column (`linSolve`): on `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` the order `96` modulo `17` gives 383
columns over `𝔽₁₇`, 3 s per test, and the test is run twice (`superLogDecide` evaluates the
oracle of a component twice).

Here:

* `KerP.kerModP` (untrusted): a kernel vector of the columns modulo `p`, by one elimination on
  arrays; `kerTest` checks it (`∑ cᵢ colᵢ = 0` in `CPoly`, some `cᵢ ≠ 0`);
  `nullSearch_ne_none_of_kerTest`: a checked relation makes `nullSearch` succeed
  (`nullSearch_complete`);
* `prinTestRF` (the checked relation first, else `prinTestR`'s search), **`prinTestRF_eq`**:
  `prinTestRF = prinTestR`; (a101) the columns of the checked relation by `colsNG`
  (`ColsFast.lean`, each column in linear time, `colsNG_eq`);
* `torsDecideF`, `torsWithF`, `torsOracleF`: `torsDecideH`, `torsWithH`, `torsOracleH` with
  `prinTestRF`, **`torsOracleF_eq`**: `torsOracleF = torsOracleH`;
* `superLogDecideF` (the oracle evaluated once per component), **`superLogDecideF_eq`**;
  `superFrontFF`, `superFrontPtsF`, `supPtsFrontHF` (the front ends with them), with
  **`supPtsFrontHF_eq`**: `supPtsFrontHF = supPtsFrontH`.

The equalities carry the specifications over unchanged (`supPtsFrontH_specI`, and the routes in
`ConstCurveFast.lean`).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac NFC

namespace Sup

/-! ### The test modulo `p` with a checked relation

(a175) `KerP.kerModP`, `lcombL`, `kerTest`, `nullSearch_ne_none_of_kerTest` are in
`Mixed/SupOrdHint.lean` (below the front ends of `SupMobFront.lean`, which use them through
`torsOracleKH`). -/

section Test

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [DecidableEq K]

/-- **The test "`m Γ̄` is principal" modulo `p`, a checked relation first** (else the search of
`prinTestR`). -/
def prinTestRF (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mq : Fin r → ℕ) (m : ℕ) : Bool :=
  -- (a101) the columns of the relation's check by `colsNG` (each in linear time, `colsNG_eq`)
  kerTest p (colsNG (fK.map R.red) n (fK.length - 1)
      (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mq m) (m * ∑ q, mq q)) ||
    (nullSearch (colsN (fK.map R.red) n (fK.length - 1)
      (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mq m) (m * ∑ q, mq q))).isSome

/-- **`prinTestRF` is `prinTestR`.** -/
theorem prinTestRF_eq (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mq : Fin r → ℕ) (m : ℕ) : prinTestRF R fK n α β mq m = prinTestR R fK n α β mq m := by
  unfold prinTestRF prinTestR supPrincipalC
  simp only [colsNG_eq]
  cases h : kerTest p (colsN (fK.map R.red) n (fK.length - 1)
    (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mq m) (m * ∑ q, mq q))
  · simp
  · simp only [Bool.true_or]
    exact (Option.isSome_iff_ne_none.mpr (nullSearch_ne_none_of_kerTest _ h)).symm

end Test

/-! ### The oracle with `prinTestRF` -/

section Oracle

variable {K : Type*} [Field K] [DecidableEq K]

/-- `torsDecideH` with `prinTestRF`. -/
def torsDecideF {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K)
    (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ) (mp mq : ℕ) :
    Option (Option ℕ) :=
  if 1 ≤ mp ∧ 1 ≤ mq ∧ prinTestRF Rp fK n α β mu mp = true ∧
      prinTestRF Rq fK n α β mu mq = true then
    let t := Nat.gcd (mp * p ^ (mp + mq)) (mq * q ^ (mp + mq))
    if prinTestK Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  else none

theorem torsDecideF_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (Rp : RedFns p K)
    (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (mp mq : ℕ) : torsDecideF Rp Rq fK n α β mu mp mq = torsDecideH Rp Rq fK n α β mu mp mq := by
  unfold torsDecideF torsDecideH
  simp only [prinTestRF_eq]

variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- `torsWithH` with `torsDecideF`. -/
def torsWithF (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (p q mp mq : ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideF Rp Rq fK n α β mu mp mq
      | _, _ => none
    else none
  else none

theorem torsWithF_eq (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (p q mp mq : ℕ) : torsWithF redAt fK n α β mu p q mp mq = torsWithH redAt fK n α β mu p q mp mq := by
  unfold torsWithF torsWithH
  simp only [torsDecideF_eq] <;> rfl

/-- **The torsion oracle by proposal with the checked relations** (`torsOracleH` with
`torsWithF`). -/
def torsOracleF (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, mp, mq) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true then
      torsWithF redAt fK n α β mu p q mp mq
    else none

/-- **`torsOracleF` is `torsOracleH`.** -/
theorem torsOracleF_eq (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K)
    (n : ℕ) : torsOracleF redAt cp hint fK n = torsOracleH redAt cp hint fK n := by
  funext l
  unfold torsOracleF torsOracleH
  simp only [torsWithF_eq] <;> rfl

/-- **`torsOracleF` is correct** (`torsOracleH_spec`). -/
theorem torsOracleF_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleF redAt cp hint fK n) := by
  rw [torsOracleF_eq]
  exact torsOracleH_spec redAt cp hred hint hsq hcop

/-- `torsDecideF` with `prinTestKK` checking a proposed kernel relation over `K` first. -/
def torsDecideFK (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mu : Fin r → ℕ) (mp mq : ℕ) : Option (Option ℕ) :=
  if 1 ≤ mp ∧ 1 ≤ mq ∧ prinTestRF Rp fK n α β mu mp = true ∧
      prinTestRF Rq fK n α β mu mq = true then
    let t := Nat.gcd (mp * p ^ (mp + mq)) (mq * q ^ (mp + mq))
    if prinTestKK ker Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  else none

theorem torsDecideFK_eq (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (mp mq : ℕ) :
    torsDecideFK ker Rp Rq fK n α β mu mp mq = torsDecideF Rp Rq fK n α β mu mp mq := by
  unfold torsDecideFK torsDecideF
  simp only [prinTestKK_eq]

/-- `torsWithF` with `torsDecideFK`. -/
def torsWithFK (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (p q mp mq : ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideFK ker Rp Rq fK n α β mu mp mq
      | _, _ => none
    else none
  else none

theorem torsWithFK_eq (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (p q mp mq : ℕ) :
    torsWithFK redAt ker fK n α β mu p q mp mq = torsWithF redAt fK n α β mu p q mp mq := by
  unfold torsWithFK torsWithF
  simp only [torsDecideFK_eq] <;> rfl

/-- `torsOracleF` with `torsWithFK`. -/
def torsOracleFK (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, mp, mq) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true then
      torsWithFK redAt ker fK n α β mu p q mp mq
    else none

theorem torsOracleFK_eq (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K) (n : ℕ) :
    torsOracleFK redAt cp ker hint fK n = torsOracleF redAt cp hint fK n := by
  funext l
  unfold torsOracleFK torsOracleF
  simp only [torsWithFK_eq] <;> rfl

end Oracle

/-! ### The oracle evaluated once per component -/

section Once

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

open EllQuad.QCoords

/-- `logJ` with the oracle's answer given. -/
def logJT {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F) (a b : Fin m → F) (G : Fin m → BPoly F)
    (t : Option (Option ℕ)) (j : Fin (dim F)) : Option (ℕ × BPoly F) :=
  match t with
  | some (some N) =>
    (witW f n (f.length - 1) (ptA n a) (ptB n ζ b) (mqJ n ζ a b G j) N).map fun W ↦ (N, W)
  | _ => none

lemma logJ_eq_logJT {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F) (a b : Fin m → F)
    (G : Fin m → BPoly F) (tors : List (F × F × ℕ) → Option (Option ℕ)) (j : Fin (dim F)) :
    logJ f n ζ a b G tors j = logJT f n ζ a b G (torsJ n ζ a b G tors j) j := rfl

/-- **`superLogDecide` with the oracle evaluated once per component** (`superLogDecide`
evaluates it in each of its three tests). -/
def superLogDecideF {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) : Option Bool :=
  if hn : 0 < n then
    let ts : List (Option (Option ℕ)) :=
      (List.finRange (dim F)).map fun j ↦ torsJ n ζ a b G tors j
    let tj : Fin (dim F) → Option (Option ℕ) := fun j ↦ ts.getD j none
    if (List.finRange (dim F)).any fun j ↦ (tj j).isNone then none
    else if (List.finRange (dim F)).any fun j ↦ tj j == some none then some false
    else if (List.finRange (dim F)).all fun j ↦ (logJT f n ζ a b G (tj j) j).isSome then
      let NW : Fin (dim F) → ℕ × BPoly F := fun j ↦ (logJT f n ζ a b G (tj j) j).getD (1, [[1]])
      let MT := logMT f n ζ a b G B B₁ NW
      some (exactTest f n hn MT.1 MT.2 (basisN n (f.length - 1) (boundH f n B B₁ G + n))).isSome
    else none
  else none

lemma getD_map_finRange {α : Type*} {d : ℕ} (g : Fin d → α) (z : α) (j : Fin d) :
    ((List.finRange d).map g).getD j z = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **`superLogDecideF` is `superLogDecide`.** -/
theorem superLogDecideF_eq {m : ℕ} (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (B B₁ : BPoly F) (a b : Fin m → F)
    (G : Fin m → BPoly F) :
    superLogDecideF f n ζ tors B B₁ a b G = superLogDecide f n ζ tors B B₁ a b G := by
  unfold superLogDecideF superLogDecide
  simp only [getD_map_finRange, logJ_eq_logJT] <;> rfl

/-- `superFrontF` with `superLogDecideF`. -/
def superFrontFF (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (A : List (CPoly F)) (D : CPoly F) {m : ℕ} (a b : Fin m → F) : Option Bool :=
  let cd := (List.range (n - 1)).map fun k ↦
    compData f D (nbPartK f D) n (k + 1) (A.getD (k + 1) []) a
  if cd.all Option.isSome then
    let dat := cd.map fun o ↦ o.getD ([], [], [], [])
    let B : BPoly F := [] :: dat.map fun d ↦ d.2.2.1
    let B₁ : BPoly F := [] :: dat.map fun d ↦ d.2.2.2
    let G : Fin m → BPoly F := fun i ↦ [] :: dat.map fun d ↦ [d.2.1.getD i 0]
    superLogDecideF f n ζ tors B B₁ a b G
  else none

theorem superFrontFF_eq (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (A : List (CPoly F)) (D : CPoly F) {m : ℕ}
    (a b : Fin m → F) : superFrontFF f n ζ tors A D a b = superFrontF f n ζ tors A D a b := by
  unfold superFrontFF superFrontF
  simp only [superLogDecideF_eq] <;> rfl

/-- `superFrontPts` with `superFrontFF`. -/
def superFrontPtsF (f : CPoly F) (n : ℕ) (ζ : F) (tors : List (F × F × ℕ) → Option (Option ℕ))
    (rootsF : CPoly F → List F) (nthF : F → F) (A : List (CPoly F)) (D : CPoly F) : Option Bool :=
  let as := (rootsF (nbPartK f D)).dedup
  let a : Fin as.length → F := fun i ↦ as.get i
  let bs := as.map fun α ↦ nthF (evalC f α)
  let b : Fin as.length → F := fun i ↦ bs.getD i 0
  if squarefreeCheck f && decide (f.getD (f.length - 1) 0 ≠ 0) && decide (0 < f.length - 1) &&
      decide (Nat.Coprime n (f.length - 1)) && !isZero D &&
      (List.finRange as.length).all (fun i ↦ decide (b i ≠ 0 ∧ b i ^ n = evalC f (a i))) then
    superFrontFF f n ζ tors A D a b
  else none

theorem superFrontPtsF_eq (f : CPoly F) (n : ℕ) (ζ : F)
    (tors : List (F × F × ℕ) → Option (Option ℕ)) (rootsF : CPoly F → List F) (nthF : F → F)
    (A : List (CPoly F)) (D : CPoly F) :
    superFrontPtsF f n ζ tors rootsF nthF A D = superFrontPts f n ζ tors rootsF nthF A D := by
  unfold superFrontPtsF superFrontPts
  simp only [superFrontFF_eq] <;> rfl

end Once

/-! ### The front end with poles at points -/

/-- `supPtsFrontH` with `superFrontPtsK2`, `torsOracleFK`, and `torsSearchK`. -/
def supPtsFrontHF (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ) (B np maxOrd : ℕ) :
    Option Bool :=
  if hM : Kron.irredQ M = true then
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    let TU := (adaptBasis (Kron.degC M) (ptsResidues M f n A D)).getD ([], [])
    letI : QCoords (NF M) := coordsOf M TU.1 TU.2
    match nfZeta M n with
    | some ζ =>
      if 0 < n ∧ isPrimRoot M n ζ = true then
        superFrontPtsK2 (Sup.KerNF.kerNF M) (liftK (K := NF M) f) n ζ
          (torsOr (torsOracleFK (nfRedAt (M := M) (M.map Rat.num))
              (searchCert (liftK (K := NF M) f) n) (Sup.KerNF.kerNF M)
              (Cantor.hint (nfRedAt (M := M) (M.map Rat.num))
                (searchCert (liftK (K := NF M) f) n) (primesBelow B) np maxOrd
                (liftK (K := NF M) f) n)
              (liftK (K := NF M) f) n)
            (torsSearchK (redTbl (nfRedAt (M := M) (M.map Rat.num)) redPs)
              (Sup.KerNF.kerNF M) (liftK (K := NF M) f) n 2))
          (nfRoots M) (nfNth M n) (A.map (liftK (K := NF M))) (liftK (K := NF M) D)
      else none
    | none => none
  else none

/-- **`supPtsFrontHF` is `supPtsFrontH`.** -/
theorem supPtsFrontHF_eq (M f : CPoly ℚ) (n : ℕ) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (B np maxOrd : ℕ) : supPtsFrontHF M f n A D B np maxOrd = supPtsFrontH M f n A D B np maxOrd := by
  unfold supPtsFrontHF supPtsFrontH
  by_cases hM : Kron.irredQ M = true
  · simp only [hM, ↓reduceDIte]
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    have hmZ : toPoly M = (toPoly (M.map Rat.num)).map (Int.castRingHom ℚ) :=
      (Kron.polyZ_map M (int_of_irredQ hM)).symm
    rcases nfZeta M n with _ | ζ
    · rfl
    · simp only [torsOracleFK_eq, torsOracleF_eq,
        torsSearchK_eq (nfRedAt (M := M) (M.map Rat.num))
          (fun p _ R hR ↦ nfRedAt_valid _ hmZ p R hR) _ (redTbl_ok _ _)]
  · simp [hM]

end Sup
