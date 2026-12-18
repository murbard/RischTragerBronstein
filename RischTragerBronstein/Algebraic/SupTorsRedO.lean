import RischTragerBronstein.Algebraic.SupTorsRed
import RischTragerBronstein.Algebraic.SupRedOracle

/-!
# The torsion oracle with a proposed relation checked first

`torsOracle` decides at the order `t` given by two reductions with one principality test
`prinTestK`: when the multiple `t Γ` is principal, the modular rank tests fail and the exact
search (`nullSearch`, one elimination per tried column over the field) finds the function; over
a number field of degree 6–8 that elimination is the whole cost (`(1 − x³)^{1/3}/(x + 1)`).

Here a proposer `ker` (untrusted: `KerNF.kerNF` over `ℚ[θ]/(M)`) gives the coefficients of a
relation among the columns, and the test checks it over the field (`relOK`):

* `prinTestKK` (`prinTestK` with the checked proposal), **`prinTestKK_eq`**: `= prinTestK`;
* `torsDecideRK`, `torsWithK`, `torsOracleK`: `torsDecideR`, `torsWith`, `torsOracle` with it,
  **`torsOracleK_eq`**: `torsOracleK redAt ker = torsOracle redAt`, so **`torsOracleK_spec`** is
  `torsOracle_spec`;
* `nfRedAtF` (`@[csimp]`, `nfRedAt_eq_F`): `nfRedAt` with `M mod p` and its derivative computed
  once, not once per tried residue (`torsSearchK` asks for the reductions at every order).
-/

open Polynomial CPoly

namespace Sup

variable {K : Type*} [Field K] [DecidableEq K]

/-- `prinTestK` with a proposed relation checked before the exact search. -/
def prinTestKK (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (Rp : RedFns p K) (Rq : RedFns q K) (f : CPoly K) (n d : ℕ) (Γ : List (K × K × ℕ))
    (M : ℕ) : Bool :=
  let cols := colsNH f n d Γ M
  if modFull Rp cols || modFull Rq cols then false
  else if kerOK ker cols then true
  else (nullSearch cols).isSome

theorem prinTestKK_eq (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (f : CPoly K) (n d : ℕ)
    (Γ : List (K × K × ℕ)) (M : ℕ) :
    prinTestKK ker Rp Rq f n d Γ M = prinTestK Rp Rq f n d Γ M := by
  unfold prinTestKK prinTestK
  simp only []
  split_ifs with h h2
  · rfl
  · unfold kerOK at h2
    split at h2
    · exact (nullSearch_isSome_of_relOK _ _ h2).symm
    · cases h2
  · rfl

/-- `torsDecideR` with `prinTestKK`. -/
def torsDecideRK (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (bound : ℕ) : Option (Option ℕ) :=
  match orderSearchR Rp fK n α β mu bound, orderSearchR Rq fK n α β mu bound with
  | some mp, some mq =>
    let t := Nat.gcd (mp * p ^ (mp + mq)) (mq * q ^ (mp + mq))
    if prinTestKK ker Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  | _, _ => none

theorem torsDecideRK_eq (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (bound : ℕ) :
    torsDecideRK ker Rp Rq fK n α β mu bound = torsDecideR Rp Rq fK n α β mu bound := by
  unfold torsDecideRK torsDecideR
  simp only [prinTestKK_eq]
  cases orderSearchR Rp fK n α β mu bound <;> cases orderSearchR Rq fK n α β mu bound <;> rfl

section Oracle

variable (redAt : (p : ℕ) → Option (RedFns p K)) (ker : List (CPoly K) → Option (List K))

/-- `torsWith` with `torsDecideRK`. -/
def torsWithK (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (bound p q : ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideRK ker Rp Rq fK n α β mu bound
      | _, _ => none
    else none
  else none

/-- **`torsOracle` with a proposed relation checked first.** -/
def torsOracleK (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match ps.find? (goodPrime redAt (searchCert fK n) fK n α β) with
  | some p =>
    match (ps.filter (· ≠ p)).find? (goodPrime redAt (searchCert fK n) fK n α β) with
    | some q => torsWithK redAt ker fK n α β mu bound p q
    | none => none
  | none => none

theorem torsOracleK_eq (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) :
    torsOracleK redAt ker ps bound fK n = torsOracle redAt ps bound fK n := by
  funext l
  unfold torsOracleK torsOracle torsOracleC torsWithK torsWith
  simp only [torsDecideRK_eq]
  generalize goodPrime redAt (searchCert fK n) fK n (fun q ↦ (l.get q).1) (fun q ↦ (l.get q).2.1) = g
  cases List.find? g ps with
  | none => rfl
  | some p =>
    cases List.find? g (List.filter (fun x ↦ decide (x ≠ p)) ps) with
    | none => rfl
    | some q =>
      simp only []
      split_ifs
      · cases redAt p <;> cases redAt q <;> rfl
      all_goals rfl

theorem torsOracleK_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ps : List ℕ) (bound : ℕ) {fK : CPoly K} {n : ℕ} (hsq : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleK redAt ker ps bound fK n) := by
  rw [torsOracleK_eq]
  exact torsOracle_spec redAt hred ps bound hsq hcop

end Oracle

section NF

/-- Horner evaluation modulo `p` on natural numbers. -/
def evalN (p : ℕ) (l : List ℕ) (s : ℕ) : ℕ := l.foldr (fun c acc ↦ (c + s * acc) % p) 0

lemma cast_evalN (p : ℕ) [NeZero p] (s : ℕ) :
    ∀ l : List (ZMod p), ((evalN p (l.map ZMod.val) s : ℕ) : ZMod p) = CPoly.Kron.evalC l (s : ZMod p)
  | [] => by simp [evalN, CPoly.Kron.evalC]
  | c :: l => by
    have ih := cast_evalN p s l
    simp only [evalN, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih, ZMod.natCast_val, ZMod.cast_id', id]
    simp [CPoly.Kron.evalC]

lemma evalN_lt (p : ℕ) (hp : 0 < p) (s : ℕ) : ∀ l : List ℕ, evalN p l s < p
  | [] => by simp [evalN, hp]
  | c :: l => by simp only [evalN, List.foldr_cons]; exact Nat.mod_lt _ hp

lemma evalN_eq_zero_iff (p : ℕ) [NeZero p] (s : ℕ) (l : List (ZMod p)) :
    evalN p (l.map ZMod.val) s = 0 ↔ CPoly.Kron.evalC l (s : ZMod p) = 0 := by
  rw [← cast_evalN, CharP.cast_eq_zero_iff (ZMod p) p]
  constructor
  · rintro h; rw [h]; exact dvd_zero p
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt h (evalN_lt p (Nat.pos_of_ne_zero (NeZero.ne p)) s _)

/-- The first simple root of `c` (derivative `dc`) in `𝔽_p`. -/
def rootSearchP (p : ℕ) (c dc : CPoly (ZMod p)) : Option (ZMod p) :=
  (zmodElems p).find? fun s ↦ CPoly.Kron.evalC c s == 0 && CPoly.Kron.evalC dc s != 0

/-- `rootSearchP` on natural numbers (`p ≠ 0`). -/
def rootSearchN (p : ℕ) (c dc : CPoly (ZMod p)) : Option (ZMod p) :=
  if p = 0 then rootSearchP p c dc else
  ((List.range p).find? fun s ↦
    evalN p (c.map ZMod.val) s == 0 && evalN p (dc.map ZMod.val) s != 0).map (↑)

lemma rootSearchN_eq (p : ℕ) (c dc : CPoly (ZMod p)) : rootSearchN p c dc = rootSearchP p c dc := by
  unfold rootSearchN
  split_ifs with hp
  · rfl
  have : NeZero p := ⟨hp⟩
  unfold rootSearchP zmodElems
  rw [List.find?_map]
  congr 1
  congr 1
  funext s
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, evalN_eq_zero_iff]

/-- `nfRedAt`, the reduction of `M` modulo `p` computed once and the roots searched on `ℕ`. -/
def nfRedAtF {M : CPoly ℚ} (mZ : List ℤ) (p : ℕ) : Option (RedFns p (NFC.NF M)) :=
  (rootSearchN p (Jac.castL p mZ) (CPoly.deriv (Jac.castL p mZ))).map fun s ↦ nfFns p s

@[csimp] theorem nfRedAt_eq_F : @nfRedAt = @nfRedAtF := by
  funext M mZ p
  unfold nfRedAtF
  rw [rootSearchN_eq]
  rfl

end NF

end Sup
