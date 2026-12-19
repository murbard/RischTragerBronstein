import RischTragerBronstein.Algebraic.SupTorsRedO
import RischTragerBronstein.Mixed.TorsHint

/-!
# The torsion oracle of the front ends with proposed orders (a175)

`torsOracleK` (`Algebraic/SupTorsRedO.lean`) finds the orders `m_p`, `m_q` of the reduced divisor
at the first two primes of good reduction by `orderSearchR`: one exact principality test
(`prinTestR`, an elimination on lists over `𝔽_p`) per step `m = 1, 2, …`. Over a number field of
degree 6 the first primes with a reduction are large (`61`, `67` for `ℚ(∛9, ζ₃)`), the orders are
of the size of the prime, and the search does not finish (`(1 − x³)^{1/3}/(x + 2)`).

`torsDecideH_spec` (`Mixed/TorsHint.lean`) uses of the orders only that `m_p Γ̄` and `m_q Γ̄` are
principal. Here the orders are proposed by untrusted code and checked by two tests:

* `KerP.kerModP`, `kerTest`, `nullSearch_ne_none_of_kerTest` (moved here from
  `Mixed/TorsFast.lean`, unchanged): a kernel vector modulo `p` by one elimination on arrays,
  checked;
* `kerPrin`: the checked relation on the columns `colsNH` (a166: jets by Miller's recurrence);
  `prinTestRH` (`kerPrin`, else the search of `prinTestR`), **`prinTestRH_eq`**:
  `prinTestRH = prinTestR`;
* `torsDecideHK`, `torsWithHK`, `torsOracleHK` (`torsOracleH` with `prinTestRH` and the proposed
  relation over the field of `prinTestKK`), **`torsOracleHK_eq`**: `= torsOracleH`,
  **`torsOracleHK_spec`**: it satisfies `TorsSpecN` whatever the proposal;
* `ordHint` (untrusted), on a curve of genus 1 (`(n, deg f) = (2, 3)` or `(3, 2)`): at the first
  three primes of good reduction below `B + 100`, the order of the reduced divisor from the number
  of points `#C(𝔽_p)` (a multiple of the order), divided by its prime factors as long as
  `kerPrin` accepts; and the pair of primes with the smallest multiple
  `t = gcd(m_p p^(m_p+m_q), m_q q^(m_p+m_q))`. No proposal in higher genus (the orders are of the
  size of `#Jac(𝔽_p) ≈ p^g`): there `torsOracleKH` is `torsOracleK`;
* `torsOracleKH` (the proposal first, then `torsOracleK`), **`torsOracleKH_spec`**: the
  statement of `torsOracleK_spec`. The front ends of `SupMobFront.lean`, `SupMobFrontIota.lean`,
  `SupFrontOracleFirst.lean` use it in place of `torsOracleK`.

A non-torsion answer `some none` of `torsOracleHK` is certified by `torsDecideH_spec`: good
reduction at two primes `p ≠ q` (`goodPrime`, `supCheckR`), `m_p Γ̄` and `m_q Γ̄` principal, and
`t Γ` not principal over the field.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

/-! ### A kernel vector modulo `p` (untrusted) -/

namespace KerP

/-- **A non-zero kernel vector modulo `p`** of the matrix whose columns are `cols` (entries
reduced modulo `p`; untrusted): forward elimination on a flat array up to the first column that
is not a pivot, then back substitution with that column's coordinate `1`. `none`: the columns are
independent modulo `p` (or `p` is not prime and an inverse fails: the caller checks). -/
def kerModP (p : ℕ) (cols : List (List ℕ)) : Option (List ℕ) := Id.run do
  let c := cols.length
  let r := cols.foldl (fun m v ↦ max m v.length) 0
  let cA : Array (Array ℕ) := cols.toArray.map List.toArray
  let mut A : Array ℕ := Array.replicate (r * c) 0
  for j in [0:c] do
    let v := cA[j]!
    for i in [0:v.size] do
      A := A.set! (i * c + j) (v[i]! % p)
  let mut piv : Array ℕ := #[]
  let mut row := 0
  let mut free := c
  for j in [0:c] do
    let mut k := r
    for i in [row:r] do
      if A[i * c + j]! != 0 then
        k := i
        break
    if k == r then
      free := j
      break
    if k != row then
      for t in [j:c] do
        let a := A[k * c + t]!
        A := A.set! (k * c + t) A[row * c + t]!
        A := A.set! (row * c + t) a
    let inv := Cantor.powMod p A[row * c + j]! (p - 2)
    for t in [j:c] do
      A := A.set! (row * c + t) (A[row * c + t]! * inv % p)
    for i in [row + 1:r] do
      let fct := A[i * c + j]!
      if fct != 0 then
        let g := p - fct
        for t in [j:c] do
          A := A.set! (i * c + t) ((A[i * c + t]! + g * A[row * c + t]!) % p)
    piv := piv.push j
    row := row + 1
  if free == c then return none
  let mut x : Array ℕ := Array.replicate c 0
  x := x.set! free 1
  for s in [0:row] do
    let t := row - 1 - s
    let pc := piv[t]!
    let mut acc := 0
    for u in [pc + 1:free + 1] do
      acc := (acc + A[t * c + u]! * x[u]!) % p
    x := x.set! pc ((p - acc) % p)
  return some x.toList

end KerP

section Rel

variable {F : Type*} [Field F] [DecidableEq F]

/-- `∑ cᵢ vᵢ` in `CPoly`. -/
def lcombL (cs : List F) (vs : List (CPoly F)) : CPoly F :=
  (List.zipWith (fun c v ↦ smul c v) cs vs).foldr add []

lemma toPoly_lcombL : ∀ (cs : List F) (vs : List (CPoly F)), toPoly (lcombL cs vs) = lcomb cs vs
  | [], vs => by simp [lcombL, lcomb]
  | x :: cs, [] => by simp [lcombL, lcomb]
  | x :: cs, v :: vs => by
    have ih := toPoly_lcombL cs vs
    simp only [lcombL, lcomb, List.zipWith_cons_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    rw [toPoly_add, toPoly_smul, ih]

/-- **A checked relation makes the search succeed.** -/
theorem nullSearch_ne_none_of_rel (cols : List (CPoly F)) (cs : List F)
    (hl : cs.length = cols.length) (hnz : cs.any (· != 0) = true)
    (h0 : isZero (lcombL cs cols) = true) : nullSearch cols ≠ none := by
  obtain ⟨c, hc, hc0⟩ := List.any_eq_true.mp hnz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  refine nullSearch_complete (RingHom.id F) cols cs hl ⟨j, hl ▸ hj, ?_⟩ ?_
  · rw [List.getD_eq_getElem _ _ hj]
    simpa using hc0
  · have e : lcombS (RingHom.id F) cs cols = lcomb cs cols := by simp [lcombS, lcomb]
    rw [e, ← toPoly_lcombL]
    exact (isZero_iff _).mp h0

end Rel

section Test

/-- **The relation proposed by `kerModP`, checked.** -/
def kerTest (p : ℕ) [Fact p.Prime] (cols : List (CPoly (ZMod p))) : Bool :=
  match KerP.kerModP p (cols.map fun v ↦ v.map ZMod.val) with
  | some cs0 =>
    let cs : List (ZMod p) := cs0.map fun a ↦ (a : ZMod p)
    cs.length == cols.length && cs.any (· != 0) && isZero (lcombL cs cols)
  | none => false

lemma nullSearch_ne_none_of_kerTest {p : ℕ} [Fact p.Prime] (cols : List (CPoly (ZMod p))) (h : kerTest p cols = true) :
    nullSearch cols ≠ none := by
  unfold kerTest at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact nullSearch_ne_none_of_rel cols _ h.1.1 h.1.2 h.2
  · cases h

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [DecidableEq K]

/-- **A checked relation among the columns of "`m Γ̄` is principal" modulo `p`** (the columns by
`colsNH`). `true` proves the divisor principal (`prinTestRH_eq`); `false` proves nothing. -/
def kerPrin (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mq : Fin r → ℕ) (m : ℕ) : Bool :=
  kerTest p (colsNH (fK.map R.red) n (fK.length - 1)
    (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mq m) (m * ∑ q, mq q))

/-- **The test "`m Γ̄` is principal" modulo `p`, a checked relation first** (else the search of
`prinTestR`). -/
def prinTestRH (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mq : Fin r → ℕ) (m : ℕ) : Bool :=
  kerPrin R fK n α β mq m ||
    (nullSearch (colsN (fK.map R.red) n (fK.length - 1)
      (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mq m) (m * ∑ q, mq q))).isSome

/-- **`prinTestRH` is `prinTestR`.** -/
theorem prinTestRH_eq (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mq : Fin r → ℕ) (m : ℕ) : prinTestRH R fK n α β mq m = prinTestR R fK n α β mq m := by
  unfold prinTestRH prinTestR supPrincipalC kerPrin
  simp only [colsNH_eq]
  cases h : kerTest p (colsN (fK.map R.red) n (fK.length - 1)
    (gammaL (fun q ↦ R.red (α q)) (fun q ↦ R.red (β q)) mq m) (m * ∑ q, mq q))
  · simp
  · simp only [Bool.true_or]
    exact (Option.isSome_iff_ne_none.mpr (nullSearch_ne_none_of_kerTest _ h)).symm

end Test

/-! ### The oracle by proposal with the checked relations -/

section Oracle

variable {K : Type*} [Field K] [DecidableEq K]

/-- `torsDecideH` with `prinTestRH` and `prinTestKK`. -/
def torsDecideHK (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mu : Fin r → ℕ) (mp mq : ℕ) : Option (Option ℕ) :=
  if 1 ≤ mp ∧ 1 ≤ mq ∧ prinTestRH Rp fK n α β mu mp = true ∧
      prinTestRH Rq fK n α β mu mq = true then
    let t := Nat.gcd (mp * p ^ (mp + mq)) (mq * q ^ (mp + mq))
    if prinTestKK ker Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  else none

theorem torsDecideHK_eq (ker : List (CPoly K) → Option (List K)) {p q : ℕ} [Fact p.Prime]
    [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (mp mq : ℕ) :
    torsDecideHK ker Rp Rq fK n α β mu mp mq = torsDecideH Rp Rq fK n α β mu mp mq := by
  unfold torsDecideHK torsDecideH
  simp only [prinTestRH_eq, prinTestKK_eq]

variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- `torsWithH` with `torsDecideHK`. -/
def torsWithHK (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (p q mp mq : ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideHK ker Rp Rq fK n α β mu mp mq
      | _, _ => none
    else none
  else none

theorem torsWithHK_eq (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (p q mp mq : ℕ) :
    torsWithHK redAt ker fK n α β mu p q mp mq = torsWithH redAt fK n α β mu p q mp mq := by
  unfold torsWithHK torsWithH
  simp only [torsDecideHK_eq] <;> rfl

/-- **The torsion oracle by proposal with the checked relations** (`torsOracleH` with
`torsWithHK`). -/
def torsOracleHK (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, mp, mq) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true then
      torsWithHK redAt ker fK n α β mu p q mp mq
    else none

/-- **`torsOracleHK` is `torsOracleH`.** -/
theorem torsOracleHK_eq (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K) (n : ℕ) :
    torsOracleHK redAt cp ker hint fK n = torsOracleH redAt cp hint fK n := by
  funext l
  unfold torsOracleHK torsOracleH
  simp only [torsWithHK_eq] <;> rfl

/-- **`torsOracleHK` is correct, whatever the proposals** (`torsOracleH_spec`). -/
theorem torsOracleHK_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleHK redAt cp ker hint fK n) := by
  rw [torsOracleHK_eq]
  exact torsOracleH_spec redAt cp hred hint hsq hcop

end Oracle

/-! ### The proposal (untrusted): orders of the reduced divisor -/

namespace OrdHint

/-- `1 + #{(x, y) ∈ 𝔽_p² : yⁿ = f(x)}`: the number of points of the curve over `𝔽_p` when it has
one point at infinity (`gcd(n, deg f) = 1`). -/
def ptCount (p n : ℕ) (f : List ℕ) : ℕ := Id.run do
  let mut cnt : Array ℕ := Array.replicate p 0
  for y in [0:p] do
    let v := Cantor.powMod p y n
    cnt := cnt.modify v (· + 1)
  let mut N := 1
  for x in [0:p] do
    let v := f.foldr (fun c acc ↦ (c + x * acc) % p) 0
    N := N + cnt[v]!
  return N

/-- From a multiple `N` of the order, the order: `N` divided by its prime factors as long as
`test` accepts the quotient. -/
def redOrd (test : ℕ → Bool) (N : ℕ) : ℕ := Id.run do
  let mut m := N
  let mut rest := N
  let mut l := 2
  let mut ok := true
  for _ in [0:N] do
    if rest ≤ 1 then break
    if rest % l == 0 then
      rest := rest / l
      if ok && test (m / l) then m := m / l else ok := false
    else
      l := l + 1
      ok := true
  return m

variable {K : Type*} [Field K] [DecidableEq K]

/-- A proposed `m ≥ 1` with `m Γ̄` principal modulo `p` (accepted by `kerPrin`) on a curve of
genus 1; no proposal in higher genus (there the order search of `torsOracleK` runs as before:
the orders are of the size of `#Jac(𝔽_p) ≈ p^g`, out of reach of a test by linear algebra). -/
def ordAt {p : ℕ} [Fact p.Prime] (R : RedFns p K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) : Option ℕ :=
  let d := fK.length - 1
  if (n = 2 ∧ d = 3) ∨ (n = 3 ∧ d = 2) then
    let N := ptCount p n (fK.map fun c ↦ (R.red c).val)
    let m := redOrd (kerPrin R fK n α β mu) N
    if 1 ≤ m ∧ kerPrin R fK n α β mu m then some m else none
  else none

variable (redAt : (p : ℕ) → Option (RedFns p K)) (cp : CertProv K)

/-- The proposed order at `p`. -/
def ordP (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ) (p : ℕ) :
    Option (ℕ × ℕ) :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    match redAt p with
    | some R =>
      if goodPrime redAt cp fK n α β p then (ordAt R fK n α β mu).map fun m ↦ (p, m)
      else none
    | none => none
  else none

/-- The first `k` answers of `g` along a list. -/
def firstK {τ : Type} (g : ℕ → Option τ) : ℕ → List ℕ → List τ
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, p :: ps =>
    match g p with
    | some o => o :: firstK g k ps
    | none => firstK g (k + 1) ps

/-- The multiple tested over the field. -/
def tOf (a b : ℕ × ℕ) : ℕ := Nat.gcd (a.2 * a.1 ^ (a.2 + b.2)) (b.2 * b.1 ^ (a.2 + b.2))

/-- The pair of smallest `tOf`. -/
def bestPair : List (ℕ × ℕ) → Option ((ℕ × ℕ) × (ℕ × ℕ))
  | [] => none
  | a :: rest =>
    let here := rest.foldl (fun (b : Option ((ℕ × ℕ) × (ℕ × ℕ))) o ↦
      match b with
      | none => some (a, o)
      | some c => if tOf a o < tOf c.1 c.2 then some (a, o) else some c) none
    match here, bestPair rest with
    | some c, some c' => if tOf c'.1 c'.2 < tOf c.1 c.2 then some c' else some c
    | some c, none => some c
    | none, c' => c'

/-- **The proposal** (untrusted): the orders at the first three primes of good reduction of `ps`
with a proposed order, and the pair with the smallest multiple. -/
def ordHint (ps : List ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  let d := fK.length - 1
  if (n = 2 ∧ d = 3) ∨ (n = 3 ∧ d = 2) then
    let α : Fin l.length → K := fun q ↦ (l.get q).1
    let β : Fin l.length → K := fun q ↦ (l.get q).2.1
    let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
    let ords := firstK (ordP redAt cp fK n α β mu) 3 ps
    (bestPair ords).map fun c ↦ (c.1.1, c.2.1, c.1.2, c.2.2)
  else none

end OrdHint

/-! ### The oracle of the front ends: the proposal first -/

section Front

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
  (ker : List (CPoly K) → Option (List K))

/-- The primes of the proposal for a front end of bound `B`. -/
def hintPs (B : ℕ) : List ℕ := (List.range (B + 100)).filter fun p ↦ decide p.Prime

/-- **The torsion oracle of the front ends**: `torsOracleHK` on the proposal `ordHint`, then
`torsOracleK` (the order search). -/
def torsOracleKH (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (Option ℕ) :=
  match torsOracleHK redAt (searchCert fK n) ker
      (OrdHint.ordHint redAt (searchCert fK n) (hintPs bound) fK n) fK n l with
  | some r => some r
  | none => torsOracleK redAt ker ps bound fK n l

/-- **`torsOracleKH` is correct** (the statement of `torsOracleK_spec`). -/
theorem torsOracleKH_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ps : List ℕ) (bound : ℕ) {fK : CPoly K} {n : ℕ} (hsq : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleKH redAt ker ps bound fK n) := by
  intro r α β mq hv hinj
  obtain ⟨a₁, b₁⟩ := torsOracleHK_spec redAt (searchCert fK n) hred ker
    (OrdHint.ordHint redAt (searchCert fK n) (hintPs bound) fK n) hsq hcop r α β mq hv hinj
  obtain ⟨a₂, b₂⟩ := torsOracleK_spec redAt ker hred ps bound hsq hcop r α β mq hv hinj
  unfold torsOracleKH
  rcases h : torsOracleHK redAt (searchCert fK n) ker
      (OrdHint.ordHint redAt (searchCert fK n) (hintPs bound) fK n) fK n
      (gammaL α β mq 1) with _ | o
  · exact ⟨a₂, b₂⟩
  · rw [h] at a₁ b₁
    exact ⟨a₁, b₁⟩

end Front

end Sup
