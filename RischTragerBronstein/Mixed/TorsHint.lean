import RischTragerBronstein.Algebraic.SupRedOracle

/-!
# The torsion oracle with proposed primes and orders

`torsOracle` (`SupRedOracle.lean`) takes the first two primes of good reduction of a list and
finds the orders `m_p`, `m_q` of the reduced divisor by testing `m Γ̄` principal for
`m = 1, 2, …` (`orderSearchR`). The proof of `torsDecideR_spec` uses of these orders only that
`m_p Γ̄` and `m_q Γ̄` are principal. So the primes and the orders can be proposed by untrusted
code, at the cost of two tests modulo the primes instead of `m_p + m_q`:

* `torsDecideH Rp Rq fK n α β mu mp mq`: the tests `mp Γ̄`, `mq Γ̄` principal, then
  `t Γ` principal over `K` for `t = gcd(mp p^(mp+mq), mq q^(mp+mq))`;
  **`torsDecideH_spec`**: the statement of `torsDecideR_spec`.
* `torsOracleH redAt cp hint fK n`: the primes `p ≠ q` and the orders proposed by `hint`, the
  primes checked by `goodPrime`; **`torsOracleH_spec`**: it satisfies `TorsSpecN`.
* `Cantor.hint`: for a hyperelliptic curve `y² = f`, `deg f` odd, the orders of the reduced
  class in `Jac(𝔽_p)` by Cantor's composition and reduction on Mumford representations
  (untrusted), at the primes of good reduction of a list; it proposes the two primes of
  smallest order.

On `y² = x⁵ − x + 1` and the class of `(1, 1) − (0, 1)` the reduced orders are `71` at `5`,
`237` at `11`, `90` at `17` (`3` and `7` have too few points for the certificate of good
reduction): `orderSearchR` needs hundreds of tests of growing size, the proposal two.
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

section Decide

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **The torsion decision at two primes with proposed orders**: `mp Γ̄` and `mq Γ̄` are
tested principal modulo `p` and `q`. -/
def torsDecideH {q : ℕ} [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K)
    (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ) (mp mq : ℕ) : Option (Option ℕ) :=
  if 1 ≤ mp ∧ 1 ≤ mq ∧ prinTestR Rp fK n α β mu mp = true ∧
      prinTestR Rq fK n α β mu mq = true then
    let t := Nat.gcd (mp * p ^ (mp + mq)) (mq * q ^ (mp + mq))
    if prinTestK Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  else none

set_option maxHeartbeats 1600000 in
-- as `torsDecideR_spec`
/-- **Correctness of the torsion decision with proposed orders** (the proof of
`torsDecideR_spec`, which uses the orders only through the two tests). -/
theorem torsDecideH_spec [CharZero K] {q : ℕ} [hq : Fact q.Prime] (hpq : p ≠ q)
    (Rp : RedFns p K) (φp : K →+* ℚ_[p]) (hRp : RedValid p Rp φp)
    (Rq : RedFns q K) (φq : K →+* ℚ_[q]) (hRq : RedValid q Rq φq)
    {fK : CPoly K} {n : ℕ} (hsqK : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) {r : ℕ} {α β : Fin r → K} (mu : Fin r → ℕ)
    (hP : Function.Injective fun i ↦ (α i, β i))
    (hv : ∀ i, β i ≠ 0 ∧ β i ^ n = (CPoly.toPoly fK).eval (α i)) (mp mq : ℕ)
    {gp : ℕ} {xsp ysp : List (ZMod p)} {ζp : ZMod p} {lamp : List (List (ZMod p))}
    (hgp : supCheckR p Rp fK n gp α β xsp ysp ζp lamp)
    {gq : ℕ} {xsq ysq : List (ZMod q)} {ζq : ZMod q} {lamq : List (List (ZMod q))}
    (hgq : supCheckR q Rq fK n gq α β xsq ysq ζq lamq) :
    (∀ N, torsDecideH Rp Rq fK n α β mu mp mq = some (some N) →
      1 ≤ N ∧ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) ∧
    (torsDecideH Rp Rq fK n α β mu mp mq = some none →
      ∀ N, 1 ≤ N → ¬ PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mu N) := by
  have hn2 : 2 ≤ n := hgp.1
  have hn : 0 < n := by omega
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hΓK : ∀ i, (n : K) * β i ^ (n - 1) ≠ 0 ∧ β i ^ n = (CPoly.toPoly fK).eval (α i) :=
    fun i ↦ ⟨mul_ne_zero hnK (pow_ne_zero _ (hv i).1), (hv i).2⟩
  have hdeg := natDegree_of_checkR Rp φp hRp hgp
  unfold torsDecideH
  by_cases hh : 1 ≤ mp ∧ 1 ≤ mq ∧ prinTestR Rp fK n α β mu mp = true ∧
      prinTestR Rq fK n α β mu mq = true
  · rw [if_pos hh]
    obtain ⟨hmp1, hmq1, hmpt, hmqt⟩ := hh
    have hpq' : Nat.Prime p := hp.out
    have ht0 : Nat.gcd (mp * p ^ (mp + mq)) (mq * q ^ (mp + mq)) ≠ 0 :=
      Nat.gcd_ne_zero_left (Nat.mul_ne_zero (by omega) (pow_ne_zero _ hpq'.ne_zero))
    simp only [prinTestK_eq Rp φp hRp Rq φq hRq]
    split_ifs with htest
    · refine ⟨fun N hN ↦ ?_, fun h ↦ (by cases h)⟩
      simp only [Option.some.injEq] at hN
      subst hN
      exact ⟨Nat.one_le_iff_ne_zero.mpr ht0,
        (principalMulN_iff_test fK hn _ α β mu hΓK _).mpr htest⟩
    · refine ⟨fun N hN ↦ (by cases hN), fun _ N hN1 hPN ↦ htest ?_⟩
      -- the reductions
      obtain ⟨Dp, hDpf, hDpα, hDpβ⟩ := supCheckR_spec Rp φp hRp hgp
      obtain ⟨Dq, hDqf, hDqα, hDqβ⟩ := supCheckR_spec Rq φq hRq hgq
      obtain ⟨-, -, hnkp, -, hβkp, hβfp⟩ := zmod_factsR Rp φp hRp hgp
      obtain ⟨-, -, hnkq, -, hβkq, hβfq⟩ := zmod_factsR Rq φq hRq hgq
      have hPp := (principalMulN_iff_test (fK.map Rp.red) hn _ _ _ mu
        (fun i ↦ ⟨mul_ne_zero hnkp (pow_ne_zero _ (hβkp i)), hβfp i⟩) mp).mpr hmpt
      have hPq := (principalMulN_iff_test (fK.map Rq.red) hn _ _ _ mu
        (fun i ↦ ⟨mul_ne_zero hnkq (pow_ne_zero _ (hβkq i)), hβfq i⟩) mq).mpr hmqt
      have hRp' := principal_residue Rp φp Dp hDpf hDpα hDpβ mu hPp
      have hRq' := principal_residue Rq φq Dq hDqf hDqα hDqβ mu hPq
      rw [← hdeg] at hRp' hRq' hPN
      have hd0 : 0 < (CPoly.toPoly fK).natDegree := by rw [hdeg]; exact hgp.2.2.1
      have hcop' : Nat.Coprime n (CPoly.toPoly fK).natDegree := by rw [hdeg]; exact hcop
      have h1 := principal_at_prime_N φp (CPoly.toPoly fK) hn hsqK hd0 hcop' α β mu hΓK Dp mp hRp'
        hN1 hPN
      have h2 := principal_at_prime_N (p := q) φq (CPoly.toPoly fK) hn hsqK hd0 hcop' α β mu hΓK Dq
        mq hRq' hN1 hPN
      have hg := PrincipalMulN.gcd (CPoly.toPoly fK) hn hsqK hd0 hcop' hnK α β mu hP
        (fun i ↦ (hv i).1) (fun i ↦ (hv i).2) h1 h2
      have hmain := PrincipalMulN.of_dvd (CPoly.toPoly fK) hn hsqK hd0 hcop' hnK α β mu hP
        (fun i ↦ (hv i).1) (fun i ↦ (hv i).2)
        (gcd_dvd_gcd_pow hpq' hq.out hpq (by omega) (by omega) _ _) hg
      rw [hdeg] at hmain
      exact (principalMulN_iff_test fK hn _ α β mu hΓK _).mp hmain
  · rw [if_neg hh]
    exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Decide

section Oracle

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cp : CertProv K)

/-- The decision at two given primes with proposed orders. -/
def torsWithH (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K) (mu : Fin r → ℕ)
    (p q mp mq : ℕ) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideH Rp Rq fK n α β mu mp mq
      | _, _ => none
    else none
  else none

/-- **The torsion oracle with a proposal** `hint l = (p, q, mp, mq)`: two primes, checked of
good reduction, and the orders of the reduced divisor, checked by `torsDecideH`. -/
def torsOracleH (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, mp, mq) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true then
      torsWithH redAt fK n α β mu p q mp mq
    else none

set_option maxHeartbeats 1600000 in
-- as `torsOracleC_spec`
/-- **The torsion oracle with a proposal is correct**, whatever the proposal. -/
theorem torsOracleH_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)) {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleH redAt cp hint fK n) := by
  intro r α β mq hv hinj
  set l := gammaL α β mq 1 with hl
  have hlen : l.length = r := by simp [hl, gammaL]
  set e : Fin l.length ≃ Fin r := finCongr hlen with he
  have hget : ∀ q : Fin l.length, l.get q = (α (e q), β (e q), 1 * mq (e q)) := by
    intro q
    simp [hl, gammaL, he]
    exact ⟨rfl, rfl, rfl⟩
  set α' : Fin l.length → K := fun q ↦ (l.get q).1 with hα'
  set β' : Fin l.length → K := fun q ↦ (l.get q).2.1 with hβ'
  set mu' : Fin l.length → ℕ := fun q ↦ (l.get q).2.2 with hmu'
  have eα : α' = fun q ↦ α (e q) := funext fun q ↦ by simp only [hα', hget]
  have eβ : β' = fun q ↦ β (e q) := funext fun q ↦ by simp only [hβ', hget]
  have eμ : mu' = fun q ↦ mq (e q) := funext fun q ↦ by simp only [hmu', hget, one_mul]
  have hiff : ∀ N, PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α' β' mu' N ↔
      PrincipalMulN (CPoly.toPoly fK) n (fK.length - 1) α β mq N := fun N ↦ by
    rw [eα, eβ, eμ]; exact principalMulN_reindex _ _ _ e α β mq N
  have hv' : ∀ i, β' i ≠ 0 ∧ β' i ^ n = (CPoly.toPoly fK).eval (α' i) := fun i ↦ by
    rw [eα, eβ]; exact hv (e i)
  have hinj' : Function.Injective fun i ↦ (α' i, β' i) := by
    intro i j h
    rw [eα, eβ] at h
    exact e.injective (hinj h)
  show (∀ N, torsOracleH redAt cp hint fK n l = some (some N) → _) ∧
    (torsOracleH redAt cp hint fK n l = some none → _)
  unfold torsOracleH
  simp only []
  rcases hint l with _ | ⟨p, q, mp, mq⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩
  simp only []
  split_ifs with hc
  · obtain ⟨hqp, hgp, hgq⟩ := hc
    obtain ⟨hpr, Rp, hRp, gp, xsp, ysp, ζp, lamp, hcp⟩ := goodPrime_spec redAt cp hgp
    obtain ⟨hqr, Rq, hRq, gq, xsq, ysq, ζq, lamq, hcq⟩ := goodPrime_spec redAt cp hgq
    haveI : Fact p.Prime := ⟨hpr⟩
    haveI : Fact q.Prime := ⟨hqr⟩
    obtain ⟨φp, hφp⟩ := hred p Rp hRp
    obtain ⟨φq, hφq⟩ := hred q Rq hRq
    have hspec := torsDecideH_spec (Ne.symm hqp) Rp φp hφp Rq φq hφq hsq hcop mu' hinj' hv'
      mp mq hcp hcq
    unfold torsWithH
    rw [dif_pos hpr, dif_pos hqr]
    simp only [hRp, hRq]
    refine ⟨fun N hN ↦ ?_, fun h N hN hP ↦ hspec.2 h N hN ((hiff N).mpr hP)⟩
    obtain ⟨h1, h2⟩ := hspec.1 N hN
    exact ⟨h1, (hiff N).mp h2⟩
  · exact ⟨fun N hN ↦ (by cases hN), fun h ↦ (by cases h)⟩

end Oracle

/-! ### The proposal for a hyperelliptic curve: orders in `Jac(𝔽_p)` by Cantor's algorithm -/

namespace Cantor

/-- A polynomial modulo `p`, constant coefficient first, no trailing zero. -/
abbrev MP := Array ℕ

def trimAux (a : MP) : ℕ → MP
  | 0 => #[]
  | k + 1 => if a[k]! == 0 then trimAux a k else a.extract 0 (k + 1)

def trim (a : MP) : MP := if a.size > 0 && a[a.size - 1]! != 0 then a else trimAux a a.size

def add (p : ℕ) (a b : MP) : MP :=
  trim ((Array.range (max a.size b.size)).map fun i ↦ (a.getD i 0 + b.getD i 0) % p)

def sub (p : ℕ) (a b : MP) : MP :=
  trim ((Array.range (max a.size b.size)).map fun i ↦ (a.getD i 0 + (p - b.getD i 0 % p)) % p)

def mul (p : ℕ) (a b : MP) : MP :=
  if a.size == 0 || b.size == 0 then #[] else Id.run do
    let mut r : Array ℕ := Array.replicate (a.size + b.size - 1) 0
    for i in [0:a.size] do
      for j in [0:b.size] do
        r := r.modify (i + j) fun v ↦ (v + a[i]! * b[j]!) % p
    return trim r

def powMod (p a e : ℕ) : ℕ := Id.run do
  let mut r := 1
  let mut b := a % p
  let mut e := e
  for _ in [0:64] do
    if e % 2 == 1 then r := r * b % p
    b := b * b % p
    e := e / 2
  return r

def inv (p a : ℕ) : ℕ := powMod p a (p - 2)

/-- Quotient and remainder by `b ≠ 0`. -/
def divMod (p : ℕ) (a b : MP) : MP × MP :=
  if a.size < b.size then (#[], a) else Id.run do
    let db := b.size - 1
    let li := inv p b[db]!
    let n := a.size
    let mut a := a
    let mut q : Array ℕ := Array.replicate (n - db) 0
    for s in [0:n - db] do
      let i := n - 1 - s
      let c := a[i]! * li % p
      q := q.set! (i - db) c
      if c != 0 then
        for j in [0:b.size] do
          a := a.modify (i - db + j) fun v ↦ (v + (p - c) * b[j]!) % p
    return (trim q, trim (a.extract 0 db))

def monic (p : ℕ) (a : MP) : MP :=
  if a.size == 0 then a else
  let li := inv p a[a.size - 1]!
  a.map fun c ↦ c * li % p

def xgcdLoop (p : ℕ) : ℕ → MP × MP × MP → MP × MP × MP → MP × MP × MP
  | 0, x, _ => x
  | f + 1, x, y =>
    if y.1.size == 0 then x else
    let qr := divMod p x.1 y.1
    xgcdLoop p f y (qr.2, sub p x.2.1 (mul p qr.1 y.2.1), sub p x.2.2 (mul p qr.1 y.2.2))

/-- `(g, s, t)` with `s a + t b = g`, `g` monic. -/
def xgcd (p : ℕ) (a b : MP) : MP × MP × MP :=
  let x := xgcdLoop p (a.size + b.size + 2) (a, #[1], #[]) (b, #[], #[1])
  if x.1.size == 0 then x else
  let li := inv p x.1[x.1.size - 1]!
  let sc := fun (y : MP) ↦ y.map fun c ↦ c * li % p
  (sc x.1, sc x.2.1, sc x.2.2)

def reduceLoop (p g : ℕ) (f : MP) : ℕ → MP × MP → MP × MP
  | 0, D => D
  | k + 1, D =>
    if D.1.size - 1 ≤ g then D else
    let u := monic p (divMod p (sub p f (mul p D.2 D.2)) D.1).1
    reduceLoop p g f k (u, (divMod p (sub p #[] D.2) u).2)

/-- Cantor's composition and reduction on `y² = f`, `deg f = 2g + 1`. -/
def compose (p g : ℕ) (f : MP) (D1 D2 : MP × MP) : MP × MP :=
  let x1 := xgcd p D1.1 D2.1
  let x2 := xgcd p x1.1 (add p D1.2 D2.2)
  let d := x2.1
  let s1 := mul p x2.2.1 x1.2.1
  let s2 := mul p x2.2.1 x1.2.2
  let u := (divMod p (mul p D1.1 D2.1) (mul p d d)).1
  let num := add p (add p (mul p (mul p s1 D1.1) D2.2) (mul p (mul p s2 D2.1) D1.2))
    (mul p x2.2.2 (add p (mul p D1.2 D2.2) f))
  reduceLoop p g f (D1.1.size + D2.1.size + 2) (u, (divMod p (divMod p num d).1 u).2)

def orderLoop (p g : ℕ) (f : MP) (D : MP × MP) : ℕ → MP × MP → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, E, m => if E.1.size == 1 then some m else orderLoop p g f D k (compose p g f E D) (m + 1)

/-- The order (at most `maxOrd`) of the class of `∑ mᵢ ((aᵢ, bᵢ) − ∞)` in `Jac(𝔽_p)`. -/
def order (p : ℕ) (f : List ℕ) (pts : List (ℕ × ℕ × ℕ)) (maxOrd : ℕ) : Option ℕ :=
  let fm := trim (f.toArray.map (· % p))
  let g := (fm.size - 1) / 2
  let D := pts.foldl (fun (D : MP × MP) (pt : ℕ × ℕ × ℕ) ↦
    (List.range pt.2.2).foldl (fun D _ ↦
      compose p g fm D (#[(p - pt.1 % p) % p, 1], trim #[pt.2.1 % p])) D) (#[1], #[])
  orderLoop p g fm D maxOrd D 1

end Cantor

section Hint

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cp : CertProv K)

/-- **The proposal** (untrusted) for `y² = f`, `deg f` odd: among the first `np` primes of good
reduction of `ps` where the order of the reduced class is at most `maxOrd`, the two of smallest
order. -/
def Cantor.hint (ps : List ℕ) (np maxOrd : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  if n ≠ 2 ∨ fK.length % 2 = 1 then none else
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let ords := ((ps.filter (goodPrime redAt cp fK n α β)).filterMap fun p ↦
    match redAt p with
    | some R => (Cantor.order p (fK.map fun c ↦ (R.red c).val)
        (l.map fun q ↦ ((R.red q.1).val, (R.red q.2.1).val, q.2.2)) maxOrd).map fun m ↦ (p, m)
    | none => none).take np
  let best := fun (os : List (ℕ × ℕ)) ↦
    os.foldl (fun (b : Option (ℕ × ℕ)) o ↦
      match b with
      | none => some o
      | some b => if o.2 < b.2 then some o else some b) none
  match best ords with
  | none => none
  | some o1 =>
    match best (ords.filter (· != o1)) with
    | none => none
    | some o2 => some (o1.1, o2.1, o1.2, o2.2)

end Hint

end Sup
