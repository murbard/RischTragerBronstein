import RischTragerBronstein.Mixed.TorsChain

/-!
# The decision with chain certificates, with the multiple `t` computed in small numbers (a191)

`torsDecideCh` (`Mixed/TorsChain.lean`) tests over the field the multiple
`t = gcd(N_p p^e, N_q q^e)`, `e = N_p + N_q`, of the order. With the orders of genus `4`
(`N_p ≈ 10⁷`) the power `p^e` has `10⁸` bits. Since `p^k ∤ N_q` and `q^k ∤ N_p` as soon as
`2^k > max(N_p, N_q)`, the exponent can be cut at `k = Nat.log 2 (max N_p N_q) + 1`:

* **`gcd_mul_pow_trunc`**: for primes `p ≠ q`, `b < p^k`, `a < q^k`, `k ≤ e`:
  `gcd(a p^e, b q^e) = gcd(a p^k, b q^k)`.
* `tFast`, **`tFast_eq`**; `torsDecideChF`, **`torsDecideChF_eq`** (`= torsDecideCh`);
  `torsOracleChF`, **`torsOracleChF_eq`**, **`torsOracleChF_spec`**; `torsOracleKCF`,
  **`torsOracleKCF_spec`** (the statement of `torsOracleKC_spec`).
-/

open Polynomial CPoly CPoly.Kron

namespace Sup

/-- **The exponent of `gcd(a p^e, b q^e)` can be cut.** -/
theorem gcd_mul_pow_trunc {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b k e : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hke : k ≤ e) (hbp : b < p ^ k) (haq : a < q ^ k) :
    Nat.gcd (a * p ^ e) (b * q ^ e) = Nat.gcd (a * p ^ k) (b * q ^ k) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hpk : ∀ j, p ^ j ≠ 0 := fun j ↦ pow_ne_zero _ hp.ne_zero
  have hqk : ∀ j, q ^ j ≠ 0 := fun j ↦ pow_ne_zero _ hq.ne_zero
  -- the valuations of `b` at `p` and of `a` at `q` are below `k`
  have hvb : b.factorization p < k := by
    by_contra hcon
    have : p ^ k ∣ b := (hp.pow_dvd_iff_le_factorization hb0).mpr (not_lt.mp hcon)
    exact absurd (Nat.le_of_dvd hb this) (not_le.mpr hbp)
  have hva : a.factorization q < k := by
    by_contra hcon
    have : q ^ k ∣ a := (hq.pow_dvd_iff_le_factorization ha0).mpr (not_lt.mp hcon)
    exact absurd (Nat.le_of_dvd ha this) (not_le.mpr haq)
  set g := Nat.gcd (a * p ^ e) (b * q ^ e) with hg
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left (mul_ne_zero ha0 (hpk e))
  have hga : g ∣ a * p ^ e := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b * q ^ e := Nat.gcd_dvd_right _ _
  have hfa := (Nat.factorization_le_iff_dvd hg0 (mul_ne_zero ha0 (hpk e))).mpr hga
  have hfb := (Nat.factorization_le_iff_dvd hg0 (mul_ne_zero hb0 (hqk e))).mpr hgb
  rw [Nat.factorization_mul ha0 (hpk e), hp.factorization_pow] at hfa
  rw [Nat.factorization_mul hb0 (hqk e), hq.factorization_pow] at hfb
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ ?_
    · rw [← Nat.factorization_le_iff_dvd hg0 (mul_ne_zero ha0 (hpk k)),
        Nat.factorization_mul ha0 (hpk k), hp.factorization_pow]
      intro ℓ
      have h1 := hfa ℓ
      have h2 := hfb ℓ
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1 h2 ⊢
      by_cases hℓ : p = ℓ
      · subst hℓ
        rw [if_neg (Ne.symm hpq)] at h2
        rw [if_pos rfl]
        omega
      · rw [if_neg hℓ] at h1 ⊢
        exact h1
    · rw [← Nat.factorization_le_iff_dvd hg0 (mul_ne_zero hb0 (hqk k)),
        Nat.factorization_mul hb0 (hqk k), hq.factorization_pow]
      intro ℓ
      have h1 := hfa ℓ
      have h2 := hfb ℓ
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1 h2 ⊢
      by_cases hℓ : q = ℓ
      · subst hℓ
        rw [if_neg hpq] at h1
        rw [if_pos rfl]
        omega
      · rw [if_neg hℓ] at h2 ⊢
        exact h2
  · exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (mul_dvd_mul_left a (pow_dvd_pow p hke)))
      ((Nat.gcd_dvd_right _ _).trans (mul_dvd_mul_left b (pow_dvd_pow q hke)))

/-- `gcd(a p^e, b q^e)`, `e = a + b`, in small numbers. -/
def tFast (p q a b : ℕ) : ℕ :=
  Nat.gcd (a * p ^ (Nat.log 2 (max a b) + 1)) (b * q ^ (Nat.log 2 (max a b) + 1))

theorem tFast_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    tFast p q a b = Nat.gcd (a * p ^ (a + b)) (b * q ^ (a + b)) := by
  have hk : Nat.log 2 (max a b) + 1 ≤ a + b := by
    have h1 : Nat.log 2 (max a b) ≤ max a b := Nat.log_le_self 2 _
    rcases le_total a b with h | h
    · rw [max_eq_right h] at h1 ⊢; omega
    · rw [max_eq_left h] at h1 ⊢; omega
  have hpow : ∀ {r : ℕ}, r.Prime → ∀ m : ℕ, m ≤ max a b →
      m < r ^ (Nat.log 2 (max a b) + 1) := fun {r} hr m hm ↦
    (hm.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)).trans_le
      (Nat.pow_le_pow_left hr.two_le _)
  unfold tFast
  exact (gcd_mul_pow_trunc hp hq hpq ha hb hk (hpow hp b (le_max_right _ _))
    (hpow hq a (le_max_left _ _))).symm

section Decide

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **`torsDecideCh` with `tFast`.** -/
def torsDecideChF (ker : List (CPoly K) → Option (List K)) {q : ℕ} [Fact q.Prime]
    (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ} (α β : Fin r → K)
    (mu : Fin r → ℕ) (cp cq : ChainCert) : Option (Option ℕ) :=
  if 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ chainTestR Rp fK n α β mu cp = true ∧
      chainTestR Rq fK n α β mu cq = true then
    let t := tFast p q cp.N cq.N
    if prinTestKK ker Rp Rq fK n (fK.length - 1) (gammaL α β mu t) (t * ∑ i, mu i) then
      some (some t) else some none
  else none

theorem torsDecideChF_eq (ker : List (CPoly K) → Option (List K)) {q : ℕ} [hq : Fact q.Prime]
    (hpq : p ≠ q) (Rp : RedFns p K) (Rq : RedFns q K) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (cp cq : ChainCert) :
    torsDecideChF ker Rp Rq fK n α β mu cp cq = torsDecideCh ker Rp Rq fK n α β mu cp cq := by
  unfold torsDecideChF torsDecideCh
  by_cases h : 1 ≤ cp.N ∧ 1 ≤ cq.N ∧ chainTestR Rp fK n α β mu cp = true ∧
      chainTestR Rq fK n α β mu cq = true
  · rw [if_pos h, if_pos h]
    simp only [tFast_eq hp.out hq.out hpq h.1 h.2.1]
  · rw [if_neg h, if_neg h]

end Decide

section Oracle

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
variable (cp : CertProv K)

/-- `torsWithCh` with `torsDecideChF`. -/
def torsWithChF (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) (p q : ℕ) (c₁ c₂ : ChainCert) : Option (Option ℕ) :=
  if hp : p.Prime then
    if hq : q.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Fact q.Prime := ⟨hq⟩
      match redAt p, redAt q with
      | some Rp, some Rq => torsDecideChF ker Rp Rq fK n α β mu c₁ c₂
      | _, _ => none
    else none
  else none

theorem torsWithChF_eq (ker : List (CPoly K) → Option (List K)) (fK : CPoly K) (n : ℕ) {r : ℕ}
    (α β : Fin r → K) (mu : Fin r → ℕ) {p q : ℕ} (hpq : p ≠ q) (c₁ c₂ : ChainCert) :
    torsWithChF redAt ker fK n α β mu p q c₁ c₂ = torsWithCh redAt ker fK n α β mu p q c₁ c₂ := by
  unfold torsWithChF torsWithCh
  split_ifs with hp hq
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    rcases redAt p with _ | Rp <;> rcases redAt q with _ | Rq <;> simp only []
    exact torsDecideChF_eq ker hpq Rp Rq fK n α β mu c₁ c₂
  · rfl
  · rfl

/-- **The torsion oracle with chain certificates**, `t` in small numbers. -/
def torsOracleChF (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) : Option (Option ℕ) :=
  let α : Fin l.length → K := fun q ↦ (l.get q).1
  let β : Fin l.length → K := fun q ↦ (l.get q).2.1
  let mu : Fin l.length → ℕ := fun q ↦ (l.get q).2.2
  match hint l with
  | none => none
  | some (p, q, c₁, c₂) =>
    if q ≠ p ∧ goodPrime redAt cp fK n α β p = true ∧ goodPrime redAt cp fK n α β q = true then
      torsWithChF redAt ker fK n α β mu p q c₁ c₂
    else none

theorem torsOracleChF_eq (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert)) (fK : CPoly K) (n : ℕ)
    (l : List (K × K × ℕ)) :
    torsOracleChF redAt cp ker hint fK n l = torsOracleCh redAt cp ker hint fK n l := by
  unfold torsOracleChF torsOracleCh
  simp only []
  rcases hint l with _ | ⟨p, q, c₁, c₂⟩
  · rfl
  simp only []
  split_ifs with hc
  · exact torsWithChF_eq redAt ker fK n _ _ _ (Ne.symm hc.1) c₁ c₂
  · rfl

/-- **`torsOracleChF` is correct**, whatever the proposal. -/
theorem torsOracleChF_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (ker : List (CPoly K) → Option (List K))
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert)) {fK : CPoly K} {n : ℕ}
    (hsq : Squarefree (CPoly.toPoly fK)) (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleChF redAt cp ker hint fK n) := by
  have e : torsOracleChF redAt cp ker hint fK n = torsOracleCh redAt cp ker hint fK n :=
    funext fun l ↦ torsOracleChF_eq redAt cp ker hint fK n l
  rw [e]
  exact torsOracleCh_spec redAt cp hred ker hint hsq hcop

end Oracle

section Front

variable {K : Type*} [Field K] [DecidableEq K] (redAt : (p : ℕ) → Option (RedFns p K))
  (ker : List (CPoly K) → Option (List K))

/-- **The torsion oracle of the front ends with a chain proposal** (`torsOracleKC` with
`torsOracleChF`). -/
def torsOracleKCF (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert))
    (ps : List ℕ) (bound : ℕ) (fK : CPoly K) (n : ℕ) (l : List (K × K × ℕ)) :
    Option (Option ℕ) :=
  match torsOracleChF redAt (searchCert fK n) ker hint fK n l with
  | some r => some r
  | none => torsOracleKH redAt ker ps bound fK n l

/-- **`torsOracleKCF` is correct, whatever the proposal** (the statement of
`torsOracleKH_spec`). -/
theorem torsOracleKCF_spec [CharZero K]
    (hred : ∀ (p : ℕ) [Fact p.Prime] (R : RedFns p K), redAt p = some R →
      ∃ φ : K →+* ℚ_[p], RedValid p R φ)
    (hint : List (K × K × ℕ) → Option (ℕ × ℕ × ChainCert × ChainCert))
    (ps : List ℕ) (bound : ℕ) {fK : CPoly K} {n : ℕ} (hsq : Squarefree (CPoly.toPoly fK))
    (hcop : Nat.Coprime n (fK.length - 1)) :
    TorsSpecN fK n (torsOracleKCF redAt ker hint ps bound fK n) := by
  intro r α β mq hv hinj
  obtain ⟨a₁, b₁⟩ := torsOracleChF_spec redAt (searchCert fK n) hred ker hint hsq hcop r α β mq
    hv hinj
  obtain ⟨a₂, b₂⟩ := torsOracleKH_spec redAt ker hred ps bound hsq hcop r α β mq hv hinj
  unfold torsOracleKCF
  rcases h : torsOracleChF redAt (searchCert fK n) ker hint fK n (gammaL α β mq 1) with _ | o
  · exact ⟨a₂, b₂⟩
  · rw [h] at a₁ b₁
    exact ⟨a₁, b₁⟩

end Front

end Sup
