import RischTragerBronstein.Computable.GResidueTest
import RischTragerBronstein.Mixed.GenAnti

/-!
# Fraction-free residue certificates over a computable model

At height 4 the codes of fractions (`COps.monomial` four times, with or without the gcd
normalisation `GPoly.redFrac`) grow beyond use as soon as a Bézout identity is computed. Here
everything is done with **polynomial codes** (denominators `1` at every level): additions,
products and derivatives only. The integrand `B/D` comes from a tree by `rdC` (a fraction of two
polynomials in the top variable, inverses swapping them), and the residue polynomial is found by
Cramer's rule on pseudo-remainders (`solveMod`, untrusted). Every fact used by the proofs is an
identity of polynomial codes tested by `GPoly.isZero` in the model:

* `congChk W s Q e`: `lc(s)ᵉ W = Q s` (`congChk_spec`);
* `NCert`, `nChk`: `D = Xᵏ sd`, `sd(0) ≠ 0`, `u₀ sd′ ≡ c₀`, `u₁ Xᵏ ≡ c₁`, `u₂ sd′ ≡ c₂ u₁ B`
  modulo `sd`, and a pseudo-remainder `R ≠ 0`, `deg R < deg sd`, of
  `T̃ = (q (u₂)^κ − q′ u₂) ∂sd − q ∂u₂ sd^κ`, `q = c₂ c₁` — the residue test of `B/(Xᵏ sd)`
  multiplied by `q²`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GPoly

variable {α : Type*} (O : COps α)

/-- `c ^ k` in the operations. -/
def powC (c : α) : ℕ → α
  | 0 => O.one
  | k + 1 => O.mul (powC c k) c

/-- **Pseudo-division** (not trusted): `lc(s)^e a = q s + r`, `deg r < deg s`. -/
def premAux (s : GPoly α) (ls : α) (n : ℕ) :
    ℕ → GPoly α → GPoly α → ℕ → GPoly α × GPoly α × ℕ
  | 0, q, a, e => (q, a, e)
  | fuel + 1, q, a, e =>
    let a := trim O a
    if a.length ≤ n then (q, a, e)
    else
      let m := monomial O (a.length - 1 - n) (lead O a)
      premAux s ls n fuel (add O (smul O ls q) m) (sub O (smul O ls a) (mul O m s)) (e + 1)

/-- Pseudo-division by `s` (not trusted). -/
def prem (a s : GPoly α) : GPoly α × GPoly α × ℕ :=
  let s := trim O s
  premAux O s (lead O s) (s.length - 1) (a.length + 1) [] a 0

/-- Remove column `j`. -/
def dropCol (j : ℕ) (rows : List (List α)) : List (List α) :=
  rows.map fun r ↦ r.eraseIdx j

/-- **Determinant** by expansion along the first row (not trusted). -/
def detL : List (List α) → α
  | [] => O.one
  | r :: rows =>
    (List.range r.length).foldl (fun acc j ↦
      let t := O.mul (r.getD j O.zero) (detL (dropCol j rows))
      if j % 2 = 0 then O.add acc t else O.add acc (O.neg t)) O.zero
  termination_by rows => rows.length
  decreasing_by simp [dropCol]

/-- `Xʲ p`. -/
def shiftX (j : ℕ) (p : GPoly α) : GPoly α := List.replicate j O.zero ++ p

/-- **Solve `ũ M ≡ q · rhs (mod s)`** (not trusted): Cramer's rule on the pseudo-remainders of
`Xʲ M`, `j < deg s`, brought to a common power of the leading coefficient. -/
def solveMod (M rhs s : GPoly α) : GPoly α × α :=
  let s := trim O s
  let n := s.length - 1
  let ls := lead O s
  let cols := (List.range n).map fun j ↦ prem O (shiftX O j M) s
  let rr := prem O rhs s
  let E := (rr :: cols).foldl (fun k c ↦ max k c.2.2) 0
  let colR := cols.map fun c ↦ smul O (powC O ls (E - c.2.2)) c.2.1
  let y := smul O (powC O ls (E - rr.2.2)) rr.2.1
  let A := (List.range n).map fun i ↦ colR.map fun c ↦ c.getD i O.zero
  let yv := (List.range n).map fun i ↦ y.getD i O.zero
  (( List.range n).map fun j ↦ detL O (A.zipWith (fun row yi ↦ row.set j yi) yv), detL O A)

/-- The quotient of a pseudo-division and its exponent (not trusted). -/
def exactQ (W s : GPoly α) : GPoly α × ℕ :=
  let r := prem O W s
  (r.1, r.2.2)

/-- **The check of a congruence** `lc(s)ᵉ W = Q s`. -/
def congChk (W s Q : GPoly α) (e : ℕ) : Bool :=
  isZero O (sub O (smul O (powC O (lead O (trim O s)) e) W) (mul O Q s))

/-- **The check of a pseudo-division** `lc(s)ᵉ W = Q s + R`. -/
def remChk (W s Q R : GPoly α) (e : ℕ) : Bool :=
  isZero O (sub O (smul O (powC O (lead O (trim O s)) e) W) (add O (mul O Q s) R))

/-! ### Reading a tree as a fraction of two polynomials -/

/-- `num/den` of a tree, both polynomial codes; an inverse swaps them (`0⁻¹ = 0`). -/
def rdC (atomP : ℕ → GPoly α × GPoly α) (cstP : ℚ → GPoly α × GPoly α) : GenAnti.ME →
    GPoly α × GPoly α
  | .atom n => atomP n
  | .cst q => cstP q
  | .add a b =>
    let p := rdC atomP cstP a
    let q := rdC atomP cstP b
    (add O (mul O p.1 q.2) (mul O q.1 p.2), mul O p.2 q.2)
  | .mul a b =>
    let p := rdC atomP cstP a
    let q := rdC atomP cstP b
    (mul O p.1 q.1, mul O p.2 q.2)
  | .neg a =>
    let p := rdC atomP cstP a
    (neg O p.1, p.2)
  | .inv a =>
    let p := rdC atomP cstP a
    if isZero O p.1 then ([], [O.one]) else (p.2, p.1)

/-! ### The certificate of a non-constant residue -/

/-- The data (all found by `nFind`, none trusted). -/
structure NCert (α : Type*) where
  k : ℕ
  sd : GPoly α
  u0 : GPoly α
  c0 : α
  Q0 : GPoly α
  e0 : ℕ
  u1 : GPoly α
  c1 : α
  Q1 : GPoly α
  e1 : ℕ
  u2 : GPoly α
  c2 : α
  Q2 : GPoly α
  e2 : ℕ
  Qr : GPoly α
  Rm : GPoly α
  er : ℕ

/-- `T̃ = (q u₂^κ − q′ u₂) ∂sd − q ∂u₂ sd^κ`, `q = c₂ c₁`. -/
def tTil (u2 sd : GPoly α) (q : α) : GPoly α :=
  sub O (mul O (sub O (smul O q (mapD O u2)) (smul O (O.deriv q) u2)) (derivX O sd))
    (smul O q (mul O (derivX O u2) (mapD O sd)))

/-- **The search** (not trusted). -/
def nFind (w B D : GPoly α) : NCert α :=
  let Dt := trim O D
  let k := (Dt.takeWhile O.isZero).length
  let sd := Dt.drop k
  let sdp := derivT O w sd
  let s0 := solveMod O sdp [O.one] sd
  let q0 := exactQ O (sub O (mul O s0.1 sdp) [s0.2]) sd
  let s1 := solveMod O (shiftX O k [O.one]) [O.one] sd
  let q1 := exactQ O (sub O (mul O s1.1 (shiftX O k [O.one])) [s1.2]) sd
  let bt := mul O s1.1 B
  let s2 := solveMod O sdp bt sd
  let q2 := exactQ O (sub O (mul O s2.1 sdp) (smul O s2.2 bt)) sd
  let pr := prem O (tTil O s2.1 sd (O.mul s2.2 s1.2)) sd
  { k := k, sd := sd, u0 := s0.1, c0 := s0.2, Q0 := q0.1, e0 := q0.2,
    u1 := s1.1, c1 := s1.2, Q1 := q1.1, e1 := q1.2,
    u2 := s2.1, c2 := s2.2, Q2 := q2.1, e2 := q2.2, Qr := pr.1, Rm := pr.2.1, er := pr.2.2 }

/-- **The check.** -/
def nChk (w B D : GPoly α) (c : NCert α) : Bool :=
  !isZero O c.Rm && isZero O (sub O D (shiftX O c.k c.sd)) && !O.isZero (c.sd.headD O.zero) &&
    !O.isZero c.c0 && congChk O (sub O (mul O c.u0 (derivT O w c.sd)) [c.c0]) c.sd c.Q0 c.e0 &&
    !O.isZero c.c1 &&
      congChk O (sub O (mul O c.u1 (shiftX O c.k [O.one])) [c.c1]) c.sd c.Q1 c.e1 &&
    !O.isZero c.c2 &&
      congChk O (sub O (mul O c.u2 (derivT O w c.sd)) (smul O c.c2 (mul O c.u1 B))) c.sd
        c.Q2 c.e2 &&
    remChk O (tTil O c.u2 c.sd (O.mul c.c2 c.c1)) c.sd c.Qr c.Rm c.er &&
    decide ((trim O c.Rm).length < (trim O c.sd).length)

/-! ### Correctness of the checks -/

variable {K : Type*} [Field K] [Differential K] {O} (M : CField α K O)

lemma sem_powC (c : α) : ∀ k, M.sem (powC O c k) = M.sem c ^ k
  | 0 => by simp [powC, M.sem_one]
  | k + 1 => by rw [powC, M.sem_mul, sem_powC c k, pow_succ]

lemma toPoly_shiftX (j : ℕ) (p : GPoly α) : toPoly M (shiftX O j p) = X ^ j * toPoly M p := by
  induction j with
  | zero => simp [shiftX]
  | succ j ih =>
    rw [shiftX, List.replicate_succ, List.cons_append, toPoly_cons, M.sem_zero, map_zero,
      zero_add, ← shiftX, ih, pow_succ]
    ring

lemma congChk_spec {W s Q : GPoly α} {e : ℕ} (h : congChk O W s Q e = true) :
    C (M.sem (lead O (trim O s))) ^ e * toPoly M W = toPoly M Q * toPoly M s := by
  have h1 := (isZero_iff M _).mp h
  rw [toPoly_sub, toPoly_smul, toPoly_mul, sem_powC, C_pow] at h1
  linear_combination h1

lemma remChk_spec {W s Q R : GPoly α} {e : ℕ} (h : remChk O W s Q R e = true) :
    C (M.sem (lead O (trim O s))) ^ e * toPoly M W = toPoly M Q * toPoly M s + toPoly M R := by
  have h1 := (isZero_iff M _).mp h
  rw [toPoly_sub, toPoly_smul, toPoly_add, toPoly_mul, sem_powC, C_pow] at h1
  linear_combination h1

/-- The leading coefficient of a nonzero `s` is a unit. -/
lemma lead_ne_zero {s : GPoly α} (hs : toPoly M s ≠ 0) : M.sem (lead O (trim O s)) ≠ 0 :=
  (natDegree_toPoly_of_trim_ne_nil M (fun h0 ↦ hs ((trim_eq_nil_iff M s).mp h0))).2.2

/-- The value of `T̃`. -/
lemma toPoly_tTil (u2 sd : GPoly α) (q : α) :
    toPoly M (tTil O u2 sd q) = (C (M.sem q) * mapCoeffs (toPoly M u2) -
      C (M.sem q)′ * toPoly M u2) * derivative (toPoly M sd) -
      C (M.sem q) * (derivative (toPoly M u2) * mapCoeffs (toPoly M sd)) := by
  simp only [tTil, toPoly_sub, toPoly_mul, toPoly_smul, toPoly_mapD, toPoly_derivX, M.sem_deriv]

/-- **The reading.** In a field `L` with an evaluation `ev` of the polynomials that is injective
on the polynomials of codes: the denominator is not zero and the value is `ev num / ev den`. -/
theorem rdC_spec {L : Type*} [Field L] [Differential L] [CharZero L] (ev : K[X] →+* L)
    (hev : ∀ p : GPoly α, ev (toPoly M p) = 0 → toPoly M p = 0)
    (atomP : ℕ → GPoly α × GPoly α) (cstP : ℚ → GPoly α × GPoly α) (g : ℕ → L)
    (hat : ∀ n, toPoly M (atomP n).2 ≠ 0 ∧
      g n = ev (toPoly M (atomP n).1) / ev (toPoly M (atomP n).2))
    (hcs : ∀ q, toPoly M (cstP q).2 ≠ 0 ∧
      (q : L) = ev (toPoly M (cstP q).1) / ev (toPoly M (cstP q).2)) :
    ∀ e : GenAnti.ME, toPoly M (rdC O atomP cstP e).2 ≠ 0 ∧
      e.ev g = ev (toPoly M (rdC O atomP cstP e).1) / ev (toPoly M (rdC O atomP cstP e).2)
  | .atom n => hat n
  | .cst q => hcs q
  | .add a b => by
    obtain ⟨ha0, ha⟩ := rdC_spec ev hev atomP cstP g hat hcs a
    obtain ⟨hb0, hb⟩ := rdC_spec ev hev atomP cstP g hat hcs b
    have ha0' : ev (toPoly M (rdC O atomP cstP a).2) ≠ 0 := fun h0 ↦ ha0 (hev _ h0)
    have hb0' : ev (toPoly M (rdC O atomP cstP b).2) ≠ 0 := fun h0 ↦ hb0 (hev _ h0)
    refine ⟨?_, ?_⟩
    · simp only [rdC, toPoly_mul]
      exact mul_ne_zero ha0 hb0
    · simp only [rdC, GenAnti.ME.ev, toPoly_add, toPoly_mul, map_add, map_mul]
      rw [ha, hb]
      field_simp
  | .mul a b => by
    obtain ⟨ha0, ha⟩ := rdC_spec ev hev atomP cstP g hat hcs a
    obtain ⟨hb0, hb⟩ := rdC_spec ev hev atomP cstP g hat hcs b
    refine ⟨?_, ?_⟩
    · simp only [rdC, toPoly_mul]
      exact mul_ne_zero ha0 hb0
    · simp only [rdC, GenAnti.ME.ev, toPoly_mul, map_mul]
      rw [ha, hb, mul_div_mul_comm]
  | .neg a => by
    obtain ⟨ha0, ha⟩ := rdC_spec ev hev atomP cstP g hat hcs a
    refine ⟨ha0, ?_⟩
    simp only [rdC, GenAnti.ME.ev, toPoly_neg, map_neg]
    rw [ha, neg_div]
  | .inv a => by
    obtain ⟨ha0, ha⟩ := rdC_spec ev hev atomP cstP g hat hcs a
    simp only [rdC]
    split_ifs with hz
    · have h0 := (isZero_iff M _).mp hz
      refine ⟨by simp [M.sem_one], ?_⟩
      simp only [GenAnti.ME.ev, ha, h0, map_zero, zero_div, inv_zero, toPoly_nil]
    · have hn : toPoly M (rdC O atomP cstP a).1 ≠ 0 := fun h0 ↦ hz ((isZero_iff M _).mpr h0)
      refine ⟨hn, ?_⟩
      simp only [GenAnti.ME.ev, ha, inv_div]

end GPoly
