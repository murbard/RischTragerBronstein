import RischTragerBronstein.Computable.Hermite
import RischTragerBronstein.Computable.EuclidDegree

/-!
# The logarithmic part of a rational function: a certificate in the shape of Rothstein–Trager

After Hermite reduction the integrand is `r / s`, `s` squarefree, `deg r < deg s`. Bronstein's
algorithms (Rothstein–Trager, Lazard–Rioboo–Trager, §2.4–2.5) return

  `∫ r / s = ∑ᵢ ∑_{Qᵢ(α) = 0} α · log Sᵢ(α, x)`,

the `Qᵢ` squarefree polynomials in `z` over the constants whose roots are the residues of `r / s`,
and `Sᵢ(z, x)` a polynomial in `x` whose coefficients are polynomials in `z` modulo `Qᵢ`.

This file defines that output as a **certificate** (`CPoly.LogTerm`: one pair `(Q, S)`), and a
Boolean check `CPoly.logPartCheck r s L`, which uses no resultant and no subresultant:

1. every `Q` is squarefree (`squarefreeCheck`), and the `Q` are pairwise coprime (`coprimeCheck`);
2. every `S` is monic in `x` of degree `≥ 1`, and divides `s` and `r − z s′` modulo `Q`
   (a quotient is computed by an unverified monic division, `LP.quo`, and the product is compared
   with the dividend coefficient by coefficient modulo `Q`);
3. `∑ deg Q · deg_x S = deg s`.

The semantics is `LP.ev2 α S = S(α, x)`, a polynomial in `x` over any `R`-algebra, for `α` a root
of `Q` (`LP.ev2_mul2`, `LP.ev2_zeroMod`, `LP.ev2_monic`). The theorems on an accepted certificate
(`logPartCheck_sound`, `logPart_minimal`) are in `Rational/LogPartRT.lean`.

`ℚ[z]/(Q)` is not assumed to be a field: only divisions by monic polynomials occur, so `Q` may be
reducible (as in Lazard–Rioboo–Trager, where `Qᵢ` collects all the residues whose logand has
degree `i`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace CPoly

/-- One group of residues: the roots of `Q` (a polynomial in `z`), with the logand `S(z, x)`:
the list of the coefficients of `1, x, x², …`, each a polynomial in `z` (read modulo `Q`). -/
structure LogTerm (R : Type*) where
  /-- the residues are the roots of `Q` -/
  Q : CPoly R
  /-- the logand, a polynomial in `x` with coefficients in `R[z]/(Q)` -/
  S : List (CPoly R)

variable {R : Type*} [Field R] [DecidableEq R]

namespace LP

/-! ### Polynomials in `x` over `R[z]/(Q)` -/

/-- Reduction modulo `Q`. -/
def red (Q a : CPoly R) : CPoly R := (divMod a Q).2

/-- Addition. -/
def add2 : List (CPoly R) → List (CPoly R) → List (CPoly R)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: add2 p q

/-- Multiplication by a coefficient, reduced modulo `Q`. -/
def smul2 (Q c : CPoly R) (p : List (CPoly R)) : List (CPoly R) := p.map fun a ↦ red Q (mul c a)

/-- Negation. -/
def neg2 (p : List (CPoly R)) : List (CPoly R) := p.map neg

/-- Subtraction. -/
def sub2 (p q : List (CPoly R)) : List (CPoly R) := add2 p (neg2 q)

/-- Multiplication, the coefficients reduced modulo `Q`. -/
def mul2 (Q : CPoly R) : List (CPoly R) → List (CPoly R) → List (CPoly R)
  | [], _ => []
  | a :: p, q => add2 (smul2 Q a q) ([] :: mul2 Q p q)

/-- A polynomial in `x` over `R`, with constant coefficients in `z`. -/
def emb (p : CPoly R) : List (CPoly R) := p.map fun c ↦ [c]

/-- `r − z s′`, from `r` and `s′`. -/
def resid (r s' : CPoly R) : List (CPoly R) := add2 (emb r) (s'.map fun c ↦ [0, -c])

/-- Every coefficient is zero modulo `Q`. -/
def zeroMod (Q : CPoly R) (p : List (CPoly R)) : Bool := p.all fun a ↦ isZero (divMod a Q).2

/-- The loop of the division by a monic `d` (not verified: `termCheck` multiplies back). -/
def quoAux (Q : CPoly R) (d : List (CPoly R)) :
    ℕ → List (CPoly R) → List (CPoly R) → List (CPoly R)
  | 0, acc, _ => acc
  | fuel + 1, acc, p =>
    if p.length < d.length then acc
    else
      let c := red Q (p.getLastD [])
      quoAux Q d fuel (c :: acc)
        (sub2 p (List.replicate (p.length - d.length) [] ++ smul2 Q c d)).dropLast

/-- The quotient of `p` by a monic `d` over `R[z]/(Q)` (not verified). -/
def quo (Q : CPoly R) (p d : List (CPoly R)) : List (CPoly R) := quoAux Q d p.length [] p

/-! ### The check -/

/-- Certificate of coprimality: the extended gcd is a nonzero constant. -/
def coprimeCheck (p q : CPoly R) : Bool := (trim (egcd p q).1).length == 1

/-- The polynomials of a list are pairwise coprime. -/
def pairCoprime : List (CPoly R) → Bool
  | [] => true
  | q :: l => l.all (coprimeCheck q) && pairCoprime l

/-- `P ≡ S · (P / S)` modulo `Q`, the quotient computed by `quo`. -/
def dvdCheck (Q : CPoly R) (S P : List (CPoly R)) : Bool :=
  zeroMod Q (sub2 (mul2 Q S (quo Q P S)) P)

end LP

open LP

/-- The check of one term: `Q` squarefree; `S` monic in `x` of degree `≥ 1`; `S` divides `s`
and `r − z s′` modulo `Q`. -/
def termCheck (r s : CPoly R) (T : LogTerm R) : Bool :=
  squarefreeCheck T.Q && decide (2 ≤ T.S.length) && decide (T.S.getLast? = some [1]) &&
    dvdCheck T.Q T.S (emb s) && dvdCheck T.Q T.S (resid r (deriv s))

/-- `∑ deg Q · deg_x S`. -/
def degSum (L : List (LogTerm R)) : ℕ :=
  (L.map fun T ↦ ((trim T.Q).length - 1) * (T.S.length - 1)).sum

/-- **The check of a log-part certificate** for `r / s` (`s` squarefree, `deg r < deg s`):
every term passes `termCheck`, the `Q` are pairwise coprime, and `∑ deg Q · deg_x S = deg s`. -/
def logPartCheck (r s : CPoly R) (L : List (LogTerm R)) : Bool :=
  L.all (termCheck r s) && pairCoprime (L.map (·.Q)) && decide (degSum L + 1 = (trim s).length)

namespace LP

/-! ### Semantics: `S(α, x)` for a root `α` of `Q` -/

section Sem

variable {E : Type*} [CommRing E] [Algebra R E]

/-- `S(α, x)`: the polynomial in `x` obtained by the substitution `z := α`. -/
noncomputable def ev2 (α : E) : List (CPoly R) → E[X]
  | [] => 0
  | a :: p => C (aeval α (toPoly a)) + X * ev2 α p

@[simp] lemma ev2_nil (α : E) : ev2 α ([] : List (CPoly R)) = 0 := rfl

@[simp] lemma ev2_cons (α : E) (a : CPoly R) (p : List (CPoly R)) :
    ev2 α (a :: p) = C (aeval α (toPoly a)) + X * ev2 α p := rfl

lemma aeval_red {Q : CPoly R} {α : E} (hα : aeval α (toPoly Q) = 0) (a : CPoly R) :
    aeval α (toPoly (red Q a)) = aeval α (toPoly a) := by
  have h := congrArg (aeval α) (divMod_spec a Q)
  rw [map_add, map_mul, hα, mul_zero, zero_add] at h
  rw [red, h]

lemma ev2_add2 (α : E) (p q : List (CPoly R)) : ev2 α (add2 p q) = ev2 α p + ev2 α q := by
  induction p generalizing q with
  | nil => simp [add2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2]
    | cons b q => simp only [add2, ev2_cons, ih, toPoly_add, map_add]; ring

lemma ev2_smul2 {Q : CPoly R} {α : E} (hα : aeval α (toPoly Q) = 0) (c : CPoly R)
    (p : List (CPoly R)) : ev2 α (smul2 Q c p) = C (aeval α (toPoly c)) * ev2 α p := by
  induction p with
  | nil => simp [smul2]
  | cons a p ih =>
    simp only [smul2, List.map_cons, ev2_cons] at ih ⊢
    rw [ih, aeval_red hα, toPoly_mul, map_mul, C_mul]
    ring

lemma ev2_neg2 (α : E) (p : List (CPoly R)) : ev2 α (neg2 p) = -ev2 α p := by
  induction p with
  | nil => simp [neg2]
  | cons a p ih =>
    simp only [neg2, List.map_cons, ev2_cons] at ih ⊢
    rw [ih, toPoly_neg, map_neg, C_neg]
    ring

lemma ev2_sub2 (α : E) (p q : List (CPoly R)) : ev2 α (sub2 p q) = ev2 α p - ev2 α q := by
  rw [sub2, ev2_add2, ev2_neg2, sub_eq_add_neg]

lemma ev2_mul2 {Q : CPoly R} {α : E} (hα : aeval α (toPoly Q) = 0) (p q : List (CPoly R)) :
    ev2 α (mul2 Q p q) = ev2 α p * ev2 α q := by
  induction p with
  | nil => simp [mul2]
  | cons a p ih =>
    simp only [mul2, ev2_add2, ev2_smul2 hα, ev2_cons, ih, toPoly_nil, map_zero]
    ring

lemma ev2_emb (α : E) (p : CPoly R) : ev2 α (emb p) = (toPoly p).map (algebraMap R E) := by
  induction p with
  | nil => simp [emb]
  | cons a p ih =>
    simp only [emb, List.map_cons, ev2_cons] at ih ⊢
    rw [ih]
    simp [aeval_C]

lemma ev2_resid (α : E) (r s' : CPoly R) :
    ev2 α (resid r s') =
      (toPoly r).map (algebraMap R E) - C α * (toPoly s').map (algebraMap R E) := by
  have h : ev2 α (s'.map fun c ↦ [0, -c]) = -(C α * (toPoly s').map (algebraMap R E)) := by
    induction s' with
    | nil => simp
    | cons a p ih =>
      simp only [List.map_cons, ev2_cons, ih]
      simp [aeval_C]
      ring
  rw [resid, ev2_add2, ev2_emb, h, sub_eq_add_neg]

lemma ev2_zeroMod {Q : CPoly R} {α : E} (hα : aeval α (toPoly Q) = 0) {p : List (CPoly R)}
    (h : zeroMod Q p = true) : ev2 α p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [zeroMod, List.all_cons, Bool.and_eq_true] at h ih
    have ha : aeval α (toPoly a) = 0 := by
      rw [← aeval_red hα, red, (isZero_iff _).mp h.1, map_zero]
    rw [ev2_cons, ha, ih h.2]
    simp

lemma dvdCheck_dvd {Q : CPoly R} {α : E} (hα : aeval α (toPoly Q) = 0) {S P : List (CPoly R)}
    (h : dvdCheck Q S P = true) : ev2 α S ∣ ev2 α P := by
  have h0 := ev2_zeroMod hα h
  rw [ev2_sub2, ev2_mul2 hα, sub_eq_zero] at h0
  exact ⟨_, h0.symm⟩

lemma coeff_ev2 (α : E) (p : List (CPoly R)) (n : ℕ) :
    (ev2 α p).coeff n = aeval α (toPoly (p.getD n [])) := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih, coeff_X_mul]

lemma degree_ev2_lt (α : E) (p : List (CPoly R)) : (ev2 α p).degree < p.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_ev2, List.getD_eq_default _ _ hm, toPoly_nil, map_zero]

lemma ev2_append (α : E) (p q : List (CPoly R)) :
    ev2 α (p ++ q) = ev2 α p + X ^ p.length * ev2 α q := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.cons_append, ev2_cons, ih, List.length_cons, pow_succ]
    ring

/-- A list ending with the coefficient `1` denotes a monic polynomial of degree `length − 1`. -/
lemma ev2_monic [Nontrivial E] (α : E) {S : List (CPoly R)} (h : S.getLast? = some [1]) :
    (ev2 α S).Monic ∧ (ev2 α S).natDegree = S.length - 1 := by
  have hS : S.dropLast ++ [[1]] = S := List.dropLast_append_getLast? _ (by rw [h]; rfl)
  have hev : ev2 α S = X ^ (S.length - 1) + ev2 α S.dropLast := by
    conv_lhs => rw [← hS]
    rw [ev2_append, List.length_dropLast]
    simp [add_comm]
  have hlt : (ev2 α S.dropLast).degree < ((S.length - 1 : ℕ) : WithBot ℕ) := by
    have := degree_ev2_lt α S.dropLast
    rwa [List.length_dropLast] at this
  rw [hev]
  refine ⟨monic_X_pow_add hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end Sem

/-! ### The checks, as statements -/

lemma coprimeCheck_sound {p q : CPoly R} (h : coprimeCheck p q = true) :
    IsCoprime (toPoly p) (toPoly q) := by
  rw [coprimeCheck, beq_iff_eq] at h
  obtain ⟨γ, hγ⟩ := List.length_eq_one_iff.mp h
  obtain ⟨hγ0, hg⟩ := trim_singleton hγ
  have hbez := egcd_spec p q
  rw [hg] at hbez
  refine ⟨C γ⁻¹ * toPoly (egcd p q).2.1, C γ⁻¹ * toPoly (egcd p q).2.2, ?_⟩
  have : C γ⁻¹ * C γ = (1 : R[X]) := by rw [← C_mul, inv_mul_cancel₀ hγ0, C_1]
  linear_combination C γ⁻¹ * hbez + this

lemma pairCoprime_sound {l : List (CPoly R)} (h : pairCoprime l = true) :
    l.Pairwise fun p q ↦ IsCoprime (toPoly p) (toPoly q) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [pairCoprime, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun b hb ↦ coprimeCheck_sound (h.1 b hb)) (ih h.2)

end LP

end CPoly
