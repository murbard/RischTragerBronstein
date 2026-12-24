import RischTragerBronstein.Mixed.ExactProp211
import RischTragerBronstein.Mixed.KYBack

/-!
# Exact derivatives proposed and checked: nonzero tests, cancellation, an opaque inverse (a222)

The checkers of exact derivatives (`RTX.rtCheckE`, a211's `EP211.epDecideL`) invert a polynomial
of their normal forms only when a test knows it nonzero in every field that realizes the nodes.
The tests of `RTX.nzE` are eliminations (`K P′ + L P` free of the leading term of `P` in one
atom). They cannot succeed on a polynomial with a repeated factor (every eliminant keeps the
factor), nor on `τ² + 1` for `τ = exp(i a)` when the numerator of `a′` is such a polynomial
(survey194 w474: `a = √(x² + 2)/((x + 3)(log(x² + 2) + 2))`, the unreduced numerator of `a′` is
`(log(x² + 2) + 2)² (x + 3) ⋯ ((3x − 2) log(x² + 2) − 2x² − 4)`), and they fail slowly.

* **`nzAlg`** (a root of a polynomial with rational coefficients is a constant): `P` is, up to a
  rational factor and a monomial in atoms known nonzero, the numerator of the normal form of
  `c₀ + c₁ B + ⋯ + c_d Bᵈ` for an expression `B` over the nodes and rationals `cⱼ` not all zero,
  and the numerator of `B′` is known nonzero. If `P = 0` then `B` is algebraic over `ℚ`, so
  `B′ = 0` (`Differential.deriv_eq_zero_of_isAlgebraic`). The pairs `(B, c)` are hints from the
  untrusted search, and the atom itself when `P` is a polynomial in one atom (`uniOf`: `τ² + 1`).
* **`nzFacC`** (a product of factors known nonzero): `P = G₁ ⋯ G_k Q` modulo the relations of
  the radicals (checked by expansion), the `Gᵢ` and `Q` known nonzero. The factors are found by
  exact division (`pdiv`, untrusted) by the polynomials of a list of hints (the numerators of
  the sums inverted in the integrand).
* **`nzInv`** (a factor of a product known nonzero): the numerator of `P · U` is known nonzero,
  `U` a hint (`(Y + g)(Y − g) = d` for `Y² = g² + d`: the argument of the logarithm of an
  `asinh`).
* `nzG` (`nzG_ne`): `k` levels of these tests and of the norm over a square root
  (`RTX.nzRootW`) (`nzStep`), over one elimination (`AX.nzT`); a test that fails does not run
  the deep eliminations of `RTX.nzE`.
* `fListU`, `fListG`: the atoms known nonzero, each distinct atom tested once a round (the
  nodes of an expression are listed with their repetitions), and one more round for the
  radicals whose radicand `nzG` knows nonzero (`√(1 + G²)`).
* `cancD` (`cancD_ok`): the factors among the hints common to the numerator and the denominator
  of a normal form cancelled before the two sides are compared.
* `rtCheckG` (`rtCheckG_hei`): the check of `RTX.rtCheckE` (`e − L − R = F′` in normal forms)
  with the test `nzG`, the answers of the test on the numerators inverted computed once
  (`memoT`), and `cancD`.
* `rtCheckH` (`rtCheckH_hei`): the same identity with the inverse of a sum `S` that no test
  knows nonzero taken as an indeterminate (`log(1 + w²)`): both sides are polynomials in `1/S`.
* `epDecideG` (**`epDecideG_ok : UOK (epDecideG cs)`** for every list of proposals and hints):
  a proposal that passes `rtCheckG` or `rtCheckH`, also after the normalization of a radical
  of a rational radicand (`RNG.rnRun`): *elementary*.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace NZ222

open LD AX RTX

/-! ### Exact division (untrusted) -/

/-- The monomials without trailing zeros, sorted (decreasing in the lexicographic order), like
monomials merged, zero coefficients removed. -/
def psort (P : Pol) : Pol :=
  let s := (P.map fun t ↦ (mT t.1, t.2)).mergeSort fun a b ↦ !(mLt a.1 b.1)
  (s.foldl (fun (acc : Pol) t ↦
    match acc with
    | u :: rest => if u.1 = t.1 then (u.1, u.2 + t.2) :: rest else t :: acc
    | [] => [t]) []).reverse.filter fun t ↦ t.2 ≠ 0

/-- `R − c t G` for sorted `R` and `G` (a merge). -/
def psubMul (t : List ℕ) (c : ℚ) : ℕ → Pol → Pol → Pol
  | 0, R, _ => R
  | _, R, [] => R
  | k + 1, [], g :: G => (mT (mmul t g.1), -(c * g.2)) :: psubMul t c k [] G
  | k + 1, r :: R, g :: G =>
    if mLt (mT (mmul t g.1)) r.1 then r :: psubMul t c k R (g :: G)
    else if mLt r.1 (mT (mmul t g.1)) then
      (mT (mmul t g.1), -(c * g.2)) :: psubMul t c k (r :: R) G
    else if r.2 - c * g.2 = 0 then psubMul t c k R G
    else (r.1, r.2 - c * g.2) :: psubMul t c k R G

/-- The division loop: the remainder `R` (sorted), the quotient so far (reversed). -/
def pdivAux (G : Pol) (mg : List ℕ) (cg : ℚ) : ℕ → Pol → Pol → Option Pol
  | 0, _, _ => none
  | k + 1, R, Q =>
    match R with
    | [] => some Q.reverse
    | (m, c) :: _ =>
      match mSub m mg with
      | none => none
      | some t =>
        pdivAux G mg cg k (psubMul (mT t) (c / cg) (R.length + G.length + 2) R G)
          ((mT t, c / cg) :: Q)

/-- **`P / G` when the division by the leading terms (lexicographic order) is exact**
(untrusted: the result is checked by multiplication where it is used). -/
def pdiv (P G : Pol) : Option Pol :=
  match psort G with
  | [] => none
  | (mg, cg) :: G' => pdivAux ((mg, cg) :: G') mg cg (4 * P.length + 40) (psort P) []

/-- `G` divided out of `R` at most `k` times: the factors found, the quotient. -/
def divRep (G : Pol) : ℕ → List Pol × Pol → List Pol × Pol
  | 0, st => st
  | k + 1, st =>
    match pdiv st.2 G with
    | some Q => divRep G k (G :: st.1, Q)
    | none => st

/-- **The factors of `P` among `divs`** (untrusted): `(Gs, Q)` with `P = ∏ Gs · Q`. -/
def facs (divs : List Pol) (P : Pol) : List Pol × Pol :=
  divs.foldl (fun st G ↦ if (psort G).length < 2 then st else divRep G 6 st) ([], P)

/-- The product of a list of polynomials. -/
def prodP : List Pol → Pol
  | [] => EX.pone
  | G :: Gs => pmul G (prodP Gs)

/-- **A product of polynomials known nonzero**: `P = ∏ Gs · Q` modulo the relations of the
radicals (`clE`), the factors `Gs` (at least one) and `Q` known nonzero by `t`; `fq = (Gs, Q)`
from `facs` (untrusted). -/
def nzFacC (e : UE) (t : Pol → Bool) (fq : List Pol × Pol) (P : Pol) : Bool :=
  !fq.1.isEmpty && decide (clE e (P ++ pneg (pmul (prodP fq.1) fq.2)) = []) &&
    fq.1.all t && t fq.2

/-! ### Polynomials in one expression with rational coefficients -/

/-- `c₀ + c₁ B + ⋯` (Horner). -/
def hornUE (B : UE) : List ℚ → UE
  | [] => .cst 0
  | c :: cs => .add (.cst c) (.mul B (hornUE B cs))

/-- **`P` a polynomial in one atom** `i ≥ 1` with rational coefficients (untrusted): the atom and
the coefficients, the degree at most `16`. -/
def uniOf (P : Pol) : Option (ℕ × List ℚ) :=
  let sup : List ℕ → List ℕ := fun m ↦ (List.range m.length).filter fun j ↦ m.getD j 0 ≠ 0
  match (P.flatMap fun t ↦ sup t.1).head? with
  | none => none
  | some i =>
    if i = 0 ∨ P.any (fun t ↦ (sup t.1).any (· ≠ i)) then none else
    let d := (P.map fun t ↦ t.1.getD i 0).foldr max 0
    if 16 < d then none else
    some (i, (List.range (d + 1)).map fun j ↦
      ((P.filter fun t ↦ t.1.getD i 0 = j).map (·.2)).sum)

/-- **A polynomial that vanishes only where `B` is algebraic over `ℚ`**: `P₀` is proportional
to the numerator of the normal form of `c₀ + c₁ B + ⋯ + c_d Bᵈ` (`c ≠ 0`), and the numerator
of `B′` is known nonzero by `t`. -/
def nzAlg (e : UE) (f : ℕ → Bool) (t : Pol → Bool) (h : UE × List ℚ) (P₀ : Pol) : Bool :=
  h.2.any (fun c ↦ decide (c ≠ 0)) && h.1.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match nf4 (UE.x :: e.nodes) f (clE e) t (smE e f) (hornUE h.1 h.2) with
    | none => false
    | some s =>
      propG (clE e) (s.1, [], EX.pone) (P₀, [], EX.pone) &&
        match dUE h.1 with
        | none => false
        | some d =>
          match nf4 (UE.x :: e.nodes) f (clE e) t (smE e f) d with
          | some r => t r.1
          | none => false

/-- **A polynomial with an inverse**: the numerator of `P · U` is known nonzero by `t`
(`(Y + g)(Y − g) = 4` for `Y = √(g² + 4)`: the argument of the logarithm of an `asinh`). -/
def nzInv (e : UE) (f : ℕ → Bool) (t : Pol → Bool) (U : UE) (P : Pol) : Bool :=
  match nf4 (UE.x :: e.nodes) f (clE e) t (smE e f)
      (.mul (RN.polUE (UE.x :: e.nodes) P) U) with
  | some s => t s.1
  | none => false

/-- The hints of the nonzero test: the pairs `(B, c)` of `nzAlg`, the factors `U` of `nzInv`. -/
abbrev Hints := List (UE × List ℚ) × List UE

/-- The hints, each pair `(B, c)` with the numerator expected for `c₀ + c₁ B + ⋯` (untrusted:
`nzAlg` is tried on the polynomials with the same monomials only). -/
abbrev HintsN := List ((UE × List ℚ) × Pol) × List UE

/-- The tests of `nzStep` on the part `P₀` of `P` without its monomial factor. -/
def nzStepC (e : UE) (f : ℕ → Bool) (hs : HintsN) (divs : List Pol) (t : Pol → Bool)
    (P P₀ : Pol) : Bool :=
  (match uniOf P₀ with
    | some ic => nzAlg e f t ((UE.x :: e.nodes).getD ic.1 (.cst 0), ic.2) P₀
    | none => false) ||
    hs.1.any (fun h ↦ decide ((psort h.2).map (·.1) = (psort P₀).map (·.1)) &&
      nzAlg e f t h.1 P₀) ||
    nzFacC e t (facs divs P₀) P₀ || hs.2.any (fun U ↦ nzInv e f t U P₀) ||
    RTX.nzRootW e t (clE e P) || nzT e f 1 P

/-- **One level of the nonzero test**, the polynomials it produces tested by `t`: a monomial
or the base tests (`AX.nzT` at level `0`); else, for a polynomial of two terms or more
without its monomial factor: a polynomial in one atom with a nonzero derivative
(`nzAlg`); the hints of `nzAlg`; the factors among `divs` (`nzFacC`); the hints of `nzInv`;
`P = A y + B` for a square root `y` with `B² − A² y²` known nonzero by `t` (`RTX.nzRootW`); one
elimination (`AX.nzT` at level `1`). -/
def nzStep (e : UE) (f : ℕ → Bool) (hs : HintsN) (divs : List Pol) (t : Pol → Bool)
    (P : Pol) : Bool :=
  nzT e f 0 P ||
    -- a monomial that the base tests do not know: an atom not known nonzero (time only)
    (decide (1 < (splitC f (clE e P)).length) && nzStepC e f hs divs t P (splitC f (clE e P)))

/-- **The nonzero test** `nzG` with `k` levels of `nzStep`; at level `0`, one elimination. -/
def nzG (e : UE) (f : ℕ → Bool) (hs : HintsN) (divs : List Pol) : ℕ → Pol → Bool
  | 0, P => nzT e f 1 P
  | k + 1, P => nzStep e f hs divs (nzG e f hs divs k) P

/-- The hints with the numerators expected (untrusted). -/
def mkHN (e : UE) (f : ℕ → Bool) (hs : Hints) : HintsN :=
  (hs.1.map fun h ↦ (h, splitC f (clE e
    (((nf4 (UE.x :: e.nodes) (fun _ ↦ true) (clE e) (fun _ ↦ true) (smE e fun _ ↦ true)
      (hornUE h.1 h.2)).map (·.1)).getD []))), hs.2)

/-- The table of a test: the polynomials of `tbl` with their answers. -/
def mkT (t : Pol → Bool) (tbl : List Pol) : List (Pol × Bool) := tbl.map fun N ↦ (N, t N)

/-- **A test with a table** `T = mkT t tbl` (data, computed once by the caller): the answer of
the table, else the test (the same polynomial is inverted at each occurrence of a subterm). -/
def memoT (t : Pol → Bool) (T : List (Pol × Bool)) (P : Pol) : Bool :=
  match T.find? fun p ↦ p.1 == P with
  | some p => p.2
  | none => t P

lemma memoT_true (t : Pol → Bool) (tbl : List Pol) (P : Pol)
    (h : memoT t (mkT t tbl) P = true) : t P = true := by
  simp only [memoT] at h
  split at h
  · next p hp =>
    obtain ⟨hm, hq⟩ := List.find?_some hp, List.mem_of_find?_eq_some hp
    obtain ⟨N, -, rfl⟩ := List.mem_map.mp hq
    simp only [beq_iff_eq] at hm
    rw [← hm]
    exact h
  · exact h

section Sem

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)

lemma val_hornUE (B : UE) : ∀ cs : List ℚ,
    UE.val x ρ (hornUE B cs) = aeval (UE.val x ρ B) (CPoly.toPoly cs)
  | [] => by simp [hornUE, UE.val]
  | c :: cs => by
    simp only [hornUE, UE.val, val_hornUE B cs, CPoly.toPoly_cons, map_add, map_mul, aeval_C,
      aeval_X, eq_ratCast]

lemma toPoly_ne_zero : ∀ cs : List ℚ, (∃ c ∈ cs, c ≠ 0) → CPoly.toPoly cs ≠ 0
  | [], h => by simp at h
  | c :: cs, h => by
    intro h0
    rw [CPoly.toPoly_cons] at h0
    have hc : c = 0 := by
      have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0
      simpa using this
    rw [hc, map_zero, zero_add] at h0
    have hp : CPoly.toPoly cs = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 X_ne_zero
      · exact h1
    obtain ⟨c', hc', hne⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact hne hc
    · exact toPoly_ne_zero cs ⟨c', hm, hne⟩ hp

lemma pev_prodP (g : ℕ → E) : ∀ Gs : List Pol, (∀ G ∈ Gs, pev g G ≠ 0) → pev g (prodP Gs) ≠ 0
  | [], _ => by simp [prodP, EX.pev_pone]
  | G :: Gs, h => by
    rw [prodP, pev_pmul]
    exact mul_ne_zero (h G List.mem_cons_self)
      (pev_prodP g Gs fun G' hG' ↦ h G' (List.mem_cons_of_mem _ hG'))

include hR hx

lemma nzFacC_ne (t : Pol → Bool)
    (ht : ∀ P, t P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0) (fq : List Pol × Pol)
    (P : Pol) (h : nzFacC e t fq P = true) : pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  unfold nzFacC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hc⟩, hG⟩, hQ⟩ := h
  have h0 := pev_clE x ρ e hR hx (P ++ pneg (pmul (prodP fq.1) fq.2))
  rw [hc, pev_nil, pev_append, pev_pneg, pev_pmul] at h0
  have hP : pev (gA x ρ (UE.x :: e.nodes)) P =
      pev (gA x ρ (UE.x :: e.nodes)) (prodP fq.1) * pev (gA x ρ (UE.x :: e.nodes)) fq.2 := by
    linear_combination -h0
  rw [hP]
  exact mul_ne_zero (pev_prodP _ _ fun G hG' ↦ ht G (hG G hG')) (ht _ hQ)

/-- The part of `P` without its monomial factor vanishes with `P`. -/
lemma splitC_zero (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (P : Pol) (h0 : pev (gA x ρ (UE.x :: e.nodes)) P = 0) :
    pev (gA x ρ (UE.x :: e.nodes)) (splitC f (clE e P)) = 0 := by
  have h1 : pev (gA x ρ (UE.x :: e.nodes)) (clE e P) = 0 := by
    rw [pev_clE x ρ e hR hx P]
    exact h0
  simp only [splitC]
  split_ifs with hs
  · obtain ⟨hP, hg⟩ := hs
    rw [← hP, pev_pmul, pev_single] at h1
    have mg := mev_ne_zero _ _ _ hf hg
    simp only [Rat.cast_one, one_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left mg
  · exact h1

lemma nzAlg_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (t : Pol → Bool) (ht : ∀ P, t P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0)
    (hB : UE × List ℚ) (P₀ : Pol) (h : nzAlg e f t hB P₀ = true) :
    pev (gA x ρ (UE.x :: e.nodes)) P₀ ≠ 0 := by
  unfold nzAlg at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hn⟩, h⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hsm := smE_ok x ρ e hR hx f hf
  split at h
  · cases h
  · next s hs =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp, h⟩ := h
    split at h
    · cases h
    · next d hd =>
      split at h
      · next r hr =>
        intro hP0
        obtain ⟨⟨hsn, hsq⟩, hsv⟩ := nf4_val x ρ _ f (clE e) t hf hcl (smE e f) hsm ht _ s hs
        obtain ⟨q, hq⟩ := propG_val (clE e) (gA x ρ (UE.x :: e.nodes)) hcl (s.1, [], EX.pone)
          (P₀, [], EX.pone) hp (by simp [mev]) (by simp [EX.pev_pone])
          (by simp [mev]) (by simp [EX.pev_pone])
        simp only [hP0, zero_mul, mul_zero] at hq
        have hs1 : pev (gA x ρ (UE.x :: e.nodes)) s.1 = 0 := by
          simpa [mev, EX.pev_pone] using hq
        have hH : UE.val x ρ (hornUE hB.1 hB.2) = 0 := by
          rw [hsv]
          simp only [AX.ev, hs1, zero_mul]
        rw [val_hornUE] at hH
        have halg : IsAlgebraic ℚ (UE.val x ρ hB.1) :=
          ⟨CPoly.toPoly hB.2, toPoly_ne_zero hB.2 hc, hH⟩
        have hd0 := Differential.deriv_eq_zero_of_isAlgebraic _ halg
        obtain ⟨⟨hrn, hrq⟩, hrv⟩ := nf4_val x ρ _ f (clE e) t hf hcl (smE e f) hsm ht d r hr
        have hdv := dUE_val x ρ hR hx hB.1 d hn hd
        rw [hd0, hrv] at hdv
        simp only [AX.ev] at hdv
        rcases mul_eq_zero.mp hdv with h1 | h1
        · exact ht _ h h1
        · exact inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hrn) hrq) h1
      · cases h

lemma nzInv_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (t : Pol → Bool) (ht : ∀ P, t P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0)
    (U : UE) (P : Pol) (h : nzInv e f t U P = true) :
    pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  unfold nzInv at h
  split at h
  · next s hs =>
    intro h0
    obtain ⟨⟨hsn, hsq⟩, hsv⟩ := nf4_val x ρ _ f (clE e) t hf (pev_clE x ρ e hR hx) (smE e f)
      (smE_ok x ρ e hR hx f hf) ht _ s hs
    simp only [UE.val, RN.val_polUE, h0, zero_mul, AX.ev] at hsv
    rcases mul_eq_zero.mp hsv.symm with h1 | h1
    · exact ht _ h h1
    · exact inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hsn) hsq) h1
  · cases h

lemma nzStep_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (hs : HintsN) (divs : List Pol) (t : Pol → Bool)
    (ht : ∀ P, t P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0)
    (P : Pol) (h : nzStep e f hs divs t P = true) :
    pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  simp only [nzStep, nzStepC, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  have h0 : pev (gA x ρ (UE.x :: e.nodes)) (splitC f (clE e P)) ≠ 0 →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun hne hP ↦
    hne (splitC_zero x ρ e hR hx f hf P hP)
  rcases h with h | ⟨-, (((((h | ⟨hB, -, -, h⟩) | h) | ⟨U, -, h⟩) | h) | h)⟩
  · exact nzT_ne x ρ e hR hx f hf 0 P h
  · split at h
    · exact h0 (nzAlg_ne x ρ e hR hx f hf _ ht _ _ h)
    · cases h
  · exact h0 (nzAlg_ne x ρ e hR hx f hf _ ht hB.1 _ h)
  · exact h0 (nzFacC_ne x ρ e hR hx _ ht _ _ h)
  · exact h0 (nzInv_ne x ρ e hR hx f hf _ ht U _ h)
  · have h1 := RTX.nzRootW_ne x ρ e hR hx t ht (clE e P) h
    rwa [pev_clE x ρ e hR hx P] at h1
  · exact nzT_ne x ρ e hR hx f hf 1 P h

lemma nzG_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (hs : HintsN) (divs : List Pol) :
    ∀ (k : ℕ) (P : Pol), nzG e f hs divs k P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0
  | 0, P, h => nzT_ne x ρ e hR hx f hf 1 P h
  | k + 1, P, h => nzStep_ne x ρ e hR hx f hf hs divs _ (nzG_ne f hf hs divs k) P h

end Sem

/-! ### The atoms known nonzero, each distinct atom tested once -/

/-- One round of the atoms known nonzero: `test` on each distinct atom, once (`RTX.fRoundD`,
`AX.fRound` test every position of the list of nodes, where a node occurs as often as in the
expression). -/
def roundU (e : UE) (test : (ℕ → Bool) → UE → Bool) (fl : List Bool) : List Bool :=
  let memo := (UE.x :: e.nodes).eraseDups.map fun u ↦ (u, test (fun j ↦ fl.getD j false) u)
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || nzA (UE.x :: e.nodes) i ||
      memo.any fun p ↦ decide (p.1 = (UE.x :: e.nodes).getD i (.cst 0)) && p.2

/-- **The atoms known nonzero**: the rounds of `RTX.fListD e 1` (two of `AX.atomNZ`, one of
`RTX.atomNZD`), each distinct atom tested once a round. -/
def fListU (e : UE) : List Bool :=
  roundU e (atomNZD e) (roundU e (atomNZ e) (roundU e (atomNZ e) []))

section SemU

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma roundU_ok (test : (ℕ → Bool) → UE → Bool) (fl : List Bool)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (ht : ∀ u ∈ e.nodes, test (fun j ↦ fl.getD j false) u = true → UE.val x ρ u ≠ 0)
    (ht0 : test (fun j ↦ fl.getD j false) (.cst 0) = false)
    (htx : test (fun j ↦ fl.getD j false) .x = false) :
    ∀ i, (roundU e test fl).getD i false = true → gA x ρ (UE.x :: e.nodes) i ≠ 0 := by
  intro i h
  simp only [roundU] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  by_cases hi : i < e.nodes.length + 1
  · rw [List.getElem?_range hi] at h
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_map] at h
    rcases h with (h | h) | ⟨p, ⟨u, -, rfl⟩, hu, hp⟩
    · exact hfl i h
    · exact ex_hf x ρ hR hx i h
    · simp only at hu hp
      change UE.val x ρ ((UE.x :: e.nodes).getD i (.cst 0)) ≠ 0
      rw [← hu]
      rcases ex_memA e i with h0 | h0
      · rw [← hu] at h0
        rw [h0, ht0] at hp
        cases hp
      · rw [← hu] at h0
        rcases List.mem_cons.mp h0 with h1 | h1
        · rw [h1, htx] at hp
          cases hp
        · exact ht u h1 hp
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    simp at h

lemma fListU_ok : ∀ i, (fListU e).getD i false = true → gA x ρ (UE.x :: e.nodes) i ≠ 0 := by
  have h0 : ∀ j, ([] : List Bool).getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0 := by
    intro j h
    simp at h
  have h1 := roundU_ok x ρ e hR hx (atomNZ e) [] h0
    (fun u hu h ↦ atomNZ_ne x ρ e hR hx _ h0 u hu h) (by simp [atomNZ, logCst])
    (by simp [atomNZ, logCst])
  have h2 := roundU_ok x ρ e hR hx (atomNZ e) _ h1
    (fun u hu h ↦ atomNZ_ne x ρ e hR hx _ h1 u hu h) (by simp [atomNZ, logCst])
    (by simp [atomNZ, logCst])
  exact roundU_ok x ρ e hR hx (atomNZD e) _ h2
    (fun u hu h ↦ atomNZD_ne x ρ e hR hx _ h2 u hu h) (by simp [atomNZD, logCst])
    (by simp [atomNZD, logCst])

end SemU

/-! ### The divisors proposed to `nzFacC` (untrusted) -/

/-- The factors of a product. -/
def facsOf : UE → List UE
  | .mul a b => facsOf a ++ facsOf b
  | .neg a => facsOf a
  | t => [t]

/-- The sums inverted in an expression, also inside the arguments of its nodes, the radicands
and the arguments of the logarithms. -/
def invSums : UE → List UE
  | .x => []
  | .cst _ => []
  | .add a b => invSums a ++ invSums b
  | .mul a b => invSums a ++ invSums b
  | .neg a => invSums a
  | .inv a => (facsOf a).filter (fun t ↦ match t with
      | .add _ _ => true
      | _ => false) ++ invSums a
  | .root _ a => a :: invSums a
  | .exp a => invSums a
  | .log a => a :: invSums a
  | .atan a => invSums a

/-- **The divisors proposed to `nzFacC`** (untrusted): the numerators of the sums inverted in
`e`, of `2` to `16` terms, at most `12`. -/
def divsOf (e : UE) : List Pol :=
  (((invSums e).eraseDups.take 24).filterMap fun a ↦
    match nf4 (UE.x :: e.nodes) (fun _ ↦ true) (clE e) (fun _ ↦ true)
        (smE e fun _ ↦ true) a with
    | some r => if 2 ≤ r.1.length ∧ r.1.length ≤ 16 then some (pN r.1) else none
    | none => none).eraseDups.take 12

/-- The arguments of the inverses of an expression outside its nodes, the inner ones first. -/
def invSubs : UE → List UE
  | .add a b => invSubs a ++ invSubs b
  | .mul a b => invSubs a ++ invSubs b
  | .neg a => invSubs a
  | .inv a => invSubs a ++ [a]
  | _ => []

/-- **The table proposed to `memoT`** (untrusted): the numerators of the subterms inverted in
the expressions `us`, at most `40`. -/
def invNums (e : UE) (us : List UE) : List Pol :=
  (((us.flatMap invSubs).eraseDups.take 60).filterMap fun a ↦
    (nf4 (UE.x :: e.nodes) (fun _ ↦ true) (clE e) (fun _ ↦ true) (smE e fun _ ↦ true) a).map
      fun r ↦ clE e r.1).eraseDups.take 40

/-! ### One more round of the atoms known nonzero, with `nzG` -/

/-- **A root whose radicand has a numerator known nonzero by `nzG`** (one level, the hints `hs`):
`√(1 + G²)` with `G′ ≠ 0`, the radical of an `asinh`. -/
def atomNZG (e : UE) (hs : Hints) (divs : List Pol) (f : ℕ → Bool) (u : UE) : Bool :=
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f (clE e) (nzG e f (mkHN e f hs) divs 1) (smE e f) a with
      | some r => nzG e f (mkHN e f hs) divs 1 r.1
      | none => false
  | _ => false

/-- **The atoms known nonzero**: `fListU`, and when an atom is left, one round of `atomNZG`. -/
def fListG (e : UE) (hs : Hints) : List Bool :=
  if (fListU e).all id then fListU e
  else roundU e (atomNZG e hs (divsOf e)) (fListU e)

section SemFG

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma atomNZG_ne (hs : Hints) (divs : List Pol) (f : ℕ → Bool)
    (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (u : UE) (hu : u ∈ e.nodes) (h : atomNZG e hs divs f u = true) : UE.val x ρ u ≠ 0 := by
  unfold atomNZG at h
  have hX := nzG_ne x ρ e hR hx f hf (mkHN e f hs) divs 1
  have hcl := pev_clE x ρ e hR hx
  cases u with
  | root n a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h⟩ := h
    split at h
    · next r hr =>
      obtain ⟨⟨hm, hq⟩, hv⟩ := nf4_val x ρ _ f _ _ hf hcl (smE e f) (smE_ok x ρ e hR hx f hf)
        hX a r hr
      simp only [AX.ev] at hv
      have ha : UE.val x ρ a ≠ 0 := by
        rw [hv]
        exact mul_ne_zero (hX _ h) (inv_ne_zero (mul_ne_zero (mev_ne_zero _ _ _ hf hm) hq))
      intro h0
      have h1 := hR.1 n a hu
      simp only [UE.val] at h0
      rw [h0, zero_pow hn.ne'] at h1
      exact ha h1.symm
    · cases h
  | _ => simp at h

lemma fListG_ok (hs : Hints) :
    ∀ i, (fListG e hs).getD i false = true → gA x ρ (UE.x :: e.nodes) i ≠ 0 := by
  unfold fListG
  split_ifs
  · exact fListU_ok x ρ e hR hx
  · exact roundU_ok x ρ e hR hx _ _ (fListU_ok x ρ e hR hx)
      (fun u hu h ↦ atomNZG_ne x ρ e hR hx hs _ _ (fListU_ok x ρ e hR hx) u hu h)
      (by simp [atomNZG]) (by simp [atomNZG])

end SemFG

/-! ### Common factors of a normal form cancelled -/

/-- One common factor `G` of the numerator and of the denominator cancelled (the quotients by
`pdiv`, checked by multiplication). -/
def cancStep (cl : Pol → Pol) (G : Pol) (r : EX.NF) : EX.NF :=
  match pdiv r.1 G, pdiv r.2.2 G with
  | some P', some Q' =>
    if cl (r.1 ++ pneg (pmul G P')) = [] ∧ cl (r.2.2 ++ pneg (pmul G Q')) = [] then
      (P', r.2.1, Q')
    else r
  | _, _ => r

/-- `G` cancelled at most `k` times. -/
def cancRep (cl : Pol → Pol) (G : Pol) : ℕ → EX.NF → EX.NF
  | 0, r => r
  | k + 1, r => if (cancStep cl G r).1.length < r.1.length ∨
      (cancStep cl G r).2.2.length < r.2.2.length then cancRep cl G k (cancStep cl G r) else r

/-- **The factors among `divs` common to the numerator and the denominator cancelled.** -/
def cancD (cl : Pol → Pol) (divs : List Pol) (r : EX.NF) : EX.NF :=
  divs.foldl (fun r G ↦ if (psort G).length < 2 then r else cancRep cl G 6 r) r

section SemC

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (A : List UE) (f : ℕ → Bool)
  (cl : Pol → Pol) (hcl : ∀ P, pev (gA x ρ A) (cl P) = pev (gA x ρ A) P)
include hcl

lemma cancStep_ok (G : Pol) (r : EX.NF) (hr : AX.Gd x ρ A f r) :
    AX.Gd x ρ A f (cancStep cl G r) ∧ AX.ev x ρ A (cancStep cl G r) = AX.ev x ρ A r := by
  unfold cancStep
  split
  · next P' Q' _ _ =>
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have e1 := hcl (r.1 ++ pneg (pmul G P'))
      have e2 := hcl (r.2.2 ++ pneg (pmul G Q'))
      rw [h1, pev_nil, pev_append, pev_pneg, pev_pmul] at e1
      rw [h2, pev_nil, pev_append, pev_pneg, pev_pmul] at e2
      have hP : pev (gA x ρ A) r.1 = pev (gA x ρ A) G * pev (gA x ρ A) P' := by
        linear_combination -e1
      have hQ : pev (gA x ρ A) r.2.2 = pev (gA x ρ A) G * pev (gA x ρ A) Q' := by
        linear_combination -e2
      obtain ⟨hm, hq⟩ := hr
      rw [hQ] at hq
      have hG : pev (gA x ρ A) G ≠ 0 := left_ne_zero_of_mul hq
      have hQ' : pev (gA x ρ A) Q' ≠ 0 := right_ne_zero_of_mul hq
      refine ⟨⟨hm, hQ'⟩, ?_⟩
      simp only [AX.ev]
      rw [hP, hQ]
      field_simp
    · exact ⟨hr, rfl⟩
  · exact ⟨hr, rfl⟩

lemma cancRep_ok (G : Pol) : ∀ (k : ℕ) (r : EX.NF), AX.Gd x ρ A f r →
    AX.Gd x ρ A f (cancRep cl G k r) ∧ AX.ev x ρ A (cancRep cl G k r) = AX.ev x ρ A r
  | 0, r, hr => ⟨hr, rfl⟩
  | k + 1, r, hr => by
    simp only [cancRep]
    split_ifs with h
    · obtain ⟨g1, v1⟩ := cancStep_ok x ρ A f cl hcl G r hr
      obtain ⟨g2, v2⟩ := cancRep_ok G k _ g1
      exact ⟨g2, v2.trans v1⟩
    · exact ⟨hr, rfl⟩

lemma cancD_ok : ∀ (divs : List Pol) (r : EX.NF), AX.Gd x ρ A f r →
    AX.Gd x ρ A f (cancD cl divs r) ∧ AX.ev x ρ A (cancD cl divs r) = AX.ev x ρ A r
  | [], r, hr => ⟨hr, rfl⟩
  | G :: divs, r, hr => by
    simp only [cancD, List.foldl_cons]
    split_ifs with h
    · exact cancD_ok divs r hr
    · obtain ⟨g1, v1⟩ := cancRep_ok x ρ A f cl hcl G 6 r hr
      obtain ⟨g2, v2⟩ := cancD_ok divs _ g1
      exact ⟨g2, v2.trans v1⟩

end SemC

/-! ### The check -/

/-- **The check of `RTX.axCheckE` with the nonzero test `nzG`.** -/
def axCheckG (hs : Hints) (divs tbl : List Pol) (k : ℕ) (fl : List Bool)
    (e F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && LD.ldSum (UE.x :: e.nodes) R && atSum T &&
    let hN := mkHN e (fun j ↦ fl.getD j false) hs
    let Tb := mkT (nzG e (fun j ↦ fl.getD j false) hN divs k) tbl
    let nz := memoT (nzG e (fun j ↦ fl.getD j false) hN divs k) Tb
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e) nz
        (smE e (fun j ↦ fl.getD j false)) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e) nz
          (smE e (fun j ↦ fl.getD j false)) (sInv (.add e (.neg (.add R T)))) with
      | some r => propG (clE e) (cancD (clE e) divs r) (cancD (clE e) divs rs.2)
      | none => false

theorem axCheckG_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hs : Hints) (divs tbl : List Pol) (k : ℕ)
    (fl : List Bool) (e F R T : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckG hs divs tbl k fl e F R T = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold axCheckG at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hF, hRn⟩, hTn⟩, hl⟩, ht⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, memoT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) (mkT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) tbl) P = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦
    nzG_ne x ρ e hR hx _ hfl _ divs k P (memoT_true _ tbl P hP)
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, g₂, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨g₁, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨⟨n₁, q₁⟩, c₁⟩ := cancD_ok x ρ _ _ (clE e) hcl divs r g₁
      obtain ⟨⟨n₂, q₂⟩, c₂⟩ := cancD_ok x ρ _ _ (clE e) hcl divs rr.2 g₂
      rw [← c₁] at v₁
      rw [← c₂] at hdv
      obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl _ _ hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have hTe := atSum_hei x ρ e hR hx T hTn ht
      have h1 : UE.val x ρ e + -(UE.val x ρ R + UE.val x ρ T) = q * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this
        rw [this, hq, hdv]
        rfl
      have heq : UE.val x ρ e =
          ((q : E) * UE.val x ρ F)′ + (UE.val x ρ R + UE.val x ρ T) := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add (hRe.add hTe)
    · simp at hm

/-- **The check of `RTX.rtCheckE` with the nonzero test `nzG`** (`k` levels, the hints `hs`,
the divisors of `divsOf`), the atoms known nonzero by `fListG`. -/
def rtCheckG (hs : Hints) (k : ℕ) (e F R T : UE) (Ls : List (ℚ × UE)) : Bool :=
  Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    match lgUE Ls with
    | some L =>
      L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
        axCheckG hs (divsOf (.add e (.neg L)))
          (invNums (.add e (.neg L)) [F, sInv (.add (.add e (.neg L)) (.neg (.add R T)))]) k
          (fListG (.add e (.neg L)) hs) (.add e (.neg L)) F R T
    | none => false

theorem rtCheckG_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hs : Hints) (k : ℕ)
    (e F R T : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtCheckG hs k e F R T Ls = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtCheckG at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hm⟩ := h
  split at hm
  · next L hL =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hLn, hc⟩ := hm
    have hR' : Realizes x ρ (.add e (.neg L)) := realizes_of_sub x ρ (by
      intro n hn'
      simp only [UE.nodes, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hn'
      · exact hLn n hn') hR
    have h1 := axCheckG_hei x ρ hs _ _ k _ _ F R T hR' hx (fListG_ok x ρ _ hR' hx hs) hc
    have h2 := lgUE_hei x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    have heq : UE.val x ρ e = UE.val x ρ (.add e (.neg L)) + UE.val x ρ L := by
      simp only [UE.val]
      ring
    rw [heq]
    exact h1.add h2
  · simp at hm

/-! ### An inverse that is not known nonzero: the identity as a polynomial in it

`log(1 + w²)′ = (1 + w²)′/(1 + w²)` (survey194 o031: `w = asin((x² + 1)/3)/(∛(sin x) + 3)`): the
integrand and the logarithmic term both have the factor `1/S`, `S = 1 + w²`, and no test knows
`S ≠ 0` in every field that realizes the nodes. The identity `e − L − R = F′` does not need it:
with `z` in the place of every `1/S` outside the other inverses and the nodes, both sides are
polynomials in `z` of degree at most `d`, so the identity for `z = 1, …, d + 1` (each a check in
normal forms) gives it for every `z`, in particular for the value of `1/S` (`0` when `S = 0`).
-/

/-- `c` in the place of `1/S`, outside the other inverses and the nodes. -/
def rep (S : UE) (c : ℚ) : UE → UE
  | .add a b => .add (rep S c a) (rep S c b)
  | .mul a b => .mul (rep S c a) (rep S c b)
  | .neg a => .neg (rep S c a)
  | .inv a => if a = S then .cst c else .inv a
  | .x => .x
  | .cst q => .cst q
  | .root n a => .root n a
  | .exp a => .exp a
  | .log a => .log a
  | .atan a => .atan a

/-- A bound of the degree in `1/S`. -/
def hdeg (S : UE) : UE → ℕ
  | .add a b => max (hdeg S a) (hdeg S b)
  | .mul a b => hdeg S a + hdeg S b
  | .neg a => hdeg S a
  | .inv a => if a = S then 1 else 0
  | .x => 0
  | .cst _ => 0
  | .root _ _ => 0
  | .exp _ => 0
  | .log _ => 0
  | .atan _ => 0

/-- `r = s` modulo the reduction (cross multiplication). -/
def eqG (cl : Pol → Pol) (r s : EX.NF) : Bool :=
  decide (cl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++
    pneg (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))) = [])

section SemH

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

/-- The expression as a polynomial in the value of `1/S`. -/
noncomputable def hp (S : UE) : UE → E[X]
  | .add a b => hp S a + hp S b
  | .mul a b => hp S a * hp S b
  | .neg a => -hp S a
  | .inv a => if a = S then X else C (UE.val x ρ (.inv a))
  | .x => C (UE.val x ρ .x)
  | .cst q => C (UE.val x ρ (.cst q))
  | .root n a => C (UE.val x ρ (.root n a))
  | .exp a => C (UE.val x ρ (.exp a))
  | .log a => C (UE.val x ρ (.log a))
  | .atan a => C (UE.val x ρ (.atan a))

lemma hp_self (S : UE) : ∀ u : UE, (hp x ρ S u).eval (UE.val x ρ S)⁻¹ = UE.val x ρ u
  | .add a b => by
    simp only [hp, eval_add, UE.val]
    rw [hp_self S a, hp_self S b]
  | .mul a b => by
    simp only [hp, eval_mul, UE.val]
    rw [hp_self S a, hp_self S b]
  | .neg a => by
    simp only [hp, eval_neg, UE.val]
    rw [hp_self S a]
  | .inv a => by
    simp only [hp]
    split_ifs with h
    · rw [h, eval_X, UE.val]
    · rw [eval_C]
  | .x | .cst _ | .root _ _ | .exp _ | .log _ | .atan _ => by simp only [hp, eval_C]

lemma hp_rep (S : UE) (c : ℚ) : ∀ u : UE, (hp x ρ S u).eval (c : E) = UE.val x ρ (rep S c u)
  | .add a b => by simp only [hp, eval_add, hp_rep S c a, hp_rep S c b, UE.val, rep]
  | .mul a b => by simp only [hp, eval_mul, hp_rep S c a, hp_rep S c b, UE.val, rep]
  | .neg a => by simp only [hp, eval_neg, hp_rep S c a, UE.val, rep]
  | .inv a => by
    simp only [hp, rep]
    split_ifs with h
    · rw [eval_X, UE.val]
    · rw [eval_C]
  | .x | .cst _ | .root _ _ | .exp _ | .log _ | .atan _ => by simp only [hp, eval_C, rep]

lemma hp_deg (S : UE) : ∀ u : UE, (hp x ρ S u).natDegree ≤ hdeg S u
  | .add a b => by
    simp only [hp, hdeg]
    exact (natDegree_add_le _ _).trans (max_le_max (hp_deg S a) (hp_deg S b))
  | .mul a b => by
    simp only [hp, hdeg]
    exact natDegree_mul_le.trans (Nat.add_le_add (hp_deg S a) (hp_deg S b))
  | .neg a => by
    simp only [hp, hdeg, natDegree_neg]
    exact hp_deg S a
  | .inv a => by
    simp only [hp, hdeg]
    split_ifs with h
    · exact natDegree_X_le
    · simp
  | .x | .cst _ | .root _ _ | .exp _ | .log _ | .atan _ => by simp [hp, hdeg]

lemma eqG_val (cl : Pol → Pol) (g : ℕ → E) (hcl : ∀ P, pev g (cl P) = pev g P) (r s : EX.NF)
    (h : eqG cl r s = true)
    (hr : mev g r.2.1 ≠ 0) (hrq : pev g r.2.2 ≠ 0)
    (hs : mev g s.2.1 ≠ 0) (hsq : pev g s.2.2 ≠ 0) :
    pev g r.1 * (mev g r.2.1 * pev g r.2.2)⁻¹ = pev g s.1 * (mev g s.2.1 * pev g s.2.2)⁻¹ := by
  unfold eqG at h
  simp only [decide_eq_true_eq] at h
  have h0 := hcl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    pev_single, pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

end SemH

/-- **The check with `1/S` as an indeterminate**: `e − R = F′` in normal forms for
`1/S = 1, …, d + 1` in `e − R` (`d ≤ 4` the degree in `1/S`), `F` and `R` as in `axCheckG`. -/
def axCheckH (S : UE) (hs : Hints) (divs tbl : List Pol) (k : ℕ)
    (fl : List Bool) (e F R : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    LD.ldSum (UE.x :: e.nodes) R && decide (hdeg S (sInv (.add e (.neg R))) ≤ 4) &&
    let hN := mkHN e (fun j ↦ fl.getD j false) hs
    let Tb := mkT (nzG e (fun j ↦ fl.getD j false) hN divs k) tbl
    let nz := memoT (nzG e (fun j ↦ fl.getD j false) hN divs k) Tb
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e) nz
        (smE e (fun j ↦ fl.getD j false)) F with
    | none => false
    | some rs =>
      (List.range (hdeg S (sInv (.add e (.neg R))) + 1)).all fun j ↦
        match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e) nz
            (smE e (fun j ↦ fl.getD j false))
            (rep S ((j + 1 : ℕ) : ℚ) (sInv (.add e (.neg R)))) with
        | some r => eqG (clE e) (cancD (clE e) divs r) (cancD (clE e) divs rs.2)
        | none => false

theorem axCheckH_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (S : UE) (hs : Hints) (divs tbl : List Pol) (k : ℕ)
    (fl : List Bool) (e F R : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckH S hs divs tbl k fl e F R = true) : HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold axCheckH at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hF, hRn⟩, hl⟩, -⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, memoT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) (mkT (nzG e (fun j ↦ fl.getD j false) (mkHN e (fun j ↦ fl.getD j false) hs)
      divs k) tbl) P = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦
    nzG_ne x ρ e hR hx _ hfl _ divs k P (memoT_true _ tbl P hP)
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at hm
  · simp at hm
  · next rr hd =>
    obtain ⟨-, g₂, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
    obtain ⟨⟨n₂, q₂⟩, c₂⟩ := cancD_ok x ρ _ _ (clE e) hcl divs rr.2 g₂
    rw [← c₂] at hdv
    simp only [List.all_eq_true, List.mem_range] at hm
    set u := sInv (.add e (.neg R)) with hu
    set d := hdeg S u with hdd
    -- the polynomial `hp u − F′` vanishes at `1, …, d + 1`
    have hroot : ∀ j, j < d + 1 →
        ((hp x ρ S u) - C ((UE.val x ρ F)′)).eval (((j + 1 : ℕ) : ℚ) : E) = 0 := by
      intro j hj
      have hmj := hm j hj
      split at hmj
      · next r hr =>
        obtain ⟨g₁, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
        obtain ⟨⟨n₁, q₁⟩, c₁⟩ := cancD_ok x ρ _ _ (clE e) hcl divs r g₁
        rw [← c₁] at v₁
        have he := eqG_val (clE e) _ hcl _ _ hmj (mev_ne_zero _ _ _ hfl n₁) q₁
          (mev_ne_zero _ _ _ hfl n₂) q₂
        rw [eval_sub, eval_C, hp_rep, v₁, hdv]
        simp only [AX.ev]
        rw [he, sub_self]
      · cases hmj
    have hdeg' : ((hp x ρ S u) - C ((UE.val x ρ F)′)).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le (hp_deg x ρ S u) (by simp))
    have hinj : Function.Injective fun j : ℕ ↦ (((j + 1 : ℕ) : ℚ) : E) := by
      intro a b hab
      simp only [Rat.cast_natCast] at hab
      exact Nat.succ_injective (Nat.cast_injective hab)
    have hzero : (hp x ρ S u) - C ((UE.val x ρ F)′) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        ((Finset.range (d + 1)).image fun j : ℕ ↦ (((j + 1 : ℕ) : ℚ) : E)) ?_ ?_
      · intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact hroot j (Finset.mem_range.mp hj)
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        omega
    have hv := congrArg (fun p : E[X] ↦ p.eval (UE.val x ρ S)⁻¹) hzero
    simp only [eval_sub, eval_C, eval_zero] at hv
    rw [hp_self, hu, val_sInv] at hv
    have hRe := ldSum_hei x ρ hR hx R hRn hl
    have heq : UE.val x ρ e = (UE.val x ρ F)′ + UE.val x ρ R := by
      simp only [UE.val] at hv
      linear_combination hv
    rw [heq]
    exact (hasElementaryIntegral_of_deriv _).add hRe

/-- **The check with `1/S` as an indeterminate, with logarithmic terms**: `axCheckH` on
`e − L`. -/
def rtCheckH (S : UE) (hs : Hints) (k : ℕ) (e F R : UE) (Ls : List (ℚ × UE)) :
    Bool :=
  Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    match lgUE Ls with
    | some L =>
      L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
        axCheckH S hs (divsOf (.add e (.neg L)))
          (invNums (.add e (.neg L))
            [F, rep S 1 (sInv (.add (.add e (.neg L)) (.neg R)))]) k
          (fListG (.add e (.neg L)) hs) (.add e (.neg L)) F R
    | none => false

theorem rtCheckH_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (S : UE) (hs : Hints) (k : ℕ)
    (e F R : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtCheckH S hs k e F R Ls = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtCheckH at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hm⟩ := h
  split at hm
  · next L hL =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hLn, hc⟩ := hm
    have hR' : Realizes x ρ (.add e (.neg L)) := realizes_of_sub x ρ (by
      intro n hn'
      simp only [UE.nodes, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hn'
      · exact hLn n hn') hR
    have h1 := axCheckH_hei x ρ S hs _ _ k _ _ F R hR' hx (fListG_ok x ρ _ hR' hx hs) hc
    have h2 := lgUE_hei x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    have heq : UE.val x ρ e = UE.val x ρ (.add e (.neg L)) + UE.val x ρ L := by
      simp only [UE.val]
      ring
    rw [heq]
    exact h1.add h2
  · simp at hm

/-! ### The decision -/

/-- A proposal with its hints: `F`, `R`, the logarithmic terms, the hints of `nzG`, the sums
`S` whose inverse may be taken as an indeterminate. -/
abbrev Prop222 := UE × UE × List (ℚ × UE) × Hints × List UE

/-- The size gate of `chk1` (time only): at most `160` nodes counted with their occurrences and
`4000` constructors (survey194 w466 after the normalization of its radical: `184` positions,
the test of the radicand fails after `19` s; o031: `654`). -/
def gate1 (e : UE) : Bool := decide (e.nodes.length ≤ 160) && decide (RTX.uSize e ≤ 4000)

/-- **One proposal checked**: `rtCheckG` (two levels), else `rtCheckH` for one of the sums `S`
(the first three, read with the inverses of products split as the check reads the integrand:
`sInv`). `none` behind the gate `gate1` on `e − L`, the expression of the check. -/
def chk1 (p : Prop222) (e : UE) : Option Bool :=
  if !(match lgUE p.2.2.1 with
    | some L => gate1 (.add e (.neg L))
    | none => false) then none
  else if rtCheckG p.2.2.2.1 2 e p.1 p.2.1 (.cst 0) p.2.2.1 then some true
  else if (p.2.2.2.2.take 3).any fun S ↦
      rtCheckH (sInv S) p.2.2.2.1 2 e p.1 p.2.1 p.2.2.1 then
    some true
  else none

lemma chk1_ok (p : Prop222) : UOK (chk1 p) := by
  intro e ans h
  unfold chk1 at h
  intro K' F' _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
  split_ifs at h with hg hc hc'
  · obtain rfl := Option.some.inj h
    exact ⟨fun _ ↦ rtCheckG_hei x ρ _ 2 e p.1 p.2.1 _ p.2.2.1 hR hx hc, fun _ ↦ rfl⟩
  · obtain rfl := Option.some.inj h
    obtain ⟨S, -, hS⟩ := List.any_eq_true.mp hc'
    exact ⟨fun _ ↦ rtCheckH_hei x ρ (sInv S) _ 2 e p.1 p.2.1 p.2.2.1 hR hx hS, fun _ ↦ rfl⟩

/-- A proposal rewritten by the replacement of a radical. -/
def replP (y t : UE) (p : Prop222) : Prop222 :=
  (repl y t p.1, repl y t p.2.1, p.2.2.1.map fun l ↦ (l.1, repl y t l.2),
    (p.2.2.2.1.1.map fun h ↦ (repl y t h.1, h.2), p.2.2.2.1.2.map (repl y t)),
    p.2.2.2.2.map (repl y t))

/-- **One proposal checked, after the normalization of a radical of a rational radicand** when
there is one (`RNG.rnRun`), the proposal rewritten by the same replacement. `none` behind the
gate `gate1`, before the normalization too (its own tests are slow on a large expression). -/
def chkN (p : Prop222) (e : UE) : Option Bool :=
  if !gate1 e then none
  else RNG.rnRun (chk1 (match RNG.stepD e with
    | some (y, t, _) => replP y t p
    | none => p)) e

lemma chkN_ok (p : Prop222) : UOK (chkN p) := by
  intro e ans h
  unfold chkN at h
  split_ifs at h
  exact RNG.rnRun_ok _ (chk1_ok _) e ans h

/-- **The decision by a list of proposals with hints**: one of the first eight passes `chkN`:
*elementary*. -/
def epDecideG (cs : List Prop222) (e : UE) : Option Bool :=
  (cs.take 8).findSome? fun p ↦ chkN p e

/-- **`epDecideG` is correct, for every list of proposals and hints.** -/
lemma epDecideG_ok (cs : List Prop222) : UOK (epDecideG cs) := by
  intro e ans h
  unfold epDecideG at h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  exact chkN_ok p e ans hp

/-- **Every answer of `epDecideG` is the decision**: in every differential field generated over
its constants by `x` and values realizing the nodes of `e`. -/
theorem epDecideG_spec (cs : List Prop222) (e : UE) (ans : Bool) (h : epDecideG cs e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  epDecideG_ok cs e ans h Kc E hC hconst x ρ hx hR hG

end NZ222

end Uni
