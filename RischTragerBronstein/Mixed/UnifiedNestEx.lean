import RischTragerBronstein.Mixed.UnifiedNest
import RischTragerBronstein.Elementary.ConstDescent

/-!
# Sines, cosines and tangents of arbitrary arguments: exact derivatives with a remainder

`nestDecide` (`UnifiedNest.lean`) reads an integrand by substitutions `u = g`, `f = q H(g) g′`.
It misses the integrands that are not of that shape: sums of the derivative of a product and of
other terms (`x cos x cos(sin x) + sin(sin x)`, the derivative of `x sin(sin x)`), products
`A(x) · u′` for a node `u` (`2^(1/4) (8(x + 1) e^(2x−2) cos(e^(2x−2)) + sin(e^(2x−2)))/
(4 (x + 1)^(3/4))`), and quotients by the sine or the cosine of an argument that is not of
constant derivative (`1/sin(x + log x)`: the normal form of `idCheck` does not know these atoms
nonzero).

* **More atoms known nonzero** (`flagsA`, `idCheckA`, `idCheckA_val`): the sine, the cosine, the
  tangent, the logarithm and the arctangent of every argument `a` with `a′ ≠ 0` certified
  (`nzgBA`): `S = 0` gives `S′ = a′ C = 0` with `C² = 1` (`pair_ne`); a zero logarithm or
  arctangent has a zero derivative. **More polynomials known nonzero** (`nzPA`): `M · p(x)` with
  `M` a monomial in atoms known nonzero and `p ≠ 0` (`nzMX_ok`: `x` is transcendental over the
  constants since `x′ = 1`); a polynomial `p` in one trigonometric atom with `p(±1) ≠ 0`
  (`trigNZ_ok`: `p(S) = 0` makes `S` algebraic over the constants, so `S′ = 0`, `C = 0`,
  `S = ±1`; `cos(2x + 1)² + 1`). The tables of these tests are computed once per check.
* **Inverses split** (`push`, `push_val`, `push_nodes`): `(a b)⁻¹ = a⁻¹ b⁻¹`, so that the normal
  form inverts one factor known nonzero at a time; the nodes are unchanged.
* **An exact derivative with a remainder** (`exROK f F R`): `f − R = q F′` checked by
  `idCheckA` (over the nodes of `f` without repetitions, `idCheckE`), `F′` the symbolic derivative
  `dNE F`, the nodes of `F` and `R` among those of `f` and their partners. Then
  `f = (q F)′ + R`, and `f` has an elementary integral when `R` has (`sok_exR`).
* **The search** (`findSX`): the steps of `findSC` (with `idCheckA` in the substitutions and
  rewritings, `sok_subA`, `sok_eqA`) and the exact derivatives, tried before the splitting of
  sums. The candidates for `F` are proposed by library code (untrusted; `exCands`): for a term `t`
  of `f` (as written, with the common factors collected, or with the products distributed over
  the sums) and a node `u` (or a partner), `t/u′` with the factors of `u′` cancelled against one
  or two factors of `t` (equal, or numerically proportional with a rational ratio), the rest a
  denominator that may be known nonzero; `F = A · u` (integration by parts). The coefficients of a
  combination of these candidates, and of the terms of `f` without a trigonometric node of a
  non-polynomial argument (the remainder `R`, decided by the leaves), are found numerically
  (least squares by Gram–Schmidt, rational reconstruction) and checked exactly.

`nestXDecideN n` (`nestXDecideN_spec`, any depth `n`; `nestXDecide` with `n = 5`): answers
*elementary*, correct in every differential field realizing the nodes. Depth `1` tries the exact
derivatives `f = q F′` alone (cheap).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace NE

/-! ### The identity check with the trigonometric atoms of arguments of nonzero derivative -/

/-- A polynomial `M · p(x)`, `M` a monomial in atoms known nonzero, `p ∈ ℚ[X]` nonzero (`x` is
transcendental over the constants: `x′ = 1`). -/
def nzMX (fl : ℕ → Bool) (P : LD.Pol) : Bool :=
  match P with
  | [] => false
  | t₀ :: _ =>
    P.all (fun t ↦ decide (t.1.tail = t₀.1.tail)) && LD.nzM fl (0 :: t₀.1.tail) &&
      ([(1 : ℚ), 2, 3].any fun k ↦ decide ((P.map fun t ↦ t.2 * k ^ t.1.getD 0 0).sum ≠ 0))

/-- `g′ ≠ 0` certified (`nzgB` with `nzMX`). -/
def nzgBA (L : List NE) (g : NE) : Bool :=
  g.nodes.all (fun s ↦ decide (s ∈ cl L)) && ok g &&
    match dNE g with
    | some dg => ok dg &&
      match EX.nf3 (atoms L) (fl0 L) (rlN L) (nzPf (atoms L) (fl0 L) (rlN L)) (enc dg) with
      | some r => nzPol (fl0 L) (rlN L) (nzPf (atoms L) (fl0 L) (rlN L)) r.1 || nzMX (fl0 L) r.1
      | none => false
    | none => false

/-- The atoms known nonzero because their argument has a derivative certified nonzero: the sine,
the cosine, the tangent (`S = 0` gives `S′ = a′ C = 0`), the logarithm and the arctangent (a zero
node has a zero derivative). -/
def flT (L : List NE) : UE → Bool
  | .root 0 (.add (.cst _) a) => nzgBA L (dec a)
  | .log a => nzgBA L (dec a)
  | .atan a => nzgBA L (dec a)
  | _ => false

/-- The base flags with the trigonometric atoms of `flT`. -/
def flagsA1 (L : List NE) : ℕ → Bool :=
  let A := atoms L
  let g0 := fl0 L
  memo (fun i ↦ g0 i || flT L (A.getD i (.cst 0))) A.length

/-- **The flags**, with the roots of radicands with a numerator known nonzero. -/
def flagsA (L : List NE) : ℕ → Bool :=
  let A := atoms L
  let rl := rlN L
  let f1 := flagsA1 L
  memo (fun i ↦ f1 i || flR A f1 rl (A.getD i (.cst 0))) A.length

/-- `p(1)` and `p(−1)` for the polynomial of `P` in the atom `j`. -/
def sumC (P : LD.Pol) : ℚ := (P.map fun t ↦ t.2).sum
def sumM (P : LD.Pol) (j : ℕ) : ℚ := (P.map fun t ↦ t.2 * (-1 : ℚ) ^ (t.1.getD j 0)).sum

/-- **A polynomial in one trigonometric atom** `S = sin a`, `C = cos a` or `T = tan a`, with
`a′ ≠ 0` certified (`nzgB`), nonzero: if `p(S) = 0` for a nonzero `p ∈ ℚ[X]`, `S` is algebraic over
the constants, so `S′ = a′ C = 0`, `C = 0`, `S = ±1`; checked by `p(1) ≠ 0`, `p(−1) ≠ 0` (the same
for `C`); for `T`, `T′ = a′/C² ≠ 0` and `p ≠ 0` suffices (`trigNZ_ok`). (`cos(2x + 1)² + 1`.) -/
def trigNZ (A : List UE) (tz : ℕ → Bool) (P : LD.Pol) : Bool :=
  match P.findSome? (fun t ↦ (List.range t.1.length).find? fun i ↦ t.1.getD i 0 ≠ 0) with
  | none => false
  | some j =>
    P.all (fun t ↦ (List.range t.1.length).all fun i ↦ decide (i = j) || decide (t.1.getD i 0 = 0)) &&
    tz j &&
    match A.getD j (.cst 0) with
    | .root 0 (.add (.cst q) _) =>
      decide (sumC P ≠ 0) && (decide (q ≠ 1 ∧ q ≠ 2) || decide (sumM P j ≠ 0))
    | _ => false

/-- The table of `flT` (the trigonometric atoms of arguments of nonzero derivative). -/
def flTm (L : List NE) : ℕ → Bool :=
  memo (fun j ↦ flT L ((atoms L).getD j (.cst 0))) (atoms L).length

/-- `nzPf` with the lists of `logN` and `atanN` computed once. -/
def nzPfL (ls as' : List LD.Pol) (rl : LD.Rel) (P : LD.Pol) : Bool :=
  EX.pxNZ P || ls.any (EX.propNZ rl P) || as'.any (EX.propNZ rl P)

/-- The polynomials known nonzero: `nzPf` and `trigNZ`. -/
def nzPA (A : List UE) (fl : ℕ → Bool) (rl : LD.Rel) (tz : ℕ → Bool) (ls as' : List LD.Pol)
    (P : LD.Pol) : Bool :=
  nzPfL ls as' rl P || trigNZ A tz P || nzMX fl P

/-- **The identity check** `f = q F` (as `idCheck`, with the flags `flagsA` and `nzPA`). -/
def idCheckA (L : List NE) (f F : NE) : Bool :=
  let A := atoms L
  let rl := rlN L
  let fl := flagsA L
  let nzP := nzPA A fl rl (flTm L) (logN A fl rl) (EX.atanN A fl rl A)
  ok f && ok F &&
    match EX.nf3 A fl rl nzP (enc f), EX.nf3 A fl rl nzP (enc F) with
    | some r, some s => EX.prop3 rl r s ||
        (decide (r.1.length * (s.2.2.length + 1) + s.1.length * (r.2.2.length + 1) ≤ 120) &&
          propRA rl (radL A fl rl) r s)
    | _, _ => false

section Single

variable {E : Type} [Field E] [CharZero E]

lemma mev_single : ∀ (m : List ℕ) (g : ℕ → E) (j : ℕ), (∀ i, i ≠ j → m.getD i 0 = 0) →
    LD.mev g m = g j ^ m.getD j 0
  | [], g, j, _ => by simp [LD.mev]
  | k :: m, g, j, h => by
    cases j with
    | zero =>
      have hm : ∀ i, i ≠ 0 → m.getD i 0 = 0 := fun i _ ↦ h (i + 1) (by omega)
      have h0 : m.getD 0 0 = 0 := h 1 (by omega)
      have := mev_single m (fun i ↦ g (i + 1)) 0 hm
      rw [h0, pow_zero] at this
      simp [LD.mev, this]
    | succ j =>
      have hk : k = 0 := h 0 (by omega)
      have hm : ∀ i, i ≠ j → m.getD i 0 = 0 := fun i hi ↦ h (i + 1) (by omega)
      simp [LD.mev, hk, mev_single m (fun i ↦ g (i + 1)) j hm]

lemma pev_single (g : ℕ → E) (P : LD.Pol) (j : ℕ)
    (h : ∀ t ∈ P, ∀ i, i ≠ j → t.1.getD i 0 = 0) :
    LD.pev g P = (P.map fun t ↦ (t.2 : E) * g j ^ t.1.getD j 0).sum := by
  unfold LD.pev
  congr 1
  exact List.map_congr_left fun t ht ↦ by rw [mev_single t.1 g j (h t ht)]

/-- The polynomial in the atom `j`. -/
noncomputable def toPj (P : LD.Pol) (j : ℕ) : ℚ[X] :=
  (P.map fun t ↦ Polynomial.C t.2 * Polynomial.X ^ t.1.getD j 0).sum

lemma toPj_eval1 (j : ℕ) : ∀ P : LD.Pol, (toPj P j).eval 1 = sumC P
  | [] => by simp [toPj, sumC]
  | t :: P => by
    have := toPj_eval1 j P
    simp only [toPj, sumC, List.map_cons, List.sum_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one] at this ⊢
    rw [this]

lemma toPj_aeval (j : ℕ) (v : E) : ∀ P : LD.Pol,
    Polynomial.aeval v (toPj P j) = (P.map fun t ↦ (t.2 : E) * v ^ t.1.getD j 0).sum
  | [] => by simp [toPj]
  | t :: P => by
    have := toPj_aeval j v P
    simp only [toPj, List.map_cons, List.sum_cons, map_add, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X, eq_ratCast] at this ⊢
    rw [this]

lemma sum_one (j : ℕ) : ∀ P : LD.Pol,
    (P.map fun t ↦ (t.2 : E) * (1 : E) ^ t.1.getD j 0).sum = ((sumC P : ℚ) : E)
  | [] => by simp [sumC]
  | t :: P => by
    have := sum_one j P
    simp only [sumC, List.map_cons, List.sum_cons, one_pow, mul_one, Rat.cast_add] at this ⊢
    rw [this]

lemma sum_m1 (j : ℕ) : ∀ P : LD.Pol,
    (P.map fun t ↦ (t.2 : E) * (-1 : E) ^ t.1.getD j 0).sum = ((sumM P j : ℚ) : E)
  | [] => by simp [sumM]
  | t :: P => by
    have := sum_m1 j P
    simp only [sumM, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one] at this ⊢
    rw [this]

lemma toPj_eval (j : ℕ) (k : ℚ) : ∀ P : LD.Pol,
    (toPj P j).eval k = (P.map fun t ↦ t.2 * k ^ t.1.getD j 0).sum
  | [] => by simp [toPj]
  | t :: P => by
    have := toPj_eval j k P
    simp only [toPj, List.map_cons, List.sum_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at this ⊢
    rw [this]

lemma mev_tail (g : ℕ → E) (mc : List ℕ) : ∀ t : List ℕ, t.tail = mc →
    LD.mev g t = g 0 ^ t.getD 0 0 * LD.mev (fun i ↦ g (i + 1)) mc
  | [], h => by subst h; simp [LD.mev]
  | k :: m, h => by
    simp only [List.tail_cons] at h
    subst h
    simp [LD.mev]

lemma nzMX_ok [Differential E] (g : ℕ → E) (hx : (g 0)′ = 1) (fl : ℕ → Bool)
    (hf : ∀ i, fl i = true → g i ≠ 0) (P : LD.Pol) (h : nzMX fl P = true) : LD.pev g P ≠ 0 := by
  cases P with
  | nil => simp [nzMX] at h
  | cons t₀ P' =>
    simp only [nzMX, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true]
      at h
    obtain ⟨⟨hall, hnz⟩, k, -, hk⟩ := h
    have hM : LD.mev (fun i ↦ g (i + 1)) t₀.1.tail ≠ 0 := by
      have := LD.mev_ne_zero (0 :: t₀.1.tail) fl g hf hnz
      simpa [LD.mev] using this
    have hpev : LD.pev g (t₀ :: P') =
        ((t₀ :: P').map fun t ↦ (t.2 : E) * g 0 ^ t.1.getD 0 0).sum *
          LD.mev (fun i ↦ g (i + 1)) t₀.1.tail := by
      unfold LD.pev
      rw [← List.sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [mev_tail g t₀.1.tail t.1 (hall t ht)]
      ring
    rw [hpev]
    refine mul_ne_zero ?_ hM
    intro h0
    have halg : IsAlgebraic ℚ (g 0) := by
      refine ⟨toPj (t₀ :: P') 0, ?_, ?_⟩
      · intro hp
        apply hk
        rw [← toPj_eval 0 k, hp, Polynomial.eval_zero]
      · rw [toPj_aeval]; exact h0
    have hk' : ∀ c : ℚ, (algebraMap ℚ E c)′ = 0 := fun c ↦ by
      rw [eq_ratCast]; exact Differential.deriv_ratCast_L c
    have := deriv_eq_zero_of_isAlgebraic_const hk' _ halg
    rw [hx] at this
    exact one_ne_zero this

lemma pev_alg (g : ℕ → E) (P : LD.Pol) (j : ℕ) (h : ∀ t ∈ P, ∀ i, i ≠ j → t.1.getD i 0 = 0)
    (h1 : sumC P ≠ 0) (h0 : LD.pev g P = 0) : IsAlgebraic ℚ (g j) := by
  refine ⟨toPj P j, ?_, ?_⟩
  · intro hp
    apply h1
    rw [← toPj_eval1 j P, hp, Polynomial.eval_zero]
  · rw [toPj_aeval, ← pev_single g P j h, h0]

lemma pev_pm1 (g : ℕ → E) (P : LD.Pol) (j : ℕ) (h : ∀ t ∈ P, ∀ i, i ≠ j → t.1.getD i 0 = 0)
    (h1 : sumC P ≠ 0) (hm : sumM P j ≠ 0) (hv : g j = 1 ∨ g j = -1) : LD.pev g P ≠ 0 := by
  rw [pev_single g P j h]
  rcases hv with hv | hv
  · rw [hv, sum_one]; exact_mod_cast h1
  · rw [hv, sum_m1]; exact_mod_cast hm

end Single

section SemA

variable {E : Type} [Field E] [CharZero E] [Differential E]
variable {x : E} {ν : NE → E} {L : List NE}
variable (hR : Real x ν L) (hL : Closed L) (hok : ∀ n ∈ L, ok n = true) (hx : x′ = 1)
include hR hL hok hx

lemma nzgBA_ok {g : NE} (h : nzgBA L g = true) : (val x ν g)′ ≠ 0 := by
  unfold nzgBA at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, hokg⟩, h⟩ := h
  split at h
  · next dg hdg =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hokd, h⟩ := h
    split at h
    · next r hr =>
      have hf := fl0_ok hR hL hok hx
      have hrl := rlN_ok hR hL hok hx
      have hX := nzPf_ok hR hL hok hx (fl0 L) hf (rlN L) hrl
      obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ r hr
      rw [enc_val x ν dg hokd] at v₁
      rw [← dNE_val x ν hx g dg (fun s hs ↦ real_cl hR s (hg s hs)) hdg, v₁]
      have hP : LD.pev (LD.gA x (ρE ν) (atoms L)) r.1 ≠ 0 := by
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact nzPol_ok (fl0 L) hf (rlN L) hrl _ hX _ h
        · exact nzMX_ok _ (by rw [gA_zero]; exact hx) _ hf _ h
      exact mul_ne_zero hP (inv_ne_zero (mul_ne_zero (LD.mev_ne_zero _ _ _ hf n₁) q₁))
    · cases h
  · cases h

lemma flagsA1_ok : ∀ i, flagsA1 L i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0 := by
  intro i hi
  have hi := memo_true hi
  simp only [Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact fl0_ok hR hL hok hx i hi
  · rcases atoms_cases L i with h0 | h0 | ⟨n, hn', h0⟩
    · rw [h0] at hi; simp [flT] at hi
    · rw [h0] at hi; simp [flT] at hi
    · have hokn := cl_ok hok hn'
      have hc := real_cl hR n hn'
      rw [gA_enc x ν L h0 hokn]
      rw [h0] at hi
      cases n with
      | sin a =>
        simp only [enc, flT, dec_enc a hokn] at hi
        exact (pair_ne hc (nzgBA_ok hR hL hok hx hi)).1
      | cos a =>
        simp only [enc, flT, dec_enc a hokn] at hi
        exact (pair_ne hc (nzgBA_ok hR hL hok hx hi)).2
      | tan a =>
        simp only [enc, flT, dec_enc a hokn] at hi
        have h2 := pair_ne hc.1 (nzgBA_ok hR hL hok hx hi)
        show ν (.tan a) ≠ 0
        rw [hc.2.2]
        exact div_ne_zero h2.1 h2.2
      | root k a =>
        cases k with
        | zero => simp [ok] at hokn
        | succ k => simp [enc, flT] at hi
      | x => simp [enc, flT] at hi
      | cst _ => simp [enc, flT] at hi
      | add _ _ => simp [enc, flT] at hi
      | mul _ _ => simp [enc, flT] at hi
      | neg _ => simp [enc, flT] at hi
      | inv _ => simp [enc, flT] at hi
      | exp _ => simp [enc, flT] at hi
      | log a =>
        simp only [enc, flT, dec_enc a hokn] at hi
        have ha := nzgBA_ok hR hL hok hx hi
        show ν (.log a) ≠ 0
        intro h0
        obtain ⟨hd, hne, -⟩ := hc
        rw [h0, map_zero] at hd
        exact ha ((div_eq_zero_iff.mp hd.symm).resolve_right hne)
      | atan a =>
        simp only [enc, flT, dec_enc a hokn] at hi
        have ha := nzgBA_ok hR hL hok hx hi
        show ν (.atan a) ≠ 0
        intro h0
        obtain ⟨hd, hne⟩ := hc
        rw [h0, map_zero] at hd
        exact ha ((div_eq_zero_iff.mp hd.symm).resolve_right hne)

lemma flagsA_ok : ∀ i, flagsA L i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0 := by
  intro i hi
  have h := memo_true hi
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact flagsA1_ok hR hL hok hx i h
  · have hf1 := flagsA1_ok hR hL hok hx
    have hrl := rlN_ok hR hL hok hx
    have hX := nzPf_ok hR hL hok hx (flagsA1 L) hf1 (rlN L) hrl
    rcases atoms_cases L i with h0 | h0 | ⟨n, hn, h0⟩
    · rw [h0] at h; simp [flR] at h
    · rw [h0] at h; simp [flR] at h
    · have hokn := cl_ok hok hn
      rw [h0] at h
      cases n with
      | root k a =>
        cases k with
        | zero => simp [ok] at hokn
        | succ k =>
          simp only [enc, flR] at h
          split at h
          · next r hr =>
            have hoka : ok a = true := by simp only [ok, Bool.and_eq_true] at hokn; exact hokn.2
            obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf1 hrl hX _ r hr
            rw [enc_val x ν a hoka] at v₁
            have hP := nzPol_ok _ hf1 _ hrl _ hX _ h
            have hva : val x ν a ≠ 0 := by
              rw [v₁]
              exact mul_ne_zero hP (inv_ne_zero (mul_ne_zero (LD.mev_ne_zero _ _ _ hf1 n₁) q₁))
            rw [gA_enc x ν L h0 hokn]
            show ν (.root (k + 1) a) ≠ 0
            intro h2
            apply hva
            rw [← (real_cl hR _ hn : ν (.root (k + 1) a) ^ (k + 1) = val x ν a), h2]
            simp
          · cases h
      | _ => simp [enc, flR] at h

lemma trigNZ_ok (P : LD.Pol) (h : trigNZ (atoms L) (flTm L) P = true) :
    LD.pev (LD.gA x (ρE ν) (atoms L)) P ≠ 0 := by
  unfold trigNZ at h
  split at h
  · cases h
  · next j _ =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_range] at h
    obtain ⟨⟨hsing, htz⟩, h⟩ := h
    have hft := memo_true htz
    have hs : ∀ t ∈ P, ∀ i, i ≠ j → t.1.getD i 0 = 0 := by
      intro t ht i hi
      by_cases hl : i < t.1.length
      · exact (hsing t ht i hl).resolve_left hi
      · exact List.getD_eq_default _ _ (by omega)
    have hk : ∀ c : ℚ, (algebraMap ℚ E c)′ = 0 := fun c ↦ by
      rw [eq_ratCast]; exact Differential.deriv_ratCast_L c
    rcases atoms_cases L j with h0 | h0 | ⟨n, hn, h0⟩
    · rw [h0] at h; simp at h
    · rw [h0] at h; simp at h
    · have hokn := cl_ok hok hn
      have hc := real_cl hR n hn
      rw [h0] at h hft
      have hgj := gA_enc x ν L h0 hokn
      intro hz
      cases n with
      | sin a =>
        simp only [enc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        simp only [enc, flT, dec_enc a hokn] at hft
        obtain ⟨h1, hm⟩ := h
        have hnz := hft
        have ha := nzgBA_ok hR hL hok hx hnz
        have hd := deriv_eq_zero_of_isAlgebraic_const hk _ (pev_alg _ P j hs h1 hz)
        rw [hgj] at hd
        simp only [val] at hd
        obtain ⟨hS, -, hSC⟩ := hc
        have hC0 : ν (.cos a) = 0 := by
          rw [hd] at hS
          exact (mul_eq_zero.mp hS.symm).resolve_left ha
        have hv : ν (.sin a) = 1 ∨ ν (.sin a) = -1 := by
          rw [hC0] at hSC
          have : (ν (.sin a) - 1) * (ν (.sin a) + 1) = 0 := by linear_combination hSC
          rcases mul_eq_zero.mp this with h' | h'
          · left; linear_combination h'
          · right; linear_combination h'
        refine pev_pm1 _ P j hs h1 (hm.resolve_left (by norm_num)) ?_ hz
        rw [hgj]; exact hv
      | cos a =>
        simp only [enc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        simp only [enc, flT, dec_enc a hokn] at hft
        obtain ⟨h1, hm⟩ := h
        have hnz := hft
        have ha := nzgBA_ok hR hL hok hx hnz
        have hd := deriv_eq_zero_of_isAlgebraic_const hk _ (pev_alg _ P j hs h1 hz)
        rw [hgj] at hd
        simp only [val] at hd
        obtain ⟨-, hC, hSC⟩ := hc
        have hS0 : ν (.sin a) = 0 := by
          rw [hd] at hC
          have := neg_eq_zero.mp hC.symm
          exact (mul_eq_zero.mp this).resolve_left ha
        have hv : ν (.cos a) = 1 ∨ ν (.cos a) = -1 := by
          rw [hS0] at hSC
          have : (ν (.cos a) - 1) * (ν (.cos a) + 1) = 0 := by linear_combination hSC
          rcases mul_eq_zero.mp this with h' | h'
          · left; linear_combination h'
          · right; linear_combination h'
        refine pev_pm1 _ P j hs h1 (hm.resolve_left (by norm_num)) ?_ hz
        rw [hgj]; exact hv
      | tan a =>
        simp only [enc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        simp only [enc, flT, dec_enc a hokn] at hft
        obtain ⟨h1, -⟩ := h
        have hnz := hft
        have ha := nzgBA_ok hR hL hok hx hnz
        have hd := deriv_eq_zero_of_isAlgebraic_const hk _ (pev_alg _ P j hs h1 hz)
        rw [hgj] at hd
        simp only [val] at hd
        obtain ⟨⟨hS, hC, hSC⟩, hC0, hT⟩ := hc
        have hST : ν (.sin a) = ν (.tan a) * ν (.cos a) := by
          rw [hT]; field_simp
        have h2 : (ν (.sin a))′ = (ν (.tan a))′ * ν (.cos a) + ν (.tan a) * (ν (.cos a))′ := by
          rw [hST, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
        rw [hd, hS, hC, hT] at h2
        apply ha
        have h3 : (val x ν a)′ * (ν (.sin a) ^ 2 + ν (.cos a) ^ 2) = 0 := by
          field_simp at h2
          linear_combination h2
        rw [hSC, mul_one] at h3
        exact h3
      | root k a =>
        cases k with
        | zero => simp [ok] at hokn
        | succ k => simp [enc] at h
      | x => simp [enc] at h
      | cst _ => simp [enc] at h
      | add _ _ => simp [enc] at h
      | mul _ _ => simp [enc] at h
      | neg _ => simp [enc] at h
      | inv _ => simp [enc] at h
      | exp _ => simp [enc] at h
      | log _ => simp [enc] at h
      | atan _ => simp [enc] at h

lemma nzPA_ok (fl : ℕ → Bool) (hf : ∀ i, fl i = true → LD.gA x (ρE ν) (atoms L) i ≠ 0) :
    ∀ P, nzPA (atoms L) fl (rlN L) (flTm L) (logN (atoms L) fl (rlN L))
      (EX.atanN (atoms L) fl (rlN L) (atoms L)) P = true →
      LD.pev (LD.gA x (ρE ν) (atoms L)) P ≠ 0 := by
  intro P hP
  simp only [nzPA, Bool.or_eq_true] at hP
  rcases hP with (hP | hP) | hP
  · exact nzPf_ok hR hL hok hx fl hf (rlN L) (rlN_ok hR hL hok hx) P hP
  · exact trigNZ_ok hR hL hok hx P hP
  · exact nzMX_ok _ (by rw [gA_zero]; exact hx) fl hf P hP

/-- **The identity check is correct**: `f = q F` for a rational `q`. -/
theorem idCheckA_val {f F : NE} (h : idCheckA L f F = true) :
    ∃ q : ℚ, val x ν f = q * val x ν F := by
  unfold idCheckA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hokf, hokF⟩, h⟩ := h
  split at h
  · next r s hr hs =>
    have hf := flagsA_ok hR hL hok hx
    have hrl := rlN_ok hR hL hok hx
    have hX := nzPA_ok hR hL hok hx _ hf
    obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ r hr
    obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x (ρE ν) _ _ _ _ hf hrl hX _ s hs
    simp only [Bool.or_eq_true] at h
    obtain ⟨q, hq⟩ : ∃ q : ℚ, LD.pev (LD.gA x (ρE ν) (atoms L)) r.1 *
        (LD.mev (LD.gA x (ρE ν) (atoms L)) r.2.1 * LD.pev (LD.gA x (ρE ν) (atoms L)) r.2.2)⁻¹ =
        q * (LD.pev (LD.gA x (ρE ν) (atoms L)) s.1 *
          (LD.mev (LD.gA x (ρE ν) (atoms L)) s.2.1 * LD.pev (LD.gA x (ρE ν) (atoms L)) s.2.2)⁻¹) := by
      rcases h with h | h
      · exact EX.prop3_val x (ρE ν) _ _ hrl r s h (LD.mev_ne_zero _ _ _ hf n₁) q₁
          (LD.mev_ne_zero _ _ _ hf n₂) q₂
      · simp only [Bool.and_eq_true] at h
        exact propRA_val _ _ hrl _ (radL_ok hR hL hok hx _ hf _ hrl) r s h.2
          (LD.mev_ne_zero _ _ _ hf n₁) q₁ (LD.mev_ne_zero _ _ _ hf n₂) q₂
    refine ⟨q, ?_⟩
    rw [← enc_val x ν f hokf, ← enc_val x ν F hokF, v₁, v₂, hq]
  · cases h

end SemA

/-- `idCheckA` on the nodes of `f` without repetitions. -/
theorem idCheckE {E : Type} [Field E] [CharZero E] [Differential E] {x : E} {ν : NE → E}
    {f g G : NE} (hR : Real x ν f.nodes) (hok : ∀ n ∈ f.nodes, ok n = true) (hx : x′ = 1)
    (h : idCheckA f.nodes.eraseDups g G = true) : ∃ q : ℚ, val x ν g = q * val x ν G :=
  idCheckA_val (fun n hn ↦ hR n (List.mem_eraseDups.mp hn))
    (fun n hn s hs ↦ List.mem_eraseDups.mpr (closed_nodes f n (List.mem_eraseDups.mp hn) s hs))
    (fun n hn ↦ hok n (List.mem_eraseDups.mp hn)) hx h

/-! ### The steps -/

/-- **The substitution `u = g`** (`subOK` with `idCheckA`). -/
def subOKA (f g H : NE) : Bool :=
  match dNE g with
  | some dg =>
    ((subst g H).nodes.all fun s ↦ decide (s ∈ cl f.nodes)) &&
      (g.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
      idCheckA f.nodes.eraseDups f (.mul (subst g H) dg)
  | none => false

/-- **A rewriting** `f = q f'` (`eqOK` with `idCheckA`). -/
def eqOKA (f f' : NE) : Bool :=
  (f'.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) && idCheckA f.nodes.eraseDups f f'

/-- **An exact derivative with a remainder**: `f − R = q F′`, `F′ = dNE F`, the nodes of `F` and
of `R` among those of `f` and their partners. -/
def exROK (f F R : NE) : Bool :=
  match dNE F with
  | some dF =>
    (F.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) &&
      (R.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
      idCheckA f.nodes.eraseDups (.add f (.neg R)) dF
  | none => false

lemma sok_zero : SOK (.cst 0) := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  simpa [val] using hasElementaryIntegral_of_deriv (0 : E)

lemma sok_eqA {f f' : NE} (h : eqOKA f f' = true) (h' : SOK f') : SOK f := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  simp only [eqOKA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hok⟩, hid⟩ := h
  obtain ⟨q, hq⟩ := idCheckE hR hok hx hid
  rw [hq]
  exact (h' Kc E hC hconst x ν hx fun n hn ↦ real_cl hR n (hs n hn)).const_mul (q : E)
    (Differential.deriv_ratCast_L q)

/-- **An exact derivative with a remainder.** -/
lemma sok_exR {f F R : NE} (h : exROK f F R = true) (hRs : SOK R) : SOK f := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  unfold exROK at h
  split at h
  · next dF hd =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hF, hRn⟩, hok⟩, hid⟩ := h
    have hcl := real_cl hR
    have hdF : val x ν dF = (val x ν F)′ :=
      dNE_val x ν hx F dF (fun s hs ↦ hcl s (hF s hs)) hd
    obtain ⟨q, hq⟩ := idCheckE hR hok hx hid
    simp only [val] at hq
    rw [hdF] at hq
    have e : val x ν f = (q : E) * (val x ν F)′ + val x ν R := by linear_combination hq
    rw [e]
    exact ((hasElementaryIntegral_of_deriv (val x ν F)).const_mul (q : E)
      (Differential.deriv_ratCast_L q)).add (hRs Kc E hC hconst x ν hx fun n hn ↦ hcl n (hRn n hn))
  · cases h

set_option maxHeartbeats 1600000 in
-- the rescaled derivation
/-- **The substitution `u = g`** (with `idCheckA`). -/
lemma sok_subA {f g H : NE} (h : subOKA f g H = true) (hH : SOK H) : SOK f := by
  intro Kc E _ _ _ _ dE _ _ _ hC hconst x ν hx hR
  unfold subOKA at h
  split at h
  · next dg hd =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, hg⟩, hok⟩, hid⟩ := h
    have hcl := real_cl hR
    have hdg : val x ν dg = (val x ν g)′ :=
      dNE_val x ν hx g dg (fun s hs' ↦ hcl s (hg s hs')) hd
    obtain ⟨q, hq⟩ := idCheckE hR hok hx hid
    simp only [val] at hq
    rw [hdg] at hq
    by_cases h0 : (val x ν g)′ = 0
    · have e0 : val x ν f = 0 := by rw [hq, h0]; ring
      rw [e0]
      simpa using hasElementaryIntegral_of_deriv (0 : E)
    · set φ := ((val x ν g)′)⁻¹ with hφ
      have hφ0 : φ ≠ 0 := inv_ne_zero h0
      have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
        @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
          change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
          rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
            hC k, map_zero, mul_zero])
      have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
        fun z hz ↦ hconst z ((mul_eq_zero.mp (show φ * dE.deriv z = 0 from hz)).resolve_left hφ0)
      have hu : (rescale dE φ).deriv (val x ν g) = 1 := by
        show φ * dE.deriv (val x ν g) = 1
        exact inv_mul_cancel₀ h0
      have hR' : @Real E _ _ (rescale dE φ) (val x ν g) (fun m ↦ ν (subst g m)) H.nodes :=
        fun n hn ↦ clause_subst dE φ x ν g n (hcl _ (hs _ (subst_nodes g H n hn)))
      unfold SOK at hH
      have key := @hH Kc E _ _ _ _ (rescale dE φ) hDA _ _ hC hconst' (val x ν g)
        (fun m ↦ ν (subst g m)) hu hR'
      rw [val_subst] at key
      have key2 : HasElementaryIntegral ((val x ν g)′ * val x ν (subst g H)) :=
        (hasElementaryIntegral_rescale_iff dE φ _ hφ0).mp (by
          rw [← mul_assoc, hφ, inv_mul_cancel₀ h0, one_mul]; exact key)
      have := key2.const_mul (q : E) (Differential.deriv_ratCast_L q)
      rw [hq]
      convert this using 1
      ring
  · cases h

/-! ### Inverses pushed down to the factors -/

mutual
/-- The expression with the inverses of products split (`(a b)⁻¹ = a⁻¹ b⁻¹`): the normal form
`EX.nf3` inverts one factor at a time, each known nonzero. The nodes are unchanged. -/
def push : NE → NE
  | .add a b => .add (push a) (push b)
  | .mul a b => .mul (push a) (push b)
  | .neg a => .neg (push a)
  | .inv a => pinv a
  | e => e

/-- The inverse of `e`, pushed down. -/
def pinv : NE → NE
  | .mul a b => .mul (pinv a) (pinv b)
  | .neg a => .neg (pinv a)
  | .inv a => push a
  | e => .inv (push e)
end

mutual
lemma push_nodes : ∀ e : NE, (push e).nodes = e.nodes
  | .add a b => by simp only [push, nodes, push_nodes a, push_nodes b]
  | .mul a b => by simp only [push, nodes, push_nodes a, push_nodes b]
  | .neg a => by simp only [push, nodes, push_nodes a]
  | .inv a => by simp only [push, nodes, pinv_nodes a]
  | .x => by simp [push, pinv, nodes, val]
  | .cst _ => by simp [push, pinv, nodes, val]
  | .root _ _ => by simp [push, pinv, nodes, val]
  | .exp _ => by simp [push, pinv, nodes, val]
  | .log _ => by simp [push, pinv, nodes, val]
  | .atan _ => by simp [push, pinv, nodes, val]
  | .sin _ => by simp [push, pinv, nodes, val]
  | .cos _ => by simp [push, pinv, nodes, val]
  | .tan _ => by simp [push, pinv, nodes, val]

lemma pinv_nodes : ∀ e : NE, (pinv e).nodes = e.nodes
  | .mul a b => by simp only [pinv, nodes, pinv_nodes a, pinv_nodes b]
  | .neg a => by simp only [pinv, nodes, pinv_nodes a]
  | .inv a => by simp only [pinv, nodes, push_nodes a]
  | .add a b => by simp only [pinv, nodes, push, push_nodes a, push_nodes b]
  | .x => by simp [push, pinv, nodes, val]
  | .cst _ => by simp [push, pinv, nodes, val]
  | .root _ _ => by simp [push, pinv, nodes, val]
  | .exp _ => by simp [push, pinv, nodes, val]
  | .log _ => by simp [push, pinv, nodes, val]
  | .atan _ => by simp [push, pinv, nodes, val]
  | .sin _ => by simp [push, pinv, nodes, val]
  | .cos _ => by simp [push, pinv, nodes, val]
  | .tan _ => by simp [push, pinv, nodes, val]
end

mutual
lemma push_val {E : Type*} [Field E] (x : E) (ν : NE → E) : ∀ e : NE,
    val x ν (push e) = val x ν e
  | .add a b => by simp only [push, val, push_val x ν a, push_val x ν b]
  | .mul a b => by simp only [push, val, push_val x ν a, push_val x ν b]
  | .neg a => by simp only [push, val, push_val x ν a]
  | .inv a => by simp only [push, val, pinv_val x ν a]
  | .x => by simp [push, pinv, nodes, val]
  | .cst _ => by simp [push, pinv, nodes, val]
  | .root _ _ => by simp [push, pinv, nodes, val]
  | .exp _ => by simp [push, pinv, nodes, val]
  | .log _ => by simp [push, pinv, nodes, val]
  | .atan _ => by simp [push, pinv, nodes, val]
  | .sin _ => by simp [push, pinv, nodes, val]
  | .cos _ => by simp [push, pinv, nodes, val]
  | .tan _ => by simp [push, pinv, nodes, val]

lemma pinv_val {E : Type*} [Field E] (x : E) (ν : NE → E) : ∀ e : NE,
    val x ν (pinv e) = (val x ν e)⁻¹
  | .mul a b => by simp only [pinv, val, pinv_val x ν a, pinv_val x ν b, mul_inv]
  | .neg a => by simp only [pinv, val, pinv_val x ν a, inv_neg]
  | .inv a => by simp only [pinv, val, push_val x ν a, inv_inv]
  | .add a b => by simp only [pinv, val, push, push_val x ν a, push_val x ν b]
  | .x => by simp [push, pinv, nodes, val]
  | .cst _ => by simp [push, pinv, nodes, val]
  | .root _ _ => by simp [push, pinv, nodes, val]
  | .exp _ => by simp [push, pinv, nodes, val]
  | .log _ => by simp [push, pinv, nodes, val]
  | .atan _ => by simp [push, pinv, nodes, val]
  | .sin _ => by simp [push, pinv, nodes, val]
  | .cos _ => by simp [push, pinv, nodes, val]
  | .tan _ => by simp [push, pinv, nodes, val]
end

lemma sok_push {f : NE} (h : SOK (push f)) : SOK f := by
  intro Kc E _ _ _ _ _ _ _ _ hC hconst x ν hx hR
  have := h Kc E hC hconst x ν hx (by rw [push_nodes]; exact hR)
  rwa [push_val] at this

/-! ### The candidates (library code: it proposes, the checks decide) -/

/-- The sample points. -/
def ptsX : List Float :=
  [0.3712, 0.6183, 1.2347, 1.7129, 2.4311, -0.4421, -1.3317, 0.5137, 0.8291, 1.0473, 1.4519,
    1.9033, 2.1777, 2.7341, -0.2713, -0.7919, -1.0391, -1.7183, -2.2251, 0.4459, 0.7013, 0.9377,
    1.1291, 1.3907, 1.5803, 1.8241, 2.0519, 2.3089, 2.6011, 2.9113, -0.6037, -0.9203, -1.2011,
    -1.5129, -1.9381, -2.4983, 3.1477, 3.4421, 0.2311, 0.1597, 0.3141, 0.4013, 0.5789, 0.6797,
    0.7651, 0.8807, 0.9811, 1.1873, 1.3311, 1.6217, 1.7777, 1.8613, 1.9721, 2.2531, 2.3797,
    2.5231, 2.8111, 3.0179, 3.2939, 3.6203, -0.1313, -0.3519, -0.5211, -0.6833, -0.8611,
    -1.1197, -1.4111, -1.6311, -2.0111, -2.7111, 0.1111, 0.2003, 0.2809, 0.4733, 0.5503,
    -2.9137, -3.1771, -3.4519, -3.7213, -0.5581, -0.6411, -0.7333, -0.8237, -0.9617, -1.0811,
    -1.2733, -1.3711, -1.4719, -1.5711, -1.6913, -1.8137, -1.8911, -2.1137, -2.3171, -2.5713]

/-- A finite value of moderate size. -/
def finF (v : Float) : Bool := v.isFinite && v.abs < 1e30

/-- An integer from a float of moderate size. -/
def fltInt (n : Float) : ℤ :=
  if n ≥ 0 then (n.toUInt64.toNat : ℤ) else -((-n).toUInt64.toNat : ℤ)

/-- A rational with a small denominator near `r` (rational reconstruction). -/
def ratOfF (r : Float) : Option ℚ :=
  if !(finF r) || r.abs > 1e9 then none else
  (List.range 2000).findSome? fun d0 ↦
    let d := (d0 + 1).toFloat
    let n := (r * d).round
    if (r - n / d).abs ≤ 1e-6 * (1 + r.abs) then some (mkRat (fltInt n) (d0 + 1)) else none

/-- Numerically `a = r b` for a rational `r`. -/
def ratioQ (a b : NE) : Option ℚ :=
  let rs := (ptsX.take 16).filterMap fun t ↦
    let va := evalF t a
    let vb := evalF t b
    if finF va ∧ finF vb ∧ vb.abs > 1e-9 ∧ va.abs > 1e-12 then some (va / vb) else none
  match rs with
  | r₀ :: rs' =>
    if 3 ≤ rs'.length ∧ rs'.all (fun r ↦ (r - r₀).abs ≤ 1e-8 * (1 + r₀.abs)) then ratOfF r₀
    else none
  | [] => none

/-- The factors of a product, inverses of products split, signs and rationals apart. -/
def facs : NE → List NE
  | .mul a b => facs a ++ facs b
  | .neg a => .cst (-1) :: facs a
  | .inv (.mul a b) => facs (.inv a) ++ facs (.inv b)
  | .inv (.neg a) => .cst (-1) :: facs (.inv a)
  | .inv (.inv a) => facs a
  | .inv (.cst q) => [.cst q⁻¹]
  | e => [e]

/-- The terms of `f`: the products distributed over the sums (at most `k` terms). -/
def expandT (k : ℕ) : NE → List NE
  | .add a b => expandT k a ++ expandT k b
  | .neg a => (expandT k a).map .neg
  | .mul a b =>
    let ta := expandT k a
    let tb := expandT k b
    if ta.length * tb.length ≤ k then ta.flatMap fun s ↦ tb.map fun t ↦ .mul s t
    else [.mul a b]
  | e => [e]

/-- A factor that may stay in a denominator: known nonzero by the flags (`x`, an exponential, a
rational function of `x`, a root of one, a logarithm of a rational, a trigonometric atom). -/
def okDen : NE → Bool
  | .x => true
  | .exp _ => true
  | .root _ _ => true
  | .log (.cst c) => decide (c ≠ 1)
  | .sin _ | .cos _ | .tan _ => true
  | e => e.nodes.isEmpty && hasX e

/-- One factor `d` of `u′` cancelled against the factors of `t` (equal, or proportional with a
rational ratio). -/
def cancel1 (tf : List NE) (d : NE) : Option (ℚ × List NE) :=
  match tf.findIdx? (· = d) with
  | some i => some (1, tf.eraseIdx i)
  | none =>
    let one := (List.range tf.length).findSome? fun i ↦
      match tf.getD i (.cst 0) with
      | .cst _ => none
      | a => (ratioQ a d).map fun r ↦ (r, tf.eraseIdx i)
    match one with
    | some r => some r
    | none =>
    -- two factors together (`(−2x log x sin(2x − 2) + cos(2x − 2)) · 1/x` for a derivative)
    if 10 < tf.length then none else
    (List.range tf.length).findSome? fun i ↦ (List.range tf.length).findSome? fun k ↦
      if k ≤ i then none else
      match tf.getD i (.cst 0), tf.getD k (.cst 0) with
      | .cst _, _ => none
      | _, .cst _ => none
      | a, b => (ratioQ (.mul a b) d).map fun r ↦ (r, (tf.eraseIdx k).eraseIdx i)

/-- `t/u′` as a list of factors: the factors of `u′` cancelled, or moved to the other side. -/
def divF (tf df : List NE) : Option (List NE) :=
  df.foldlM (init := tf) fun acc d ↦
    match d with
    | .cst q => if q = 0 then none else some (.cst q⁻¹ :: acc)
    | _ =>
      match cancel1 acc d with
      | some (r, acc') => some (.cst r :: acc')
      | none =>
        match d with
        | .inv h => some (h :: acc)
        | _ => if okDen d then some (.inv d :: acc) else none

/-- The product of the factors, the rationals collected. -/
def mkProd (l : List NE) : NE :=
  let c := (l.filterMap fun e ↦ match e with | .cst q => some q | _ => none).prod
  let r := l.filter fun e ↦ match e with | .cst _ => false | _ => true
  if c = 1 then prodL r else prodL (.cst c :: r)

/-- The candidates `A u` for the node `u` and the term `t`. -/
def candF (t u : NE) : Option NE := do
  let du ← dNE u
  let A ← divF (facs t) (facs du)
  let F := mkProd (A ++ [u])
  if decide (size F ≤ 120) then some F else none

/-- The common part of two lists (with multiplicities). -/
def interL : List NE → List NE → List NE
  | [], _ => []
  | a :: c, l => if l.contains a then a :: interL c (l.erase a) else interL c l

/-- The common factors of the terms collected: `Π c · (Σ rᵢ)`. -/
def collect (ts : List NE) : NE :=
  match ts.map facs with
  | [] => .cst 0
  | f₀ :: fs =>
    let com := fs.foldl interL (f₀.filter fun a ↦ match a with | .cst _ => false | _ => true)
    let rest := (f₀ :: fs).map fun l ↦ prodL (com.foldl (fun acc a ↦ acc.erase a) l)
    prodL (com ++ [sumL rest])

/-- The dot product. -/
def dotF (a b : List Float) : Float := (List.zipWith (· * ·) a b).foldl (· + ·) 0

/-- **Least squares** by Gram–Schmidt (modified) with the dependent columns dropped: the
coefficients (`0` for the dropped columns) and the relative residual. -/
def lsq (cols : List (List Float)) (b : List Float) : List Float × Float :=
  let nrm := fun (v : List Float) ↦ Float.sqrt (dotF v v)
  -- the basis `qs`, and for each kept column its index, its `R` entries and its diagonal
  let st := (cols.zipIdx).foldl (fun (st : List (List Float) × List (ℕ × List Float × Float))
      (ja : List Float × ℕ) ↦
    let (qs, kept) := st
    let a := ja.1
    let a0 := nrm a
    let (v, rs) := qs.foldl (fun (vr : List Float × List Float) q ↦
      let r := dotF q vr.1
      (List.zipWith (fun s t ↦ s - r * t) vr.1 q, vr.2 ++ [r])) (a, [])
    let nv := nrm v
    if a0 > 1e-10 * nrm b ∧ nv > 1e-9 * a0 then (qs ++ [v.map (· / nv)], kept ++ [(ja.2, rs, nv)])
    else (qs, kept)) ([], [])
  let qs := st.1
  let kept := st.2.toArray
  let y := (qs.map fun q ↦ dotF q b).toArray
  let K := kept.size
  -- back substitution
  let cs : Array Float := (List.range K).reverse.foldl (fun (cs : Array Float) k ↦
    let s := (List.range K).foldl (fun s l ↦
      if k < l then s + (kept[l]!.2.1.getD k 0) * cs[l]! else s) 0
    cs.set! k ((y[k]! - s) / kept[k]!.2.2)) (Array.replicate K 0)
  let coef := (List.range cols.length).map fun j ↦
    match (List.range K).find? (fun k ↦ kept[k]!.1 = j) with
    | some k => cs[k]!
    | none => 0
  let fit := (List.range b.length).map fun i ↦
    (List.zipWith (fun c col ↦ c * col.getD i 0) coef cols).foldl (· + ·) 0
  let res := nrm (List.zipWith (· - ·) b fit) / (nrm b + 1e-300)
  (coef, res)

/-- The rows: the values of `f` and of the columns at the sample points where all are finite,
scaled. -/
def rowsX (f : NE) (cols : List NE) : List Float × List (List Float) :=
  let rows := ptsX.filterMap fun t ↦
    let b := evalF t f
    let vs := cols.map (evalF t)
    if finF b ∧ vs.all finF then
      let s := (vs.foldl (fun m v ↦ max m v.abs) b.abs) + 1e-300
      some (b / s, vs.map (· / s))
    else none
  (rows.map (·.1), (List.range cols.length).map fun j ↦ rows.map fun r ↦ r.2.getD j 0)

/-- The numerical solution `f = Σ cⱼ colⱼ`, rational, with enough sample points. -/
def solveQ (f : NE) (cols : List NE) : Option (List ℚ) :=
  let (b, A) := rowsX f cols
  if b.length < cols.length + 6 then none else
  let (c, res) := lsq A b
  if res > 1e-7 then none else
  -- the small coefficients dropped, the others fitted again
  let mx := c.foldl (fun m v ↦ max m v.abs) 0
  let keep := (List.range c.length).filter fun j ↦ (c.getD j 0).abs > 1e-4 * mx
  let (c2, res2) := lsq (keep.map fun j ↦ A.getD j []) b
  if res2 > 1e-7 then none else
  (List.range c.length).mapM fun j ↦
    match keep.findIdx? (· = j) with
    | some k => ratOfF (c2.getD k 0)
    | none => some 0

/-- `Σ q t` without the zero terms. -/
def lincomb (l : List (ℚ × NE)) : NE :=
  match l.filter (fun p ↦ p.1 ≠ 0) with
  | [] => .cst 0
  | l' => sumL (l'.map fun p ↦ if p.1 = 1 then p.2 else .mul (.cst p.1) p.2)

/-- **The candidates** `(F, R)`: `f = q F′ + R` numerically, `R` a combination of the terms of
`f` without a trigonometric node of a non-polynomial argument. -/
def exCands (f : NE) : List (NE × NE) :=
  let ts0 := expandT 40 f
  let ts := if ts0.length ≤ 40 then ts0 else sumTerms f
  -- for the candidates also the terms not distributed, and the common factors collected
  let t1 := (sumTerms f ++ [collect (sumTerms f), collect ts]).eraseDups
  let us := ((cl f.nodes).eraseDups).filter hasX
  -- the candidates of the terms not distributed first
  let Fs := ((us.flatMap fun u ↦ t1.filterMap fun t ↦ candF t u) ++
    (us.flatMap fun u ↦ (ts.take 40).filterMap fun t ↦ candF t u)).eraseDups.take 40
  if Fs.isEmpty then [] else
  let dFs := Fs.filterMap fun F ↦ (dNE F).map fun d ↦ (F, d)
  let exact := match solveQ f (dFs.map (·.2)) with
    | some c => [(lincomb (c.zip (dFs.map (·.1))), NE.cst 0)]
    | none => []
  if !exact.isEmpty then exact else
  let easy := (ts.filter fun t ↦ !hardTrig t).take 20
  if easy.isEmpty then [] else
  match solveQ f (dFs.map (·.2) ++ easy) with
  | some c =>
    let cF := c.take dFs.length
    let cR := c.drop dFs.length
    if cF.all (· = 0) then [] else
    [(lincomb (cF.zip (dFs.map (·.1))), lincomb (cR.zip easy))]
  | none => []

/-! ### The search -/

/-- The certificates: those of `findSC` and the exact derivatives with a remainder. -/
inductive SX : Type
  | baseU
  | baseT (b : NE)
  | add (c₁ c₂ : SX)
  | neg (c : SX)
  | sub (g H : NE) (c : SX)
  | eq (f' : NE) (c : SX)
  | ex (F R : NE) (c : Option SX)
  deriving Repr, Inhabited

variable (D DT : UE → Option Bool) (hD : UOK D) (hDT : UOK DT)

/-- Sums and signs. -/
def splitSX (r : NE → Option SX) : NE → Option SX
  | .add a b => (r a).bind fun c₁ ↦ (r b).map (SX.add c₁)
  | .neg a => (r a).map SX.neg
  | _ => none

lemma splitSX_spec (r : NE → Option SX) (hr : ∀ e c, r e = some c → SOK e) :
    ∀ f c, splitSX r f = some c → SOK f := by
  intro f c h
  cases f with
  | add a b =>
    obtain ⟨c₁, h₁, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c₂, h₂, -⟩ := Option.map_eq_some_iff.mp h2
    exact sok_add (hr a c₁ h₁) (hr b c₂ h₂)
  | neg a =>
    obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp h
    exact sok_neg (hr a c₁ h₁)
  | _ => simp [splitSX] at h

/-- The exact derivatives: the candidates checked, the remainder decided by `r`. -/
def exStep (r : NE → Option SX) (f : NE) : Option SX :=
  (exCands f).findSome? fun FR ↦
    if exROK f FR.1 FR.2 then
      if FR.2 = .cst 0 then some (.ex FR.1 FR.2 none) else (r FR.2).map fun c ↦ .ex FR.1 FR.2 (some c)
    else none

lemma exStep_spec (r : NE → Option SX) (hr : ∀ e c, r e = some c → SOK e) :
    ∀ f c, exStep r f = some c → SOK f := by
  intro f c h
  obtain ⟨FR, hFR⟩ := findSome_some h
  split_ifs at hFR with h1 h2
  · rw [h2] at h1
    exact sok_exR h1 sok_zero
  · obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hFR
    exact sok_exR h1 (hr _ c₁ h₁)

/-- **The search**, with a depth; `top`: the leaves are not tried (other routes did). -/
def findSX : ℕ → Bool → NE → Option SX
  | 0, _, _ => none
  | n + 1, top, f =>
    match (if !top && baseUOK D f then some SX.baseU else none) with
    | some c => some c
    | none =>
    match (if top then none else
        (trigArg f).bind fun b ↦ if baseTOK DT b f then some (SX.baseT b) else none) with
    | some c => some c
    | none =>
    match exStep (findSX n false) f with
    | some c => some c
    | none =>
    match splitSX (findSX n false) f with
    | some c => some c
    | none =>
    match (cands f).findSome? fun g ↦ (hCands f g).findSome? fun H ↦
        if numSub f g H && subOKA f g H then (findSX n false H).map (SX.sub g H) else none with
    | some c => some c
    | none => (if top then distrib f else []).findSome? fun f' ↦
        if !numBad f f' && eqOKA f f' then (findSX n false f').map (SX.eq f') else none

include hD hDT in
/-- **Every certificate found is correct.** -/
theorem findSX_spec : ∀ (n : ℕ) (top : Bool) (f : NE) (c : SX), findSX D DT n top f = some c →
    SOK f
  | 0, _, _, _, h => by simp [findSX] at h
  | n + 1, top, f, c, h => by
    unfold findSX at h
    split at h
    · next c' h1 =>
      split_ifs at h1 with h2
      simp only [Bool.and_eq_true] at h2
      exact sok_baseU D hD h2.2
    · split at h
      · next c' h1 =>
        split_ifs at h1
        obtain ⟨b, -, h3⟩ := Option.bind_eq_some_iff.mp h1
        split_ifs at h3 with h4
        exact sok_baseT DT hDT h4
      · split at h
        · next c' h1 =>
          exact exStep_spec _ (fun e c₁ h₁ ↦ findSX_spec n false e c₁ h₁) f c' h1
        · split at h
          · next c' h1 =>
            exact splitSX_spec _ (fun e c₁ h₁ ↦ findSX_spec n false e c₁ h₁) f c' h1
          · split at h
            · next c' h1 =>
              obtain ⟨g, hg⟩ := findSome_some h1
              obtain ⟨H, hH⟩ := findSome_some hg
              split_ifs at hH with hs
              simp only [Bool.and_eq_true] at hs
              obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hH
              exact sok_subA hs.2 (findSX_spec n false H c₁ h₁)
            · obtain ⟨f', hf'⟩ := findSome_some h
              split_ifs at hf' with hs
              simp only [Bool.and_eq_true] at hs
              obtain ⟨c₁, h₁, -⟩ := Option.map_eq_some_iff.mp hf'
              exact sok_eqA hs.2 (findSX_spec n false f' c₁ h₁)

end NE

/-- **The certificate**: substitutions and exact derivatives, searched by `findSX` (depth `n`)
with the leaves decided by `nestD`, on `f` with the inverses split (`push`). Depth `1`: the exact
derivatives alone (`f = q F′`), cheap. -/
def nestXCertN (n : ℕ) (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option NE.SX :=
  NE.findSX (nestD search cert) nestDT n true (NE.push f)

/-- The certificate with depth `5`. -/
def nestXCert (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option NE.SX :=
  nestXCertN 5 search cert f

/-- **The decision**: *elementary* when a certificate is found. -/
def nestXDecideN (n : ℕ) (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option Bool :=
  (nestXCertN n search cert f).map fun _ ↦ true

/-- The decision with depth `5`. -/
def nestXDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option Bool :=
  nestXDecideN 5 search cert f

/-- **`nestXDecideN` is correct** (any depth): its answer is the decision for the value of `f` in
every differential field (constants `Kc`) with `x′ = 1` and values of the nodes realizing them
(`NE.Real`). -/
theorem nestXDecideN_spec (n : ℕ) (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) (ans : Bool)
    (h : nestXDecideN n search cert f = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : NE.Real x ν f.nodes) :
    ans = true ↔ HasElementaryIntegral (NE.val x ν f) := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fun _ ↦ NE.sok_push (NE.findSX_spec _ _ (nestD_ok search cert) nestDT_ok n true _ c hc)
    Kc E hC hconst x ν hx hR, fun _ ↦ rfl⟩

/-- **`nestXDecide` is correct.** -/
theorem nestXDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) (ans : Bool)
    (h : nestXDecide search cert f = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ν : NE → E) (hx : x′ = 1) (hR : NE.Real x ν f.nodes) :
    ans = true ↔ HasElementaryIntegral (NE.val x ν f) :=
  nestXDecideN_spec 5 search cert f ans h hC hconst x ν hx hR

end Uni
