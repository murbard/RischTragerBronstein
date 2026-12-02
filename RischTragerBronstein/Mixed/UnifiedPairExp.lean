import RischTragerBronstein.Mixed.UnifiedPairV
import RischTragerBronstein.Mixed.UnifiedPairPoly
import RischTragerBronstein.Mixed.UnifiedExpSumBase2
import RischTragerBronstein.Mixed.ExpSumRdeEdge
import RischTragerBronstein.Mixed.UnifiedPairLau

/-!
# Sums of exponentials over `ℚ(i)(x)(eˣ)`: two terms of one character

`xbDecideC` gives no answer when a class of terms of one character has two members that are not
elementary (`x cos(eˣ) cos x + cos(eˣ + 1) cos x`, `x cos(eˣ) cos x + x cos(eˣ + 1) cos x`). The
class is `(a_s + K a_t) m_s`, `K = m_t/m_s` a constant that the equations of the nodes do not
determine.

* `Uni.uncB` (the parametric rule over the base): the character `χ = ∑ χₖ vᵏ` has degree
  `d ≥ 1` in `v`, `χ₀` is not an integer multiple of `a₁′` (`notIntMul`), the coefficients
  `a_s`, `a_t` are polynomials in `v` over `ℚ(i)(x)` whose monomials lie in a window of width
  `< d` (`winOK`), and they are not proportional over the constants (`nonProp`). Then
  `y′ + χ y = a_s + K a_t` has no solution `y ∈ C(x)(v)` for any constant `K`
  (`Differential.XB.rde_window_expBase`: the right-hand side would vanish), and the answer
  *not elementary* needs no hypothesis;
* `Uni.candB`: the constant `c = a_s/a_t` at a rational point, proposed for the rule
  "`(a_s − c a_t) m_s` elementary" when the exponents differ by a nonzero constant; `Uni.candB2`:
  the same, then the constant of the edge identity (`candEd`);
* **`Uni.xbPair`** (`xbPair_spec`, `xbPair_ok : UOKN (xbPair k)`), **`Uni.xbDecideU`**
  (`xbDecideU_ok : UOK xbDecideU`), `Uni.tDecideXBU` (`tDecideXBU_spec`, `tDecideXBU_tok`),
  **`Uni.tDecideXBK`** (`tDecideXBK_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `u + r w ≠ 0` for every integer `r`: a coefficient decides. -/
def notIntMul (u w : CPoly (NFC.NF f)) : Bool :=
  (List.range (max u.length w.length)).any fun j ↦
    if w.getD j 0 = 0 then !decide (u.getD j 0 = 0)
    else (HasNatTest.natTest (-(u.getD j 0 / w.getD j 0))).isNone &&
      (HasNatTest.natTest (u.getD j 0 / w.getD j 0)).isNone

/-- Two degrees with a nonzero coefficient in `l` or in `m` are less than `d` apart. -/
def winOK (d : ℕ) (l m : List (CPoly (NFC.NF f))) : Bool :=
  (List.range (max l.length m.length)).all fun k ↦
    (List.range (max l.length m.length)).all fun k' ↦
      (isZero (l.getD k []) && isZero (m.getD k [])) ||
        (isZero (l.getD k' []) && isZero (m.getD k' [])) || decide (k' < k + d)

/-- The pairs of coefficients of `dm · l` and `dl · m`, position by position. -/
def posV (l : List (CPoly (NFC.NF f))) (dl : CPoly (NFC.NF f)) (m : List (CPoly (NFC.NF f)))
    (dm : CPoly (NFC.NF f)) : List (NFC.NF f × NFC.NF f) :=
  (List.range (max l.length m.length)).flatMap fun k ↦
    (List.range (max (CPoly.mul dm (l.getD k [])).length
      (CPoly.mul dl (m.getD k [])).length)).map fun i ↦
        ((CPoly.mul dm (l.getD k [])).getD i 0, (CPoly.mul dl (m.getD k [])).getD i 0)

/-- `l/dl` and `m/dm` are not proportional over the constants: a nonzero minor. -/
def nonProp (l : List (CPoly (NFC.NF f))) (dl : CPoly (NFC.NF f))
    (m : List (CPoly (NFC.NF f))) (dm : CPoly (NFC.NF f)) : Bool :=
  (posV f l dl m dm).any fun a ↦ (posV f l dl m dm).any fun b ↦
    !decide (a.1 * b.2 - b.1 * a.2 = 0)

/-- The integers proposed for `u + m w = 0`. -/
def intCands (u w : CPoly (NFC.NF f)) : List ℤ :=
  (List.range w.length).flatMap fun j ↦
    if w.getD j 0 = 0 then []
    else ((HasNatTest.natTest (-(u.getD j 0 / w.getD j 0))).toList.map fun n : ℕ ↦ (n : ℤ)) ++
      ((HasNatTest.natTest (u.getD j 0 / w.getD j 0)).toList.map fun n : ℕ ↦ -(n : ℤ))

/-- `u + r w ≠ 0` for the integers `r ≤ b`: never an integer multiple, or `u = −m w` with
`m > b` and `w ≠ 0`. -/
def intOK (u w : CPoly (NFC.NF f)) (b : ℤ) : Bool :=
  notIntMul f u w || (intCands f u w).any fun m ↦
    isZero (CPoly.add u (CPoly.smul ((m : ℤ) : NFC.NF f) w)) && decide (b < m) && !isZero w

/-- The lowest degree in `v` with a nonzero numerator in `l` or in `m` (a proposal). -/
def loV (l m : List (CPoly (NFC.NF f))) : ℕ :=
  ((List.range (max l.length m.length)).find? fun k ↦
    !(isZero (l.getD k []) && isZero (m.getD k []))).getD 0

/-- The numerator of `z′ + (S₀ + lo p′) z − n_lo/den` for `z = n_top/(den · S_d)`, over
`(den · S_d)²`. -/
def edgeA (S0 Sd p' : CPoly (NFC.NF f)) (lo : ℕ) (ntop nlo den : CPoly (NFC.NF f)) :
    CPoly (NFC.NF f) :=
  CPoly.sub (CPoly.add (CPoly.sub (CPoly.mul (CPoly.deriv ntop) (CPoly.mul den Sd))
      (CPoly.mul ntop (CPoly.deriv (CPoly.mul den Sd))))
    (CPoly.mul (CPoly.mul (CPoly.add S0 (CPoly.smul ((lo : ℕ) : NFC.NF f) p')) ntop)
      (CPoly.mul den Sd)))
    (CPoly.mul (CPoly.mul nlo Sd) (CPoly.mul den Sd))

/-- No constant `K` has `U + K W = 0`: a coefficient of `U` where `W` vanishes, or a nonzero
minor. -/
def noK (U W : CPoly (NFC.NF f)) : Bool :=
  (List.range (max U.length W.length)).any fun i ↦
    (!decide (U.getD i 0 = 0) && decide (W.getD i 0 = 0)) ||
      (List.range (max U.length W.length)).any fun j ↦
        !decide (U.getD i 0 * W.getD j 0 - U.getD j 0 * W.getD i 0 = 0)

/-- **The edge of the window**: the character `χ = ∑_{k ≤ d} S_k vᵏ`, `d ≥ 1`, the numerators
of `a_s`, `a_t` in the degrees `lo ≤ k ≤ hi ≤ lo + d`, `S₀ + r p′ ≠ 0` for the integers
`r ≤ hi − d`: a solution of `y′ + χ y = a_s + K a_t` is `z v^lo` with `S_d z` the coefficient
of `v^{lo + d}` and `z′ + (S₀ + lo p′) z` the coefficient of `v^lo`, an identity
`U + K W = 0` between polynomials over `ℚ(i)` that no constant `K` satisfies. -/
def edgeB (p' : CPoly (NFC.NF f)) (S : List (CPoly (NFC.NF f)))
    (us wt : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)) (d lo hi : ℕ) : Bool :=
  decide (0 < d) && decide (hi ≤ lo + d) &&
    (List.range lo).all (fun k ↦ isZero (us.1.getD k []) && isZero (wt.1.getD k [])) &&
    intOK f (S.getD 0 []) p' ((hi : ℤ) - (d : ℤ)) &&
    noK f
      (CPoly.mul (edgeA f (S.getD 0 []) (S.getD d []) p' lo (us.1.getD (lo + d) [])
          (us.1.getD lo []) us.2)
        (CPoly.mul (CPoly.mul wt.2 (S.getD d [])) (CPoly.mul wt.2 (S.getD d []))))
      (CPoly.mul (edgeA f (S.getD 0 []) (S.getD d []) p' lo (wt.1.getD (lo + d) [])
          (wt.1.getD lo []) wt.2)
        (CPoly.mul (CPoly.mul us.2 (S.getD d [])) (CPoly.mul us.2 (S.getD d []))))

/-- **The Laurent recursion** (`lauCons`, `UnifiedPairLau.lean`): `d ≥ 1`, `S_d ≠ 0`,
`S₀ + r p′ ≠ 0` for the negative integers `r`, at most three coefficients of the solution, and a
condition `U + K W = 0` of the low degrees that no constant `K` satisfies. -/
def lauOK (p' : CPoly (NFC.NF f)) (S : List (CPoly (NFC.NF f)))
    (us wt : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)) : Bool :=
  decide (0 < S.length - 1) && !isZero (S.getD (S.length - 1) []) &&
    intOK f (S.getD 0 []) p' (-1) && decide (max us.1.length wt.1.length ≤ S.length + 2) &&
    (lauCons p' S us wt).any fun UW ↦ noK f UW.1 UW.2

/-- **No constant `K` and no `y ∈ C(x)(v)`** with `y′ + χ y = a_s + K a_t`: the Laurent
recursion, the window rule, or the edge of the window. -/
def uncB (base : UE) (p' : CPoly (NFC.NF f)) (ns : List UE) (s t : XT) : Bool :=
  match rdV f base s.2, rdV f base t.2, qcV f base ns s.1 with
  | some us, some wt, some Q =>
    !isZero ((dVx p' 0 Q).getD ((dVx p' 0 Q).length - 1) []) &&
      (lauOK f p' (dVx p' 0 Q) us wt ||
      (notIntMul f ((dVx p' 0 Q).getD 0 []) p' &&
        winOK f ((dVx p' 0 Q).length - 1) us.1 wt.1 && nonProp f us.1 us.2 wt.1 wt.2 ||
      edgeB f p' (dVx p' 0 Q) us wt ((dVx p' 0 Q).length - 1) (loV f us.1 wt.1)
        (max us.1.length wt.1.length - 1)))
  | _, _, _ => false

lemma notIntMul_spec (u w : CPoly (NFC.NF f)) (h : notIntMul f u w = true) (r : ℤ) :
    toPoly u + C ((r : ℤ) : NFC.NF f) * toPoly w ≠ 0 := by
  intro h0
  unfold notIntMul at h
  obtain ⟨j, -, hj⟩ := List.any_eq_true.mp h
  have hc := congrArg (fun P : (NFC.NF f)[X] ↦ P.coeff j) h0
  simp only [coeff_add, coeff_C_mul, coeff_toPoly, coeff_zero] at hc
  split_ifs at hj with hw
  · rw [hw, mul_zero, add_zero] at hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hj
    exact hj hc
  · rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at hj
    have hq : u.getD j 0 / w.getD j 0 = -((r : ℤ) : NFC.NF f) := by
      rw [div_eq_iff hw]
      linear_combination hc
    rcases le_or_gt 0 r with hr | hr
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
      have h1 := (HasNatTest.natTest_spec (-(u.getD j 0 / w.getD j 0)) n).mpr (by
        rw [hq]
        push_cast
        ring)
      rw [hj.1] at h1
      cases h1
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, r = -(n : ℤ) := ⟨(-r).toNat, by omega⟩
      have h1 := (HasNatTest.natTest_spec (u.getD j 0 / w.getD j 0) n).mpr (by
        rw [hq, hn]
        push_cast
        ring)
      rw [hj.2] at h1
      cases h1

lemma winOK_spec (d : ℕ) (l m : List (CPoly (NFC.NF f))) (h : winOK f d l m = true) (k k' : ℕ)
    (hk : ¬(isZero (l.getD k []) = true ∧ isZero (m.getD k []) = true))
    (hk' : ¬(isZero (l.getD k' []) = true ∧ isZero (m.getD k' []) = true)) : k' < k + d := by
  have hr : ∀ j : ℕ, ¬(isZero (l.getD j []) = true ∧ isZero (m.getD j []) = true) →
      j < max l.length m.length := by
    intro j hj
    by_contra hlt
    apply hj
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩
  unfold winOK at h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.mpr (hr k hk))) k'
    (List.mem_range.mpr (hr k' hk'))
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd h1 hk
  · exact absurd h1 hk'
  · exact h1

lemma nonProp_spec (l : List (CPoly (NFC.NF f))) (dl : CPoly (NFC.NF f))
    (m : List (CPoly (NFC.NF f))) (dm : CPoly (NFC.NF f)) (h : nonProp f l dl m dm = true) :
    ∃ k i k' i' : ℕ,
      (CPoly.mul dm (l.getD k [])).getD i 0 * (CPoly.mul dl (m.getD k' [])).getD i' 0 -
        (CPoly.mul dm (l.getD k' [])).getD i' 0 * (CPoly.mul dl (m.getD k [])).getD i 0 ≠ 0 := by
  unfold nonProp at h
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
  unfold posV at ha hb
  obtain ⟨k, -, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k', -, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨i', -, rfl⟩ := List.mem_map.mp hb
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨k, i, k', i', h⟩

lemma intOK_spec (u w : CPoly (NFC.NF f)) (b : ℤ) (h : intOK f u w b = true) (r : ℤ)
    (hr : r ≤ b) : toPoly u + C ((r : ℤ) : NFC.NF f) * toPoly w ≠ 0 := by
  unfold intOK at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact notIntMul_spec f u w h r
  · obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm
    obtain ⟨⟨hz, hbm⟩, hw⟩ := hm
    have h1 := (CPoly.isZero_iff _).mp hz
    rw [toPoly_add, toPoly_smul] at h1
    have hw0 : toPoly w ≠ 0 := fun h0 ↦ by
      rw [(CPoly.isZero_iff _).mpr h0] at hw
      cases hw
    intro h0
    have h2 : C (((r - m : ℤ) : ℤ) : NFC.NF f) * toPoly w = 0 := by
      push_cast
      rw [C_sub]
      linear_combination h0 - h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have h4 : ((r - m : ℤ) : NFC.NF f) = 0 := C_eq_zero.mp h3
      have h5 : r - m = 0 := by exact_mod_cast h4
      omega
    · exact hw0 h3

lemma noK_spec {E : Type*} [Field E] (U W : CPoly (NFC.NF f)) (h : noK f U W = true)
    (ι : NFC.NF f →+* E) (K : E)
    (hc : ∀ i : ℕ, ι (U.getD i 0) + K * ι (W.getD i 0) = 0) : False := by
  unfold noK at h
  obtain ⟨i, -, h⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    have h1 := hc i
    rw [h.2, map_zero, mul_zero, add_zero] at h1
    exact h.1 (ι.injective (by rw [h1, map_zero]))
  · obtain ⟨j, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    apply h
    apply ι.injective
    rw [map_sub, map_mul, map_mul, map_zero]
    linear_combination (ι (W.getD j 0)) * hc i - (ι (W.getD i 0)) * hc j

lemma edgeA_val {E : Type*} [Field E] [Differential E] (ι : NFC.NF f →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (S0 Sd p' : CPoly (NFC.NF f)) (lo : ℕ)
    (ntop nlo den : CPoly (NFC.NF f)) :
    eval₂ ι x (toPoly (edgeA f S0 Sd p' lo ntop nlo den)) =
      (eval₂ ι x (toPoly ntop))′ * eval₂ ι x (toPoly (CPoly.mul den Sd)) -
        eval₂ ι x (toPoly ntop) * (eval₂ ι x (toPoly (CPoly.mul den Sd)))′ +
        (eval₂ ι x (toPoly S0) + (lo : E) * eval₂ ι x (toPoly p')) * eval₂ ι x (toPoly ntop) *
          eval₂ ι x (toPoly (CPoly.mul den Sd)) -
        eval₂ ι x (toPoly nlo) * eval₂ ι x (toPoly Sd) *
          eval₂ ι x (toPoly (CPoly.mul den Sd)) := by
  rw [deriv_eval₂_const ι hι x hx, deriv_eval₂_const ι hι x hx]
  unfold edgeA
  simp only [toPoly_sub, toPoly_add, toPoly_mul, toPoly_smul, toPoly_deriv, eval₂_sub,
    eval₂_add, eval₂_mul, eval₂_C, map_natCast, eval₂_natCast]

/-- `∑ cⱼ aⱼ` at the point of `evQi`. -/
def etaB (base : UE) : List UE → List ℤ → Option (ℚ × ℚ)
  | N :: ns, k :: c => (expArg N).bind fun a ↦ (evQi base a).bind fun u ↦
      (etaB base ns c).map fun w ↦ ((k : ℚ) * u.1 + w.1, (k : ℚ) * u.2 + w.2)
  | _, _ => some (0, 0)

/-- The constant `a_s/a_t` at a rational point, when the exponents of the two monomials differ
by a nonzero constant. -/
def candB (k : Bool) (base : UE) (ns : List UE) (s t : XT) : List (ℚ × ℚ) :=
  if k && (match etaB base ns (List.zipWith (· - ·) t.1 s.1) with
      | some pq => !decide (pq = (0, 0))
      | none => false) then candE base s t
  else []

/-- The constant of the edge identity (`edgeB`): `c = U_j/W_j` at the first coefficient `j` with
`W_j ≠ 0`, so that `U − c W` vanishes there — the constant `K = −c` for which the solution
`z v^lo` of `y′ + χ y = a_s + K a_t` would exist (`x eˣ cos(eˣ) + cos(eˣ + 1)`: `K = −i`). A
proposal only: the decision of the term `(a_s − c a_t) m_s` checks it. -/
def candEd (p' : CPoly (NFC.NF f)) (base : UE) (ns : List UE) (s t : XT) : List (ℚ × ℚ) :=
  match rdV f base s.2, rdV f base t.2, qcV f base ns s.1 with
  | some us, some wt, some Q =>
    if 0 < (dVx p' 0 Q).length - 1 then
      let S := dVx p' 0 Q
      let d := S.length - 1
      let lo := loV f us.1 wt.1
      let U := CPoly.mul (edgeA f (S.getD 0 []) (S.getD d []) p' lo (us.1.getD (lo + d) [])
          (us.1.getD lo []) us.2)
        (CPoly.mul (CPoly.mul wt.2 (S.getD d [])) (CPoly.mul wt.2 (S.getD d [])))
      let W := CPoly.mul (edgeA f (S.getD 0 []) (S.getD d []) p' lo (wt.1.getD (lo + d) [])
          (wt.1.getD lo []) wt.2)
        (CPoly.mul (CPoly.mul us.2 (S.getD d [])) (CPoly.mul us.2 (S.getD d [])))
      match (List.range W.length).find? (fun j ↦ !decide (W.getD j 0 = 0)) with
      | some j =>
        ([((U.getD j 0 / W.getD j 0).1.getD 0 0, (U.getD j 0 / W.getD j 0).1.getD 1 0)]).filter
          fun pq ↦ !decide (pq = (0, 0))
      | none => []
    else []
  | _, _, _ => []

/-- The constants of the conditions of the Laurent recursion (`lauCons`): `c = U_j/W_j` at the
first coefficient `j` with `W_j ≠ 0` (`x e²ˣ cos(eˣ) + cos(eˣ + 1)`: `K = 1`, `c = −1`). A
proposal only. -/
def candLau (p' : CPoly (NFC.NF f)) (base : UE) (ns : List UE) (s t : XT) : List (ℚ × ℚ) :=
  match rdV f base s.2, rdV f base t.2, qcV f base ns s.1 with
  | some us, some wt, some Q =>
    if 0 < (dVx p' 0 Q).length - 1 &&
        max us.1.length wt.1.length ≤ (dVx p' 0 Q).length + 2 then
      ((lauCons p' (dVx p' 0 Q) us wt).filterMap fun UW : CPoly (NFC.NF f) × CPoly (NFC.NF f) ↦
        match (List.range UW.2.length).find?
            (fun j ↦ !decide (UW.2.getD j (0 : NFC.NF f) = (0 : NFC.NF f))) with
        | some j =>
          let c : NFC.NF f := UW.1.getD j (0 : NFC.NF f) / UW.2.getD j (0 : NFC.NF f)
          some ((c.1.getD 0 0 : ℚ), (c.1.getD 1 0 : ℚ))
        | none => none).filter fun pq ↦ !decide (pq = (0, 0))
    else []
  | _, _, _ => []

/-- `candB`, then the constants of the edge identity (`candEd`) and of the Laurent recursion
(`candLau`), under the same gate. -/
def candB2 (k : Bool) (p' : CPoly (NFC.NF f)) (base : UE) (ns : List UE) (s t : XT) :
    List (ℚ × ℚ) :=
  if k && (match etaB base ns (List.zipWith (· - ·) t.1 s.1) with
      | some pq => !decide (pq = (0, 0))
      | none => false) then
    candE base s t ++ candEd f p' base ns s t ++ candLau f p' base ns s t
  else []

end Dec

/-- **A class of terms of one character over `ℚ(i)(x)(v)`, the base `v = exp(a1)` given**, for
a finder `F`. -/
def xbPairForG (F : Finder) (k : Bool) (a1 e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (gateN (.exp a1)) && kfreeP .x a1 then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              F
                (fun c ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) == some false)
                (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
                  (ctree tAs (List.zipWith (· - ·) c c')) == some true)
                (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
                  (ctree tAs (List.zipWith (· - ·) c c')) == some false)
                (decTB2 fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs (xbNs a1 e))
                (candB2 fIae k (CPoly.deriv p) (.exp a1) (xbNs a1 e))
                (uncB fIae (.exp a1) (CPoly.deriv p) (xbNs a1 e)) (xbNs a1 e) (grpX l)
    else none
  else none

/-- **A class of terms of one character over `ℚ(i)(x)(v)`**, for a finder `F`. -/
def xbPairG (F : Finder) (k : Bool) (e : UE) : Option (Option UE) :=
  match baseNodes e with
  | [.exp a1] => xbPairForG F k a1 e
  | _ => none

/-- **Two terms of one character over `ℚ(i)(x)(v)`.** -/
def xbPair (k : Bool) (e : UE) : Option (Option UE) := xbPairG pairFind k e

/-- The answers of `xbPair` that need no hypothesis. -/
def xbDecideU (e : UE) : Option Bool :=
  match xbPair false e with
  | some none => some false
  | _ => none

/-- `runTrigN` with `xbDecideU`, under the gate of `tDecideXB`. -/
def tDecideXBU (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xbDecideU bs e else none

/-- `runTrigNK` with `xbPair`, under the gate of `tDecideXB`. -/
def tDecideXBK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK (xbPair true) bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the number field `ℚ(i)` as a field of constants, the base, then the terms one by one
/-- **`xbPairForG` is correct** for a correct finder: not elementary, when the expression it
returns does not vanish. -/
theorem xbPairForG_spec (F : Finder) (hF : FindOK F) (k : Bool) (a1 e : UE) (r : Option UE)
    (h : xbPairForG F k a1 e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbPairForG at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨hnodes0, hκm⟩, hbm⟩, hgate0⟩, hkf⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : UE.exp a1 ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp
  obtain ⟨tAs, htAs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hlx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = xbNs a1 e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hgate0 htAs hlx h
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = UE.exp a1 ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hgate : ∀ N ∈ ns, gateN (.exp a1) N = true := List.all_eq_true.mp hgate0
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, xbNs] at hN
    have h1 := (List.mem_filter.mp hN).1
    rw [expNodes, List.mem_dedup] at h1
    exact (List.mem_filter.mp h1).1
  -- `i`
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]
    push_cast at hκn
    linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  -- the base
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ (.exp a1) := ⟨_, rfl⟩
  obtain ⟨hτ₁, hv0'⟩ := hR.2.1 a1 hbm
  have hv0 : v ≠ 0 := by rw [hvdef]; exact hv0'
  have hav := polyK_val x ρ fIae UT.kap ι hιg a1 p hp
  obtain ⟨lv, hlvdef⟩ : ∃ lv : E, lv = eval₂ ι x (derivative (toPoly p)) := ⟨_, rfl⟩
  have hlv' : (UE.val x ρ a1)′ = lv := by
    rw [hlvdef, hav, deriv_eval₂_const ι hιc x hx]
  have hv : v′ = lv * v := by rw [hvdef, hτ₁, hlv']
  have hvι : v′ = eval₂ ι x (derivative (toPoly p)) * v := by rw [hv, hlvdef]
  have hl : lv ∈ Differential.XP.PX x := by
    rw [hlvdef]
    exact eval₂_mem_PX ι hιc x _
  have hl0 : lv ≠ 0 := by
    rw [hlvdef]
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    rw [(CPoly.isZero_iff _).mpr h1] at hdp
    exact hdp rfl
  have hlp : ∃ q ∈ Differential.XP.PX x, q′ = lv :=
    ⟨UE.val x ρ a1, by rw [hav]; exact eval₂_mem_PX ι hιc x _, hlv'⟩
  have inj₁ : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have inj₂ := exp_inj₂ ι hιc x hx inj₁ v lv hv0 hv hl hl0
  have hinjQ := ev2_inj x hx v lv hv0 hv hl hl0
  -- rational polynomials in `x` and `v`
  have hlvS : lv ∈ SQ ({x, v} : Set E) := by
    have h1 : UE.val x ρ a1 ∈ SQ ({x} : Set E) :=
      kfreeP_mem x ρ .x ({x} : Set E) rfl (fun a ha ↦ by cases ha) a1 hkf
    have h2 := SQ_deriv ({x} : Set E) (fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht, hx]
      exact one_mem _) h1
    rw [hlv'] at h2
    exact SQ_mono (by intro t ht; exact Or.inl ht) h2
  have hSd : ∀ z ∈ SQ ({x, v} : Set E), z′ ∈ SQ ({x, v} : Set E) := fun z hz ↦
    SQ_deriv _ (fun t ht ↦ by
      rcases ht with rfl | ht
      · rw [hx]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp ht, hv]
        exact mul_mem hlvS (Subring.subset_closure (Or.inl (Or.inr rfl)))) hz
  have hS_PXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.PXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ Differential.XB.PXV x v := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert _ _))
      · exact Subring.subset_closure (Set.mem_insert _ _)
      · exact Differential.XB.PX_le_PXV _ _ (Subring.subset_closure
          (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
    exact fun z hz ↦ hle hz
  have hS_RXV : ∀ z ∈ SQ ({x, v} : Set E), z ∈ Differential.XB.RXV x v := by
    have hle : SQ ({x, v} : Set E) ≤ (Differential.XB.RXV x v).toSubring := by
      rw [SQ, Subring.closure_le]
      rintro w ((rfl | rfl) | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact SubfieldClass.ratCast_mem (Differential.XB.RXV x v) q
    exact fun z hz ↦ hle hz
  have hκP : ρ UT.kap ∈ Differential.XB.PXV x v :=
    Differential.XB.PX_le_PXV _ _ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ'))
  have hκR : ρ UT.kap ∈ Differential.XB.RXV x v :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ'))
  -- the generators
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → E, g = Tower.envA ι x v (fun _ ↦ NFC.mk fIae [0, 1]) := ⟨_, rfl⟩
  have hgv : ∀ (a : UE) (t : ME), toMEkp UT.kap (.exp a1) (.exp a1) a = some t →
      t.ev g = UE.val x ρ a := fun a t ht ↦ by
    rw [hgdef, hvdef]
    exact toMEkp_val x ρ UT.kap (.exp a1) (.exp a1) _ rfl rfl rfl hιg a t ht
  have hatm := argTrees_mem (.exp a1) ns tAs htAs
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ tq : ME, (ρ N)′ = (tq.ev g)′ * ρ N := fun N hN ↦ by
    obtain ⟨a, t, rfl, ht⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, t, by rw [hgv a t ht, h1]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by
    rw [hgsdef, gsOf, List.map_map]
    rfl
  have hgslen : gs.length = ns.length := by rw [hgsdef, gsOf, List.length_map]
  have hgsB : ∀ g' ∈ gs, (g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 ∧ g'.2 ∈ Differential.XB.PXV x v ∧
      ∃ q ∈ Differential.XB.RXV x v, q′ = g'.2) ∧
      ∃ s ∈ SQ ({x, v} : Set E), g'.2 = ρ UT.kap * s := by
    intro g' hg'
    rw [hgsdef] at hg'
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg'
    have hgN := hgate N hN
    obtain ⟨a, t, rfl, -⟩ := hatm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    match a, hgN with
    | .mul k r, hgN =>
      simp only [gateN, Bool.and_eq_true, decide_eq_true_eq] at hgN
      obtain ⟨rfl, hr⟩ := hgN
      have hrS : UE.val x ρ r ∈ SQ ({x, v} : Set E) :=
        kfreeP_mem x ρ (.exp a1) _ (Or.inl rfl) (fun a' ha' ↦ by
          rw [ha', ← hvdef]
          exact Subring.subset_closure (Or.inl (Or.inr rfl))) r hr
      have hval : UE.val x ρ (.mul UT.kap r) = ρ UT.kap * UE.val x ρ r := rfl
      have hd : (UE.val x ρ (.mul UT.kap r))′ = ρ UT.kap * (UE.val x ρ r)′ := by
        rw [hval, Derivation.leibniz, hκ']
        simp
      refine ⟨⟨h2, h1, ?_, UE.val x ρ (.mul UT.kap r), ?_, rfl⟩, (UE.val x ρ r)′, hSd _ hrS, ?_⟩
      · change (UE.val x ρ (.mul UT.kap r))′ ∈ _
        rw [hd]
        exact mul_mem hκP (hS_PXV _ (hSd _ hrS))
      · rw [hval]
        exact mul_mem hκR (hS_RXV _ hrS)
      · exact hd
  have hgs2 : ∀ g' ∈ gs, g'.1 ≠ 0 ∧ g'.1′ = g'.2 * g'.1 := fun g' hg' ↦
    ⟨(hgsB g' hg').1.1, (hgsB g' hg').1.2.1⟩
  have hspan : ∀ (c : List ℤ) (n : ℤ), Differential.lin gs c = n * lv → n = 0 := by
    intro c n hcn
    obtain ⟨s, hs, hlin⟩ := lin_kappa (SQ ({x, v} : Set E)) (ρ UT.kap) gs
      (fun g' hg' ↦ (hgsB g' hg').2) c
    rw [hlin] at hcn
    exact kappa_span x v (ρ UT.kap) hκ2 hinjQ s lv hs hlvS hl0 n hcn
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]
        exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]
        exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ tq : ME, u′ = (tq.ev g)′ * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact hnode N hN
  -- the Laurent polynomial
  obtain ⟨x1, x2⟩ := xparB_spec x ρ (.exp a1) ns hns0 e l hlx
  obtain ⟨g1, g2, g3⟩ := grpXB_spec x ρ (.exp a1) ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by
      rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  -- the characters
  have hcd : ∀ c : List ℤ, ((ctree tAs c).ev g)′ = Differential.lin gs c := fun c ↦ by
    rw [hgsdef]
    exact ctree_deriv x ρ (.exp a1) g hgv ns tAs htAs c
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]
    exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      ((ctree tAs c).ev g)′ * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hcd]
  have hch : ∀ (c : List ℤ) (bz : Bool), Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) = some bz →
      (bz = true ↔ Differential.lin gs c = 0) := fun c bz hbz ↦ by
    rw [← hcd c, hgdef]
    exact Tower.chZero_spec (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) _ bz hbz ι x v
      (Differential.mono gs c) hιc hx inj₁ inj₂ hvι (by rw [← hgdef]; exact hmd c) (hm0 c)
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEb (.exp a1) c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c := fun c t t₂ ht ↦ by
    rw [hvdef]
    exact toMEb_val x ρ (.exp a1) _ rfl rfl hιg c t ht
  -- a tree over `x`, `v` and a monomial of the exponentials
  have hlinq := qcombO_lin fIae x ρ ι hιg hιc hx ns
  have hGA : ∀ (c : List ℤ) (t : ME) (b' : Bool), termDecA fIae p tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecA at hb'
    obtain ⟨a, ha, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expArgExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) a ha hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [← hgdef]; exact hmd c) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGE : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecE fIae p (polysO fIae ns) c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecE at hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι hv0
      (by rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlinq c q hq]) (hm0 c) (ns.map ρ)
      (by rw [← hgdef]; exact hts) (genT _) t
  have hGG : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      termDecG fIae p (polysO fIae ns) tAs c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold termDecG at hb'
    rcases h1 : termDecA fIae p tAs c t with _ | b1
    · rw [h1] at hb'
      exact hGE c t b' hb'
    · rw [h1] at hb'
      obtain rfl := Option.some.inj hb'
      exact hGA c t _ h1
  -- a term free of the base
  have hFx : ∀ F : IntermediateField Kc E, x ∈ F → ∀ P : (NFC.NF fIae)[X], eval₂ ι x P ∈ F :=
    fun F hxF P ↦ by
      rw [eval₂_eq_sum_range]
      refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem hxF i)
      obtain ⟨k, hk⟩ := hconst _ (hιc (P.coeff i))
      rw [← hk]
      exact F.algebraMap_mem k
  have hFg : ∀ F : IntermediateField Kc E, x ∈ F → v ∈ F → ∀ tq : ME, tq.ev g ∈ F :=
    fun F hxF hvF tq ↦ Tower.ev_mem_subfield F.toSubfield g (fun i ↦ by
      rw [hgdef]
      match i with
      | 0 => exact hxF
      | 1 => exact hvF
      | 2 => exact hvF
      | n + 3 =>
        obtain ⟨k, hk⟩ := hconst _ (hιc (NFC.mk fIae [0, 1]))
        change ι (NFC.mk fIae [0, 1]) ∈ F
        rw [← hk]
        exact F.algebraMap_mem k) tq
  have hchain : ∀ (t : E) (ns' : List UE), (∀ N ∈ ns', N ∈ ns) →
      Tower.ExpChain Kc x t (ns'.map ρ ++ [v]) := by
    intro t ns'
    induction ns' with
    | nil =>
      intro _
      refine ⟨trivial, hv0, UE.val x ρ a1, ?_, by rw [hlv']; exact hv⟩
      rw [hav]
      exact hFx _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl))) _
    | cons N ns' ih =>
      intro hsub
      obtain ⟨hN0, tq, htq⟩ := hnode N (hsub N (List.mem_cons_self ..))
      refine ⟨ih fun N' hN' ↦ hsub N' (List.mem_cons_of_mem _ hN'), hN0, tq.ev g, ?_, htq⟩
      exact hFg _ (subset_adjoin Kc _ (Or.inl (Or.inl rfl)))
        (subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))) tq
  have genX : ∀ t : E, ∀ z : E,
      z ∈ adjoin Kc (({x, t} : Set E) ∪ {u | u ∈ ns.map ρ ++ [v]}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]
        exact subset_adjoin Kc _ (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hs')))
  have hX : ∀ (s : XT) (b' : Bool), termDecX fIae (polysO fIae ns) s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold termDecX at hb'
    obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    split_ifs at hb' with hda
    obtain rfl := Option.some.inj hb'
    have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
      q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
      (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hgsdef, hlinq s.1 q hq]) (hm0 s.1)
      (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
      (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
    have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
        fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
      rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
      rfl
    rw [hv'] at key
    exact key
  -- a coefficient alone
  have hZ : ∀ (c : UE) (bz : Bool), zDecB fIae (.exp a1) p (polysO fIae ns) tAs c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecB at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGG u t bz hu
    rw [hvc c t _ ht] at key
    exact key
  -- one term
  have hT : ∀ (s : XT) (b' : Bool),
      decTB fIae (.exp a1) p (polysO fIae ns) tAs s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB at hb'
    obtain ⟨z, hz, hb'⟩ := Option.bind_eq_some_iff.mp hb'
    have hzc := hch s.1 z hz
    split_ifs at hb' with hzt
    · -- the monomial is a constant
      have hK' : (Differential.mono gs s.1)′ = 0 := by
        rw [Differential.XP.mono_deriv' gs s.1 hgs2, hzc.mp hzt, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecB at hb'
      have hB1 : ∀ b₁ : Bool, ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) = some b₁ →
          (HasElementaryIntegral (tvx x ρ ns s) ↔ b₁ = true) := by
        intro b₁ hb₁
        obtain ⟨t, ht, hb₁⟩ := Option.bind_eq_some_iff.mp hb₁
        have key := hGG s.1 (ME.mul t (ME.atom 2)) b₁ hb₁
        have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
            (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
          rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
          rfl
        rw [hv'] at key
        exact key
      rcases h1 : ((toMEb (.exp a1) s.2).bind fun t ↦
          termDecG fIae p (polysO fIae ns) tAs s.1 (ME.mul t (ME.atom 2))) with _ | b1
      · rw [h1] at hb'
        exact hX s b' hb'
      · rw [h1] at hb'
        obtain rfl := Option.some.inj hb'
        exact hB1 _ h1
  have hlinQ : ∀ (c : List ℤ) (Q : List (CPoly (NFC.NF fIae))) (q : CPoly (NFC.NF fIae)),
      qcV fIae (.exp a1) ns c = some Q → qOfV Q = some q →
      Differential.lin gs c = eval₂ ι x (derivative (toPoly q)) := fun c Q q hQ hq ↦ by
    rw [hgsdef, qcV_lin fIae x ρ (.exp a1) ι hιg ns c Q hQ, qOfV_val ι x _ Q q hq,
      deriv_eval₂_const ι hιc x hx]
  have hT2 : ∀ (s : XT) (b' : Bool),
      decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTB2 at hb'
    split at hb'
    · -- the coefficient vanishes
      rename_i bz hz
      obtain rfl := Option.some.inj hb'
      obtain ⟨hb1, hval0⟩ := zeroC_val fIae x ρ (.exp a1) ι hιg inj₁ s.2 bz hz
      rw [hb1, tvx, hval0, zero_mul]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hei_list_sum (fun a : E ↦ a) [] (fun a ha ↦ by cases ha)⟩
    · split at hb'
      · rename_i b1 h1
        obtain rfl := Option.some.inj hb'
        exact hT s _ h1
      · -- the exponent is free of the base after cancellation
        split at hb'
        · rename_i b3 h3
          cases hb'
          revert h3
          intro hb'
          unfold qDec at hb'
          obtain ⟨Q, hQ, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          obtain ⟨q, hq, hb'⟩ := Option.bind_eq_some_iff.mp hb'
          have hlq := hlinQ s.1 Q q hQ hq
          split at hb'
          · rename_i b2 h2
            obtain rfl := Option.some.inj hb'
            obtain ⟨t, ht, h2⟩ := Option.bind_eq_some_iff.mp h2
            unfold termDecEq at h2
            split_ifs at h2 with hcert
            obtain rfl := Option.some.inj h2
            have key := Tower.decide3_expExp_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
              (fun _ ↦ rfl) p q (fun _ ↦ NFC.mk fIae [0, 1]) hcert
              hC hconst ι x v (Differential.mono gs s.1) hιc hx hvι hv0
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1) (ns.map ρ)
              (by rw [← hgdef]; exact hts) (genT _) (ME.mul t (ME.atom 2))
            have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
                (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
              rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
          · unfold termDecXq at hb'
            obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
            split_ifs at hb' with hda
            obtain rfl := Option.some.inj hb'
            have key := Tower.decideExp_chain (R := NFC.NF fIae) (Kc := Kc) (E := E) (fun _ ↦ rfl)
              q hda hC hconst ι x (Differential.mono gs s.1) hιc hx
              (by rw [Differential.XP.mono_deriv' gs s.1 hgs2, hlq]) (hm0 s.1)
              (ns.map ρ ++ [v]) (hchain _ ns fun _ h ↦ h) (genX _)
              (fun _ ↦ NFC.mk fIae [0, 1]) (ME.mul t (ME.atom 1))
            have hv' : (ME.mul t (ME.atom 1)).ev (Tower.envE ι x (Differential.mono gs s.1)
                fun _ ↦ NFC.mk fIae [0, 1]) = tvx x ρ ns s := by
              rw [ME.ev, toMEc_val x ρ _ rfl hιg s.2 t ht, tvx, hgsdef, mono_gsOf]
              rfl
            rw [hv'] at key
            exact key
        · -- the base in the coefficient: level by level in `v`
          exact vDec_tvx fIae x ρ ι hιg hιc hx a1 v lv hvdef p hv0 hlvdef hv hl hl0 hlp inj₁ ns
            (by rw [← hgsdef]; exact fun g' hg' ↦ (hgsB g' hg').1)
            (by rw [← hgsdef]; exact hspan) (by rw [← hgsdef]; exact gen)
            (by rw [← hgsdef]; exact hlinQ) s b' hb'
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XB.RXV x v := fun s hs ↦ by
    obtain ⟨-, t, ht⟩ := g1 s hs
    rw [hvdef]
    exact toMEb_RXV x ρ (.exp a1) hκ' s.2 t ht
  have hSc : ∀ c : E, c′ = 0 → c ∈ Differential.XB.RXV x v := fun c hc ↦
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  have hlsub : ∀ s ∈ l', ∀ t ∈ l', Differential.lin gs (List.zipWith (· - ·) t.1 s.1) =
      Differential.lin gs t.1 - Differential.lin gs s.1 := fun s hs t ht ↦
    Differential.lin_sub gs t.1 s.1 (by rw [hgslen]; exact (g1 t ht).1)
      (by rw [hgslen]; exact (g1 s hs).1)
  subst hgsdef
  refine hF E x ρ ns
    (fun N hN ↦ by
      obtain ⟨a', t', rfl, -⟩ := hatm N hN
      rfl) hκ' hgs2 l' g2 (Differential.XB.RXV x v) hSc hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XB.hasElementaryIntegral_term_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp _
        (fun g' hg' ↦ (hgsB g' hg').1) hspan gen G c2 c1 w hwG hw0 hEG)
    (fun c ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1]) (ctree tAs c) == some false)
    (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
      (ctree tAs (List.zipWith (· - ·) c c')) == some true)
    (fun c c' ↦ Tower.chZero p (fun _ ↦ NFC.mk fIae [0, 1])
      (ctree tAs (List.zipWith (· - ·) c c')) == some false)
    (fun s _ hnz h0 ↦ by
      simp only [beq_iff_eq] at hnz
      have := (hch s.1 false hnz).mpr h0
      cases this)
    (fun s hs t ht h1 ↦ by
      simp only [beq_iff_eq] at h1
      have h2 := (hch _ true h1).mp rfl
      rw [hlsub s hs t ht] at h2
      exact sub_eq_zero.mp h2)
    (fun s hs t ht h1 h2 ↦ by
      simp only [beq_iff_eq] at h1
      have h3 := (hch _ false h1).mpr (by rw [hlsub s hs t ht, h2, sub_self])
      cases h3)
    (decTB2 fIae (.exp a1) p (polysO fIae ns) tAs ns) hT2
    (candB2 fIae k (CPoly.deriv p) (.exp a1) ns) (uncB fIae (.exp a1) (CPoly.deriv p) ns) ?_ e hvale r h hw
  -- the parametric rule
  intro s hs t ht hu hs0 K hK hE
  unfold uncB at hu
  split at hu
  · rename_i us wt Q hus hwt hQ
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hu
    obtain ⟨hSd, hrule⟩ := hu
    obtain ⟨hu0, hua⟩ := rdV_val fIae x ρ (.exp a1) ι hιg inj₁ s.2 us hus
    obtain ⟨hw0, hwa⟩ := rdV_val fIae x ρ (.exp a1) ι hιg inj₁ t.2 wt hwt
    rw [← hvdef] at hua hwa
    obtain ⟨S, hSdef⟩ : ∃ S : List (CPoly (NFC.NF fIae)), S = dVx (CPoly.deriv p) 0 Q :=
      ⟨_, rfl⟩
    rw [← hSdef] at hSd hrule
    obtain ⟨d, hddef⟩ : ∃ d : ℕ, d = S.length - 1 := ⟨_, rfl⟩
    rw [← hddef] at hSd hrule
    -- the character
    have hchi : Differential.lin (gsOf x ρ ns) s.1 = evV ι x v S := by
      have h1 := qcV_lin fIae x ρ (.exp a1) ι hιg ns s.1 Q hQ
      have h2 := evV_dVx ι hιc x v hx (CPoly.deriv p) (by rw [toPoly_deriv]; exact hvι) Q 0
      rw [pow_zero, one_mul, one_mul] at h2
      rw [h1, ← hvdef, h2, hSdef]
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_expBase x hx v lv hv0 hv hl hl0 hlp _
        (fun g' hg' ↦ (hgsB g' hg').1) hspan gen
        [(s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)]
        (fun q hq ↦ by
          rw [List.mem_singleton.mp hq]
          exact add_mem (hcoefR s hs) (mul_mem (hSc K hK) (hcoefR t ht)))
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)
        (List.mem_singleton_self _) hs0
        (by
          rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
          exact hE)
    -- the equation in the extension, on the codes
    have hev : ∀ P : (NFC.NF fIae)[X], ψ (eval₂ ι x P) = eval₂ (ψ.comp ι) (ψ x) P :=
      fun P ↦ Polynomial.hom_eval₂ P ι ψ x
    have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
      change (ψ (ι r))′ = 0
      rw [hψd, hιc, map_zero]
    have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
    have hinj' : ∀ P : (NFC.NF fIae)[X], eval₂ (ψ.comp ι) (ψ x) P = 0 → P = 0 :=
      eval₂_x_inj (ψ.comp ι) hιc' (ψ x) hx'
    have hu1 : eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) ≠ 0 := fun h0 ↦ hu0 (hinj' _ h0)
    have hw1 : eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2) ≠ 0 := fun h0 ↦ hw0 (hinj' _ h0)
    have hK' : (ψ K)′ = 0 := by rw [hψd, hK, map_zero]
    have hPXm : ∀ P : (NFC.NF fIae)[X],
        eval₂ (ψ.comp ι) (ψ x) P ∈ Differential.Fl (ψ x) [] := fun P ↦
      Differential.XP.PX_le_Fl (ψ x) [] (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) P)
    have hlvE : ψ lv = eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv p)) := by
      rw [hlvdef, hev, toPoly_deriv]
    simp only at heq
    rw [hchi, hua, hwa, map_add, map_mul, map_div₀, map_div₀, hev, hev,
      evV_map, evV_map, evV_map] at heq
    obtain ⟨qs, hqsdef⟩ : ∃ qs : List E',
        qs = S.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q) := ⟨_, rfl⟩
    obtain ⟨cs, hcsdef⟩ : ∃ cs : List E', cs = lcomb (eval₂ (ψ.comp ι) (ψ x) (toPoly us.2))⁻¹
        (ψ K * (eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2))⁻¹)
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q))
        (wt.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)) := ⟨_, rfl⟩
    have hcs : ∀ c ∈ cs, c ∈ Differential.Fl (ψ x) [] := by
      rw [hcsdef]
      refine mem_lcomb _ _ _ (inv_mem (hPXm _))
        (mul_mem (Differential.const_mem_Fl (ψ x) [] hK') (inv_mem (hPXm _))) _ _ ?_ ?_
      · intro c hc
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
        exact hPXm _
      · intro c hc
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
        exact hPXm _
    have hsum : y′ + Differential.XB.hsum (ψ v) qs * y = Differential.XB.hsum (ψ v) cs := by
      rw [hcsdef, hsum_lcomb, hqsdef]
      change y′ + evV (ψ.comp ι) (ψ x) (ψ v) S * y =
        _ * evV (ψ.comp ι) (ψ x) (ψ v) us.1 + _ * evV (ψ.comp ι) (ψ x) (ψ v) wt.1
      rw [heq]
      ring
    rcases Bool.or_eq_true _ _ |>.mp hrule with hlau | hrule
    · -- the Laurent recursion
      unfold lauOK at hlau
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlau
      obtain ⟨⟨⟨⟨hd1, hSd1⟩, hint⟩, -⟩, hany⟩ := hlau
      obtain ⟨UW, hUW, hnk⟩ := List.any_eq_true.mp hany
      refine noK_spec fIae _ _ hnk (ψ.comp ι) (ψ K) fun i ↦ ?_
      refine lauCons_spec (ψ.comp ι) hιc' (ψ x) hx' (ψ v) (ψ lv)
        ((map_ne_zero_iff _ ψ.injective).mpr hv0) (by rw [hψd, hv, map_mul]) (CPoly.deriv p)
        hlvE ((map_ne_zero_iff _ ψ.injective).mpr hl0) hinj' S hd1
        (fun h0 ↦ by
          rw [(CPoly.isZero_iff _).mpr (hinj' _ h0)] at hSd1
          cases hSd1)
        (fun r hr h0 ↦ by
          refine intOK_spec fIae _ _ _ hint r (by omega) (hinj' _ ?_)
          rw [eval₂_add, eval₂_mul, eval₂_C, map_intCast, ← hlvE]
          exact h0)
        us wt hu1 hw1 (ψ K) hK' y hy (by rw [hqsdef, hcsdef] at hsum; exact hsum) UW hUW i
    rcases Bool.or_eq_true _ _ |>.mp hrule with hwr | hedge
    · simp only [Bool.and_eq_true] at hwr
      obtain ⟨⟨hnim, hwin⟩, hnp⟩ := hwr
      have hzero := Differential.XB.rde_window_expBase (ψ x) hx' (ψ v) (ψ lv)
        ((map_ne_zero_iff _ ψ.injective).mpr hv0) (by rw [hψd, hv, map_mul])
        (by rw [hlvE]; exact eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _)
        ((map_ne_zero_iff _ ψ.injective).mpr hl0) qs
        (fun q hq ↦ by
          rw [hqsdef] at hq
          obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
          exact eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) d
        (by
          rw [hqsdef, getD_map_ev]
          intro h0
          rw [(CPoly.isZero_iff _).mpr (hinj' _ h0)] at hSd
          cases hSd)
        (fun r h0 ↦ by
          rw [hqsdef, getD_map_ev, hlvE] at h0
          refine notIntMul_spec fIae _ _ hnim r (hinj' _ ?_)
          rw [eval₂_add, eval₂_mul, eval₂_C, map_intCast]
          exact h0)
        y hy cs hcs hsum
        (fun k₁ k₂ hk₁ hk₂ ↦ by
          refine winOK_spec fIae d us.1 wt.1 hwin k₁ k₂ ?_ ?_
          · rintro ⟨z1, z2⟩
            apply hk₁
            rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, (CPoly.isZero_iff _).mp z1,
              (CPoly.isZero_iff _).mp z2]
            simp
          · rintro ⟨z1, z2⟩
            apply hk₂
            rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, (CPoly.isZero_iff _).mp z1,
              (CPoly.isZero_iff _).mp z2]
            simp)
      -- the right-hand side vanishes: the two coefficients are proportional
      have hk0 : ∀ j : ℕ,
          eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul wt.2 (us.1.getD j []))) +
            ψ K * eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul us.2 (wt.1.getD j []))) = 0 :=
        fun j ↦ by
          have h1 := hzero j
          rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev] at h1
          rw [toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
          field_simp at h1
          linear_combination h1
      have hc : ∀ j i : ℕ, (ψ.comp ι) ((CPoly.mul wt.2 (us.1.getD j [])).getD i 0) +
          ψ K * (ψ.comp ι) ((CPoly.mul us.2 (wt.1.getD j [])).getD i 0) = 0 := fun j i ↦ by
        have h1 := coef_lin_zero (ψ.comp ι) hιc' (ψ x) hx' (ψ K) hK' _ _ (hk0 j) i
        rw [coeff_toPoly, coeff_toPoly] at h1
        exact h1
      obtain ⟨j, i, j', i', hne⟩ := nonProp_spec fIae us.1 us.2 wt.1 wt.2 hnp
      apply hne
      apply (ψ.comp ι).injective
      rw [map_sub, map_mul, map_mul, map_zero]
      linear_combination
        ((ψ.comp ι) ((CPoly.mul us.2 (wt.1.getD j' [])).getD i' 0)) * hc j i -
          ((ψ.comp ι) ((CPoly.mul us.2 (wt.1.getD j [])).getD i 0)) * hc j' i'
    · -- the edge of the window
      obtain ⟨lo, hlodef⟩ : ∃ lo : ℕ, lo = loV fIae us.1 wt.1 := ⟨_, rfl⟩
      obtain ⟨hi, hhidef⟩ : ∃ hi : ℕ, hi = max us.1.length wt.1.length - 1 := ⟨_, rfl⟩
      rw [← hlodef, ← hhidef] at hedge
      unfold edgeB at hedge
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge
      obtain ⟨⟨⟨⟨hd0, hhi⟩, hlo⟩, hint⟩, hnk⟩ := hedge
      obtain ⟨z, hz, hz1, hz2⟩ := Differential.XB.rde_edge_expBase (ψ x) hx' (ψ v) (ψ lv)
        ((map_ne_zero_iff _ ψ.injective).mpr hv0) (by rw [hψd, hv, map_mul])
        (by rw [hlvE]; exact eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _)
        ((map_ne_zero_iff _ ψ.injective).mpr hl0) qs
        (fun q hq ↦ by
          rw [hqsdef] at hq
          obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
          exact eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) d
        (by rw [hqsdef, List.length_map, hddef]; omega)
        (by
          rw [hqsdef, getD_map_ev]
          intro h0
          rw [(CPoly.isZero_iff _).mpr (hinj' _ h0)] at hSd
          cases hSd)
        (by omega) lo hi hhi
        (fun r hr h0 ↦ by
          rw [hqsdef, getD_map_ev, hlvE] at h0
          refine intOK_spec fIae _ _ _ hint r (by omega) (hinj' _ ?_)
          rw [eval₂_add, eval₂_mul, eval₂_C, map_intCast]
          exact h0)
        y hy cs hcs hsum
        (fun k hk ↦ by
          rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev] at hk
          constructor
          · by_contra hlt
            have h1 := List.all_eq_true.mp hlo k (List.mem_range.mpr (by omega))
            rw [Bool.and_eq_true] at h1
            apply hk
            rw [(CPoly.isZero_iff _).mp h1.1, (CPoly.isZero_iff _).mp h1.2]
            simp
          · by_contra hgt
            apply hk
            rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
            simp [CPoly.toPoly])
      rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, hqsdef, getD_map_ev, hlvE] at hz1
      rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, hqsdef, getD_map_ev] at hz2
      have hq1 : eval₂ (ψ.comp ι) (ψ x) (toPoly (S.getD d [])) ≠ 0 := fun h0 ↦ by
        rw [(CPoly.isZero_iff _).mpr (hinj' _ h0)] at hSd
        cases hSd
      have hds : eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul us.2 (S.getD d []))) =
          eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) *
            eval₂ (ψ.comp ι) (ψ x) (toPoly (S.getD d [])) := by
        rw [toPoly_mul, eval₂_mul]
      have hdt : eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul wt.2 (S.getD d []))) =
          eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2) *
            eval₂ (ψ.comp ι) (ψ x) (toPoly (S.getD d [])) := by
        rw [toPoly_mul, eval₂_mul]
      have hUW := Differential.XB.edge_alg
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (us.1.getD (lo + d) [])))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (us.1.getD lo [])))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul us.2 (S.getD d []))))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (wt.1.getD (lo + d) [])))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (wt.1.getD lo [])))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul wt.2 (S.getD d []))))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (S.getD d [])))
        (eval₂ (ψ.comp ι) (ψ x) (toPoly (S.getD 0 [])) +
          (lo : E') * eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv p)))
        (ψ K) z (by rw [hds]; exact mul_ne_zero hu1 hq1) (by rw [hdt]; exact mul_ne_zero hw1 hq1)
        hK'
        (by
          rw [hds, hdt]
          field_simp
          field_simp at hz2
          linear_combination hz2)
        (by
          rw [hz1, hds, hdt]
          field_simp)
      have hUW' : eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul (edgeA fIae (S.getD 0 [])
            (S.getD d []) (CPoly.deriv p) lo (us.1.getD (lo + d) []) (us.1.getD lo []) us.2)
            (CPoly.mul (CPoly.mul wt.2 (S.getD d [])) (CPoly.mul wt.2 (S.getD d []))))) +
          ψ K * eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul (edgeA fIae (S.getD 0 [])
            (S.getD d []) (CPoly.deriv p) lo (wt.1.getD (lo + d) []) (wt.1.getD lo []) wt.2)
            (CPoly.mul (CPoly.mul us.2 (S.getD d [])) (CPoly.mul us.2 (S.getD d []))))) = 0 := by
        have hm : ∀ A B : CPoly (NFC.NF fIae),
            eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.mul A (CPoly.mul B B))) =
              eval₂ (ψ.comp ι) (ψ x) (toPoly A) * eval₂ (ψ.comp ι) (ψ x) (toPoly B) ^ 2 :=
          fun A B ↦ by
            rw [toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
            ring
        rw [hm, hm, edgeA_val fIae (ψ.comp ι) hιc' (ψ x) hx',
          edgeA_val fIae (ψ.comp ι) hιc' (ψ x) hx']
        linear_combination hUW
      refine noK_spec fIae _ _ hnk (ψ.comp ι) (ψ K) fun i ↦ ?_
      have h1 := coef_lin_zero (ψ.comp ι) hιc' (ψ x) hx' (ψ K) hK' _ _ hUW' i
      rw [coeff_toPoly, coeff_toPoly] at h1
      exact h1
  · cases hu

/-- **`xbPairG` is correct** for a correct finder. -/
theorem xbPairG_spec (F : Finder) (hF : FindOK F) (k : Bool) (e : UE) (r : Option UE)
    (h : xbPairG F k e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbPairG at h
  split at h
  · exact xbPairForG_spec F hF k _ e r h hC hconst x ρ hx hR hG hw
  · cases h

/-- **`xbPair` is correct.** -/
theorem xbPair_spec (k : Bool) (e : UE) (r : Option UE) (h : xbPair k e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) :=
  xbPairG_spec pairFind pairFind_ok k e r h hC hconst x ρ hx hR hG hw

theorem xbPair_ok (k : Bool) : UOKN (xbPair k) :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xbPair_spec k e₀ r h hC hconst x ρ hx hR hG hw

/-- **`xbDecideU` is correct** (the shape of `uDecideS_spec`): no hypothesis. -/
theorem xbDecideU_spec (e : UE) (ans : Bool) (h : xbDecideU e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xbDecideU at h
  split at h
  · rename_i hp
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exact absurd hE (xbPair_spec false e none hp hC hconst x ρ hx hR hG
      (fun w hw' ↦ by cases hw'))
  · cases h

theorem xbDecideU_ok : UOK xbDecideU :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xbDecideU_spec e₀ ans h hC hconst x ρ hx hR hG

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]`, two terms of one character, the
parametric rule**: an answer of `tDecideXBU` is the decision (*not elementary*), in every
differential field generated over its constants by `x`, the values `S j`, `C j` of the sines
and the cosines of the arguments and the values of the other nodes. -/
theorem tDecideXBU_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXBU bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXBU at h
  split_ifs at h
  exact runTrigN_spec xbDecideU xbDecideU_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **Sines and cosines of several arguments in `ℚ[x, eˣ]`, a class of two terms that is
elementary for one value of the constant only**: an answer of `tDecideXBK` means *not
elementary* when the expression `w = m_t/m_s + c` it returns does not vanish in the
realizations of the reading (`runTrigNK_spec`). -/
theorem tDecideXBK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXBK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXBK at h
  split_ifs at h
  exact runTrigNK_spec (xbPair true) (xbPair_ok true) bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Spec

theorem tDecideXBU_tok : TOK tDecideXBU :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXBU_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
