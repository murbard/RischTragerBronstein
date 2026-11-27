import RischTragerBronstein.Mixed.FrontTotalCurve
import RischTragerBronstein.Algebraic.SuperFront

/-!
# The fast decision on a radical curve, from the expression

`kumFast n p e` decides an expression `e` in `x`, `y` on `yⁿ = p(x)` without the general curve
decision: `e` is compiled (`comp`, level `0`) and reduced modulo the curve to
`(W₀ + W₁ y + ⋯)/Q`; each term `Wⱼ yʲ/Q` is rewritten `B yʲ/pᵏ` (`findTerm`, checked by
`Q·B = Wⱼ·pᵏ`), and the residue-free decider `superFront` is applied.

`kumFast_spec`: every answer is the truth about `⟦e⟧`, in every realization of the curve
generating its field — the same statement as for the total integrator `integrateKum`, so the two
can be combined (`decideKum`, `decideKum_spec`): a total decision that is fast on the
residue-free class. The whole path from the expression tree to the answer is covered: no
canonical form is computed outside the theorem.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- `pᵏ`. -/
def powC (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul (powC p k) p

lemma toPoly_powC (p : CPoly ℚ) (k : ℕ) : toPoly (powC p k) = toPoly p ^ k := by
  induction k with
  | zero => simp [powC, toPoly_cons]
  | succ k ih => rw [powC, toPoly_mul, ih, pow_succ]

/-- `(k, B)` with `Q · B = w · pᵏ`, `1 ≤ k ≤ K` (the least such `k`). -/
def findTerm (p Q w : CPoly ℚ) : ℕ → Option (ℕ × CPoly ℚ)
  | 0 => none
  | K + 1 =>
    match findTerm p Q w K with
    | some r => some r
    | none =>
      let t := CPoly.mul w (powC p (K + 1))
      let B := (divMod t Q).1
      if trim (CPoly.mul Q B) = trim t then some (K + 1, B) else none

lemma findTerm_spec (p Q w : CPoly ℚ) : ∀ (K k : ℕ) (B : CPoly ℚ),
    findTerm p Q w K = some (k, B) → toPoly Q * toPoly B = toPoly w * toPoly p ^ k := by
  intro K
  induction K with
  | zero => intro k B h; cases h
  | succ K ih =>
    intro k B h
    rw [findTerm] at h
    rcases hr : findTerm p Q w K with _ | r
    · rw [hr] at h
      simp only at h
      split_ifs at h with hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have := congrArg toPoly hc
      rwa [toPoly_trim, toPoly_trim, toPoly_mul, toPoly_mul, toPoly_powC] at this
    · rw [hr] at h
      obtain rfl := Option.some.inj h
      exact ih _ _ hr

/-- The terms `B yʲ/pᵏ` of `(∑ wᵢ y^{j+i})/Q`. -/
def termsFrom (p Q : CPoly ℚ) : ℕ → BPoly ℚ → Option (List STerm)
  | _, [] => some []
  | j, w :: ws =>
    if isZero w then termsFrom p Q (j + 1) ws
    else (findTerm p Q w 8).bind fun kB ↦
      (termsFrom p Q (j + 1) ws).map fun cs ↦ (j, kB.1, kB.2) :: cs

/-- **The fast decision** of `e` on `yⁿ = p(x)`. -/
def kumFast (n : ℕ) (p : CPoly ℚ) (e : EE) : Option Bool :=
  if 0 < n then
    (comp (kumC n p) e.nodesOf (ksOf (kumC n p) e) 0 e).bind fun c ↦
      match codeW (cvNorm (kumC n p) c) with
      | [] => none
      | _ :: Wt =>
        (termsFrom p (codeQ (cvNorm (kumC n p) c)) 1 Wt).bind fun cs ↦
          superFront n p (codeQ (cvNorm (kumC n p) c)) cs
  else none

lemma superFront_some_ne {n : ℕ} {p D : CPoly ℚ} {cs : List STerm} {b : Bool}
    (h : superFront n p D cs = some b) : toPoly p ≠ 0 := by
  unfold superFront at h
  split_ifs at h with hok
  simp only [superOK, Bool.and_eq_true] at hok
  exact (squarefreeCheck_sound hok.1.1.1.1).ne_zero

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The value of the terms. -/
lemma termsFrom_sum (S : CurveData Cc L) (p Q : CPoly ℚ)
    (hp : aeval S.x ((toPoly p).map (algebraMap ℚ Cc)) ≠ 0) :
    ∀ (Wt : BPoly ℚ) (j : ℕ) (cs : List STerm), termsFrom p Q j Wt = some cs →
      (cs.map (stermVal (Kc := Cc) S.x S.y p)).sum *
          aeval S.x ((toPoly Q).map (algebraMap ℚ Cc)) =
        S.y ^ j * evRH S (toB Wt) := by
  intro Wt
  induction Wt with
  | nil =>
    intro j cs h
    obtain rfl := Option.some.inj h
    simp
  | cons w ws ih =>
    intro j cs h
    have hev : evRH S (toB (w :: ws)) =
        aeval S.x ((toPoly w).map (algebraMap ℚ Cc)) + S.y * evRH S (toB ws) := by
      rw [toB_cons, map_add, map_mul, evRH_C]
      congr 2
      simp [evRH]
    rw [termsFrom] at h
    split_ifs at h with hz
    · have hw0 : toPoly w = 0 := (isZero_iff w).mp hz
      rw [hev, hw0, Polynomial.map_zero, map_zero, zero_add, ← mul_assoc, ← pow_succ]
      exact ih (j + 1) cs h
    · obtain ⟨⟨k, B⟩, hkB, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h2
      have hrec := ih (j + 1) cs' hcs'
      have hQB := findTerm_spec p Q w 8 k B hkB
      have hQB' : aeval S.x ((toPoly Q).map (algebraMap ℚ Cc)) *
          aeval S.x ((toPoly B).map (algebraMap ℚ Cc)) =
          aeval S.x ((toPoly w).map (algebraMap ℚ Cc)) *
            aeval S.x ((toPoly p).map (algebraMap ℚ Cc)) ^ k := by
        rw [← map_mul, ← Polynomial.map_mul, hQB, Polynomial.map_mul, Polynomial.map_pow, map_mul,
          map_pow]
      rw [hev, List.map_cons, List.sum_cons, add_mul, hrec]
      simp only [stermVal]
      have hpk := pow_ne_zero k hp
      field_simp
      linear_combination (S.y ^ j) * hQB'

/-- **Every answer of `kumFast` is correct**, in every realization of the curve generating its
field. -/
theorem kumFast_spec (n : ℕ) (p : CPoly ℚ) (e : EE) (b : Bool) (h : kumFast n p e = some b)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hgen : ∀ z : L, z ∈ T.F 0) :
    HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) ↔ b = true := by
  unfold kumFast at h
  split_ifs at h with hn
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp h
  set a := cvNorm (kumC n p) c with ha
  rcases hW : codeW a with _ | ⟨W0, Wt⟩
  · rw [hW] at h1; cases h1
  rw [hW] at h1
  obtain ⟨cs, hcs, hsf⟩ := Option.bind_eq_some_iff.mp h1
  have hp0 : toPoly p ≠ 0 := superFront_some_ne hsf
  have hpv : aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) ≠ 0 :=
    aeval_x_ne_zero' T.S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hp0)
  have hQv := aeval_codeQ_ne_zero T.S a
  -- the value of `e`
  have hval : evE (kumC n p) T e.nodesOf e = (cM T.hC T.S T.hx (kumC n p) T.hSF).sem a := by
    rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, ev_zero_code, ha]
    exact (sem_cvNorm T.hC T.S T.hx (kumC n p) T.hSF c).symm
  have hcw := eval_codeW T.hC T.S T.hx (kumC n p) T.hSF a
  rw [← evRH_toB, hW] at hcw
  have hev : evRH T.S (toB (W0 :: Wt)) =
      aeval T.S.x ((toPoly W0).map (algebraMap ℚ Cc)) + T.S.y * evRH T.S (toB Wt) := by
    rw [toB_cons, map_add, map_mul, evRH_C]
    congr 2
    simp [evRH]
  have hsum := termsFrom_sum T.S p (codeQ a) hpv Wt 1 cs hcs
  rw [pow_one] at hsum
  have hfin : evE (kumC n p) T e.nodesOf e =
      aeval T.S.x (toPoly W0) / aeval T.S.x (toPoly (codeQ a)) +
        (cs.map (stermVal (Kc := Cc) T.S.x T.S.y p)).sum := by
    rw [hval, ← aeval_map_algebraMap Cc T.S.x (toPoly W0),
      ← aeval_map_algebraMap Cc T.S.x (toPoly (codeQ a))]
    rw [hev, ← hsum] at hcw
    field_simp
    linear_combination -hcw
  -- the curve equation
  have hy : T.S.y ^ n = aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) := by
    have hroot := T.S.root
    rw [T.hSF, toB_kumC n hn] at hroot
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_mapRingHom] at hroot
    exact sub_eq_zero.mp hroot
  rw [hfin]
  exact superFront_spec T.hC T.hconst T.S.x T.S.y T.hx n p W0 (codeQ a) cs hy
    (fun z ↦ hgen z) b hsf

/-- **The total decision on a radical curve**, fast on the residue-free class. -/
def decideKum (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) : Bool :=
  match kumFast n p e with
  | some b => b
  | none => (integrateKum n p hk e h).isSome

/-- **`decideKum` decides**, for expressions without `exp`/`log` nodes, in every realization
generating its field. -/
theorem decideKum_spec (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) (he : e.nodesOf.length = 0)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) ↔ decideKum n p hk e h = true := by
  unfold decideKum
  rcases hf : kumFast n p e with _ | b
  · simp only
    have hn' : T.n = e.nodesOf.length := by rw [hn, he]
    have hgen' : ∀ z : L, z ∈ T.F e.nodesOf.length := by rw [he]; exact hgen
    rcases hI : integrateKum n p hk e h with _ | w
    · simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      exact integrateKum_none n p hk e h hI T hn' hgen'
    · simp only [Option.isSome_some, iff_true]
      exact (integrateKum_some n p hk e h w hI T hn' hgen').1
  · exact kumFast_spec n p e b hf T hgen

end Curves.MT.Front
