import RischTragerBronstein.Mixed.UnifiedLogDeriv
import RischTragerBronstein.Liouville.Transcendence

/-!
# Exact derivatives plus elementary terms

`EX.nf3` writes an expression as `P/(M Q)` over `ℚ` in the atoms `x` and the nodes: `P` a
polynomial, `M` a monomial in atoms known to be nonzero, `Q` a polynomial in `x` alone that is
nonzero at some rational point, hence nonzero in every differential field with `x′ = 1` (`x`
is transcendental over `ℚ`, `transcendental_of_deriv_ne_zero`). So `1/(1 + x²)` can be
inverted, and equal normal forms (by cross multiplication) give equal values (`EX.nf3_val`).

`exCheck e F R`: the nodes of `F` and of `R` are nodes of `e`, `R` is a sum of terms of
`ldDecide` (elementary: `ldSum_hei`), and `e − R ≡ q F′` formally, `F′` the symbolic derivative
`dUE F` (`dUE_val`). Then `e = (q F)′ + R` is elementary (`exCheck_hei`). `exDecide` proposes
`F` and `R` (the terms of `e` expanded, candidates `t`, `x t`, `u`, `u²`, `x u` for the terms
`t` not recognised and the nodes `u = log a, atan a`, the coefficients by Gaussian elimination
over `ℚ`) and answers *elementary* when the check passes (`exDecide_spec`); through `exp(i b)`
(`runTrigG_spec`), `tDecideEX`: `exp(x) atan(x) + exp(x)/(1 + x²) + cos x`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace EX

open LD

/-- Normal forms `P/(M Q)`. -/
abbrev NF := Pol × List ℕ × Pol

/-- The polynomial `1`. -/
def pone : Pol := [([], 1)]

/-- Only the atom `0` (`x`) occurs. -/
def pureX (P : Pol) : Bool := P.all fun t ↦ decide (t.1.length ≤ 1)

/-- The value at a rational point of a polynomial in `x`. -/
def evalQ (r : ℚ) (P : Pol) : ℚ := (P.map fun t ↦ t.2 * r ^ (t.1.headD 0)).sum

/-- A bound for the degree in `x`. -/
def degX (P : Pol) : ℕ := (P.map fun t ↦ t.1.headD 0).foldr max 0

/-- A polynomial in `x` alone, nonzero at one of the points `0, …, deg`. -/
def pxNZ (P : Pol) : Bool :=
  pureX P && (List.range (degX P + 1)).any fun r ↦ decide (evalQ (r : ℚ) P ≠ 0)

def atom3 (A : List UE) (u : UE) : Option NF :=
  (aIdx u A).map fun i ↦ ([(amono i, 1)], [], pone)

def add3 (rl : Rel) (r s : NF) : NF :=
  if r.2.2 = s.2.2 then
    (clean rl (pmul r.1 [(s.2.1, 1)] ++ pmul s.1 [(r.2.1, 1)]), mmul r.2.1 s.2.1, r.2.2)
  else
    (clean rl (pmul (pmul r.1 [(s.2.1, 1)]) s.2.2 ++ pmul (pmul s.1 [(r.2.1, 1)]) r.2.2),
      mmul r.2.1 s.2.1, clean rl (pmul r.2.2 s.2.2))

def mulQ (rl : Rel) (Q₁ Q₂ : Pol) : Pol :=
  if Q₁ = pone then Q₂ else if Q₂ = pone then Q₁ else clean rl (pmul Q₁ Q₂)

/-- The inverse: `0`, a monomial in nonzero atoms, or a polynomial known nonzero (`nzP`). -/
def inv3 (f : ℕ → Bool) (rl : Rel) (nzP : Pol → Bool) (r : NF) : Option NF :=
  if clean rl r.1 = [] then some ([], [], pone)
  else if (clean rl r.1).length = 1 ∧ nzM f ((clean rl r.1).headD ([], 0)).1 = true then
    some (pmul [(r.2.1, ((clean rl r.1).headD ([], 0)).2⁻¹)] r.2.2,
      ((clean rl r.1).headD ([], 0)).1, pone)
  else if nzP (clean rl r.1) then some (pmul [(r.2.1, 1)] r.2.2, [], clean rl r.1)
  else none

/-- **The normal form** `P/(M Q)`. -/
def nf3 (A : List UE) (f : ℕ → Bool) (rl : Rel) (nzP : Pol → Bool) : UE → Option NF
  | .x => atom3 A .x
  | .cst q => some ([([], q)], [], pone)
  | .add a b => do
    let r ← nf3 A f rl nzP a
    let s ← nf3 A f rl nzP b
    pure (add3 rl r s)
  | .mul a b => do
    let r ← nf3 A f rl nzP a
    let s ← nf3 A f rl nzP b
    pure (clean rl (pmul r.1 s.1), mmul r.2.1 s.2.1, mulQ rl r.2.2 s.2.2)
  | .neg a => (nf3 A f rl nzP a).map fun r ↦ (pneg r.1, r.2)
  | .inv a => (nf3 A f rl nzP a).bind (inv3 f rl nzP)
  | .root n a => atom3 A (.root n a)
  | .exp a => atom3 A (.exp a)
  | .log a => atom3 A (.log a)
  | .atan a => atom3 A (.atan a)

/-! ### (a151) Size gates for the proposals

The searches `EXS.cands`, `RXS.cands`, `RXN.cands` are untrusted (their proposals are checked by
`exCheck`, `rexCheck`, `rexCheckN`): their normal forms and linear systems use `nf3B`, which
refuses (`none`) an operation multiplying more than `nfBound` pairs of terms, and the rows of the
systems are bounded by `rowBound` products of terms. On some inputs these products grew to
millions of terms (a147, `notes/speed-gates-notes.md`); a refusal removes proposals only. -/

/-- (a151) The bound on the pairs of terms of one operation of `nf3B` (an addition or a
product of two normal forms with more term pairs than this is refused). -/
def nfBound : ℕ := 20000

/-- (a151) The bound on the products of terms of the rows of the gated systems. -/
def rowBound : ℕ := 60000

/-- The number of pairs of terms that a sum or a product of two normal forms multiplies. -/
def cost2 (r s : NF) : ℕ :=
  r.1.length * s.1.length + r.1.length * s.2.2.length + s.1.length * r.2.2.length +
    r.2.2.length * s.2.2.length

/-- **`nf3` with the size gate** `B` (for the untrusted proposals only). -/
def nf3B (B : ℕ) (A : List UE) (f : ℕ → Bool) (rl : Rel) (nzP : Pol → Bool) : UE → Option NF
  | .x => atom3 A .x
  | .cst q => some ([([], q)], [], pone)
  | .add a b => do
    let r ← nf3B B A f rl nzP a
    let s ← nf3B B A f rl nzP b
    if B < cost2 r s then none else pure (add3 rl r s)
  | .mul a b => do
    let r ← nf3B B A f rl nzP a
    let s ← nf3B B A f rl nzP b
    if B < cost2 r s then none else
    pure (clean rl (pmul r.1 s.1), mmul r.2.1 s.2.1, mulQ rl r.2.2 s.2.2)
  | .neg a => (nf3B B A f rl nzP a).map fun r ↦ (pneg r.1, r.2)
  | .inv a => (nf3B B A f rl nzP a).bind (inv3 f rl nzP)
  | .root n a => atom3 A (.root n a)
  | .exp a => atom3 A (.exp a)
  | .log a => atom3 A (.log a)
  | .atan a => atom3 A (.atan a)

/-- `r = q s` formally, for some `q ∈ ℚ` (cross multiplication). -/
def prop3 (rl : Rel) (r s : NF) : Bool :=
  clean rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++
    pneg (pscale (ratio rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2))
      (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))) = []

/-- `P = c N` formally with `c ≠ 0`. -/
def propNZ (rl : Rel) (P N : Pol) : Bool :=
  decide (ratio rl P N ≠ 0) && decide (clean rl (P ++ pneg (pscale (ratio rl P N) N)) = [])

/-- The numerators `P² + (M Q)²` of `1 + a²` for the nodes `atan a`: nonzero. -/
def atanN (A : List UE) (f : ℕ → Bool) (rl : Rel) (ns : List UE) : List Pol :=
  ns.filterMap fun u ↦
    match u with
    | .atan a => (nf3 A f rl pxNZ a).map fun r ↦
        clean rl (pmul r.1 r.1 ++ pmul (pmul [(r.2.1, 1)] r.2.2) (pmul [(r.2.1, 1)] r.2.2))
    | _ => none

section Sem

variable {E : Type*} [Field E] [CharZero E]

lemma pev_pone (g : ℕ → E) : pev g pone = 1 := by simp [pone, pev, mev]

lemma mev_pure (g : ℕ → E) : ∀ (m : List ℕ), m.length ≤ 1 → mev g m = g 0 ^ (m.headD 0)
  | [], _ => by simp [mev]
  | [k], _ => by simp [mev]
  | _ :: _ :: _, h => by simp at h

/-- The polynomial of `ℚ[X]`. -/
noncomputable def toPolyP (P : Pol) : ℚ[X] := (P.map fun t ↦ C t.2 * X ^ (t.1.headD 0)).sum

lemma pev_pure (g : ℕ → E) (P : Pol) (hP : pureX P = true) :
    pev g P = aeval (g 0) (toPolyP P) := by
  induction P with
  | nil => simp [pev, toPolyP]
  | cons t P ih =>
    simp only [pureX, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hP
    rw [pev_cons, ih hP.2, mev_pure g t.1 hP.1]
    simp only [toPolyP, List.map_cons, List.sum_cons, map_add, map_mul, aeval_C, map_pow,
      aeval_X, eq_ratCast]

lemma evalQ_eq (r : ℚ) (P : Pol) : evalQ r P = eval r (toPolyP P) := by
  induction P with
  | nil => simp [evalQ, toPolyP]
  | cons t P ih =>
    simp only [evalQ, toPolyP, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval_add, ← ih]
    simp

variable [Differential E]

lemma aeval_ne_zero_x (x : E) (hx : x′ = 1) (p : ℚ[X]) (hp : p ≠ 0) : aeval x p ≠ 0 := by
  let : Differential ℚ := ⟨0⟩
  have : DifferentialAlgebra ℚ E := ⟨fun q ↦ by
    rw [show (q′ : ℚ) = 0 from rfl, map_zero]
    simpa using deriv_ratCast_L (L := E) q⟩
  have htr : Transcendental ℚ x :=
    transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
  exact fun h ↦ htr ⟨p, hp, h⟩

lemma pxNZ_ne (x : E) (hx : x′ = 1) (g : ℕ → E) (hg : g 0 = x) (P : Pol)
    (h : pxNZ P = true) : pev g P ≠ 0 := by
  simp only [pxNZ, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, r, _, hr⟩ := h
  rw [pev_pure g P hp, hg]
  refine aeval_ne_zero_x x hx _ ?_
  intro h0
  rw [evalQ_eq, h0, eval_zero] at hr
  exact hr rfl

end Sem

section Sem2

variable {E : Type*} [Field E] [CharZero E]
variable (x : E) (ρ : UE → E) (A : List UE) (f : ℕ → Bool) (rl : Rel) (nzP : Pol → Bool)

lemma pev_mulQ (hrl : RelOK (gA x ρ A) rl) (Q₁ Q₂ : Pol) :
    pev (gA x ρ A) (mulQ rl Q₁ Q₂) = pev (gA x ρ A) Q₁ * pev (gA x ρ A) Q₂ := by
  unfold mulQ
  split_ifs with h1 h2
  · simp [h1, pev_pone]
  · simp [h2, pev_pone]
  · rw [pev_clean _ rl hrl, pev_pmul]

lemma atom3_val (u : UE) (r : NF) (h : atom3 A u = some r) :
    nzM f r.2.1 = true ∧ pev (gA x ρ A) r.2.2 ≠ 0 ∧
      UE.val x ρ u = pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2.1 * pev (gA x ρ A) r.2.2)⁻¹ := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨by simp [nzM], by simp [pev_pone], ?_⟩
  simp only [pev_single, mev_amono, mev, pev_pone, mul_one, inv_one, Rat.cast_one, one_mul, gA,
    aIdx_getD u A i hi]

lemma inv3_val (hrl : RelOK (gA x ρ A) rl)
    (hX : ∀ P, nzP P = true → pev (gA x ρ A) P ≠ 0) (r s : NF) (h : inv3 f rl nzP r = some s) :
    nzM f s.2.1 = true ∧ pev (gA x ρ A) s.2.2 ≠ 0 ∧
      (pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2.1 * pev (gA x ρ A) r.2.2)⁻¹)⁻¹ =
        pev (gA x ρ A) s.1 * (mev (gA x ρ A) s.2.1 * pev (gA x ρ A) s.2.2)⁻¹ := by
  have hc := pev_clean (gA x ρ A) rl hrl r.1
  unfold inv3 at h
  split_ifs at h with h0 h1 h2
  · obtain rfl := Option.some.inj h
    rw [h0, pev_nil] at hc
    refine ⟨by simp [nzM], by simp [pev_pone], ?_⟩
    rw [← hc]
    simp [pev_nil]
  · obtain rfl := Option.some.inj h
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp h1.1
    have h1' := h1.2
    rw [ht] at h1' hc ⊢
    simp only [List.headD_cons] at h1' ⊢
    rw [pev_single] at hc
    refine ⟨h1', by simp [pev_pone], ?_⟩
    rw [← hc, pev_pmul, pev_single, pev_pone]
    simp only [mul_inv, inv_inv, mul_one, Rat.cast_inv]
    ring
  · obtain rfl := Option.some.inj h
    refine ⟨by simp [nzM], hX _ h2, ?_⟩
    rw [pev_pmul, pev_single, hc]
    simp only [mev, Rat.cast_one, one_mul, mul_inv, inv_inv]
    ring

lemma nf3_val (hf : ∀ i, f i = true → gA x ρ A i ≠ 0) (hrl : RelOK (gA x ρ A) rl)
    (hX : ∀ P, nzP P = true → pev (gA x ρ A) P ≠ 0) :
    ∀ (e : UE) (r : NF), nf3 A f rl nzP e = some r →
      nzM f r.2.1 = true ∧ pev (gA x ρ A) r.2.2 ≠ 0 ∧
        UE.val x ρ e = pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2.1 * pev (gA x ρ A) r.2.2)⁻¹
  | .x, r, h => atom3_val x ρ A f _ r h
  | .root n a, r, h => atom3_val x ρ A f _ r h
  | .exp a, r, h => atom3_val x ρ A f _ r h
  | .log a, r, h => atom3_val x ρ A f _ r h
  | .atan a, r, h => atom3_val x ρ A f _ r h
  | .cst q, r, h => by
    obtain rfl := Option.some.inj h
    refine ⟨by simp [nzM], by simp [pev_pone], ?_⟩
    simp [pev_single, mev, pev_pone, UE.val]
  | .add a b, r, h => by
    simp only [nf3, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r₁, h₁, s, h₂, rfl⟩ := h
    obtain ⟨n₁, q₁, v₁⟩ := nf3_val hf hrl hX a r₁ h₁
    obtain ⟨n₂, q₂, v₂⟩ := nf3_val hf hrl hX b s h₂
    have m₁ := mev_ne_zero _ f (gA x ρ A) hf n₁
    have m₂ := mev_ne_zero _ f (gA x ρ A) hf n₂
    unfold add3
    split_ifs with hq
    · refine ⟨nzM_mmul _ _ f n₁ n₂, q₁, ?_⟩
      rw [← hq] at v₂
      simp only [pev_clean _ rl hrl, pev_append, pev_pmul, pev_single, mev_mmul, UE.val,
        v₁, v₂, Rat.cast_one, one_mul]
      field_simp
    · refine ⟨nzM_mmul _ _ f n₁ n₂, by rw [pev_clean _ rl hrl, pev_pmul]; exact mul_ne_zero q₁ q₂,
        ?_⟩
      simp only [pev_clean _ rl hrl, pev_append, pev_pmul, pev_single, mev_mmul, UE.val,
        v₁, v₂, Rat.cast_one, one_mul]
      field_simp
  | .mul a b, r, h => by
    simp only [nf3, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r₁, h₁, s, h₂, rfl⟩ := h
    obtain ⟨n₁, q₁, v₁⟩ := nf3_val hf hrl hX a r₁ h₁
    obtain ⟨n₂, q₂, v₂⟩ := nf3_val hf hrl hX b s h₂
    refine ⟨nzM_mmul _ _ f n₁ n₂, by rw [pev_mulQ x ρ A rl hrl]; exact mul_ne_zero q₁ q₂, ?_⟩
    simp only [pev_clean _ rl hrl, pev_pmul, mev_mmul, pev_mulQ x ρ A rl hrl, UE.val, v₁, v₂,
      mul_inv]
    ring
  | .neg a, r, h => by
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n₁, q₁, v₁⟩ := nf3_val hf hrl hX a r₁ h₁
    refine ⟨n₁, q₁, ?_⟩
    simp only [pev_pneg, UE.val, v₁]
    ring
  | .inv a, r, h => by
    obtain ⟨r₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, v₁⟩ := nf3_val hf hrl hX a r₁ h₁
    obtain ⟨k₁, k₂, k₃⟩ := inv3_val x ρ A f rl nzP hrl hX r₁ r h₂
    exact ⟨k₁, k₂, by rw [UE.val, v₁, k₃]⟩

lemma prop3_val (hrl : RelOK (gA x ρ A) rl) (r s : NF) (h : prop3 rl r s = true)
    (hr : mev (gA x ρ A) r.2.1 ≠ 0) (hrq : pev (gA x ρ A) r.2.2 ≠ 0)
    (hs : mev (gA x ρ A) s.2.1 ≠ 0) (hsq : pev (gA x ρ A) s.2.2 ≠ 0) : ∃ q : ℚ,
      pev (gA x ρ A) r.1 * (mev (gA x ρ A) r.2.1 * pev (gA x ρ A) r.2.2)⁻¹ =
        q * (pev (gA x ρ A) s.1 * (mev (gA x ρ A) s.2.1 * pev (gA x ρ A) s.2.2)⁻¹) := by
  unfold prop3 at h
  simp only [decide_eq_true_eq] at h
  refine ⟨ratio rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)), ?_⟩
  set q := ratio rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))
  have h0 := pev_clean (gA x ρ A) rl hrl
    (pmul r.1 (pmul [(s.2.1, 1)] s.2.2) ++ pneg (pscale q (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
  rw [h, pev_nil, pev_append, pev_pneg, pev_pscale, pev_pmul, pev_pmul, pev_pmul, pev_pmul,
    pev_single, pev_single] at h0
  push_cast at h0
  field_simp
  linear_combination -h0

lemma propNZ_ne (hrl : RelOK (gA x ρ A) rl) (P N : Pol) (h : propNZ rl P N = true)
    (hN : pev (gA x ρ A) N ≠ 0) : pev (gA x ρ A) P ≠ 0 := by
  simp only [propNZ, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 := pev_clean (gA x ρ A) rl hrl (P ++ pneg (pscale (ratio rl P N) N))
  rw [h.2, pev_nil, pev_append, pev_pneg, pev_pscale] at h0
  intro hP
  rw [hP] at h0
  have h2 : ((ratio rl P N : ℚ) : E) * pev (gA x ρ A) N = 0 := by linear_combination h0
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact h.1 (by exact_mod_cast h1)
  · exact hN h1

end Sem2

end EX

section SemD

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)

lemma ex_memA (e : UE) (i : ℕ) :
    (UE.x :: e.nodes).getD i (.cst 0) = .cst 0 ∨
      (UE.x :: e.nodes).getD i (.cst 0) ∈ (UE.x :: e.nodes) := by
  by_cases hl : i < (UE.x :: e.nodes).length
  · right
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  · left
    exact List.getD_eq_default _ _ (by omega)

lemma ex_hf (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ i, LD.nzA (.x :: e.nodes) i = true → LD.gA x ρ (.x :: e.nodes) i ≠ 0 := by
  intro i hi
  rcases ex_memA e i with h0 | h0
  · simp only [LD.nzA, h0] at hi
    simp [LD.nzAt] at hi
  · exact nzAt_ne x ρ hR hx _ (by simpa using h0) hi

lemma ex_hrl (hR : Realizes x ρ e) (hx : x′ = 1) :
    LD.RelOK (LD.gA x ρ (.x :: e.nodes)) (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) := by
  intro i n c m h hn
  obtain ⟨a, hu, hv⟩ := LD.rootRel_val x ρ _ _ (ex_hf x ρ hR hx) _ n c m h
  have hmem : UE.root n a ∈ e.nodes := by
    rcases ex_memA e i with h0 | h0
    · rw [h0] at hu
      cases hu
    · rw [hu] at h0
      rcases List.mem_cons.mp h0 with h0 | h0
      · cases h0
      · exact h0
  simp only [LD.gA, hu, UE.val]
  rw [hR.1 n a hmem, hv]

lemma atanN_ne (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ N ∈ EX.atanN (.x :: e.nodes) (LD.nzA (.x :: e.nodes))
      (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) e.nodes,
      LD.pev (LD.gA x ρ (.x :: e.nodes)) N ≠ 0 := by
  intro N hN
  obtain ⟨u, hu, hN'⟩ := List.mem_filterMap.mp hN
  cases u
  case atan a =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hN'
    obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ _ _ _ _ (ex_hf x ρ hR hx) (ex_hrl x ρ hR hx)
      (fun P hP ↦ EX.pxNZ_ne x hx _ (by simp [LD.gA, UE.val]) P hP) a r hr
    have m₁ := LD.mev_ne_zero _ _ _ (ex_hf x ρ hR hx) n₁
    have h1 := (hR.2.2.2.1 a hu).2
    rw [LD.pev_clean _ _ (ex_hrl x ρ hR hx), LD.pev_append, LD.pev_pmul, LD.pev_pmul,
      LD.pev_pmul, LD.pev_single]
    push_cast
    rw [v₁] at h1
    set P := LD.pev (LD.gA x ρ (.x :: e.nodes)) r.1
    set M := LD.mev (LD.gA x ρ (.x :: e.nodes)) r.2.1
    set Q := LD.pev (LD.gA x ρ (.x :: e.nodes)) r.2.2
    have hMQ : M * Q ≠ 0 := mul_ne_zero m₁ q₁
    set y := P * (M * Q)⁻¹ with hy
    have e1 : y * (M * Q) = P := by rw [hy]; field_simp
    intro h0
    apply h1
    have h2 : (1 + y ^ 2) * (M * Q) ^ 2 = 0 := by
      linear_combination h0 + (y * (M * Q) + P) * e1
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hMQ)
  all_goals simp at hN'

end SemD

/-- The test of nonzero polynomials: in `x` alone, or `c (P² + (M Q)²)` for a node `atan a`,
`a = P/(M Q)`. -/
def exNZ (e : UE) (P : LD.Pol) : Bool :=
  EX.pxNZ P || (EX.atanN (.x :: e.nodes) (LD.nzA (.x :: e.nodes))
    (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) e.nodes).any
      (EX.propNZ (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) P)

/-- The normal form over the atoms of `e`. -/
abbrev exNF (e : UE) : UE → Option EX.NF :=
  EX.nf3 (.x :: e.nodes) (LD.nzA (.x :: e.nodes)) (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes)))
    (exNZ e)

/-- (a151) `exNF` with the size gate (the proposals of `EXS.cands` only). -/
abbrev exNFB (e : UE) : UE → Option EX.NF :=
  EX.nf3B EX.nfBound (.x :: e.nodes) (LD.nzA (.x :: e.nodes))
    (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) (exNZ e)

lemma exNZ_ne {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hR : Realizes x ρ e) (hx : x′ = 1) :
    ∀ P, exNZ e P = true → LD.pev (LD.gA x ρ (.x :: e.nodes)) P ≠ 0 := by
  intro P hP
  simp only [exNZ, Bool.or_eq_true, List.any_eq_true] at hP
  rcases hP with h | ⟨N, hN, hp⟩
  · exact EX.pxNZ_ne x hx _ (by simp [LD.gA, UE.val]) P h
  · exact EX.propNZ_ne x ρ _ _ (ex_hrl x ρ hR hx) P N hp (atanN_ne x ρ hR hx N hN)

/-- **The check**: `e − R ≡ q F′` formally, `R` a sum of terms of `ldDecide`. -/
def exCheck (e F R : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    LD.ldSum (.x :: e.nodes) R &&
    match dUE F with
    | none => false
    | some d =>
      match exNF e (.add e (.neg R)), exNF e d with
      | some r, some s => EX.prop3 (LD.relA (.x :: e.nodes) (LD.nzA (.x :: e.nodes))) r s
      | _, _ => false

theorem exCheck_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F R : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : exCheck e F R = true) :
    HasElementaryIntegral (UE.val x ρ e) := by
  unfold exCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hF, hRn⟩, hl⟩, hm⟩ := h
  have hf := ex_hf x ρ hR hx
  have hrl := ex_hrl x ρ hR hx
  have hX := exNZ_ne x ρ hR hx
  split at hm
  · simp at hm
  · next d hd =>
    split at hm
    · next r s hr hs =>
      obtain ⟨n₁, q₁, v₁⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX _ r hr
      obtain ⟨n₂, q₂, v₂⟩ := EX.nf3_val x ρ _ _ _ _ hf hrl hX d s hs
      obtain ⟨q, hq⟩ := EX.prop3_val x ρ _ _ hrl r s hm (LD.mev_ne_zero _ _ _ hf n₁) q₁
        (LD.mev_ne_zero _ _ _ hf n₂) q₂
      have hdv := dUE_val x ρ hR hx F d hF hd
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have h1 : UE.val x ρ e + -UE.val x ρ R = q * UE.val x ρ d := by
        have := v₁
        simp only [UE.val] at this
        rw [this, hq, ← v₂]
      have heq : UE.val x ρ e = ((q : E) * UE.val x ρ F)′ + UE.val x ρ R := by
        rw [Derivation.leibniz, deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul, ← hdv]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add hRe
    · simp at hm

namespace EXS

/-! The search: untrusted, its proposals are checked by `exCheck`. -/

/-- The terms of the expanded sum (products of sums expanded while small). -/
def terms : UE → List UE
  | .add a b => terms a ++ terms b
  | .neg a => (terms a).map .neg
  | .mul a b =>
    let ta := terms a
    let tb := terms b
    if ta.length * tb.length ≤ 64 then ta.flatMap fun s ↦ tb.map fun t ↦ .mul s t
    else [.mul a b]
  | t => [t]

/-- Without signs and constant factors. -/
def core : UE → UE
  | .neg a => core a
  | .mul (.cst _) a => core a
  | .mul a (.cst c) => if c = 0 then .cst 0 else core a
  | t => t

def laNodes (e : UE) : List UE := e.nodes.filter fun u ↦
  match u with
  | .log _ | .atan _ => true
  | _ => false

def trim0 (m : List ℕ) : List ℕ := (m.reverse.dropWhile (· == 0)).reverse

def mdiv : List ℕ → List ℕ → List ℕ
  | a :: m, b :: n => (a - b) :: mdiv m n
  | m, [] => m
  | [], _ => []

/-- Gauss–Jordan elimination on the rows `[a₀, …, aₙ₋₁, b]`: the pivots and the other rows. -/
def gauss (n : ℕ) : ℕ → List (List ℚ) → List (ℕ × List ℚ) →
    List (ℕ × List ℚ) × List (List ℚ)
  | 0, rows, piv => (piv, rows)
  | k + 1, rows, piv =>
    let j := n - (k + 1)
    match rows.find? (fun r ↦ r.getD j 0 != 0) with
    | none => gauss n k rows piv
    | some pr =>
      let p := pr.map (· / pr.getD j 0)
      let red : List ℚ → List ℚ := fun r ↦ List.zipWith (fun a b ↦ a - r.getD j 0 * b) r p
      gauss n k ((rows.erase pr).map red) ((piv.map fun c ↦ (c.1, red c.2)) ++ [(j, p)])

/-- A solution of the linear system, if any. -/
def solveLin (n : ℕ) (rows : List (List ℚ)) : Option (List ℚ) :=
  let g := gauss n n rows []
  if g.2.all (fun r ↦ r.getD n 0 == 0) then
    some ((List.range n).map fun j ↦
      match g.1.find? (fun c ↦ c.1 == j) with
      | some c => c.2.getD n 0
      | none => 0)
  else none

def coef (k : List ℕ) (v : LD.Pol) : ℚ := ((v.find? (fun t ↦ t.1 == k)).map (·.2)).getD 0

/-- The rows: the target and the columns over a common denominator, by monomials. -/
def sysRows (rl : LD.Rel) (cols : List EX.NF) (tgt : EX.NF) : List (List ℚ) :=
  let all := tgt :: cols
  let mAll := all.foldl (fun m r ↦ LD.mmul m r.2.1) []
  let qs := (all.map (·.2.2)).dedup.filter (· ≠ EX.pone)
  let vec : EX.NF → LD.Pol := fun r ↦
    LD.clean rl (LD.pmul r.1 (qs.foldl (fun acc Q ↦ if Q = r.2.2 then acc else LD.pmul acc Q)
      [(trim0 (mdiv mAll r.2.1), 1)]))
  let vs := all.map vec
  let keys := (vs.flatMap fun v ↦ v.map (·.1)).dedup
  keys.map fun k ↦ (vs.tail.map (coef k)) ++ [coef k (vs.headD [])]

/-- (a151) The product of the sizes, stopped once it exceeds `cap`. -/
def prodCapB (cap : ℕ) : List ℕ → ℕ
  | [] => 1
  | n :: l => let p := n * prodCapB cap l; if cap < p then cap + 1 else p

/-- (a151) **The size of the system** of `sysRows`: for each column (and the target), the number
of terms of its numerator times those of the other non-monomial denominators. -/
def sysCostB (cols : List EX.NF) (tgt : EX.NF) : ℕ :=
  let all := tgt :: cols
  let qs := (all.map (·.2.2)).dedup.filter (· ≠ EX.pone)
  (all.map fun r ↦ r.1.length *
    prodCapB EX.rowBound ((qs.filter fun Q ↦ Q ≠ r.2.2).map List.length)).sum

def sumC (ts : List UE) (cs : List ℚ) : UE :=
  ((ts.zip cs).filter (fun p ↦ p.2 ≠ 0)).foldr
    (fun p acc ↦ .add (if p.2 = 1 then p.1 else .mul (.cst p.2) p.1) acc) (.cst 0)

/-- **The proposals** `(F, R)`. -/
def cands (e : UE) : List (UE × UE) :=
  let A := UE.x :: e.nodes
  let f := LD.nzA A
  let rl := LD.relA A f
  let ts := (terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec := ts.filter fun t ↦ !LD.ldTerm A t
  if unrec.isEmpty then [] else
  let cs := ((unrec.flatMap fun t ↦ [core t, .mul .x (core t)]) ++
    ((laNodes e).flatMap fun u ↦ [u, .mul u u, .mul .x u])).dedup
  let cc : List (UE × EX.NF) := cs.filterMap fun F ↦
    (dUE F).bind fun d ↦ (exNFB e d).map fun r ↦ (F, r)
  let rc : List (UE × EX.NF) := recs.filterMap fun t ↦ (exNFB e t).map fun r ↦ (t, r)
  if 24 < cc.length + rc.length then [] else
  match exNFB e e with
  | none => []
  | some tgt =>
    -- (a151) the size gate of the rows
    if EX.rowBound < sysCostB ((cc ++ rc).map (·.2)) tgt then [] else
    match solveLin (cc.length + rc.length) (sysRows rl ((cc ++ rc).map (·.2)) tgt) with
    | none => []
    | some sol =>
      [(sumC (cc.map (·.1)) (sol.take cc.length), sumC (rc.map (·.1)) (sol.drop cc.length))]

end EXS

/-- **Exact derivatives plus terms of `ldDecide`: elementary.** -/
def exDecide (e : UE) : Option Bool :=
  if (EXS.cands e).any (fun p ↦ exCheck e p.1 p.2) then some true else none

theorem exDecide_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : exDecide e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold exDecide at h
  split_ifs at h with ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ exCheck_hei x ρ e p.1 p.2 hR hx hp, fun _ ↦ rfl⟩

/-- **The same with sines and cosines of `b`**, read through `exp(i b)`. -/
def tDecideEX (b : UE) (e : UT) : Option Bool := runTrigG exDecide b e

theorem tDecideEX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecideEX b e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec exDecide (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ _ _ x' ρ' hx' hR' _ ↦
    exDecide_spec e₀ ans h x' ρ' hx' hR') b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
