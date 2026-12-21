import RischTragerBronstein.Mixed.TrigExp2SumC

/-!
# Sums of exponentials `exp(q + i s)` over `ℚ(i)(x, v₁, v₂)`: Laurent solutions, several real parts (a195)

`Mixed/TrigExp2SumC.lean` (a188) decides `∑ A_j θ_j` (`θ_j` a monomial in top exponentials
`exp(q + i s)`, `q, s ∈ ℚ[x, v₁, v₂]`, `A_j ∈ ℚ(i)(x, v₁)[v₂]`) under two gates:

* the coefficient `q₀ + i s₀` of `v₂⁰` in the character `χ = θ′/θ` of the witness term has
  `s₀ ≠ 0` or `q₀ = 0` (otherwise a solution of `y′ + χ y = A` may have a pole at `v₂ = 0`:
  `eˣ exp(eˣ + exp eˣ) = (v₂⁻¹ exp(eˣ + exp eˣ))′`);
* the non-zero real parts of the logarithmic derivatives of the top nodes are one polynomial `q⋆`.

Here:

1. **Laurent solutions.**  `y′ + χ y = A` has a solution `y` in `Fl x [v₂, v₁]` iff
   `Y′ + (χ − K lv₂) Y = v₂ᴷ A` has one (`Y = v₂ᴷ y`, `lv₂ = v₂′/v₂`), for every `K : ℕ`.  With
   `q₀ = K lv₂` the shifted character has no real part of degree `0`, the reduction of a188
   applies to it (`xe2_no_rde_gen`), and the polynomial solver `rdeNC` decides the shifted
   equation: `xe2_no_rde_lau` (no solution) and `xe2_elem_sumL` (the antiderivative
   `∑ Y_j v₂^(−K_j) θ_j`).  The shift `K` of a term is found by `xe2PickK` (the first
   `K ≤ 6` with `q₀ = K lv₂` when `s₀ = 0 ≠ q₀`, else `0`); the proofs hold for every `K`.
2. **The gate on `v₂⁰`, in general.**  What the reduction needs is `r lv₂ − q₀ ∉ ℤ lv₁` for
   every `r ≥ 1` (`xe2_no_rde_genW`).  It holds when `q₀ = K lv₂` after the shift, and when
   `q₀`, `lv₂`, `lv₁` are linearly independent over the constants: their Wronskian is not `0`
   (`wr3_indep`, `xe2Wr3`: `exp(x eˣ) cos(exp(eˣ))`).
3. **Several real parts.**  The group of admissible logarithmic derivatives is `G + i ℚ[x, v₁, v₂]`
   for an additive group `G ⊆ ℚ[x, v₁, v₂]` that meets `ℤ lv₂ + ℤ lv₁` only in `0`: either
   `G = ℤ q⋆` (a188, `xe2ReGate`), or `G = ℤ c + {P(v₂) | P(0) = 0}` when the coefficients of
   `v₂⁰` in the real parts are `0` or one `c` with `c = 0` or Wronskian`(c, lv₂, lv₁) ≠ 0`
   (`xe2ReGateM`: `exp(exp(exp x)) cos x + exp(eˣ exp(eˣ)) sin x`,
   `exp(x eˣ) exp(exp(eˣ)) cos x`).

`Uni.xe2DecideL` (`xe2DecideL_ok : UOK xe2DecideL`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-! ### Executable codes -/

section ExecL

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The shifted character `χ − K · lv₂` (`lv₂` coded by `η₂P`). -/
def xe2ShiftChi (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (K : ℕ) (χ : XE2P2 f) :
    XE2P2 f :=
  GPoly.sub (xe2O2 f p₁) χ
    [(xe2O2 f p₁).mul ((xe2O2 f p₁).natCast K) (η₂P, [(xe2O1 f).one])]

/-- The shifted right-hand side `v₂ᴷ · A`. -/
def xe2ShiftA (p₁ : CPoly (NFC.NF f)) (K : ℕ) (A : XE2P2 f) : XE2P2 f :=
  GPoly.mul (xe2O2 f p₁) (GPoly.monomial (xe2O2 f p₁) K (xe2O2 f p₁).one) A

/-- The code of `q₀ − K lv₂`, `q₀` the coefficient of `v₂⁰` in the real part of the character. -/
def xe2Re0 (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (lsRe : List (XE2P2 f))
    (K : ℕ) (ek : List ℤ) : XE2C2 f :=
  let O₂ := xe2O2 f p₁
  O₂.add ((xe2Char f O₂ lsRe ek).headD O₂.zero)
    (O₂.neg (O₂.mul (O₂.natCast K) (η₂P, [(xe2O1 f).one])))

/-- The code of the Wronskian of three polynomials in `v₂`. -/
def xe2Wr3 (O₂ : COps (XE2C2 f)) (w₃ : XE2P2 f) (a b c : XE2P2 f) : XE2P2 f :=
  let D := GPoly.derivT O₂ w₃
  GPoly.add O₂
    (GPoly.sub O₂
      (GPoly.mul O₂ a (GPoly.sub O₂ (GPoly.mul O₂ (D b) (D (D c))) (GPoly.mul O₂ (D (D b)) (D c))))
      (GPoly.mul O₂ b (GPoly.sub O₂ (GPoly.mul O₂ (D a) (D (D c))) (GPoly.mul O₂ (D (D a)) (D c)))))
    (GPoly.mul O₂ c (GPoly.sub O₂ (GPoly.mul O₂ (D a) (D (D b))) (GPoly.mul O₂ (D (D a)) (D b))))

/-- The Wronskian of `(c, lv₂, lv₁)` for a code `c` of the base field is not `0`. -/
def xe2WrGate (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (lc c : XE2C2 f) : Bool :=
  let O₂ := xe2O2 f p₁
  !GPoly.isZero O₂ (xe2Wr3 f O₂ [O₂.zero, (η₂P, [(xe2O1 f).one])] [c]
    [(η₂P, [(xe2O1 f).one])] [lc])

/-- The shift of a term: the first `K ≤ 6` with `q₀ = K lv₂` when `s₀ = 0` and `q₀ ≠ 0`,
else `0`.  (Nothing is proved about it: the deciders are correct for every shift.) -/
def xe2PickK (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (lsRe lsIm : List (XE2P2 f))
    (t : List ℤ × XE2P2 f) : ℕ :=
  let O₂ := xe2O2 f p₁
  if O₂.isZero ((xe2Char f O₂ lsIm t.1).headD O₂.zero) &&
      !O₂.isZero ((xe2Char f O₂ lsRe t.1).headD O₂.zero) then
    ((List.range 7).find? fun K ↦ O₂.isZero (xe2Re0 f p₁ η₂P lsRe K t.1)).getD 0
  else 0

/-- Elementary check on one term with the shift `K`: `rdeNC` solves
`Y′ + (χ − K lv₂) Y = v₂ᴷ A`. -/
def xe2TermElemL (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (ls : List (XE2P2 f))
    (K : ℕ) (t : List ℤ × XE2P2 f) : Bool :=
  let O₂ := xe2O2 f p₁
  let χ := xe2ShiftChi f p₁ η₂P K (xe2Char f O₂ ls t.1)
  decide (2 ≤ (GPoly.trim O₂ χ).length) &&
    (GPoly.rdeNC O₂ [O₂.zero, (η₂P, [(xe2O1 f).one])] χ (xe2ShiftA f p₁ K t.2) [O₂.one]).isSome

/-- Non-elementary witness on one term with the shift `K`: `deg_{v₂} χ ≥ 1`, `rdeNC` finds no
solution of the shifted equation, and `s₀ ≠ 0` or `q₀ = K lv₂` or
Wronskian`(q₀, lv₂, lv₁) ≠ 0` (`lc` codes `lv₁`). -/
def xe2TermNonElemL (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (lc : XE2C2 f)
    (ls lsRe lsIm : List (XE2P2 f)) (K : ℕ) (t : List ℤ × XE2P2 f) : Bool :=
  let O₂ := xe2O2 f p₁
  let χ := xe2ShiftChi f p₁ η₂P K (xe2Char f O₂ ls t.1)
  decide (2 ≤ (GPoly.trim O₂ χ).length) &&
    (GPoly.rdeNC O₂ [O₂.zero, (η₂P, [(xe2O1 f).one])] χ (xe2ShiftA f p₁ K t.2)
      [O₂.one]).isNone &&
    (!O₂.isZero ((xe2Char f O₂ lsIm t.1).headD O₂.zero) ||
      O₂.isZero (xe2Re0 f p₁ η₂P lsRe K t.1) ||
      xe2WrGate f p₁ η₂P lc ((xe2Char f O₂ lsRe t.1).headD O₂.zero))

/-- The coefficients of `v₂⁰` in the real parts of the logarithmic derivatives of the top nodes
are `0` or one common `c`, and Wronskian`(c, lv₂, lv₁) ≠ 0`. -/
def xe2ReGateM (p₁ : CPoly (NFC.NF f)) (η₂P : GPoly (XE2C1 f)) (lc : XE2C2 f)
    (lsRe : List (XE2P2 f)) : Bool :=
  let O₂ := xe2O2 f p₁
  match lsRe.find? fun l ↦ !O₂.isZero (l.headD O₂.zero) with
  | none => true
  | some q =>
    (lsRe.all fun l ↦ O₂.isZero (l.headD O₂.zero) ||
      O₂.isZero (O₂.add (l.headD O₂.zero) (O₂.neg (q.headD O₂.zero)))) &&
    xe2WrGate f p₁ η₂P lc (q.headD O₂.zero)

end ExecL

/-- Try a candidate pair `(a₁, a₂)` for the two-level real exponential base, with top nodes
`exp(q + i s)`; each term with its own shift `K` (`xe2PickK`), and the real parts under
`xe2ReGate` or `xe2ReGate0`. -/
def xe2TryBasesL (a₁ a₂ e : UE) : Option Bool :=
  let rv₁ := UE.exp a₁
  let rv₂ := UE.exp a₂
  let ns := (expNodes e).filter fun s ↦ !(s == rv₁) && !(s == rv₂)
  if hf : Kron.irredQ fIae = true then
    let _ : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if decide (UT.kap ∈ e.nodes) && decide (rv₁ ∈ e.nodes) && decide (rv₂ ∈ e.nodes) &&
        decide (rv₁ ≠ rv₂) && !ns.isEmpty &&
        e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = rv₁) ||
          decide (s = rv₂) || decide (s ∈ ns)) &&
        kfreeP .x a₁ && kfreeP rv₁ a₂ then
      (polyK fIae UT.kap a₁).bind fun p₁ ↦
        if CPoly.isZero (CPoly.deriv p₁) then none
        else
          (poly1Of fIae rv₁ a₂).bind fun a₂P ↦
            let η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
            if 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length then
              let O₂ := xe2O2 fIae p₁
              let w₃ : XE2P2 fIae := [O₂.zero, (η₂P, [(xe2O1 fIae).one])]
              (toXE2C2 fIae p₁ rv₁ a₁).bind fun a₁c ↦
              let lc := O₂.deriv a₁c
              (xe2MapM (topNodeInfoC fIae p₁ w₃ rv₁ rv₂) ns).bind fun infos ↦
                let ls := infos.map fun i ↦ (xe2Conv fIae p₁ i).2.2
                let lsRe := infos.map fun i ↦ i.2.2.1
                let lsIm := infos.map fun i ↦ i.2.2.2
                (xparB rv₁ (rv₂ :: ns) e).bind fun rawX ↦
                  (xe2MapM (xtOne2 fIae p₁ rv₁) rawX).bind fun raw ↦
                    let terms := xe2Grp fIae O₂ raw
                    let nzTerms := terms.filter fun p ↦ !GPoly.isZero O₂ p.2
                    if nzTerms.all (fun t ↦ xe2TermElemL fIae p₁ η₂P ls
                        (xe2PickK fIae p₁ η₂P lsRe lsIm t) t) then
                      some true
                    else if (xe2ReGate fIae O₂ lsRe || xe2ReGateM fIae p₁ η₂P lc lsRe) &&
                        xe2CharsNodup fIae O₂ ls nzTerms &&
                        nzTerms.any (fun t ↦ xe2TermNonElemL fIae p₁ η₂P lc ls lsRe lsIm
                          (xe2PickK fIae p₁ η₂P lsRe lsIm t) t) then
                      some false
                    else none
            else none
    else none
  else none
/-- Core decider: all pairs of exponential nodes as the base. -/
def xe2DecideL0 (e : UE) : Option Bool :=
  let exps := (expNodes e).filterMap fun s ↦ match s with | .exp a => some a | _ => none
  exps.findSome? fun a₁ ↦
    exps.findSome? fun a₂ ↦
      if a₁ == a₂ then none else xe2TryBasesL a₁ a₂ e

/-- **Decider for sums of exponentials `exp(q + i s)` over `ℚ(i)(x, v₁, v₂)`, with solutions
`Y / v₂ᴷ` and several real parts**, padded with `i` via `padKRun`. -/
def xe2DecideL (e : UE) : Option Bool :=
  padKRun xe2DecideL0 (-1) e

/-! ### Soundness -/

section SoundnessL

/-- `(vᴷ)′ = K l vᴷ` for an exponential `v′ = l v`. -/
lemma deriv_pow_exp {L : Type*} [Field L] [Differential L] (v l : L) (h : v′ = l * v) :
    ∀ K : ℕ, (v ^ K)′ = (K : L) * l * v ^ K
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Derivation.map_one_eq_zero _
  | K + 1 => by
    rw [pow_succ, Derivation.leibniz, deriv_pow_exp v l h K, h]
    simp only [smul_eq_mul]
    push_cast
    ring

/-- The Wronskian of three elements of a differential field. -/
def wr3 {L : Type*} [Field L] [Differential L] (u v w : L) : L :=
  u * (v′ * (w′)′ - (v′)′ * w′) - v * (u′ * (w′)′ - (u′)′ * w′) + w * (u′ * (v′)′ - (u′)′ * v′)

/-- A non-zero Wronskian excludes a relation with integer coefficients (here: its first
coefficient is `0`). -/
lemma wr3_indep {L : Type*} [Field L] [CharZero L] [Differential L] (u v w : L) (c₁ c₂ c₃ : ℤ)
    (hW : wr3 u v w ≠ 0) (h : (c₁ : L) * u + (c₂ : L) * v + (c₃ : L) * w = 0) :
    (c₁ : L) = 0 := by
  have hc : ∀ n : ℤ, ((n : L))′ = 0 := fun n ↦ Differential.XB.deriv_intCast_zero n
  have hd : ∀ a b c : L, (c₁ : L) * a + (c₂ : L) * b + (c₃ : L) * c = 0 →
      (c₁ : L) * a′ + (c₂ : L) * b′ + (c₃ : L) * c′ = 0 := fun a b c h0 ↦ by
    have h1 := congrArg (fun z : L ↦ z′) h0
    simp only [map_add, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero, map_zero] at h1
    exact h1
  have h1 := hd u v w h
  have h2 := hd _ _ _ h1
  have h3 : (c₁ : L) * wr3 u v w = 0 := by
    unfold wr3
    linear_combination (v′ * (w′)′ - (v′)′ * w′) * h - (v * (w′)′ - (v′)′ * w) * h1 +
      (v * w′ - v′ * w) * h2
  exact (mul_eq_zero.mp h3).resolve_right hW

section EvalBML

variable [Fact (Irreducible (toPoly fIae))] {p₁ : CPoly (NFC.NF fIae)}
  {L : Type} [Field L] [CharZero L] [Differential L]
  {ι : NFC.NF fIae →+* L} {x v₁ : L}
  (BM : XE2BaseModel p₁ L ι x v₁)

lemma xe2ShiftChi_toPoly (η₂P : GPoly (XE2C1 fIae)) (K : ℕ) (χ : XE2P2 fIae) :
    GPoly.toPoly BM.M₂ (xe2ShiftChi fIae p₁ η₂P K χ) =
      GPoly.toPoly BM.M₂ χ - C ((K : BM.K₂) * BM.M₂.sem (η₂P, [(xe2O1 fIae).one])) := by
  simp only [xe2ShiftChi, GPoly.toPoly_sub, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero,
    add_zero, BM.M₂.sem_mul, BM.M₂.sem_natCast]

lemma xe2Ev2_shiftChi (v₂ : L) (η₂P : GPoly (XE2C1 fIae)) (K : ℕ) (χ : XE2P2 fIae) :
    xe2Ev2 BM v₂ (xe2ShiftChi fIae p₁ η₂P K χ) =
      xe2Ev2 BM v₂ χ - (K : L) * ev1 BM η₂P := by
  rw [xe2Ev2, xe2ShiftChi_toPoly, map_sub, aeval_C, map_mul, map_natCast, ← sem2_poly1 BM η₂P]
  rfl

lemma xe2Ev2_shiftA (v₂ : L) (K : ℕ) (A : XE2P2 fIae) :
    xe2Ev2 BM v₂ (xe2ShiftA fIae p₁ K A) = v₂ ^ K * xe2Ev2 BM v₂ A := by
  simp only [xe2Ev2, xe2ShiftA, GPoly.toPoly_mul, GPoly.toPoly_monomial, BM.M₂.sem_one, C_1,
    one_mul, map_mul, map_pow, aeval_X]

lemma xe2Ev2_wr3 (v₂ : L) (η₂P : GPoly (XE2C1 fIae)) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (a b c : XE2P2 fIae) :
    xe2Ev2 BM v₂ (xe2Wr3 fIae (xe2O2 fIae p₁)
        [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] a b c) =
      wr3 (xe2Ev2 BM v₂ a) (xe2Ev2 BM v₂ b) (xe2Ev2 BM v₂ c) := by
  have hD : ∀ P : XE2P2 fIae, xe2Ev2 BM v₂ (GPoly.derivT (xe2O2 fIae p₁)
      [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] P) = (xe2Ev2 BM v₂ P)′ :=
    fun P ↦ (deriv_ev2 BM η₂P v₂ hv₂d P).symm
  have hadd : ∀ P Q : XE2P2 fIae, xe2Ev2 BM v₂ (GPoly.add (xe2O2 fIae p₁) P Q) =
      xe2Ev2 BM v₂ P + xe2Ev2 BM v₂ Q := fun P Q ↦ by
    simp only [xe2Ev2, GPoly.toPoly_add, map_add]
  have hsub : ∀ P Q : XE2P2 fIae, xe2Ev2 BM v₂ (GPoly.sub (xe2O2 fIae p₁) P Q) =
      xe2Ev2 BM v₂ P - xe2Ev2 BM v₂ Q := fun P Q ↦ by
    simp only [xe2Ev2, GPoly.toPoly_sub, map_sub]
  have hmul : ∀ P Q : XE2P2 fIae, xe2Ev2 BM v₂ (GPoly.mul (xe2O2 fIae p₁) P Q) =
      xe2Ev2 BM v₂ P * xe2Ev2 BM v₂ Q := fun P Q ↦ by
    simp only [xe2Ev2, GPoly.toPoly_mul, map_mul]
  simp only [xe2Wr3, wr3, hadd, hsub, hmul, hD]

lemma xe2Ev2_const (v₂ : L) (c : XE2C2 fIae) : xe2Ev2 BM v₂ [c] = sem2 BM c := by
  simp only [xe2Ev2, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, aeval_C]
  rfl

/-- `xe2WrGate`: the Wronskian of `(c, lv₂, lv₁)` is not `0`. -/
lemma xe2WrGate_spec (v₂ : L) (η₂P : GPoly (XE2C1 fIae)) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (hinj : Function.Injective (aeval v₂ : BM.K₂[X] →ₐ[BM.K₂] L))
    (lc : XE2C2 fIae) (c : XE2C2 fIae) (h : xe2WrGate fIae p₁ η₂P lc c = true) :
    wr3 (sem2 BM c) (ev1 BM η₂P) (sem2 BM lc) ≠ 0 := by
  intro h0
  unfold xe2WrGate at h
  simp only [Bool.not_eq_true'] at h
  have h1 := xe2Ev2_wr3 BM v₂ η₂P hv₂d [c] [(η₂P, [(xe2O1 fIae).one])] [lc]
  rw [xe2Ev2_const, xe2Ev2_const, xe2Ev2_const, sem2_poly1, h0] at h1
  have h2 : GPoly.toPoly BM.M₂ (xe2Wr3 fIae (xe2O2 fIae p₁)
      [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] [c] [(η₂P, [(xe2O1 fIae).one])]
      [lc]) = 0 := hinj (by rw [map_zero]; exact h1)
  rw [(GPoly.isZero_iff BM.M₂ _).mpr h2] at h
  exact Bool.noConfusion h

lemma xe2ReGateM_spec (v₂ : L) (η₂P : GPoly (XE2C1 fIae)) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (hinj : Function.Injective (aeval v₂ : BM.K₂[X] →ₐ[BM.K₂] L))
    (lc : XE2C2 fIae) (lsRe : List (XE2P2 fIae))
    (h : xe2ReGateM fIae p₁ η₂P lc lsRe = true) :
    ∃ c : BM.K₂, (∀ l ∈ lsRe, (GPoly.toPoly BM.M₂ l).coeff 0 = 0 ∨
        (GPoly.toPoly BM.M₂ l).coeff 0 = c) ∧
      (c = 0 ∨ wr3 (algebraMap BM.K₂ L c) (ev1 BM η₂P) (sem2 BM lc) ≠ 0) := by
  unfold xe2ReGateM at h
  dsimp only at h
  split at h
  · rename_i hnone
    refine ⟨0, fun l hl ↦ Or.inl ?_, Or.inl rfl⟩
    have h1 := List.find?_eq_none.mp hnone l hl
    simp only [Bool.not_eq_true, Bool.not_eq_false'] at h1
    rw [← xe2_sem_headD BM]
    exact (BM.M₂.isZero_iff _).mp h1
  · rename_i q hq
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨hall, hW⟩ := h
    refine ⟨BM.M₂.sem (q.headD (xe2O2 fIae p₁).zero), fun l hl ↦ ?_,
      Or.inr (xe2WrGate_spec BM v₂ η₂P hv₂d hinj lc _ hW)⟩
    rcases hall l hl with h1 | h1
    · left
      rw [← xe2_sem_headD BM]
      exact (BM.M₂.isZero_iff _).mp h1
    · right
      have h2 := (BM.M₂.isZero_iff _).mp h1
      rw [BM.M₂.sem_add, BM.M₂.sem_neg, xe2_sem_headD BM] at h2
      linear_combination h2

/-- When `xe2TermElemL` holds on every term (each with its own shift), the sum is an exact
derivative in `L`: of `∑ Y_j v₂^(−K_j) θ_j`. -/
lemma xe2_elem_sumL (ρ : UE → L) (v₂ : L) (η₂P : GPoly (XE2C1 fIae))
    (hv₂d : v₂′ = ev1 BM η₂P * v₂) (hv₂0 : v₂ ≠ 0)
    (ns : List UE) (infos : List (UE × UE × XE2P2 fIae)) (hlen : infos.length = ns.length)
    (hgs : ∀ g ∈ xe2Gs BM ρ v₂ ns infos, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (Kf : List ℤ × XE2P2 fIae → ℕ) :
    ∀ (terms : List (List ℤ × XE2P2 fIae)),
      terms.all (fun t ↦ xe2TermElemL fIae p₁ η₂P (infos.map fun i ↦ i.2.2) (Kf t) t) = true →
      ∃ F : L, F′ = (terms.map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV (ns.map ρ) p.1).sum
  | [], _ => ⟨0, map_zero _⟩
  | t :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨F_rest, hF_rest⟩ :=
      xe2_elem_sumL ρ v₂ η₂P hv₂d hv₂0 ns infos hlen hgs Kf rest hall.2
    set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
    set ls := infos.map fun i ↦ i.2.2
    set χ := xe2Char fIae (xe2O2 fIae p₁) ls t.1
    have ht := hall.1
    simp only [xe2TermElemL, Bool.and_eq_true, Option.isSome_iff_exists] at ht
    obtain ⟨-, Y, hY⟩ := ht
    let _ : Differential BM.K₂[X] := polynomialOfDeriv (GPoly.toPoly BM.M₂ w₃)
    have hsnd := GPoly.rdeNC_sound BM.M₂ w₃ (xe2ShiftChi fIae p₁ η₂P (Kf t) χ)
      (xe2ShiftA fIae p₁ (Kf t) t.2) [(xe2O2 fIae p₁).one] (fun _ ↦ rfl) hY
    have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
    have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
    have hone' : ((1 : BM.K₂[X]))′ = 0 := Derivation.map_one_eq_zero _
    rw [hone, one_mul, mul_one, hone', sub_zero, mul_one] at hsnd
    have haev := congrArg (aeval v₂ : BM.K₂[X] →ₐ[BM.K₂] L) hsnd
    simp only [map_add, map_mul] at haev
    have hdY : (xe2Ev2 BM v₂ Y)′ = aeval v₂ (GPoly.toPoly BM.M₂ Y)′ := by
      have : (GPoly.toPoly BM.M₂ Y)′ =
          GPoly.toPoly BM.M₂ (GPoly.derivT (xe2O2 fIae p₁) w₃ Y) :=
        (GPoly.toPoly_derivT BM.M₂ w₃ Y).symm
      rw [this, deriv_ev2 BM η₂P v₂ hv₂d Y]
      rfl
    have hY_ode : (xe2Ev2 BM v₂ Y)′ +
        xe2Ev2 BM v₂ (xe2ShiftChi fIae p₁ η₂P (Kf t) χ) * xe2Ev2 BM v₂ Y =
        xe2Ev2 BM v₂ (xe2ShiftA fIae p₁ (Kf t) t.2) := by
      rw [hdY]; exact haev
    rw [xe2Ev2_shiftChi, xe2Ev2_shiftA] at hY_ode
    set gs := xe2Gs BM ρ v₂ ns infos
    have hmono : monoV (ns.map ρ) t.1 = Differential.mono gs t.1 :=
      (mono_xe2Gs BM ρ v₂ ns infos hlen t.1).symm
    have hmd : (Differential.mono gs t.1)′ = xe2Ev2 BM v₂ χ * Differential.mono gs t.1 := by
      rw [Differential.XP.mono_deriv' gs t.1 hgs, lin_xe2Gs BM ρ v₂ ns infos hlen t.1]
    have hpk : v₂ ^ Kf t ≠ 0 := pow_ne_zero _ hv₂0
    have hpow := deriv_pow_exp v₂ (ev1 BM η₂P) hv₂d (Kf t)
    obtain ⟨y, hy⟩ : ∃ y : L, y = xe2Ev2 BM v₂ Y / v₂ ^ Kf t := ⟨_, rfl⟩
    have hyY : xe2Ev2 BM v₂ Y = y * v₂ ^ Kf t := by rw [hy, div_mul_cancel₀ _ hpk]
    have hy_ode : y′ + xe2Ev2 BM v₂ χ * y = xe2Ev2 BM v₂ t.2 := by
      rw [hyY, Derivation.leibniz, hpow] at hY_ode
      simp only [smul_eq_mul] at hY_ode
      apply mul_left_cancel₀ hpk
      linear_combination hY_ode
    refine ⟨y * Differential.mono gs t.1 + F_rest, ?_⟩
    rw [List.map_cons, List.sum_cons, hmono, map_add, hF_rest, Derivation.leibniz, hmd]
    simp only [smul_eq_mul]
    linear_combination Differential.mono gs t.1 * hy_ode

set_option maxHeartbeats 3200000 in
-- single monomial step K₃ = (BM.K₂)⟮v₂⟯ for rde_denominator_exp_poly + rdeNC_complete
/-- `xe2_no_rde_gen` under the hypothesis its proof uses: when `deg_{v₂} χ ≥ 1`, `rdeNC` returns
`none` and the coefficient `q₀ + i s₀` of `v₂⁰` in `χ` has `s₀ ≠ 0` or `r lv₂ − q₀ ∉ ℤ lv₁` for
every `r ≥ 1` (no solution of `e′ = (r lv₂ − χ₀) e` in `C(x, v₁)`: no pole of `y` at `v₂ = 0`),
the equation `y′ + χ y = A` has no solution `y ∈ Fl x [v₂, v₁]`. -/
lemma xe2_no_rde_genW (hx : x′ = 1) (lv₁ : L) (hv₁0 : v₁ ≠ 0) (hv₁ : v₁′ = lv₁ * v₁)
    (hl₁ : lv₁ ∈ Differential.XP.PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ Differential.XP.PX x, p′ = lv₁)
    (v₂ lv₂ : L) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₁S : lv₁ ∈ SQ ({x, v₁, v₂} : Set L))
    (hl₂ : lv₂ ∈ Differential.XB.PXV x v₁) (hl₂_out : lv₂ ∉ (Differential.Fl x [] : Set L))
    (hl₂S : lv₂ ∈ SQ ({x, v₁, v₂} : Set L))
    (η₂P : GPoly (XE2C1 fIae)) (hη₂_deg : 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length)
    (hη₂_ev : ev1 BM η₂P = lv₂)
    (hκ2 : ι (NFC.mk fIae [0, 1]) ^ 2 = -1)
    (hκ' : (ι (NFC.mk fIae [0, 1]))′ = 0)
    (χ A : XE2P2 fIae) (hχ_len : 2 ≤ (GPoly.trim (xe2O2 fIae p₁) χ).length)
    (hrde_none : GPoly.rdeNC (xe2O2 fIae p₁) [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
      χ A [(xe2O2 fIae p₁).one] = none)
    (q₀ s₀ : L) (hq₀ : q₀ ∈ SQ ({x, v₁} : Set L)) (hs₀ : s₀ ∈ SQ ({x, v₁} : Set L))
    (hχ0 : algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ χ).coeff 0) =
      q₀ + ι (NFC.mk fIae [0, 1]) * s₀)
    (hgate : s₀ ≠ 0 ∨ ∀ r : ℕ, 0 < r → ∀ m : ℤ, (r : L) * lv₂ - q₀ ≠ (m : L) * lv₁)
    (y : L) (hy_mem : y ∈ Differential.Fl x [v₂, v₁])
    (hy_ode : y′ + xe2Ev2 BM v₂ χ * y = xe2Ev2 BM v₂ A) :
    False := by
  classical
  have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by rw [h0] at hη₂_deg; cases hη₂_deg
  have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
  obtain ⟨η₂_K₂, hη₂_def⟩ : ∃ η : BM.K₂,
      η = algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P) := ⟨_, rfl⟩
  have hη₂_L : algebraMap BM.K₂ L η₂_K₂ = lv₂ := by
    rw [hη₂_def, BM.hcoe₁]; exact hη₂_ev
  have htr_v₂ : Transcendental BM.K₂ v₂ :=
    Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0
      (by rw [← hη₂_def, hη₂_L, hv₂])
  have hwv₂ : v₂′ = aeval v₂ (C η₂_K₂ * X : BM.K₂[X]) := by
    rw [map_mul, aeval_C, aeval_X, hη₂_L, hv₂]
  let _ := algebraAdjoinSimple (F := BM.K₂) v₂
  let _ : Differential BM.K₂[X] := polynomialOfDeriv (C η₂_K₂ * X)
  let _ : Differential ((BM.K₂)⟮v₂⟯) :=
    differentialOfDerivClosed (derivClosed_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂)
  have _ : IsFractionRing BM.K₂[X] ((BM.K₂)⟮v₂⟯) := isFractionRing_adjoin_simple v₂ htr_v₂
  have _ : DifferentialAlgebra BM.K₂[X] ((BM.K₂)⟮v₂⟯) :=
    differentialAlgebra_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂
  have _ : DifferentialAlgebra ((BM.K₂)⟮v₂⟯) L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂)
  have hD₃ : ∀ P : BM.K₂[X], P′ = implicitDeriv (C η₂_K₂ * X) P := fun _ ↦ rfl
  have hsem_η₂ : BM.M₂.sem (η₂P, [(xe2O1 fIae).one]) = η₂_K₂ := by
    rw [hη₂_def, BM.sem_M₂_eq, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      BM.M₁.sem_one, map_one, map_one, div_one]
  have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  have hw₃_eq : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] =
      C η₂_K₂ * X := by
    simp [hO₂0, hsem_η₂]
  have hDW₃ : ∀ P : BM.K₂[X],
      P′ = implicitDeriv (GPoly.toPoly BM.M₂
        [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]) P := fun P ↦ by
    rw [hw₃_eq]; rfl
  have hconst₃ := Differential.exp_arg_no_new_constants BM.hder₁ (GPoly.toPoly BM.M₁ η₂P)
    hdeg_η₂ (by rw [← hη₂_def]; exact hD₃)
  have hnorm₃ := Tower.normal_of_hconst η₂_K₂ hD₃ hconst₃
  have hy_K₃ : ∃ y₃ : (BM.K₂)⟮v₂⟯, algebraMap ((BM.K₂)⟮v₂⟯) L y₃ = y := by
    have hFl_le : (Differential.Fl x [v₂, v₁]).toSubfield ≤ ((BM.K₂)⟮v₂⟯).toSubfield := by
      change (Differential.Fl x [v₁] ⊔ (constants L)⟮v₂⟯).toSubfield ≤ _
      rw [IntermediateField.sup_toSubfield]
      refine sup_le ?_ ?_
      · intro z hz
        obtain ⟨b, rfl⟩ := BM.mem_Fl₁ z hz
        exact ((BM.K₂)⟮v₂⟯).algebraMap_mem b
      · change (adjoin (constants L) ({v₂} : Set L)).toSubfield ≤ _
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr ?_
        rintro z (⟨c, rfl⟩ | hz)
        · obtain ⟨b, hb⟩ := BM.mem_Fl₁ (c : L) (Differential.const_mem_Fl x [v₁] c.2)
          change (c : L) ∈ ((BM.K₂)⟮v₂⟯).toSubfield
          rw [← hb]
          exact ((BM.K₂)⟮v₂⟯).algebraMap_mem b
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_adjoin_simple_self BM.K₂ v₂
    exact ⟨⟨y, hFl_le hy_mem⟩, rfl⟩
  obtain ⟨y₃, rfl⟩ := hy_K₃
  have hcoe₃ : ∀ P : BM.K₂[X],
      algebraMap ((BM.K₂)⟮v₂⟯) L (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) P) = aeval v₂ P :=
    fun P ↦ algebraMap_adjoinSimple v₂ P
  have hy₃_ode : y₃′ + algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) (GPoly.toPoly BM.M₂ χ) * y₃ =
      algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) (GPoly.toPoly BM.M₂ A) /
        (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) X ^ 0 * algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) 1) := by
    apply (algebraMap ((BM.K₂)⟮v₂⟯) L).injective
    rw [pow_zero, one_mul, map_one, div_one, map_add, map_mul, ← deriv_algebraMap, hcoe₃, hcoe₃]
    exact hy_ode
  have hinj3 := Differential.XB.ev3_inj x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁
    v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have hsub23 : ({x, v₁} : Set L) ⊆ ({x, v₁, v₂} : Set L) := by
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
  have hg₀ : ∀ r : ℕ, 0 < r → ∀ e : BM.K₂, e ≠ 0 →
      e′ + ((GPoly.toPoly BM.M₂ χ).coeff 0 - r * η₂_K₂) * e ≠ 0 := by
    intro r hr e he h0
    apply he
    apply (algebraMap BM.K₂ L).injective
    rw [map_zero]
    have hL := congrArg (algebraMap BM.K₂ L) h0
    rw [map_add, map_mul, map_sub, map_mul, map_natCast, ← deriv_algebraMap, hχ0, hη₂_L,
      map_zero] at hL
    have he' : (algebraMap BM.K₂ L e)′ =
        ((r : L) * lv₂ - (q₀ + ι (NFC.mk fIae [0, 1]) * s₀)) * algebraMap BM.K₂ L e := by
      linear_combination hL
    have hμ_PXV : (r : L) * lv₂ - (q₀ + ι (NFC.mk fIae [0, 1]) * s₀) ∈
        Differential.XB.PXV x v₁ :=
      sub_mem (mul_mem (natCast_mem _ r) hl₂)
        (add_mem (Differential.XB.SQ2_le_PXV x v₁ hq₀)
          (mul_mem (Differential.XB.PX_le_PXV x v₁
            (Subring.subset_closure (Set.mem_insert_of_mem _ hκ')))
            (Differential.XB.SQ2_le_PXV x v₁ hs₀)))
    have hout : ∀ m : ℤ,
        (r : L) * lv₂ - (q₀ + ι (NFC.mk fIae [0, 1]) * s₀) ≠ (m : L) * lv₁ := by
      intro m hm
      have hs₀3 : s₀ ∈ SQ ({x, v₁, v₂} : Set L) := SQ_mono hsub23 hs₀
      have hq3 : (r : L) * lv₂ - q₀ - (m : L) * lv₁ ∈ SQ ({x, v₁, v₂} : Set L) :=
        sub_mem (sub_mem (mul_mem (natCast_mem _ r) hl₂S) (SQ_mono hsub23 hq₀))
          (mul_mem (intCast_mem _ m) hl₁S)
      obtain ⟨hs0, hreal0⟩ := Differential.XB.kappa_zero_SQ3 x v₁ v₂ (ι (NFC.mk fIae [0, 1]))
        hκ2 hinj3 s₀ _ hs₀3 hq3 (by linear_combination -hm)
      rcases hgate with hg | hg
      · exact hg hs0
      · exact hg r hr m (by linear_combination hreal0)
    exact Differential.XB.hom_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ _ hμ_PXV hout
      (algebraMap BM.K₂ L e) (BM.to_Fl₁ e) he'
  have hXD₁ : ¬(X : BM.K₂[X]) ∣ 1 := by
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp at this
  obtain ⟨Y, -, hYode⟩ := Differential.rde_denominator_exp_poly (K := (BM.K₂)⟮v₂⟯) η₂_K₂ hD₃ hnorm₃
    (GPoly.toPoly BM.M₂ χ) 0 hg₀ (GPoly.toPoly BM.M₂ A) 1 hXD₁ y₃ hy₃_ode
  have htr_χ : GPoly.trim (xe2O2 fIae p₁) χ ≠ [] :=
    fun h0 ↦ by rw [h0] at hχ_len; cases hχ_len
  have hdeg_χ : 1 ≤ (GPoly.toPoly BM.M₂ χ).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr_χ).1; omega
  have hχ0_ne : GPoly.toPoly BM.M₂ χ ≠ 0 :=
    fun h0 ↦ by rw [h0, natDegree_zero] at hdeg_χ; omega
  have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
  have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
  have hD0_ne : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] ≠ 0 := by rw [hone]; exact one_ne_zero
  have hder₂ : ∀ P : BM.K₂[X], (P′).natDegree ≤ P.natDegree := fun P ↦
    Tower.natDegree_implicitDeriv_C_mul_X_le η₂_K₂ P
  obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete BM.M₂
    [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] χ A
    [(xe2O2 fIae p₁).one] hDW₃ hder₂ hdeg_χ hχ0_ne hD0_ne Y (by
      rw [hone]
      simpa using hYode)
  rw [hrde_none] at hY'
  cases hY'

/-- **No solution with a pole at `v₂ = 0` either**: when the shifted equation
`Y′ + (χ − K lv₂) Y = v₂ᴷ A` has `deg_{v₂} ≥ 1`, no polynomial solution (`rdeNC`), and the
coefficient `q₀ + i s₀` of `v₂⁰` in `χ` has `s₀ ≠ 0` or `r lv₂ − (q₀ − K lv₂) ∉ ℤ lv₁` for every
`r ≥ 1`, the equation `y′ + χ y = A` has no solution `y ∈ Fl x [v₂, v₁]`. -/
lemma xe2_no_rde_lau (hx : x′ = 1) (lv₁ : L) (hv₁0 : v₁ ≠ 0) (hv₁ : v₁′ = lv₁ * v₁)
    (hl₁ : lv₁ ∈ Differential.XP.PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ Differential.XP.PX x, p′ = lv₁)
    (v₂ lv₂ : L) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₁S : lv₁ ∈ SQ ({x, v₁, v₂} : Set L))
    (hl₂ : lv₂ ∈ Differential.XB.PXV x v₁) (hl₂_out : lv₂ ∉ (Differential.Fl x [] : Set L))
    (hl₂S : lv₂ ∈ SQ ({x, v₁, v₂} : Set L)) (hl₂S2 : lv₂ ∈ SQ ({x, v₁} : Set L))
    (η₂P : GPoly (XE2C1 fIae)) (hη₂_deg : 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length)
    (hη₂_ev : ev1 BM η₂P = lv₂)
    (hκ2 : ι (NFC.mk fIae [0, 1]) ^ 2 = -1)
    (hκ' : (ι (NFC.mk fIae [0, 1]))′ = 0)
    (K : ℕ) (χ A : XE2P2 fIae)
    (hχ_len : 2 ≤ (GPoly.trim (xe2O2 fIae p₁) (xe2ShiftChi fIae p₁ η₂P K χ)).length)
    (hrde_none : GPoly.rdeNC (xe2O2 fIae p₁) [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
      (xe2ShiftChi fIae p₁ η₂P K χ) (xe2ShiftA fIae p₁ K A) [(xe2O2 fIae p₁).one] = none)
    (q₀ s₀ : L) (hq₀ : q₀ ∈ SQ ({x, v₁} : Set L)) (hs₀ : s₀ ∈ SQ ({x, v₁} : Set L))
    (hχ0 : algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ χ).coeff 0) =
      q₀ + ι (NFC.mk fIae [0, 1]) * s₀)
    (hgate : s₀ ≠ 0 ∨ ∀ r : ℕ, 0 < r → ∀ m : ℤ,
      (r : L) * lv₂ - (q₀ - (K : L) * lv₂) ≠ (m : L) * lv₁)
    (y : L) (hy_mem : y ∈ Differential.Fl x [v₂, v₁])
    (hy_ode : y′ + xe2Ev2 BM v₂ χ * y = xe2Ev2 BM v₂ A) :
    False := by
  have hηsem : algebraMap BM.K₂ L (BM.M₂.sem (η₂P, [(xe2O1 fIae).one])) = lv₂ := by
    rw [← hη₂_ev]; exact sem2_poly1 BM η₂P
  have hpow := deriv_pow_exp v₂ lv₂ hv₂ K
  refine xe2_no_rde_genW BM hx lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ v₂ lv₂ hv₂0 hv₂ hl₁S hl₂ hl₂_out hl₂S
    η₂P hη₂_deg hη₂_ev hκ2 hκ' (xe2ShiftChi fIae p₁ η₂P K χ) (xe2ShiftA fIae p₁ K A)
    hχ_len hrde_none (q₀ - (K : L) * lv₂) s₀
    (sub_mem hq₀ (mul_mem (natCast_mem _ K) hl₂S2)) hs₀ ?_ hgate (y * v₂ ^ K)
    (mul_mem hy_mem (pow_mem (Differential.mem_Fl_of_mem x [v₂, v₁] (by simp)) K)) ?_
  · rw [xe2ShiftChi_toPoly, coeff_sub, coeff_C_zero, map_sub, map_mul, map_natCast, hηsem, hχ0]
    ring
  · rw [xe2Ev2_shiftChi, xe2Ev2_shiftA, hη₂_ev, Derivation.leibniz, hpow]
    simp only [smul_eq_mul]
    linear_combination v₂ ^ K * hy_ode

end EvalBML

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4800000 in
-- wires mkXE2BaseModel, xe2_elem_sum (in E), and liou_split_dep + xe2_no_rde_gen (in K')
theorem xe2TryBasesL_spec (a₁ a₂ e : UE) (ans : Bool)
    (h : xe2TryBasesL a₁ a₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold xe2TryBasesL at h
  dsimp only at h
  set rv₁ := UE.exp a₁
  set rv₂ := UE.exp a₂
  set ns := (expNodes e).filter fun s ↦ !(s == rv₁) && !(s == rv₂)
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hgate, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at hgate
  obtain ⟨⟨⟨⟨⟨⟨⟨hκm, hrv₁m⟩, hrv₂m⟩, hrv12⟩, hns_ne⟩, hnodes⟩, hkf₁⟩, hkf₂⟩ := hgate
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hdp₁, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨a₂P, ha₂P, h⟩ := Option.bind_eq_some_iff.mp h
  set η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
  obtain ⟨hη₂_deg, h⟩ := Option.ite_none_right_eq_some.mp h
  set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
  obtain ⟨a₁c, ha₁c, h⟩ := Option.bind_eq_some_iff.mp h
  set lc : XE2C2 fIae := (xe2O2 fIae p₁).deriv a₁c
  obtain ⟨infos, hinfos, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rawX, hrawX, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨raw, hraw, h⟩ := Option.bind_eq_some_iff.mp h
  set infos' : List (UE × UE × XE2P2 fIae) := infos.map (xe2Conv fIae p₁)
  have hls_eq : (infos.map fun i ↦ (xe2Conv fIae p₁ i).2.2) = infos'.map fun i ↦ i.2.2 := by
    rw [List.map_map]; rfl
  rw [hls_eq] at h
  set ls := infos'.map fun i ↦ i.2.2
  set lsRe := infos.map fun i ↦ i.2.2.1
  set lsIm := infos.map fun i ↦ i.2.2.2
  set terms := xe2Grp fIae (xe2O2 fIae p₁) raw
  set nzTerms := terms.filter fun p ↦ !GPoly.isZero (xe2O2 fIae p₁) p.2
  have hns_mem : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    have h1 := List.mem_of_mem_filter hN
    rw [expNodes, List.mem_dedup] at h1
    exact List.mem_of_mem_filter h1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by push_cast at hκn; exact hκn
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; linear_combination hκ2
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  -- Base `v₁` and `v₂` in `E`
  obtain ⟨hv₁dE, hv₁0E⟩ := hR.2.1 a₁ hrv₁m
  obtain ⟨hv₂dE, hv₂0E⟩ := hR.2.1 a₂ hrv₂m
  have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
    polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
  set lv₁E := eval₂ ι x (derivative (toPoly p₁))
  have ha₁d : (UE.val x ρ a₁)′ = lv₁E := by
    rw [ha₁v, deriv_eval₂_const ι hιc x hx]
  have hv₁E : (ρ rv₁)′ = lv₁E * ρ rv₁ := by rw [hv₁dE, ha₁d]
  have hl₁E : lv₁E ∈ Differential.XP.PX x := eval₂_mem_PX ι hιc x _
  have hl₁0E : lv₁E ≠ 0 := by
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    exact hdp₁ ((CPoly.isZero_iff _).mpr h1)
  have hinfos_len : infos'.length = ns.length := by
    rw [List.length_map]; exact map_xe2MapM_len _ ns infos hinfos
  split_ifs at h with helem hnelem
  · -- `ans = true`: construct `BM_E` in `E` and differentiate explicit sum
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have BM_E : XE2BaseModel p₁ E ι x (ρ rv₁) :=
      mkXE2BaseModel p₁ E ι hιc x (ρ rv₁) lv₁E hx hv₁0E hv₁E rfl hl₁E hl₁0E
    have ha₂_evE : ev1 BM_E a₂P = UE.val x ρ a₂ := poly1Of_val BM_E ρ rv₁ rfl a₂ a₂P ha₂P
    have hη₂_evE : ev1 BM_E η₂P = (UE.val x ρ a₂)′ := by
      change ev1 BM_E (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
      rw [← deriv_ev1 BM_E a₂P, ha₂_evE]
    have hv₂E : (ρ rv₂)′ = ev1 BM_E η₂P * ρ rv₂ := by rw [hη₂_evE, hv₂dE]
    have hSQ2dE := xe2_SQ2_deriv x ρ hx a₁ hkf₁ (ρ rv₁) hv₁dE
    have hnodeE : ∀ N ∈ ns, ∀ info, topNodeInfoC fIae p₁ w₃ rv₁ rv₂ N = some info →
        ρ N ≠ 0 ∧ (ρ N)′ = xe2Ev2 BM_E (ρ rv₂) (xe2LC fIae p₁ info) * ρ N := by
      intro N hN info hinfo
      have hsp := topNodeInfoC_spec BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl η₂P hv₂E hιg hκ2 hκ' hSQ2dE N
        (fun a ha ↦ by
          have hm0 : UE.exp a ∈ e.nodes := ha ▸ hns_mem N hN
          simpa [ha] using hR.2.1 a hm0) info hinfo
      exact ⟨hsp.1, hsp.2.1⟩
    have hgs_E : ∀ g ∈ xe2Gs BM_E ρ (ρ rv₂) ns infos', g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := by
      intro g hg
      obtain ⟨N, hN, info, hinfo, rfl⟩ :=
        mem_xe2Gs_conv BM_E ρ (ρ rv₂) _ ns infos hinfos g hg
      exact hnodeE N hN info hinfo
    have hns0_E : ∀ N ∈ rv₂ :: ns, ρ N ≠ 0 := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact hv₂0E
      · obtain ⟨info, -, hinfo⟩ := xe2MapM_mem_left _ ns infos hinfos N hN
        exact (hnodeE N hN info hinfo).1
    obtain ⟨hxok, hval_rawX⟩ := xparB_spec x ρ rv₁ (rv₂ :: ns) hns0_E e rawX hrawX
    obtain ⟨hraw_len, hval_raw⟩ := mapM_xtOne2_val BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl hιg ns
      rawX raw hxok hraw
    obtain ⟨_, hval_grp⟩ := xe2Grp_spec BM_E (ρ rv₂) (ns.map ρ) raw
      (fun p hp ↦ by rw [List.length_map]; exact hraw_len p hp)
    have hval_nz : (nzTerms.map fun p ↦ xe2Ev2 BM_E (ρ rv₂) p.2 * monoV (ns.map ρ) p.1).sum =
        UE.val x ρ e := by
      rw [filter_nz_sum, hval_grp, hval_raw, ← hval_rawX]
    obtain ⟨F, hF⟩ := xe2_elem_sumL BM_E ρ (ρ rv₂) η₂P hv₂E hv₂0E ns infos' hinfos_len hgs_E
      (fun t ↦ xe2PickK fIae p₁ η₂P lsRe lsIm t) nzTerms helem
    rw [← hval_nz, ← hF]
    exact hasElementaryIntegral_of_deriv F
  · -- `ans = false`: embed into `K'` via `hasElementaryIntegral_iff_liouvilleIn`
    obtain rfl := Option.some.inj h
    simp only [Bool.false_eq_true, false_iff]
    intro hEl
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true] at hnelem
    obtain ⟨⟨hregate, hnodup_b⟩, w_term, hw_mem, hw_nelem⟩ := hnelem
    obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
      (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
    set ψ := algebraMap E K'
    have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
    have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
    set xK := ψ x
    set ρK : UE → K' := fun n ↦ ψ (ρ n)
    set ιK : NFC.NF fIae →+* K' := ψ.comp ι
    have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
    have hιKc : ∀ r, (ιK r)′ = 0 := fun r ↦ by change (ψ (ι r))′ = 0; rw [hψd, hιc, map_zero]
    have hιKg : ιK (NFC.mk fIae [0, 1]) = ρK UT.kap := congrArg ψ hιg
    have hκK2 : ιK (NFC.mk fIae [0, 1]) ^ 2 = -1 := by
      change (ψ (ι (NFC.mk fIae [0, 1]))) ^ 2 = -1
      rw [hιg, ← map_pow, hκ2, map_neg, map_one]
    have hκK2' : ρK UT.kap ^ 2 = -1 := by rw [← hιKg]; exact hκK2
    have hκK' : (ρK UT.kap)′ = 0 := by change (ψ (ρ UT.kap))′ = 0; rw [hψd, hκ', map_zero]
    set v₁K := ρK rv₁
    set v₂K := ρK rv₂
    set lv₁K := ψ lv₁E
    have hv₁0K : v₁K ≠ 0 := (map_ne_zero ψ).mpr hv₁0E
    have hv₂0K : v₂K ≠ 0 := (map_ne_zero ψ).mpr hv₂0E
    have hv₁K : v₁K′ = lv₁K * v₁K := by
      change (ψ (ρ rv₁))′ = _; rw [hψd, hv₁E, map_mul]
    have hlv₁K_eq : lv₁K = eval₂ ιK xK (derivative (toPoly p₁)) := by
      change ψ (eval₂ ι x (derivative (toPoly p₁))) = _
      rw [hom_eval₂]
    have hl₁K : lv₁K ∈ Differential.XP.PX xK := by
      rw [hlv₁K_eq]; exact eval₂_mem_PX ιK hιKc xK _
    have hl₁0K : lv₁K ≠ 0 := (map_ne_zero ψ).mpr hl₁0E
    have hlp₁K : ∃ q ∈ Differential.XP.PX xK, q′ = lv₁K :=
      ⟨eval₂ ιK xK (toPoly p₁), eval₂_mem_PX ιK hιKc xK _,
        by rw [deriv_eval₂_const ιK hιKc xK hxK, hlv₁K_eq]⟩
    have BM : XE2BaseModel p₁ K' ιK xK v₁K :=
      mkXE2BaseModel p₁ K' ιK hιKc xK v₁K lv₁K hxK hv₁0K hv₁K hlv₁K_eq hl₁K hl₁0K
    have ha₂_evK : ev1 BM a₂P = UE.val xK ρK a₂ := poly1Of_val BM ρK rv₁ rfl a₂ a₂P ha₂P
    set lv₂K := ev1 BM η₂P
    have hlv₂_eq : lv₂K = (UE.val xK ρK a₂)′ := by
      change ev1 BM (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
      rw [← deriv_ev1 BM a₂P, ha₂_evK]
    have hv₂K : v₂K′ = lv₂K * v₂K := by
      change (ψ (ρ rv₂))′ = _
      rw [hψd, hv₂dE, map_mul, hlv₂_eq, ← xe2_val_map_hom ψ x ρ a₂, hψd]
    have ha₁dK : (UE.val xK ρK a₁)′ = lv₁K := by
      rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
    have hSQ2dK : ∀ z ∈ SQ ({xK, v₁K} : Set K'), z′ ∈ SQ ({xK, v₁K} : Set K') :=
      xe2_SQ2_deriv xK ρK hxK a₁ hkf₁ v₁K (by rw [ha₁dK]; exact hv₁K)
    -- `lv₁K`, `lv₂K` in `SQ` and `PXV`, and `lv₂K ∉ Fl xK []`
    have hlv₁S : lv₁K ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
      have h1 : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
        kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
      have h2 := SQ_deriv ({xK} : Set K')
        (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) h1
      rw [ha₁dK] at h2
      exact SQ_mono (by intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact Or.inl rfl) h2
    have hlv₂S2 : lv₂K ∈ SQ ({xK, v₁K} : Set K') := by
      have h1 : UE.val xK ρK a₂ ∈ SQ ({xK, v₁K} : Set K') :=
        kfreeP_mem xK ρK rv₁ ({xK, v₁K} : Set K') (Or.inl rfl)
          (fun a ha ↦ by rw [ha]; exact Subring.subset_closure (Or.inl (Or.inr rfl))) a₂ hkf₂
      have h2 := hSQ2dK _ h1
      rwa [← hlv₂_eq] at h2
    have hsub23 : ({xK, v₁K} : Set K') ⊆ ({xK, v₁K, v₂K} : Set K') := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    have hlv₂S : lv₂K ∈ SQ ({xK, v₁K, v₂K} : Set K') := SQ_mono hsub23 hlv₂S2
    have hl₂K : lv₂K ∈ Differential.XB.PXV xK v₁K :=
      Differential.XB.SQ2_le_PXV xK v₁K hlv₂S2
    have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by
      rw [h0] at hη₂_deg; cases hη₂_deg
    have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
      have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
    have hlv₂_out : lv₂K ∉ (Differential.Fl xK [] : Set K') := by
      intro hmem
      obtain ⟨c₁, hc₁⟩ := BM.mem_Fl₀ lv₂K hmem
      have heqP : GPoly.toPoly BM.M₁ η₂P = C c₁ := by
        apply IsFractionRing.injective BM.K₁[X] BM.K₂
        apply (algebraMap BM.K₂ K').injective
        rw [BM.hcoe₁, BM.hcoe₁, eval₂_C, hc₁]
        rfl
      rw [heqP, natDegree_C] at hdeg_η₂
      omega
    -- Transcendence of `v₂K` over `BM.K₂`
    set η₂_K₂ : BM.K₂ := algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P)
    have hη₂_L : algebraMap BM.K₂ K' η₂_K₂ = lv₂K := BM.hcoe₁ _
    have htr_v₂ : Transcendental BM.K₂ v₂K :=
      Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0K
        (by rw [hη₂_L, hv₂K])
    have hinj_v₂ : Function.Injective (aeval v₂K : BM.K₂[X] →ₐ[BM.K₂] K') :=
      transcendental_iff_injective.mp htr_v₂
    have hinj3 := Differential.XB.ev3_inj xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
      v₂K lv₂K hv₂0K hv₂K hl₂K hlv₂_out
    have hSQ3_Fl2 : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z ∈ Differential.Fl xK [v₂K, v₁K] := by
      have hle : SQ ({xK, v₁K, v₂K} : Set K') ≤ (Differential.Fl xK [v₂K, v₁K]).toSubring := by
        rw [SQ, Subring.closure_le]
        intro w hw
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
        rcases hw with (rfl | rfl | rfl) | ⟨q, rfl⟩
        · exact Differential.x_mem_Fl xK [v₂K, v₁K]
        · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
        · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
        · exact SubfieldClass.ratCast_mem (Differential.Fl xK [v₂K, v₁K]) q
      exact fun z hz ↦ hle hz
    have hSQ3_deriv : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z′ ∈ SQ ({xK, v₁K, v₂K} : Set K') :=
      fun z hz ↦ SQ_deriv _ (fun t ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · rw [hxK]; exact one_mem _
        · rw [hv₁K]; exact mul_mem hlv₁S (Subring.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
        · rw [hv₂K]
          exact mul_mem hlv₂S
            (Subring.subset_closure (Or.inl (Or.inr (Or.inr (Set.mem_singleton_iff.mpr rfl)))))) hz
    -- the facts on every top node
    have hNdK : ∀ N ∈ ns, ∀ a, N = .exp a → (ρK N)′ = (UE.val xK ρK a)′ * ρK N ∧ ρK N ≠ 0 := by
      intro N hN a ha
      have hm0 : UE.exp a ∈ e.nodes := ha ▸ hns_mem N hN
      obtain ⟨hdE, h0E⟩ := hR.2.1 a hm0
      refine ⟨?_, (map_ne_zero ψ).mpr (by rw [ha]; exact h0E)⟩
      rw [ha]
      change (ψ (ρ (.exp a)))′ = _
      rw [hψd, hdE, map_mul, ← xe2_val_map_hom ψ x ρ a, hψd]
    have hnodeK := fun (N : UE) (hN : N ∈ ns) (info : UE × UE × XE2P2 fIae × XE2P2 fIae)
        (hinfo : topNodeInfoC fIae p₁ w₃ rv₁ rv₂ N = some info) ↦
      topNodeInfoC_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK2' hκK' hSQ2dK N
        (hNdK N hN) info hinfo
    have hlc : sem2 BM lc = lv₁K := by
      have h1 := toXE2C2_val BM ρK rv₁ rfl hιKg a₁ a₁c ha₁c
      change algebraMap BM.K₂ K' (BM.M₂.sem ((xe2O2 fIae p₁).deriv a₁c)) = lv₁K
      rw [BM.M₂.sem_deriv, ← deriv_algebraMap]
      change (sem2 BM a₁c)′ = _
      rw [h1, ha₁dK]
    -- the group `G` of the real parts
    obtain ⟨b₁, hb₁⟩ := BM.mem_Fl₁ lv₁K (Differential.XP.PX_le_Fl xK [v₁K] hl₁K)
    have hreS : ∀ info ∈ infos,
        xe2Ev2 BM v₂K info.2.2.1 ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
      intro info hinfo_mem
      obtain ⟨N, hN, hinfo⟩ := xe2MapM_mem_right _ ns infos hinfos info hinfo_mem
      have hsp := hnodeK N hN info hinfo
      rw [hsp.2.2.2.1]
      exact hSQ3_deriv _ hsp.2.2.2.2.2.1
    obtain ⟨G, hGS, hGout, hGre⟩ : ∃ G : AddSubgroup K',
        (∀ g ∈ G, g ∈ SQ ({xK, v₁K, v₂K} : Set K')) ∧
        (∀ g ∈ G, ∀ n k : ℤ, g = (n : K') * lv₂K + (k : K') * lv₁K → g = 0) ∧
        (∀ info ∈ infos, xe2Ev2 BM v₂K info.2.2.1 ∈ G) := by
      rcases hregate with hregate | hregate
      · -- one common real part `q⋆` of positive degree in `v₂`: `G = ℤ q⋆`
        obtain ⟨Qstar, hQdeg, hQall, hQex⟩ := xe2ReGate_spec BM lsRe hregate
        obtain ⟨qs, hqs⟩ : ∃ qs : K', qs = aeval v₂K Qstar := ⟨_, rfl⟩
        have hqsS : qs ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
          rcases hQex with h0 | ⟨l, hl, hlq⟩
          · rw [hqs, h0, map_zero]; exact zero_mem _
          · obtain ⟨info, hinfo_mem, rfl⟩ := List.mem_map.mp hl
            have h1 : qs = xe2Ev2 BM v₂K info.2.2.1 := by
              rw [hqs]
              change aeval v₂K Qstar = aeval v₂K (GPoly.toPoly BM.M₂ info.2.2.1)
              rw [hlq]
            rw [h1]
            exact hreS info hinfo_mem
        refine ⟨AddSubgroup.zmultiples qs, ?_, ?_, ?_⟩
        · intro g hg
          obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
          rw [zsmul_eq_mul]
          exact mul_mem (intCast_mem _ m) hqsS
        · intro g hg n k hnk
          obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
          rw [zsmul_eq_mul] at hnk ⊢
          by_cases hm : m = 0
          · rw [hm, Int.cast_zero, zero_mul]
          rcases hQdeg with h0 | hdeg
          · rw [hqs, h0, map_zero, mul_zero]
          · exfalso
            have hmK : (m : BM.K₂) ≠ 0 := Int.cast_ne_zero.mpr hm
            have h1 : aeval v₂K (C (m : BM.K₂) * Qstar) =
                aeval v₂K (C ((n : BM.K₂) * η₂_K₂ + (k : BM.K₂) * b₁)) := by
              rw [map_mul, aeval_C, aeval_C, map_add, map_mul, map_mul, map_intCast,
                map_intCast, map_intCast, hη₂_L, hb₁, ← hqs]
              exact hnk
            have h2 := congrArg natDegree (hinj_v₂ h1)
            rw [natDegree_C_mul hmK, natDegree_C] at h2
            omega
        · intro info hinfo
          rcases hQall info.2.2.1 (List.mem_map_of_mem hinfo) with h0 | h1
          · have h2 : xe2Ev2 BM v₂K info.2.2.1 = 0 := by
              change aeval v₂K (GPoly.toPoly BM.M₂ info.2.2.1) = 0
              rw [h0, map_zero]
            rw [h2]
            exact zero_mem _
          · have h2 : xe2Ev2 BM v₂K info.2.2.1 = qs := by
              rw [hqs]
              change aeval v₂K (GPoly.toPoly BM.M₂ info.2.2.1) = aeval v₂K Qstar
              rw [h1]
            rw [h2]
            exact AddSubgroup.mem_zmultiples qs
      · -- the coefficients of `v₂⁰` are `0` or one `c`, Wronskian `(c, lv₂, lv₁) ≠ 0`:
        -- `G = ℤ c + {P(v₂) ∈ ℚ[x, v₁, v₂] | P(0) = 0}`
        obtain ⟨c, hc0, hcW⟩ := xe2ReGateM_spec BM v₂K η₂P hv₂K hinj_v₂ lc lsRe hregate
        refine ⟨{ carrier := {g | g ∈ SQ ({xK, v₁K, v₂K} : Set K') ∧
                      ∃ m : ℤ, ∃ P : BM.K₂[X], P.coeff 0 = 0 ∧
                        (m : K') * algebraMap BM.K₂ K' c + aeval v₂K P = g}
                  add_mem' := by
                    rintro _ _ ⟨hg₁, m₁, P₁, hP₁, rfl⟩ ⟨hg₂, m₂, P₂, hP₂, rfl⟩
                    exact ⟨add_mem hg₁ hg₂, m₁ + m₂, P₁ + P₂,
                      by rw [coeff_add, hP₁, hP₂, add_zero], by rw [map_add]; push_cast; ring⟩
                  zero_mem' := ⟨zero_mem _, 0, 0, coeff_zero 0, by simp⟩
                  neg_mem' := by
                    rintro _ ⟨hg₁, m₁, P₁, hP₁, rfl⟩
                    exact ⟨neg_mem hg₁, -m₁, -P₁, by rw [coeff_neg, hP₁, neg_zero],
                      by rw [map_neg]; push_cast; ring⟩ }, ?_, ?_, ?_⟩
        · exact fun g hg ↦ hg.1
        · rintro g ⟨-, m, P, hP0, rfl⟩ n k hnk
          have h1 : aeval v₂K (C ((m : BM.K₂) * c) + P) =
              aeval v₂K (C ((n : BM.K₂) * η₂_K₂ + (k : BM.K₂) * b₁)) := by
            rw [map_add, aeval_C, aeval_C, map_mul, map_add, map_mul, map_mul, map_intCast,
              map_intCast, map_intCast, hη₂_L, hb₁]
            exact hnk
          have h2 := hinj_v₂ h1
          have h3 : (m : BM.K₂) * c = (n : BM.K₂) * η₂_K₂ + (k : BM.K₂) * b₁ := by
            have h4 := congrArg (fun R : BM.K₂[X] ↦ R.coeff 0) h2
            simp only [coeff_add, coeff_C_zero, hP0, add_zero] at h4
            exact h4
          have hP : P = 0 := by
            have h4 : C ((m : BM.K₂) * c) + P = C ((m : BM.K₂) * c) + 0 := by
              rw [h2, h3, add_zero]
            exact add_left_cancel h4
          have hmc : (m : K') * algebraMap BM.K₂ K' c = 0 := by
            rcases hcW with hc | hc
            · rw [hc, map_zero, mul_zero]
            · have h5 := congrArg (algebraMap BM.K₂ K') h3
              rw [map_mul, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast,
                hη₂_L, hb₁] at h5
              have h6 := wr3_indep (algebraMap BM.K₂ K' c) lv₂K lv₁K m (-n) (-k)
                (by rw [← hlc]; exact hc) (by push_cast; linear_combination h5)
              rw [h6, zero_mul]
          rw [hmc, hP, map_zero, add_zero]
        · intro info hinfo
          refine ⟨hreS info hinfo, ?_⟩
          rcases hc0 _ (List.mem_map_of_mem (f := fun i : UE × UE × XE2P2 fIae × XE2P2 fIae ↦
              i.2.2.1) hinfo) with h0 | h0
          · exact ⟨0, GPoly.toPoly BM.M₂ info.2.2.1, h0, by
              rw [Int.cast_zero, zero_mul, zero_add]; rfl⟩
          · refine ⟨1, GPoly.toPoly BM.M₂ info.2.2.1 - C c, by
              rw [coeff_sub, coeff_C_zero, h0, sub_self], ?_⟩
            rw [Int.cast_one, one_mul, map_sub, aeval_C]
            change _ + (xe2Ev2 BM v₂K info.2.2.1 - _) = _
            ring
    -- `BaseOK` on `Fl xK [v₂K, v₁K]` with `A = G + κ · SQ {xK, v₁K, v₂K}`
    let A : AddSubgroup K' :=
      { carrier := {μ | ∃ g ∈ G, ∃ s₃ ∈ SQ ({xK, v₁K, v₂K} : Set K'),
          μ = g + ρK UT.kap * s₃}
        add_mem' := by
          rintro _ _ ⟨g₁, hg₁, s₁, hs₁, rfl⟩ ⟨g₂, hg₂, s₂, hs₂, rfl⟩
          exact ⟨g₁ + g₂, add_mem hg₁ hg₂, s₁ + s₂, add_mem hs₁ hs₂, by ring⟩
        zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
        neg_mem' := by
          rintro _ ⟨g₁, hg₁, s₁, hs₁, rfl⟩
          exact ⟨-g₁, neg_mem hg₁, -s₁, neg_mem hs₁, by ring⟩ }
    have hB : Differential.XB.BaseOK xK [v₂K, v₁K] A :=
      { closed := by
          have hgen₁ : Differential.XP.GenP xK [(v₁K, lv₁K)] := fun g hg ↦ by
            rw [List.mem_singleton.mp hg]
            exact ⟨hv₁0K, hv₁K, hl₁K, hlp₁K⟩
          have hcl₁ : DerivClosed (Differential.Fl xK [v₁K]) :=
            Differential.XP.derivClosed_Fl' xK [(v₁K, lv₁K)] hgen₁ hxK
          change DerivClosed (Differential.Fl xK [v₁K] ⊔ (constants K')⟮v₂K⟯)
          refine hcl₁.adjoin v₂K ?_
          rw [hv₂K]
          exact mul_mem
            ((le_sup_left : Differential.Fl xK [v₁K] ≤ _)
              (Differential.XB.PXV_le_Fl xK v₁K hl₂K))
            ((le_sup_right : _ ≤ Differential.Fl xK [v₁K] ⊔ _)
              (mem_adjoin_simple_self _ v₂K))
        sub := by
          rintro _ ⟨g, hg, s₃, hs₃, rfl⟩
          exact add_mem (hSQ3_Fl2 _ (hGS g hg))
            (mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 s₃ hs₃))
        hom := by
          rintro _ ⟨g, hg, s₃, hs₃, rfl⟩ hμ0 e' he' hde'
          refine Differential.XB.hom_exp2Base_gen xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
            v₂K lv₂K hv₂0K hv₂K hl₂K hlv₂_out (ρK UT.kap) hκK' g s₃
            (hGS g hg) hs₃ ?_ e' he' hde'
          intro n k hnk
          have hq3 : (n : K') * lv₂K + (k : K') * lv₁K - g ∈
              SQ ({xK, v₁K, v₂K} : Set K') :=
            sub_mem (add_mem (mul_mem (intCast_mem _ n) hlv₂S) (mul_mem (intCast_mem _ k) hlv₁S))
              (hGS g hg)
          obtain ⟨hs0, hre0⟩ := Differential.XB.kappa_zero_SQ3 xK v₁K v₂K (ρK UT.kap) hκK2' hinj3
            s₃ _ hs₃ hq3 (by linear_combination hnk)
          apply hμ0
          rw [hGout g hg n k (by linear_combination -hre0), hs0, mul_zero, add_zero] }
    -- `gs`, `GenB`
    set gs := xe2Gs BM ρK v₂K ns infos'
    have hgsB : Differential.XB.GenB xK [v₂K, v₁K] A gs := by
      intro g hg
      obtain ⟨N, hN, info, hinfo, rfl⟩ := mem_xe2Gs_conv BM ρK v₂K _ ns infos hinfos g hg
      obtain ⟨hN0, hNd, hl, hRe1, hIm1, hRe2, hIm2, -, -⟩ := hnodeK N hN info hinfo
      obtain ⟨info', hinfo'_mem, hinfo'⟩ := xe2MapM_mem_left _ ns infos hinfos N hN
      have hinfo_mem : info ∈ infos := by
        rw [hinfo] at hinfo'
        rw [Option.some.inj hinfo']; exact hinfo'_mem
      refine ⟨hN0, hNd, ?_, UE.val xK ρK info.1 + ρK UT.kap * UE.val xK ρK info.2.1,
        add_mem (hSQ3_Fl2 _ hRe2)
          (mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 _ hIm2)), ?_⟩
      · change xe2Ev2 BM v₂K (xe2LC fIae p₁ info) ∈ A
        rw [hl, ← hRe1]
        exact ⟨_, hGre info hinfo_mem, (UE.val xK ρK info.2.1)′, hSQ3_deriv _ hIm2, rfl⟩
      · change _ = xe2Ev2 BM v₂K (xe2LC fIae p₁ info)
        rw [hl, map_add, Derivation.leibniz, hκK', smul_zero, add_zero, smul_eq_mul]
    -- Laurent polynomial sum in `K'`
    have hns0_K : ∀ N ∈ rv₂ :: ns, ρK N ≠ 0 := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact hv₂0K
      · obtain ⟨info, -, hinfo⟩ := xe2MapM_mem_left _ ns infos hinfos N hN
        exact (hnodeK N hN info hinfo).1
    obtain ⟨hxokK, hval_rawXK⟩ := xparB_spec xK ρK rv₁ (rv₂ :: ns) hns0_K e rawX hrawX
    obtain ⟨hraw_lenK, hval_rawK⟩ := mapM_xtOne2_val BM ρK rv₁ rv₂ rfl v₂K rfl hιKg ns
      rawX raw hxokK hraw
    obtain ⟨_, hval_grpK⟩ := xe2Grp_spec BM v₂K (ns.map ρK) raw
      (fun p hp ↦ by rw [List.length_map]; exact hraw_lenK p hp)
    have hval_nzK : (nzTerms.map fun p ↦ xe2Ev2 BM v₂K p.2 * monoV (ns.map ρK) p.1).sum =
        ψ (UE.val x ρ e) := by
      rw [filter_nz_sum, hval_grpK, hval_rawK, ← hval_rawXK, xe2_val_map_hom]
    set kterms : List (List ℤ × K') := nzTerms.map fun p ↦ (p.1, xe2Ev2 BM v₂K p.2)
    have hev2_mem : ∀ P : XE2P2 fIae, xe2Ev2 BM v₂K P ∈ Differential.Fl xK [v₂K, v₁K] := by
      intro P
      induction P with
      | nil => simp [xe2Ev2]
      | cons c P' ih =>
        simp only [xe2Ev2, GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X]
        exact add_mem ((le_sup_left : Differential.Fl xK [v₁K] ≤ _) (BM.to_Fl₁ (BM.M₂.sem c)))
          (mul_mem (Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)) ih)
    have hkterms_mem : ∀ q ∈ kterms, q.2 ∈ Differential.Fl xK [v₂K, v₁K] := by
      intro q hq
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
      exact hev2_mem p.2
    have hkterms_nd : (kterms.map fun q ↦ Differential.lin gs q.1).Nodup := by
      rw [List.map_map]
      have hfn : ((fun q : List ℤ × K' ↦ Differential.lin gs q.1) ∘
          fun p : List ℤ × XE2P2 fIae ↦ (p.1, xe2Ev2 BM v₂K p.2)) =
          fun p : List ℤ × XE2P2 fIae ↦ xe2Ev2 BM v₂K (xe2Char fIae (xe2O2 fIae p₁) ls p.1) := by
        funext p
        exact lin_xe2Gs BM ρK v₂K ns infos' hinfos_len p.1
      rw [hfn]
      exact xe2CharsNodup_spec BM v₂K hinj_v₂ ls nzTerms hnodup_b
    have hkterms_sum : (kterms.map (Differential.XP.termVal' gs)).sum =
        ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
      rw [List.map_map]
      have hfn : (Differential.XP.termVal' gs ∘
          fun p : List ℤ × XE2P2 fIae ↦ (p.1, xe2Ev2 BM v₂K p.2)) =
          fun p : List ℤ × XE2P2 fIae ↦ xe2Ev2 BM v₂K p.2 * monoV (ns.map ρK) p.1 := by
        funext p
        simp only [Function.comp, Differential.XP.termVal']
        rw [mono_xe2Gs BM ρK v₂K ns infos' hinfos_len p.1, mul_comm]
      rw [hfn, hval_nzK, heq]
    -- `constField E K' ≤ Fl xK (gs.map Prod.fst ++ [v₂K, v₁K])`
    set Fl_all := Differential.Fl xK (gs.map Prod.fst ++ [v₂K, v₁K])
    have hcf_Fl : ∀ z ∈ constField E K', z ∈ Fl_all := by
      have hE_Fl : ∀ z : E, ψ z ∈ Fl_all := fun z ↦ by
        have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
            insert x (ρ '' {n | n ∈ e.nodes})) := hG z
        refine (Subfield.closure_le (t := Fl_all.toSubfield.comap ψ)).mpr ?_ hz
        rintro w (⟨k, rfl⟩ | rfl | ⟨n, hn, rfl⟩)
        · exact Differential.const_mem_Fl xK _
            (by rw [hψd, deriv_algebraMap, hC, map_zero, map_zero])
        · exact Differential.x_mem_Fl xK _
        · rcases hnodes n hn with ((rfl | rfl) | rfl) | hns'
          · exact Differential.const_mem_Fl xK _ hκK'
          · exact Differential.mem_Fl_of_mem xK _ (by simp [v₁K, ρK])
          · exact Differential.mem_Fl_of_mem xK _ (by simp [v₂K, ρK])
          · refine Differential.mem_Fl_of_mem xK _ (List.mem_append_left _ ?_)
            rw [xe2Gs_fst BM ρK v₂K ns infos' hinfos_len]
            exact List.mem_map_of_mem hns'
      let N_field : IntermediateField E K' := { Fl_all.toSubfield with algebraMap_mem' := hE_Fl }
      have hle : constField E K' ≤ N_field := adjoin_le_iff.mpr fun z hz ↦
        Differential.const_mem_Fl xK _ hz
      exact fun z hz ↦ hle hz
    -- Witness term `w_term ∈ nzTerms`, with its shift `Kw`
    obtain ⟨Kw, hKw⟩ : ∃ Kw : ℕ, Kw = xe2PickK fIae p₁ η₂P lsRe lsIm w_term := ⟨_, rfl⟩
    rw [← hKw] at hw_nelem
    simp only [xe2TermNonElemL, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      Bool.or_eq_true, Bool.not_eq_true'] at hw_nelem
    obtain ⟨⟨hw_len, hw_none⟩, hw_gate⟩ := hw_nelem
    have hw_kmem : (w_term.1, xe2Ev2 BM v₂K w_term.2) ∈ kterms :=
      List.mem_map_of_mem hw_mem
    have hw_lin0 : Differential.lin gs w_term.1 ≠ 0 := by
      rw [lin_xe2Gs BM ρK v₂K ns infos' hinfos_len w_term.1]
      have htr_w : GPoly.trim (xe2O2 fIae p₁) (xe2ShiftChi fIae p₁ η₂P Kw
          (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1)) ≠ [] := fun h0 ↦ by
        rw [h0] at hw_len; cases hw_len
      have hdeg_w : 1 ≤ (GPoly.toPoly BM.M₂ (xe2ShiftChi fIae p₁ η₂P Kw
          (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1))).natDegree := by
        have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr_w).1; omega
      have hpoly_ne : GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) ≠ 0 :=
        fun h0 ↦ by
          rw [xe2ShiftChi_toPoly, h0, zero_sub, natDegree_neg, natDegree_C] at hdeg_w
          omega
      exact fun h0 ↦ hpoly_ne (hinj_v₂ (by rw [map_zero]; exact h0))
    obtain ⟨y, hy_mem, hy_ode⟩ := Differential.XB.liou_split_dep hB s cc
      (fun i hi ↦ (hd i hi).1) gs hgsB kterms hkterms_mem hkterms_nd u v
      (fun i hi ↦ ⟨hcf_Fl _ (hd i hi).2.1, (hd i hi).2.2⟩) (hcf_Fl _ hv)
      hkterms_sum (w_term.1, xe2Ev2 BM v₂K w_term.2) hw_kmem hw_lin0
    rw [lin_xe2Gs BM ρK v₂K ns infos' hinfos_len w_term.1] at hy_ode
    -- the coefficient of `v₂⁰` in the character of the witness term
    have hcRe : ∀ l ∈ lsRe,
        algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) ∈ SQ ({xK, v₁K} : Set K') := by
      intro l hl
      obtain ⟨info, hinfo_mem, rfl⟩ := List.mem_map.mp hl
      obtain ⟨N, hN, hinfo⟩ := xe2MapM_mem_right _ ns infos hinfos info hinfo_mem
      exact (hnodeK N hN info hinfo).2.2.2.2.2.2.2.1
    have hcIm : ∀ l ∈ lsIm,
        algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) ∈ SQ ({xK, v₁K} : Set K') := by
      intro l hl
      obtain ⟨info, hinfo_mem, rfl⟩ := List.mem_map.mp hl
      obtain ⟨N, hN, hinfo⟩ := xe2MapM_mem_right _ ns infos hinfos info hinfo_mem
      exact (hnodeK N hN info hinfo).2.2.2.2.2.2.2.2
    have hq₀ := xe2Char_coeff0R BM lsRe w_term.1 hcRe
    have hs₀ := xe2Char_coeff0R BM lsIm w_term.1 hcIm
    have hχ0 : algebraMap BM.K₂ K'
        ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1)).coeff 0) =
        algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsRe w_term.1)).coeff 0) +
        ιK (NFC.mk fIae [0, 1]) * algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsIm w_term.1)).coeff 0) := by
      have h1 := xe2Char_split BM infos w_term.1
      rw [hls_eq] at h1
      rw [h1, coeff_add, coeff_C_mul, map_add, map_mul, BM.sem₂_cst]
    have hηK : algebraMap BM.K₂ K' (BM.M₂.sem (η₂P, [(xe2O1 fIae).one])) = lv₂K :=
      sem2_poly1 BM η₂P
    have hgate' : algebraMap BM.K₂ K'
          ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsIm w_term.1)).coeff 0) ≠ 0 ∨
        ∀ r : ℕ, 0 < r → ∀ m : ℤ, (r : K') * lv₂K -
          (algebraMap BM.K₂ K'
            ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) lsRe w_term.1)).coeff 0) -
            (Kw : K') * lv₂K) ≠ (m : K') * lv₁K := by
      rcases hw_gate with (hg | hg) | hg
      · left
        intro h0
        have h1 := (map_eq_zero (algebraMap BM.K₂ K')).mp h0
        rw [← xe2_sem_headD BM] at h1
        rw [(BM.M₂.isZero_iff _).mpr h1] at hg
        exact Bool.noConfusion hg
      · right
        intro r hr m hm
        have h1 := (BM.M₂.isZero_iff _).mp hg
        simp only [xe2Re0] at h1
        rw [BM.M₂.sem_add, BM.M₂.sem_neg, BM.M₂.sem_mul, BM.M₂.sem_natCast,
          xe2_sem_headD BM] at h1
        have h2 := congrArg (algebraMap BM.K₂ K') h1
        rw [map_add, map_neg, map_mul, map_natCast, hηK, RingHom.map_zero] at h2
        have hrmem : ((r : ℤ) : K') * lv₂K ∈ Differential.Fl xK [] := by
          have h3 : ((r : ℤ) : K') * lv₂K = (m : K') * lv₁K := by
            rw [Int.cast_natCast]; linear_combination hm + h2
          rw [h3]
          exact mul_mem (Differential.const_mem_Fl xK [] (Differential.XB.deriv_intCast_zero m))
            (Differential.XP.PX_le_Fl xK [] hl₁K)
        exact Differential.XB.not_int_mul_mem_Fl0 xK lv₂K hlv₂_out (r : ℤ) (by omega) hrmem
      · right
        intro r hr m hm
        have hW := xe2WrGate_spec BM v₂K η₂P hv₂K hinj_v₂ lc _ hg
        rw [hlc] at hW
        have h0 := wr3_indep _ lv₂K lv₁K (-1) ((r : ℤ) + (Kw : ℤ)) (-m) hW (by
          change (((-1 : ℤ) : K')) * algebraMap BM.K₂ K' (BM.M₂.sem _) + _ + _ = 0
          rw [xe2_sem_headD BM]
          push_cast
          linear_combination hm)
        norm_num at h0
    exact xe2_no_rde_lau BM hxK lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K v₂K lv₂K hv₂0K hv₂K hlv₁S
      hl₂K hlv₂_out hlv₂S hlv₂S2 η₂P hη₂_deg rfl hκK2 (by rw [hιKg]; exact hκK')
      Kw (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) w_term.2 hw_len hw_none _ _ hq₀ hs₀ hχ0 hgate'
      y hy_mem hy_ode

theorem xe2DecideL0_spec (e : UE) (ans : Bool) (h : xe2DecideL0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xe2DecideL0 at h
  obtain ⟨a₁, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a₂, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h
  exact xe2TryBasesL_spec a₁ a₂ e ans h hC hconst x ρ hx hR hG

theorem xe2DecideL0_ok : UOK xe2DecideL0 := fun e ans h _ _ ↦ xe2DecideL0_spec e ans h

/-- **`xe2DecideL` is a correct decider** (`UOK`). -/
theorem xe2DecideL_ok : UOK xe2DecideL := padKRun_ok xe2DecideL0 xe2DecideL0_ok (-1)

theorem xe2DecideL_spec (e : UE) (ans : Bool) (h : xe2DecideL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  xe2DecideL_ok e ans h Kc E hC hconst x ρ hx hR hG

end SoundnessL

end Uni
