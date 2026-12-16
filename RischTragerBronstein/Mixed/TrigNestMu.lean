import RischTragerBronstein.Mixed.TrigNest
import RischTragerBronstein.Mixed.UnifiedShiftD
import RischTragerBronstein.Mixed.RatFuncCRoots

/-!
# Nested sines and cosines with constant offsets: a transcendental constant `μ = exp(i η)` (a136)

`exp(sin(x + 1)) cos x`, `cos(sin(x + 1)) sin x`, `sin(cos x) cos(x + 2)`: the linear arguments of
the sines and cosines are `k β x + n η` (`k`, `n` integers, `η` the rational gcd of the offsets),
read with `exp(i(k β x + n η)) = μⁿ τᵏ`, `τ = exp(i β x)`, `μ = exp(i η)` (the node `US.mu η`),
also inside the arguments of the nested functions (`exp(i sin(x + 1)) = exp((μτ − 1/(μτ))/2)`).
`Realizes` says only that `μ` is a non-zero constant, and the answer depends on it
(`exp(sin(x + 1)) cos x` is elementary exactly when `sin 1 = 0`). When `μ` is transcendental over
`ℚ` — for the functions themselves `exp(i η)` is transcendental for rational `η ≠ 0` by the
theorem of Lindemann–Weierstrass (Hermite–Lindemann), a hypothesis of the theorem, not an axiom —
`ℚ(i)(μ)` embeds in the constants (`sh_embed`), and the deciders of `Mixed/TrigNest.lean` run over
the computable field `RFC.RatFuncC (NFC.NF (k² + 1))` instead of `ℚ(i)`:

* `tmFor1` (`tmFor1_spec`): the variable `v = exp(i β x)` with `D = (α v)⁻¹ d/dx`, one more
  exponential `exp(p x + R(v))`, `R` over `ℚ(i)(μ)`: the shape `hexpPrim` over `ℚ(i)(μ)(v)(θ)`;
* `tmFor2` (`tmFor2_spec`): two more exponentials, `x` only inside the nodes: the shape `hexpHexp`
  under the logarithm `θ = α x` (`Tower.decide3_hexpHexp_log`);
* **`tmDecide_ok : UOKS η (tmDecide η)`**, `tmDecide_spec`.

The readings of the rational functions of `v` (`ratKvG`, `linXRG`) and the trees (`toMEθG`,
`toMEvG`) take the constant nodes from a table (`lookKM`, `lookAM`), so that they hold for any
field of constants.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace UE

section Defs

variable {R : Type} [Field R] [DecidableEq R]

/-- A rational function of `v` (the value of the node `nv`) over `R`; the constant nodes read by
`look`; no `x` outside `nv`. -/
def ratKvG (look : UE → Option R) (nv : UE) : UE → Option (CPoly R × CPoly R)
  | .x => none
  | .cst q => some ([((q : ℚ) : R)], [1])
  | .add a b =>
    (ratKvG look nv a).bind fun p ↦ (ratKvG look nv b).bind fun q ↦
      some (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .mul a b =>
    (ratKvG look nv a).bind fun p ↦ (ratKvG look nv b).bind fun q ↦
      some (CPoly.mul p.1 q.1, CPoly.mul p.2 q.2)
  | .neg a => (ratKvG look nv a).bind fun p ↦ some (CPoly.neg p.1, p.2)
  | .inv a => (ratKvG look nv a).bind fun p ↦
      some (if isZero p.1 then ([], [1]) else (p.2, p.1))
  | .root n a => (look (.root n a)).map fun r ↦ ([r], [1])
  | .exp a => if UE.exp a = nv then some ([0, 1], [1]) else (look (.exp a)).map fun r ↦ ([r], [1])
  | .log _ => none
  | .atan _ => none

/-- A summand of `p x + R(v)`: a polynomial of degree at most one in `x` over `ℚ`, or a
rational function of `v` over `R`. -/
def linLeafG (look : UE → Option R) (nv e : UE) : Option (ℚ × CPoly R × CPoly R) :=
  match polyOf e with
  | some p =>
    if (trim p).length ≤ 2 then
      some ((trim p).getD 1 0, [(((trim p).getD 0 0 : ℚ) : R)], [1])
    else none
  | none => (ratKvG look nv e).map fun p ↦ (0, p.1, p.2)

/-- `p x + R(v)`, summand by summand. -/
def linXRG (look : UE → Option R) (nv : UE) : UE → Option (ℚ × CPoly R × CPoly R)
  | .add a b =>
    (linXRG look nv a).bind fun r₁ ↦ (linXRG look nv b).map fun r₂ ↦
      (r₁.1 + r₂.1, CPoly.add (CPoly.mul r₁.2.1 r₂.2.2) (CPoly.mul r₂.2.1 r₁.2.2),
        CPoly.mul r₁.2.2 r₂.2.2)
  | e => linLeafG look nv e

end Defs

/-- The tree over the atoms `0 ↦ nv`, `1 ↦ θ = α x`, `2 ↦ n₁`, the constant nodes by `lookA`;
`x` is `θ/α`, `α` given as a tree `aT`. -/
def toMEθG (lookA : UE → Option ℕ) (nv n₁ : UE) (aT : ME) : UE → Option ME
  | .x => some (ME.mul (ME.inv aT) (ME.atom 1))
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEθG lookA nv n₁ aT a).bind fun a' ↦ (toMEθG lookA nv n₁ aT b).bind fun b' ↦
      some (ME.add a' b')
  | .mul a b =>
    (toMEθG lookA nv n₁ aT a).bind fun a' ↦ (toMEθG lookA nv n₁ aT b).bind fun b' ↦
      some (ME.mul a' b')
  | .neg a => (toMEθG lookA nv n₁ aT a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEθG lookA nv n₁ aT a).bind fun a' ↦ some (ME.inv a')
  | .root n a => (lookA (.root n a)).map ME.atom
  | .exp a =>
    if UE.exp a = nv then some (ME.atom 0)
    else if UE.exp a = n₁ then some (ME.atom 2) else (lookA (.exp a)).map ME.atom
  | .log _ => none
  | .atan _ => none

/-- The tree over the atoms `0 ↦ nv`, `1 ↦ n₁`, `2 ↦ n₂`, the constant nodes by `lookA`; no `x`
outside the nodes. -/
def toMEvG (lookA : UE → Option ℕ) (nv n₁ n₂ : UE) : UE → Option ME
  | .x => none
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEvG lookA nv n₁ n₂ a).bind fun a' ↦ (toMEvG lookA nv n₁ n₂ b).bind fun b' ↦
      some (ME.add a' b')
  | .mul a b =>
    (toMEvG lookA nv n₁ n₂ a).bind fun a' ↦ (toMEvG lookA nv n₁ n₂ b).bind fun b' ↦
      some (ME.mul a' b')
  | .neg a => (toMEvG lookA nv n₁ n₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEvG lookA nv n₁ n₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => (lookA (.root n a)).map ME.atom
  | .exp a =>
    if UE.exp a = nv then some (ME.atom 0)
    else if UE.exp a = n₁ then some (ME.atom 1)
    else if UE.exp a = n₂ then some (ME.atom 2)
    else (lookA (.exp a)).map ME.atom
  | .log _ => none
  | .atan _ => none

end UE

/-! ### The data and the checks over `R = ℚ(i)(μ)` -/

section Data

variable {R : Type} [Field R] [DecidableEq R]

/-- The numerator of `η = p/(α v) + (N/D)′`. -/
def tmEtaN (α : R) (p : ℚ) (N D : CPoly R) : CPoly R :=
  CPoly.add (CPoly.smul ((p : ℚ) : R) (CPoly.mul D D))
    (CPoly.mul [0, α] (CPoly.sub (CPoly.mul (CPoly.deriv N) D) (CPoly.mul N (CPoly.deriv D))))

/-- The denominator of `η`: `α v D²`. -/
def tmEtaD (α : R) (D : CPoly R) : CPoly R := CPoly.mul [0, α] (CPoly.mul D D)

/-- The proposal: `η` in lowest terms (not verified; checked by `tmEtaChk`). -/
def tmRed (n d : CPoly R) : CPoly R × CPoly R :=
  let g := trim (egcd n d).1
  if trim g = [] then (n, d) else (trim (divMod n g).1, trim (divMod d g).1)

/-- `Gn/Gd = n/d`: `Gd ≠ 0` and `Gn d = Gd n`. -/
def tmEtaChk (Gn Gd n d : CPoly R) : Bool :=
  !isZero Gd && isZero (CPoly.sub (CPoly.mul Gn d) (CPoly.mul Gd n))

end Data

/-- `α` from the reading: `av = i (c x + c₀)` (`true`) or `c x + c₀` (`false`). -/
def tmAlphaOf (av : UE) : Option (Bool × ℚ) :=
  match av with
  | .mul k u =>
    if k = UT.kap then (polyOf u).bind fun p ↦
      match trim p with
      | [_, c] => if c ≠ 0 then some (true, c) else none
      | _ => none
    else (polyOf av).bind fun p ↦
      match trim p with
      | [_, c] => if c ≠ 0 then some (false, c) else none
      | _ => none
  | _ => (polyOf av).bind fun p ↦
      match trim p with
      | [_, c] => if c ≠ 0 then some (false, c) else none
      | _ => none

/-- The constant atoms: `i ↦ 3`, `μ ↦ 4` (`csKL`: `cs 0 = i`, `cs 1 = μ`). -/
def lookAM (η : ℚ) (s : UE) : Option ℕ :=
  if s = UT.kap then some 3 else if s = US.mu η then some 4 else none

/-- `α` in `ℚ(i)(μ)`. -/
def tmAlphaR (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] :
    Bool × ℚ → RFC.RatFuncC (NFC.NF f)
  | (false, c) => ((c : ℚ) : RFC.RatFuncC (NFC.NF f))
  | (true, c) => ((c : ℚ) : RFC.RatFuncC (NFC.NF f)) * csKL f 0

/-- The shape `hexpPrim` for `θ′ = 1/v` and `η = Gn/Gd`, over `ℚ(i)(μ)`. -/
def tmSp1 {R : Type} [Field R] [DecidableEq R] [CharZero R] (G : CPoly R × CPoly R) :
    Tower.Tower3Spec R :=
  .hexpPrim [1] [0, 1] (CPoly.integrateRational [1] [0, 1]) G.1 G.2
    (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2))

/-- **One more exponential, a transcendental constant `μ = exp(i η)`**: the nodes of `e` are `i`,
`μ`, `v = exp av`, `exp b`, `b = p x + R(v)` with `R` over `ℚ(i)(μ)`; the decision
`Tower.decide3` of the shape `hexpPrim` over `ℚ(i)(μ)(v)` for `φ e`, `φ = (α v)⁻¹`. -/
def tmFor1 (η : ℚ) (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η, .exp av, .exp b] then
      (tmAlphaOf av).bind fun ak ↦
      (polyG (lookKM fI η) av).bind fun pv ↦
      (UE.linXRG (lookKM fI η) (.exp av) b).bind fun r ↦
        match trim pv with
        | [_, α] =>
          let G := tmRed (tmEtaN α r.1 r.2.1 r.2.2) (tmEtaD α r.2.2)
          if decide (α = tmAlphaR fI ak) && tmEtaChk G.1 G.2 (tmEtaN α r.1 r.2.1 r.2.2)
              (tmEtaD α r.2.2) && (tmSp1 G).certs then
            (UE.toMEθG (lookAM η) (.exp av) (.exp b) (tqAT ak) e).map fun t ↦
              Tower.decide3 (tmSp1 G) (csKL fI) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
          else none
        | _ => none
    else none
  else none

/-- **Two more exponentials, `x` only inside the nodes, a transcendental constant `μ`**: the
shape `hexpHexp` over `ℚ(i)(μ)(v)` under the logarithm `α x` of `v`. -/
def tmFor2 (η : ℚ) (av b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η, .exp av, .exp b₁, .exp b₂] then
      (tmAlphaOf av).bind fun ak ↦
      (polyG (lookKM fI η) av).bind fun pv ↦
      (UE.linXRG (lookKM fI η) (.exp av) b₁).bind fun r₁ ↦
      (UE.linXRG (lookKM fI η) (.exp av) b₂).bind fun r₂ ↦
        match trim pv with
        | [_, α] =>
          let G₁ := tmRed (tmEtaN α r₁.1 r₁.2.1 r₁.2.2) (tmEtaD α r₁.2.2)
          let G₂ := tmRed (tmEtaN α r₂.1 r₂.2.1 r₂.2.2) (tmEtaD α r₂.2.2)
          let sp : Tower.Tower3Spec (RFC.RatFuncC (NFC.NF fI)) := .hexpHexp G₁.1 G₁.2
            (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
            (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2))
          if decide (α = tmAlphaR fI ak) &&
              tmEtaChk G₁.1 G₁.2 (tmEtaN α r₁.1 r₁.2.1 r₁.2.2) (tmEtaD α r₁.2.2) &&
              tmEtaChk G₂.1 G₂.2 (tmEtaN α r₂.1 r₂.2.1 r₂.2.2) (tmEtaD α r₂.2.2) &&
              sp.certs then
            (UE.toMEvG (lookAM η) (.exp av) (.exp b₁) (.exp b₂) e).map fun t ↦
              Tower.decide3 sp (csKL fI) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
          else none
        | _ => none
    else none
  else none

/-- The exponential nodes other than `μ`. -/
def tmExps (η : ℚ) (e : UE) : List UE := (expNodes e).filter fun s ↦ !decide (s = US.mu η)

/-- **The exponential nodes as the variable, in turn**, beside `i` and `μ = exp(i η)`. -/
def tmDecide (η : ℚ) (e : UE) : Option Bool :=
  match tmExps η e with
  | [.exp a, .exp b] => firstAns [tmFor1 η a b e, tmFor1 η b a e]
  | [.exp a, .exp b, .exp c] => firstAns [tmFor2 η a b c e, tmFor2 η b a c e, tmFor2 η c a b e]
  | _ => none


/-! ### Semantics -/

namespace UE

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
  {R : Type} [Field R] [DecidableEq R] (look : UE → Option R) (nv : UE) (ι : R →+* E)
  (hl : ∀ s r, look s = some r → ι r = ρ s)
  (hP : ∀ q : CPoly R, isZero q = false → eval₂ ι (ρ nv) (toPoly q) ≠ 0)

include hl hP in
lemma ratKvG_val :
    ∀ (a : UE) (p : CPoly R × CPoly R), ratKvG look nv a = some p →
      isZero p.2 = false ∧
        val x ρ a = eval₂ ι (ρ nv) (toPoly p.1) / eval₂ ι (ρ nv) (toPoly p.2)
  | .x, p, h => by cases h
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    refine ⟨tqIsZeroOne, ?_⟩
    simp [val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvG_val a p₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ratKvG_val b p₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    have hd₁ := hP _ hz₁
    have hd₂ := hP _ hz₂
    rw [val, hv₁, hv₂]
    simp only [toPoly_add, toPoly_mul, eval₂_add, eval₂_mul]
    field_simp
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvG_val a p₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ratKvG_val b p₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    rw [val, hv₁, hv₂]
    simp only [toPoly_mul, eval₂_mul]
    rw [div_mul_div_comm]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvG_val a p₁ h₁
    refine ⟨hz₁, ?_⟩
    rw [val, hv₁]
    simp only [toPoly_neg, eval₂_neg, neg_div]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hz₁, hv₁⟩ := ratKvG_val a p₁ h₁
    by_cases hz : isZero p₁.1 = true
    · rw [if_pos hz]
      refine ⟨tqIsZeroOne, ?_⟩
      rw [val, hv₁, (isZero_iff _).mp hz]
      simp [CPoly.toPoly]
    · rw [if_neg hz]
      refine ⟨Bool.eq_false_iff.mpr hz, ?_⟩
      rw [val, hv₁, inv_div]
  | .root n a, p, h => by
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨tqIsZeroOne, ?_⟩
    rw [val, ← hl _ r hr]
    simp [CPoly.toPoly]
  | .exp a, p, h => by
    by_cases ha : UE.exp a = nv
    · rw [ratKvG, if_pos ha] at h
      obtain rfl := Option.some.inj h
      refine ⟨tqIsZeroOne, ?_⟩
      simp [val, CPoly.toPoly, ha]
    · rw [ratKvG, if_neg ha] at h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨tqIsZeroOne, ?_⟩
      rw [val, ← hl _ r hr]
      simp [CPoly.toPoly]
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

include hl hP in
lemma linLeafG_val (a : UE) (r : ℚ × CPoly R × CPoly R) (h : linLeafG look nv a = some r) :
    isZero r.2.2 = false ∧ val x ρ a = (r.1 : E) * x +
      eval₂ ι (ρ nv) (toPoly r.2.1) / eval₂ ι (ρ nv) (toPoly r.2.2) := by
  unfold linLeafG at h
  rcases hp : polyOf a with _ | p
  · rw [hp] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz, hv⟩ := ratKvG_val x ρ look nv ι hl hP a q hq
    exact ⟨hz, by rw [hv]; simp⟩
  · rw [hp] at h
    dsimp only at h
    split_ifs at h with hl'
    obtain rfl := Option.some.inj h
    refine ⟨tqIsZeroOne, ?_⟩
    rw [polyOf_val x ρ a p hp]
    have hP' : P x p = P x (trim p) := by simp only [P, toPoly_trim]
    rw [hP']
    have key : ∀ l : CPoly ℚ, l.length ≤ 2 →
        P x l = ((l.getD 1 0 : ℚ) : E) * x + (l.getD 0 0 : E) := by
      intro l hl''
      match l, hl'' with
      | [], _ => simp [P, CPoly.toPoly]
      | [c], _ => simp [P, CPoly.toPoly]
      | [c, d], _ => simp [P, CPoly.toPoly]; ring
    rw [key _ hl']
    simp [CPoly.toPoly]

include hl hP in
lemma linXRG_val :
    ∀ (a : UE) (r : ℚ × CPoly R × CPoly R), linXRG look nv a = some r →
      isZero r.2.2 = false ∧ val x ρ a = (r.1 : E) * x +
        eval₂ ι (ρ nv) (toPoly r.2.1) / eval₂ ι (ρ nv) (toPoly r.2.2) := by
  intro a
  induction a with
  | add a b iha ihb =>
    intro r h
    obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hz₁, hv₁⟩ := iha r₁ h₁
    obtain ⟨hz₂, hv₂⟩ := ihb r₂ h₂
    refine ⟨tqIsZeroMul _ _ hz₁ hz₂, ?_⟩
    have hd₁ := hP _ hz₁
    have hd₂ := hP _ hz₂
    rw [val, hv₁, hv₂]
    simp only [toPoly_add, toPoly_mul, eval₂_add, eval₂_mul, Rat.cast_add]
    field_simp
    ring
  | x => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | cst q => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | mul a b _ _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | neg a _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | inv a _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | root k a _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | exp a _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | log a _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h
  | atan a _ => exact fun r h ↦ linLeafG_val x ρ look nv ι hl hP _ r h

end Val

section ValT

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma toMEθG_val (lookA : UE → Option ℕ) (nv n₁ : UE) (aT : ME) (g : ℕ → E) (a : E)
    (ha : aT.ev g = a) (h0 : g 0 = ρ nv) (h1 : g 1 = a * x) (h2 : g 2 = ρ n₁)
    (hA : ∀ s n, lookA s = some n → g n = ρ s) (ha0 : a ≠ 0) :
    ∀ (e : UE) (t : ME), toMEθG lookA nv n₁ aT e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    rw [ME.ev, ME.ev, ME.ev, ha, h1, UE.val]
    field_simp
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθG_val lookA nv n₁ aT g a ha h0 h1 h2 hA ha0 a' a'' h₁,
      toMEθG_val lookA nv n₁ aT g a ha h0 h1 h2 hA ha0 b b' h₂]
  | .mul a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθG_val lookA nv n₁ aT g a ha h0 h1 h2 hA ha0 a' a'' h₁,
      toMEθG_val lookA nv n₁ aT g a ha h0 h1 h2 hA ha0 b b' h₂]
  | .neg a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθG_val lookA nv n₁ aT g a ha h0 h1 h2 hA ha0 a' a'' h₁]
  | .inv a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEθG_val lookA nv n₁ aT g a ha h0 h1 h2 hA ha0 a' a'' h₁]
  | .root n a', t, h => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ME.ev, hA _ m hm]
    rfl
  | .exp a', t, h => by
    by_cases hv : UE.exp a' = nv
    · rw [toMEθG, if_pos hv] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hv, h0]
    · rw [toMEθG, if_neg hv] at h
      by_cases h1' : UE.exp a' = n₁
      · rw [if_pos h1'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, UE.val, h1', h2]
      · rw [if_neg h1'] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ME.ev, hA _ m hm]
        rfl
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

lemma toMEvG_val (lookA : UE → Option ℕ) (nv n₁ n₂ : UE) (g : ℕ → E)
    (h0 : g 0 = ρ nv) (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂)
    (hA : ∀ s n, lookA s = some n → g n = ρ s) :
    ∀ (e : UE) (t : ME), toMEvG lookA nv n₁ n₂ e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by cases h
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvG_val lookA nv n₁ n₂ g h0 h1 h2 hA a' a'' h₁,
      toMEvG_val lookA nv n₁ n₂ g h0 h1 h2 hA b b' h₂]
  | .mul a' b, t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvG_val lookA nv n₁ n₂ g h0 h1 h2 hA a' a'' h₁,
      toMEvG_val lookA nv n₁ n₂ g h0 h1 h2 hA b b' h₂]
  | .neg a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvG_val lookA nv n₁ n₂ g h0 h1 h2 hA a' a'' h₁]
  | .inv a', t, h => by
    obtain ⟨a'', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEvG_val lookA nv n₁ n₂ g h0 h1 h2 hA a' a'' h₁]
  | .root n a', t, h => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ME.ev, hA _ m hm]
    rfl
  | .exp a', t, h => by
    by_cases hv : UE.exp a' = nv
    · rw [toMEvG, if_pos hv] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hv, h0]
    · rw [toMEvG, if_neg hv] at h
      by_cases h1' : UE.exp a' = n₁
      · rw [if_pos h1'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, UE.val, h1', h1]
      · rw [if_neg h1'] at h
        by_cases h2' : UE.exp a' = n₂
        · rw [if_pos h2'] at h
          obtain rfl := Option.some.inj h
          rw [ME.ev, UE.val, h2', h2]
        · rw [if_neg h2'] at h
          obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [ME.ev, hA _ m hm]
          rfl
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

end ValT

end UE

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A non-zero polynomial over a field of constants does not vanish at a non-constant
element** (the proof of `nf_eval_ne_zero` for any field). -/
lemma rf_eval_ne_zero (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) {R : Type} [Field R]
    [DecidableEq R] (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (V : E)
    (hV : V′ ≠ 0) (q : CPoly R) (hq : isZero q = false) :
    eval₂ ι V (toPoly q) ≠ 0 := by
  classical
  have htr : Transcendental Kc V := transcendental_of_deriv_ne_zero hC hV
  have hinj : Function.Injective (algebraMap Kc E) := (algebraMap Kc E).injective
  let ψf : R → Kc := fun r ↦ Classical.choose (hconst (ι r) (hι r))
  have hψ : ∀ r, algebraMap Kc E (ψf r) = ι r := fun r ↦ Classical.choose_spec (hconst (ι r) (hι r))
  let ψ : R →+* Kc :=
    { toFun := ψf
      map_one' := hinj (by rw [hψ, map_one, map_one])
      map_mul' := fun a b ↦ hinj (by rw [hψ, map_mul, map_mul, hψ, hψ])
      map_zero' := hinj (by rw [hψ, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [hψ, map_add, map_add, hψ, hψ]) }
  have hcomp : (algebraMap Kc E).comp ψ = ι := RingHom.ext fun r ↦ hψ r
  intro h0
  have h1 : aeval V ((toPoly q).map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have h2 := transcendental_iff_injective.mp htr (h1.trans (map_zero _).symm)
  have h3 : toPoly q = 0 :=
    Polynomial.map_injective ψ ψ.injective (by rw [h2, Polynomial.map_zero])
  rw [← isZero_iff] at h3
  rw [h3] at hq
  cases hq

lemma tmAlphaOf_ne (av : UE) (k : Bool) (c : ℚ) (h : tmAlphaOf av = some (k, c)) : c ≠ 0 := by
  unfold tmAlphaOf at h
  split at h
  · split_ifs at h
    · obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split_ifs at h with hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hc
      · cases h
    · obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split_ifs at h with hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hc
      · cases h
  · obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · split_ifs at h with hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hc
    · cases h

/-- The common part of the two proofs: `ℚ(i)(μ)` in the constants, `α`, the variable. -/
lemma tm_common [Fact (Irreducible (toPoly fI))] (η : ℚ) (e av : UE) (ak : Bool × ℚ)
    (hak : tmAlphaOf av = some ak) (pv : CPoly (RFC.RatFuncC (NFC.NF fI)))
    (hpv : polyG (lookKM fI η) av = some pv) (β α : RFC.RatFuncC (NFC.NF fI))
    (htrimv : trim pv = [β, α]) (hαe : α = tmAlphaR fI ak)
    (hκm : UT.kap ∈ e.nodes) (hμm : US.mu η ∈ e.nodes) (hvm : UE.exp av ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ∃ ι : RFC.RatFuncC (NFC.NF fI) →+* E, (∀ r, (ι r)′ = 0) ∧
      (∀ s r, lookKM fI η s = some r → ι r = ρ s) ∧ ι (csKL fI 0) = ρ UT.kap ∧
      ι (csKL fI 1) = ρ (US.mu η) ∧ (ρ UT.kap)′ = 0 ∧ (ρ (US.mu η))′ = 0 ∧
      ι α ≠ 0 ∧ (∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT ak).ev g = ι α) ∧
      (ρ (.exp av))′ = ι α * ρ (.exp av) ∧ ρ (.exp av) ≠ 0 ∧
      (∀ q : CPoly (RFC.RatFuncC (NFC.NF fI)), isZero q = false →
        eval₂ ι (ρ (.exp av)) (toPoly q) ≠ 0) := by
  obtain ⟨ι, hιc, hl, hικ, hιμ, hκ', hμ'⟩ := sh_embed η e hκm hμm x ρ hR hμ
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ0 : ρ UT.kap ≠ 0 := by
    intro h0
    rw [h0] at hκn
    norm_num at hκn
  obtain ⟨k, c⟩ := ak
  have hc0 := tmAlphaOf_ne av k c hak
  have haT : ∀ g : ℕ → E, g 3 = ρ UT.kap → (tqAT (k, c)).ev g = ι α := by
    intro g hg3
    rw [hαe]
    cases k
    · rw [tmAlphaR, map_ratCast]
      rfl
    · rw [tmAlphaR, map_mul, map_ratCast, hικ]
      show ((c : ℚ) : E) * g 3 = _
      rw [hg3]
  have ha0 : ι α ≠ 0 := by
    rw [hαe]
    cases k
    · rw [tmAlphaR, map_ratCast]
      exact Rat.cast_ne_zero.mpr hc0
    · rw [tmAlphaR, map_mul, map_ratCast, hικ]
      exact mul_ne_zero (Rat.cast_ne_zero.mpr hc0) hκ0
  have hV := hR.2.1 av hvm
  have hvd : (UE.val x ρ av)′ = ι α := by
    rw [polyG_val x ρ _ ι hl av pv hpv, deriv_eval₂_const ι hιc x hx,
      ← toPoly_trim pv, htrimv]
    simp [CPoly.toPoly]
  have hV1 : (ρ (.exp av))′ = ι α * ρ (.exp av) := by rw [hV.1, hvd]
  have hVd0 : (ρ (.exp av))′ ≠ 0 := by rw [hV1]; exact mul_ne_zero ha0 hV.2
  exact ⟨ι, hιc, hl, hικ, hιμ, hκ', hμ', ha0, haT, hV1, hV.2,
    fun q hq ↦ rf_eval_ne_zero hC hconst ι hιc _ hVd0 q hq⟩

/-- The constant atoms of the trees. -/
lemma lookAM_env [Fact (Irreducible (toPoly fI))] (η : ℚ) (ρ : UE → E)
    (ι : RFC.RatFuncC (NFC.NF fI) →+* E) (hικ : ι (csKL fI 0) = ρ UT.kap)
    (hιμ : ι (csKL fI 1) = ρ (US.mu η)) (g : ℕ → E) (h3 : g 3 = ι (csKL fI 0))
    (h4 : g 4 = ι (csKL fI 1)) :
    ∀ s n, lookAM η s = some n → g n = ρ s := by
  intro s n hs
  unfold lookAM at hs
  split_ifs at hs with h1 h2
  · obtain rfl := Option.some.inj hs
    rw [h3, hικ, h1]
  · obtain rfl := Option.some.inj hs
    rw [h4, hιμ, h2]

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, `ℚ(i)(μ)` as a field of constants
theorem tmFor1_spec (η : ℚ) (av b e : UE) (ans : Bool) (h : tmFor1 η av b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tmFor1 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    dsimp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hαe, hη⟩, hcert⟩ := hchk
    set G := tmRed (tmEtaN α r.1 r.2.1 r.2.2) (tmEtaD α r.2.2) with hGdef
    obtain ⟨ι, hιc, hl, hικ, hιμ, hκ', hμ', ha0, haT, hV1, hV0, hP⟩ :=
      tm_common η e av ak hak pv hpv β α htrimv hαe (hmem _ (by simp)) (hmem _ (by simp))
        (hmem _ (by simp)) hC hconst x ρ hx hR hμ
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    rw [← hadef] at ha0 haT hV1
    have hT := hR.2.1 b (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV1 hV0 hP
    obtain ⟨hD0, hbv⟩ := UE.linXRG_val x ρ (lookKM fI η) (.exp av) ι hl
      (by rw [← hVdef]; exact hP) b r hr
    rw [← hVdef] at hbv
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = eval₂ ι V (toPoly ([1] : CPoly (RFC.RatFuncC (NFC.NF fI)))) /
        eval₂ ι V (toPoly ([0, 1] : CPoly (RFC.RatFuncC (NFC.NF fI)))) := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      simp [CPoly.toPoly]
      field_simp
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    have hθ0 : θ ≠ 0 := by rw [hθdef]; exact mul_ne_zero ha0 hx0
    have hdP : ∀ P : (RFC.RatFuncC (NFC.NF fI))[X], (rescale dE φ).deriv (eval₂ ι V P) =
        eval₂ ι V (derivative P) := fun P ↦
      @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu P
    have hDb : (rescale dE φ).deriv (UE.val x ρ b) = eval₂ ι V (toPoly G.1) /
        eval₂ ι V (toPoly G.2) := by
      simp only [tmEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
      obtain ⟨hGd, hcross⟩ := hη
      have hGd' := hP _ hGd
      have hDd := hP _ hD0
      have h0 := (isZero_iff _).mp hcross
      have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tmEtaD α r.2.2)) =
          eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tmEtaN α r.1 r.2.1 r.2.2)) := by
        have := congrArg (eval₂ ι V) h0
        simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
        exact sub_eq_zero.mp this
      simp only [tmEtaD, tmEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
        eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
      have hlin : eval₂ ι V (toPoly ([0, α] : CPoly (RFC.RatFuncC (NFC.NF fI)))) = a * V := by
        rw [toPoly_cons, toPoly_cons, toPoly_nil]
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, map_zero, mul_zero,
          add_zero, zero_add, hadef]
        ring
      rw [hlin] at hc
      rw [hbv, map_add, Derivation.leibniz, Derivation.leibniz_div, hdP, hdP]
      have hcx : (rescale dE φ).deriv (((r.1 : ℚ) : E)) = 0 := by
        rw [hd, deriv_ratCast_L, mul_zero]
      rw [hcx, hd x, hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
      linear_combination (-1 : E) * hc
    have hT1 : (rescale dE φ).deriv (ρ (.exp b)) =
        eval₂ ι V (toPoly G.1) / eval₂ ι V (toPoly G.2) * ρ (.exp b) := by
      rw [← hDb, hd, hd, hT.1]
      ring
    have gen : ∀ z : E, z ∈ @Subfield.closure E _ (({V, θ, ρ (.exp b)} : Set E) ∪
        {c : E | (rescale dE φ).deriv c = 0}) := by
      intro z
      have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
          insert x (ρ '' {s | s ∈ e.nodes})) := hG z
      refine Subfield.closure_le.mpr ?_ hz
      have hcst : ∀ k : Kc, algebraMap Kc E k ∈ @Subfield.closure E _
          (({V, θ, ρ (.exp b)} : Set E) ∪ {c : E | (rescale dE φ).deriv c = 0}) :=
        fun k ↦ Subfield.subset_closure (Or.inr (by
          show (rescale dE φ).deriv (algebraMap Kc E k) = 0
          rw [hd, deriv_algebraMap, hC, map_zero, mul_zero]))
      rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
      · exact hcst k
      · have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (hcst k) (Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact hcst k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · obtain ⟨k, hk⟩ := hconst _ hμ'
            rw [← hk]
            exact hcst k
          · rcases List.mem_cons.mp h3 with rfl | h4
            · rw [← hVdef]
              exact Subfield.subset_closure (Or.inl (Or.inl rfl))
            · rw [List.mem_singleton.mp h4]
              exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
    letI : Differential (RFC.RatFuncC (NFC.NF fI)) := ⟨0⟩
    have key := @Tower.decide3_hexpPrim_spec (RFC.RatFuncC (NFC.NF fI)) _ _ _ _ _ _ E _
      (rescale dE φ) (fun _ ↦ rfl) [1] [0, 1] (CPoly.integrateRational [1] [0, 1]) G.1 G.2
      (CPoly.findMu (CPoly.simplePart G.2) (CPoly.residuePolyW G.1 G.2)) hcert ι V θ
      (ρ (.exp b)) hιc' hu hθ hT1 hθ0 hT.2 gen (csKL fI)
      (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
    have hA := lookAM_env η ρ ι hικ hιμ (Tower.envEE ι V θ (ρ (.exp b)) (csKL fI)) rfl rfl
    have htv := UE.toMEθG_val x ρ (lookAM η) (.exp av) (.exp b) (tqAT ak)
      (Tower.envEE ι V θ (ρ (.exp b)) (csKL fI)) a
      (haT _ (by show ι (csKL fI 0) = _; exact hικ)) hVdef hθdef rfl hA ha0 e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t).ev
        (Tower.envEE ι V θ (ρ (.exp b)) (csKL fI)) = φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (csKL fI 0) = _; exact hικ), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

set_option maxHeartbeats 6400000 in
-- the rescaled derivation, `ℚ(i)(μ)` as a field of constants, the logarithm of the variable
theorem tmFor2_spec (η : ℚ) (av b₁ b₂ e : UE) (ans : Bool) (h : tmFor2 η av b₁ b₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tmFor2 at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ak, hak, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pv, hpv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₂, hr₂, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i β α htrimv
    dsimp only at h
    split_ifs at h with hchk
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hαe, hη₁⟩, hη₂⟩, hcert⟩ := hchk
    set G₁ := tmRed (tmEtaN α r₁.1 r₁.2.1 r₁.2.2) (tmEtaD α r₁.2.2) with hG₁def
    set G₂ := tmRed (tmEtaN α r₂.1 r₂.2.1 r₂.2.2) (tmEtaD α r₂.2.2) with hG₂def
    obtain ⟨ι, hιc, hl, hικ, hιμ, hκ', hμ', ha0, haT, hV1, hV0, hP⟩ :=
      tm_common η e av ak hak pv hpv β α htrimv hαe (hmem _ (by simp)) (hmem _ (by simp))
        (hmem _ (by simp)) hC hconst x ρ hx hR hμ
    obtain ⟨a, hadef⟩ : ∃ a : E, a = ι α := ⟨_, rfl⟩
    rw [← hadef] at ha0 haT hV1
    have hT₁ := hR.2.1 b₁ (hmem _ (by simp))
    have hT₂ := hR.2.1 b₂ (hmem _ (by simp))
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = ρ (.exp av) := ⟨_, rfl⟩
    rw [← hVdef] at hV1 hV0 hP
    obtain ⟨hD₁, hbv₁⟩ := UE.linXRG_val x ρ (lookKM fI η) (.exp av) ι hl
      (by rw [← hVdef]; exact hP) b₁ r₁ hr₁
    obtain ⟨hD₂, hbv₂⟩ := UE.linXRG_val x ρ (lookKM fI η) (.exp av) ι hl
      (by rw [← hVdef]; exact hP) b₂ r₂ hr₂
    rw [← hVdef] at hbv₁ hbv₂
    obtain ⟨φ, hφdef⟩ : ∃ φ : E, φ = (a * V)⁻¹ := ⟨_, rfl⟩
    have hφ0 : φ ≠ 0 := by rw [hφdef]; exact inv_ne_zero (mul_ne_zero ha0 hV0)
    have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun z ↦ rfl
    have hDA' : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
      @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
        change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
        rw [show dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′) from deriv_algebraMap k,
          hC k, map_zero, mul_zero])
    have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 →
        z ∈ Set.range (algebraMap Kc E) := fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
    have hu : (rescale dE φ).deriv V = 1 := by
      rw [hd, hV1, hφdef, inv_mul_cancel₀ (mul_ne_zero ha0 hV0)]
    have hιc' : ∀ r, (rescale dE φ).deriv (ι r) = 0 := fun r ↦ by
      rw [hd, hιc, mul_zero]
    obtain ⟨θ, hθdef⟩ : ∃ θ : E, θ = a * x := ⟨_, rfl⟩
    have ha' : a′ = 0 := by rw [hadef]; exact hιc α
    have hθ : (rescale dE φ).deriv θ = V⁻¹ := by
      rw [hd, hθdef, Derivation.leibniz, ha', hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
    have hdP : ∀ P : (RFC.RatFuncC (NFC.NF fI))[X], (rescale dE φ).deriv (eval₂ ι V P) =
        eval₂ ι V (derivative P) := fun P ↦
      @deriv_eval₂_const _ E _ _ (rescale dE φ) ι hιc' V hu P
    have hDbG : ∀ (r : ℚ × CPoly (RFC.RatFuncC (NFC.NF fI)) × CPoly (RFC.RatFuncC (NFC.NF fI)))
        (w : E) (G : CPoly (RFC.RatFuncC (NFC.NF fI)) × CPoly (RFC.RatFuncC (NFC.NF fI))),
        isZero r.2.2 = false →
        w = (r.1 : E) * x + eval₂ ι V (toPoly r.2.1) / eval₂ ι V (toPoly r.2.2) →
        tmEtaChk G.1 G.2 (tmEtaN α r.1 r.2.1 r.2.2) (tmEtaD α r.2.2) = true →
        (rescale dE φ).deriv w = eval₂ ι V (toPoly G.1) / eval₂ ι V (toPoly G.2) := by
      intro r w G hD0 hbv hη
      simp only [tmEtaChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
      obtain ⟨hGd, hcross⟩ := hη
      have hGd' := hP _ hGd
      have hDd := hP _ hD0
      have h0 := (isZero_iff _).mp hcross
      have hc : eval₂ ι V (toPoly G.1) * eval₂ ι V (toPoly (tmEtaD α r.2.2)) =
          eval₂ ι V (toPoly G.2) * eval₂ ι V (toPoly (tmEtaN α r.1 r.2.1 r.2.2)) := by
        have := congrArg (eval₂ ι V) h0
        simp only [toPoly_sub, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_zero] at this
        exact sub_eq_zero.mp this
      simp only [tmEtaD, tmEtaN, toPoly_mul, toPoly_add, toPoly_smul, toPoly_sub, toPoly_deriv,
        eval₂_mul, eval₂_add, eval₂_sub, eval₂_C, map_ratCast] at hc
      have hlin : eval₂ ι V (toPoly ([0, α] : CPoly (RFC.RatFuncC (NFC.NF fI)))) = a * V := by
        rw [toPoly_cons, toPoly_cons, toPoly_nil]
        simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, map_zero, mul_zero,
          add_zero, zero_add, hadef]
        ring
      rw [hlin] at hc
      rw [hbv, map_add, Derivation.leibniz, Derivation.leibniz_div, hdP, hdP]
      have hcx : (rescale dE φ).deriv (((r.1 : ℚ) : E)) = 0 := by
        rw [hd, deriv_ratCast_L, mul_zero]
      rw [hcx, hd x, hx, hφdef]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
      field_simp
      linear_combination (-1 : E) * hc
    have hT1 : (rescale dE φ).deriv (ρ (.exp b₁)) =
        eval₂ ι V (toPoly G₁.1) / eval₂ ι V (toPoly G₁.2) * ρ (.exp b₁) := by
      rw [← hDbG r₁ _ G₁ hD₁ hbv₁ hη₁, hd, hd, hT₁.1]
      ring
    have hT2 : (rescale dE φ).deriv (ρ (.exp b₂)) =
        eval₂ ι V (toPoly G₂.1) / eval₂ ι V (toPoly G₂.2) * ρ (.exp b₂) := by
      rw [← hDbG r₂ _ G₂ hD₂ hbv₂ hη₂, hd, hd, hT₂.1]
      ring
    have gen : ∀ z : E, z ∈ adjoin Kc
        (insert θ ({V, ρ (.exp b₁), ρ (.exp b₂)} : Set E)) := fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · have hθm : θ ∈ adjoin Kc (insert θ ({V, ρ (.exp b₁), ρ (.exp b₂)} : Set E)) :=
          subset_adjoin Kc _ (Or.inl rfl)
        have hxe : w = a⁻¹ * θ := by rw [hθdef]; field_simp
        rw [hxe]
        obtain ⟨k, hk⟩ := hconst _ (show (a⁻¹)′ = 0 by rw [Derivation.leibniz_inv, ha', smul_zero])
        rw [← hk]
        exact mul_mem (IntermediateField.algebraMap_mem _ k) hθm
      · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
        · obtain ⟨k, hk⟩ := hconst _ hκ'
          rw [← hk]
          exact IntermediateField.algebraMap_mem _ k
        · rcases List.mem_cons.mp h2 with rfl | h3
          · obtain ⟨k, hk⟩ := hconst _ hμ'
            rw [← hk]
            exact IntermediateField.algebraMap_mem _ k
          · rcases List.mem_cons.mp h3 with rfl | h4
            · rw [← hVdef]
              exact subset_adjoin Kc _ (Or.inr (Or.inl rfl))
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inl rfl)))
              · rw [List.mem_singleton.mp h5]
                exact subset_adjoin Kc _ (Or.inr (Or.inr (Or.inr rfl)))
    letI : Differential (RFC.RatFuncC (NFC.NF fI)) := ⟨0⟩
    have key := Tower.decide3_hexpHexp_log (R := RFC.RatFuncC (NFC.NF fI)) (Kc := Kc) (E := E)
      (dE := rescale dE φ) (hDA := hDA') (fun _ ↦ rfl) G₁.1 G₁.2
      (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
      (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2)) hcert
      hC hconst' ι V (ρ (.exp b₁)) (ρ (.exp b₂)) θ hιc' hu hT1 hT2 hT₁.2 hT₂.2 hθ gen
      (csKL fI) (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t)
    have hA := lookAM_env η ρ ι hικ hιμ
      (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) (csKL fI)) rfl rfl
    have htv := UE.toMEvG_val x ρ (lookAM η) (.exp av) (.exp b₁) (.exp b₂)
      (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) (csKL fI)) hVdef rfl rfl hA e t ht
    have hval : (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t).ev
        (Tower.envEE ι V (ρ (.exp b₁)) (ρ (.exp b₂)) (csKL fI)) =
        φ * UE.val x ρ e := by
      rw [ME.ev, ME.ev, ME.ev, htv, haT _ (by show ι (csKL fI 0) = _; exact hικ), hφdef]
      rfl
    rw [hval] at key
    have hres := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
    exact ⟨fun h1 ↦ hres.mp (key.mpr h1), fun h1 ↦ key.mp (hres.mpr h1)⟩
  · cases h

end Spec

/-- **`tmDecide` is correct** in every realization in which `μ = exp(i η)` is transcendental
over `ℚ` (`UOKS`). -/
theorem tmDecide_ok (η : ℚ) : UOKS η (tmDecide η) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hμ
  unfold tmDecide at h
  split at h
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> exact tmFor1_spec η _ _ e ans h1.symm hC hconst x ρ hx hR hG hμ
  · have hm := firstAns_mem _ ans h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 <;>
      exact tmFor2_spec η _ _ _ e ans h1.symm hC hconst x ρ hx hR hG hμ
  · cases h

/-- **`tmDecide`, the statement**: in every differential field generated over its constants by
`x` and values realizing the nodes of `e`, `μ = exp(i η)` transcendental over `ℚ`. -/
theorem tmDecide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (η : ℚ) (e : UE) (ans : Bool) (h : tmDecide η e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  tmDecide_ok η e ans h Kc E hC hconst x ρ hx hR hG hμ

end Uni
