import RischTragerBronstein.Computable.SubstTree
import RischTragerBronstein.Computable.RatFuncC
import RischTragerBronstein.Algebraic.NFInstances
import RischTragerBronstein.Computable.Tree3Kinds
import RischTragerBronstein.Computable.PrimTree
import RischTragerBronstein.Mixed.Unified
import RischTragerBronstein.Computable.ExpExpTree
import RischTragerBronstein.Computable.KronCert
import RischTragerBronstein.Computable.NFK
import RischTragerBronstein.Algebraic.NFRatTest
import RischTragerBronstein.Rational.IntegrableIn

/-!
# An algebraic constant and one exponential, under the one statement

An expression whose nodes are a root of a rational number, `κ = root n (cst c)`, and one
exponential `τ = exp(arg)`, `arg` a polynomial in `x` over `ℚ(κ)`, is a rational expression in
`x`, `κ`, `τ`: it is decided in `ℚ(κ)(x)(τ)` by `Tower.decideExp` over the number field
`ℚ[k]/(f)`, `f` an irreducible factor of `kⁿ − c` (`decideExp_spec`). In a field in which the
nodes are realized, `κ` is a root of one of the factors: `runExpK` decides for each factor of a
given factorisation and answers when the answers agree.

With `κ = √−1` and `τ = exp(κ a)` this is the class of the rational expressions in `x`,
`sin a`, `cos a` read as `(τ − 1/τ)/(2κ)`, `(τ + 1/τ)/2`.

**`uRun0_spec`**: the one statement with these classes added, for fields in every universe
(`decideExp_spec` relates the number field and the model only by a ring hom).
**`uDecide0`**: the decision as a function of the expression alone (`uDecide0_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The embedding of `ℚ[k]/(f)` in a field, `k ↦ θ` a root of `f`. -/
noncomputable def nfHom {L : Type*} [Field L] [CharZero L] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (θ : L) (hθ : aeval θ (toPoly f) = 0) : NFC.NF f →+* L :=
  (AdjoinRoot.lift (algebraMap ℚ L) θ (by rwa [aeval_def] at hθ)).comp (NFC.toARHom f)

lemma nfHom_apply {L : Type*} [Field L] [CharZero L] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (θ : L) (hθ : aeval θ (toPoly f) = 0) (r : NFC.NF f) :
    nfHom f θ hθ r = aeval θ (toPoly r.1) := by
  simp only [nfHom, RingHom.comp_apply, NFC.toARHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, NFC.toAR, AdjoinRoot.lift_mk, aeval_def]

lemma nfHom_gen {L : Type*} [Field L] [CharZero L] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (θ : L) (hθ : aeval θ (toPoly f) = 0) :
    nfHom f θ hθ (NFC.mk f [0, 1]) = θ := by
  simp only [nfHom, RingHom.comp_apply]
  have h1 : (NFC.toARHom f) (NFC.mk f [0, 1]) = NFC.toAR f (NFC.mk f [0, 1]) := rfl
  rw [h1, NFC.toAR_mk, AdjoinRoot.lift_mk]
  simp [CPoly.toPoly]

/-- The image of the number field consists of constants when `θ` is one. -/
lemma nfHom_deriv {L : Type*} [Field L] [CharZero L] [Differential L] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (θ : L) (hθ : aeval θ (toPoly f) = 0) (hθ' : θ′ = 0)
    (r : NFC.NF f) : (nfHom f θ hθ r)′ = 0 := by
  rw [nfHom_apply]
  exact mem_constants.mp (aeval_mem_constants (F := ℚ)
    (fun a ↦ by rw [mem_constants, eq_ratCast]; exact deriv_ratCast_L a) _ hθ')

/-- `(P(x))′ = P′(x)` for a polynomial with constant coefficients. -/
lemma deriv_eval₂_const {R L : Type*} [Field R] [Field L] [Differential L] (ι : R →+* L)
    (hι : ∀ r, (ι r)′ = 0) (x : L) (hx : x′ = 1) (P : R[X]) :
    (eval₂ ι x P)′ = eval₂ ι x (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, derivative_add, eval₂_add]
  | monomial n a =>
    rw [eval₂_monomial, Derivation.leibniz, hι, derivative_monomial, eval₂_monomial,
      Derivation.leibniz_pow, hx]
    simp only [smul_eq_mul, mul_zero, add_zero, nsmul_eq_mul, mul_one, map_mul, map_natCast]
    ring

namespace UE

/-- A polynomial in `x` with coefficients in `ℚ(κ)`, `κ` the node `rκ`. -/
def polyK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) :
    UE → Option (CPoly (NFC.NF f))
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : NFC.NF f)]
  | .add a b => (polyK f rκ a).bind fun p ↦ (polyK f rκ b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyK f rκ a).bind fun p ↦ (polyK f rκ b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyK f rκ a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyK f rκ a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .root n a => if UE.root n a = rκ then some [NFC.mk f [0, 1]] else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The tree over the atoms `0 ↦ x`, `1 ↦ τ`, `2 ↦ κ`. -/
def toMEk (rκ rτ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEk rκ rτ a).bind fun a' ↦ (toMEk rκ rτ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEk rκ rτ a).bind fun a' ↦ (toMEk rκ rτ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEk rκ rτ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEk rκ rτ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 2) else none
  | .exp a => if UE.exp a = rτ then some (ME.atom 1) else none
  | .log _ => none
  | .atan _ => none

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma polyK_val (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ rκ) :
    ∀ (a : UE) (p : CPoly (NFC.NF f)), polyK f rκ a = some p → val x ρ a = eval₂ ι x (toPoly p)
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, CPoly.toPoly]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyK_val f rκ ι hι a p₁ h₁, polyK_val f rκ ι hι b p₂ h₂, toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyK_val f rκ ι hι a p₁ h₁, polyK_val f rκ ι hι b p₂ h₂, toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, polyK_val f rκ ι hι a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [val, polyK_val f rκ ι hι a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .root n a, p, h => by
    by_cases hr : UE.root n a = rκ
    · rw [polyK, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [val, hr, ← hι]
      simp [CPoly.toPoly]
    · rw [polyK, if_neg hr] at h
      cases h
  | .exp _, p, h => by cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma toMEk_val (rκ rτ : UE) (g : ℕ → E) (h0 : g 0 = x) (h1 : g 1 = ρ rτ) (h2 : g 2 = ρ rκ) :
    ∀ (e : UE) (t : ME), toMEk rκ rτ e = some t → t.ev g = val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk_val rκ rτ g h0 h1 h2 a a' h₁, toMEk_val rκ rτ g h0 h1 h2 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk_val rκ rτ g h0 h1 h2 a a' h₁, toMEk_val rκ rτ g h0 h1 h2 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk_val rκ rτ g h0 h1 h2 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk_val rκ rτ g h0 h1 h2 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = rκ
    · rw [toMEk, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h2]
    · rw [toMEk, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = rτ
    · rw [toMEk, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h1]
    · rw [toMEk, if_neg hr] at h
      cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

/-- The tree over the atoms `0 ↦ x`, `1 ↦ τ₁`, `2 ↦ τ₂`, `3 ↦ κ`. -/
def toMEk2 (rκ rτ₁ rτ₂ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEk2 rκ rτ₁ rτ₂ a).bind fun a' ↦ (toMEk2 rκ rτ₁ rτ₂ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b =>
    (toMEk2 rκ rτ₁ rτ₂ a).bind fun a' ↦ (toMEk2 rκ rτ₁ rτ₂ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEk2 rκ rτ₁ rτ₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEk2 rκ rτ₁ rτ₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else none
  | .exp a =>
    if UE.exp a = rτ₁ then some (ME.atom 1)
    else if UE.exp a = rτ₂ then some (ME.atom 2) else none
  | .log _ => none
  | .atan _ => none

lemma toMEk2_val (rκ rτ₁ rτ₂ : UE) (g : ℕ → E) (h0 : g 0 = x) (h1 : g 1 = ρ rτ₁)
    (h2 : g 2 = ρ rτ₂) (h3 : g 3 = ρ rκ) :
    ∀ (e : UE) (t : ME), toMEk2 rκ rτ₁ rτ₂ e = some t → t.ev g = val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk2_val rκ rτ₁ rτ₂ g h0 h1 h2 h3 a a' h₁,
      toMEk2_val rκ rτ₁ rτ₂ g h0 h1 h2 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk2_val rκ rτ₁ rτ₂ g h0 h1 h2 h3 a a' h₁,
      toMEk2_val rκ rτ₁ rτ₂ g h0 h1 h2 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk2_val rκ rτ₁ rτ₂ g h0 h1 h2 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEk2_val rκ rτ₁ rτ₂ g h0 h1 h2 h3 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = rκ
    · rw [toMEk2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h3]
    · rw [toMEk2, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = rτ₁
    · rw [toMEk2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h1]
    · rw [toMEk2, if_neg hr] at h
      by_cases hr' : UE.exp a = rτ₂
      · rw [if_pos hr'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, val, hr', h2]
      · rw [if_neg hr'] at h
        cases h
  | .log _, t, h => by cases h
  | .atan _, t, h => by cases h

end UE

/-- The polynomial `kⁿ − c`. -/
def powSubC (n : ℕ) (c : ℚ) : CPoly ℚ := (-c) :: (List.replicate (n - 1) 0 ++ [1])

/-- The decision in `ℚ(κ)(x)(τ)` for `κ` a root of the factor `f`. -/
def expKFor (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    (polyK f (.root n (.cst c)) arg).bind fun a ↦
      if trim (CPoly.deriv a) = [] then none
      else
        (toMEk (.root n (.cst c)) (.exp arg) e).bind fun t ↦
          some (Tower.decideExp a (fun _ ↦ NFC.mk f [0, 1]) t)
  else none

/-- **An algebraic constant `κ = ⁿ√c` and one exponential `exp(arg)`**: the decision for each
factor of the factorisation `kⁿ − c = s ∏ fs`, when the answers agree. -/
def runExpK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if nodesIn e [.root n (.cst c), .exp arg] && decide (0 < n) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (expKFor f₀ n c arg e).bind fun b ↦
        if fs'.all (fun f ↦ expKFor f n c arg e == some b) then some b else none
  else none

/-- The decision in `ℚ(κ)(x)(τ₁)(τ₂)` for `κ` a root of the factor `f`: two exponentials whose
exponents are independent (`Tower.expIndZNF`). -/
def expExpKFor (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    (polyK f (.root n (.cst c)) arg₁).bind fun a₁ ↦
      (polyK f (.root n (.cst c)) arg₂).bind fun a ↦
        if trim (CPoly.deriv a₁) = [] then none
        else if trim (CPoly.deriv a) = [] then none
        else if Tower.expIndZNF f a₁ a then
          (toMEk2 (.root n (.cst c)) (.exp arg₁) (.exp arg₂) e).bind fun t ↦
            some (Tower.decideExpExp a₁ a (fun _ ↦ NFC.mk f [0, 1]) t)
        else none
  else none

/-- **An algebraic constant `κ = ⁿ√c` and two exponentials `exp(arg₁)`, `exp(arg₂)`** with
independent exponents: the decision for each factor of `kⁿ − c = s ∏ fs`, when the answers
agree. -/
def runExpExpK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE) (e : UE) :
    Option Bool :=
  if nodesIn e [.root n (.cst c), .exp arg₁, .exp arg₂] && decide (0 < n) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (expExpKFor f₀ n c arg₁ arg₂ e).bind fun b ↦
        if fs'.all (fun f ↦ expExpKFor f n c arg₁ arg₂ e == some b) then some b else none
  else none

lemma toPoly_foldl_mulL (fs : List (CPoly ℚ)) : ∀ acc : CPoly ℚ,
    toPoly (fs.foldl CPoly.mul acc) = toPoly acc * (fs.map toPoly).prod := by
  induction fs with
  | nil => intro acc; simp
  | cons f fs ih =>
    intro acc
    rw [List.foldl_cons, ih, toPoly_mul, List.map_cons, List.prod_cons, mul_assoc]

lemma toPoly_powSubC (n : ℕ) (hn : 0 < n) (c : ℚ) :
    toPoly (powSubC n c) = X ^ n - C c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [powSubC, toPoly_cons, Nat.add_sub_cancel, toPoly_replicate_zero, pow_succ]
  simp [CPoly.toPoly]
  ring

section Spec

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- A root of a rational number is a constant. -/
lemma kappa_deriv (n : ℕ) (hn : 0 < n) (c : ℚ) (κ : E) (hκn : κ ^ n = (c : E)) : κ′ = 0 := by
  have h1 : (κ ^ n)′ = ((c : E))′ := by rw [hκn]
  rw [Derivation.leibniz_pow, deriv_ratCast_L] at h1
  simp only [smul_eq_mul, nsmul_eq_mul] at h1
  by_cases h0 : κ = 0
  · rw [h0, map_zero]
  · have hne : (n : E) * κ ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ h0)
    have h2 : (n : E) * κ ^ (n - 1) * κ′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left hne

/-- A root of `kⁿ − c = s ∏ fs` is a root of one of the factors. -/
lemma kappa_root (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (hn : 0 < n) (c : ℚ)
    (hprod : isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) = true)
    (κ : E) (hκn : κ ^ n = (c : E)) : ∃ f ∈ fs, aeval κ (toPoly f) = 0 := by
  have hp : C s * (fs.map toPoly).prod = X ^ n - C c := by
    have h1 := (isZero_iff _).mp hprod
    rw [toPoly_sub, sub_eq_zero, toPoly_smul, toPoly_foldl_mulL, toPoly_powSubC n hn] at h1
    simpa [CPoly.toPoly] using h1
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hp
    have h2 := congrArg (fun q : ℚ[X] ↦ q.coeff n) hp
    simp only [coeff_zero, coeff_sub, coeff_X_pow, if_true, coeff_C, hn.ne', if_false,
      sub_zero] at h2
    exact zero_ne_one h2
  have h1 : aeval κ (fs.map toPoly).prod = 0 := by
    have h2 := congrArg (aeval κ) hp
    rw [map_mul, aeval_C, map_sub, map_pow, aeval_X, aeval_C, hκn] at h2
    simp only [eq_ratCast, sub_self] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Rat.cast_ne_zero.mpr hs0)
  rw [map_list_prod, List.prod_eq_zero_iff, List.map_map] at h1
  obtain ⟨f, hf, hf0⟩ := List.mem_map.mp h1
  exact ⟨f, hf, hf0⟩

set_option maxHeartbeats 800000 in
-- the number field as a field of constants
/-- The decision for the factor of which `κ` is a root. -/
theorem expKFor_spec (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) (ans : Bool)
    (h : expKFor f n c arg e = some ans) (hsub : ∀ s ∈ e.nodes, s ∈ [.root n (.cst c), .exp arg])
    (hmem : UE.exp arg ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (.root n (.cst c)))′ = 0)
    (hroot : aeval (ρ (.root n (.cst c))) (toPoly f) = 0) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold expKFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hda
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ (.root n (.cst c))) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk f [0, 1]) = ρ (.root n (.cst c)) := by rw [hιdef]; exact nfHom_gen f _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
  have hτ := hR.2.1 arg hmem
  have hav := polyK_val x ρ f (.root n (.cst c)) ι hιg arg a ha
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, hav, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases List.mem_pair.mp (hsub s hs) with rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inl (Or.inr rfl))
  letI : Differential (NFC.NF f) := ⟨0⟩
  have key := Tower.decideExp_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) a hda ι x
    (ρ (.exp arg)) hιc hx htd hτ.2 gen (fun _ ↦ NFC.mk f [0, 1]) t
  have hv : t.ev (Tower.envE ι x (ρ (.exp arg)) fun _ ↦ NFC.mk f [0, 1]) = val x ρ e :=
    toMEk_val x ρ (.root n (.cst c)) (.exp arg) _ rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

/-- **`runExpK` is correct.** -/
theorem runExpK_spec (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE)
    (ans : Bool) (h : runExpK fs s n c arg e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runExpK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  -- `κ` is a constant, and a root of one of the factors
  have hκn : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (by simp))
  have hκ' : (ρ (.root n (.cst c)))′ = 0 := by
    have h1 : (ρ (.root n (.cst c)) ^ n)′ = ((c : E))′ := by rw [hκn]
    rw [Derivation.leibniz_pow, deriv_ratCast_L] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    by_cases h0 : ρ (.root n (.cst c)) = 0
    · rw [h0, map_zero]
    · have hne : (n : E) * ρ (.root n (.cst c)) ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ h0)
      have h2 : (n : E) * ρ (.root n (.cst c)) ^ (n - 1) * (ρ (.root n (.cst c)))′ = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left hne
  have hp : C s * (fs.map toPoly).prod = X ^ n - C c := by
    have h1 := (isZero_iff _).mp hprod
    rw [toPoly_sub, sub_eq_zero, toPoly_smul, toPoly_foldl_mulL, toPoly_powSubC n hn] at h1
    simpa [CPoly.toPoly] using h1
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hp
    have h2 := congrArg (fun q : ℚ[X] ↦ q.coeff n) hp
    simp only [coeff_zero, coeff_sub, coeff_X_pow, if_true, coeff_C, hn.ne', if_false,
      sub_zero] at h2
    exact zero_ne_one h2
  have hroot : ∃ f ∈ fs, aeval (ρ (.root n (.cst c))) (toPoly f) = 0 := by
    have h1 : aeval (ρ (.root n (.cst c))) (fs.map toPoly).prod = 0 := by
      have h2 := congrArg (aeval (ρ (.root n (.cst c)))) hp
      rw [map_mul, aeval_C, map_sub, map_pow, aeval_X, aeval_C, hκn] at h2
      simp only [eq_ratCast, sub_self] at h2
      exact (mul_eq_zero.mp h2).resolve_left (Rat.cast_ne_zero.mpr hs0)
    rw [map_list_prod, List.prod_eq_zero_iff, List.map_map] at h1
    obtain ⟨f, hf, hf0⟩ := List.mem_map.mp h1
    exact ⟨f, hf, hf0⟩
  obtain ⟨f, hfs, hf0⟩ := hroot
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : expKFor f n c arg e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact expKFor_spec f n c arg e b hfb hsub (hmem _ (by simp)) hC x ρ hx hR hG hκ' hf0

set_option maxHeartbeats 800000 in
-- the number field as a field of constants
/-- The decision with two exponentials, for the factor of which `κ` is a root. -/
theorem expExpKFor_spec (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE) (e : UE) (ans : Bool)
    (h : expExpKFor f n c arg₁ arg₂ e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ [.root n (.cst c), .exp arg₁, .exp arg₂])
    (hmem₁ : UE.exp arg₁ ∈ e.nodes) (hmem₂ : UE.exp arg₂ ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (.root n (.cst c)))′ = 0)
    (hroot : aeval (ρ (.root n (.cst c))) (toPoly f) = 0) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold expExpKFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1 hd2 hind
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ (.root n (.cst c))) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk f [0, 1]) = ρ (.root n (.cst c)) := by rw [hιdef]; exact nfHom_gen f _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
  have hτ₁ := hR.2.1 arg₁ hmem₁
  have hτ₂ := hR.2.1 arg₂ hmem₂
  have htd₁ : (ρ (.exp arg₁))′ = eval₂ ι x (derivative (toPoly a₁)) * ρ (.exp arg₁) := by
    rw [hτ₁.1, polyK_val x ρ f (.root n (.cst c)) ι hιg arg₁ a₁ ha₁, deriv_eval₂_const ι hιc x hx]
  have htd₂ : (ρ (.exp arg₂))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg₂) := by
    rw [hτ₂.1, polyK_val x ρ f (.root n (.cst c)) ι hιg arg₂ a ha, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp arg₁), ρ (.exp arg₂)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · have hs' := hsub s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
  letI : Differential (NFC.NF f) := ⟨0⟩
  have key := Tower.decideExpExp_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) a₁ a hd1 hd2
    (Tower.expIndZNF_sound f hind) ι x (ρ (.exp arg₁)) (ρ (.exp arg₂)) hιc hx htd₁ hτ₁.2 htd₂
    hτ₂.2 gen (fun _ ↦ NFC.mk f [0, 1]) t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp arg₁)) (ρ (.exp arg₂)) fun _ ↦ NFC.mk f [0, 1]) =
      val x ρ e :=
    toMEk2_val x ρ (.root n (.cst c)) (.exp arg₁) (.exp arg₂) _ rfl rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

/-- **`runExpExpK` is correct.** -/
theorem runExpExpK_spec (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE)
    (e : UE) (ans : Bool) (h : runExpExpK fs s n c arg₁ arg₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runExpExpK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκn : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (by simp))
  have hκ' := kappa_deriv n hn c _ hκn
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s n hn c hprod _ hκn
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : expExpKFor f n c arg₁ arg₂ e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact expExpKFor_spec f n c arg₁ arg₂ e b hfb hsub (hmem _ (by simp)) (hmem _ (by simp))
      hC x ρ hx hR hG hκ' hf0

end Spec

/-! ### Rational functions of `x` with algebraic constants -/

namespace UE

/-- A constant expression: no `x`, no exponential or logarithm; roots of constants. -/
def constE : UE → Bool
  | .x => false
  | .cst _ => true
  | .add a b => constE a && constE b
  | .mul a b => constE a && constE b
  | .neg a => constE a
  | .inv a => constE a
  | .root n a => decide (0 < n) && constE a
  | .exp _ => false
  | .log _ => false
  | .atan _ => false

/-- A rational expression in `x` whose only nodes are roots of constant expressions. -/
def ratKE : UE → Bool
  | .x => true
  | .cst _ => true
  | .add a b => ratKE a && ratKE b
  | .mul a b => ratKE a && ratKE b
  | .neg a => ratKE a
  | .inv a => ratKE a
  | .root n a => decide (0 < n) && constE a
  | .exp _ => false
  | .log _ => false
  | .atan _ => false

end UE

section RatK

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The value of a constant expression is a constant. -/
lemma constE_deriv (x : E) (ρ : UE → E) : ∀ a : UE, constE a = true →
    (∀ n b, UE.root n b ∈ a.nodes → ρ (.root n b) ^ n = val x ρ b) → (val x ρ a)′ = 0
  | .x, h, _ => by cases h
  | .cst q, _, _ => deriv_ratCast_L q
  | .add a b, h, hr => by
    simp only [constE, Bool.and_eq_true] at h
    rw [UE.val, map_add,
      constE_deriv x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)),
      constE_deriv x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc)), add_zero]
  | .mul a b, h, hr => by
    simp only [constE, Bool.and_eq_true] at h
    rw [UE.val, Derivation.leibniz,
      constE_deriv x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)),
      constE_deriv x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc))]
    simp
  | .neg a, h, hr => by
    simp only [constE] at h
    rw [UE.val, map_neg, constE_deriv x ρ a h hr, neg_zero]
  | .inv a, h, hr => by
    simp only [constE] at h
    rw [UE.val, Derivation.leibniz_inv, constE_deriv x ρ a h hr]
    simp
  | .root n a, h, hr => by
    simp only [constE, Bool.and_eq_true, decide_eq_true_eq] at h
    have hκn : ρ (.root n a) ^ n = val x ρ a :=
      hr n a (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have ha : (val x ρ a)′ = 0 :=
      constE_deriv x ρ a h.2 (fun m c hc ↦ hr m c (List.mem_append_left _ hc))
    have h1 : (ρ (.root n a) ^ n)′ = 0 := by rw [hκn, ha]
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    show (ρ (.root n a))′ = 0
    by_cases h0 : ρ (.root n a) = 0
    · rw [h0, map_zero]
    · have hne : (n : E) * ρ (.root n a) ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr h.1.ne') (pow_ne_zero _ h0)
      have h2 : (n : E) * ρ (.root n a) ^ (n - 1) * (ρ (.root n a))′ = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left hne
  | .exp _, h, _ => by cases h
  | .log _, h, _ => by cases h
  | .atan _, h, _ => by cases h

/-- The value of a rational expression with algebraic constants lies in `C(x)`. -/
lemma ratKE_mem (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x : E)
    (ρ : UE → E) : ∀ e : UE, ratKE e = true →
    (∀ n b, UE.root n b ∈ e.nodes → ρ (.root n b) ^ n = val x ρ b) →
    val x ρ e ∈ adjoin Kc ({x} : Set E)
  | .x, _, _ => subset_adjoin Kc _ rfl
  | .cst q, _, _ => by
    have : ((q : E)) = algebraMap Kc E (q : Kc) := by simp
    rw [UE.val, this]
    exact (adjoin Kc ({x} : Set E)).algebraMap_mem _
  | .add a b, h, hr => by
    simp only [ratKE, Bool.and_eq_true] at h
    exact add_mem
      (ratKE_mem hconst x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)))
      (ratKE_mem hconst x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc)))
  | .mul a b, h, hr => by
    simp only [ratKE, Bool.and_eq_true] at h
    exact mul_mem
      (ratKE_mem hconst x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)))
      (ratKE_mem hconst x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc)))
  | .neg a, h, hr => by
    simp only [ratKE] at h
    exact neg_mem (ratKE_mem hconst x ρ a h hr)
  | .inv a, h, hr => by
    simp only [ratKE] at h
    exact inv_mem (ratKE_mem hconst x ρ a h hr)
  | .root n a, h, hr => by
    have hc : constE (.root n a) = true := h
    obtain ⟨k, hk⟩ := hconst _ (constE_deriv x ρ (.root n a) hc hr)
    rw [← hk]
    exact (adjoin Kc ({x} : Set E)).algebraMap_mem _
  | .exp _, h, _ => by cases h
  | .log _, h, _ => by cases h
  | .atan _, h, _ => by cases h

/-- Every element of `C(x)` has an elementary integral. -/
lemma hei_of_mem_adjoin_x (hC : ∀ c : Kc, c′ = 0) (x : E) (hx : x′ = 1) (w : E)
    (hw : w ∈ adjoin Kc ({x} : Set E)) : HasElementaryIntegral w := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff Kc w).mp hw
  by_cases hs : aeval x s = 0
  · rw [hs, div_zero]
    have h0 := hasElementaryIntegral_of_deriv (0 : E)
    rwa [map_zero] at h0
  · have hs0 : s ≠ 0 := fun h0 ↦ hs (by rw [h0, map_zero])
    have key := hasElementaryIntegral_rational_in hC x hx r s hs0 (0 : E)
    rwa [map_zero, zero_add] at key

/-- **A rational function of `x` with algebraic constants: always elementary.** -/
def runRatK (e : UE) : Option Bool := if ratKE e then some true else none

theorem runRatK_spec (e : UE) (ans : Bool) (h : runRatK e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runRatK at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ hei_of_mem_adjoin_x hC x hx _ (ratKE_mem hconst x ρ e hk hR.1), fun _ ↦ rfl⟩

end RatK

/-! ### The one statement, with the classes over number fields -/

/-! ### A rational expression in `x` and one arctangent -/

/-- **A rational expression in `x` and `t = atan(u)`**, `u = N/D` a rational function: `t` is a
primitive of `En/Ed = (N′D − N D′)/(N² + D²)` (the equality is checked), and the decision is
`Tower.decidePrim` on the tree in `x`, `t`. -/
def runAtan (u : UE) (En Ed : CPoly ℚ) (e : UE) : Option Bool :=
  if nodesIn e [.atan u] then
    (ratOf u).bind fun ND ↦ (toMEat u e).bind fun t ↦
      if CPoly.rationalCheck En Ed (CPoly.integrateRational En Ed) &&
          !isZero (CPoly.integrateRational En Ed).r && !isZero Ed &&
          isZero (CPoly.sub
            (CPoly.mul En (CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2)))
            (CPoly.mul Ed (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
              (CPoly.mul ND.1 (CPoly.deriv ND.2))))) then
        some (Tower.decidePrim En Ed (CPoly.integrateRational En Ed) (fun _ ↦ 0) t)
      else none
  else none

set_option maxHeartbeats 800000 in
-- the derivative of the arctangent as a quotient of polynomials
theorem runAtan_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (u : UE) (En Ed : CPoly ℚ) (e : UE) (ans : Bool) (h : runAtan u En Ed e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runAtan at h
  split_ifs at h with hN
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hrc, hη0⟩, hEd⟩, hcross⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hat := hR.2.2.2.1 u (hmem _ (List.mem_singleton.mpr rfl))
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  have hu := ratOf_val x ρ hP u ND hND
  have hD0 : P x ND.2 ≠ 0 := hP _ (ratOf_den u ND hND)
  have hEd0 : P x Ed ≠ 0 := hP _ hEd
  have hdN : (P x ND.1)′ = P x (CPoly.deriv ND.1) := by
    unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have hdD : (P x ND.2)′ = P x (CPoly.deriv ND.2) := by
    unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have hcrossE : P x En * (P x ND.1 * P x ND.1 + P x ND.2 * P x ND.2) =
      P x Ed * (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) := by
    have h3 := (isZero_iff _).mp hcross
    rw [toPoly_sub, sub_eq_zero] at h3
    have h4 : P x (CPoly.mul En (CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2))) =
        P x (CPoly.mul Ed (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
          (CPoly.mul ND.1 (CPoly.deriv ND.2)))) := by unfold P; rw [h3]
    simpa only [P_mul, P_add, P_sub] using h4
  have hone : 1 + (P x ND.1 / P x ND.2) ^ 2 =
      (P x ND.1 ^ 2 + P x ND.2 ^ 2) / P x ND.2 ^ 2 := by
    field_simp
    ring
  have hsum : P x ND.1 ^ 2 + P x ND.2 ^ 2 ≠ 0 := fun h0 ↦ hat.2 (by rw [hu, hone, h0, zero_div])
  have hq : (P x ND.1 / P x ND.2)′ =
      (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) /
        P x ND.2 ^ 2 := by
    rw [Derivation.leibniz_div, hdN, hdD]
    simp only [smul_eq_mul]
    rw [eq_div_iff (pow_ne_zero 2 hD0)]
    field_simp
    try ring
  have htd : (ρ (.atan u))′ = P x En / P x Ed := by
    rw [hat.1, hu, hq, hone, div_div_div_cancel_right₀ (pow_ne_zero 2 hD0),
      div_eq_div_iff hsum hEd0]
    linear_combination -hcrossE
  let dQ : Differential ℚ := ⟨0⟩
  have gen : ∀ z : E, z ∈ Subfield.closure (({x, ρ (.atan u)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · rw [hwx]
      exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
    · rw [List.mem_singleton.mp (hsub s hs)]
      exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ rfl))
  have key := Tower.decidePrim_spec (R := ℚ) (L := E) (fun _ ↦ rfl) En Ed
    (CPoly.integrateRational En Ed) hrc hη0 (algebraMap ℚ E) x (ρ (.atan u))
    (fun r ↦ by rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) hx
    (by rw [← aeval_def, ← aeval_def]; exact htd) gen (fun _ ↦ 0) t
  rw [toMEat_val x ρ u _ rfl rfl e t ht] at key
  exact key.symm

/-! ### Two generators over `ℚ(x)`: two primitives, or a primitive and an exponential -/

namespace UE

/-- The atom of a node: `1` for `n₁`, `2` for `n₂`. -/
def nodeAtom (n₁ n₂ e : UE) : Option ME :=
  if e = n₁ then some (ME.atom 1) else if e = n₂ then some (ME.atom 2) else none

/-- The expression over the atoms `0 ↦ x`, `1 ↦ n₁`, `2 ↦ n₂`, two nodes. -/
def toMEnn (n₁ n₂ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEnn n₁ n₂ a).bind fun a' ↦ (toMEnn n₁ n₂ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEnn n₁ n₂ a).bind fun a' ↦ (toMEnn n₁ n₂ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEnn n₁ n₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEnn n₁ n₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => nodeAtom n₁ n₂ (.root n a)
  | .exp a => nodeAtom n₁ n₂ (.exp a)
  | .log a => nodeAtom n₁ n₂ (.log a)
  | .atan a => nodeAtom n₁ n₂ (.atan a)

lemma nodeAtom_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (n₁ n₂ : UE) (g : ℕ → E)
    (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂) (e : UE) (hv : UE.val x ρ e = ρ e) (t : ME)
    (h : nodeAtom n₁ n₂ e = some t) : t.ev g = UE.val x ρ e := by
  unfold nodeAtom at h
  split_ifs at h with e1 e2
  · obtain rfl := Option.some.inj h
    rw [ME.ev, hv, e1, h1]
  · obtain rfl := Option.some.inj h
    rw [ME.ev, hv, e2, h2]

lemma toMEnn_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (n₁ n₂ : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂) :
    ∀ (e : UE) (t : ME), toMEnn n₁ n₂ e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnn_val x ρ n₁ n₂ g h0 h1 h2 a a' h₁,
      toMEnn_val x ρ n₁ n₂ g h0 h1 h2 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnn_val x ρ n₁ n₂ g h0 h1 h2 a a' h₁,
      toMEnn_val x ρ n₁ n₂ g h0 h1 h2 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnn_val x ρ n₁ n₂ g h0 h1 h2 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEnn_val x ρ n₁ n₂ g h0 h1 h2 a a' h₁]
  | .root n a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h
  | .exp a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h
  | .log a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h
  | .atan a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h

/-- A primitive node: `atan u` or `log u`. -/
def primNode (isA : Bool) (u : UE) : UE :=
  match isA with
  | true => .atan u
  | false => .log u

end UE

/-- `En/Ed` is the derivative of the primitive node: `u′/(1 + u²)` or `u′/u`, `u = N/D`. -/
def primChk (isA : Bool) (u : UE) (En Ed : CPoly ℚ) : Bool :=
  match ratOf u with
  | some ND =>
    !isZero Ed && isZero (CPoly.sub
      (CPoly.mul En (if isA then CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2)
        else CPoly.mul ND.1 ND.2))
      (CPoly.mul Ed (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
        (CPoly.mul ND.1 (CPoly.deriv ND.2)))))
  | none => false

set_option maxHeartbeats 800000 in
-- the derivative of a primitive node as a quotient of polynomials
theorem prim_deriv {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (h : primChk isA u En Ed = true)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (e : UE) (hR : Realizes x ρ e)
    (hmem : primNode isA u ∈ e.nodes) : (ρ (primNode isA u))′ = P x En / P x Ed := by
  unfold primChk at h
  rcases hND : ratOf u with _ | ND
  · rw [hND] at h; cases h
  rw [hND] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hEd, hcross⟩ := h
  have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  have hu := ratOf_val x ρ hP u ND hND
  have hD0 : P x ND.2 ≠ 0 := hP _ (ratOf_den u ND hND)
  have hEd0 : P x Ed ≠ 0 := hP _ hEd
  have hdN : (P x ND.1)′ = P x (CPoly.deriv ND.1) := by
    unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have hdD : (P x ND.2)′ = P x (CPoly.deriv ND.2) := by
    unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have hq : (P x ND.1 / P x ND.2)′ =
      (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) /
        P x ND.2 ^ 2 := by
    rw [Derivation.leibniz_div, hdN, hdD]
    simp only [smul_eq_mul]
    rw [eq_div_iff (pow_ne_zero 2 hD0)]
    field_simp
    try ring
  have h3 := (isZero_iff _).mp hcross
  rw [toPoly_sub, sub_eq_zero] at h3
  cases isA with
  | true =>
    have hat := hR.2.2.2.1 u hmem
    have hcrossE : P x En * (P x ND.1 * P x ND.1 + P x ND.2 * P x ND.2) =
        P x Ed * (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) := by
      have h4 : P x (CPoly.mul En (CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2))) =
          P x (CPoly.mul Ed (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
            (CPoly.mul ND.1 (CPoly.deriv ND.2)))) := by unfold P; rw [← h3]; rfl
      simpa only [P_mul, P_add, P_sub] using h4
    have hone : 1 + (P x ND.1 / P x ND.2) ^ 2 =
        (P x ND.1 ^ 2 + P x ND.2 ^ 2) / P x ND.2 ^ 2 := by
      field_simp
      ring
    have hsum : P x ND.1 ^ 2 + P x ND.2 ^ 2 ≠ 0 :=
      fun h0 ↦ hat.2 (by rw [hu, hone, h0, zero_div])
    change (ρ (.atan u))′ = P x En / P x Ed
    rw [hat.1, hu, hq, hone, div_div_div_cancel_right₀ (pow_ne_zero 2 hD0),
      div_eq_div_iff hsum hEd0]
    linear_combination -hcrossE
  | false =>
    have hl := hR.2.2.1 u hmem
    have hcrossE : P x En * (P x ND.1 * P x ND.2) =
        P x Ed * (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) := by
      have h4 : P x (CPoly.mul En (CPoly.mul ND.1 ND.2)) =
          P x (CPoly.mul Ed (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
            (CPoly.mul ND.1 (CPoly.deriv ND.2)))) := by unfold P; rw [← h3]; rfl
      simpa only [P_mul, P_sub] using h4
    have hN0 : P x ND.1 ≠ 0 := fun h0 ↦ hl.2 (by rw [hu, h0, zero_div])
    have hdd : (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) /
        P x ND.2 ^ 2 / (P x ND.1 / P x ND.2) =
        (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) /
          (P x ND.1 * P x ND.2) := by
      field_simp
    change (ρ (.log u))′ = P x En / P x Ed
    rw [hl.1, hu, hq, hdd, div_eq_div_iff (mul_ne_zero hN0 hD0) hEd0]
    linear_combination -hcrossE

/-- The field is generated by `x`, two values and constants. -/
lemma gen_two {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E)
    (e n₁ n₂ : UE) (hsub : ∀ s ∈ e.nodes, s ∈ [n₁, n₂]) (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ n₁, ρ n₂} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
      insert x (ρ '' {s | s ∈ e.nodes})) := hG z
  refine Subfield.closure_le.mpr ?_ hz
  rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
  · refine Subfield.subset_closure (Or.inr ?_)
    change (algebraMap Kc E k)′ = 0
    rw [deriv_algebraMap, hC, map_zero]
  · rw [hwx]
    exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
  · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
    · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [List.mem_singleton.mp h2]
      exact Subfield.subset_closure
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

/-- **Two primitives over `ℚ(x)`** (`log x · atan x`, `atan x · atan 2x`): the decision
`Tower.decide3` of the kind `prim2` on the tree in `x`, `t₁`, `t₂`. -/
def runPrim2 (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE) (En₁ Ed₁ En₂ Ed₂ : CPoly ℚ)
    (e : UE) : Option Bool :=
  if nodesIn e [primNode isA₁ u₁, primNode isA₂ u₂] && primChk isA₁ u₁ En₁ Ed₁ &&
      primChk isA₂ u₂ En₂ Ed₂ &&
      (Tower.Tower3Spec.prim2 En₁ Ed₁ En₂ Ed₂ (CPoly.integrateRational En₁ Ed₁)
        (CPoly.integrateRational En₂ Ed₂)).certs then
    (toMEnn (primNode isA₁ u₁) (primNode isA₂ u₂) e).map fun t ↦
      Tower.decide3 (.prim2 En₁ Ed₁ En₂ Ed₂ (CPoly.integrateRational En₁ Ed₁)
        (CPoly.integrateRational En₂ Ed₂)) (fun _ ↦ 0) t
  else none

theorem runPrim2_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE) (En₁ Ed₁ En₂ Ed₂ : CPoly ℚ) (e : UE)
    (ans : Bool) (h : runPrim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runPrim2 at h
  split_ifs at h with hchk
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hN, hc₁⟩, hc₂⟩, hcert⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have ht₁ := prim_deriv isA₁ u₁ En₁ Ed₁ hc₁ hC x ρ hx e hR (hmem _ (List.mem_cons_self ..))
  have ht₂ := prim_deriv isA₂ u₂ En₂ Ed₂ hc₂ hC x ρ hx e hR
    (hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  let dQ : Differential ℚ := ⟨0⟩
  have key := Tower.decide3_prim2_spec (R := ℚ) (L := E) (fun _ ↦ rfl) En₁ Ed₁ En₂ Ed₂ _ _ hcert
    (algebraMap ℚ E) x (ρ (primNode isA₁ u₁)) (ρ (primNode isA₂ u₂))
    (fun r ↦ by rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) hx
    (by rw [← aeval_def, ← aeval_def]; exact ht₁) (by rw [← aeval_def, ← aeval_def]; exact ht₂)
    (gen_two hC x ρ e _ _ hsub hG) (fun _ ↦ 0) t
  rw [toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht] at key
  exact key.symm

/-- **A primitive and an exponential over `ℚ(x)`** (`eˣ atan x`): the decision
`Tower.decide3` of the kind `expPrim` on the tree in `x`, `t₁`, `t₂ = exp a`. -/
def runExpPrim (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (e : UE) : Option Bool :=
  if nodesIn e [primNode isA u, .exp a] && primChk isA u En Ed then
    (polyOf a).bind fun ap ↦
      if (Tower.Tower3Spec.expPrim En Ed (CPoly.integrateRational En Ed) ap).certs then
        (toMEnn (primNode isA u) (.exp a) e).map fun t ↦
          Tower.decide3 (.expPrim En Ed (CPoly.integrateRational En Ed) ap) (fun _ ↦ 0) t
      else none
  else none

theorem runExpPrim_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (e : UE)
    (ans : Bool) (h : runExpPrim isA u En Ed a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runExpPrim at h
  split_ifs at h with hchk
  obtain ⟨ap, hap, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hN, hc₁⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have ht₁ := prim_deriv isA u En Ed hc₁ hC x ρ hx e hR (hmem _ (List.mem_cons_self ..))
  have hex := hR.2.1 a (hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  have ht₂ : (ρ (.exp a))′ = aeval x (derivative (toPoly ap)) * ρ (.exp a) := by
    rw [hex.1, polyOf_val x ρ a ap hap]
    unfold P
    rw [Differential.deriv_aeval_rat x hx]
  let dQ : Differential ℚ := ⟨0⟩
  have key := Tower.decide3_expPrim_spec (R := ℚ) (L := E) (fun _ ↦ rfl) En Ed _ ap hcert
    (algebraMap ℚ E) x (ρ (primNode isA u)) (ρ (.exp a))
    (fun r ↦ by rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) hx
    (by rw [← aeval_def, ← aeval_def]; exact ht₁) (by rw [← aeval_def]; exact ht₂) hex.2
    (gen_two hC x ρ e _ _ hsub hG) (fun _ ↦ 0) t
  rw [toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht] at key
  exact key.symm

/-! ### A primitive and an exponential, with an algebraic constant -/

namespace UE

/-- The tree over the atoms `0 ↦ x`, `1 ↦ n₁`, `2 ↦ n₂`, `3 ↦ κ`. -/
def toMEkp (rκ n₁ n₂ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEkp rκ n₁ n₂ a).bind fun a' ↦ (toMEkp rκ n₁ n₂ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b =>
    (toMEkp rκ n₁ n₂ a).bind fun a' ↦ (toMEkp rκ n₁ n₂ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEkp rκ n₁ n₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEkp rκ n₁ n₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else nodeAtom n₁ n₂ (.root n a)
  | .exp a => nodeAtom n₁ n₂ (.exp a)
  | .log a => nodeAtom n₁ n₂ (.log a)
  | .atan a => nodeAtom n₁ n₂ (.atan a)

lemma toMEkp_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rκ n₁ n₂ : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂) (h3 : g 3 = ρ rκ) :
    ∀ (e : UE) (t : ME), toMEkp rκ n₁ n₂ e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h0
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEkp_val x ρ rκ n₁ n₂ g h0 h1 h2 h3 a a' h₁,
      toMEkp_val x ρ rκ n₁ n₂ g h0 h1 h2 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEkp_val x ρ rκ n₁ n₂ g h0 h1 h2 h3 a a' h₁,
      toMEkp_val x ρ rκ n₁ n₂ g h0 h1 h2 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEkp_val x ρ rκ n₁ n₂ g h0 h1 h2 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEkp_val x ρ rκ n₁ n₂ g h0 h1 h2 h3 a a' h₁]
  | .root n a, t, h => by
    simp only [toMEkp] at h
    split_ifs at h with heq
    · obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, heq, h3]
    · exact nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h
  | .exp a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h
  | .log a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h
  | .atan a, t, h => nodeAtom_val x ρ n₁ n₂ g h1 h2 _ rfl t h

end UE

/-- A polynomial over `ℚ`, over the number field. -/
def castNF (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (q : CPoly ℚ) : CPoly (NFC.NF f) :=
  q.map fun r ↦ ((r : ℚ) : NFC.NF f)

lemma eval₂_castNF (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] {E : Type*} [Field E]
    [CharZero E] (ι : NFC.NF f →+* E) (x : E) :
    ∀ q : CPoly ℚ, eval₂ ι x (toPoly (castNF f q)) = P x q
  | [] => by simp [castNF, P, CPoly.toPoly]
  | r :: q => by
    have ih := eval₂_castNF f ι x q
    unfold castNF at ih ⊢
    rw [List.map_cons, toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ih]
    unfold P
    rw [toPoly_cons, map_add, aeval_C, map_mul, aeval_X, map_ratCast, eq_ratCast]

/-- The decision in `ℚ(κ)(x)(t₁)(t₂)` for `κ` a root of the factor `f`: a primitive node and an
exponential. -/
def expPrimKFor (f : CPoly ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE) (En Ed : CPoly ℚ)
    (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    (polyK f (.root n (.cst c)) arg).bind fun a ↦
      if (Tower.Tower3Spec.expPrim (castNF f En) (castNF f Ed)
          (CPoly.integrateRational (castNF f En) (castNF f Ed)) a).certs then
        (toMEkp (.root n (.cst c)) (primNode isA u) (.exp arg) e).map fun t ↦
          Tower.decide3 (.expPrim (castNF f En) (castNF f Ed)
            (CPoly.integrateRational (castNF f En) (castNF f Ed)) a)
            (fun _ ↦ NFC.mk f [0, 1]) t
      else none
  else none

/-- **An algebraic constant `κ = ⁿ√c`, a primitive node and an exponential `exp(arg)`**
(`log x · sin x` read with `exp(i x)`): the decision for each factor of `kⁿ − c = s ∏ fs`, when
the answers agree. -/
def runExpPrimK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE)
    (En Ed : CPoly ℚ) (arg : UE) (e : UE) : Option Bool :=
  if nodesIn e [.root n (.cst c), primNode isA u, .exp arg] && decide (0 < n) &&
      primChk isA u En Ed &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (expPrimKFor f₀ n c isA u En Ed arg e).bind fun b ↦
        if fs'.all (fun f ↦ expPrimKFor f n c isA u En Ed arg e == some b) then some b
        else none
  else none

set_option maxHeartbeats 800000 in
-- the number field as a field of constants
theorem expPrimKFor_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (f : CPoly ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (arg : UE) (e : UE)
    (ans : Bool) (h : expPrimKFor f n c isA u En Ed arg e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ [.root n (.cst c), primNode isA u, .exp arg])
    (hmem₁ : primNode isA u ∈ e.nodes) (hmem₂ : UE.exp arg ∈ e.nodes)
    (hchk : primChk isA u En Ed = true)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (.root n (.cst c)))′ = 0)
    (hroot : aeval (ρ (.root n (.cst c))) (toPoly f) = 0) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold expPrimKFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ (.root n (.cst c))) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk f [0, 1]) = ρ (.root n (.cst c)) := by rw [hιdef]; exact nfHom_gen f _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
  have hτ := hR.2.1 arg hmem₂
  have hav := polyK_val x ρ f (.root n (.cst c)) ι hιg arg a ha
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, hav, deriv_eval₂_const ι hιc x hx]
  have ht₁ := prim_deriv isA u En Ed hchk hC x ρ hx e hR hmem₁
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (primNode isA u), ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · rw [hwx]
      exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
    · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
      · exact Subfield.subset_closure (Or.inr hκ')
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · rw [List.mem_singleton.mp h3]
          exact Subfield.subset_closure
            (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  letI : Differential (NFC.NF f) := ⟨0⟩
  have key := Tower.decide3_expPrim_spec (R := NFC.NF f) (L := E) (fun _ ↦ rfl) (castNF f En)
    (castNF f Ed) _ a hcert ι x (ρ (primNode isA u)) (ρ (.exp arg)) hιc hx
    (by rw [eval₂_castNF, eval₂_castNF]; exact ht₁) htd hτ.2 gen (fun _ ↦ NFC.mk f [0, 1]) t
  have hv : t.ev (Tower.envEE ι x (ρ (primNode isA u)) (ρ (.exp arg))
      fun _ ↦ NFC.mk f [0, 1]) = UE.val x ρ e :=
    toMEkp_val x ρ (.root n (.cst c)) _ _ _ rfl rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

theorem runExpPrimK_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE) (En Ed : CPoly ℚ)
    (arg : UE) (e : UE) (ans : Bool) (h : runExpPrimK fs s n c isA u En Ed arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runExpPrimK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hN, hn⟩, hpc⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκn : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (by simp))
  have hκ' := kappa_deriv n hn c _ hκn
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s n hn c hprod _ hκn
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : expPrimKFor f n c isA u En Ed arg e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact expPrimKFor_spec f n c isA u En Ed arg e b hfb hsub (hmem _ (by simp))
      (hmem _ (by simp)) hpc hC x ρ hx hR hG hκ' hf0

/-! ### The exponential of `λ b(x)`, `λ` the logarithm of a rational constant -/

namespace UE

/-- A polynomial in `x` over `ℚ(λ)`, `λ` the node `rl`. -/
def polyL (rl : UE) : UE → Option (CPoly (RFC.RatFuncC ℚ))
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : RFC.RatFuncC ℚ)]
  | .add a b => (polyL rl a).bind fun p ↦ (polyL rl b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyL rl a).bind fun p ↦ (polyL rl b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyL rl a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyL rl a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .log a => if UE.log a = rl then some [RFC.tvar] else none
  | .root _ _ => none
  | .exp _ => none
  | .atan _ => none

lemma polyL_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (rl : UE)
    (ι : RFC.RatFuncC ℚ →+* E) (hι : ι RFC.tvar = ρ rl) :
    ∀ (a : UE) (p : CPoly (RFC.RatFuncC ℚ)), polyL rl a = some p →
      UE.val x ρ a = eval₂ ι x (toPoly p)
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyL_val x ρ rl ι hι a p₁ h₁, polyL_val x ρ rl ι hι b p₂ h₂, toPoly_add,
      eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyL_val x ρ rl ι hι a p₁ h₁, polyL_val x ρ rl ι hι b p₂ h₂, toPoly_mul,
      eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyL_val x ρ rl ι hι a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [UE.val, polyL_val x ρ rl ι hι a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .log a, p, h => by
    by_cases hr : UE.log a = rl
    · rw [polyL, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [UE.val, hr, ← hι]
      simp [CPoly.toPoly]
    · rw [polyL, if_neg hr] at h
      cases h
  | .root _ _, p, h => by cases h
  | .exp _, p, h => by cases h
  | .atan _, p, h => by cases h

end UE

/-- The values of the evaluation at a constant are constants. -/
lemma evalHom_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (z : E) (hz' : z′ = 0)
    (hz : RFC.Transc (algebraMap ℚ E) z) (r : RFC.RatFuncC ℚ) : (RFC.evalHom hz r)′ = 0 := by
  obtain ⟨a, rfl, -⟩ := RFC.exists_mk r
  rw [RFC.evalHom_quot]
  have hc : ∀ P : ℚ[X], (P.eval₂ (algebraMap ℚ E) z)′ = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add, map_add, hp, hq, add_zero]
    | monomial n c =>
      rw [eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, hz', eq_ratCast,
        Differential.deriv_ratCast_L]
      simp
  rw [Derivation.leibniz_div, hc, hc]
  simp

/-- **The exponential of `λ b(x)`, `λ = log c` for a rational constant `c ≠ 1`** (`cˣ`,
`c^(x²)`): the decision `Tower.decideExp` over `ℚ(λ)` on the tree in `x`, `t = exp(λ b)`,
`λ`. -/
def runExpL (c : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if nodesIn e [.log (.cst c), .exp arg] && decide (c ≠ 1) then
    (polyL (.log (.cst c)) arg).bind fun a ↦
      if trim (CPoly.deriv a) = [] then none
      else
        (toMEnn (.exp arg) (.log (.cst c)) e).map fun t ↦
          Tower.decideExp a (fun _ ↦ RFC.tvar) t
  else none

set_option maxHeartbeats 800000 in
-- the field ℚ(λ) as a field of constants
theorem runExpL_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (c : ℚ) (arg : UE) (e : UE) (ans : Bool) (h : runExpL c arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runExpL at h
  split_ifs at h with hchk
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hda
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN, hc1⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hlam := hR.2.2.1 (.cst c) (hmem _ (List.mem_cons_self ..))
  have hl' : (ρ (.log (.cst c)))′ = 0 := by
    rw [hlam.1]
    change ((c : E))′ / (c : E) = 0
    rw [Differential.deriv_ratCast_L, zero_div]
  have hz : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c))) :=
    hR.2.2.2.2 c (hmem _ (List.mem_cons_self ..)) hc1
  obtain ⟨ι, hιdef⟩ : ∃ ι : RFC.RatFuncC ℚ →+* E, ι = RFC.evalHom hz := ⟨_, rfl⟩
  have hιg : ι RFC.tvar = ρ (.log (.cst c)) := by rw [hιdef]; exact RFC.evalHom_tvar hz
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact evalHom_deriv _ hl' hz r
  have hτ := hR.2.1 arg (hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  have hav := polyL_val x ρ (.log (.cst c)) ι hιg arg a ha
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, hav, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz' : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz'
    rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · rw [hwx]
      exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
    · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
      · exact Subfield.subset_closure (Or.inr hl')
      · rw [List.mem_singleton.mp h2]
        exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ rfl))
  letI : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  have key := Tower.decideExp_spec (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl) a hda ι x
    (ρ (.exp arg)) hιc hx htd hτ.2 gen (fun _ ↦ RFC.tvar) t
  have hv : t.ev (Tower.envE ι x (ρ (.exp arg)) fun _ ↦ RFC.tvar) = UE.val x ρ e :=
    toMEnn_val x ρ _ _ _ rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

/-! ### Expressions in `x`, `log x`, `exp(a(log x))` with an algebraic constant -/

/-- The derivative of a polynomial with constant coefficients at any point. -/
lemma deriv_eval₂_chain {R L : Type*} [Field R] [Field L] [Differential L] (ι : R →+* L)
    (hι : ∀ r, (ι r)′ = 0) (u : L) (P : R[X]) :
    (eval₂ ι u P)′ = eval₂ ι u (derivative P) * u′ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial n a =>
    rw [eval₂_monomial, Derivation.leibniz, hι, derivative_monomial, eval₂_monomial,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, mul_zero, add_zero, nsmul_eq_mul, map_mul, map_natCast]
    ring

namespace UE

/-- A polynomial in the node `ru` with coefficients in `ℚ(κ)`, `κ` the node `rκ`. -/
def polyKu (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ ru : UE) :
    UE → Option (CPoly (NFC.NF f))
  | .x => none
  | .cst q => some [((q : ℚ) : NFC.NF f)]
  | .add a b => (polyKu f rκ ru a).bind fun p ↦ (polyKu f rκ ru b).bind fun q ↦
      some (CPoly.add p q)
  | .mul a b => (polyKu f rκ ru a).bind fun p ↦ (polyKu f rκ ru b).bind fun q ↦
      some (CPoly.mul p q)
  | .neg a => (polyKu f rκ ru a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyKu f rκ ru a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .root n a => if UE.root n a = rκ then some [NFC.mk f [0, 1]] else none
  | .log a => if UE.log a = ru then some [0, 1] else none
  | .exp _ => none
  | .atan _ => none

lemma polyKu_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (rκ ru : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ rκ) :
    ∀ (a : UE) (p : CPoly (NFC.NF f)), polyKu f rκ ru a = some p →
      UE.val x ρ a = eval₂ ι (ρ ru) (toPoly p)
  | .x, p, h => by cases h
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyKu_val x ρ f rκ ru ι hι a p₁ h₁, polyKu_val x ρ f rκ ru ι hι b p₂ h₂,
      toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyKu_val x ρ f rκ ru ι hι a p₁ h₁, polyKu_val x ρ f rκ ru ι hι b p₂ h₂,
      toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyKu_val x ρ f rκ ru ι hι a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [UE.val, polyKu_val x ρ f rκ ru ι hι a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .root n a, p, h => by
    by_cases hr : UE.root n a = rκ
    · rw [polyKu, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [UE.val, hr, ← hι]
      simp [CPoly.toPoly]
    · rw [polyKu, if_neg hr] at h
      cases h
  | .log a, p, h => by
    by_cases hr : UE.log a = ru
    · rw [polyKu, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [UE.val, hr]
      simp [CPoly.toPoly]
    · rw [polyKu, if_neg hr] at h
      cases h
  | .exp _, p, h => by cases h
  | .atan _, p, h => by cases h

/-- The tree over the atoms `0 ↦ ru`, `1 ↦ x`, `2 ↦ rτ`, `3 ↦ rκ`. -/
def toMEu (rκ ru rτ : UE) : UE → Option ME
  | .x => some (ME.atom 1)
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEu rκ ru rτ a).bind fun a' ↦ (toMEu rκ ru rτ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b =>
    (toMEu rκ ru rτ a).bind fun a' ↦ (toMEu rκ ru rτ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEu rκ ru rτ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEu rκ ru rτ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else none
  | .log a => if UE.log a = ru then some (ME.atom 0) else none
  | .exp a => if UE.exp a = rτ then some (ME.atom 2) else none
  | .atan _ => none

lemma toMEu_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rκ ru rτ : UE) (g : ℕ → E)
    (h0 : g 0 = ρ ru) (h1 : g 1 = x) (h2 : g 2 = ρ rτ) (h3 : g 3 = ρ rκ) :
    ∀ (e : UE) (t : ME), toMEu rκ ru rτ e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by
    obtain rfl := Option.some.inj h
    exact h1
  | .cst q, t, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEu_val x ρ rκ ru rτ g h0 h1 h2 h3 a a' h₁,
      toMEu_val x ρ rκ ru rτ g h0 h1 h2 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEu_val x ρ rκ ru rτ g h0 h1 h2 h3 a a' h₁,
      toMEu_val x ρ rκ ru rτ g h0 h1 h2 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEu_val x ρ rκ ru rτ g h0 h1 h2 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEu_val x ρ rκ ru rτ g h0 h1 h2 h3 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = rκ
    · rw [toMEu, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h3]
    · rw [toMEu, if_neg hr] at h
      cases h
  | .log a, t, h => by
    by_cases hr : UE.log a = ru
    · rw [toMEu, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h0]
    · rw [toMEu, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = rτ
    · rw [toMEu, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, UE.val, hr, h2]
    · rw [toMEu, if_neg hr] at h
      cases h
  | .atan _, t, h => by cases h

end UE

/-- The decision in `ℚ(κ)(u)(x)(τ)`, `u = log x`, `x = exp u`, `τ = exp(a(u))`, for `κ` a root
of the factor `f`: two exponentials over `ℚ(κ)(u)` for the derivation `x d/dx`. -/
def logExpKFor (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    (polyKu f (.root n (.cst c)) (.log .x) arg).bind fun a ↦
      if trim (CPoly.deriv a) = [] then none
      else if Tower.expIndZNF f [0, 1] a then
        (toMEu (.root n (.cst c)) (.log .x) (.exp arg) e).bind fun t ↦
          some (Tower.decideExpExp [0, 1] a (fun _ ↦ NFC.mk f [0, 1]) (.mul (.atom 1) t))
      else none
  else none

/-- **An algebraic constant `κ = ⁿ√c`, `log x` and `exp(a(log x))`** (`x^κ`; `sin(log x)` read
with `exp(i log x)`): with `u = log x` as the variable, `x = exp u` and `exp(a(u))` are two
exponentials for the derivation `x d/dx`; the decision for each factor of `kⁿ − c = s ∏ fs`,
when the answers agree. -/
def runLogExpK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) :
    Option Bool :=
  if nodesIn e [.root n (.cst c), .log .x, .exp arg] && decide (0 < n) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (logExpKFor f₀ n c arg e).bind fun b ↦
        if fs'.all (fun f ↦ logExpKFor f n c arg e == some b) then some b else none
  else none

set_option maxHeartbeats 800000 in
-- the number field as a field of constants
theorem logExpKFor_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (f : CPoly ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) (ans : Bool)
    (h : logExpKFor f n c arg e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ [.root n (.cst c), .log .x, .exp arg])
    (hmem₁ : UE.log .x ∈ e.nodes) (hmem₂ : UE.exp arg ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (.root n (.cst c)))′ = 0)
    (hroot : aeval (ρ (.root n (.cst c))) (toPoly f) = 0) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold logExpKFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd2 hind
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have hd1 : trim (CPoly.deriv ([0, 1] : CPoly (NFC.NF f))) ≠ [] := by
    intro h0
    have h1 := congrArg toPoly h0
    rw [toPoly_trim, toPoly_deriv] at h1
    simp [CPoly.toPoly] at h1
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF f →+* E, ι = nfHom f (ρ (.root n (.cst c))) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk f [0, 1]) = ρ (.root n (.cst c)) := by rw [hιdef]; exact nfHom_gen f _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv f _ hroot hκ' r
  have hlog := hR.2.2.1 .x hmem₁
  have hx0 : x ≠ 0 := hlog.2
  have hu' : (ρ (.log .x))′ = 1 / x := by
    rw [hlog.1]
    change x′ / x = 1 / x
    rw [hx]
  have hu : x * (ρ (.log .x))′ = 1 := by rw [hu']; field_simp
  have hτ := hR.2.1 arg hmem₂
  have hav := polyKu_val x ρ f (.root n (.cst c)) (.log .x) ι hιg arg a ha
  have ht₁ : x * x′ = eval₂ ι (ρ (.log .x)) (derivative (toPoly ([0, 1] : CPoly (NFC.NF f)))) *
      x := by
    rw [hx]
    simp [CPoly.toPoly]
  have ht₂ : x * (ρ (.exp arg))′ =
      eval₂ ι (ρ (.log .x)) (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, hav, deriv_eval₂_chain ι hιc]
    linear_combination (eval₂ ι (ρ (.log .x)) (derivative (toPoly a)) * ρ (.exp arg)) * hu
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({ρ (.log .x), x, ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · rw [hwx]
      exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
      · exact Subfield.subset_closure (Or.inr hκ')
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
        · rw [List.mem_singleton.mp h3]
          exact Subfield.subset_closure
            (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  letI : Differential (NFC.NF f) := ⟨0⟩
  have key := Tower.decideExpExp_spec_subst (R := NFC.NF f) (L := E) (fun _ ↦ rfl) [0, 1] a
    hd1 hd2 (Tower.expIndZNF_sound f hind) ι (ρ (.log .x)) x (ρ (.exp arg)) x hx0 hιc hu ht₁ hx0
    ht₂ hτ.2 gen (fun _ ↦ NFC.mk f [0, 1]) t (.atom 1) rfl
  have hv : t.ev (Tower.envEE ι (ρ (.log .x)) x (ρ (.exp arg)) fun _ ↦ NFC.mk f [0, 1]) =
      UE.val x ρ e :=
    toMEu_val x ρ (.root n (.cst c)) (.log .x) (.exp arg) _ rfl rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

theorem runLogExpK_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE) (e : UE) (ans : Bool)
    (h : runLogExpK fs s n c arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runLogExpK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκn : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (by simp))
  have hκ' := kappa_deriv n hn c _ hκn
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s n hn c hprod _ hκn
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : logExpKFor f n c arg e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact logExpKFor_spec f n c arg e b hfb hsub (hmem _ (by simp)) (hmem _ (by simp))
      hC x ρ hx hR hG hκ' hf0

/-! ### A constant factor -/

namespace UE

/-- A constant expression that is not zero: products, inverses and roots of non-zero
rationals. -/
def constNZ : UE → Bool
  | .cst q => decide (q ≠ 0)
  | .mul a b => constNZ a && constNZ b
  | .neg a => constNZ a
  | .inv a => constNZ a
  | .root n a => decide (0 < n) && constNZ a
  | _ => false

end UE

lemma constNZ_ne {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ a : UE, constNZ a = true →
      (∀ n b, UE.root n b ∈ a.nodes → ρ (.root n b) ^ n = UE.val x ρ b) → UE.val x ρ a ≠ 0
  | .cst q, h, _ => by
    simp only [constNZ, decide_eq_true_eq] at h
    exact Rat.cast_ne_zero.mpr h
  | .mul a b, h, hr => by
    simp only [constNZ, Bool.and_eq_true] at h
    exact mul_ne_zero (constNZ_ne x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)))
      (constNZ_ne x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc)))
  | .neg a, h, hr => neg_ne_zero.mpr (constNZ_ne x ρ a h hr)
  | .inv a, h, hr => inv_ne_zero (constNZ_ne x ρ a h hr)
  | .root n a, h, hr => by
    simp only [constNZ, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := hr n a (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h2 := constNZ_ne x ρ a h.2 (fun m c hc ↦ hr m c (List.mem_append_left _ hc))
    intro h0
    change ρ (.root n a) = 0 at h0
    rw [h0, zero_pow h.1.ne'] at h1
    exact h2 h1.symm
  | .x, h, _ => by cases h
  | .add _ _, h, _ => by cases h
  | .exp _, h, _ => by cases h
  | .log _, h, _ => by cases h
  | .atan _, h, _ => by cases h

/-- The nodes of a constant expression have constant values. -/
lemma constE_node_deriv {E : Type*} [Field E] [CharZero E] [Differential E] (x : E)
    (ρ : UE → E) : ∀ a : UE, constE a = true →
      (∀ n b, UE.root n b ∈ a.nodes → ρ (.root n b) ^ n = UE.val x ρ b) →
      ∀ s ∈ a.nodes, (ρ s)′ = 0
  | .x, h, _ => by cases h
  | .cst _, _, _ => fun s hs ↦ by cases hs
  | .add a b, h, hr => fun s hs ↦ by
    simp only [constE, Bool.and_eq_true] at h
    rcases List.mem_append.mp hs with h1 | h1
    · exact constE_node_deriv x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)) s h1
    · exact constE_node_deriv x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc)) s h1
  | .mul a b, h, hr => fun s hs ↦ by
    simp only [constE, Bool.and_eq_true] at h
    rcases List.mem_append.mp hs with h1 | h1
    · exact constE_node_deriv x ρ a h.1 (fun n c hc ↦ hr n c (List.mem_append_left _ hc)) s h1
    · exact constE_node_deriv x ρ b h.2 (fun n c hc ↦ hr n c (List.mem_append_right _ hc)) s h1
  | .neg a, h, hr => constE_node_deriv x ρ a h hr
  | .inv a, h, hr => constE_node_deriv x ρ a h hr
  | .root n a, h, hr => fun s hs ↦ by
    have h' := h
    simp only [constE, Bool.and_eq_true] at h'
    rcases List.mem_append.mp hs with h1 | h1
    · exact constE_node_deriv x ρ a h'.2 (fun m c hc ↦ hr m c (List.mem_append_left _ hc)) s h1
    · rw [List.mem_singleton.mp h1]
      exact constE_deriv x ρ (.root n a) h hr
  | .exp _, h, _ => by cases h
  | .log _, h, _ => by cases h
  | .atan _, h, _ => by cases h

/-- **A constant factor**: `e = a b` with `a` a non-zero constant expression (or `b`); the
certificate decides the other factor. -/
def runConstMul (c : UCert) (e : UE) : Option Bool :=
  match e with
  | .mul a b =>
    if constE a && constNZ a then uRun c b
    else if constE b && constNZ b then uRun c a
    else none
  | _ => none

/-- The integral of a non-zero constant multiple. -/
lemma hei_const_mul_iff {E : Type*} [Field E] [Differential E] (k f : E) (hk : k′ = 0)
    (hk0 : k ≠ 0) : HasElementaryIntegral (k * f) ↔ HasElementaryIntegral f := by
  have hinv : (k⁻¹)′ = 0 := by
    have h1 : (k * k⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hk0]; simp
    rw [Derivation.leibniz, hk, smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hk0
  constructor
  · intro h
    have := h.const_mul k⁻¹ hinv
    rwa [← mul_assoc, inv_mul_cancel₀ hk0, one_mul] at this
  · intro h
    exact h.const_mul k hk

set_option maxHeartbeats 800000 in
-- the nodes of the constant factor are constants of the field
theorem runConstMul_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (c : UCert) (e : UE) (ans : Bool) (h : runConstMul c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  -- the statement for a product `k g` with `k` the constant factor
  have key : ∀ k g : UE, (∀ s ∈ k.nodes, s ∈ e.nodes) → (∀ s ∈ g.nodes, s ∈ e.nodes) →
      (∀ s ∈ e.nodes, s ∈ k.nodes ∨ s ∈ g.nodes) → constE k = true → constNZ k = true →
      uRun c g = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ k * UE.val x ρ g)) := by
    intro k g hkn hgn hall hk hk0 hrun
    have hrk : ∀ n b, UE.root n b ∈ k.nodes → ρ (.root n b) ^ n = UE.val x ρ b :=
      fun n b hb ↦ hR.1 n b (hkn _ hb)
    have hRg : Realizes x ρ g :=
      ⟨fun n b hb ↦ hR.1 n b (hgn _ hb), fun a ha ↦ hR.2.1 a (hgn _ ha),
        fun a ha ↦ hR.2.2.1 a (hgn _ ha), fun a ha ↦ hR.2.2.2.1 a (hgn _ ha),
        fun q hq ↦ hR.2.2.2.2 q (hgn _ hq)⟩
    have hGg : Gen Kc x ρ g := by
      intro z
      refine (IntermediateField.adjoin_le_iff.mpr ?_) (hG z)
      rintro w (rfl | ⟨s, hs, rfl⟩)
      · exact IntermediateField.subset_adjoin Kc _ (Set.mem_insert _ _)
      · rcases hall s hs with h1 | h1
        · obtain ⟨q, hq⟩ := hconst _ (constE_node_deriv x ρ k hk hrk s h1)
          rw [← hq]
          exact (IntermediateField.adjoin Kc _).algebraMap_mem q
        · exact IntermediateField.subset_adjoin Kc _ (Set.mem_insert_of_mem _ ⟨s, h1, rfl⟩)
    rw [hei_const_mul_iff _ _ (constE_deriv x ρ k hk hrk) (constNZ_ne x ρ k hk0 hrk)]
    exact uRun_spec c g ans hrun hC hconst x ρ hx hRg hGg
  unfold runConstMul at h
  cases e with
  | mul a b =>
    simp only at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true] at h1
      exact key a b (fun s hs ↦ List.mem_append_left _ hs) (fun s hs ↦ List.mem_append_right _ hs)
        (fun s hs ↦ List.mem_append.mp hs) h1.1 h1.2 h
    · simp only [Bool.and_eq_true] at h2
      have := key b a (fun s hs ↦ List.mem_append_right _ hs)
        (fun s hs ↦ List.mem_append_left _ hs) (fun s hs ↦ (List.mem_append.mp hs).symm) h2.1
        h2.2 h
      rwa [mul_comm] at this
  | x => cases h
  | cst q => cases h
  | add a b => cases h
  | neg a => cases h
  | inv a => cases h
  | root n a => cases h
  | exp a => cases h
  | log a => cases h
  | atan a => cases h

/-- Certificates: those of `UCert`; `ratK`, a rational function of `x` with algebraic constants
(no certificate); `expK`, the factorisation for an algebraic constant with one exponential. -/
inductive UCert0
  | base (c : UCert)
  | ratK
  | expK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE)
  | expExpK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg₁ arg₂ : UE)
  | atanPrim (u : UE) (En Ed : CPoly ℚ)
  | prim2 (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE) (En₁ Ed₁ En₂ Ed₂ : CPoly ℚ)
  | expPrim (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE)
  | expL (c : ℚ) (arg : UE)
  | logExpK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (arg : UE)
  | constMul (c : UCert)
  | expPrimK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (isA : Bool) (u : UE)
      (En Ed : CPoly ℚ) (arg : UE)

/-- The run of a certificate on an expression. -/
def uRun0 : UCert0 → UE → Option Bool
  | .base c, e => uRun c e
  | .ratK, e => runRatK e
  | .expK fs s n c arg, e => runExpK fs s n c arg e
  | .expExpK fs s n c arg₁ arg₂, e => runExpExpK fs s n c arg₁ arg₂ e
  | .atanPrim u En Ed, e => runAtan u En Ed e
  | .prim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂, e => runPrim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e
  | .expPrim isA u En Ed a, e => runExpPrim isA u En Ed a e
  | .expL c arg, e => runExpL c arg e
  | .logExpK fs s n c arg, e => runLogExpK fs s n c arg e
  | .constMul c, e => runConstMul c e
  | .expPrimK fs s n c isA u En Ed arg, e => runExpPrimK fs s n c isA u En Ed arg e

/-- **One statement**, with the classes over number fields: an answer of `uRun0 c e` is the
decision for the value of `e` in every differential field (in every universe) in which the
nodes of `e` are realized and which is generated over its constants by `x` and their values. -/
theorem uRun0_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (c : UCert0) (e : UE) (ans : Bool) (h : uRun0 c e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  cases c with
  | base c => exact uRun_spec c e ans h hC hconst x ρ hx hR hG
  | ratK => exact runRatK_spec e ans h hC hconst x ρ hx hR
  | expK fs s n c arg => exact runExpK_spec fs s n c arg e ans h hC x ρ hx hR hG
  | expExpK fs s n c arg₁ arg₂ =>
    exact runExpExpK_spec fs s n c arg₁ arg₂ e ans h hC x ρ hx hR hG
  | atanPrim u En Ed => exact runAtan_spec u En Ed e ans h hC x ρ hx hR hG
  | prim2 isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ =>
    exact runPrim2_spec isA₁ u₁ isA₂ u₂ En₁ Ed₁ En₂ Ed₂ e ans h hC x ρ hx hR hG
  | expPrim isA u En Ed a => exact runExpPrim_spec isA u En Ed a e ans h hC x ρ hx hR hG
  | expL c arg => exact runExpL_spec c arg e ans h hC x ρ hx hR hG
  | logExpK fs s n c arg => exact runLogExpK_spec fs s n c arg e ans h hC x ρ hx hR hG
  | constMul c => exact runConstMul_spec c e ans h hC hconst x ρ hx hR hG
  | expPrimK fs s n c isA u En Ed arg =>
    exact runExpPrimK_spec fs s n c isA u En Ed arg e ans h hC x ρ hx hR hG

/-! ### One function on expressions, with the classes over number fields -/

/-- The certificate for an algebraic constant with exponentials: the factorisation of `kⁿ − c`
(`Kron.factorQ`; its factors are certified by `Kron.irredQ` in the run). -/
def autoK (n : ℕ) (c : ℚ) : List (CPoly ℚ) × ℚ :=
  let fs := (Kron.factorQ (n + 1) (powSubC n c)).map trim
  let prod := trim (fs.foldl CPoly.mul [1])
  (fs, 1 / prod.getLastD 1)

/-- The derivative of a primitive node in lowest terms: `u′/(1 + u²)` or `u′/u`, `u = N/D`
(checked by the runs). -/
def primEtaR (isA : Bool) (u : UE) : Option (CPoly ℚ × CPoly ℚ) :=
  (ratOf u).map fun ND ↦
    let num := trim (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
      (CPoly.mul ND.1 (CPoly.deriv ND.2)))
    let den := trim (if isA then CPoly.add (CPoly.mul ND.1 ND.1) (CPoly.mul ND.2 ND.2)
      else CPoly.mul ND.1 ND.2)
    let g := gcdM num den
    (trim (divMod num g).1, trim (divMod den g).1)

/-- The certificate for a product with a constant factor that has a root. -/
def autoConstMul (e : UE) : Option UCert0 :=
  match e with
  | .mul a b =>
    if constE a && constNZ a && !a.nodes.isEmpty then (uAuto b).map .constMul
    else if constE b && constNZ b && !b.nodes.isEmpty then (uAuto a).map .constMul
    else none
  | _ => none

/-- The certificate for a root of a rational number, a primitive node and an exponential. -/
def autoExpPrimK (ns : List UE) : Option UCert0 :=
  match ns.filterMap (fun s ↦ match s with
      | .root n (.cst c) => some (n, c)
      | _ => none),
    ns.filterMap (fun s ↦ match s with
      | .exp a => some a
      | _ => none),
    ns.filterMap (fun s ↦ match s with
      | .log u => some (false, u)
      | .atan u => some (true, u)
      | _ => none) with
  | [(n, c)], [arg], [(isA, u)] =>
    if ns.length = 3 then
      -- `exp(a(log x))` with `log x`: `u = log x` as the variable
      if isA = false ∧ u = .x ∧ UE.log .x ∈ arg.nodes then
        some (.logExpK (autoK n c).1 (autoK n c).2 n c arg)
      else
        (primEtaR isA u).map fun η ↦
          .expPrimK (autoK n c).1 (autoK n c).2 n c isA u η.1 η.2 arg
    else none
  | _, _, _ => none

/-- **The certificate of an expression**, read from its nodes: a rational function with
algebraic constants; one arctangent of a rational function, with another arctangent, a logarithm
or an exponential of a polynomial; one root of a rational number with
one or two exponentials; otherwise the certificate of `uAuto`. No search. -/
def uAuto0 (e : UE) : Option UCert0 :=
  if ratKE e && !e.nodes.isEmpty then some .ratK
  else
    match e.nodes.eraseDups with
    | [.atan u] => (primEtaR true u).map fun η ↦ .atanPrim u η.1 η.2
    | [.atan u, .atan v] =>
      (primEtaR true u).bind fun η₁ ↦ (primEtaR true v).map fun η₂ ↦
        .prim2 true u true v η₁.1 η₁.2 η₂.1 η₂.2
    | [.atan u, .log v] =>
      (primEtaR true u).bind fun η₁ ↦ (primEtaR false v).map fun η₂ ↦
        .prim2 true u false v η₁.1 η₁.2 η₂.1 η₂.2
    | [.log u, .atan v] =>
      (primEtaR false u).bind fun η₁ ↦ (primEtaR true v).map fun η₂ ↦
        .prim2 false u true v η₁.1 η₁.2 η₂.1 η₂.2
    | [.atan u, .exp a] => (primEtaR true u).map fun η ↦ .expPrim true u η.1 η.2 a
    | [.exp a, .atan u] => (primEtaR true u).map fun η ↦ .expPrim true u η.1 η.2 a
    | [.log (.cst c), .exp arg] => some (.expL c arg)
    | [.root n (.cst c), .exp arg] => some (.expK (autoK n c).1 (autoK n c).2 n c arg)
    | [.exp arg, .root n (.cst c)] => some (.expK (autoK n c).1 (autoK n c).2 n c arg)
    | [.root n (.cst c), .exp arg₁, .exp arg₂] =>
      some (.expExpK (autoK n c).1 (autoK n c).2 n c arg₁ arg₂)
    | [.exp arg₁, .root n (.cst c), .exp arg₂] =>
      some (.expExpK (autoK n c).1 (autoK n c).2 n c arg₁ arg₂)
    | ns => (autoExpPrimK ns).orElse fun _ ↦ (uAuto e).map .base

/-- **The decision of an expression**, a function of the expression alone: the certificate of
`uAuto0`, then the reduction of a constant factor. -/
def uDecide0 (e : UE) : Option Bool :=
  ((uAuto0 e).bind fun c ↦ uRun0 c e).orElse fun _ ↦ (autoConstMul e).bind fun c ↦ uRun0 c e

/-- **`uDecide0` is correct.** -/
theorem uDecide0_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecide0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecide0 at h
  rcases h1 : (uAuto0 e).bind fun c ↦ uRun0 c e with _ | b
  · rw [h1] at h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact uRun0_spec c e ans h hC hconst x ρ hx hR hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h1
    exact uRun0_spec c e _ h hC hconst x ρ hx hR hG

end Uni
