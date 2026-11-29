import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# An algebraic constant, the logarithm of a rational number and two exponentials

An expression whose nodes are a root of a rational number `κ = root n (cst c)`, the logarithm
`λ = log (cst d)` of a rational number `d ≠ 1` (transcendental over `ℚ`, a clause of
`Realizes`), and two exponentials `exp(arg₁)`, `exp(arg₂)` of polynomials in `x` over `ℚ(κ, λ)`,
is decided in `ℚ(κ)(λ)(x)(τ₁)(τ₂)` by `Tower.decideExpExp` over the computable constant field
`RFC.RatFuncC (NFC.NF f)` (`f` an irreducible factor of `kⁿ − c`, `λ` the variable): `λ` is
transcendental over `ℚ`, hence over the number field `ℚ(κ)` (`transc_nf`).

With `κ = √−1`, `τ₂ = exp(i b)` this is the class of the rational expressions in `x`, `cˣ`
(or `c^(p(x))`), `sin b`, `cos b`: `2ˣ sin(x)/x`, `3ˣ cos(x)/x²`, `2^(x²) sin x`, through
`runTrigG` (`tDecideKL`, `tDecideKL_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### The constant field `ℚ(κ)(λ)` -/

/-- Is an element of `ℚ(κ)(λ)` a rational number? (Accepts every rational number.) -/
def ratTestKL (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (c : RFC.RatFuncC (NFC.NF f)) :
    Bool :=
  let a : NFC.NF f := (RFC.canon c).1.getD 0 0
  decide (c = algebraMap (NFC.NF f) (RFC.RatFuncC (NFC.NF f)) a) && NFC.ratTest f a

/-- The constants of the tree: `κ`, then `λ`. -/
def csKL (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] : ℕ → RFC.RatFuncC (NFC.NF f)
  | 0 => algebraMap (NFC.NF f) (RFC.RatFuncC (NFC.NF f)) (NFC.mk f [0, 1])
  | _ => RFC.tvar

namespace UE

/-- A polynomial in `x` over `ℚ(κ)(λ)`, `κ` the node `rκ`, `λ` the node `rl`. -/
def polyKL (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ rl : UE) :
    UE → Option (CPoly (RFC.RatFuncC (NFC.NF f)))
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : RFC.RatFuncC (NFC.NF f))]
  | .add a b => (polyKL f rκ rl a).bind fun p ↦ (polyKL f rκ rl b).bind fun q ↦
      some (CPoly.add p q)
  | .mul a b => (polyKL f rκ rl a).bind fun p ↦ (polyKL f rκ rl b).bind fun q ↦
      some (CPoly.mul p q)
  | .neg a => (polyKL f rκ rl a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyKL f rκ rl a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .root n a => if UE.root n a = rκ then some [csKL f 0] else none
  | .log a => if UE.log a = rl then some [RFC.tvar] else none
  | .exp _ => none
  | .atan _ => none

/-- The tree over the atoms `0 ↦ x`, `1 ↦ τ₁`, `2 ↦ τ₂`, `3 ↦ κ`, `4 ↦ λ`. -/
def toMEkl2 (rκ rl rτ₁ rτ₂ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEkl2 rκ rl rτ₁ rτ₂ a).bind fun a' ↦ (toMEkl2 rκ rl rτ₁ rτ₂ b).bind fun b' ↦
      some (ME.add a' b')
  | .mul a b =>
    (toMEkl2 rκ rl rτ₁ rτ₂ a).bind fun a' ↦ (toMEkl2 rκ rl rτ₁ rτ₂ b).bind fun b' ↦
      some (ME.mul a' b')
  | .neg a => (toMEkl2 rκ rl rτ₁ rτ₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEkl2 rκ rl rτ₁ rτ₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = rκ then some (ME.atom 3) else none
  | .exp a =>
    if UE.exp a = rτ₁ then some (ME.atom 1)
    else if UE.exp a = rτ₂ then some (ME.atom 2) else none
  | .log a => if UE.log a = rl then some (ME.atom 4) else none
  | .atan _ => none

end UE

/-- The decision in `ℚ(κ)(λ)(x)(τ₁)(τ₂)` for `κ` a root of the factor `f`. -/
def expExpKLFor (f : CPoly ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    (polyKL f (.root n (.cst c)) (.log (.cst d)) arg₁).bind fun a₁ ↦
      (polyKL f (.root n (.cst c)) (.log (.cst d)) arg₂).bind fun a ↦
        if trim (CPoly.deriv a₁) = [] then none
        else if trim (CPoly.deriv a) = [] then none
        else if Tower.expIndZCheck (ratTestKL f) a₁ a then
          (toMEkl2 (.root n (.cst c)) (.log (.cst d)) (.exp arg₁) (.exp arg₂) e).bind fun t ↦
            some (Tower.decideExpExp a₁ a (csKL f) t)
        else none
  else none

/-- **A root `κ = ⁿ√c`, the logarithm `λ = log d` and two exponentials** with independent
exponents: the decision for each factor of `kⁿ − c = s ∏ fs`, when the answers agree. -/
def runExpExpKL (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE) (e : UE) :
    Option Bool :=
  if nodesIn e [.root n (.cst c), .log (.cst d), .exp arg₁, .exp arg₂] && decide (0 < n) &&
      decide (d ≠ 1) &&
      isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c)) then
    match fs with
    | [] => none
    | f₀ :: fs' =>
      (expExpKLFor f₀ n c d arg₁ arg₂ e).bind fun b ↦
        if fs'.all (fun f ↦ expExpKLFor f n c d arg₁ arg₂ e == some b) then some b else none
  else none

/-- **The decision of an expression with a root of a rational number, the logarithm of a
rational number and two exponentials**, read from its nodes; the two orders of the
exponentials are tried. -/
def kLDecide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match ns.filterMap (fun s ↦ match s with
      | .root n (.cst c) => some (n, c)
      | _ => none),
    ns.filterMap (fun s ↦ match s with
      | .log (.cst d) => some d
      | _ => none),
    ns.filterMap (fun s ↦ match s with
      | .exp a => some a
      | _ => none) with
  | [(n, c)], [d], [a₁, a₂] =>
    if ns.length = 4 then
      (runExpExpKL (autoK n c).1 (autoK n c).2 n c d a₁ a₂ e).orElse fun _ ↦
        runExpExpKL (autoK n c).1 (autoK n c).2 n c d a₂ a₁ e
    else none
  | _, _, _ => none

/-- **Sines and cosines with the logarithm of a rational number**: `runTrigG` with `kLDecide`. -/
def tDecideKL (b : UE) (e : UT) : Option Bool := runTrigG kLDecide b e


/-! ### Correctness -/

/-- The first coefficient of the canonical numerator of a rational number. -/
lemma canon_ratCast_getD {K : Type*} [Field K] [DecidableEq K] [CharZero K] (q : ℚ) :
    (RFC.canon ((q : ℚ) : RFC.RatFuncC K)).1.getD 0 0 = (q : K) := by
  obtain ⟨h0, hm, hcop, hval⟩ := RFC.canon_spec ((q : ℚ) : RFC.RatFuncC K)
  rw [RFC.toRF_ratCast] at hval
  have hq : ((q : ℚ) : RatFunc K) = algebraMap K[X] (RatFunc K) (C (q : K)) := by
    rw [RatFunc.algebraMap_C, map_ratCast]
  rw [hq, eq_div_iff (RFC.algebraMap_ne_zero h0), ← map_mul] at hval
  have he : C (q : K) * toPoly (RFC.canon ((q : ℚ) : RFC.RatFuncC K)).2 =
      toPoly (RFC.canon ((q : ℚ) : RFC.RatFuncC K)).1 :=
    IsFractionRing.injective K[X] (RatFunc K) hval
  obtain ⟨e1, -⟩ := RFC.canon_unique hcop hm isCoprime_one_right monic_one
    (by rw [mul_one]; exact he.symm)
  rw [← coeff_toPoly, e1, coeff_C_zero]

lemma ratTestKL_ratCast (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (q : ℚ) :
    ratTestKL f ((q : ℚ) : RFC.RatFuncC (NFC.NF f)) = true := by
  unfold ratTestKL
  simp only
  rw [canon_ratCast_getD, map_ratCast, NFC.ratTest_ratCast]
  simp

/-- **`λ` transcendental over `ℚ` is transcendental over the number field `ℚ(κ)`.** -/
lemma transc_nf {E : Type*} [Field E] [CharZero E] (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (κ : E) (hκ : aeval κ (toPoly f) = 0) (z : E)
    (hz : RFC.Transc (algebraMap ℚ E) z) : RFC.Transc (nfHom f κ hκ) z := by
  intro P hP h0
  have hf0 : toPoly f ≠ 0 := (Fact.out : Irreducible (toPoly f)).ne_zero
  have hint : IsIntegral ℚ κ := (IsAlgebraic.isIntegral ⟨toPoly f, hf0, hκ⟩)
  haveI : Algebra.IsAlgebraic ℚ ℚ⟮κ⟯ := IntermediateField.isAlgebraic_adjoin_simple hint
  have hmem : ∀ r, nfHom f κ hκ r ∈ ℚ⟮κ⟯ := fun r ↦ by
    rw [nfHom_apply]
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ {κ}
      (Polynomial.aeval_mem_adjoin_singleton ℚ κ)
  let ψ : NFC.NF f →+* ℚ⟮κ⟯ := (nfHom f κ hκ).codRestrict ℚ⟮κ⟯ hmem
  have hcomp : (algebraMap ℚ⟮κ⟯ E).comp ψ = nfHom f κ hκ := RingHom.ext fun _ ↦ rfl
  have halg : IsAlgebraic ℚ⟮κ⟯ z := by
    refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hP, ?_⟩
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  obtain ⟨p, hp0, hp⟩ := halg.restrictScalars ℚ
  exact hz p hp0 (by rwa [aeval_def] at hp)

/-- The values of the evaluation at a constant over a field of constants are constants. -/
lemma evalHomG_deriv {K E : Type*} [Field K] [DecidableEq K] [CharZero K] [Field E] [CharZero E]
    [Differential E] (φ : K →+* E) (hφ : ∀ k, (φ k)′ = 0) (z : E) (hz' : z′ = 0)
    (hz : RFC.Transc φ z) (r : RFC.RatFuncC K) : (RFC.evalHom hz r)′ = 0 := by
  obtain ⟨a, rfl, -⟩ := RFC.exists_mk r
  rw [RFC.evalHom_quot]
  have hc : ∀ P : K[X], (P.eval₂ φ z)′ = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add, map_add, hp, hq, add_zero]
    | monomial n c =>
      rw [eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, hz', hφ]
      simp
  rw [Derivation.leibniz_div, hc, hc]
  simp

namespace UE

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma polyKL_val (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ rl : UE)
    (ι : RFC.RatFuncC (NFC.NF f) →+* E) (hικ : ι (csKL f 0) = ρ rκ)
    (hιl : ι RFC.tvar = ρ rl) :
    ∀ (a : UE) (p : CPoly (RFC.RatFuncC (NFC.NF f))), polyKL f rκ rl a = some p →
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
    rw [UE.val, polyKL_val f rκ rl ι hικ hιl a p₁ h₁, polyKL_val f rκ rl ι hικ hιl b p₂ h₂,
      toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyKL_val f rκ rl ι hικ hιl a p₁ h₁, polyKL_val f rκ rl ι hικ hιl b p₂ h₂,
      toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyKL_val f rκ rl ι hικ hιl a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [UE.val, polyKL_val f rκ rl ι hικ hιl a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .root n a, p, h => by
    by_cases hr : UE.root n a = rκ
    · rw [polyKL, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [UE.val, hr, ← hικ]
      simp [CPoly.toPoly]
    · rw [polyKL, if_neg hr] at h
      cases h
  | .log a, p, h => by
    by_cases hr : UE.log a = rl
    · rw [polyKL, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [UE.val, hr, ← hιl]
      simp [CPoly.toPoly]
    · rw [polyKL, if_neg hr] at h
      cases h
  | .exp _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma toMEkl2_val (rκ rl rτ₁ rτ₂ : UE) (g : ℕ → E) (h0 : g 0 = x) (h1 : g 1 = ρ rτ₁)
    (h2 : g 2 = ρ rτ₂) (h3 : g 3 = ρ rκ) (h4 : g 4 = ρ rl) :
    ∀ (e : UE) (t : ME), toMEkl2 rκ rl rτ₁ rτ₂ e = some t → t.ev g = val x ρ e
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
    rw [ME.ev, val, toMEkl2_val rκ rl rτ₁ rτ₂ g h0 h1 h2 h3 h4 a a' h₁,
      toMEkl2_val rκ rl rτ₁ rτ₂ g h0 h1 h2 h3 h4 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEkl2_val rκ rl rτ₁ rτ₂ g h0 h1 h2 h3 h4 a a' h₁,
      toMEkl2_val rκ rl rτ₁ rτ₂ g h0 h1 h2 h3 h4 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEkl2_val rκ rl rτ₁ rτ₂ g h0 h1 h2 h3 h4 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEkl2_val rκ rl rτ₁ rτ₂ g h0 h1 h2 h3 h4 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = rκ
    · rw [toMEkl2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h3]
    · rw [toMEkl2, if_neg hr] at h
      cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = rτ₁
    · rw [toMEkl2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h1]
    · rw [toMEkl2, if_neg hr] at h
      by_cases hr' : UE.exp a = rτ₂
      · rw [if_pos hr'] at h
        obtain rfl := Option.some.inj h
        rw [ME.ev, val, hr', h2]
      · rw [if_neg hr'] at h
        cases h
  | .log a, t, h => by
    by_cases hr : UE.log a = rl
    · rw [toMEkl2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [ME.ev, val, hr, h4]
    · rw [toMEkl2, if_neg hr] at h
      cases h
  | .atan _, t, h => by cases h

end UE

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the field `ℚ(κ)(λ)` as a field of constants
theorem expExpKLFor_spec (f : CPoly ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE) (e : UE)
    (ans : Bool) (h : expExpKLFor f n c d arg₁ arg₂ e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ [.root n (.cst c), .log (.cst d), .exp arg₁, .exp arg₂])
    (hmem₁ : UE.exp arg₁ ∈ e.nodes) (hmem₂ : UE.exp arg₂ ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hκ' : (ρ (.root n (.cst c)))′ = 0)
    (hroot : aeval (ρ (.root n (.cst c))) (toPoly f) = 0)
    (hl' : (ρ (.log (.cst d)))′ = 0) (hz : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst d)))) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold expExpKLFor at h
  split_ifs at h with hf
  haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
  obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1 hd2 hind
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have hzK := transc_nf f (ρ (.root n (.cst c))) hroot _ hz
  obtain ⟨ι, hιdef⟩ : ∃ ι : RFC.RatFuncC (NFC.NF f) →+* E, ι = RFC.evalHom hzK := ⟨_, rfl⟩
  have hικ : ι (csKL f 0) = ρ (.root n (.cst c)) := by
    rw [hιdef, csKL, RFC.evalHom_cst]
    exact nfHom_gen f _ hroot
  have hιl : ι RFC.tvar = ρ (.log (.cst d)) := by rw [hιdef]; exact RFC.evalHom_tvar hzK
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by
    rw [hιdef]
    exact evalHomG_deriv _ (nfHom_deriv f _ hroot hκ') _ hl' hzK r
  have hτ₁ := hR.2.1 arg₁ hmem₁
  have hτ₂ := hR.2.1 arg₂ hmem₂
  have htd₁ : (ρ (.exp arg₁))′ = eval₂ ι x (derivative (toPoly a₁)) * ρ (.exp arg₁) := by
    rw [hτ₁.1, polyKL_val x ρ f _ _ ι hικ hιl arg₁ a₁ ha₁, deriv_eval₂_const ι hιc x hx]
  have htd₂ : (ρ (.exp arg₂))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg₂) := by
    rw [hτ₂.1, polyKL_val x ρ f _ _ ι hικ hιl arg₂ a ha, deriv_eval₂_const ι hιc x hx]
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
      rcases hs' with rfl | rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inr hl')
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
  letI : Differential (RFC.RatFuncC (NFC.NF f)) := ⟨0⟩
  have key := Tower.decideExpExp_spec (R := RFC.RatFuncC (NFC.NF f)) (L := E) (fun _ ↦ rfl)
    a₁ a hd1 hd2 (Tower.expIndZCheck_sound (ratTestKL f) (ratTestKL_ratCast f) hind) ι x
    (ρ (.exp arg₁)) (ρ (.exp arg₂)) hιc hx htd₁ hτ₁.2 htd₂ hτ₂.2 gen (csKL f) t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp arg₁)) (ρ (.exp arg₂)) (csKL f)) = val x ρ e :=
    toMEkl2_val x ρ (.root n (.cst c)) (.log (.cst d)) (.exp arg₁) (.exp arg₂) _ rfl rfl rfl
      hικ hιl e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

/-- **`runExpExpKL` is correct.** -/
theorem runExpExpKL_spec (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c d : ℚ) (arg₁ arg₂ : UE)
    (e : UE) (ans : Bool) (h : runExpExpKL fs s n c d arg₁ arg₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runExpExpKL at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hN, hn⟩, hd1⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hκn : ρ (.root n (.cst c)) ^ n = (c : E) := hR.1 n (.cst c) (hmem _ (by simp))
  have hκ' := kappa_deriv n hn c _ hκn
  obtain ⟨f, hfs, hf0⟩ := kappa_root fs s n hn c hprod _ hκn
  have hlmem : UE.log (.cst d) ∈ e.nodes := hmem _ (by simp)
  have hlam := hR.2.2.1 (.cst d) hlmem
  have hl' : (ρ (.log (.cst d)))′ = 0 := by
    rw [hlam.1]
    change ((d : E))′ / (d : E) = 0
    rw [Differential.deriv_ratCast_L, zero_div]
  have hz : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst d))) := hR.2.2.2.2 d hlmem hd1
  cases fs with
  | nil => cases h
  | cons f₀ fs' =>
    simp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    have hfb : expExpKLFor f n c d arg₁ arg₂ e = some b := by
      rcases List.mem_cons.mp hfs with rfl | hf'
      · exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf')
    exact expExpKLFor_spec f n c d arg₁ arg₂ e b hfb hsub (hmem _ (by simp)) (hmem _ (by simp))
      hC x ρ hx hR hG hκ' hf0 hl' hz

/-- **`kLDecide` is correct.** -/
theorem kLDecide_spec (e : UE) (ans : Bool) (h : kLDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold kLDecide at h
  dsimp only at h
  split at h
  · split_ifs at h
    rcases h1 : runExpExpKL (autoK _ _).1 (autoK _ _).2 _ _ _ _ _ e with _ | b
    · rw [h1] at h
      exact runExpExpKL_spec _ _ _ _ _ _ _ e ans h hC x ρ hx hR hG
    · rw [h1] at h
      cases h
      exact runExpExpKL_spec _ _ _ _ _ _ _ e _ h1 hC x ρ hx hR hG
  · cases h

/-- **Sines and cosines with the logarithm of a rational number** (`runTrigG_spec`,
`kLDecide_spec`): in every differential field with `S′ = b′C`, `C′ = −b′S`, `S² + C² = 1`. -/
theorem tDecideKL_spec (b : UE) (e : UT) (ans : Bool) (h : tDecideKL b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec kLDecide (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' _ x' ρ' hx' hR' hG' ↦
    kLDecide_spec e₀ ans h hC' x' ρ' hx' hR' hG') b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

end Uni
