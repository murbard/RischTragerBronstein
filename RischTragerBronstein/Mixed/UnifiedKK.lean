import RischTragerBronstein.Mixed.UnifiedLogK
import RischTragerBronstein.Algebraic.NFSplit
import RischTragerBronstein.Algebraic.NFRootsZ

/-!
# Two algebraic constants: the number field `ℚ(κ₁, κ₂)` as a field of constants

An expression whose nodes are two roots of rational numbers `κ₁ = root n₁ (cst c₁)`,
`κ₂ = root n₂ (cst c₂)` and one or two exponentials of polynomials in `x` over `ℚ(κ₁, κ₂)` is
decided in `K(x)(τ)` or `K(x)(τ₁)(τ₂)` by `Tower.decideExp` / `Tower.decideExpExp` over the
computable number field `K = NFC.NF M = ℚ[γ]/(M)`, a primitive element `γ = κ₂ + t κ₁`.

**The certificate** `(M, t, r₁, r₂)` (computed by `kkSearch` with `NFC.extStep` and
`NFC.rootsInZ`, untrusted) is checked by `kkCheck`: `k₁^{n₁} − c₁` and `M` irreducible over `ℚ`
(`Kron.irredQ`), and, in `ℚ[k₁]/(k₁^{n₁} − c₁)[k₂]` reduced modulo `k₂^{n₂} − c₂`,

    M(k₂ + t k₁) ≡ 0,     r₁(k₂ + t k₁) ≡ k₁,     r₂(k₂ + t k₁) ≡ k₂.

These are polynomial identities modulo the defining relations, so they hold for **every** choice
of the roots `κ₁`, `κ₂` that realizes the nodes (`kkCheck_embed`): there is then an embedding
`ι : K → E` with `ι(r₁) = κ₁`, `ι(r₂) = κ₂`, onto constants. When `ℚ(κ₁, κ₂)` has a smaller
degree for some choice of roots (`√2`, `√8`), no irreducible `M` satisfies the first identity
and the check fails — rightly, as the answer can depend on the choice.

* `runExpKK`, `runExpExpKK` (`runExpKK_spec`, `runExpExpKK_spec`);
* `kkDecide` (`kkDecide_spec`, the shape of `uDecide0_spec`): the certificate read from the
  nodes; `tDecideKK := runTrigG kkDecide` (`tDecideKK_spec`): `sin(x)/(x² + √2)`,
  `exp(√2 x) sin(x)/x` (`κ₁ = i`, `κ₂ = √2`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Readings with a map of the constant nodes -/

namespace UE

/-- A polynomial in `x` whose coefficients are rational numbers and the constants `cst s` of
the root nodes `s`. -/
def polyC {R : Type*} [Field R] [DecidableEq R] (cst : UE → Option R) : UE → Option (CPoly R)
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : R)]
  | .add a b => (polyC cst a).bind fun p ↦ (polyC cst b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyC cst a).bind fun p ↦ (polyC cst b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyC cst a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyC cst a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .root n a => (cst (.root n a)).map fun r ↦ [r]
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The tree of an expression, the nodes read as the atoms `atom s`. -/
def toMEc (atom : UE → Option ℕ) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEc atom a).bind fun a' ↦ (toMEc atom b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEc atom a).bind fun a' ↦ (toMEc atom b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEc atom a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEc atom a).bind fun a' ↦ some (ME.inv a')
  | .root n a => (atom (.root n a)).map ME.atom
  | .exp a => (atom (.exp a)).map ME.atom
  | .log a => (atom (.log a)).map ME.atom
  | .atan a => (atom (.atan a)).map ME.atom

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma polyC_val {R : Type*} [Field R] [DecidableEq R] [CharZero R] (cst : UE → Option R)
    (ι : R →+* E) (hι : ∀ s r, cst s = some r → ι r = ρ s) :
    ∀ (a : UE) (p : CPoly R), polyC cst a = some p → UE.val x ρ a = eval₂ ι x (toPoly p)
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
    rw [UE.val, polyC_val cst ι hι a p₁ h₁, polyC_val cst ι hι b p₂ h₂, toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyC_val cst ι hι a p₁ h₁, polyC_val cst ι hι b p₂ h₂, toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyC_val cst ι hι a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [UE.val, polyC_val cst ι hι a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .root n a, p, h => by
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, ← hι _ r hr]
    simp [CPoly.toPoly]
  | .exp _, p, h => by cases h
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma toMEc_val (atom : UE → Option ℕ) (g : ℕ → E) (h0 : g 0 = x)
    (hg : ∀ s k, atom s = some k → g k = ρ s) :
    ∀ (e : UE) (t : ME), toMEc atom e = some t → t.ev g = val x ρ e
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
    rw [ME.ev, val, toMEc_val atom g h0 hg a a' h₁, toMEc_val atom g h0 hg b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEc_val atom g h0 hg a a' h₁, toMEc_val atom g h0 hg b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEc_val atom g h0 hg a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, val, toMEc_val atom g h0 hg a a' h₁]
  | .root n a, t, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ME.ev, val, hg _ k hk]
  | .exp a, t, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ME.ev, val, hg _ k hk]
  | .log a, t, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ME.ev, val, hg _ k hk]
  | .atan a, t, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ME.ev, val, hg _ k hk]

end UE

/-! ### Polynomial identities modulo `kⁿ − c` -/

/-- `p(s)` for `p ∈ ℚ[y]` and `s ∈ K[k]` (Horner). -/
def compQ {K : Type*} [Field K] [DecidableEq K] (p : CPoly ℚ) (s : CPoly K) : CPoly K :=
  p.foldr (fun a acc ↦ CPoly.add [((a : ℚ) : K)] (CPoly.mul acc s)) []

lemma eval₂_compQ {K L : Type*} [Field K] [DecidableEq K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (z : L) (s : CPoly K) :
    ∀ p : CPoly ℚ, eval₂ φ z (toPoly (compQ p s)) = aeval (eval₂ φ z (toPoly s)) (toPoly p)
  | [] => by simp [compQ, CPoly.toPoly]
  | a :: p => by
    have ih := eval₂_compQ φ z s p
    have hc : compQ (a :: p) s = CPoly.add [((a : ℚ) : K)] (CPoly.mul (compQ p s) s) := rfl
    rw [hc, toPoly_add, toPoly_mul, eval₂_add, eval₂_mul, ih, toPoly_cons a p, map_add, map_mul,
      aeval_C, aeval_X]
    simp [CPoly.toPoly, map_ratCast]
    ring

/-- The remainder modulo `kⁿ − c`. -/
def remPow {K : Type*} [Field K] [DecidableEq K] [CharZero K] (P : CPoly K) (n : ℕ) (c : ℚ) :
    CPoly K :=
  (divMod P (EllQuad.liftK (K := K) (powSubC n c))).2

/-- A polynomial with zero remainder modulo `kⁿ − c` vanishes at every root of `kⁿ − c`. -/
lemma eval₂_of_remPow {K L : Type*} [Field K] [DecidableEq K] [CharZero K] [Field L]
    [CharZero L] (φ : K →+* L) (z : L) {n : ℕ} (hn : 0 < n) {c : ℚ} (hz : z ^ n = (c : L))
    (P : CPoly K) (h : isZero (remPow P n c) = true) : eval₂ φ z (toPoly P) = 0 := by
  have hsp := divMod_spec P (EllQuad.liftK (K := K) (powSubC n c))
  unfold remPow at h
  rw [(isZero_iff _).mp h, add_zero] at hsp
  rw [hsp, eval₂_mul, EllQuad.toPoly_liftK, toPoly_powSubC n hn, eval₂_map]
  simp [hz]

/-! ### The number field `ℚ(κ₁, κ₂)` -/

section KK

variable (f₁ M : CPoly ℚ) [Fact (Irreducible (toPoly f₁))] [Fact (Irreducible (toPoly M))]

/-- The primitive element `k₂ + t k₁`, a polynomial in `k₂` over `ℚ[k₁]/(f₁)`. -/
def kkS (t : ℚ) : CPoly (NFC.NF f₁) := [((t : ℚ) : NFC.NF f₁) * NFC.mk f₁ [0, 1], 1]

/-- **The check of the number field `ℚ[γ]/(M)` with `γ = κ₂ + t κ₁`, `κ₁ = r₁(γ)`,
`κ₂ = r₂(γ)`**: three polynomial identities modulo `k₂^{n₂} − c₂` over `ℚ[k₁]/(f₁)`. -/
def kkCheck (n₂ : ℕ) (c₂ t : ℚ) (r₁ r₂ : CPoly ℚ) : Bool :=
  decide (0 < n₂) && isZero (remPow (compQ M (kkS f₁ t)) n₂ c₂) &&
    isZero (remPow (CPoly.sub (compQ (NFC.mk M r₁).1 (kkS f₁ t)) [NFC.mk f₁ [0, 1]]) n₂ c₂) &&
    isZero (remPow (CPoly.sub (compQ (NFC.mk M r₂).1 (kkS f₁ t)) [0, 1]) n₂ c₂)

/-- **The embedding of the checked number field**: for every root `κ₁` of `f₁` and every
`κ₂` with `κ₂^{n₂} = c₂` (constants), an embedding `ι : ℚ[γ]/(M) → E` onto constants with
`ι(r₁) = κ₁`, `ι(r₂) = κ₂`. -/
theorem kkCheck_embed {E : Type*} [Field E] [CharZero E] [Differential E]
    (n₂ : ℕ) (c₂ t : ℚ) (r₁ r₂ : CPoly ℚ) (h : kkCheck f₁ M n₂ c₂ t r₁ r₂ = true)
    (κ₁ κ₂ : E) (hκ₁ : aeval κ₁ (toPoly f₁) = 0) (hκ₂ : κ₂ ^ n₂ = (c₂ : E))
    (hκ₁' : κ₁′ = 0) (hκ₂' : κ₂′ = 0) :
    ∃ ι : NFC.NF M →+* E, ι (NFC.mk M r₁) = κ₁ ∧ ι (NFC.mk M r₂) = κ₂ ∧ ∀ r, (ι r)′ = 0 := by
  simp only [kkCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hM⟩, h1⟩, h2⟩ := h
  have hs : eval₂ (nfHom f₁ κ₁ hκ₁) κ₂ (toPoly (kkS f₁ t)) = (t : E) * κ₁ + κ₂ := by
    simp [kkS, CPoly.toPoly, nfHom_gen, map_ratCast]
  have key : ∀ p : CPoly ℚ, eval₂ (nfHom f₁ κ₁ hκ₁) κ₂ (toPoly (compQ p (kkS f₁ t))) =
      aeval ((t : E) * κ₁ + κ₂) (toPoly p) := fun p ↦ by rw [eval₂_compQ, hs]
  have hθ : aeval ((t : E) * κ₁ + κ₂) (toPoly M) = 0 := by
    rw [← key]; exact eval₂_of_remPow _ κ₂ hn hκ₂ _ hM
  have hθ' : ((t : E) * κ₁ + κ₂)′ = 0 := by
    rw [map_add, Derivation.leibniz, hκ₁', hκ₂', Differential.deriv_ratCast_L]
    simp
  refine ⟨nfHom M _ hθ, ?_, ?_, nfHom_deriv M _ hθ hθ'⟩
  · rw [nfHom_apply, ← key]
    have := eval₂_of_remPow (nfHom f₁ κ₁ hκ₁) κ₂ hn hκ₂ _ h1
    rw [toPoly_sub, eval₂_sub, sub_eq_zero] at this
    rw [this]
    simp [CPoly.toPoly, nfHom_gen]
  · rw [nfHom_apply, ← key]
    have := eval₂_of_remPow (nfHom f₁ κ₁ hκ₁) κ₂ hn hκ₂ _ h2
    rw [toPoly_sub, eval₂_sub, sub_eq_zero] at this
    rw [this]
    simp [CPoly.toPoly]

end KK

/-! ### The runs -/

/-- The constants of the two root nodes. -/
def kkCst {R : Type*} (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (k₁ k₂ : R) (s : UE) : Option R :=
  if s = .root n₁ (.cst c₁) then some k₁ else if s = .root n₂ (.cst c₂) then some k₂ else none

/-- The constants of the tree: `κ₁`, then `κ₂`. -/
def csKK {R : Type*} (k₁ k₂ : R) : ℕ → R
  | 0 => k₁
  | _ => k₂

/-- The atoms with one exponential: `1 ↦ τ`, `2 ↦ κ₁`, `3 ↦ κ₂`. -/
def atomK1 (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (arg : UE) (s : UE) : Option ℕ :=
  if s = .exp arg then some 1
  else if s = .root n₁ (.cst c₁) then some 2
  else if s = .root n₂ (.cst c₂) then some 3 else none

/-- The atoms with two exponentials: `1 ↦ τ₁`, `2 ↦ τ₂`, `3 ↦ κ₁`, `4 ↦ κ₂`. -/
def atomK2 (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (arg₁ arg₂ : UE) (s : UE) : Option ℕ :=
  if s = .exp arg₁ then some 1
  else if s = .exp arg₂ then some 2
  else if s = .root n₁ (.cst c₁) then some 3
  else if s = .root n₂ (.cst c₂) then some 4 else none

/-- The decision in `ℚ(κ₁, κ₂)(x)(τ)`, `ℚ(κ₁, κ₂) = ℚ[γ]/(M)` checked by `kkCheck`. -/
def expKKFor (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ (powSubC n₁ c₁) = true then
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      if kkCheck (powSubC n₁ c₁) M n₂ c₂ t r₁ r₂ then
        (polyC (kkCst n₁ c₁ n₂ c₂ (NFC.mk M r₁) (NFC.mk M r₂)) arg).bind fun a ↦
          if trim (CPoly.deriv a) = [] then none
          else (toMEc (atomK1 n₁ c₁ n₂ c₂ arg) e).bind fun tr ↦
            some (Tower.decideExp a (csKK (NFC.mk M r₁) (NFC.mk M r₂)) tr)
      else none
    else none
  else none

/-- **Two roots of rational numbers and one exponential.** -/
def runExpKK (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg : UE) (e : UE) : Option Bool :=
  if nodesIn e [.root n₁ (.cst c₁), .root n₂ (.cst c₂), .exp arg] && decide (0 < n₁) &&
      decide (0 < n₂) then expKKFor n₁ c₁ n₂ c₂ M t r₁ r₂ arg e
  else none

/-- The decision in `ℚ(κ₁, κ₂)(x)(τ₁)(τ₂)`: two exponentials with exponents independent over
`ℤ` (`Tower.expIndZCheck` with `NFC.ratTest`). -/
def expExpKKFor (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg₁ arg₂ : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ (powSubC n₁ c₁) = true then
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      if kkCheck (powSubC n₁ c₁) M n₂ c₂ t r₁ r₂ then
        (polyC (kkCst n₁ c₁ n₂ c₂ (NFC.mk M r₁) (NFC.mk M r₂)) arg₁).bind fun a₁ ↦
          (polyC (kkCst n₁ c₁ n₂ c₂ (NFC.mk M r₁) (NFC.mk M r₂)) arg₂).bind fun a ↦
            if trim (CPoly.deriv a₁) = [] then none
            else if trim (CPoly.deriv a) = [] then none
            else if Tower.expIndZCheck (NFC.ratTest M) a₁ a then
              (toMEc (atomK2 n₁ c₁ n₂ c₂ arg₁ arg₂) e).bind fun tr ↦
                some (Tower.decideExpExp a₁ a (csKK (NFC.mk M r₁) (NFC.mk M r₂)) tr)
            else none
      else none
    else none
  else none

/-- **Two roots of rational numbers and two exponentials.** -/
def runExpExpKK (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ) (r₁ r₂ : CPoly ℚ)
    (arg₁ arg₂ : UE) (e : UE) : Option Bool :=
  if nodesIn e [.root n₁ (.cst c₁), .root n₂ (.cst c₂), .exp arg₁, .exp arg₂] &&
      decide (0 < n₁) && decide (0 < n₂) then expExpKKFor n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e
  else none

/-! ### The certificate, computed (untrusted: every run checks it) -/

/-- **The primitive element of `ℚ(κ₁, κ₂)`** (untrusted search): `M` from `NFC.extStep`
(Trager's norm, `γ = κ₂ + t κ₁`), then the roots `θ` of `k^{n₁} − c₁` and `α` of `k^{n₂} − c₂`
in `ℚ[γ]/(M)` with `(γ − α)/θ = t` rational, the first that passes `kkCheck`. -/
def kkSearch (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) :
    Option (CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ) :=
  if hf : Kron.irredQ (powSubC n₁ c₁) = true then
    haveI : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
    match NFC.extStep (powSubC n₁ c₁) (EllQuad.liftK (powSubC n₂ c₂)) with
    | none => none
    | some ⟨M, hM⟩ =>
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      let θs := (NFC.rootsInZ M (EllQuad.liftK (powSubC n₁ c₁))).getD []
      let αs := (NFC.rootsInZ M (EllQuad.liftK (powSubC n₂ c₂))).getD []
      θs.findSome? fun θ ↦ αs.findSome? fun α ↦
        if θ = 0 then none
        else
          let q := (NFC.mk M [0, 1] - α) / θ
          if NFC.ratTest M q then
            let t := q.1.getD 0 0
            if kkCheck (powSubC n₁ c₁) M n₂ c₂ t θ.1 α.1 then some (M, t, θ.1, α.1) else none
          else none
  else none

/-- The certificate for the ordered pair of roots `(κ₁, κ₂)`, or for `(κ₂, κ₁)`. -/
def kkCert (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) :
    Option ((ℕ × ℚ) × (ℕ × ℚ) × CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ) :=
  ((kkSearch n₁ c₁ n₂ c₂).map fun r ↦ ((n₁, c₁), (n₂, c₂), r)).orElse fun _ ↦
    (kkSearch n₂ c₂ n₁ c₁).map fun r ↦ ((n₂, c₂), (n₁, c₁), r)

/-- The roots of rational numbers among the nodes `ns`. -/
def nsRoots (ns : List UE) : List (ℕ × ℚ) :=
  ns.filterMap fun s ↦ match s with
    | .root n (.cst c) => some (n, c)
    | _ => none

/-- The logarithms of rational numbers among the nodes `ns`. -/
def nsLogs (ns : List UE) : List ℚ :=
  ns.filterMap fun s ↦ match s with
    | .log (.cst d) => some d
    | _ => none

/-- The arguments of the exponentials among the nodes `ns`. -/
def nsExps (ns : List UE) : List UE :=
  ns.filterMap fun s ↦ match s with
    | .exp a => some a
    | _ => none

/-- **The decision of an expression with two roots of rational numbers and one or two
exponentials**, the certificate read from its nodes (both orders of the exponentials). -/
def kkDecide (e : UE) : Option Bool :=
  match nsRoots e.nodes.eraseDups, nsExps e.nodes.eraseDups with
  | [(n₁, c₁), (n₂, c₂)], [arg] =>
    if e.nodes.eraseDups.length = 3 then
      (kkCert n₁ c₁ n₂ c₂).bind fun ⟨(m₁, d₁), (m₂, d₂), M, t, r₁, r₂⟩ ↦
        runExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ arg e
    else none
  | [(n₁, c₁), (n₂, c₂)], [arg₁, arg₂] =>
    if e.nodes.eraseDups.length = 4 then
      (kkCert n₁ c₁ n₂ c₂).bind fun ⟨(m₁, d₁), (m₂, d₂), M, t, r₁, r₂⟩ ↦
        (runExpExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ arg₁ arg₂ e).orElse fun _ ↦
          runExpExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ arg₂ arg₁ e
    else none
  | _, _ => none

/-- **Sines and cosines with a second algebraic constant**: `runTrigG` with `kkDecide`
(`κ₁`, `κ₂` = `i` and the constant of the expression). -/
def tDecideKK (b : UE) (e : UT) : Option Bool := runTrigG kkDecide b e

/-! ### Correctness -/

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The two roots: constants, `κ₁` a root of `k^{n₁} − c₁`. -/
lemma kk_roots (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (x : E) (ρ : UE → E) (e : UE) (hR : Realizes x ρ e)
    (h₁ : UE.root n₁ (.cst c₁) ∈ e.nodes) (h₂ : UE.root n₂ (.cst c₂) ∈ e.nodes) :
    aeval (ρ (.root n₁ (.cst c₁))) (toPoly (powSubC n₁ c₁)) = 0 ∧
      ρ (.root n₂ (.cst c₂)) ^ n₂ = (c₂ : E) ∧
      (ρ (.root n₁ (.cst c₁)))′ = 0 ∧ (ρ (.root n₂ (.cst c₂)))′ = 0 := by
  have hκ₁n : ρ (.root n₁ (.cst c₁)) ^ n₁ = (c₁ : E) := hR.1 n₁ (.cst c₁) h₁
  have hκ₂n : ρ (.root n₂ (.cst c₂)) ^ n₂ = (c₂ : E) := hR.1 n₂ (.cst c₂) h₂
  refine ⟨?_, hκ₂n, kappa_deriv n₁ hn₁ c₁ _ hκ₁n, kappa_deriv n₂ hn₂ c₂ _ hκ₂n⟩
  rw [toPoly_powSubC n₁ hn₁, map_sub, map_pow, aeval_X, aeval_C, hκ₁n]
  simp

lemma kkCst_spec {R : Type*} (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (k₁ k₂ : R) (ρ : UE → E)
    (ι : R → E) (h₁ : ι k₁ = ρ (.root n₁ (.cst c₁))) (h₂ : ι k₂ = ρ (.root n₂ (.cst c₂))) :
    ∀ s r, kkCst n₁ c₁ n₂ c₂ k₁ k₂ s = some r → ι r = ρ s := by
  intro s r hs
  unfold kkCst at hs
  split_ifs at hs with hs₁ hs₂
  · obtain rfl := Option.some.inj hs; rw [hs₁, h₁]
  · obtain rfl := Option.some.inj hs; rw [hs₂, h₂]

set_option maxHeartbeats 1600000 in
-- the number field `ℚ(κ₁, κ₂)` as a field of constants
/-- **`runExpKK` is correct**, in every realization of the two roots. -/
theorem runExpKK_spec (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ)
    (r₁ r₂ : CPoly ℚ) (arg e : UE) (ans : Bool)
    (h : runExpKK n₁ c₁ n₂ c₂ M t r₁ r₂ arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runExpKK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn₁⟩, hn₂⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨hroot, hκ₂n, hκ₁', hκ₂'⟩ :=
    kk_roots n₁ c₁ n₂ c₂ hn₁ hn₂ x ρ e hR (hmem _ (by simp)) (hmem _ (by simp))
  unfold expKKFor at h
  split_ifs at h with hf hM hk
  have : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨ι, hι₁, hι₂, hιc⟩ := kkCheck_embed _ M n₂ c₂ t r₁ r₂ hk _ _ hroot hκ₂n hκ₁' hκ₂'
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hda
  obtain ⟨tr, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have hτ := hR.2.1 arg (hmem _ (by simp))
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, polyC_val x ρ _ ι (kkCst_spec n₁ c₁ n₂ c₂ _ _ ρ ι hι₁ hι₂) arg a ha,
      deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · have hs' := hsub s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ₁')
      · exact Subfield.subset_closure (Or.inr hκ₂')
      · exact Subfield.subset_closure (Or.inl (Or.inr rfl))
  let _ : Differential (NFC.NF M) := ⟨0⟩
  have key := Tower.decideExp_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) a hda ι x
    (ρ (.exp arg)) hιc hx htd hτ.2 gen (csKK (NFC.mk M r₁) (NFC.mk M r₂)) tr
  have hv : tr.ev (Tower.envE ι x (ρ (.exp arg)) (csKK (NFC.mk M r₁) (NFC.mk M r₂))) =
      val x ρ e := by
    refine toMEc_val x ρ _ _ rfl ?_ e tr ht
    intro s k hs
    unfold atomK1 at hs
    split_ifs at hs with h1 h2 h3 <;> obtain rfl := Option.some.inj hs
    · rw [h1]; rfl
    · rw [h2]; exact hι₁
    · rw [h3]; exact hι₂
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

set_option maxHeartbeats 1600000 in
-- the number field `ℚ(κ₁, κ₂)` as a field of constants
/-- **`runExpExpKK` is correct**, in every realization of the two roots. -/
theorem runExpExpKK_spec (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) (M : CPoly ℚ) (t : ℚ)
    (r₁ r₂ : CPoly ℚ) (arg₁ arg₂ e : UE) (ans : Bool)
    (h : runExpExpKK n₁ c₁ n₂ c₂ M t r₁ r₂ arg₁ arg₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runExpExpKK at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hn₁⟩, hn₂⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨hroot, hκ₂n, hκ₁', hκ₂'⟩ :=
    kk_roots n₁ c₁ n₂ c₂ hn₁ hn₂ x ρ e hR (hmem _ (by simp)) (hmem _ (by simp))
  unfold expExpKKFor at h
  split_ifs at h with hf hM hk
  have : Fact (Irreducible (toPoly (powSubC n₁ c₁))) := ⟨Kron.irredQ_sound _ hf⟩
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨ι, hι₁, hι₂, hιc⟩ := kkCheck_embed _ M n₂ c₂ t r₁ r₂ hk _ _ hroot hκ₂n hκ₁' hκ₂'
  obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1 hd2 hind
  obtain ⟨tr, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have hcst := kkCst_spec n₁ c₁ n₂ c₂ _ _ ρ ι hι₁ hι₂
  have hτ₁ := hR.2.1 arg₁ (hmem _ (by simp))
  have hτ₂ := hR.2.1 arg₂ (hmem _ (by simp))
  have htd₁ : (ρ (.exp arg₁))′ = eval₂ ι x (derivative (toPoly a₁)) * ρ (.exp arg₁) := by
    rw [hτ₁.1, polyC_val x ρ _ ι hcst arg₁ a₁ ha₁, deriv_eval₂_const ι hιc x hx]
  have htd₂ : (ρ (.exp arg₂))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg₂) := by
    rw [hτ₂.1, polyC_val x ρ _ ι hcst arg₂ a ha, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure
      (({x, ρ (.exp arg₁), ρ (.exp arg₂)} : Set E) ∪ {c : E | c′ = 0}) := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
        insert x (ρ '' {s | s ∈ e.nodes})) := hG z
    refine Subfield.closure_le.mpr ?_ hz
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0
      rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · have hs' := hsub s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl
      · exact Subfield.subset_closure (Or.inr hκ₁')
      · exact Subfield.subset_closure (Or.inr hκ₂')
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
  let _ : Differential (NFC.NF M) := ⟨0⟩
  have key := Tower.decideExpExp_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) a₁ a hd1 hd2
    (Tower.expIndZCheck_sound (NFC.ratTest M) (NFC.ratTest_ratCast M) hind) ι x
    (ρ (.exp arg₁)) (ρ (.exp arg₂)) hιc hx htd₁ hτ₁.2 htd₂ hτ₂.2 gen
    (csKK (NFC.mk M r₁) (NFC.mk M r₂)) tr
  have hv : tr.ev (Tower.envEE ι x (ρ (.exp arg₁)) (ρ (.exp arg₂))
      (csKK (NFC.mk M r₁) (NFC.mk M r₂))) = val x ρ e := by
    refine toMEc_val x ρ _ _ rfl ?_ e tr ht
    intro s k hs
    unfold atomK2 at hs
    split_ifs at hs with h1 h2 h3 h4 <;> obtain rfl := Option.some.inj hs
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h3]; exact hι₁
    · rw [h4]; exact hι₂
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

/-- **`kkDecide` is correct** (the shape of `uDecide0_spec`): every answer is the decision, in
every realization of the nodes — whatever roots realize `κ₁`, `κ₂`. -/
theorem kkDecide_spec (e : UE) (ans : Bool) (h : kkDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold kkDecide at h
  dsimp only at h
  split at h
  · split_ifs at h
    obtain ⟨⟨⟨m₁, d₁⟩, ⟨m₂, d₂⟩, M, t, r₁, r₂⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runExpKK_spec m₁ d₁ m₂ d₂ M t r₁ r₂ _ e ans h hC x ρ hx hR hG
  · split_ifs at h
    obtain ⟨⟨⟨m₁, d₁⟩, ⟨m₂, d₂⟩, M, t, r₁, r₂⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    rcases h1 : runExpExpKK m₁ d₁ m₂ d₂ M t r₁ r₂ _ _ e with _ | b
    · rw [h1] at h
      exact runExpExpKK_spec m₁ d₁ m₂ d₂ M t r₁ r₂ _ _ e ans h hC x ρ hx hR hG
    · rw [h1] at h
      cases h
      exact runExpExpKK_spec m₁ d₁ m₂ d₂ M t r₁ r₂ _ _ e _ h1 hC x ρ hx hR hG
  · cases h

/-- **Sines and cosines with a second algebraic constant** (`runTrigG_spec`,
`kkDecide_spec`): in every differential field with `S′ = b′C`, `C′ = −b′S`, `S² + C² = 1`. -/
theorem tDecideKK_spec (b : UE) (e : UT) (ans : Bool) (h : tDecideKK b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec kkDecide (fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' _ x' ρ' hx' hR' hG' ↦
    kkDecide_spec e₀ ans h hC' x' ρ' hx' hR' hG') b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Spec

end Uni
