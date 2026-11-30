import RischTragerBronstein.Mixed.UnifiedLogK

/-!
# A transcendental constant `μ = exp(i η)` beside `i` and one or two exponentials

The reading of the sines and cosines of arguments `k b + n η` (`η` a rational number) through
`τ = exp(i b)` has a node `μ = exp(i η)` (`US.mu η`, the exponential of the constant `i η`):
`exp(i(k b + n η)) = μⁿ τᵏ`. `Realizes` says only that `μ` is a nonzero constant. When `μ` is
transcendental over `ℚ` — for the functions themselves, `cos η = (μ + 1/μ)/2` is transcendental
by the theorem of Lindemann–Weierstrass (`e^α` is transcendental for algebraic `α ≠ 0`), a
hypothesis here and not an axiom — `ℚ(i)(μ)` embeds in the constants (`RFC.evalHom`) and the
expressions in `x`, `i`, `μ`, `exp(a(x))` (and a second `exp(a₁(x))` with an independent
exponent) are decided by `Tower.decideExp` (`Tower.decideExpExp`) over the computable field
`RFC.RatFuncC (NFC.NF (k² + 1))` (`shE_spec`, `shEE_spec`, `shD_ok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace US

/-- `μ = exp(i η)`: a constant node. -/
def mu (η : ℚ) : UE := .exp (.mul UT.kap (.cst η))

end US

/-- `k² + 1`. -/
def fI : CPoly ℚ := [1, 0, 1]

/-- A polynomial in `x` over a field `R`, the nodes read by `look` as constants. -/
def polyG {R : Type} [Field R] [DecidableEq R] (look : UE → Option R) : UE → Option (CPoly R)
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : R)]
  | .add a b => (polyG look a).bind fun p ↦ (polyG look b).bind fun q ↦ some (CPoly.add p q)
  | .mul a b => (polyG look a).bind fun p ↦ (polyG look b).bind fun q ↦ some (CPoly.mul p q)
  | .neg a => (polyG look a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyG look a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .root n a => (look (.root n a)).map fun r ↦ [r]
  | .exp a => (look (.exp a)).map fun r ↦ [r]
  | .log _ => none
  | .atan _ => none

/-- The tree of an expression, the nodes read by `look` as atoms. -/
def toMEg (look : UE → Option ℕ) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEg look a).bind fun a' ↦ (toMEg look b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEg look a).bind fun a' ↦ (toMEg look b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEg look a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEg look a).bind fun a' ↦ some (ME.inv a')
  | .root n a => (look (.root n a)).map ME.atom
  | .exp a => (look (.exp a)).map ME.atom
  | .log a => (look (.log a)).map ME.atom
  | .atan a => (look (.atan a)).map ME.atom

/-- The constants: `i ↦ k`, `μ ↦ λ` (the variable of `RatFuncC`). -/
def lookKM (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (η : ℚ) (s : UE) :
    Option (RFC.RatFuncC (NFC.NF f)) :=
  if s = UT.kap then some (csKL f 0) else if s = US.mu η then some RFC.tvar else none

/-- **One exponential**: the nodes are `i`, `μ`, `exp arg`; the decision in
`ℚ(i)(μ)(x)(exp arg)`. -/
def shE (η : ℚ) (arg : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η, .exp arg] then
      (polyG (lookKM fI η) arg).bind fun a ↦
        if trim (CPoly.deriv a) = [] then none
        else (toMEg (fun s ↦ if s = .exp arg then some 1 else if s = UT.kap then some 2
            else if s = US.mu η then some 3 else none) e).map fun t ↦
          Tower.decideExp a (csKL fI) t
    else none
  else none

/-- **Two exponentials** with independent exponents: the nodes are `i`, `μ`, `exp arg₁`,
`exp arg₂`; the decision in `ℚ(i)(μ)(x)(exp arg₁)(exp arg₂)`. -/
def shEE (η : ℚ) (arg₁ arg₂ : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ fI = true then
    haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
    if nodesIn e [UT.kap, US.mu η, .exp arg₁, .exp arg₂] then
      (polyG (lookKM fI η) arg₁).bind fun a₁ ↦ (polyG (lookKM fI η) arg₂).bind fun a ↦
        if trim (CPoly.deriv a₁) = [] then none
        else if trim (CPoly.deriv a) = [] then none
        else if Tower.expIndZCheck (ratTestKL fI) a₁ a then
          (toMEg (fun s ↦ if s = .exp arg₁ then some 1 else if s = .exp arg₂ then some 2
              else if s = UT.kap then some 3 else if s = US.mu η then some 4 else none) e).map
            fun t ↦ Tower.decideExpExp a₁ a (csKL fI) t
        else none
    else none
  else none

/-- **The decision after the reading** with `τ = exp(i b)`: one exponential, or `τ` and one
other exponential in the two orders. -/
def shD (η : ℚ) (b : UE) (e : UE) : Option Bool :=
  (shE η (.mul UT.kap b) e).orElse fun _ ↦
    match e.nodes.eraseDups.filterMap (fun s ↦ match s with
        | .exp a => if decide (UE.exp a = UT.tau b) || decide (UE.exp a = US.mu η) then none
          else some a
        | _ => none) with
    | [a] => (shEE η a (.mul UT.kap b) e).orElse fun _ ↦ shEE η (.mul UT.kap b) a e
    | _ => none

/-- A decision function correct on every realization in which `μ = exp(i η)` is
transcendental over `ℚ`. -/
def UOKS (η : ℚ) (D : UE → Option Bool) : Prop :=
  ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
    Transcendental ℚ (ρ (US.mu η)) →
    (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))

/-! ### Correctness -/

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma polyG_val {R : Type} [Field R] [DecidableEq R] (look : UE → Option R) (ι : R →+* E)
    (hl : ∀ s r, look s = some r → ι r = ρ s) :
    ∀ (a : UE) (p : CPoly R), polyG look a = some p → UE.val x ρ a = eval₂ ι x (toPoly p)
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
    rw [UE.val, polyG_val look ι hl a p₁ h₁, polyG_val look ι hl b p₂ h₂, toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyG_val look ι hl a p₁ h₁, polyG_val look ι hl b p₂ h₂, toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyG_val look ι hl a p₁ h₁, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      rw [UE.val, polyG_val look ι hl a p₁ h₁, ← toPoly_trim p₁, hc]
      simp [CPoly.toPoly]
    · cases h
  | .root n a, p, h => by
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, ← hl _ r hr]
    simp [CPoly.toPoly]
  | .exp a, p, h => by
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, ← hl _ r hr]
    simp [CPoly.toPoly]
  | .log _, p, h => by cases h
  | .atan _, p, h => by cases h

lemma toMEg_val (look : UE → Option ℕ) (g : ℕ → E) (h0 : g 0 = x)
    (hl : ∀ s n, look s = some n → g n = ρ s) :
    ∀ (e : UE) (t : ME), toMEg look e = some t → t.ev g = UE.val x ρ e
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
    rw [ME.ev, UE.val, toMEg_val look g h0 hl a a' h₁, toMEg_val look g h0 hl b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEg_val look g h0 hl a a' h₁, toMEg_val look g h0 hl b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEg_val look g h0 hl a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEg_val look g h0 hl a a' h₁]
  | .root n a, t, h => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hl _ m hm
  | .exp a, t, h => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hl _ m hm
  | .log a, t, h => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hl _ m hm
  | .atan a, t, h => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hl _ m hm

end Val

lemma transc_of_transcendental {F : Type*} [Field F] [CharZero F] {z : F}
    (hz : Transcendental ℚ z) : RFC.Transc (algebraMap ℚ F) z :=
  fun P hP h0 ↦ hz ⟨P, hP, by rwa [aeval_def]⟩

lemma aeval_fI {F : Type*} [Field F] [CharZero F] (κ : F) (hκ : κ ^ 2 = ((-1 : ℚ) : F)) :
    aeval κ (toPoly fI) = 0 := by
  simp only [fI, toPoly_cons, toPoly_nil, map_add, map_mul, aeval_X, map_zero,
    mul_zero, add_zero, map_one] at hκ ⊢
  push_cast at hκ
  linear_combination hκ

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The common part: `i`, `μ` in the field and the embedding of `ℚ(i)(μ)`. -/
lemma sh_embed (η : ℚ) (e : UE) (hκm : UT.kap ∈ e.nodes) (hμm : US.mu η ∈ e.nodes)
    (x : E) (ρ : UE → E) (hR : Realizes x ρ e) (hμ : Transcendental ℚ (ρ (US.mu η)))
    [Fact (Irreducible (toPoly fI))] :
    ∃ ι : RFC.RatFuncC (NFC.NF fI) →+* E, (∀ r, (ι r)′ = 0) ∧
      (∀ s r, lookKM fI η s = some r → ι r = ρ s) ∧ ι (csKL fI 0) = ρ UT.kap ∧
      ι (csKL fI 1) = ρ (US.mu η) ∧ (ρ UT.kap)′ = 0 ∧ (ρ (US.mu η))′ = 0 := by
  have hκ2 : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hroot : aeval (ρ UT.kap) (toPoly fI) = 0 := aeval_fI _ hκ2
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκ2
  have hμe := hR.2.1 (.mul UT.kap (.cst η)) hμm
  have hμ' : (ρ (US.mu η))′ = 0 := by
    have h1 : (UE.val x ρ (.mul UT.kap (.cst η)))′ = 0 := by
      change (ρ UT.kap * ((η : ℚ) : E))′ = 0
      rw [Derivation.leibniz, hκ', Differential.deriv_ratCast_L]
      simp
    have h2 := hμe.1
    rw [h1, zero_mul] at h2
    exact h2
  have hz := transc_of_transcendental hμ
  have hzK := transc_nf fI (ρ UT.kap) hroot _ hz
  refine ⟨RFC.evalHom hzK, fun r ↦ evalHomG_deriv _ (nfHom_deriv fI _ hroot hκ') _ hμ' hzK r,
    ?_, ?_, ?_, hκ', hμ'⟩
  · intro s r hs
    unfold lookKM at hs
    split_ifs at hs with h1 h2
    · obtain rfl := Option.some.inj hs
      rw [h1, csKL, RFC.evalHom_cst]
      exact nfHom_gen fI _ hroot
    · obtain rfl := Option.some.inj hs
      rw [h2]
      exact RFC.evalHom_tvar hzK
  · rw [csKL, RFC.evalHom_cst]
    exact nfHom_gen fI _ hroot
  · exact RFC.evalHom_tvar hzK

set_option maxHeartbeats 1600000 in
-- the field `ℚ(i)(μ)` as a field of constants
/-- **`shE` is correct** when `μ` is transcendental. -/
theorem shE_spec (η : ℚ) (arg e : UE) (ans : Bool) (h : shE η arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold shE at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ι, hιc, hl, hικ, hιμ, hκ', hμ'⟩ := sh_embed η e (hmem _ (by simp)) (hmem _ (by simp))
    x ρ hR hμ
  have hτ := hR.2.1 arg (hmem _ (by simp))
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, polyG_val x ρ _ ι hl arg a ha, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure (({x, ρ (.exp arg)} : Set E) ∪ {c : E | c′ = 0}) := by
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
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inr hμ')
      · exact Subfield.subset_closure (Or.inl (Or.inr rfl))
  letI : Differential (RFC.RatFuncC (NFC.NF fI)) := ⟨0⟩
  have key := Tower.decideExp_spec (R := RFC.RatFuncC (NFC.NF fI)) (L := E) (fun _ ↦ rfl)
    a hd1 ι x (ρ (.exp arg)) hιc hx htd hτ.2 gen (csKL fI) t
  have hv : t.ev (Tower.envE ι x (ρ (.exp arg)) (csKL fI)) = val x ρ e := by
    refine toMEg_val x ρ _ _ rfl ?_ e t ht
    intro s n hs
    split_ifs at hs with h1 h2 h3
    · obtain rfl := Option.some.inj hs
      rw [h1]; rfl
    · obtain rfl := Option.some.inj hs
      rw [h2]; exact hικ
    · obtain rfl := Option.some.inj hs
      rw [h3]; exact hιμ
  rw [hv] at key
  exact key.symm

set_option maxHeartbeats 1600000 in
-- the field `ℚ(i)(μ)` as a field of constants
/-- **`shEE` is correct** when `μ` is transcendental. -/
theorem shEE_spec (η : ℚ) (arg₁ arg₂ e : UE) (ans : Bool) (h : shEE η arg₁ arg₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hμ : Transcendental ℚ (ρ (US.mu η))) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold shEE at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fI)) := ⟨Kron.irredQ_sound fI hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1 hd2 hind
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ι, hιc, hl, hικ, hιμ, hκ', hμ'⟩ := sh_embed η e (hmem _ (by simp)) (hmem _ (by simp))
    x ρ hR hμ
  have hτ₁ := hR.2.1 arg₁ (hmem _ (by simp))
  have hτ₂ := hR.2.1 arg₂ (hmem _ (by simp))
  have htd₁ : (ρ (.exp arg₁))′ = eval₂ ι x (derivative (toPoly a₁)) * ρ (.exp arg₁) := by
    rw [hτ₁.1, polyG_val x ρ _ ι hl arg₁ a₁ ha₁, deriv_eval₂_const ι hιc x hx]
  have htd₂ : (ρ (.exp arg₂))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg₂) := by
    rw [hτ₂.1, polyG_val x ρ _ ι hl arg₂ a ha, deriv_eval₂_const ι hιc x hx]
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
      · exact Subfield.subset_closure (Or.inr hκ')
      · exact Subfield.subset_closure (Or.inr hμ')
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
  letI : Differential (RFC.RatFuncC (NFC.NF fI)) := ⟨0⟩
  have key := Tower.decideExpExp_spec (R := RFC.RatFuncC (NFC.NF fI)) (L := E) (fun _ ↦ rfl)
    a₁ a hd1 hd2 (Tower.expIndZCheck_sound (ratTestKL fI) (ratTestKL_ratCast fI) hind) ι x
    (ρ (.exp arg₁)) (ρ (.exp arg₂)) hιc hx htd₁ hτ₁.2 htd₂ hτ₂.2 gen (csKL fI) t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp arg₁)) (ρ (.exp arg₂)) (csKL fI)) = val x ρ e := by
    refine toMEg_val x ρ _ _ rfl ?_ e t ht
    intro s n hs
    split_ifs at hs with h1 h2 h3 h4
    · obtain rfl := Option.some.inj hs
      rw [h1]; rfl
    · obtain rfl := Option.some.inj hs
      rw [h2]; rfl
    · obtain rfl := Option.some.inj hs
      rw [h3]; exact hικ
    · obtain rfl := Option.some.inj hs
      rw [h4]; exact hιμ
  rw [hv] at key
  exact key.symm

end Spec

lemma orElse_some_S {α : Type*} {a : Option α} {f : Unit → Option α} {v : α}
    (h : a.orElse f = some v) : a = some v ∨ f () = some v := by
  cases a with
  | none => exact Or.inr h
  | some u => exact Or.inl h

/-- **`shD` is correct** on every realization in which `μ` is transcendental. -/
theorem shD_ok (η : ℚ) (b : UE) : UOKS η (shD η b) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG hμ
  unfold shD at h
  rcases orElse_some_S h with h | h
  · exact shE_spec η _ e ans h hC x ρ hx hR hG hμ
  · split at h
    · rcases orElse_some_S h with h | h
      · exact shEE_spec η _ _ e ans h hC x ρ hx hR hG hμ
      · exact shEE_spec η _ _ e ans h hC x ρ hx hR hG hμ
    · cases h

end Uni
