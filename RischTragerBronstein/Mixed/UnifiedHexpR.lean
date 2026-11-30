import RischTragerBronstein.Mixed.UnifiedHexp

/-!
# The exponential of a primitive plus a rational function: `exp(x) asin(x)` in `u = tan(t/2)`

The mirror of `UnifiedHexp` with a rational part: two nodes, a primitive `t₁ = atan u` or `log u`
(`u ∈ ℚ(x)`, `t₁′ = En/Ed`) and `t₂ = exp a` with `a = q t₁ + N(x)/D(x)` (`linNodeR`), so that
`t₂′ = (q En/Ed + (N/D)′) t₂ = (Gn/Gd) t₂`: a hyperexponential over `ℚ(x)`, the shape `hexpPrim`
of `Tower.decide3` (`Tower.decide3_hexpPrim_spec`). Such towers come from the readings of
`exp(x) asin(x)`, `exp(x) acos(x)²` in `u = tan(asin(x)/2)` or `u = √(1 − x²)/(1 + x)`:
`exp(2u/(1 + u²))`, `atan u`.

* `runHexpPrimR`, `runHexpPrimR_spec`: the certificate run;
* `hexpDecideR`, `hexpDecideR_spec`: the decision as a function of the expression alone.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `a = q · n + N/D` for an expression without sum at the top: `n`, `q · n`, or a rational
expression. -/
def linBaseR (n a : UE) : Option (ℚ × CPoly ℚ × CPoly ℚ) :=
  if a = n then some (1, [], [1])
  else
    match cstMul? n a with
    | some q => some (q, [], [1])
    | none => (ratOf a).map fun ND ↦ (0, ND.1, ND.2)

/-- `a = q · n + N/D`: the coefficient of the node `n` and the rational part. -/
def linNodeR (n : UE) : UE → Option (ℚ × CPoly ℚ × CPoly ℚ)
  | .add a b =>
    (linNodeR n a).bind fun r₁ ↦ (linNodeR n b).map fun r₂ ↦
      (r₁.1 + r₂.1, CPoly.add (CPoly.mul r₁.2.1 r₂.2.2) (CPoly.mul r₂.2.1 r₁.2.2),
        CPoly.mul r₁.2.2 r₂.2.2)
  | .x => linBaseR n .x
  | .cst q => linBaseR n (.cst q)
  | .mul a b => linBaseR n (.mul a b)
  | .neg a => linBaseR n (.neg a)
  | .inv a => linBaseR n (.inv a)
  | .root k a => linBaseR n (.root k a)
  | .exp a => linBaseR n (.exp a)
  | .log a => linBaseR n (.log a)
  | .atan a => linBaseR n (.atan a)

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
  (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0)

include hP in
lemma linBaseR_val (n a : UE) (r : ℚ × CPoly ℚ × CPoly ℚ) (h : linBaseR n a = some r) :
    P x r.2.2 ≠ 0 ∧ UE.val x ρ a = (r.1 : E) * UE.val x ρ n + P x r.2.1 / P x r.2.2 := by
  unfold linBaseR at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    refine ⟨by rw [P_one]; exact one_ne_zero, ?_⟩
    rw [h1, P_nil, P_one]
    simp
  · rcases hq : cstMul? n a with _ | q
    · rw [hq] at h
      obtain ⟨ND, hND, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hP _ (ratOf_den a ND hND), by rw [ratOf_val x ρ hP a ND hND]; simp⟩
    · rw [hq] at h
      obtain rfl := Option.some.inj h
      refine ⟨by rw [P_one]; exact one_ne_zero, ?_⟩
      rw [cstMul?_spec n a q hq, P_nil, P_one]
      simp [UE.val]

include hP in
lemma linNodeR_val (n : UE) : ∀ (a : UE) (r : ℚ × CPoly ℚ × CPoly ℚ), linNodeR n a = some r →
    P x r.2.2 ≠ 0 ∧ UE.val x ρ a = (r.1 : E) * UE.val x ρ n + P x r.2.1 / P x r.2.2
  | .add a b, r, h => by
    rw [linNodeR] at h
    obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hd₁, hv₁⟩ := linNodeR_val n a r₁ h₁
    obtain ⟨hd₂, hv₂⟩ := linNodeR_val n b r₂ h₂
    refine ⟨by rw [P_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [UE.val]
    rw [hv₁, hv₂, P_add, P_mul, P_mul, P_mul]
    push_cast
    field_simp
    ring
  | .x, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .cst q, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .mul a b, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .neg a, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .inv a, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .root k a, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .exp a, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .log a, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)
  | .atan a, r, h => linBaseR_val x ρ hP n _ r (by simpa only [linNodeR] using h)

end Val

/-- `(N/D)′ D² = N′ D − N D′`. -/
def ratDerN (N D : CPoly ℚ) : CPoly ℚ :=
  CPoly.sub (CPoly.mul (CPoly.deriv N) D) (CPoly.mul N (CPoly.deriv D))

/-- `Gn/Gd = q En/Ed + (N/D)′`, with `Gd ≠ 0`: `Gn Ed D² = (q En D² + (N′D − N D′) Ed) Gd`. -/
def hexpChkR (q : ℚ) (N D En Ed Gn Gd : CPoly ℚ) : Bool :=
  !isZero Gd && isZero (CPoly.sub (CPoly.mul (CPoly.mul Gn Ed) (CPoly.mul D D))
    (CPoly.mul (CPoly.add (CPoly.smul q (CPoly.mul En (CPoly.mul D D)))
      (CPoly.mul (ratDerN N D) Ed)) Gd))

/-- **A primitive and the exponential of `q t₁ + N/D`**: the nodes of `e` are the primitive
`atan u` or `log u` (`isA`), with derivative `En/Ed`, and `exp a`, `a = q t₁ + N/D` with
logarithmic derivative `Gn/Gd`; the decision is `Tower.decide3` of the shape `hexpPrim`. -/
def runHexpPrimR (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ) (e : UE) :
    Option Bool :=
  if nodesIn e [primNode isA u, .exp a] && primChk isA u En Ed && !isZero En && !isZero Ed then
    (linNodeR (primNode isA u) a).bind fun r ↦
      if hexpChkR r.1 r.2.1 r.2.2 En Ed Gn Gd &&
          (Tower.Tower3Spec.hexpPrim En Ed (CPoly.integrateRational En Ed) Gn Gd μ).certs then
        (toMEnn (primNode isA u) (.exp a) e).map fun t ↦
          Tower.decide3 (.hexpPrim En Ed (CPoly.integrateRational En Ed) Gn Gd μ) (fun _ ↦ 0) t
      else none
  else none

set_option maxHeartbeats 1600000 in
-- the derivative of the exponent, then the tree decision
theorem runHexpPrimR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ) (e : UE)
    (ans : Bool) (h : runHexpPrimR isA u En Ed a Gn Gd μ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runHexpPrimR at h
  split_ifs at h with hchk
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk hcert
  obtain ⟨⟨⟨hN, hc₁⟩, hEn⟩, hEd⟩ := hchk
  obtain ⟨hη, hcert⟩ := hcert
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have ht₁ := prim_deriv isA u En Ed hc₁ hC x ρ hx e hR (hmem _ (List.mem_cons_self ..))
  have hex := hR.2.1 a (hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  have hPne : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  simp only [hexpChkR, Bool.and_eq_true, Bool.not_eq_true'] at hη
  obtain ⟨hGd, hcross⟩ := hη
  have hn : UE.val x ρ (primNode isA u) = ρ (primNode isA u) := by cases isA <;> rfl
  obtain ⟨hD0, hval⟩ := linNodeR_val x ρ hPne (primNode isA u) a r hr
  rw [hn] at hval
  have hdP : ∀ p : CPoly ℚ, (P x p)′ = P x (CPoly.deriv p) := fun p ↦ by
    unfold P
    rw [toPoly_deriv]
    exact Differential.deriv_aeval_rat x hx _
  have hcr : P x Gn * P x Ed * (P x r.2.2 * P x r.2.2) =
      ((r.1 : E) * (P x En * (P x r.2.2 * P x r.2.2)) +
        (P x (CPoly.deriv r.2.1) * P x r.2.2 - P x r.2.1 * P x (CPoly.deriv r.2.2)) * P x Ed) *
        P x Gd := by
    have h0 := (isZero_iff _).mp hcross
    have hP0 : P x (CPoly.sub (CPoly.mul (CPoly.mul Gn Ed) (CPoly.mul r.2.2 r.2.2))
        (CPoly.mul (CPoly.add (CPoly.smul r.1 (CPoly.mul En (CPoly.mul r.2.2 r.2.2)))
          (CPoly.mul (ratDerN r.2.1 r.2.2) Ed)) Gd)) = 0 := by
      unfold P
      rw [h0, map_zero]
    simp only [ratDerN, P_sub, P_mul, P_add, P_smul] at hP0
    exact sub_eq_zero.mp hP0
  have hda : (UE.val x ρ a)′ = P x Gn / P x Gd := by
    rw [hval]
    have hEd' := hPne Ed hEd
    have hGd' := hPne Gd hGd
    simp only [map_add, Derivation.leibniz, smul_eq_mul, Differential.deriv_ratCast_L, mul_zero,
      add_zero]
    rw [ht₁, Derivation.leibniz_div, hdP, hdP]
    simp only [smul_eq_mul]
    field_simp
    linear_combination -hcr
  have ht₂ : (ρ (.exp a))′ = P x Gn / P x Gd * ρ (.exp a) := by rw [hex.1, hda]
  have h₁ne : ρ (primNode isA u) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ht₁
    exact (div_ne_zero (hPne En hEn) (hPne Ed hEd)) ht₁.symm
  let dQ : Differential ℚ := ⟨0⟩
  have key := Tower.decide3_hexpPrim_spec (R := ℚ) (L := E) (fun _ ↦ rfl) En Ed _ Gn Gd μ hcert
    (algebraMap ℚ E) x (ρ (primNode isA u)) (ρ (.exp a))
    (fun r ↦ by rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) hx
    (by rw [← aeval_def, ← aeval_def]; exact ht₁) (by rw [← aeval_def, ← aeval_def]; exact ht₂)
    h₁ne hex.2 (gen_two hC x ρ e _ _ hsub hG) (fun _ ↦ 0) t
  rw [toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht] at key
  exact key.symm

/-- The certificate read from the primitive `atan u` / `log u` and the exponent `a`. -/
def hexpTryR (isA : Bool) (u a e : UE) : Option Bool :=
  (primEtaR isA u).bind fun η ↦
    (linNodeR (primNode isA u) a).bind fun r ↦
      let D2 := CPoly.mul r.2.2 r.2.2
      let num := trim (CPoly.add (CPoly.smul r.1 (CPoly.mul η.1 D2))
        (CPoly.mul (ratDerN r.2.1 r.2.2) η.2))
      let den := trim (CPoly.mul η.2 D2)
      let g := gcdM num den
      let Gn := trim (divMod num g).1
      let Gd := trim (divMod den g).1
      runHexpPrimR isA u η.1 η.2 a Gn Gd
        (CPoly.findMu (CPoly.simplePart Gd) (CPoly.residuePolyW Gn Gd)) e

/-- **The decision for an expression in a primitive and the exponential of a combination of it
and a rational function**, a function of the expression alone. -/
def hexpDecideR (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun n ↦
    match n with
    | .exp a =>
      e.nodes.eraseDups.findSome? fun m ↦
        match m with
        | .atan u => hexpTryR true u a e
        | .log u => hexpTryR false u a e
        | _ => none
    | _ => none

/-- **`hexpDecideR` is correct.** -/
theorem hexpDecideR_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : hexpDecideR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have key : ∀ (isA : Bool) (u a : UE), hexpTryR isA u a e = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := fun isA u a h ↦ by
    unfold hexpTryR at h
    obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runHexpPrimR_spec isA u η.1 η.2 a _ _ _ e ans h hC x ρ hx hR hG
  unfold hexpDecideR at h
  obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some h
  cases n with
  | exp a =>
    obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some hn
    cases m with
    | atan u => exact key true u a hm
    | log u => exact key false u a hm
    | _ => cases hm
  | _ => cases hn

end Uni
