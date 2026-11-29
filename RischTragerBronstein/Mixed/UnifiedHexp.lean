import RischTragerBronstein.Mixed.UnifiedConst
import RischTragerBronstein.Computable.Tree3All

/-!
# The exponential of a primitive: `exp(atan x)`, `exp(x + atan x)`, `exp(2 atan x)/x`

The expression has two nodes: a primitive `t₁ = atan u` or `log u` (`u ∈ ℚ(x)`, `t₁′ = En/Ed`)
and `t₂ = exp a` with `a = q t₁ + p(x)` (`linNode`), so that `t₂′ = (q En/Ed + p′) t₂ = (Gn/Gd) t₂`:
a hyperexponential over `ℚ(x)` whose logarithmic derivative has simple poles with residues
that are not rational (`± q/(2i)` for `atan`). This is the shape `hexpPrim` of `Tower.decide3`
(`Tower.decide3_spec`, every shape with its certificates: `hyperexpMonomialCheck` with an
annihilator `μ` of the residues).

* `Tower.decide3_hexpPrim_spec`: the tree decision in natural form;
* `runHexpPrim`, `runHexpPrim_spec`: the certificate run on a unified expression;
* `hexpDecide`, `hexpDecide_spec`: the decision as a function of the expression alone.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower

open Differential CPoly GenAnti

universe u

variable {R : Type u} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type u} [Field L] [Differential L]

/-- **A primitive and a hyperexponential over `R(x)`, in any differential field**: the tree
decision (`t₁′ = En₁/Ed₁`, `t₂′ = (Gn/Gd) t₂`). -/
theorem decide3_hexpPrim_spec (h0 : ∀ r : R, r′ = 0) (En₁ Ed₁ : CPoly R)
    (Iη₁ : RationalIntegral R) (Gn Gd μ : CPoly R)
    (hc : (Tower3Spec.hexpPrim En₁ Ed₁ Iη₁ Gn Gd μ).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly En₁) / eval₂ ι x (toPoly Ed₁))
    (ht₂ : t₂′ = eval₂ ι x (toPoly Gn) / eval₂ ι x (toPoly Gd) * t₂)
    (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.hexpPrim En₁ Ed₁ Iη₁ Gn Gd μ) cs e = true := by
  classical
  letI iK₁ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  exact decide3_spec h0 _ hc ι x t₁ t₂ hι hx h₁ h₂
    (fun inj₁ ↦ by
      change _ = eval₂ _ _ (C (primEta En₁ Ed₁))
      rw [eval₂_C, primEta, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁)
    (fun inj₁ inj₂ ↦ by
      change _ = eval₂ _ _
        (C (algebraMap (RatFunc R) (RatFunc (RatFunc R))
          (algebraMap R[X] (RatFunc R) (toPoly Gn) / algebraMap R[X] (RatFunc R) (toPoly Gd))) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, liftT_C, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₂)
    gen cs e

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `a = q · n` with `q` a constant. -/
def cstMul? (n : UE) : UE → Option ℚ
  | .mul (.cst q) b => if b = n then some q else none
  | _ => none

lemma cstMul?_spec (n a : UE) (q : ℚ) (h : cstMul? n a = some q) : a = .mul (.cst q) n := by
  unfold cstMul? at h
  split at h
  · split_ifs at h with hb
    obtain rfl := Option.some.inj h
    rw [hb]
  · cases h

/-- `a = q · n + p(x)` for an expression without sum at the top: `n`, `q · n`, or a polynomial. -/
def linBase (n a : UE) : Option (ℚ × CPoly ℚ) :=
  if a = n then some (1, [])
  else
    match cstMul? n a with
    | some q => some (q, [])
    | none => (polyOf a).map fun p ↦ (0, p)

/-- `a = q · n + p(x)`: the coefficient of the node `n` and the polynomial part. -/
def linNode (n : UE) : UE → Option (ℚ × CPoly ℚ)
  | .add a b =>
    (linNode n a).bind fun r₁ ↦ (linNode n b).map fun r₂ ↦ (r₁.1 + r₂.1, CPoly.add r₁.2 r₂.2)
  | .x => linBase n .x
  | .cst q => linBase n (.cst q)
  | .mul a b => linBase n (.mul a b)
  | .neg a => linBase n (.neg a)
  | .inv a => linBase n (.inv a)
  | .root k a => linBase n (.root k a)
  | .exp a => linBase n (.exp a)
  | .log a => linBase n (.log a)
  | .atan a => linBase n (.atan a)

section Val

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)

lemma linBase_val (n a : UE) (r : ℚ × CPoly ℚ) (h : linBase n a = some r) :
    UE.val x ρ a = (r.1 : E) * UE.val x ρ n + P x r.2 := by
  unfold linBase at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    rw [h1, P_nil]
    simp
  · rcases hq : cstMul? n a with _ | q
    · rw [hq] at h
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [polyOf_val x ρ a p hp]
      simp
    · rw [hq] at h
      obtain rfl := Option.some.inj h
      rw [cstMul?_spec n a q hq, P_nil]
      simp [UE.val]

lemma linNode_val (n : UE) : ∀ (a : UE) (r : ℚ × CPoly ℚ), linNode n a = some r →
    UE.val x ρ a = (r.1 : E) * UE.val x ρ n + P x r.2
  | .add a b, r, h => by
    rw [linNode] at h
    obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val]
    rw [linNode_val n a r₁ h₁, linNode_val n b r₂ h₂, P_add]
    push_cast
    ring
  | .x, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .cst q, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .mul a b, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .neg a, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .inv a, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .root k a, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .exp a, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .log a, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)
  | .atan a, r, h => linBase_val x ρ n _ r (by simpa only [linNode] using h)

end Val

/-- `Gn/Gd = q En/Ed + p′`, with `Gd ≠ 0`. -/
def hexpChk (q : ℚ) (p En Ed Gn Gd : CPoly ℚ) : Bool :=
  !isZero Gd && isZero (CPoly.sub (CPoly.mul Gn Ed)
    (CPoly.mul (CPoly.add (CPoly.smul q En) (CPoly.mul (CPoly.deriv p) Ed)) Gd))

/-- **A primitive and the exponential of `q t₁ + p(x)`**: the nodes of `e` are the primitive
`atan u` or `log u` (`isA`), with derivative `En/Ed`, and `exp a`, `a = q t₁ + p` with
logarithmic derivative `Gn/Gd`; the decision is `Tower.decide3` of the shape `hexpPrim`. -/
def runHexpPrim (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ) (e : UE) :
    Option Bool :=
  if nodesIn e [primNode isA u, .exp a] && primChk isA u En Ed && !isZero En && !isZero Ed then
    (linNode (primNode isA u) a).bind fun r ↦
      if hexpChk r.1 r.2 En Ed Gn Gd &&
          (Tower.Tower3Spec.hexpPrim En Ed (CPoly.integrateRational En Ed) Gn Gd μ).certs then
        (toMEnn (primNode isA u) (.exp a) e).map fun t ↦
          Tower.decide3 (.hexpPrim En Ed (CPoly.integrateRational En Ed) Gn Gd μ) (fun _ ↦ 0) t
      else none
  else none

set_option maxHeartbeats 1600000 in
-- the derivative of the exponent, then the tree decision
theorem runHexpPrim_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ) (e : UE)
    (ans : Bool) (h : runHexpPrim isA u En Ed a Gn Gd μ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runHexpPrim at h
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
  simp only [hexpChk, Bool.and_eq_true, Bool.not_eq_true'] at hη
  obtain ⟨hGd, hcross⟩ := hη
  have hn : UE.val x ρ (primNode isA u) = ρ (primNode isA u) := by cases isA <;> rfl
  have hval := linNode_val x ρ (primNode isA u) a r hr
  rw [hn] at hval
  have hPd : (P x r.2)′ = P x (CPoly.deriv r.2) := by
    unfold P
    rw [toPoly_deriv]
    exact Differential.deriv_aeval_rat x hx _
  have hcr : P x Gn * P x Ed = ((r.1 : E) * P x En + P x (CPoly.deriv r.2) * P x Ed) * P x Gd := by
    have h0 := (isZero_iff _).mp hcross
    have hP0 : P x (CPoly.sub (CPoly.mul Gn Ed)
        (CPoly.mul (CPoly.add (CPoly.smul r.1 En) (CPoly.mul (CPoly.deriv r.2) Ed)) Gd)) = 0 := by
      unfold P
      rw [h0, map_zero]
    rw [P_sub, P_mul, P_mul, P_add, P_smul, P_mul] at hP0
    exact sub_eq_zero.mp hP0
  have hda : (UE.val x ρ a)′ = P x Gn / P x Gd := by
    rw [hval]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, Differential.deriv_ratCast_L, mul_zero,
      add_zero, ht₁, hPd]
    have hEd' := hPne Ed hEd
    have hGd' := hPne Gd hGd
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
def hexpTry (isA : Bool) (u a e : UE) : Option Bool :=
  (primEtaR isA u).bind fun η ↦
    (linNode (primNode isA u) a).bind fun r ↦
      let num := trim (CPoly.add (CPoly.smul r.1 η.1) (CPoly.mul (CPoly.deriv r.2) η.2))
      let g := gcdM num η.2
      let Gn := trim (divMod num g).1
      let Gd := trim (divMod η.2 g).1
      runHexpPrim isA u η.1 η.2 a Gn Gd
        (CPoly.findMu (CPoly.simplePart Gd) (CPoly.residuePolyW Gn Gd)) e

/-- **The decision for an expression in a primitive and the exponential of a combination of it
and a polynomial**, a function of the expression alone. -/
def hexpDecide (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun n ↦
    match n with
    | .exp a =>
      e.nodes.eraseDups.findSome? fun m ↦
        match m with
        | .atan u => hexpTry true u a e
        | .log u => hexpTry false u a e
        | _ => none
    | _ => none

/-- **`hexpDecide` is correct.** -/
theorem hexpDecide_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : hexpDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have key : ∀ (isA : Bool) (u a : UE), hexpTry isA u a e = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := fun isA u a h ↦ by
    unfold hexpTry at h
    obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runHexpPrim_spec isA u η.1 η.2 a _ _ _ e ans h hC x ρ hx hR hG
  unfold hexpDecide at h
  obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some h
  split at hn
  · obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some hn
    split at hm
    · exact key true _ _ hm
    · exact key false _ _ hm
    · cases hm
  · cases hn

end Uni
