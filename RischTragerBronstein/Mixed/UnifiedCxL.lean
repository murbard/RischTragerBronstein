import RischTragerBronstein.Mixed.UnifiedLogRatio
import RischTragerBronstein.Mixed.RatFuncCRoots
import RischTragerBronstein.Mixed.UnifiedHexp

/-!
# `cˣ` with a logarithm, an arctangent or another exponential: the constant field `ℚ(λ)`

`cˣ = exp(λ x)` with `λ = log c` (`c` a positive rational other than `1`) is transcendental over
`ℚ` by a clause of `Realizes` (true of the real logarithm by Hermite–Lindemann; the clause is
what the existing route `runExpL` uses for `cˣ` alone). An expression whose nodes are `λ`, one
exponential `exp(a)` of a polynomial `a` in `x` over `ℚ(λ)` (`2ˣ`, `2^(x/2)`, `5^(x²)`), and

* a primitive `log u` or `atan u` of a rational function `u` (`2ˣ log x`, `3ˣ atan(x + 2)`):
  decided in `ℚ(λ)(x)(t₁)(t₂)` by `Tower.decide3` of the kind `expPrim` over the computable
  field `RFC.RatFuncC ℚ` (`runExpPrimL_spec`; the natural-number test and the rational roots of
  `ℚ(λ)` are those of `RatFuncCRoots.lean`);
* or a second exponential `exp(b)` of a polynomial over `ℚ(λ)` with an exponent independent of
  `a` over `ℤ` (`2ˣ eˣ/x`, `3^(x/2) e^{−x²}`): decided by `Tower.decideExpExp` over
  `RFC.RatFuncC ℚ` (`runExpExpL_spec`).

`cxDecide` reads the nodes; `cxDecide_spec`: its answer is the decision in every differential
field in which the nodes are realized and which they generate (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Tower

open Differential CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type} [Field L] [Differential L]

/-- **A hyperexponential and an exponential over `R(x)`, in any differential field**: the tree
decision (`t₁′ = (Hn/Hd) t₁`, `t₂ = exp a(x)`). -/
theorem decide3_expHexp_spec (h0 : ∀ r : R, r′ = 0) (Hn Hd μ a : CPoly R)
    (hc : (Tower3Spec.expHexp Hn Hd μ a).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁)
    (ht₂ : t₂′ = eval₂ ι x (derivative (toPoly a)) * t₂)
    (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (cs : ℕ → R) (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.expHexp Hn Hd μ a) cs e = true := by
  classical
  letI iK₁ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  exact decide3_spec h0 _ hc ι x t₁ t₂ hι hx h₁ h₂
    (fun inj₁ ↦ by
      change _ = eval₂ _ _ (C (algebraMap R[X] (RatFunc R) (toPoly Hn) /
        algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁)
    (fun inj₁ inj₂ ↦ by
      change _ = eval₂ _ _ (C (algebraMap (RatFunc R) (RatFunc (RatFunc R))
        (algebraMap R[X] (RatFunc R) (derivative (toPoly a)))) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, liftT_C, liftT_algebraMap]
      exact ht₂)
    gen cs e

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- A polynomial over `ℚ`, over `ℚ(λ)`. -/
def castLam (q : CPoly ℚ) : CPoly (RFC.RatFuncC ℚ) := q.map fun r ↦ ((r : ℚ) : RFC.RatFuncC ℚ)

lemma eval₂_castLam {E : Type*} [Field E] [CharZero E] (ι : RFC.RatFuncC ℚ →+* E) (x : E) :
    ∀ q : CPoly ℚ, eval₂ ι x (toPoly (castLam q)) = P x q
  | [] => by simp [castLam, P, CPoly.toPoly]
  | r :: q => by
    have ih := eval₂_castLam ι x q
    unfold castLam at ih ⊢
    rw [List.map_cons, toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ih]
    unfold P
    rw [toPoly_cons, map_add, aeval_C, map_mul, aeval_X, map_ratCast, eq_ratCast]

namespace UE

/-- The atom of a node: `3` for the constant `rc`, else `1` or `2`. -/
def cAtomX (rc n₁ n₂ s : UE) : Option ME :=
  if s = rc then some (ME.atom 3) else nodeAtom n₁ n₂ s

/-- The tree over the atoms `0 ↦ x`, `1 ↦ n₁`, `2 ↦ n₂`, `3 ↦ rc`. -/
def toMEcx (rc n₁ n₂ : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b =>
    (toMEcx rc n₁ n₂ a).bind fun a' ↦ (toMEcx rc n₁ n₂ b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b =>
    (toMEcx rc n₁ n₂ a).bind fun a' ↦ (toMEcx rc n₁ n₂ b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEcx rc n₁ n₂ a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEcx rc n₁ n₂ a).bind fun a' ↦ some (ME.inv a')
  | .root n a => cAtomX rc n₁ n₂ (.root n a)
  | .exp a => cAtomX rc n₁ n₂ (.exp a)
  | .log a => cAtomX rc n₁ n₂ (.log a)
  | .atan a => cAtomX rc n₁ n₂ (.atan a)

lemma cAtomX_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rc n₁ n₂ : UE) (g : ℕ → E)
    (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂) (h3 : g 3 = ρ rc) (e : UE) (hv : UE.val x ρ e = ρ e)
    (t : ME) (h : cAtomX rc n₁ n₂ e = some t) : t.ev g = UE.val x ρ e := by
  unfold cAtomX at h
  split_ifs at h with e0
  · obtain rfl := Option.some.inj h
    rw [ME.ev, hv, e0, h3]
  · exact nodeAtom_val x ρ n₁ n₂ g h1 h2 e hv t h

lemma toMEcx_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (rc n₁ n₂ : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ n₁) (h2 : g 2 = ρ n₂) (h3 : g 3 = ρ rc) :
    ∀ (e : UE) (t : ME), toMEcx rc n₁ n₂ e = some t → t.ev g = UE.val x ρ e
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
    rw [ME.ev, UE.val, toMEcx_val x ρ rc n₁ n₂ g h0 h1 h2 h3 a a' h₁,
      toMEcx_val x ρ rc n₁ n₂ g h0 h1 h2 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEcx_val x ρ rc n₁ n₂ g h0 h1 h2 h3 a a' h₁,
      toMEcx_val x ρ rc n₁ n₂ g h0 h1 h2 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEcx_val x ρ rc n₁ n₂ g h0 h1 h2 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEcx_val x ρ rc n₁ n₂ g h0 h1 h2 h3 a a' h₁]
  | .root n a, t, h => cAtomX_val x ρ rc n₁ n₂ g h1 h2 h3 _ rfl t h
  | .exp a, t, h => cAtomX_val x ρ rc n₁ n₂ g h1 h2 h3 _ rfl t h
  | .log a, t, h => cAtomX_val x ρ rc n₁ n₂ g h1 h2 h3 _ rfl t h
  | .atan a, t, h => cAtomX_val x ρ rc n₁ n₂ g h1 h2 h3 _ rfl t h

end UE

/-! ### The deciders -/

/-- **`λ = log c`, a primitive node and an exponential `exp(arg)`, `arg` a polynomial over
`ℚ(λ)`**: `Tower.decide3` of the kind `expPrim` over `ℚ(λ)`. -/
def runExpPrimL (c : ℚ) (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (arg : UE) (e : UE) :
    Option Bool :=
  if nodesIn e [.log (.cst c), primNode isA u, .exp arg] && decide (c ≠ 1) &&
      primChk isA u En Ed then
    (polyL (.log (.cst c)) arg).bind fun a ↦
      if (Tower.Tower3Spec.expPrim (castLam En) (castLam Ed)
          (CPoly.integrateRational (castLam En) (castLam Ed)) a).certs then
        (toMEcx (.log (.cst c)) (primNode isA u) (.exp arg) e).map fun t ↦
          Tower.decide3 (.expPrim (castLam En) (castLam Ed)
            (CPoly.integrateRational (castLam En) (castLam Ed)) a) (fun _ ↦ RFC.tvar) t
      else none
  else none

/-- **`λ = log c` and two exponentials of polynomials over `ℚ(λ)`** with exponents independent
over `ℤ`: `Tower.decideExpExp` over `ℚ(λ)`. -/
def runExpExpL (c : ℚ) (arg₁ arg₂ : UE) (e : UE) : Option Bool :=
  if nodesIn e [.log (.cst c), .exp arg₁, .exp arg₂] && decide (c ≠ 1) then
    (polyL (.log (.cst c)) arg₁).bind fun a₁ ↦
      (polyL (.log (.cst c)) arg₂).bind fun a ↦
        if trim (CPoly.deriv a₁) = [] then none
        else if trim (CPoly.deriv a) = [] then none
        else if Tower.expIndZCheck ratTestQ a₁ a then
          (toMEcx (.log (.cst c)) (.exp arg₁) (.exp arg₂) e).map fun t ↦
            Tower.decideExpExp a₁ a (fun _ ↦ RFC.tvar) t
        else none
  else none

/-- `Hn/Hd` is the derivative of the rational function `h = N/D`: `Hn D² = (N′D − N D′) Hd`. -/
def hexpChkL (h : UE) (Hn Hd : CPoly ℚ) : Bool :=
  match ratOf h with
  | some ND =>
    !isZero Hd && !isZero Hn && isZero (CPoly.sub (CPoly.mul Hn (CPoly.mul ND.2 ND.2))
      (CPoly.mul (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
        (CPoly.mul ND.1 (CPoly.deriv ND.2))) Hd))
  | none => false

/-- **`λ = log c`, the exponential of a rational function `h` over `ℚ` and the exponential of a
polynomial `a` over `ℚ(λ)`** (`2ˣ e^{1/(x+2)}`): `Tower.decide3` of the kind `expHexp` over
`ℚ(λ)`. -/
def runExpHexpL (c : ℚ) (h a : UE) (Hn Hd μ : CPoly ℚ) (e : UE) : Option Bool :=
  if nodesIn e [.log (.cst c), .exp h, .exp a] && decide (c ≠ 1) && hexpChkL h Hn Hd then
    (polyL (.log (.cst c)) a).bind fun ap ↦
      if (Tower.Tower3Spec.expHexp (castLam Hn) (castLam Hd) (castLam μ) ap).certs then
        (toMEcx (.log (.cst c)) (.exp h) (.exp a) e).map fun t ↦
          Tower.decide3 (.expHexp (castLam Hn) (castLam Hd) (castLam μ) ap) (fun _ ↦ RFC.tvar) t
      else none
  else none

/-- The logarithmic derivative of `exp h` in lowest terms, and an annihilator of its residues. -/
def hexpEtaR (h : UE) : Option (CPoly ℚ × CPoly ℚ × CPoly ℚ) :=
  (ratOf h).map fun ND ↦
    let num := trim (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
      (CPoly.mul ND.1 (CPoly.deriv ND.2)))
    let den := trim (CPoly.mul ND.2 ND.2)
    let g := gcdM num den
    let Hn := trim (divMod num g).1
    let Hd := trim (divMod den g).1
    (Hn, Hd, CPoly.findMu (CPoly.simplePart Hd) (CPoly.residuePolyW Hn Hd))

/-- Two exponentials: of polynomials over `ℚ(λ)` (both orders), or of a rational function and
of a polynomial. -/
def expPairL (c : ℚ) (a₁ a₂ : UE) (e : UE) : Option Bool :=
  ((runExpExpL c a₁ a₂ e).orElse fun _ ↦ runExpExpL c a₂ a₁ e).orElse fun _ ↦
    ((hexpEtaR a₁).bind fun η ↦ runExpHexpL c a₁ a₂ η.1 η.2.1 η.2.2 e).orElse fun _ ↦
      (hexpEtaR a₂).bind fun η ↦ runExpHexpL c a₂ a₁ η.1 η.2.1 η.2.2 e

/-- **`cˣ` with a primitive or a second exponential**, read from the nodes: the logarithm of
one rational constant, one exponential and one primitive (`log u`, `atan u`, `u` rational), or
two exponentials (both orders tried). -/
def cxDecide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match ns.filterMap (fun s ↦ match s with
      | .log (.cst c) => some c
      | _ => none),
    ns.filterMap (fun s ↦ match s with
      | .exp a => some a
      | _ => none),
    ns.filterMap (fun s ↦ match s with
      | .log (.cst _) => none
      | .log u => some (false, u)
      | .atan u => some (true, u)
      | _ => none) with
  | [c], [a], [(isA, u)] =>
    if ns.length = 3 then
      (primEtaR isA u).bind fun η ↦ runExpPrimL c isA u η.1 η.2 a e
    else none
  | [c], [a₁, a₂], [] =>
    if ns.length = 3 then expPairL c a₁ a₂ e else none
  | _, _, _ => none

/-! ### Correctness -/

lemma cxOrElse {α : Type*} {a : Option α} {f : Unit → Option α} {v : α}
    (h : a.orElse f = some v) : a = some v ∨ f () = some v := by
  cases a with
  | none => exact Or.inr h
  | some w => exact Or.inl h

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The field is generated by `x`, the values of three nodes, one of them constant, and the
constants. -/
lemma gen_three_c (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e r₀ n₁ n₂ : UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ [r₀, n₁, n₂]) (h₀ : (ρ r₀)′ = 0) (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ n₁, ρ n₂} : Set E) ∪ {c : E | c′ = 0}) := by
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
    · exact Subfield.subset_closure (Or.inr h₀)
    · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
    · exact Subfield.subset_closure (Or.inl (Or.inr (Or.inr rfl)))

/-- The constant `λ = log c`: a constant, transcendental over `ℚ`, and the embedding of `ℚ(λ)`. -/
lemma lam_embed (x : E) (ρ : UE → E) (e : UE) (c : ℚ) (hR : Realizes x ρ e)
    (hm : UE.log (.cst c) ∈ e.nodes) (hc1 : c ≠ 1) :
    (ρ (.log (.cst c)))′ = 0 ∧ ∃ ι : RFC.RatFuncC ℚ →+* E, ι RFC.tvar = ρ (.log (.cst c)) ∧
      ∀ r, (ι r)′ = 0 := by
  have hlam := hR.2.2.1 (.cst c) hm
  have hl' : (ρ (.log (.cst c)))′ = 0 := by
    rw [hlam.1]
    change ((c : E))′ / (c : E) = 0
    rw [Differential.deriv_ratCast_L, zero_div]
  have hz : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c))) := hR.2.2.2.2 c hm hc1
  exact ⟨hl', RFC.evalHom hz, RFC.evalHom_tvar hz, fun r ↦ evalHom_deriv _ hl' hz r⟩

set_option maxHeartbeats 1600000 in
-- the field `ℚ(λ)` as a field of constants
/-- **`runExpPrimL` is correct.** -/
theorem runExpPrimL_spec (c : ℚ) (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (arg : UE) (e : UE)
    (ans : Bool) (h : runExpPrimL c isA u En Ed arg e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runExpPrimL at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hc1⟩, hpc⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl', ι, hιg, hιc⟩ := lam_embed x ρ e c hR (hmem _ (by simp)) hc1
  have hmem₁ : primNode isA u ∈ e.nodes := hmem _ (by simp)
  have hmem₂ : UE.exp arg ∈ e.nodes := hmem _ (by simp)
  have hτ := hR.2.1 arg hmem₂
  have hav := polyL_val x ρ (.log (.cst c)) ι hιg arg a ha
  have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
    rw [hτ.1, hav, deriv_eval₂_const ι hιc x hx]
  have ht₁ := prim_deriv isA u En Ed hpc hC x ρ hx e hR hmem₁
  have gen := gen_three_c hC x ρ e (.log (.cst c)) (primNode isA u) (.exp arg) hsub hl' hG
  letI : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  have key := Tower.decide3_expPrim_spec (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl)
    (castLam En) (castLam Ed) _ a hcert ι x (ρ (primNode isA u)) (ρ (.exp arg)) hιc hx
    (by rw [eval₂_castLam, eval₂_castLam]; exact ht₁) htd hτ.2 gen (fun _ ↦ RFC.tvar) t
  have hv : t.ev (Tower.envEE ι x (ρ (primNode isA u)) (ρ (.exp arg))
      fun _ ↦ RFC.tvar) = UE.val x ρ e :=
    toMEcx_val x ρ (.log (.cst c)) _ _ _ rfl rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

set_option maxHeartbeats 1600000 in
-- the field `ℚ(λ)` as a field of constants
/-- **`runExpExpL` is correct.** -/
theorem runExpExpL_spec (c : ℚ) (arg₁ arg₂ : UE) (e : UE) (ans : Bool)
    (h : runExpExpL c arg₁ arg₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runExpExpL at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN, hc1⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hd1 hd2 hind
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl', ι, hιg, hιc⟩ := lam_embed x ρ e c hR (hmem _ (by simp)) hc1
  have hτ₁ := hR.2.1 arg₁ (hmem _ (by simp))
  have hτ₂ := hR.2.1 arg₂ (hmem _ (by simp))
  have htd₁ : (ρ (.exp arg₁))′ = eval₂ ι x (derivative (toPoly a₁)) * ρ (.exp arg₁) := by
    rw [hτ₁.1, polyL_val x ρ (.log (.cst c)) ι hιg arg₁ a₁ ha₁, deriv_eval₂_const ι hιc x hx]
  have htd₂ : (ρ (.exp arg₂))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg₂) := by
    rw [hτ₂.1, polyL_val x ρ (.log (.cst c)) ι hιg arg₂ a ha, deriv_eval₂_const ι hιc x hx]
  have gen := gen_three_c hC x ρ e (.log (.cst c)) (.exp arg₁) (.exp arg₂) hsub hl' hG
  letI : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  have key := Tower.decideExpExp_spec (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl) a₁ a hd1 hd2
    (Tower.expIndZCheck_sound ratTestQ ratTestQ_ratCast hind) ι x (ρ (.exp arg₁))
    (ρ (.exp arg₂)) hιc hx htd₁ hτ₁.2 htd₂ hτ₂.2 gen (fun _ ↦ RFC.tvar) t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp arg₁)) (ρ (.exp arg₂)) fun _ ↦ RFC.tvar) =
      UE.val x ρ e :=
    toMEcx_val x ρ (.log (.cst c)) _ _ _ rfl rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

set_option maxHeartbeats 1600000 in
-- the field `ℚ(λ)` as a field of constants
/-- **`runExpHexpL` is correct.** -/
theorem runExpHexpL_spec (c : ℚ) (h a : UE) (Hn Hd μ : CPoly ℚ) (e : UE) (ans : Bool)
    (hr : runExpHexpL c h a Hn Hd μ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runExpHexpL at hr
  split_ifs at hr with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hN, hc1⟩, hH⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ap, hap, hr⟩ := Option.bind_eq_some_iff.mp hr
  split_ifs at hr with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hl', ι, hιg, hιc⟩ := lam_embed x ρ e c hR (hmem _ (by simp)) hc1
  have hτ₁ := hR.2.1 h (hmem _ (by simp))
  have hτ₂ := hR.2.1 a (hmem _ (by simp))
  -- the derivative of `h`
  have hPne : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
  unfold hexpChkL at hH
  rcases hND : ratOf h with _ | ND
  · rw [hND] at hH; cases hH
  rw [hND] at hH
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hH
  obtain ⟨⟨hHd, hHn⟩, hcross⟩ := hH
  have hu := ratOf_val x ρ hPne h ND hND
  have hD0 : P x ND.2 ≠ 0 := hPne _ (ratOf_den h ND hND)
  have hdN : (P x ND.1)′ = P x (CPoly.deriv ND.1) := by
    unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have hdD : (P x ND.2)′ = P x (CPoly.deriv ND.2) := by
    unfold P; rw [Differential.deriv_aeval_rat x hx, toPoly_deriv]
  have h3 := (isZero_iff _).mp hcross
  have hcrossE : P x Hn * (P x ND.2 * P x ND.2) =
      (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) * P x Hd := by
    have h4 : P x (CPoly.sub (CPoly.mul Hn (CPoly.mul ND.2 ND.2))
        (CPoly.mul (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
          (CPoly.mul ND.1 (CPoly.deriv ND.2))) Hd)) = 0 := by
      unfold P; rw [h3, map_zero]
    simp only [P_sub, P_mul] at h4
    exact sub_eq_zero.mp h4
  have hHd0 := hPne Hd hHd
  have hdh : (UE.val x ρ h)′ = P x Hn / P x Hd := by
    have hq : (P x ND.1 / P x ND.2)′ =
        (P x (CPoly.deriv ND.1) * P x ND.2 - P x ND.1 * P x (CPoly.deriv ND.2)) /
          P x ND.2 ^ 2 := by
      rw [Derivation.leibniz_div, hdN, hdD]
      simp only [smul_eq_mul]
      rw [eq_div_iff (pow_ne_zero 2 hD0)]
      field_simp
      try ring
    rw [hu, hq, div_eq_div_iff (pow_ne_zero 2 hD0) hHd0]
    linear_combination -hcrossE
  have htd₁ : (ρ (.exp h))′ = eval₂ ι x (toPoly (castLam Hn)) / eval₂ ι x (toPoly (castLam Hd)) *
      ρ (.exp h) := by
    rw [eval₂_castLam, eval₂_castLam, hτ₁.1, hdh]
  have htd₂ : (ρ (.exp a))′ = eval₂ ι x (derivative (toPoly ap)) * ρ (.exp a) := by
    rw [hτ₂.1, polyL_val x ρ (.log (.cst c)) ι hιg a ap hap, deriv_eval₂_const ι hιc x hx]
  have gen := gen_three_c hC x ρ e (.log (.cst c)) (.exp h) (.exp a) hsub hl' hG
  letI : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  have key := Tower.decide3_expHexp_spec (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl)
    (castLam Hn) (castLam Hd) (castLam μ) ap hcert ι x (ρ (.exp h)) (ρ (.exp a)) hιc hx htd₁ htd₂
    hτ₁.2 hτ₂.2 gen (fun _ ↦ RFC.tvar) t
  have hv : t.ev (Tower.envEE ι x (ρ (.exp h)) (ρ (.exp a)) fun _ ↦ RFC.tvar) =
      UE.val x ρ e :=
    toMEcx_val x ρ (.log (.cst c)) _ _ _ rfl rfl rfl hιg e t ht
  rw [hv] at key
  exact ⟨fun h1 ↦ key.mpr h1, fun h1 ↦ key.mp h1⟩

theorem expPairL_spec (c : ℚ) (a₁ a₂ : UE) (e : UE) (ans : Bool)
    (h : expPairL c a₁ a₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold expPairL at h
  rcases cxOrElse h with h | h
  · rcases cxOrElse h with h | h
    · exact runExpExpL_spec _ _ _ e ans h hC x ρ hx hR hG
    · exact runExpExpL_spec _ _ _ e ans h hC x ρ hx hR hG
  · rcases cxOrElse h with h | h
    · obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact runExpHexpL_spec _ _ _ _ _ _ e ans h hC x ρ hx hR hG
    · obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact runExpHexpL_spec _ _ _ _ _ _ e ans h hC x ρ hx hR hG

/-- **`cxDecide` is correct**: in every differential field generated over its constants by `x`
and the values of the nodes, which realize them. -/
theorem cxDecide_spec (e : UE) (ans : Bool) (h : cxDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold cxDecide at h
  dsimp only at h
  split at h
  · split_ifs at h
    obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runExpPrimL_spec _ _ _ _ _ _ e ans h hC x ρ hx hR hG
  · split_ifs at h
    exact expPairL_spec _ _ _ e ans h hC x ρ hx hR hG
  · cases h

end Spec

end Uni
