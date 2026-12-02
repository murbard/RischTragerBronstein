import RischTragerBronstein.Mixed.UnifiedAsinN
import RischTragerBronstein.Mixed.UnifiedResAtan

/-!
# Arcsines over two different conics

`asin(x/2)` beside `√(1 − x²)`: the field `ℚ(x, √(4 − x²), √(1 − x²))` is the compositum of two
conics, a curve of genus `0` or `1`: the third quadratic subfield is `ℚ(x, √(a b))`, of genus `0`
exactly when the squarefree part of `a b` has at most two roots (`√(1 − x²)`, `√(x² + x)`:
`a b = x (1 − x)(1 + x)²`), otherwise of genus `1` (`√(4 − x²)`, `√(1 − x²)`).

* **Genus 0: the reading twice** (`asnD2`, `asnD2F`, `asnD2_spec`): the first conic read on a
  line `w` through a rational point (`asnDC`: the radicals of rational radicands normalized, the
  line, `√a = ± q √b` for proportional radicands), then the second radical, now `√(R(w))` with a
  squarefree part of degree `2`, normalized and read on its own line `v`; the deciders of
  `asChain` over `ℚ(v)` (one or two primitives, `exp` of a polynomial in a primitive, the
  logarithm of a rational function of a primitive, …). Both answers: `asin(x)/√(x² + x)`,
  `asin(x) asin(2x + 1)`, `exp(asin x)/√(x + x²)` are not elementary.
* **Two radicals on their real branches** (`brRun2`, `brRun2_spec`; `axB2`, `axB2_spec`): two
  plans of `RealBranch` (`√(1 − x²/9) = √(1 − (x/3)²)`, `√(1 − x²/16) = √(1 − (x/4)²)`), the
  second read in the expression after the first replacement, both hypotheses about the original
  values (the replacement of the first plan leaves the second node and its term unchanged,
  checked). With `axS`: `√x/(3√(1 − x²/9) acos²(x/3)) + 2x acos(x/4)/(x² + 1) − …` elementary.
* **Genus 1, a residue** (`resAtanU`, `resAtanUD`, `resAtanUD_spec`): `g(x, y) r(θ)`, `yⁿ = p(x)`
  any radical curve and `θ = atan u`, `u ∈ ℚ(x)`, with `θ′ = En/Ed`, `Ed` squarefree,
  `deg En < deg Ed` (the hypotheses of `not_elementary_prim_curve`): a non-constant residue at a
  rational value of `θ` proves the integral not elementary; `resAtanD` for `θ = atan x` was the
  special case. Over the line of the first conic (`asnRes`, `asnRes_spec`): the arcsine of the
  first conic is `atan R(w)`, the second conic a radical `√(B(w))` of a quartic, a curve of genus
  `1`: `1/(√(4 − x²) asin(x/4))` is not elementary.

All in the shape of `uDecideS_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

universe u

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Genus 0: the reading twice -/

/-- **Two conics, read in turn on lines**: `asnDC` with `asnDC asChain` on the reading. -/
def asnD2 (e : UE) : Option Bool := asnDC (asnDC asChain) e

/-- **The same with the fast deciders** (`asChainF`, no `uDecide0`). -/
def asnD2F (e : UE) : Option Bool := asnDC (asnDC asChainF) e

lemma asnD2_ok : UOK asnD2 := asnDC_ok _ (asnDC_ok _ asChain_ok)

lemma asnD2F_ok : UOK asnD2F := asnDC_ok _ (asnDC_ok _ asChainF_ok)

/-- **`asnD2` is correct**, in every differential field generated over its constants by `x` and
values realizing the nodes. -/
theorem asnD2_spec (e : UE) (ans : Bool) (h : asnD2 e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnD2_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`asnD2F` is correct.** -/
theorem asnD2F_spec (e : UE) (ans : Bool) (h : asnD2F e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnD2F_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- The radicands of the square roots of non-constant polynomials of degree at most `2`, one
per class of proportional radicands (the tool's choice). -/
def conClasses (e : UE) : List (CPoly ℚ) :=
  let ps : List (CPoly ℚ) := e.nodes.eraseDups.filterMap fun n ↦ match n with
    | .root 2 a => (radPoly? a).bind fun p ↦
        if 2 ≤ (trim p).length ∧ (trim p).length ≤ 3 then some (trim p) else none
    | _ => none
  ps.foldl (fun acc p ↦
    if acc.any (fun q ↦ decide (trim (CPoly.smul (lead q) p) = trim (CPoly.smul (lead p) q)))
    then acc else acc ++ [p]) []

/-- The number of branch points of `y² = a b` on the projective line (`a`, `b` squarefree): the
roots of `a b / gcd(a, b)²`, and infinity when that degree is odd. -/
def branchN (a b : CPoly ℚ) : ℕ :=
  let g := gcdM a b
  let d := (trim a).length + (trim b).length - 2 - 2 * ((trim g).length - 1)
  d + d % 2

/-- **When to try the double reading** (the tool's choice, no part of a theorem): an arctangent
of an expression with a square root (`asin`, `acos`), the square roots of non-constant radicands
all of quadratic or linear polynomials, in exactly two classes of proportional radicands whose
compositum is a line (`a b/gcd(a, b)²` with at most two branch points). -/
def asn2Gate (e : UE) : Bool :=
  let rs := e.nodes.eraseDups.filter rootNC
  (e.nodes.any fun n ↦ match n with
    | .atan a => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false) &&
  decide (rs.length ≤ 4) &&
  (rs.all fun n ↦ match n with
    | .root 2 a => (radPoly? a).isSome
    | _ => false) &&
  match conClasses e with
  | [a, b] => decide (branchN a b ≤ 2)
  | _ => false

/-- **When to try the residue over the line of the first conic** (the tool's choice): one
arctangent, the other nodes square roots of polynomials of degree at most `2` in two classes
(a compositum of genus `1`). -/
def asnResGate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  decide ((ns.filter fun n ↦ match n with
    | .atan _ => true
    | _ => false).length = 1) &&
  (ns.all fun n ↦ match n with
    | .atan _ => true
    | .root 2 a => (radPoly? a).isSome
    | _ => false) &&
  match conClasses e with
  | [a, b] => decide (2 < branchN a b)
  | _ => false

/-! ### Two radicals on their real branches -/

/-- **`D` after two replacements by real branches**: the plan `pl₁` on `e`, then `pl₂` on the
result; the first replacement must leave the node of `pl₂` and its term unchanged (so that the
second hypothesis is a statement about the original values). -/
def brRun2 (D : UE → Option Bool) (pl₁ pl₂ : BRPlan) (e : UE) : Option Bool :=
  if pl₁.ok e &&
      decide (UE.repl pl₁.term (.root pl₁.n pl₁.a) (.root pl₂.n pl₂.a) = .root pl₂.n pl₂.a) &&
      decide (UE.repl pl₁.term (.root pl₁.n pl₁.a) pl₂.term = pl₂.term) then
    brRun D pl₂ (UE.repl (.root pl₁.n pl₁.a) pl₁.term e)
  else none

/-- **`brRun2` is correct** for every correct `D`, in every realization satisfying the two
hypotheses `RealBranch`. -/
theorem brRun2_spec (D : UE → Option Bool) (hD : UOK D) (pl₁ pl₂ : BRPlan) (e : UE) (ans : Bool)
    (h : brRun2 D pl₁ pl₂ e = some ans) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB₁ : RealBranch x ρ pl₁) (hB₂ : RealBranch x ρ pl₂) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold brRun2 at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hok1, hr2⟩, ht2⟩ := hok
  have hok1' := hok1
  simp only [BRPlan.ok, Bool.and_eq_true] at hok1'
  obtain ⟨_, hrep⟩ := hok1'
  have hrep' := hrep
  simp only [replOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hrep'
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, htn⟩, _⟩ := hrep'
  have hrt : val x ρ pl₁.term = val x ρ (.root pl₁.n pl₁.a) := by
    change val x ρ pl₁.term = ρ (.root pl₁.n pl₁.a)
    exact hB₁.symm
  obtain ⟨hR', hG', hval⟩ := repl_core _ _ _ e hrep x ρ hR hG hrt
  have h1 : val x (fun n ↦ val x ρ (UE.repl pl₁.term (.root pl₁.n pl₁.a) n)) pl₁.term =
      val x ρ (.root pl₁.n pl₁.a) := by
    rw [← hrt]
    refine val_congr x _ ρ _ fun n hn ↦ ?_
    change val x ρ (UE.repl pl₁.term (.root pl₁.n pl₁.a) n) = ρ n
    rw [(htn n hn).2]
    exact val_of_node x ρ _ n hn
  have hB₂' : RealBranch x (fun n ↦ val x ρ (UE.repl pl₁.term (.root pl₁.n pl₁.a) n)) pl₂ := by
    unfold RealBranch
    rw [val_repl x ρ _ _ h1 pl₂.term, ht2]
    change val x ρ (UE.repl pl₁.term (.root pl₁.n pl₁.a) (.root pl₂.n pl₂.a)) = _
    rw [hr2]
    exact hB₂
  have key := brRun_spec D hD pl₂ _ ans h hC hconst x _ hx hR' hG' hB₂'
  rw [hval] at key
  exact key

/-- The two plans: the first of `brFind` on `e`, the first of `brFind` after its replacement. -/
def brFind2 (e : UE) : Option (BRPlan × BRPlan) :=
  (brFind e).bind fun pl₁ ↦
    (brFind (UE.repl (.root pl₁.n pl₁.a) pl₁.term e)).map fun pl₂ ↦ (pl₁, pl₂)

/-- **`axS` after two real branches** (elementary only). -/
def axB2 (e : UE) : Option Bool :=
  (brFind2 e).bind fun pp ↦ brRun2 AX.axS pp.1 pp.2 e

/-- **`axB2` is correct** under `RealBranch` for the two plans of `brFind2`. -/
theorem axB2_spec (e : UE) (ans : Bool) (h : axB2 e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pp, brFind2 e = some pp → RealBranch x ρ pp.1 ∧ RealBranch x ρ pp.2) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold axB2 at h
  obtain ⟨pp, hpp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hB₁, hB₂⟩ := hB pp hpp
  exact brRun2_spec _ AX.axS_ok pp.1 pp.2 e ans h hC hconst x ρ hx hR hG hB₁ hB₂

/-! ### Genus 1: a non-constant residue at an arctangent of a rational function -/

/-- The code of a polynomial in `x` at level `0`. -/
def polyCodeR (O : COps (LC 0)) : CPoly ℚ → LC 0
  | [] => cCode 0
  | c :: cs => O.add (cCode c) (O.mul xCode (polyCodeR O cs))

/-- The run at `α` with a pole of order `2` or `1`, `θ = atan u`, `θ′ = En/Ed`. -/
def resAtanUAt (n : ℕ) (p : CPoly ℚ) (a u : UE) (En Ed : CPoly ℚ) (α : ℚ) (two : Bool)
    (e : UE) : Option Bool :=
  let O := MO (kumC n p) resKs0 0
  (UE.resSplitQ O (.root n a) (.atan u) e).bind fun gr ↦
    (UE.resGComp O (.root n a) gr.1).bind fun q ↦
      (UE.resToFrQ (.atan u) gr.2).bind fun ND ↦
        let d := resPoleData ND.1 ND.2 α two
        let ηc := O.mul (polyCodeR O En) (O.inv (polyCodeR O Ed))
        let hc := O.mul q (O.inv ηc)
        let wc := O.mul (O.add (O.mul (cCode d.1) (O.mul hc ηc)) (O.mul (cCode d.2.1) (O.deriv hc)))
          (O.inv ηc)
        if resPoleChkP ND.1 ND.2 α d.1 d.2.1 d.2.2.1 d.2.2.2 ∧ O.isZero (O.deriv wc) = false then
          some false
        else none

/-- The conditions on `θ′ = En/Ed` for the residue criterion: `En/Ed` is the derivative of
`atan u` (`primChk`), `Ed` squarefree, `En ≠ 0`, `deg En < deg Ed`. -/
def resEtaOK (u : UE) (En Ed : CPoly ℚ) : Bool :=
  primChk true u En Ed && squarefreeCheck Ed && !isZero En &&
    decide ((trim En).length < (trim Ed).length)

/-- **An arctangent of a rational function over a radical curve, non-constant residue.** The
radical `root n a` (`a` a polynomial), the arctangent `atan u` (`u ∈ ℚ(x)`); the expression is
`g(x, y) · r(atan u)`, and at one of the rational points `αs` the residue coefficient divided by
`θ′` is not a constant. The only answer is *not elementary*. -/
def resAtanU (n : ℕ) (a u : UE) (αs : List ℚ) (e : UE) : Option Bool :=
  (polyOf a).bind fun p ↦ (primEtaR true u).bind fun η ↦
    if kumOK n (trim p) && resEtaOK u η.1 η.2 &&
        decide (UE.atan u ∈ e.nodes) && decide (UE.root n a ∈ e.nodes) &&
        e.nodes.all (fun s ↦ decide (s = .atan u ∨ s = .root n a)) then
      αs.findSome? fun α ↦
        (resAtanUAt n (trim p) a u η.1 η.2 α true e).orElse fun _ ↦
          resAtanUAt n (trim p) a u η.1 η.2 α false e
    else none

/-- **`resAtanU` with the nodes of `e`**: its arctangent and its radical. -/
def resAtanUD (αs : List ℚ) (e : UE) : Option Bool :=
  (e.nodes.findSome? fun s ↦ match s with
    | .atan u => some u
    | _ => none).bind fun u ↦
  (e.nodes.findSome? fun s ↦ match s with
    | .root n a => some (n, a)
    | _ => none).bind fun na ↦
  resAtanU na.1 na.2 u αs e

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma polyCodeR_ev {Fc : Sup.BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc]
    [Field L] [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L]
    [CharZero Cc] [CharZero L] (T : MTower Fc ks Cc L) (hTr : T.Tr 0) (x : L) (hSx : T.S.x = x) :
    ∀ q : CPoly ℚ, T.ev 0 (polyCodeR (MO Fc ks 0) q) = aeval x (toPoly q)
  | [] => by
    rw [polyCodeR, ev0_c]
    simp
  | c :: cs => by
    have hadd : ∀ u v : LC 0, T.ev 0 ((MO Fc ks 0).add u v) = T.ev 0 u + T.ev 0 v := fun u v ↦ by
      rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_add, IntermediateField.coe_add, T.sem_MP, T.sem_MP]
    have hmul : ∀ u v : LC 0, T.ev 0 ((MO Fc ks 0).mul u v) = T.ev 0 u * T.ev 0 v := fun u v ↦ by
      rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP]
    rw [polyCodeR]
    erw [hadd, hmul, polyCodeR_ev T hTr x hSx cs, ev0_c, ev0_x, hSx, toPoly_cons]
    simp

set_option maxHeartbeats 1600000 in
-- the assembly of the data for `not_elementary_prim_curve`
theorem resAtanUAt_spec (n : ℕ) (p : CPoly ℚ) (a u : UE) (En Ed : CPoly ℚ) (α : ℚ) (two : Bool)
    (e : UE) (ans : Bool) (h : resAtanUAt n p a u En Ed α two e = some ans)
    (hk : kumOK n p = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hy : ρ (.root n a) ^ n = aeval x (toPoly p))
    (hθ : (ρ (.atan u))′ = aeval x (toPoly En) / aeval x (toPoly Ed))
    (hEn : aeval x (toPoly En) ≠ 0) (hEd : aeval x (toPoly Ed) ≠ 0)
    (hsqS : Squarefree (toPoly Ed)) (hdS : (toPoly En).degree < (toPoly Ed).degree)
    (hr0 : toPoly En ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root n a), ρ (.atan u)} : Set E)) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  unfold resAtanUAt at h
  obtain ⟨gr, hgr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split_ifs at h with hchk
  obtain rfl := Option.some.inj h
  simp only [Bool.false_eq_true, false_iff]
  obtain ⟨hchk, hwz⟩ := hchk
  have hk' := hk
  simp only [kumOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hn, hsqc⟩, hlen⟩ := hk'
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  have hyC : ρ (.root n a) ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc)) := by
    rw [aeval_map_algebraMap]; exact hy
  obtain ⟨T, hT0, hSx, hSy⟩ :=
    exists_kumBase hC hconst x (ρ (.root n a)) hx n hn p hsq hdeg hyC resKs0
  have hTr : T.Tr 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  set O := MO (kumC n p) resKs0 0 with hO
  have evMul : ∀ u v : LC 0, T.ev 0 (O.mul u v) = T.ev 0 u * T.ev 0 v := fun u v ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_mul, IntermediateField.coe_mul, T.sem_MP, T.sem_MP]
  have evAdd : ∀ u v : LC 0, T.ev 0 (O.add u v) = T.ev 0 u + T.ev 0 v := fun u v ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_add, IntermediateField.coe_add, T.sem_MP, T.sem_MP]
  have evInv : ∀ u : LC 0, T.ev 0 (O.inv u) = (T.ev 0 u)⁻¹ := fun u ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_inv, IntermediateField.coe_inv, T.sem_MP]
  have evDer : ∀ u : LC 0, T.ev 0 (O.deriv u) = (T.ev 0 u)′ := fun u ↦ by
    rw [← T.sem_MP 0 hTr, (T.MP 0 hTr).sem_deriv, MTower.coe_deriv, T.sem_MP]
  have hgv : T.ev 0 q = val x ρ gr.1 := resGComp_val T hTr x ρ _ hSx hSy gr.1 q hq
  -- `η`
  set ηc := O.mul (polyCodeR O En) (O.inv (polyCodeR O Ed)) with hηc
  have hηv : T.ev 0 ηc = aeval x (toPoly En) / aeval x (toPoly Ed) := by
    rw [hηc, evMul, evInv, polyCodeR_ev T hTr x hSx, polyCodeR_ev T hTr x hSx, div_eq_mul_inv]
  set η : E := aeval x (toPoly En) / aeval x (toPoly Ed) with hη
  have hη0 : η ≠ 0 := div_ne_zero hEn hEd
  -- `h = g/η`
  have hhv : T.ev 0 (O.mul q (O.inv ηc)) = val x ρ gr.1 / η := by
    rw [evMul, evInv, hgv, hηv, div_eq_mul_inv]
  have hhm : val x ρ gr.1 / η ∈ adjoin Kc ({x, ρ (.root n a)} : Set E) := by
    have h0 := T.ev_mem 0 (O.mul q (O.inv ηc))
    rw [hhv] at h0
    have h1 : val x ρ gr.1 / η ∈ (Kc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Kc := h0
    rw [IntermediateField.adjoin_simple_adjoin_simple, hSx, hSy] at h1
    exact h1
  -- `θ` is transcendental over `ℚ`
  have hθd : (ρ (.atan u))′ ≠ 0 := by rw [hθ]; exact hη0
  have hinj : ∀ W : ℚ[X], eval₂ (algebraMap ℚ E) (ρ (.atan u)) W = 0 → W = 0 := by
    intro W hW
    by_contra hW0
    apply hθd
    have hWm : W.map (algebraMap ℚ Kc) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hW0
    have htr : Transcendental Kc (ρ (.atan u)) := transcendental_of_deriv_ne_zero hC hθd
    exact absurd (transcendental_iff_injective.mp htr (by
      rw [map_zero, aeval_map_algebraMap]; exact hW)) hWm
  obtain ⟨hD0, hrv⟩ := resToFrQ_val x ρ (.atan u) hinj gr.2 ND hND
  obtain ⟨hQα, hfr⟩ :=
    resPoleChkP_eval (algebraMap ℚ E) (ρ (.atan u)) ND.1 ND.2 α _ _ _ _ hchk hinj hD0
  have hval : val x ρ e = val x ρ gr.1 * val x ρ gr.2 := resSplitQ_val x ρ _ _ _ e gr hgr
  have hgη : val x ρ gr.1 = val x ρ gr.1 / η * η := by field_simp
  rw [hval, hrv, hfr, hgη]
  have hjc : ∀ r : ℚ, (algebraMap ℚ E r)′ = 0 := fun r ↦ by
    rw [eq_ratCast]; exact deriv_ratCast_L r
  refine not_elementary_prim_curve hC x (ρ (.root n a)) (ρ (.atan u)) hx n hn p hsq hdeg hy
    (toPoly En) (toPoly Ed) hsqS hdS hr0 hθ (algebraMap ℚ E) hjc α _ _
    hgen (val x ρ gr.1 / η) hhm _ _ hQα ?_
  -- the zero test
  have hwv : T.ev 0 (O.mul (O.add (O.mul (cCode (resPoleData ND.1 ND.2 α two).1)
      (O.mul (O.mul q (O.inv ηc)) ηc))
      (O.mul (cCode (resPoleData ND.1 ND.2 α two).2.1) (O.deriv (O.mul q (O.inv ηc)))))
      (O.inv ηc)) =
      (algebraMap ℚ E (resPoleData ND.1 ND.2 α two).1 * (val x ρ gr.1 / η * η) +
        algebraMap ℚ E (resPoleData ND.1 ND.2 α two).2.1 * (val x ρ gr.1 / η)′) / η := by
    have key : ∀ c1 c2 hh ee : LC 0, T.ev 0 (O.mul (O.add (O.mul c1 (O.mul hh ee))
        (O.mul c2 (O.deriv hh))) (O.inv ee)) =
        (T.ev 0 c1 * (T.ev 0 hh * T.ev 0 ee) + T.ev 0 c2 * (T.ev 0 hh)′) * (T.ev 0 ee)⁻¹ :=
      fun c1 c2 hh ee ↦ by rw [evMul, evAdd, evMul, evMul, evMul, evInv, evDer]
    have h1 := key (cCode (resPoleData ND.1 ND.2 α two).1) (cCode (resPoleData ND.1 ND.2 α two).2.1)
      (O.mul q (O.inv ηc)) ηc
    rw [hhv, hηv, ev0_c, ev0_c] at h1
    rw [h1, eq_ratCast, eq_ratCast]
    simp only [div_eq_mul_inv]
  rw [← hwv, ← evDer]
  intro h0
  have h1 : (T.MP 0 hTr).sem (O.deriv (O.mul (O.add (O.mul (cCode (resPoleData ND.1 ND.2 α two).1)
      (O.mul (O.mul q (O.inv ηc)) ηc))
      (O.mul (cCode (resPoleData ND.1 ND.2 α two).2.1) (O.deriv (O.mul q (O.inv ηc)))))
      (O.inv ηc))) = 0 := Subtype.ext (by rw [T.sem_MP]; exact h0)
  rw [← (T.MP 0 hTr).isZero_iff, hwz] at h1
  exact Bool.noConfusion h1

/-- **`resAtanU` is correct**: its answer is the decision for the value of the expression, in
every differential field generated over its constants by `x` and the values of the nodes. -/
theorem resAtanU_spec (n : ℕ) (a u : UE) (αs : List ℚ) (e : UE) (ans : Bool)
    (h : resAtanU n a u αs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  classical
  unfold resAtanU at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hk, hη⟩, hθm⟩, hym⟩, hsub⟩ := hok
  simp only [resEtaOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hη
  obtain ⟨⟨⟨hpc, hsqE⟩, hEn0⟩, hlenE⟩ := hη
  obtain ⟨α, -, hα⟩ := List.exists_of_findSome?_eq_some h
  have hθ : (ρ (.atan u))′ = aeval x (toPoly η.1) / aeval x (toPoly η.2) :=
    prim_deriv true u η.1 η.2 hpc hC x ρ hx e hR hθm
  have hEdZ : isZero η.2 = false := by
    unfold primChk at hpc
    split at hpc
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
      exact hpc.1
    · cases hpc
  have hEn : aeval x (toPoly η.1) ≠ 0 := P_ne_zero hC x hx _ hEn0
  have hEd : aeval x (toPoly η.2) ≠ 0 := P_ne_zero hC x hx _ hEdZ
  have hr0 : toPoly η.1 ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at hEn0
    cases hEn0
  have hy : ρ (.root n a) ^ n = aeval x (toPoly (trim p)) := by
    rw [toPoly_trim]
    exact (hR.1 n a hym).trans (polyOf_val x ρ a p hp)
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, ρ (.root n a), ρ (.atan u)} : Set E) := by
    intro z
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hsub s hs with rfl | rfl
      · exact subset_adjoin Kc _ (by simp)
      · exact subset_adjoin Kc _ (by simp)
  rcases res_orElse_some _ _ _ hα with h1 | h2
  · exact resAtanUAt_spec n (trim p) a u η.1 η.2 α true e ans h1 hk hC hconst x ρ hx hy hθ hEn hEd
      (squarefreeCheck_sound hsqE) (degree_lt_of_trim_length_lt hlenE) hr0 hgen
  · exact resAtanUAt_spec n (trim p) a u η.1 η.2 α false e ans h2 hk hC hconst x ρ hx hy hθ hEn
      hEd (squarefreeCheck_sound hsqE) (degree_lt_of_trim_length_lt hlenE) hr0 hgen

/-- **`resAtanUD` is correct.** -/
theorem resAtanUD_spec (αs : List ℚ) (e : UE) (ans : Bool) (h : resAtanUD αs e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold resAtanUD at h
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨na, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact resAtanU_spec na.1 na.2 u αs e ans h hC hconst x ρ hx hR hG

/-- The candidate values of the arctangent at the pole. -/
def resAs : List ℚ := [0, 1, -1, 2, -2, 1/2, -1/2]

lemma resAtanUD_ok : UOK (resAtanUD resAs) := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx
    hR hG ↦ resAtanUD_spec resAs e ans h hC hconst x ρ hx hR hG

/-! ### Zero terms dropped -/

/-- A term `0` or `0 · b`. -/
def isZ : UE → Bool
  | .cst q => q == 0
  | .mul (.cst q) _ => q == 0
  | _ => false

/-- **The terms `0 · b` of the sums dropped**, outside the nodes (the normalization of a radical
writes `y = w s + 0 · w`). -/
def dz : UE → UE
  | .add a b => if isZ b then dz a else if isZ a then dz b else .add (dz a) (dz b)
  | .mul a b => .mul (dz a) (dz b)
  | .neg a => .neg (dz a)
  | .inv a => .inv (dz a)
  | .x => .x
  | .cst q => .cst q
  | .root n a => .root n a
  | .exp a => .exp a
  | .log a => .log a
  | .atan a => .atan a

section DZ

variable {M : Type*} [Field M] (x : M) (ρ : UE → M)

lemma isZ_val : ∀ b : UE, isZ b = true → UE.val x ρ b = 0
  | .cst q, h => by
    simp only [isZ, beq_iff_eq] at h
    simp [UE.val, h]
  | .mul (.cst q) b, h => by
    simp only [isZ, beq_iff_eq] at h
    simp [UE.val, h]
  | .x, h => by simp [isZ] at h
  | .add _ _, h => by simp [isZ] at h
  | .mul .x _, h => by simp [isZ] at h
  | .mul (.add _ _) _, h => by simp [isZ] at h
  | .mul (.mul _ _) _, h => by simp [isZ] at h
  | .mul (.neg _) _, h => by simp [isZ] at h
  | .mul (.inv _) _, h => by simp [isZ] at h
  | .mul (.root _ _) _, h => by simp [isZ] at h
  | .mul (.exp _) _, h => by simp [isZ] at h
  | .mul (.log _) _, h => by simp [isZ] at h
  | .mul (.atan _) _, h => by simp [isZ] at h
  | .neg _, h => by simp [isZ] at h
  | .inv _, h => by simp [isZ] at h
  | .root _ _, h => by simp [isZ] at h
  | .exp _, h => by simp [isZ] at h
  | .log _, h => by simp [isZ] at h
  | .atan _, h => by simp [isZ] at h

lemma val_dz : ∀ e : UE, UE.val x ρ (dz e) = UE.val x ρ e
  | .add a b => by
    simp only [dz]
    split_ifs with hb ha
    · rw [val_dz a]; simp [UE.val, isZ_val x ρ b hb]
    · rw [val_dz b]; simp [UE.val, isZ_val x ρ a ha]
    · simp only [UE.val, val_dz a, val_dz b]
  | .mul a b => by simp only [dz, UE.val, val_dz a, val_dz b]
  | .neg a => by simp only [dz, UE.val, val_dz a]
  | .inv a => by simp only [dz, UE.val, val_dz a]
  | .x => rfl
  | .cst _ => rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

end DZ

lemma nodes_dz : ∀ (e n : UE), n ∈ (dz e).nodes → n ∈ e.nodes
  | .add a b, n, h => by
    simp only [dz] at h
    split_ifs at h
    · exact List.mem_append_left _ (nodes_dz a n h)
    · exact List.mem_append_right _ (nodes_dz b n h)
    · simp only [UE.nodes, List.mem_append] at h ⊢
      exact h.imp (nodes_dz a n) (nodes_dz b n)
  | .mul a b, n, h => by
    simp only [dz, UE.nodes, List.mem_append] at h ⊢
    exact h.imp (nodes_dz a n) (nodes_dz b n)
  | .neg a, n, h => by
    simp only [dz, UE.nodes] at h ⊢
    exact nodes_dz a n h
  | .inv a, n, h => by
    simp only [dz, UE.nodes] at h ⊢
    exact nodes_dz a n h
  | .x, n, h => h
  | .cst _, n, h => h
  | .root _ _, n, h => h
  | .exp _, n, h => h
  | .log _, n, h => h
  | .atan _, n, h => h

/-- **`D` after the zero terms are dropped**, when no node disappears. -/
def dzRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  if e.nodes.all (fun n ↦ decide (n ∈ (dz e).nodes)) then D (dz e) else none

lemma dzRun_ok (D : UE → Option Bool) (hD : UOK D) : UOK (dzRun D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold dzRun at h
  split_ifs at h with hall
  simp only [List.all_eq_true, decide_eq_true_eq] at hall
  have hR' : Realizes x ρ (dz e) := realizes_mono (nodes_dz e) hR
  have hG' : Gen K' x ρ (dz e) := fun z ↦
    gen_mono hG _ hall (insert x (ρ '' {t | t ∈ (dz e).nodes})) (Set.mem_insert _ _)
      (fun s hs ↦ Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩) z
  have key := hD _ ans h K' F' hC hconst x ρ hx hR' hG'
  rwa [val_dz] at key

/-- **Over the line of the first conic, a residue on the curve of the second** (genus `1`):
the conic read on a line (`asnDC`), the remaining radical normalized (`RNG.rnRun`), the zero
terms dropped, then `resAtanUD`. -/
def asnRes (e : UE) : Option Bool := asnDC (RNG.rnRun (dzRun (resAtanUD resAs))) e

/-- **`asnRes` is correct.** -/
theorem asnRes_spec (e : UE) (ans : Bool) (h : asnRes e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ resAtanUD_ok)) e ans h Kc E hC hconst x ρ hx hR hG


/-! ### The proposals with `x` among the antiderivatives -/

namespace AX

open LD AXS

/-- **The proposals of `AXS.cands` with `F = x` among the columns** (untrusted): a constant term
of an integrand written as one fraction (`1 + B′/(B² + 1)`, three primitives `log`, `asin` and
`atan` of their sum). -/
def candsW (withP : Bool) (e : UE) : List (UE × UE × UE) :=
  let A := UE.x :: e.nodes
  let ts := (EXS.terms e).dedup
  let recs := ts.filter (LD.ldTerm A)
  let unrec0 := ts.filter fun t ↦ !LD.ldTerm A t
  let unrec := if withP then unrec0 else []
  let pre := points A 3 60
  if pre.isEmpty then [] else
  let us : List (UE × UE) := (UE.x :: e.nodes.eraseDups).filterMap fun u ↦
    (dUE u).bind fun du ↦
      if pre.all (fun p ↦ ((evD A p u).map (·.2)) = some 0) then none else some (u, du)
  let cP : List UE := unrec.flatMap fun t ↦ us.map fun p ↦ UE.mul p.1 (.mul t (.inv p.2))
  let cL : List UE := UE.x :: (EXS.laNodes e).flatMap fun u ↦ [u, UE.mul u u, UE.mul .x u]
  let cs : List UE := cP ++ cL
  let rq : List (UE × ℚ) := e.nodes.eraseDups.filterMap fun r ↦
    match r with
    | .root 2 a => (radPoly? a).bind fun p ↦
        match CPoly.trim p with
        | [_, β, γ] =>
          if γ ≠ 0 then some (UE.mul (.add .x (.cst (β / (2 * γ)))) (.inv r), -1 / γ) else none
        | _ => none
    | _ => none
  let ac : List UE := (atCands e ++ rq).dedup.filterMap fun Bc ↦
    (dUE Bc.1).map fun dB ↦ UE.mul dB (.inv (.add (.mul Bc.1 Bc.1) (.cst Bc.2)))
  let n := cs.length + recs.length + ac.length
  if 200 < n then [] else
  let pts := points A (n + 6) (8 * n + 80)
  let rows : List (List ℕ) := pts.filterMap fun p ↦ do
    -- `(u t / u′)′` from the dual values of `t`, `u`, `u′`, each computed once
    let tv ← unrec.mapM fun t ↦ evD A p t
    let uv ← us.mapM fun q ↦ do pure (← evD A p q.1, ← evD A p q.2)
    let cF₁ ← tv.flatMap (fun tt ↦ uv.map fun ud ↦
        let (t, t') := tt
        let ((u, u'), (d, d')) := ud
        if d % ell = 0 then none else
        let i := invM d
        some (((u' * t + u * t') % ell * i + (ell - u * t % ell * d' % ell * i % ell * i % ell))
          % ell)) |>.mapM id
    let cF₂ ← cL.mapM fun F ↦ (evD A p F).map (·.2)
    let cF := cF₁ ++ cF₂
    let cR ← recs.mapM fun t ↦ (evD A p t).map (·.1)
    let cT ← ac.mapM fun t ↦ (evD A p t).map (·.1)
    let (v, _) ← evD A p e
    pure (cT ++ cR ++ cF ++ [v])
  if rows.length < n + 2 then [] else
  match solveM n rows with
  | none => []
  | some sol =>
    match sol.mapM ratRec with
    | none => []
    | some q =>
      [(EXS.sumC cs (q.drop (ac.length + recs.length)),
        EXS.sumC recs ((q.drop ac.length).take recs.length),
        EXS.sumC ac (q.take ac.length))]

/-- **The proposals without the integrations by parts** (`F` among `x`, the nodes `θ`, `θ²`,
`x θ`; few columns, a unique solution; those with the integrations by parts are `AXS.cands`). -/
def candsX (e : UE) : List (UE × UE × UE) := candsW false e

/-- **Exact derivatives over several radicals, with the proposals of `candsX`: elementary.** -/
def axDecideX (e : UE) : Option Bool :=
  let cs := candsX e
  if cs.isEmpty then none
  else if cs.any (fun p ↦ axCheckF (fList e 2) e p.1 p.2.1 p.2.2) then some true else none

theorem axDecideX_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : axDecideX e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [axDecideX] at h
  split_ifs at h with h0 ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ axCheckF_hei x ρ _ e p.1 p.2.1 p.2.2 hR hx (fList_ok x ρ e hR hx 2) hp,
    fun _ ↦ rfl⟩

lemma axDecideX_ok : UOK axDecideX := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
  axDecideX_spec e ans h x ρ hx hR

/-- **`axDecideX` after the real branch of one root** (`brRun` with the plan of `brFind`). -/
def axBX (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun axDecideX pl e
  | none => none

/-- **`axBX` is correct** under `RealBranch` for the plan of `brFind`. -/
theorem axBX_spec (e : UE) (ans : Bool) (h : axBX e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold axBX at h
  split at h
  next pl hpl => exact brRun_spec _ axDecideX_ok pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

end AX

end Uni
