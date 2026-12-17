import RischTragerBronstein.Mixed.AsinMore
import RischTragerBronstein.Mixed.UnifiedDepExpF

/-!
# Exponentials dependent up to constants beside an arcsine; cancelled radicals before the
integration by parts (a149)

**Constant offsets.** `eˣ cosh(3x + 3) asin(x/3)` has the exponential nodes `exp x` and
`exp(3x + 3) = e³ (eˣ)³`: the integrand is `(e³ e⁴ˣ + e⁻³ e⁻²ˣ)/2 · asin(x/3)`, two powers of one
exponential with two different constant factors. a146's `affSplitRun` (`UnifiedDepExpF`) writes
`exp(3x + 3)` as `κ v³` with `v = exp x` and a constant node `κ = exp(c)`, `cstRootLiftList`
adjoins `L`-th roots `γ` of the constants, and `ConstFactor.cfRun` rescales `v` by a monomial `m`
in the roots so that both terms carry the same constant factor, then drops it. The scaling solver
`cfSolve` of `ConstFactor` only solves constraints in which the unknown scaling has the
coefficient `±1`; here the constraint is `3 m + (0, 12) = −3 m − (0, 12)` (coefficient `6`).
`cfStepK` solves `k m = r` when `k` divides `r` (untrusted: `cfRun` checks the plan, `cfRun_ok`).

* `cfPlanK`, `depPostCFK`, `tryK`, **`affK D`**; **`affK_ok : UOK D → UOK (affK D)`**.

**Cancelled radicals** (`exp(x) sin x asin x + eˣ cos x asin x + eˣ sin x/√(1 − x²)`, the
derivative of `eˣ sin x asin x`). After a140's reading in `u` the integrand is
`cos u · (u A + B/cos u)`: the integration by parts of a145 reads its integrand in the Laurent
normal form over the nodes and fails on the quotient by `cos u = (T + 1/T)/2`. `simpC` (untrusted)
expands the products, keeping atomic the expressions that also occur inverted, cancels `f · f⁻¹`
in each term and expands again; `relCancelRun` checks `e = simpC e` (`REL.zeroNF`, the normal
forms with the nonzero tests of the denominators) and decides on the padded result.

* **`ibpC_ok : UOK (ibpC D)`** for every correct `D`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace ADK

/-! ### The scaling solver with integer coefficients (untrusted) -/

/-- A constraint with one unknown scaling of coefficient `k ≠ 0`, `k` dividing the constant
vector: its value. -/
def cfStepK (σ : List (UE × List ℤ)) (c : CFLin × CFLin) : Option (UE × List ℤ) :=
  let r := lfEval σ (lfAdd c.1 (lfNeg c.2))
  match r.2.filter (fun p ↦ p.2 ≠ 0) with
  | [(t, k)] => if r.1.all (fun a ↦ a % k == 0) then some (t, r.1.map fun a ↦ -a / k) else none
  | _ => none

def cfSolveK (cs : List (CFLin × CFLin)) : ℕ → List (UE × List ℤ) → List (UE × List ℤ)
  | 0, σ => σ
  | n + 1, σ =>
    match cs.findSome? (cfStepK σ) with
    | some p => cfSolveK cs n (σ ++ [p])
    | none => σ

/-- **The plan** of `cfPlan` with the solver `cfSolveK`. -/
def cfPlanK (e : UE) : CFPlan :=
  let ks := (e.nodes.filter cfCN).eraseDups
  let cs := (cfCons ks e).2
  ⟨ks, cfSolveK cs (cs.length + 1) []⟩

/-! ### The decider -/

/-- `depPostCF` with `cfPlanK`. -/
def depPostCFK (D : UE → Option Bool) (e : UE) : Option Bool :=
  let runCF := fun w : UE ↦
    (cfRun D (cfPlanK w) w).orElse fun _ ↦ cfLin D (cfPlanK w) w
  (runCF e).orElse fun _ ↦
    let eSimp := depCancelSimp e
    if eSimp == e then none else relCancelRun runCF eSimp e

theorem depPostCFK_ok (D : UE → Option Bool) (hD : UOK D) : UOK (depPostCFK D) := by
  have hcf : UOK (fun w ↦ (cfRun D (cfPlanK w) w).orElse fun _ ↦ cfLin D (cfPlanK w) w) :=
    fun w ans hw ↦ ((cfRun_ok D hD (cfPlanK w)).orElse (cfLin_ok D hD (cfPlanK w))) w ans hw
  refine hcf.orElse fun e ans h ↦ ?_
  dsimp only at h
  split_ifs at h
  exact relCancelRun_ok _ hcf (depCancelSimp e) e ans h

/-- `depTryPlans` with `depPostCFK`. -/
def tryK (D : UE → Option Bool) : List (AffSplitPlan × List (ℚ × ℚ × ℕ)) → UE → Option Bool
  | [], _ => none
  | (P, lifts) :: rest, e =>
    (affSplitRun (cstRootLiftList (depPostCFK D) lifts) P e).orElse fun _ ↦ tryK D rest e

lemma tryK_ok (D : UE → Option Bool) (hD : UOK D) :
    ∀ ps : List (AffSplitPlan × List (ℚ × ℚ × ℕ)), UOK (tryK D ps)
  | [] => fun _ _ h ↦ by cases h
  | (P, lifts) :: rest =>
    (affSplitRun_ok _ (cstRootLiftList_ok _ (depPostCFK_ok D hD) lifts) P).orElse
      (tryK_ok D hD rest)

/-- **Exponentials dependent up to constant factors, then `D`**: `affExpDecideG` with the
scaling solver `cfSolveK`. -/
def affK (D : UE → Option Bool) (e : UE) : Option Bool := tryK D (depAffPlans e) e

theorem affK_ok (D : UE → Option Bool) (hD : UOK D) : UOK (affK D) :=
  fun e ans h ↦ tryK_ok D hD (depAffPlans e) e ans h

/-! ### Cancelled quotients before the integration by parts (untrusted rewriting, checked) -/

/-- The inverted subterms outside the nodes. -/
def invs : UE → List UE
  | .add a b | .mul a b => invs a ++ invs b
  | .neg a => invs a
  | .inv a => a :: invs a
  | _ => []

/-- A term: a coefficient and a list of factors. -/
abbrev Tm := ℚ × List UE

/-- The expansion of the products over the sums, the expressions of `keep` atomic. -/
def expandK (keep : List UE) : UE → List Tm
  | .cst c => [(c, [])]
  | .add a b =>
    if keep.contains (.add a b) then [(1, [.add a b])] else expandK keep a ++ expandK keep b
  | .neg a => (expandK keep a).map fun t ↦ (-t.1, t.2)
  | .mul a b =>
    if keep.contains (.mul a b) then [(1, [.mul a b])]
    else (expandK keep a).flatMap fun s ↦ (expandK keep b).map fun t ↦ (s.1 * t.1, s.2 ++ t.2)
  | .inv (.cst c) => [(c⁻¹, [])]
  | e => [(1, [e])]

/-- `f · f⁻¹` cancelled in a list of factors. -/
def cancel1 (fs : List UE) : List UE :=
  fs.foldl (fun acc f ↦
    match f with
    | .inv g => if acc.contains g then acc.erase g else acc ++ [f]
    | g => if acc.contains (.inv g) then acc.erase (.inv g) else acc ++ [g]) []

def prodU (fs : List UE) : UE := fs.foldl (fun acc f ↦ .mul acc f) (.cst 1)

def sumU (ts : List Tm) : UE :=
  ts.foldl (fun acc t ↦ .add acc (.mul (.cst t.1) (prodU t.2))) (.cst 0)

/-- An upper bound of the number of terms of the expansion. -/
def nTm : UE → ℕ
  | .add a b => nTm a + nTm b
  | .mul a b => nTm a * nTm b
  | .neg a => nTm a
  | _ => 1

/-- **The rewriting**: expanded with the inverted expressions atomic, cancelled, expanded
again (`e` itself when the expansion would have more than `400` terms). -/
def simpC (e : UE) : UE :=
  if nTm e > 400 then e else
  let keep := (invs e).filter fun a ↦
    match a with
    | .add _ _ => true
    | .mul _ _ => true
    | _ => false
  let ts := (expandK keep e).map fun t ↦ (t.1, cancel1 t.2)
  sumU (expandK [] (sumU ts))

/-- **`D` on the cancelled expression**, padded with the nodes of `e`, after the check of
`relCancelRun`; only when a quotient was cancelled. -/
def ibpC (D : UE → Option Bool) (e : UE) : Option Bool :=
  let e' := simpC e
  if (invs e').length < (invs e).length then relCancelRun D (IB.pad e e') e else none

theorem ibpC_ok (D : UE → Option Bool) (hD : UOK D) : UOK (ibpC D) := by
  intro e ans h
  unfold ibpC at h
  dsimp only at h
  split_ifs at h
  exact relCancelRun_ok D hD _ e ans h

end ADK

end Uni
