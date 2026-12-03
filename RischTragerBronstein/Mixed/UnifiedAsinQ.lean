import RischTragerBronstein.Mixed.UnifiedAsin2
import RischTragerBronstein.Mixed.UnifiedAsinMG
import RischTragerBronstein.Mixed.UnifiedRadTrans
import RischTragerBronstein.Mixed.SqrtSquare

/-!
# Quotient antiderivatives over several primitives

The arcsine inputs with three primitives that are exact derivatives of quotients
(`x/atan(√(x − 2)) + asin(x/3)³/(exp(2x + 1) + asin(x/2))`, the derivative of
`(exp(√x) + acos(x/2) + atan(x + 2)³)/(x + log(atan √x))`) are outside the proposals of
`AXS.cands`: its columns are `u · t/u′` for the *atoms* `u`, while here the denominator `D` of the
antiderivative is a sum of primitives (and an exponential), whose square is the denominator of the
integrand.

* **The proposals** (`AXQ.candsQ`, untrusted): the antiderivative a combination of `N/D` for the
  bases `D` of the squared factors of the denominators of `e` (`sqDens`) and the numerators `N`
  among `1`, `x` and the products of the transcendental factors (and inverses of such) of the
  terms of `e` (`monos`), these products themselves (`exp(2 − 2x) asin(x/3)/exp(x)`); the
  nested radicals of `e` themselves (`√(√(2x² + x − 1) + asin(x/2))`); `x`, `θ`, `θ²`, `x θ` for
  the logarithms and arctangents `θ`. Beside them the terms recognised by `ldDecide`, the
  logarithmic derivatives `u′/u` of the atoms (`log(log(…)) + log(asin(x/3)) + (4/3) log x`), and
  the arctangent terms of `AXS.cands`. The coefficients modulo the prime `ℓ` of `AXS`, by rational
  reconstruction; the system is small, so its solution is the intended one.
* **The check** (`axCheckK`, `axCheckK_hei`): `axCheckF` with `k` levels of elimination in the
  nonzero test of the denominators (`nzT e f k`); `1/(exp(2x + 1) + asin(x/2))` needs two (if
  `B = T + θ = 0` then `B′ − 2B = θ′ − 2θ = 0`, and then `(θ′ − 2θ)′ = θ″ − 2θ′`, a nonzero algebraic
  function of `x`, vanishes).
* `axDQ` (`axDQ_spec`, elementary only); on the real branch of one root (`axQ1`, `axQ1_spec`) or of
  two roots (`axQ2`, `axQ2_spec`, under the two `RealBranch` hypotheses of `brFind2`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace AX

open LD

/-! ### The check with `k` levels of elimination -/

/-- The normal form over the atoms of `e` with `k` levels of elimination in the nonzero test. -/
abbrev nfK (k : ℕ) (fl : List Bool) (e : UE) : UE → Option EX.NF :=
  nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e) (nzT e (fun j ↦ fl.getD j false) k)
    (smE e (fun j ↦ fl.getD j false))

/-- **The check** of `axCheckF` with `k` levels of elimination in the nonzero test, and the
logarithmic terms `L = ∑ c D′/D` (`lgUE`) beside `R` and `T`: `e − (R + L + T) ≡ q F′`. -/
def axCheckK (k : ℕ) (fl : List Bool) (e F R : UE) (Ls : List (ℚ × UE)) (T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    LD.ldSum (UE.x :: e.nodes) R && atSum T &&
    match RTX.lgUE Ls with
    | none => false
    | some L =>
      match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
          (nzT e (fun j ↦ fl.getD j false) k) (smE e (fun j ↦ fl.getD j false)) F with
      | none => false
      | some rs =>
        match nfK k fl e (sInv (.add e (.neg (.add (.add R L) T)))) with
        | some r => propG (clE e) r rs.2
        | none => false

theorem axCheckK_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (k : ℕ) (fl : List Bool) (e F R : UE) (Ls : List (ℚ × UE)) (T : UE) (hR : Realizes x ρ e)
    (hx : x′ = 1) (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckK k fl e F R Ls T = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold axCheckK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hF, hRn⟩, hTn⟩, hLn⟩, hl⟩, ht⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX := nzT_ne x ρ e hR hx _ hfl k
  split at hm
  · simp at hm
  · next L hL =>
    split at hm
    · simp at hm
    · next rr hd =>
      split at hm
      · next r hr =>
        have hsm := smE_ok x ρ e hR hx _ hfl
        obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
        obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
        rw [val_sInv] at v₁
        obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
          (mev_ne_zero _ _ _ hfl n₂) q₂
        have hRe := ldSum_hei x ρ hR hx R hRn hl
        have hTe := atSum_hei x ρ e hR hx T hTn ht
        have hLe := RTX.lgUE_hei x ρ e hR hx Ls L hLn hL
        have h1 : UE.val x ρ e + -((UE.val x ρ R + UE.val x ρ L) + UE.val x ρ T) =
            q * (UE.val x ρ F)′ := by
          have := v₁
          simp only [UE.val, ev] at this
          rw [this, hq, hdv]
          rfl
        have heq : UE.val x ρ e =
            ((q : E) * UE.val x ρ F)′ + ((UE.val x ρ R + UE.val x ρ L) + UE.val x ρ T) := by
          rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
          linear_combination h1
        rw [heq]
        exact (hasElementaryIntegral_of_deriv _).add ((hRe.add hLe).add hTe)
      · simp at hm

end AX

/-! ### The proposals (untrusted) -/

namespace AXQ

open AX AXS LD

/-- The factors of a product. -/
def facs : UE → List UE
  | .mul a b => facs a ++ facs b
  | .neg a => facs a
  | t => [t]

/-- **The bases of the squared factors of the denominators** (not constants). -/
def sqDens : UE → List UE
  | .inv a =>
    let fs := facs a
    (fs.filter fun f ↦ (match f with | .cst _ => false | _ => true) &&
      decide (2 ≤ fs.count f)).eraseDups ++ sqDens a
  | .add a b => sqDens a ++ sqDens b
  | .mul a b => sqDens a ++ sqDens b
  | .neg a => sqDens a
  | _ => []

/-- A transcendental atom: `x`, an exponential, a logarithm, an arctangent. -/
def trAtom : UE → Bool
  | .x | .exp _ | .log _ | .atan _ => true
  | _ => false

/-- The product of a list. -/
def prodL : List UE → UE
  | [] => .cst 1
  | [a] => a
  | a :: as => .mul a (prodL as)

/-- A transcendental atom or its inverse. -/
def trFac : UE → Bool
  | .inv a => trAtom a
  | a => trAtom a

/-- **The numerators**: `1`, `x`, and for each term the product of its transcendental factors
and of their inverses. -/
def monos (e : UE) : List UE :=
  ([UE.cst 1, .x] ++ (EXS.terms e).map fun t ↦ prodL ((facs t).filter trFac)).eraseDups

/-- The radicals of `e` whose radicand has a node (a candidate antiderivative). -/
def nestRoots (e : UE) : List UE :=
  e.nodes.eraseDups.filter fun r ↦ match r with
    | .root _ a => !a.nodes.isEmpty
    | _ => false

/-- **The proposals** `(F, R, Ls, T)` (see the module doc). -/
def candsQ (e : UE) : List (UE × UE × List (ℚ × UE) × UE) :=
  let A := UE.x :: e.nodes
  let ts := (EXS.terms e).dedup
  let recs0 := ts.filter (LD.ldTerm A)
  let pre := points A 3 60
  if pre.isEmpty then [] else
  let us : List (UE × UE) := (UE.x :: e.nodes.eraseDups).filterMap fun u ↦
    (dUE u).bind fun du ↦
      if pre.all (fun p ↦ ((evD A p u).map (·.2)) = some 0) then none else some (u, du)
  let lds : List UE := us.map fun p ↦ p.1
  let recs : List UE := recs0
  let ds := (sqDens e).eraseDups
  let ns := monos e
  let cQ : List UE := ds.flatMap fun D ↦ ns.map fun N ↦ UE.mul N (.inv D)
  let cL : List UE := UE.x :: nestRoots e ++ ns.filter (· != .cst 1) ++
    (EXS.laNodes e).eraseDups.flatMap fun u ↦ [u, UE.mul u u, UE.mul .x u]
  let cs : List UE := (cQ ++ cL).eraseDups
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
  let n := cs.length + recs.length + lds.length + ac.length
  if 120 < n then [] else
  let pts := points A (n + 6) (8 * n + 80)
  let rows : List (List ℕ) := pts.filterMap fun p ↦ do
    let cF ← cs.mapM fun F ↦ (evD A p F).map (·.2)
    let cR ← recs.mapM fun t ↦ (evD A p t).map (·.1)
    let cG ← lds.mapM fun u ↦ do
      let (a, da) ← evD A p u
      if a % ell = 0 then none else pure (da * invM a % ell)
    let cT ← ac.mapM fun t ↦ (evD A p t).map (·.1)
    let (v, _) ← evD A p e
    pure (cT ++ cR ++ cG ++ cF ++ [v])
  if rows.length < n + 2 then [] else
  match solveM n rows with
  | none => []
  | some sol =>
    match sol.mapM ratRec with
    | none => []
    | some q =>
      [(EXS.sumC cs (q.drop (ac.length + recs.length + lds.length)),
        EXS.sumC recs ((q.drop ac.length).take recs.length),
        ((lds.zip ((q.drop (ac.length + recs.length)).take lds.length)).filter
          (fun p ↦ p.2 ≠ 0)).map (fun p ↦ (p.2, p.1)),
        EXS.sumC ac (q.take ac.length))]

end AXQ

/-! ### The decisions -/

namespace AX

/-- **Exact derivatives of quotients, plus logarithmic and arctangent terms: elementary**
(the proposals of `candsQ`, the check with two levels of elimination). -/
def axDQ (e : UE) : Option Bool :=
  let cs := AXQ.candsQ e
  if cs.isEmpty then none
  else if cs.any (fun p ↦ axCheckK 2 (fList e 2) e p.1 p.2.1 p.2.2.1 p.2.2.2) then some true
  else none

theorem axDQ_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : axDQ e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [axDQ] at h
  split_ifs at h with h0 ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ axCheckK_hei x ρ 2 _ e p.1 p.2.1 p.2.2.1 p.2.2.2 hR hx
    (fList_ok x ρ e hR hx 2) hp, fun _ ↦ rfl⟩

lemma axDQ_ok : UOK axDQ := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
  axDQ_spec e ans h x ρ hx hR

/-- **`axDQ` on the parsed expression is correct** (no hypothesis). -/
theorem axQ0_spec (e : UE) (ans : Bool) (h : axDQ e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  axDQ_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`axDQ` after the real branch of one root** (`brRun` with the plan of `brFind`). -/
def axQ1 (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRun axDQ pl e
  | none => none

/-- **`axQ1` is correct** under `RealBranch` for the plan of `brFind`. -/
theorem axQ1_spec (e : UE) (ans : Bool) (h : axQ1 e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold axQ1 at h
  split at h
  next pl hpl => exact brRun_spec _ axDQ_ok pl e ans h hC hconst x ρ hx hR hG (hB pl hpl)
  next => cases h

/-- **`axDQ` after two real branches** (the plans of `brFind2`). -/
def axQ2 (e : UE) : Option Bool :=
  (brFind2 e).bind fun pp ↦ brRun2 axDQ pp.1 pp.2 e

/-- **`axQ2` is correct** under `RealBranch` for the two plans of `brFind2`. -/
theorem axQ2_spec (e : UE) (ans : Bool) (h : axQ2 e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pp, brFind2 e = some pp → RealBranch x ρ pp.1 ∧ RealBranch x ρ pp.2) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold axQ2 at h
  obtain ⟨pp, hpp, h⟩ := Option.bind_eq_some_iff.mp h
  exact brRun2_spec _ axDQ_ok pp.1 pp.2 e ans h hC hconst x ρ hx hR hG (hB pp hpp).1
    (hB pp hpp).2

/-- **`axDQ` on the real branch of one root, after the normalization of dependent nodes**
(`exp(4x² + 8x − 4) = exp(2x² + 4x − 2)²`, `exp(−x) = exp(x)⁻¹`; `depRun`, in the function
semantics). -/
def axQD (e : UE) : Option Bool :=
  match brFind e with
  | some pl => brRunF (depRun axDQ) pl e
  | none => none

/-- `depRun axDQ` is correct in the function semantics. -/
lemma depRun_axDQ_okF : UOKF (depRun axDQ) :=
  fun e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG ↦
    depRun_spec _ axDQ_ok e ans h hC hc x ρ hx hRF hG

/-- **`axQD` is correct** in the function semantics (`RealizesF`), under `RealBranch` for the
plan of `brFind`. -/
theorem axQD_spec (e : UE) (ans : Bool) (h : axQD e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    [Differential K'] [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen K' x ρ e)
    (hB : ∀ pl, brFind e = some pl → RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold axQD at h
  split at h
  next pl hpl =>
    exact brRunF_spec _ depRun_axDQ_okF pl e ans h hC hconst x ρ hx hRF hG (hB pl hpl)
  next => cases h

/-- **When to try `axDQ`** (the tool's choice, no part of a theorem): an arcsine (`axGate`) and a
squared compound denominator, a nested radical, or a logarithm of a radical or of a
transcendental function. -/
def axQGate (e : UE) : Bool :=
  axGate e && (!(AXQ.sqDens e).isEmpty || !(AXQ.nestRoots e).isEmpty ||
    e.nodes.any fun n ↦ match n with
      | .log a => !a.nodes.isEmpty
      | _ => false)

/-- **When to try `axQD`** (the tool's choice): an arcsine and at least three exponential nodes. -/
def axQDGate (e : UE) : Bool :=
  axGate e && decide (3 ≤ (e.nodes.eraseDups.filter fun n ↦ match n with
    | .exp _ => true
    | _ => false).length)

end AX

end Uni
