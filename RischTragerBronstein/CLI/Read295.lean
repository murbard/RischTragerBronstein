import RischTragerBronstein.Mixed.TrigRead295
import RischTragerBronstein.Mixed.TERead295
import RischTragerBronstein.Mixed.UnifiedRadNorm
import RischTragerBronstein.Mixed.UnifiedSinSub
import RischTragerBronstein.Mixed.UnifiedTan
import RischTragerBronstein.Mixed.UnifiedSq
import RischTragerBronstein.CLI.Read290
import RischTragerBronstein.Mixed.TrigOrder
import RischTragerBronstein.Mixed.UnifiedExpPoly
import RischTragerBronstein.Mixed.UnifiedLogK
import RischTragerBronstein.Mixed.UnifiedKK
import RischTragerBronstein.Mixed.UnifiedTrigArg
import RischTragerBronstein.Mixed.UnifiedLogDeriv
import RischTragerBronstein.Mixed.UnifiedExact
import RischTragerBronstein.Mixed.UnifiedTrigRtL
import RischTragerBronstein.Mixed.UnifiedResTrig
import RischTragerBronstein.Mixed.UnifiedTrigRtLN
import RischTragerBronstein.Mixed.UnifiedTrigRt
import RischTragerBronstein.Mixed.UnifiedTrigRtN
import RischTragerBronstein.Mixed.UnifiedTrigEPLog
import RischTragerBronstein.Mixed.UnifiedTrigEPAtan
import RischTragerBronstein.Mixed.TrigConic
import RischTragerBronstein.Mixed.UnifiedConstScale
import RischTragerBronstein.Mixed.UnifiedConstPrimKK
import RischTragerBronstein.Mixed.TrigLogVar
import RischTragerBronstein.Mixed.TrigMultiSpec240
import RischTragerBronstein.Mixed.TrigTop231

/-!
# (a295, round 18) The reading in `S = sin b`, `C = cos b` as a proved reading: the part of the tool

The trigonometric routes of `CLI/Parse.lean` that write the input as an expression of `Uni.UTN`
(`PE.toUTN`, arguments by `trigBasesOf`, `polyBase`) or `Uni.UT` (`PE.toUTrig`) and run a decider
proved for every differential field with `S' = b'C`, `C' = -b'S`, `S^2 + C^2 = 1` call
`a295ReadN` / `a295Read1` after the decider has answered: the input as the typed expression
`a : Uni.RM.UET` (`PE.toUET`, the tree of the parser constructor by constructor), the arguments
and the expression decided. A value `t` of `a295PointN` is a rational point at which the
checkers of `Uni.R295.utn_real` pass; `a295PointN_spec`, `a295Point1_spec` are the statements
the tag cites. Nothing here decides: only the tag depends on it.

`RTB.CLI.A295`: the theorems that the deciders of those routes are correct in the shape the
model needs (`Uni.R295.TOK1` for one argument; `Uni.TOK` for several where the library states
only a `_spec`), so that every theorem named in a tag is a term Lean has checked.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open Uni Uni.RM Uni.GE Uni.HR

/-- **The search for a point** at which the expression `e` in the sines and cosines of the
multiples of the arguments `bs` is proved to be the function of the typed expression `a`: the
model expression `Uni.LW.eT bs e` has no logarithm of a constant, the indices and the nodes
pass `Uni.R295.subChk`, `Uni.R290.rd` passes between the input read through Euler's formulas
and the reading `e.read bs`, and the three expressions are good (`Uni.HR.goodW`). -/
def a295PointN (a : UET) (bs : List UE) (e : UTN) : Option ℚ :=
  if R290.noCLog (LW.eT bs e) && R295.subChk bs e && decide (a290Size (e.read bs) ≤ 4000) then
    (a290Cands a (e.read bs)).find? fun t ↦
      R290.rd t a.toUE (e.read bs) && a296GW t a.toUE && a296GW t (e.read bs) &&
        a296GW t (LW.eT bs e)
  else none

/-- **What a value of `a295PointN` proves** (`Uni.R295.utn_real`): for a decider `Td` correct
for the functions (`Uni.R295.TOKM`: every decider proved `Uni.TOK`, by `tokm_of_tok`) that
answers `ans` on `bs`, `e`, `ans = true` iff the germ at `t` of the function typed has an
elementary integral over the differential field generated over `ℂ` by the germs of `x` and of
the nodes of the input read through Euler's formulas; and the function typed (`UET.fv a`) is
the function of the reading `e.read bs` on a neighbourhood of `t`. -/
theorem a295PointN_spec {Td : List UE → UTN → Option Bool} (hT : R295.TOKM Td) {a : UET}
    {bs : List UE} {e : UTN} {ans : Bool} {t : ℚ} (h : Td bs e = some ans)
    (hp : a295PointN a bs e = some t) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 (e.read bs) := by
  unfold a295PointN at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  exact R295.utn_real hT h h'.1.1.1 (a296GW_spec h'.1.1.2) (a296GW_spec h'.1.2)
    (a296GW_spec h'.2) hc.1.1 hc.1.2

/-- **The same for one argument** (`Uni.R295.ut_real`): `D` a decider in the shape of
`tDecide_spec` (`Uni.R295.TOK1`), the point that of `a295PointN` for `[b]` and `e.toN`. -/
theorem a295Point1_spec {D : UE → UT → Option Bool} (hD : R295.TOK1 D) {a : UET} {b : UE}
    {e : UT} {ans : Bool} {t : ℚ} (h : D b e = some ans)
    (hp : a295PointN a [b] e.toN = some t) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 (e.read b) := by
  unfold a295PointN at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  rw [R295.toN_read] at h'
  exact R295.ut_real hD h h'.1.1.1 (a296GW_spec h'.1.1.2) (a296GW_spec h'.1.2)
    (a296GW_spec h'.2) hc.1.1 hc.1.2

/-- **The end of a tag whose reading in `S`, `C` is proved** (`a295PointN` gave the point `t`);
`thm`: the theorem that the decider of the tag is correct for the functions; `by_`: the theorem
of this file that applies. -/
def a295Tag (t : ℚ) (thm by_ : String) : String :=
  "; for the functions near z0 = " ++ a290Q t ++ ": the read expression is, on a " ++
    "neighbourhood of z0, the function of the integrand printed above, with the complex exp, " ++
    "sin, cos and the principal branches of log, atan and the roots (Uni.RM.UET.fv of its " ++
    "tree, constructor by constructor); here the read expression is the expression decided, " ++
    "in the arguments b_j and the multiples k chosen by the tool, with sin(k b_j) = " ++
    "(t_j^k - 1/t_j^k)/(2i), cos(k b_j) = (t_j^k + 1/t_j^k)/2, t_j = exp(i b_j) " ++
    "(Uni.UTN.read), and the check is structural (Uni.R290.rd, rd_spec: the same " ++
    "constructors, sin a and cos a of the input through t = exp(i a) by Uni.RM.UET.fv_toUE, " ++
    "exp(i k b) against a power of exp(i b) by a polynomial identity of the arguments); in " ++
    "the field of the germs at z0 the value of the expression decided, with S_j, C_j the " ++
    "germs of sin b_j, cos b_j, is the value of that reading (Uni.R295.val_read) and the " ++
    "hypotheses of the theorem of the decider hold (" ++ thm ++ "); the input read through " ++
    "Euler's formulas, the reading and the expression of the model pass Uni.HR.goodW at z0 " ++
    "(rational enclosures; or Uni.C296.goodWC, discs where a value is not real: " ++
    "RTB.CLI.a296GW_spec) and have no logarithm of a constant, so that no transcendence " ++
    "statement is used: by " ++ by_ ++ " the verdict is the truth about the germ at z0 of " ++
    "that function, over the differential field generated over C by the germs at z0 of x " ++
    "and of the nodes of that integrand read through Euler's formulas"

/-- The tag end for the typed expression `a`, the arguments `bs` and the expression `e`
(empty when no point is found: the tag then keeps its wording). `thm`: a term of type
`Uni.R295.TOKM Td` for the decider `Td` of the tag. -/
def a295ReadN (a : UET) (bs : List UE) (e : UTN) (thm : String) : String :=
  match a295PointN a bs e with
  | some t => a295Tag t thm "Uni.R295.utn_real (RTB.CLI.a295PointN_spec)"
  | none => ""

/-- The same for one argument; `thm`: a term of type `Uni.R295.TOK1 D` for the decider `D` of
the tag. -/
def a295Read1 (a : UET) (b : UE) (e : UT) (thm : String) : String :=
  match a295PointN a [b] e.toN with
  | some t => a295Tag t thm "Uni.R295.ut_real (RTB.CLI.a295Point1_spec)"
  | none => ""

/-! ### The answers under a constant `W` proved nonzero -/

/-- **The search for a point for the transfer** (`Uni.R295.utn_transfer`): as `a295PointN`
without the condition on the logarithms of constants. -/
def a295PointH (a : UET) (bs : List UE) (e : UTN) : Option ℚ :=
  if R295.subChk bs e && decide (a290Size (e.read bs) ≤ 4000) then
    (a290Cands a (e.read bs)).find? fun t ↦
      R290.rd t a.toUE (e.read bs) && a296GW t a.toUE && a296GW t (e.read bs) &&
        a296GW t (LW.eT bs e)
  else none

/-- **What a value of `a295PointH` proves**: the model expression is good at `t` (the
hypothesis of the theorems of the model: `Uni.LW.tokn_realG` and the like), and the statement
of those theorems, on the value of `e` with `Sⱼ`, `Cⱼ` the germs at `t` of `sin bⱼ`, `cos bⱼ`,
is the statement on the germ at `t` of the function typed; and that function is the function
of `e.read bs` near `t`. -/
theorem a295PointH_spec {a : UET} {bs : List UE} {e : UTN} {t : ℚ}
    (hp : a295PointH a bs e = some t) :
    Good (t : ℂ) ov0 (LW.eT bs e) ∧
      (HasElementaryIntegral (UTN.val (xR (t : ℂ) ov0 (LW.eT bs e))
          (ρR (t : ℂ) ov0 (LW.eT bs e)) (LW.sinG (t : ℂ) bs e) (LW.cosG (t : ℂ) bs e) e) ↔
        HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 (e.read bs) := by
  unfold a295PointH at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  exact ⟨a296GW_spec h'.2, R295.utn_transfer h'.1.1.1 (a296GW_spec h'.1.1.2)
    (a296GW_spec h'.1.2) (a296GW_spec h'.2) hc.1⟩

/-- The tag end for an answer "not elementary" that rests on a constant `W` proved nonzero by
the theorem `thm` of the model (`Uni.LW.tokn_real`, `tokn_realG`, `trigDepK_realG`,
`trigLinK_realG`, `trigLinK_realG'`, whose hypothesis, Schanuel's theorem, the tag names): empty
when no point is found. -/
def a295ReadH (a : UET) (bs : List UE) (e : UTN) (thm : String) : String :=
  match a295PointH a bs e with
  | some t =>
    "; for the functions near z0 = " ++ a290Q t ++ ": the read expression is, on a " ++
    "neighbourhood of z0, the function of the integrand printed above, with the complex exp, " ++
    "sin, cos and the principal branches of log, atan and the roots (Uni.RM.UET.fv of its " ++
    "tree, constructor by constructor); here the read expression is the expression decided, " ++
    "in the arguments b_j and the multiples k chosen by the tool, with sin(k b_j) = " ++
    "(t_j^k - 1/t_j^k)/(2i), cos(k b_j) = (t_j^k + 1/t_j^k)/2, t_j = exp(i b_j) " ++
    "(Uni.UTN.read), and the check is structural (Uni.R290.rd, rd_spec); the input read " ++
    "through Euler's formulas, the reading and the expression of the model pass " ++
    "Uni.HR.goodW at z0 " ++
    "(rational enclosures; or Uni.C296.goodWC, discs where a value is not real: " ++
    "RTB.CLI.a296GW_spec), so that " ++ thm ++ " applies at z0 (with the " ++
    "hypothesis named in this tag): the value of the expression decided, with S_j, C_j the " ++
    "germs at z0 of sin b_j, cos b_j, has no elementary integral in the field of the germs " ++
    "at z0; by Uni.R295.utn_transfer (RTB.CLI.a295PointH_spec, Uni.R295.val_read) that is " ++
    "the statement that the germ at z0 of that function has no elementary integral over the " ++
    "differential field generated over C by the germs at z0 of x and of the nodes of that " ++
    "integrand read through Euler's formulas"
  | none => ""

/-! ### The routes of `Uni.TE` -/

/-- The largest multiple of the typed side. -/
def a295MaxK : R295.TK → ℕ
  | .x | .cst _ => 0
  | .add a b | .mul a b => max (a295MaxK a) (a295MaxK b)
  | .neg a | .inv a | .root _ a | .exp a | .log a | .atan a => a295MaxK a
  | .sinK k | .cosK k => k

/-- **The search for a point** at which the decision on `tk.toTE` (the typed side `tk`
expanded by the addition formulas, in `S = sin b`, `C = cos b`) is proved to be the decision
for the function of the typed expression `a`: the model expression `Uni.R295.mT b tk.toTE` has
no logarithm of a constant, `Uni.R290.rd` passes between the input read through Euler's
formulas and the reading `tk.rdU b`, and the input and the model expression are good
(`Uni.HR.goodW`). -/
def a295PointT (a : UET) (b : UE) (tk : R295.TK) : Option ℚ :=
  if R290.noCLog (R295.mT b tk.toTE) && decide (a290Size (tk.rdU b) ≤ 4000) &&
      decide (a290Size (R295.mT b tk.toTE) ≤ 20000) then
    (a290Cands a (tk.rdU b)).find? fun t ↦
      R290.rd t a.toUE (tk.rdU b) && a296GW t a.toUE && a296GW t (R295.mT b tk.toTE)
  else none

/-- **What a value of `a295PointT` proves** (`Uni.R295.te_real`): for a decider `D` of
`Uni.TE` proved in every differential field with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`
(`Uni.R295.TEOKb b D`, `b` without node) that answers `ans` on `tk.toTE`, `ans = true` iff the
germ at `t` of the function typed has an elementary integral over the differential field
generated over `ℂ` by the germs of `x` and of the nodes of the input read through Euler's
formulas; and the function typed (`UET.fv a`) is the function of `tk.rdU b` on a
neighbourhood of `t`. -/
theorem a295PointT_spec {D : TE → Option Bool} {b : UE} (hD : R295.TEOKb b D)
    (hb : b.nodes = []) {a : UET} {tk : R295.TK} {ans : Bool} {t : ℚ}
    (h : D tk.toTE = some ans) (hp : a295PointT a b tk = some t) :
    (ans = true ↔ HasElementaryIntegral (gR (t : ℂ) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (t : ℂ)] fv ov0 (tk.rdU b) := by
  unfold a295PointT at hp
  split_ifs at hp with hc
  simp only [Bool.and_eq_true] at hc
  have h' := List.find?_some hp
  simp only [Bool.and_eq_true] at h'
  exact R295.te_real hD hb h h'.1.1 (a296GW_spec h'.1.2) (a296GW_spec h'.2) hc.1.1

/-- **The end of a tag of a route of `Uni.TE` whose reading is proved** (`a295PointT` gave the
point `t`); `bs`: the argument `b`; `thm`: a term of type `Uni.R295.TEOKb b D` for the decider
`D` of the tag. -/
def a295TagT (t : ℚ) (bs thm : String) : String :=
  "; for the functions near z0 = " ++ a290Q t ++ ": the read expression is, on a " ++
    "neighbourhood of z0, the function of the integrand printed above, with the complex exp, " ++
    "sin, cos and the principal branches of log, atan and the roots (Uni.RM.UET.fv of its " ++
    "tree, constructor by constructor); here the read expression is the input with " ++
    "sin(k b) = (t^k - 1/t^k)/(2i), cos(k b) = (t^k + 1/t^k)/2, t = exp(i b), b = " ++ bs ++
    ", the multiples k chosen by the tool (Uni.R295.TK.rdU), and the check is structural " ++
    "(Uni.R290.rd, rd_spec: the same constructors, sin a and cos a of the input through " ++
    "exp(i a) by Uni.RM.UET.fv_toUE, exp(i k b) against a power of exp(i b) by a polynomial " ++
    "identity of the arguments); the expression decided, in S = sin b, C = cos b, is the " ++
    "expansion of that one by the addition formulas (Uni.R295.TK.toTE: the tool checks that " ++
    "equality of expressions), and the reading of the expansion has the same function at " ++
    "every point (Uni.R295.fv_toTE); in the field of the germs at z0 generated by x, " ++
    "exp(i b) and the nodes of the reading, with S, C the germs of sin b, cos b, the value " ++
    "of the expression decided is the value of its reading and the hypotheses of the " ++
    "theorem of the decider hold (" ++ thm ++ "; Uni.R295.te_val, te_realizes, te_gen); the " ++
    "input read through Euler's formulas and the expression of the model pass " ++
    "Uni.HR.goodW at z0 " ++
    "(rational enclosures; or Uni.C296.goodWC, discs where a value is not real: " ++
    "RTB.CLI.a296GW_spec) and have no logarithm of a constant, so that " ++
    "no transcendence statement is used: by Uni.R295.te_real (RTB.CLI.a295PointT_spec) the " ++
    "verdict is the truth about the germ at z0 of that function, over the differential " ++
    "field generated over C by the germs at z0 of x and of the nodes of that integrand read " ++
    "through Euler's formulas"

/-- The tag end for the typed expression `a`, the argument `b`, the typed side `tk` (none: no
tag) and the expression `te` the decider has answered on: empty unless `tk.toTE = te` and a
point is found. -/
def a295ReadT (a : UET) (b : UE) (bs : String) (tk : Option R295.TK) (te : TE)
    (thm : String) : String :=
  match tk with
  | none => ""
  | some tk =>
    if a295MaxK tk ≤ 8 ∧ tk.toTE = te then
      match a295PointT a b tk with
      | some t => a295TagT t bs thm
      | none => ""
    else ""

/-! ### The deciders of the routes, in the shape of the model -/

namespace A295

open Uni.R295

lemma TOK1.orElse {D₁ D₂ : UE → UT → Option Bool} (h₁ : TOK1 D₁) (h₂ : TOK1 D₂) :
    TOK1 (fun b e ↦ (D₁ b e).orElse fun _ ↦ D₂ b e) := by
  intro b e ans h
  change (D₁ b e).orElse (fun _ ↦ D₂ b e) = some ans at h
  rcases h1 : D₁ b e with _ | d
  · rw [h1] at h
    exact h₂ b e ans h
  · rw [h1] at h
    exact h₁ b e ans (h1.trans h)

theorem tDecide : TOK1 Uni.tDecide :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecide_spec b e ans h

theorem tDecideO : TOK1 Uni.tDecideO :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideO_spec b e ans h

theorem tDecideEP : TOK1 Uni.tDecideEP :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideEP_spec b e ans h

theorem tDecideKL : TOK1 Uni.tDecideKL :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideKL_spec b e ans h

theorem tDecideKK : TOK1 Uni.tDecideKK :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideKK_spec b e ans h

theorem tDecideAE : TOK1 Uni.tDecideAE :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideAE_spec b e ans h

theorem tDecideLD : TOK1 Uni.tDecideLD :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideLD_spec b e ans h

theorem tDecideEX : TOK1 Uni.tDecideEX :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideEX_spec b e ans h

theorem tDecideEPLog1 : TOK1 Uni.tDecideEPLog1 :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideEPLog1_spec b e ans h

theorem tDecideEALog1 : TOK1 Uni.tDecideEALog1 :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideEALog1_spec b e ans h

theorem tDecideRt (k : ℕ) : TOK1 (Uni.tDecideRt k) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideRt_spec k b e ans h

theorem tDecideRtN (k : ℕ) : TOK1 (Uni.tDecideRtN k) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideRtN_spec k b e ans h

theorem tDecideRtL (k : ℕ) (r : UE) : TOK1 (Uni.tDecideRtL k r) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideRtL_spec k r b e ans h

theorem tDecideRtLN (k : ℕ) (r : UE) : TOK1 (Uni.tDecideRtLN k r) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideRtLN_spec k r b e ans h

theorem tDecideRtEPLog (k : ℕ) (r : UE) : TOK1 (Uni.tDecideRtEPLog k r) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideRtEPLog_spec k r b e ans h

theorem tDecideRtEALog (k : ℕ) (r : UE) : TOK1 (Uni.tDecideRtEALog k r) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideRtEALog_spec k r b e ans h

theorem resTrig (k : ℕ) (r : UE) : TOK1 (Uni.resTrig k r) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.resTrig_spec k r b e ans h

theorem runTrig (c : UCert0) : TOK1 (Uni.runTrig c) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.runTrig_spec c b e ans h

theorem trigConDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TOK1 (Uni.trigConDecide search cert) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.trigConDecide_spec search cert b e ans h

theorem trigCEc (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TOK1 (Uni.trigCEc search cert) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd _ hG ↦
    Uni.trigCEc_spec search cert b e ans h hC x ρ S C hx hR hS hCd hG

theorem tDecideLXt : TOK1 (Uni.tDecideLX Uni.tDecide) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideLXt_spec b e ans h

/-- `Uni.runTrigG D` for a decider `D` proved `UOK`. -/
theorem runTrigG {D : UE → Option Bool} (hD : UOK D) : TOK1 (Uni.runTrigG D) :=
  fun b e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.runTrigG_spec D hD b e ans h

/-- The chain of the route `trig` of the tool: `tDecide` (or `tDecideO`), then `tDecideEP`,
`tDecideKL`, `tDecideKK`. -/
theorem trigChain (o : Bool) :
    TOK1 (fun b e ↦ ((((if o then Uni.tDecideO b e else Uni.tDecide b e).orElse fun _ ↦
      Uni.tDecideEP b e).orElse fun _ ↦ Uni.tDecideKL b e).orElse fun _ ↦ Uni.tDecideKK b e)) := by
  have h0 : TOK1 (fun b e ↦ if o then Uni.tDecideO b e else Uni.tDecide b e) := by
    cases o
    · exact tDecide
    · exact tDecideO
  exact TOK1.orElse (TOK1.orElse (TOK1.orElse h0 tDecideEP) tDecideKL) tDecideKK

theorem tDecideKKN : TOK Uni.tDecideKKN :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecideKKN_spec bs e ans h

theorem tDecidePKKN : TOK Uni.tDecidePKKN :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.tDecidePKKN_spec bs e ans h

theorem tDecideMulti (pre : UE) (fast : Bool) (N : ℕ) :
    TOK (fun bs e ↦ Uni.TM240.tDecideMulti bs pre fast N e) :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ ↦ Uni.TM240.tDecideMulti_spec bs pre fast N e ans h

/-! #### The deciders of `Uni.TE` -/

lemma teOrElse {b : UE} {D₁ D₂ : TE → Option Bool} (h₁ : TEOKb b D₁) (h₂ : TEOKb b D₂) :
    TEOKb b (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  intro e ans h
  change (D₁ e).orElse (fun _ ↦ D₂ e) = some ans at h
  rcases h1 : D₁ e with _ | d
  · rw [h1] at h
    exact h₂ e ans h
  · rw [h1] at h
    exact h₁ e ans (h1.trans h)

theorem hDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TEOKb .x (Uni.hDecideX search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x S C ρ hx hS hCd hSC hR hG ↦
    Uni.hDecideX_spec search cert e ans h hC hconst x S C ρ hx
      (by simpa [UE.val, hx] using hS) (by simpa [UE.val, hx] using hCd) hSC hR hG

theorem hDecide0 : TEOKb .x Uni.hDecide0 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x S C ρ hx hS hCd hSC hR hG ↦
    Uni.hDecide0_spec e ans h hC hconst x S C ρ hx
      (by simpa [UE.val, hx] using hS) (by simpa [UE.val, hx] using hCd) hSC hR hG

theorem vDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TEOKb .x (Uni.vDecideX search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x S C ρ hx hS hCd hSC hR hG ↦
    Uni.vDecideX_spec search cert e ans h hC hconst x S C ρ hx
      (by simpa [UE.val, hx] using hS) (by simpa [UE.val, hx] using hCd) hSC hR hG

theorem tDecTanX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TEOKb .x (Uni.tDecTanX search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x S C ρ hx hS hCd hSC hR hG ↦
    Uni.tDecTanX_spec search cert e ans h hC hconst x S C ρ hx
      (by simpa [UE.val, hx] using hS) (by simpa [UE.val, hx] using hCd) hSC hR hG

theorem sqDecideX (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    TEOKb (.mul .x .x) (Uni.sqDecideX search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x S C ρ hx hS hCd hSC hR hG ↦
    Uni.sqDecideX_spec search cert e ans h hC hconst x S C ρ hx
      (by rw [hS]; simp only [UE.val, Derivation.leibniz, hx, smul_eq_mul]; ring)
      (by rw [hCd]; simp only [UE.val, Derivation.leibniz, hx, smul_eq_mul]; ring) hSC hR hG

theorem sqDecide0 : TEOKb (.mul .x .x) Uni.sqDecide0 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x S C ρ hx hS hCd hSC hR hG ↦
    Uni.sqDecide0_spec e ans h hC hconst x S C ρ hx
      (by rw [hS]; simp only [UE.val, Derivation.leibniz, hx, smul_eq_mul]; ring)
      (by rw [hCd]; simp only [UE.val, Derivation.leibniz, hx, smul_eq_mul]; ring) hSC hR hG

end A295

end RTB.CLI
