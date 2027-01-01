import RischTragerBronstein.Mixed.CurveTyped292
import RischTragerBronstein.Mixed.OneRadX
import RischTragerBronstein.Mixed.EigSumUni189

/-!
# (a292) The curve readings with a named decider and the equation as typed

The routes `radCurveParts`, `swapCurveParts` (`CLI/Parse.lean`) and `a202LogSwapText`,
`a202RadEigText` (`CLI/Where202.lean`) read a `where` curve as an expression and hand it to the
reference chain; the note of the reading said that the decision holds on the curve *when the
decider that answered is correct in every realization*. Here the deciders that the chain names
in its tag are listed with their proofs (`A292D`, `A292D.ok`), and `a292Rad`, `a292Swap`,
`a292Ls` are the verified functions `Uni.radDecideD`, `Uni.swapDecideD`, `Uni.LS202.lsDecideD` of
such a decider, guarded by the check of the typed equation (`Uni.CT292.curveChk`, `lsChk`). The
routes run them again after the chain has answered and print `[reading proved: …]` only when
the value is the verdict printed. Nothing here decides: only the wording depends on it.
-/

open Differential IntermediateField

namespace RTB.CLI

open Uni Curves Curves.LT Curves.MT Curves.MT.Front Sup GenAnti Biquad

/-- The deciders of the reference chain that a curve reading may cite. -/
inductive A292D where
  | orx
  | eigSum
  | eigRed
  | eigMix (k : ℕ)
  | us (search : (α : Type) → (UCert → Option α) → Option α)

/-- The decider. -/
def A292D.run : A292D → UE → Option Bool
  | .orx => uDecideORX
  | .eigSum => uDecideEigSum
  | .eigRed => uDecideEigRed
  | .eigMix k => uDecideEigMix k
  | .us s => uDecideS s

/-- Its name and its theorem, for the tag. -/
def A292D.name : A292D → String
  | .orx => "Uni.uDecideORX (uDecideORX_ok)"
  | .eigSum => "Uni.uDecideEigSum (uDecideEigSum_ok)"
  | .eigRed => "Uni.uDecideEigRed (uDecideEigRed_correct)"
  | .eigMix k => s!"(Uni.uDecideEigMix {k}) (uDecideEigMix_correct)"
  | .us _ => "(Uni.uDecideS search) (uDecideS_correct: for every search argument)"

/-- **Each of them is correct in every realization of the expression.** -/
theorem A292D.ok : ∀ d : A292D, UCorrect.{0} d.run
  | .orx => fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideORX_ok e ans h Kc E hC hc x ρ hx hR hG
  | .eigSum => fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideEigSum_ok e ans h Kc E hC hc x ρ hx hR hG
  | .eigRed => uDecideEigRed_correct
  | .eigMix k => uDecideEigMix_correct k
  | .us s => uDecideS_correct s

/-- `Uni.radDecideD` of a listed decider, the curve checked against the typed equation. -/
def a292Rad (d : A292D) (Fq : BPoly ℚ) (n : ℕ) (a : UE) (b : Option UE) (e Lh Rh : EE) (c : ℚ) :
    Option Bool :=
  if CT292.curveChk Lh Rh Fq c then radDecideD d.run Fq n a b e else none

/-- **A value of `a292Rad` is the decision for the typed input**: in every differential field
generated over its constants by `x` (`x′ = 1`) and a `y` at which the two typed sides of the
equation have the same value, for the typed integrand `e`. -/
theorem a292Rad_spec (d : A292D) (Fq : BPoly ℚ) (n : ℕ) (a : UE) (b : Option UE) (e Lh Rh : EE)
    (c : ℚ) (ans : Bool) (h : a292Rad d Fq n a b e Lh Rh c = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : evRaw x y Lh = evRaw x y Rh)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold a292Rad at h
  split_ifs at h with hc
  exact CT292.radDecide_typed d.run d.ok Fq n a b e ans h Lh Rh c hc hC hconst x y hx hy hgen

/-- `Uni.swapDecideD` of a listed decider, the curve checked against the typed equation. -/
def a292Swap (d : A292D) (Fq : BPoly ℚ) (m : ℕ) (c : ℚ) (a : UE) (b : Option UE) (a' : UE)
    (b' : Option UE) (e Lh Rh : EE) (c' : ℚ) : Option Bool :=
  if CT292.curveChk Lh Rh Fq c' then swapDecideD d.run Fq m c a b a' b' e else none

/-- **A value of `a292Swap` is the decision for the typed input.** -/
theorem a292Swap_spec (d : A292D) (Fq : BPoly ℚ) (m : ℕ) (c : ℚ) (a : UE) (b : Option UE)
    (a' : UE) (b' : Option UE) (e Lh Rh : EE) (c' : ℚ) (ans : Bool)
    (h : a292Swap d Fq m c a b a' b' e Lh Rh c' = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : evRaw x y Lh = evRaw x y Rh)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold a292Swap at h
  split_ifs at h with hc
  exact CT292.swapDecide_typed d.run d.ok Fq m c a b a' b' e ans h Lh Rh c' hc hC hconst x y hx
    hy hgen

/-- `Uni.LS202.lsDecideD` of a listed decider, `Q` checked against the typed equation. -/
def a292Ls (d : A292D) (Q : CPoly ℚ) (e Lh Rh : EE) : Option Bool :=
  if CT292.lsChk Lh Rh Q then LS202.lsDecideD d.run Q e else none

/-- **A value of `a292Ls` is the decision for the typed input**: in every differential field
generated over its constants by `x` (`x′ = 1`), a logarithm `t` of `x` (`x t′ = 1`) and a `y` at
which the two typed sides have the same value (`log x` valued `t`), for the typed integrand. -/
theorem a292Ls_spec (d : A292D) (Q : CPoly ℚ) (e Lh Rh : EE) (ans : Bool)
    (h : a292Ls d Q e Lh Rh = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y t : E) (hx : x′ = 1) (ht : x * t′ = 1)
    (hy : LS202.evL x y t Lh = LS202.evL x y t Rh)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, t} : Set E)) :
    ans = true ↔ HasElementaryIntegral (LS202.evL x y t e) := by
  unfold a292Ls at h
  split_ifs at h with hc
  exact CT292.lsDecide_typed d.run d.ok Q e ans h Lh Rh hc hC hconst x y t hx ht hy hgen

/-- The verdict of the lines of an answer. -/
def a292Verdict (r : List String) : Option Bool :=
  (r.find? fun (l : String) ↦ l.startsWith "elementary" || l.startsWith "not elementary").map
    fun (l : String) ↦ l.startsWith "elementary"

/-- The constant `c` with `lhs − rhs = c · Fq` (a proposal: checked by `curveChk`). -/
def a292Lead (Lh Rh : EE) : Option ℚ := do
  let a ← CT292.toBP Lh
  let b ← CT292.toBP Rh
  let W := (addB a (smulB [-1] b)).map CPoly.trim
  match (W.reverse.dropWhile (·.isEmpty)).head? with
  | some [c] => some c
  | _ => none

/-- The line that discharges the reading of a curve, `fn` the verified function, `thm` its
theorem, `nm` the decider. -/
def a292Proved (fn thm nm fld : String) : String :=
  "[reading proved: the verdict is the value of " ++ fn ++ " of the decider " ++ nm ++
    " on the curve and the integrand of the input as parsed, computed again here and equal " ++
    "to the verdict printed (" ++ thm ++ "; the typed equation checked against the curve by " ++
    "an exact zero test, Uni.CT292.curveChk / lsChk; the decider correct in every " ++
    "realization, RTB.CLI.A292D.ok): it is the decision for the typed integrand in every " ++
    "differential field generated over its constants by " ++ fld ++ ", for every y at which " ++
    "the two sides of the typed equation have the same value]"

end RTB.CLI
