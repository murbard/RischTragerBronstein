import RischTragerBronstein.CLI.Curve292
import RischTragerBronstein.Mixed.ExactSplit183
import RischTragerBronstein.Mixed.MonoFresh
import RischTragerBronstein.Mixed.ProdFresh
import RischTragerBronstein.Mixed.UnifiedConst
import RischTragerBronstein.Mixed.UnifiedKumExact
import RischTragerBronstein.Mixed.PoleGate217
import RischTragerBronstein.Mixed.UnifiedExpPoly
import RischTragerBronstein.Mixed.UnifiedLogDeriv
import RischTragerBronstein.Mixed.UnifiedHexp
import RischTragerBronstein.Mixed.UnifiedCheb
import RischTragerBronstein.Mixed.UnifiedMobRad
import RischTragerBronstein.Mixed.UnifiedConicPt
import RischTragerBronstein.Mixed.UnifiedConic
import RischTragerBronstein.Mixed.UnifiedKK
import RischTragerBronstein.Mixed.UnifiedSupG
import RischTragerBronstein.Mixed.EigUni
import RischTragerBronstein.Mixed.KMix221
import RischTragerBronstein.Mixed.ProjTrace295

/-!
# (a298) Deciders carried with their proofs, and the verified functions of the readings run on them

Several routes of `CLI/Parse.lean` hand an expression computed from the input to the whole
reference chain (`dec`), print the answer of the chain, and justify the step back to the input
by a theorem of the form `UOK D → UOK (F D)` — for *a* decider `D` proved correct — without
checking that the route of the chain that answered is such a `D`, and without running `F D`:

* the sums decided part by part (`termwiseRef`, `a179SplitText`, `a183SplitText`,
  `a222SplitText`): `Uni.ES.exactSplit_ok`;
* the product of the radicals read as one fresh radical (`a167MonoText`: `Uni.MF.mfRun_spec`;
  `a165FreshText`: `Uni.pfRun_spec`);
* the curve readings (`radCurveParts`, `swapCurveParts`: `Uni.radDecideD_spec`,
  `Uni.swapDecideD_spec`), which a292 proved for five deciders.

Here a decider travels with its proof (`A298D`: the function, its name for the tag, a proof of
`Uni.UOK`), so that the combinators `F` act on proved deciders and return proved deciders
(`A298D.split`, `A298D.chain`, `A298D.mf`, `A298D.pf`, `A298D.orElse`, `A298D.memo`). The
routes then evaluate the resulting decider on the expression of the input as parsed and print
the new line only when its value is the verdict printed. Which decider the chain used is read
from its tag (a proposal: a wrong guess gives another value or none, and then nothing is
claimed). Nothing here decides: only the wording depends on it.

`a298Rad`, `a298Swap`: a292's `a292Rad`, `a292Swap` for any `A298D`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Differential IntermediateField

namespace RTB.CLI

open Uni Curves Curves.LT Curves.MT Curves.MT.Front Sup GenAnti Biquad

/-- **A decider with its name and its proof**: `ok` is a proof that `run` is correct in every
realization of the expression (`Uni.UOK`). -/
structure A298D where
  /-- the decider -/
  run : UE → Option Bool
  /-- its name and its theorem, for the tag -/
  name : String
  /-- it is correct -/
  ok : UOK run

/-- The unfolded statement of a `…_spec` as `UOK` (the three shapes in use). -/
local macro "uok298% " t:term : term =>
  `(fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦ by
      first
        | exact $t e ans h hC hconst x ρ hx hR hG
        | exact $t e ans h hC x ρ hx hR hG
        | exact $t e ans h x ρ hx hR)

/-- `UOK` as `UCorrect` (the same statement). -/
theorem A298D.correct (d : A298D) : UCorrect.{0} d.run :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦ d.ok e ans h Kc E hC hc x ρ hx hR hG

/-! ### The deciders of the reference chain -/

/-- `Uni.uDecideS` with a search argument. -/
def A298D.us (s : (α : Type) → (UCert → Option α) → Option α) : A298D :=
  ⟨uDecideS s, "(Uni.uDecideS search) (uDecideS_spec: for every search argument)",
    uok298% (uDecideS_spec s)⟩

/-- `Uni.uDecideORX`. -/
def A298D.orx : A298D := ⟨uDecideORX, "Uni.uDecideORX (uDecideORX_ok)", uDecideORX_ok⟩

/-- `Uni.uDecideEigSum`. -/
def A298D.eigSum : A298D :=
  ⟨uDecideEigSum, "Uni.uDecideEigSum (uDecideEigSum_ok)", uDecideEigSum_ok⟩

/-- The gate of the route of `refTextE` that prints "the value of uDecide0": when `uAuto0`
gives a certificate of `uAuto` or none, only the reduction of a constant factor is run. -/
def a298D0Gate (ue : UE) : Bool :=
  match uAuto0 ue with
  | some (.base _) => true
  | none => true
  | some _ => false

/-- The function of that route. -/
def a298D0 (ue : UE) : Option Bool :=
  if a298D0Gate ue then (autoConstMul ue).bind fun (c : UCert0) ↦ uRun0 c ue
  else uDecide0 ue

theorem a298D0_ok : UOK a298D0 :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦ by
    unfold a298D0 at h
    split_ifs at h
    · obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
      exact uRun0_spec c e ans hc hC hconst x ρ hx hR hG
    · exact uDecide0_spec e ans h hC hconst x ρ hx hR hG

/-- The route "uDecide0" of `refTextE`. -/
def A298D.d0 : A298D :=
  ⟨a298D0, "RTB.CLI.a298D0 (a298D0_ok: Uni.uDecide0, or Uni.uRun0 on the certificate of " ++
    "Uni.autoConstMul; uDecide0_spec, uRun0_spec)", a298D0_ok⟩

/-- `Uni.uDecideKA`. -/
def A298D.ka : A298D := ⟨uDecideKA, "Uni.uDecideKA (uDecideKA_spec)", uok298% uDecideKA_spec⟩

/-- `Uni.uDecideHLF`. -/
def A298D.hlf : A298D := ⟨uDecideHLF, "Uni.uDecideHLF (uDecideHLF_spec)", uok298% uDecideHLF_spec⟩

/-- `Uni.uDecideNegF`. -/
def A298D.negF : A298D :=
  ⟨uDecideNegF, "Uni.uDecideNegF (uDecideNegF_spec)", uok298% uDecideNegF_spec⟩

/-- `Uni.epDecide`. -/
def A298D.ep : A298D := ⟨Uni.epDecide, "Uni.epDecide (epDecide_spec)", uok298% Uni.epDecide_spec⟩

/-- `Uni.ldDecide`. -/
def A298D.ld : A298D := ⟨Uni.ldDecide, "Uni.ldDecide (ldDecide_spec)", uok298% Uni.ldDecide_spec⟩

/-- `Uni.hexpDecide`. -/
def A298D.hexp : A298D :=
  ⟨hexpDecide, "Uni.hexpDecide (hexpDecide_spec)", uok298% hexpDecide_spec⟩

/-- `Uni.kkDecide`. -/
def A298D.kk : A298D := ⟨kkDecide, "Uni.kkDecide (kkDecide_spec)", uok298% kkDecide_spec⟩

/-- `Uni.conDecide`. -/
def A298D.con : A298D := ⟨conDecide, "Uni.conDecide (conDecide_spec)", uok298% conDecide_spec⟩

/-- `Uni.uDecideSG`. -/
def A298D.sg : A298D := ⟨uDecideSG, "Uni.uDecideSG (uDecideSG_spec)", uok298% uDecideSG_spec⟩

/-- `Uni.uDecideCG`. -/
def A298D.cg : A298D := ⟨uDecideCG, "Uni.uDecideCG (uDecideCG_spec)", uok298% uDecideCG_spec⟩

/-- `Uni.chebDecide` with its search and certificate arguments. -/
def A298D.cheb (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨chebDecide s c, "(Uni.chebDecide search cert) (chebDecide_spec: for every search and " ++
    "certificate argument)", uok298% (chebDecide_spec s c)⟩

/-- `Uni.uDecideMob` with its search and certificate arguments. -/
def A298D.mob (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨uDecideMob s c, "(Uni.uDecideMob search cert) (uDecideMob_spec: for every search and " ++
    "certificate argument)", uok298% (uDecideMob_spec s c)⟩

/-- `Uni.conPDecide` with its search and certificate arguments. -/
def A298D.conP (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨conPDecide s c, "(Uni.conPDecide search cert) (conPDecide_spec: for every search and " ++
    "certificate argument)", uok298% (conPDecide_spec s c)⟩

/-- `Uni.uRun .line` (the tower of exponentials and logarithms read from the expression). -/
def A298D.line : A298D :=
  ⟨uRun .line, "(Uni.uRun .line) (uRun_spec)", uok298% (uRun_spec .line)⟩

/-- `Uni.uDecideEigM` (the eigenfunction decision, after the product of the radicals is read
as one fresh radical inside the function). -/
def A298D.eigM : A298D := ⟨uDecideEigM, "Uni.uDecideEigM (uDecideEigM_ok)", uDecideEigM_ok⟩

/-- a212's splitting `Uni.KR212.uDecideKMix` with a221's inner decider `Uni.KR221.krInner2`. -/
def A298D.kmix (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨KR212.uDecideKMix (KR221.krInner2 s c) 6,
    "(Uni.KR212.uDecideKMix (Uni.KR221.krInner2 search cert) 6) (Uni.KR212.uDecideKMix_ok, " ++
      "Uni.KR221.krInner2_ok)", KR212.uDecideKMix_ok (KR221.krInner2_ok s c) 6⟩

/-- a295's `Uni.KR221.projTraceD` with a221's inner decider. -/
def A298D.ptrace (s : UE → (α : Type) → (UCert → Option α) → Option α)
    (c : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : A298D :=
  ⟨KR221.projTraceD (KR221.krInner2 s c) 1,
    "(Uni.KR221.projTraceD (Uni.KR221.krInner2 search cert) 1) (Uni.KR221.projTraceD_ok, " ++
      "Uni.KR221.krInner2_ok)", KR221.projTraceD_ok (KR221.krInner2_ok s c) 1⟩

/-! ### Combinators -/

/-- The first answer of two deciders. -/
def A298D.orElse (d₁ d₂ : A298D) : A298D :=
  ⟨fun e ↦ (d₁.run e).orElse fun _ ↦ d₂.run e,
    "the first answer of " ++ d₁.name ++ " and " ++ d₂.name,
    fun e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦ by
      have h' : ((d₁.run e).orElse fun _ ↦ d₂.run e) = some ans := h
      rcases hh : d₁.run e with _ | b
      · rw [hh] at h'
        exact d₂.ok e ans h' K' F' hC hconst x ρ hx hR hG
      · rw [hh] at h'
        have hb : some b = some ans := h'
        exact d₁.ok e ans (hh.trans hb) K' F' hC hconst x ρ hx hR hG⟩

/-- **A sum with an elementary part** (`Uni.ES.exactSplit`): the summands distributed by the
mask `m`; the first part decided "elementary" by `d₁`, the second part decided by `d`. -/
def A298D.split (d₁ : A298D) (m : List Bool) (d : A298D) : A298D :=
  ⟨ES.exactSplit d₁.run d.run m,
    "Uni.ES.exactSplit [" ++ d₁.name ++ "] [" ++ d.name ++ "] mask " ++
      String.join (m.map fun (b : Bool) ↦ if b then "1" else "0"),
    ES.exactSplit_ok d₁.ok d.ok m⟩

/-- **A sum of several parts**: the parts but the last split off one after the other, each
decided "elementary" by its decider, the rest decided by `d`. -/
def A298D.chain : List (A298D × List Bool) → A298D → A298D
  | [], d => d
  | (d₁, m) :: r, d => d₁.split m (A298D.chain r d)

/-- **The product of the radicals read as one fresh radical** (`Uni.MF.mfRun`). -/
def A298D.mf (d : A298D) : A298D :=
  ⟨MF.mfRun d.run, "Uni.MF.mfRun [" ++ d.name ++ "] (Uni.MF.mfRun_spec)",
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      MF.mfRun_spec d.run d.ok e ans h hC hconst x ρ hx hR hG⟩

/-- **A product of two square roots read as one fresh square root** (`Uni.pfRun`). -/
def A298D.pf (a b : UE) (d : A298D) : A298D :=
  ⟨pfRun d.run a b, "Uni.pfRun [" ++ d.name ++ "] (Uni.pfRun_spec)",
    fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
      pfRun_spec d.run d.ok a b e ans h hC hconst x ρ hx hR hG⟩

/-- **The value on one expression computed once**: the decider `d` with its value on `ue`
kept in a thunk, which the reference chain evaluates in place of `d.run ue` and the proved
reading reads again (the second evaluation of a292's curve readings removed). The same
function as `d.run`. -/
def A298D.memo (d : A298D) (ue : UE) : Thunk (Option Bool) × A298D :=
  let t : Thunk (Option Bool) := Thunk.mk fun _ ↦ d.run ue
  (t, ⟨fun e ↦ if e = ue then t.get else d.run e, d.name,
    fun e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦ by
      have h' : (if e = ue then t.get else d.run e) = some ans := h
      split_ifs at h' with he
      · subst he
        exact d.ok e ans h' K' F' hC hconst x ρ hx hR hG
      · exact d.ok e ans h' K' F' hC hconst x ρ hx hR hG⟩)

/-- The thunk of `A298D.memo` holds the value of the decider. -/
theorem A298D.memo_get (d : A298D) (ue : UE) : (d.memo ue).1.get = d.run ue := rfl

/-- The decider of `A298D.memo` is the decider. -/
theorem A298D.memo_run (d : A298D) (ue : UE) : (d.memo ue).2.run = d.run := by
  funext e
  change (if e = ue then (Thunk.mk fun _ ↦ d.run ue).get else d.run e) = d.run e
  split_ifs with he
  · subst he
    rfl
  · rfl

/-! ### Which decider a tag names -/

/-- The deciders whose arguments depend on the mode (search and certificate arguments). -/
structure A298Fl where
  /-- `Uni.chebDecide` -/
  cheb : A298D
  /-- `Uni.uDecideMob` -/
  mob : A298D
  /-- `Uni.conPDecide` -/
  conP : A298D
  /-- `Uni.KR212.uDecideKMix (Uni.KR221.krInner2 …) 6` -/
  kmix : A298D
  /-- `Uni.KR221.projTraceD (Uni.KR221.krInner2 …) 1` -/
  ptrace : A298D

/-- The words by which a tag of the reference chain (`refTextE`, `lineTotal`, `a181EigText`,
`a221Body`) names a decider of this file. -/
def a298Table (usT usN orx : A298D) (fl : A298Fl) : List (String × A298D) :=
  [("the value of uDecideORX on the parsed expression", orx),
    ("the value of Uni.uDecideEigSum on the parsed expression", .eigSum),
    ("the value of uDecideS on the parsed expression, the tool's", usT),
    ("the value of uDecideS on the parsed expression without", usN),
    ("the value of uDecide0 on the parsed expression", .d0),
    ("the value of uDecideKA on the parsed expression", .ka),
    ("the value of uDecideHLF / uDecideNegF on the parsed expression", A298D.hlf.orElse .negF),
    ("the value of epDecide on the parsed expression", .ep),
    ("the value of ldDecide on the parsed expression", .ld),
    ("the value of hexpDecide on the parsed expression", .hexp),
    ("the value of kkDecide on the parsed expression", .kk),
    ("the value of conDecide on the parsed expression", .con),
    ("the value of uDecideSG / uDecideCG on the parsed expression", A298D.sg.orElse .cg),
    ("the same decision is the value of uRun on the integrand printed above", .line),
    ("the value of uDecideEigM on the parsed expression", .eigM),
    ("the value of chebDecide on the parsed expression", fl.cheb),
    ("the value of uDecideMob on the parsed expression", fl.mob),
    ("the value of conPDecide on the parsed expression", fl.conP),
    ("the value of Uni.KR212.uDecideKMix (Uni.KR221.krInner2) 6 on the parsed expression",
      fl.kmix),
    ("the value of Uni.KR221.projTraceD (Uni.KR221.krInner2) 1 on the parsed expression",
      fl.ptrace)]

/-- Does `needle` occur in `hay`? -/
def a298Has (hay needle : String) : Bool := (hay.splitOn needle).length != 1

/-- **The decider that the tags of the answer `r` name** (a proposal: the routes evaluate it
again and compare its value with the verdict printed): the first line in brackets that
contains the words of an entry of the table `tb` (`a298Table`, and the entries that the caller
adds). -/
def a298Which (tb : List (String × A298D)) (r : List String) : Option A298D :=
  r.findSome? fun (l : String) ↦
    if l.startsWith "[" then
      (tb.find? fun (nd : String × A298D) ↦ a298Has l nd.1).map (·.2)
    else none

/-! ### The statements the tags cite -/

/-- **What the value of a decider of `A298D` proves**: in every differential field `F'` of
characteristic zero generated over its constants `K'` by `x` (`x′ = 1`) and values `ρ`
realizing the nodes of the expression, `ans = true` iff its value has an elementary
integral. -/
theorem a298_spec (d : A298D) (e : UE) (ans : Bool) (h : d.run e = some ans)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K'] [Differential F']
    [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  d.ok e ans h K' F' hC hconst x ρ hx hR hG

/-- `Uni.radDecideD` of a decider of `A298D`, the curve checked against the typed equation. -/
def a298Rad (d : A298D) (Fq : BPoly ℚ) (n : ℕ) (a : UE) (b : Option UE) (e Lh Rh : EE) (c : ℚ) :
    Option Bool :=
  if CT292.curveChk Lh Rh Fq c then radDecideD d.run Fq n a b e else none

/-- **A value of `a298Rad` is the decision for the typed input** (a292's `a292Rad_spec` for
any decider carried with its proof): in every differential field generated over its constants
by `x` (`x′ = 1`) and a `y` at which the two typed sides of the equation have the same value,
for the typed integrand `e`. -/
theorem a298Rad_spec (d : A298D) (Fq : BPoly ℚ) (n : ℕ) (a : UE) (b : Option UE) (e Lh Rh : EE)
    (c : ℚ) (ans : Bool) (h : a298Rad d Fq n a b e Lh Rh c = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : evRaw x y Lh = evRaw x y Rh)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold a298Rad at h
  split_ifs at h with hc
  exact CT292.radDecide_typed d.run d.correct Fq n a b e ans h Lh Rh c hc hC hconst x y hx hy
    hgen

/-- `Uni.swapDecideD` of a decider of `A298D`, the curve checked against the typed equation. -/
def a298Swap (d : A298D) (Fq : BPoly ℚ) (m : ℕ) (c : ℚ) (a : UE) (b : Option UE) (a' : UE)
    (b' : Option UE) (e Lh Rh : EE) (c' : ℚ) : Option Bool :=
  if CT292.curveChk Lh Rh Fq c' then swapDecideD d.run Fq m c a b a' b' e else none

/-- **A value of `a298Swap` is the decision for the typed input.** -/
theorem a298Swap_spec (d : A298D) (Fq : BPoly ℚ) (m : ℕ) (c : ℚ) (a : UE) (b : Option UE)
    (a' : UE) (b' : Option UE) (e Lh Rh : EE) (c' : ℚ) (ans : Bool)
    (h : a298Swap d Fq m c a b a' b' e Lh Rh c' = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1) (hy : evRaw x y Lh = evRaw x y Rh)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) :
    ans = true ↔ HasElementaryIntegral (evRaw x y e) := by
  unfold a298Swap at h
  split_ifs at h with hc
  exact CT292.swapDecide_typed d.run d.correct Fq m c a b a' b' e ans h Lh Rh c' hc hC hconst x y
    hx hy hgen

/-! ### The lines -/

/-- The line that discharges a reading: the verified decider `nm`, evaluated on the
expression of the input as parsed, gave the verdict printed. -/
def a298Proved (nm : String) : String :=
  "[reading proved: the verdict is the value of the decider " ++ nm ++ " on the expression " ++
    "of the input as parsed (PE.toUE, constructor by constructor), computed again here and " ++
    "equal to the verdict printed; the decider is correct in every realization of that " ++
    "expression (RTB.CLI.a298_spec: the proof of Uni.UOK carried by RTB.CLI.A298D, each " ++
    "combinator by the theorem named beside it): it is the decision for the input in every " ++
    "differential field generated over its constants by x and values realizing its nodes]"

/-- The tag of a sum decided by `A298D.chain`. -/
def a298SumTag (nm : String) : String :=
  "[certified decision: the value of the decider " ++ nm ++ " on the parsed expression, " ++
    "computed again here and equal to the verdict printed (RTB.CLI.a298_spec: the proof of " ++
    "Uni.UOK carried by RTB.CLI.A298D; the summands are distributed by the masks, every part " ++
    "split off is decided elementary by its decider and the last part is decided by its " ++
    "decider, each on its own summands, the other nodes put back one at a time by Uni.zOK, " ++
    "Uni.ES.part_spec): the decision for the input in every differential field generated " ++
    "over its constants by x and values realizing its nodes; the verdicts printed for the " ++
    "parts above are those of the chain, shown for information]"

/-- The line that discharges the reading of a curve (a292's wording, for a decider of
`A298D`). -/
def a298CurveProved (fn thm nm : String) : String :=
  "[reading proved: the verdict is the value of " ++ fn ++ " of the decider " ++ nm ++
    " on the curve and the integrand of the input as parsed, computed again here and equal " ++
    "to the verdict printed (" ++ thm ++ "; the typed equation checked against the curve by " ++
    "an exact zero test, Uni.CT292.curveChk; the decider correct in every realization, the " ++
    "proof of Uni.UOK carried by RTB.CLI.A298D): it is the decision for the typed integrand " ++
    "in every differential field generated over its constants by x and y, for every y at " ++
    "which the two sides of the typed equation have the same value]"

end RTB.CLI
