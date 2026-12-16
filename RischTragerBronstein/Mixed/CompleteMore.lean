import RischTragerBronstein.Mixed.Complete0K
import RischTragerBronstein.Mixed.NatCurve
import RischTragerBronstein.Mixed.UnifiedConic
import RischTragerBronstein.Mixed.UnifiedHexp
import RischTragerBronstein.Mixed.UnifiedTrigArg
import RischTragerBronstein.Mixed.UnifiedConstPrim
import RischTragerBronstein.Mixed.UnifiedExpPolyClass

/-!
# Totality theorems for remaining partial routes and `exp`/`log` towers on general plane curves

`README.md` §Where completeness stands catalogues routes whose soundness (`…_spec` / `UOK`) was
proved in the library without a corresponding decidable class and totality theorem (`…_total`),
together with the restriction of `algTotal` (`Mixed/CurveGeneral.lean`) to rational expressions
without `exp`/`log` nodes on a plane curve `F(x, y) = 0`.

This module proves decidable input classes (each a check on the expression and its structural
certificates, never a run of the integrator) and total-decision theorems for:

1. **`DecidesTotal cls D`**: general total-decider predicate pairing totality on `cls` with `UOK D`,
   closed under `.orElse` and extracting a total `Bool` decision `decideTotalOf` with
   `decideTotalOf_spec`.
2. **`conDecide_total`** (`conClass`, `conDecide_decidesTotal`): primitives (`asin`, `acos`,
   logarithms) over the conic `y² = 1 − x²` (`Mixed/UnifiedConic.lean`).
3. **`hexpDecide_total`** (`hexpClass`, `hexpDecide_decidesTotal`): hyperexponentials
   `exp(q t₁ + p(x))` over a primitive `t₁` (`Mixed/UnifiedHexp.lean`).
4. **`aeDecide_total`, `tDecideAE_total`** (`aeClass`, `tClassAE`, `aeDecide_decidesTotal`):
   exponentials `exp v` over `exp a₁` or a primitive in `ℚ(i)(x)` (`Mixed/UnifiedTrigArg.lean`).
5. **`pkDecide_total`, `tDecidePK_total`** (`pkClass`, `tClassPK`, `pkDecide_decidesTotal`):
   an algebraic constant `κ = ⁿ√c` (`kⁿ − c` irreducible) beside primitive / exp-prim towers
   (`Mixed/UnifiedConstPrim.lean`).
6. **`xpDecide_total`, `xpDecideC_total`, `tDecideXP_total`, `tDecideXPC_total`** (`xpClass`,
   `tClassXP`, `xpDecide_decidesTotal`, `xpDecideC_decidesTotal`): sums of exponentials of
   polynomials with distinct non-zero characters and multi-argument trigonometric integrands
   (`Mixed/UnifiedExpPolySum.lean`, `Mixed/UnifiedExpPolyClass.lean`).
7. **`algTowerTotal`, `algTowerTotal_spec`, `decideCurveTower_total`, `decideCurveTower_spec`**
   (`clsCurveTower`, strictly extending `clsCurve`): `algTotal` combined with `MTower` via
   `NatCurve.natTowerC`, deciding arbitrary certified `exp`/`log` towers over any geometrically
   irreducible `HasBase` algebraic curve `F(x, y) = 0`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Sup

/-! ### General `DecidesTotal` combinators -/

/-- **A certified total decider on `cls : UE → Bool`**: `D` always returns `some` on `cls`, and
every answer of `D` is sound and complete (`UOK D`). -/
def DecidesTotal (cls : UE → Bool) (D : UE → Option Bool) : Prop :=
  (∀ e, cls e = true → (D e).isSome = true) ∧ UOK D

/-- Extract the total `Bool` decision on `cls`. -/
def decideTotalOf {cls : UE → Bool} {D : UE → Option Bool} (h : DecidesTotal cls D)
    (e : UE) (he : cls e = true) : Bool :=
  (D e).get (h.1 e he)

theorem decideTotalOf_spec {cls : UE → Bool} {D : UE → Option Bool} (h : DecidesTotal cls D)
    (e : UE) (he : cls e = true)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    decideTotalOf h e he = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hs : D e = some (decideTotalOf h e he) := (Option.some_get _).symm
  exact h.2 e _ hs Kc E hC hconst x ρ hx hR hG

theorem DecidesTotal.orElse {cls₁ cls₂ : UE → Bool} {D₁ D₂ : UE → Option Bool}
    (h₁ : DecidesTotal cls₁ D₁) (h₂ : DecidesTotal cls₂ D₂) :
    DecidesTotal (fun e ↦ cls₁ e || cls₂ e) (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  refine ⟨fun e h ↦ ?_, fun e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦ ?_⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact isSome_orElse_left (h₁.1 e h)
    · exact isSome_orElse_right (h₂.1 e h)
  · rcases orElse_eq_some h with h | h
    · exact h₁.2 e ans h K' F' hC hc x ρ hx hR hG
    · exact h₂.2 e ans h K' F' hC hc x ρ hx hR hG

/-! ### 1. `conDecide` (`asin`, `acos`, primitives over `y² = 1 − x²`) -/

/-- The checks of `runCon`, without running `Tower.decidePrim`. -/
def runConOK (rad : UE) (isA : Bool) (w : UE) (En Ed : CPoly ℚ) (e : UE) : Bool :=
  (nodesIn e [.root 2 rad, primNode isA w] &&
    decide ((polyOf rad).map trim = some [1, 0, -1])) &&
  match conSub (.root 2 rad) w, toMEcon (.root 2 rad) (primNode isA w) e with
  | some wu, some _ =>
    primChk isA wu En Ed &&
      CPoly.rationalCheck En Ed (CPoly.integrateRational En Ed) &&
      !isZero (CPoly.integrateRational En Ed).r
  | _, _ => false

theorem runCon_isSome (rad : UE) (isA : Bool) (w : UE) (En Ed : CPoly ℚ) (e : UE)
    (h : runConOK rad isA w En Ed e = true) : (runCon rad isA w En Ed e).isSome = true := by
  unfold runConOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold runCon
  rw [if_pos h1]
  rcases hwu : conSub (.root 2 rad) w with _ | wu
  · rw [hwu] at h2; cases h2
  rcases ht : toMEcon (.root 2 rad) (primNode isA w) e with _ | t
  · rw [hwu, ht] at h2; cases h2
  rw [hwu, ht] at h2
  dsimp only at h2
  rw [Option.bind_some, Option.bind_some, if_pos h2]
  rfl

/-- **The class of `conDecide`**. -/
def conClass (e : UE) : Bool :=
  match e.nodes.eraseDups with
  | [.root 2 rad, .atan w] =>
    match conSub (.root 2 rad) w with
    | some wu =>
      match primEtaR true wu with
      | some η => runConOK rad true w η.1 η.2 e
      | none => false
    | none => false
  | [.root 2 rad, .log w] =>
    match conSub (.root 2 rad) w with
    | some wu =>
      match primEtaR false wu with
      | some η => runConOK rad false w η.1 η.2 e
      | none => false
    | none => false
  | _ => false

/-- **`conDecide` is total on its class.** -/
theorem conDecide_total (e : UE) (h : conClass e = true) : (conDecide e).isSome = true := by
  unfold conClass at h
  unfold conDecide
  split at h
  · next rad w hns =>
    rcases hwu : conSub (.root 2 rad) w with _ | wu
    · rw [hwu] at h; cases h
    rw [hwu] at h
    dsimp only at h
    rcases hη : primEtaR true wu with _ | η
    · rw [hη] at h; cases h
    rw [hη] at h
    dsimp only at h
    simp only [hns, hwu, hη, Option.bind_some]
    exact runCon_isSome rad true w η.1 η.2 e h
  · next rad w hns =>
    rcases hwu : conSub (.root 2 rad) w with _ | wu
    · rw [hwu] at h; cases h
    rw [hwu] at h
    dsimp only at h
    rcases hη : primEtaR false wu with _ | η
    · rw [hη] at h; cases h
    rw [hη] at h
    dsimp only at h
    simp only [hns, hwu, hη, Option.bind_some]
    exact runCon_isSome rad false w η.1 η.2 e h
  · cases h

theorem conDecide_ok : UOK conDecide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    conDecide_spec e₀ ans h hC x ρ hx hR hG

theorem conDecide_decidesTotal : DecidesTotal conClass conDecide :=
  ⟨conDecide_total, conDecide_ok⟩

/-! ### 2. `hexpDecide` (hyperexponentials `exp(q t₁ + p(x))` over a primitive `t₁`) -/

/-- The checks of `runHexpPrim`, without running `Tower.decide3`. -/
def runHexpPrimOK (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ)
    (e : UE) : Bool :=
  (nodesIn e [primNode isA u, .exp a] && primChk isA u En Ed && !isZero En && !isZero Ed) &&
  match linNode (primNode isA u) a with
  | some r =>
    (hexpChk r.1 r.2 En Ed Gn Gd &&
      (Tower.Tower3Spec.hexpPrim En Ed (CPoly.integrateRational En Ed) Gn Gd μ).certs) &&
    (toMEnn (primNode isA u) (.exp a) e).isSome
  | none => false

theorem runHexpPrim_isSome (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE)
    (Gn Gd μ : CPoly ℚ) (e : UE) (h : runHexpPrimOK isA u En Ed a Gn Gd μ e = true) :
    (runHexpPrim isA u En Ed a Gn Gd μ e).isSome = true := by
  unfold runHexpPrimOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold runHexpPrim
  rw [if_pos h1]
  rcases hr : linNode (primNode isA u) a with _ | r
  · rw [hr] at h2; cases h2
  rw [hr] at h2
  dsimp only at h2
  rw [Bool.and_eq_true] at h2
  rw [Option.bind_some, if_pos h2.1, Option.isSome_map]
  exact h2.2

/-- The checks of `hexpTry`. -/
def hexpTryOK (isA : Bool) (u a e : UE) : Bool :=
  match primEtaR isA u, linNode (primNode isA u) a with
  | some η, some r =>
    let num := trim (CPoly.add (CPoly.smul r.1 η.1) (CPoly.mul (CPoly.deriv r.2) η.2))
    let g := gcdM num η.2
    let Gn := trim (divMod num g).1
    let Gd := trim (divMod η.2 g).1
    runHexpPrimOK isA u η.1 η.2 a Gn Gd
      (CPoly.findMu (CPoly.simplePart Gd) (CPoly.residuePolyW Gn Gd)) e
  | _, _ => false

theorem hexpTry_isSome (isA : Bool) (u a e : UE) (h : hexpTryOK isA u a e = true) :
    (hexpTry isA u a e).isSome = true := by
  unfold hexpTryOK at h
  unfold hexpTry
  rcases hη : primEtaR isA u with _ | η
  · rw [hη] at h; cases h
  rcases hr : linNode (primNode isA u) a with _ | r
  · rw [hη, hr] at h; cases h
  rw [hη, hr] at h
  dsimp only at h
  rw [Option.bind_some, Option.bind_some]
  exact runHexpPrim_isSome isA u η.1 η.2 a _ _ _ e h

/-- **The class of `hexpDecide`**. -/
def hexpClass (e : UE) : Bool :=
  e.nodes.eraseDups.any fun n ↦
    match n with
    | .exp a =>
      e.nodes.eraseDups.any fun m ↦
        match m with
        | .atan u => hexpTryOK true u a e
        | .log u => hexpTryOK false u a e
        | _ => false
    | _ => false

/-- **`hexpDecide` is total on its class.** -/
theorem hexpDecide_total (e : UE) (h : hexpClass e = true) : (hexpDecide e).isSome = true := by
  unfold hexpClass at h
  unfold hexpDecide
  refine findSome_isSome_of_any (fun n hn ↦ ?_) h
  cases n with
  | exp a =>
    dsimp only at hn ⊢
    refine findSome_isSome_of_any (fun m hm ↦ ?_) hn
    cases m with
    | atan u => exact hexpTry_isSome true u a e hm
    | log u => exact hexpTry_isSome false u a e hm
    | _ => cases hm
  | _ => cases hn

theorem hexpDecide_ok : UOK hexpDecide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecide_spec e₀ ans h hC x ρ hx hR hG

theorem hexpDecide_decidesTotal : DecidesTotal hexpClass hexpDecide :=
  ⟨hexpDecide_total, hexpDecide_ok⟩

/-! ### 3. `aeDecide` and `tDecideAE` (`exp v` over `exp a₁` or a primitive in `ℚ(i)(x)`) -/

/-- The checks of `aeFor`, without running `Tower.decide3`. -/
def aeForOK (a1 v : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    nodesIn e [UT.kap, .exp a1, .exp v] &&
    match polyK fIae UT.kap a1, toMEkp UT.kap (.exp a1) (.exp a1) v with
    | some p, some tA =>
      match Tower.argCode p (fun _ ↦ NFC.mk fIae [0, 1]) tA with
      | some a =>
        (Tower.Tower3Spec.expArgExp p a).certs &&
          (toMEkp UT.kap (.exp a1) (.exp v) e).isSome
      | none => false
    | _, _ => false
  else false

theorem aeFor_isSome (a1 v : UE) (e : UE) (h : aeForOK a1 v e = true) :
    (aeFor a1 v e).isSome = true := by
  unfold aeForOK at h
  unfold aeFor
  by_cases hf : Kron.irredQ fIae = true
  · rw [dif_pos hf] at h ⊢
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rw [if_pos hN]
    rcases hp : polyK fIae UT.kap a1 with _ | p
    · rw [hp] at h; cases h
    rcases htA : toMEkp UT.kap (.exp a1) (.exp a1) v with _ | tA
    · rw [hp, htA] at h; cases h
    rw [hp, htA] at h
    dsimp only at h
    rcases ha : Tower.argCode p (fun _ ↦ NFC.mk fIae [0, 1]) tA with _ | a
    · rw [ha] at h; cases h
    rw [ha] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    simp only [Option.bind_some, ha, h.1, ↓reduceIte, Option.isSome_map]
    exact h.2
  · rw [dif_neg hf] at h; cases h

/-- The checks of `apFor`, without running `Tower.decide3`. -/
def apForOK (isA : Bool) (u v : UE) (e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    nodesIn e [UT.kap, primNode isA u, .exp v] &&
    match primED isA u with
    | some ED =>
      (primChk isA u ED.1 ED.2 && !isZero ED.1 && !isZero ED.2) &&
      match toMEkp UT.kap (primNode isA u) (primNode isA u) v with
      | some tA =>
        match Tower.argCodeP (castNF fIae ED.1) (castNF fIae ED.2) (fun _ ↦ NFC.mk fIae [0, 1])
            tA with
        | some a =>
          (Tower.Tower3Spec.expArgPrim (castNF fIae ED.1) (castNF fIae ED.2)
            (CPoly.integrateRational (castNF fIae ED.1) (castNF fIae ED.2)) a).certs &&
          (toMEkp UT.kap (primNode isA u) (.exp v) e).isSome
        | none => false
      | none => false
    | none => false
  else false

theorem apFor_isSome (isA : Bool) (u v : UE) (e : UE) (h : apForOK isA u v e = true) :
    (apFor isA u v e).isSome = true := by
  unfold apForOK at h
  unfold apFor
  by_cases hf : Kron.irredQ fIae = true
  · rw [dif_pos hf] at h ⊢
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rw [if_pos hN]
    rcases hED : primED isA u with _ | ED
    · rw [hED] at h; cases h
    rw [hED] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hchk, h⟩ := h
    rw [Option.bind_some, if_pos hchk]
    rcases htA : toMEkp UT.kap (primNode isA u) (primNode isA u) v with _ | tA
    · rw [htA] at h; cases h
    rw [htA] at h
    dsimp only at h
    rcases ha : Tower.argCodeP (castNF fIae ED.1) (castNF fIae ED.2)
        (fun _ ↦ NFC.mk fIae [0, 1]) tA with _ | a
    · rw [ha] at h; cases h
    rw [ha] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    simp only [Option.bind_some, ha, h.1, ↓reduceIte, Option.isSome_map]
    exact h.2
  · rw [dif_neg hf] at h; cases h

/-- **The class of `aeDecide`**. -/
def aeClass (e : UE) : Bool :=
  match expNodes e with
  | [.exp u, .exp w] => aeForOK u w e || aeForOK w u e
  | [.exp w] =>
    match primNodes e with
    | [(isA, u)] => apForOK isA u w e
    | _ => false
  | _ => false

/-- **`aeDecide` is total on its class.** -/
theorem aeDecide_total (e : UE) (h : aeClass e = true) : (aeDecide e).isSome = true := by
  unfold aeClass at h
  unfold aeDecide
  split at h
  · next u w hns =>
    rw [hns]
    dsimp only
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact isSome_orElse_left (aeFor_isSome u w e h)
    · exact isSome_orElse_right (aeFor_isSome w u e h)
  · next w hns =>
    rw [hns]
    dsimp only
    split at h
    · next isA u hpns =>
      rw [hpns]
      dsimp only
      exact apFor_isSome isA u w e h
    · cases h
  · cases h

theorem aeDecide_decidesTotal : DecidesTotal aeClass aeDecide :=
  ⟨aeDecide_total, aeDecide_ok⟩

/-- **The class of `tDecideAE`**. -/
def tClassAE (b : UE) (e : UT) : Bool := trigChk b e && aeClass (e.read b)

/-- **`tDecideAE` is total on its class.** -/
theorem tDecideAE_total (b : UE) (e : UT) (h : tClassAE b e = true) :
    (tDecideAE b e).isSome = true := by
  unfold tClassAE at h
  rw [Bool.and_eq_true] at h
  unfold tDecideAE
  rw [show runTrigG aeDecide b e = aeDecide (e.read b) from if_pos h.1]
  exact aeDecide_total _ h.2

/-! ### 4. `pkDecide` and `tDecidePK` (`κ = ⁿ√c` beside primitive / exp-prim towers) -/

/-- The checks of `pkFor`, without running `Tower.decidePrim` or `Tower.decide3`. -/
def pkForOK (f : CPoly ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE) : Bool :=
  if hf : Kron.irredQ f = true then
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    match sh with
    | .one isA u =>
      match frKq f (kNode n c) u with
      | some w =>
        let η := etaR f isA w
        (etaOK f isA w η && CPoly.rationalCheck η.1 η.2 (CPoly.integrateRational η.1 η.2) &&
          !CPoly.isZero (CPoly.integrateRational η.1 η.2).r) &&
        (toMEnn (primNode isA u) (kNode n c) e).isSome
      | none => false
    | .two isA₁ u₁ isA₂ u₂ =>
      match frKq f (kNode n c) u₁, frKq f (kNode n c) u₂ with
      | some w₁, some w₂ =>
        let η₁ := etaR f isA₁ w₁
        let η₂ := etaR f isA₂ w₂
        (etaOK f isA₁ w₁ η₁ && etaOK f isA₂ w₂ η₂ &&
          (Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 (CPoly.integrateRational η₁.1 η₁.2)
            (CPoly.integrateRational η₂.1 η₂.2)).certs) &&
        (toMEkp (kNode n c) (primNode isA₁ u₁) (primNode isA₂ u₂) e).isSome
      | _, _ => false
    | .ep isA u arg =>
      match frKq f (kNode n c) u, polyK f (kNode n c) arg with
      | some w, some a =>
        let η := etaR f isA w
        (etaOK f isA w η &&
          (Tower.Tower3Spec.expPrim η.1 η.2 (CPoly.integrateRational η.1 η.2) a).certs) &&
        (toMEkp (kNode n c) (primNode isA u) (.exp arg) e).isSome
      | _, _ => false
  else false

theorem pkFor_isSome (f : CPoly ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE)
    (h : pkForOK f n c sh e = true) : (pkFor f n c sh e).isSome = true := by
  unfold pkForOK at h
  unfold pkFor
  by_cases hf : Kron.irredQ f = true
  · rw [dif_pos hf] at h ⊢
    haveI : Fact (Irreducible (toPoly f)) := ⟨Kron.irredQ_sound f hf⟩
    cases sh with
    | one isA u =>
      dsimp only at h ⊢
      rcases hw : frKq f (kNode n c) u with _ | w
      · rw [hw] at h; cases h
      rw [hw] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      rw [Option.bind_some, if_pos h.1, Option.isSome_map]
      exact h.2
    | two isA₁ u₁ isA₂ u₂ =>
      dsimp only at h ⊢
      rcases hw₁ : frKq f (kNode n c) u₁ with _ | w₁
      · rw [hw₁] at h; cases h
      rcases hw₂ : frKq f (kNode n c) u₂ with _ | w₂
      · rw [hw₁, hw₂] at h; cases h
      rw [hw₁, hw₂] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      rw [Option.bind_some, Option.bind_some, if_pos h.1, Option.isSome_map]
      exact h.2
    | ep isA u arg =>
      dsimp only at h ⊢
      rcases hw : frKq f (kNode n c) u with _ | w
      · rw [hw] at h; cases h
      rcases ha : polyK f (kNode n c) arg with _ | a
      · rw [hw, ha] at h; cases h
      rw [hw, ha] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      rw [Option.bind_some, Option.bind_some, if_pos h.1, Option.isSome_map]
      exact h.2
  · rw [dif_neg hf] at h; cases h

/-- The checks of `runPK` with one irreducible factor of `kⁿ − c`. -/
def runPKOK (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE) : Bool :=
  (nodesIn e (kNode n c :: sh.nodes) && decide (0 < n) &&
    isZero (CPoly.sub (CPoly.smul s (fs.foldl CPoly.mul [1])) (powSubC n c))) &&
  match fs with
  | [f₀] => pkForOK f₀ n c sh e
  | _ => false

theorem runPK_isSome (fs : List (CPoly ℚ)) (s : ℚ) (n : ℕ) (c : ℚ) (sh : PKShape) (e : UE)
    (h : runPKOK fs s n c sh e = true) : (runPK fs s n c sh e).isSome = true := by
  unfold runPKOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  unfold runPK
  rw [if_pos hc]
  match fs, h with
  | [f₀], h =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (pkFor_isSome f₀ n c sh e h)
    simp only
    rw [hb]
    rfl

/-- **The class of `pkDecide`**. -/
def pkClass (e : UE) : Bool :=
  match pkFind e with
  | some r =>
    if 0 < r.1 ∧ r.1 ≤ 12 then
      runPKOK (autoK r.1 r.2.1).1 (autoK r.1 r.2.1).2 r.1 r.2.1 r.2.2 e
    else false
  | none => false

/-- **`pkDecide` is total on its class.** -/
theorem pkDecide_total (e : UE) (h : pkClass e = true) : (pkDecide e).isSome = true := by
  unfold pkClass at h
  unfold pkDecide
  rcases hr : pkFind e with _ | r
  · rw [hr] at h; cases h
  rw [hr] at h
  dsimp only at h
  rw [Option.bind_some]
  split_ifs at h ⊢
  exact runPK_isSome _ _ _ _ _ e h

theorem pkDecide_decidesTotal : DecidesTotal pkClass pkDecide :=
  ⟨pkDecide_total, pkDecide_ok⟩

/-- Trigonometric expressions over primitive towers via `runTrigG pkDecide`. -/
def tDecidePK (b : UE) (e : UT) : Option Bool := runTrigG pkDecide b e

/-- **The class of `tDecidePK`**. -/
def tClassPK (b : UE) (e : UT) : Bool := trigChk b e && pkClass (e.read b)

theorem tDecidePK_total (b : UE) (e : UT) (h : tClassPK b e = true) :
    (tDecidePK b e).isSome = true := by
  unfold tClassPK at h
  rw [Bool.and_eq_true] at h
  unfold tDecidePK
  rw [show runTrigG pkDecide b e = pkDecide (e.read b) from if_pos h.1]
  exact pkDecide_total _ h.2

theorem tDecidePK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecidePK b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec pkDecide pkDecide_ok b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-! ### 5. `xpDecide`, `xpDecideC`, `tDecideXP`, `tDecideXPC` -/

section XPTotal

/-- Structural check for one grouped Laurent term: rational coefficient compiles, non-zero
character, and distinct from all other characters in `l` (no `Tower.decideExp` call). -/
def xpTermOK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (ps : List (CPoly (NFC.NF f))) (l : List XT) (s : XT) : Bool :=
  (toMEc s.2).isSome && !decide (trim (CPoly.deriv (qcomb ps s.1)) = []) &&
    !zeroCh f ps s && single f ps l s

lemma decT_isSome_of_xpTermOK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
    (ps : List (CPoly (NFC.NF f))) (l : List XT) (s : XT)
    (h : xpTermOK f ps l s = true) : (decT f ps s).isSome = true := by
  simp only [xpTermOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨ht, htr⟩, hz⟩, -⟩ := h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
  unfold decT
  rw [if_neg (by rw [hz]; decide)]
  unfold termDec
  rw [ht, Option.bind_some, if_neg htr]
  rfl

lemma allDec_total_and_witness {D : XT → Option Bool} :
    ∀ (l : List XT), (∀ s ∈ l, (D s).isSome = true) →
      (∃ b, allDec D l = some b) ∧
      (allDec D l = some false → ∃ s ∈ l, D s = some false)
  | [], _ => ⟨⟨true, rfl⟩, fun h ↦ by cases h⟩
  | s :: l, hall => by
    obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp (hall s List.mem_cons_self)
    obtain ⟨⟨b₂, hb₂⟩, hw₂⟩ :=
      allDec_total_and_witness l (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht))
    have heq : allDec D (s :: l) = some (b₁ && b₂) := by
      simp [allDec, hb₁, hb₂]
    refine ⟨⟨b₁ && b₂, heq⟩, fun hf ↦ ?_⟩
    rw [heq] at hf
    have hbf : (b₁ && b₂) = false := Option.some.inj hf
    cases b₁ with
    | false => exact ⟨s, List.mem_cons_self, hb₁⟩
    | true =>
      simp only [Bool.true_and] at hbf
      obtain ⟨t, ht, hDt⟩ := hw₂ (by rw [hb₂, hbf])
      exact ⟨t, List.mem_cons_of_mem _ ht, hDt⟩

/-- **The class of `xpDecide` and `xpDecideC`**: `ℚ(i)`-polynomial exponents, Laurent expansion
succeeds, and all grouped terms have pairwise distinct non-zero characters. -/
def xpClass (e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
      decide (UT.kap ∈ e.nodes)) &&
    match polys fIae (expNodes e), xpar (expNodes e) e with
    | some ps, some l => (grpX l).all (xpTermOK fIae ps (grpX l))
    | _, _ => false
  else false

/-- **`xpDecide` is total on its class.** -/
theorem xpDecide_total (e : UE) (h : xpClass e = true) : (xpDecide e).isSome = true := by
  unfold xpClass at h
  unfold xpDecide
  by_cases hf : Kron.irredQ fIae = true
  · rw [dif_pos hf] at h ⊢
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rw [if_pos hN]
    rcases hps : polys fIae (expNodes e) with _ | ps
    · rw [hps] at h; cases h
    rcases hl : xpar (expNodes e) e with _ | l
    · rw [hps, hl] at h; cases h
    rw [hps, hl] at h
    dsimp only at h
    have hallT : ∀ s ∈ grpX l, xpTermOK fIae ps (grpX l) s = true :=
      List.all_eq_true.mp h
    have hallS : ∀ s ∈ grpX l, (decT fIae ps s).isSome = true :=
      fun s hs ↦ decT_isSome_of_xpTermOK fIae ps (grpX l) s (hallT s hs)
    obtain ⟨⟨b, hb⟩, hw⟩ := allDec_total_and_witness (grpX l) hallS
    rw [Option.bind_some, Option.bind_some, hb, Option.bind_some]
    cases b with
    | true => rfl
    | false =>
      obtain ⟨s, hs, hDs⟩ := hw hb
      have hts := hallT s hs
      simp only [xpTermOK, Bool.and_eq_true] at hts
      have hany : ((grpX l).any fun s ↦
          decT fIae ps s == some false && !zeroCh fIae ps s && single fIae ps (grpX l) s) = true :=
        List.any_eq_true.mpr ⟨s, hs, by simp [hDs, hts.1.2, hts.2]⟩
      rw [if_neg Bool.false_ne_true, if_pos hany]
      rfl
  · rw [dif_neg hf] at h; cases h

/-- **`xpDecideC` is also total on `xpClass`.** -/
theorem xpDecideC_total (e : UE) (h : xpClass e = true) : (xpDecideC e).isSome = true := by
  unfold xpClass at h
  unfold xpDecideC
  by_cases hf : Kron.irredQ fIae = true
  · rw [dif_pos hf] at h ⊢
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨hN, h⟩ := h
    rw [if_pos hN]
    rcases hps : polys fIae (expNodes e) with _ | ps
    · rw [hps] at h; cases h
    rcases hl : xpar (expNodes e) e with _ | l
    · rw [hps, hl] at h; cases h
    rw [hps, hl] at h
    dsimp only at h
    have hallT : ∀ s ∈ grpX l, xpTermOK fIae ps (grpX l) s = true :=
      List.all_eq_true.mp h
    have hallS : (((grpX l).map fun s ↦ (s, decT fIae ps s)).all fun sd ↦ sd.2.isSome) = true := by
      rw [List.all_map]
      exact List.all_eq_true.mpr fun s hs ↦
        decT_isSome_of_xpTermOK fIae ps (grpX l) s (hallT s hs)
    rw [Option.bind_some, Option.bind_some, if_pos hallS]
    by_cases hbt : (((grpX l).map fun s ↦ (s, decT fIae ps s)).all
        fun sd ↦ sd.2 == some true) = true
    · rw [if_pos hbt]; rfl
    · rw [if_neg hbt]
      have hnot : ∃ s ∈ grpX l, decT fIae ps s = some false := by
        rw [List.all_map, Bool.not_eq_true, List.all_eq_false] at hbt
        obtain ⟨s, hs, hns⟩ := hbt
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
          (decT_isSome_of_xpTermOK fIae ps (grpX l) s (hallT s hs))
        cases b with
        | false => exact ⟨s, hs, hb⟩
        | true => simp [hb] at hns
      obtain ⟨s, hs, hDs⟩ := hnot
      have hts := hallT s hs
      simp only [xpTermOK, Bool.and_eq_true] at hts
      have hsingE : singleE fIae ps ((grpX l).map fun t ↦ (t, decT fIae ps t)) s = true := by
        unfold singleE
        rw [List.all_map]
        refine List.all_eq_true.mpr fun t ht ↦ ?_
        have ho : otherCh fIae ps s t = true := List.all_eq_true.mp hts.2 t ht
        simp [ho]
      have hany : (((grpX l).map fun t ↦ (t, decT fIae ps t)).any fun sd ↦
          sd.2 == some false && !zeroCh fIae ps sd.1 &&
            singleE fIae ps ((grpX l).map fun t ↦ (t, decT fIae ps t)) sd.1) = true :=
        List.any_eq_true.mpr ⟨(s, decT fIae ps s), List.mem_map_of_mem hs,
          by simp [hDs, hts.1.2, hsingE]⟩
      rw [if_pos hany]; rfl
  · rw [dif_neg hf] at h; cases h

theorem xpDecide_decidesTotal : DecidesTotal xpClass xpDecide :=
  ⟨xpDecide_total, xpDecide_ok⟩

theorem xpDecideC_decidesTotal : DecidesTotal xpClass xpDecideC :=
  ⟨xpDecideC_total, xpDecideC_ok⟩

/-- The checks of `runTrigN`. -/
def trigChkN (bs : List UE) (e : UTN) : Bool :=
  e.idxOK bs.length && decide bs.Nodup && decide (UT.kap ∉ (e.shadow bs).nodes) &&
    bs.all (fun b ↦ decide (UT.tau b ∉ (e.shadow bs).nodes) &&
      decide (UT.tau b ∈ (e.read bs).nodes))

/-- **The class of `tDecideXP` and `tDecideXPC`** on multi-argument trig expressions `UTN`. -/
def tClassXP (bs : List UE) (e : UTN) : Bool :=
  decide (xcount (e.read bs) ≤ 256) && trigChkN bs e && xpClass (e.read bs)

theorem tDecideXP_total (bs : List UE) (e : UTN) (h : tClassXP bs e = true) :
    (tDecideXP bs e).isSome = true := by
  simp only [tClassXP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcnt, hchk⟩, hxp⟩ := h
  unfold tDecideXP
  rw [if_pos hcnt]
  unfold runTrigN
  unfold trigChkN at hchk
  rw [if_pos hchk]
  exact xpDecide_total _ hxp

theorem tDecideXPC_total (bs : List UE) (e : UTN) (h : tClassXP bs e = true) :
    (tDecideXPC bs e).isSome = true := by
  simp only [tClassXP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcnt, hchk⟩, hxp⟩ := h
  unfold tDecideXPC
  rw [if_pos hcnt]
  unfold runTrigN
  unfold trigChkN at hchk
  rw [if_pos hchk]
  exact xpDecideC_total _ hxp

end XPTotal

end Uni

/-! ### 6. `algTotal` + `MTower`: arbitrary `exp`/`log` towers over `HasBase` curves `F(x, y) = 0` -/

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

/-- **Height-`0` realization of a geometrically irreducible plane curve `F(x, y) = 0`** inside an
ambient differential field `E` (which may have arbitrary transcendental `exp`/`log` levels above
`Kc(x, y)`). -/
theorem exists_geomBase {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (Fq : BPoly ℚ) (hmon : (toB Fq).Monic) (hirr : GeomIrr.{u} Fq)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (ks : (m : ℕ) → KindC m) :
    ∃ T₀ : MTower Fq ks Kc E, T₀.n = 0 ∧ T₀.S.x = x ∧ T₀.S.y = y := by
  classical
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set Fp : Kc[X][X] := (toB Fq).map (mapRingHom (algebraMap ℚ Kc)) with hFp
  have hFm : Fp.Monic := hmon.map _
  have hFirr : Irreducible Fp := hirr Kc
  let S : CurveData Kc E :=
    ⟨x, y, Fp, htr, hFm, curve_irr x y htr Fp hFm hFirr hy, hy⟩
  let T₀ : MTower Fq ks Kc E :=
    { S := S
      hC := hC
      hx := hx
      hSF := rfl
      n := 0
      ts := fun _ ↦ 0
      hts := fun _ _ ↦ rfl
      ht := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hts0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      hconst := hconst }
  exact ⟨T₀, rfl, rfl, rfl⟩

/-- **Raw-to-`MTower` realization over a general geometrically irreducible curve**: lifts `x`, `y`
and natural `exp`/`log` node values `ts` to a full `MTower Fq (ksOf Fq e) Kc E`. -/
theorem natTowerGeom {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (Fq : BPoly ℚ) (hmon : (toB Fq).Monic) (hdeg : (toB Fq).natDegree = cvN Fq)
    (hirr : GeomIrr.{u} Fq) (e : EE) (x y : E) (ts : ℕ → E)
    (h : frontOKc Fq e = true) (hno : nodesOKc Fq e = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) :
    ∃ T : MTower Fq (ksOf Fq e) Kc E, T.n = e.nodesOf.length ∧
      (∀ z : E, z ∈ T.F e.nodesOf.length) ∧
      evE Fq T e.nodesOf e = evNy x y ts e.nodesOf e := by
  obtain ⟨T₀, h0, hSx0, hSy0⟩ :=
    exists_geomBase Fq hmon hirr hC hconst x y hx hy (ksOf Fq e)
  exact natTowerC Fq e x y ts hmon hdeg T₀ h0 hSx0 hSy0 h hno hexp hlog hgen

/-- **Total decision on a `HasBase` curve with arbitrary `exp`/`log` tower nodes** (extending
`algTotal` by dropping `e.nodesOf.isEmpty`). -/
def algTowerTotal (Fq : BPoly ℚ) (hmon : (toB Fq).Monic) (hdeg : (toB Fq).natDegree = cvN Fq)
    (hb : HasBase Fq) (e : EE) : Option Bool :=
  if h : frontOKc Fq e = true then
    if nodesOKc Fq e then some (integrateTc Fq hmon hdeg hb e h).isSome else none
  else none

/-- **`algTowerTotal` is sound and complete** in every differential field generated over its
constants by `x`, a root `y` of `F(x, ·)` and values `ts` realizing the `exp`/`log` nodes of `e`. -/
theorem algTowerTotal_spec (Fq : BPoly ℚ) (hmon : (toB Fq).Monic)
    (hdeg : (toB Fq).natDegree = cvN Fq) (hb : HasBase Fq) (hirr : GeomIrr.{u} Fq) (e : EE)
    (ans : Bool) (h : algTowerTotal Fq hmon hdeg hb e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (ts : ℕ → E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) :
    ans = true ↔ HasElementaryIntegral (evNy x y ts e.nodesOf e) := by
  unfold algTowerTotal at h
  split_ifs at h with hF hno
  obtain rfl := Option.some.inj h
  obtain ⟨T, hn, hgen', hval⟩ :=
    natTowerGeom Fq hmon hdeg hirr e x y ts hF hno hC hconst hx hy hexp hlog hgen
  rw [← hval]
  cases hw : integrateTc Fq hmon hdeg hb e hF with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact integrateTc_none hmon hdeg hb e hF hw T hn hgen'
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact integrateTc_elementary hmon hdeg hb e hF w hw T hn hgen'

/-- Decision on `F(x, y) = 0` with `exp`/`log` nodes when `curveChk Fq byWt c` passes. -/
def algTowerDecide (Fq : BPoly ℚ) (byWt : Bool) (c : ℚ) (e : EE) : Option Bool :=
  if h : curveChk Fq byWt c = true then
    algTowerTotal Fq (curveChk_spec.{0} Fq byWt c h).1 (curveChk_spec.{0} Fq byWt c h).2.1
      (hasBase_of_geomIrr Fq (curveChk_spec.{0} Fq byWt c h).1
        (curveChk_spec.{0} Fq byWt c h).2.2) e
  else none

theorem algTowerDecide_spec (Fq : BPoly ℚ) (byWt : Bool) (c : ℚ) (e : EE) (ans : Bool)
    (h : algTowerDecide Fq byWt c e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (ts : ℕ → E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) :
    ans = true ↔ HasElementaryIntegral (evNy x y ts e.nodesOf e) := by
  unfold algTowerDecide at h
  split_ifs at h with hchk
  exact algTowerTotal_spec Fq _ _ _ (curveChk_spec.{u} Fq byWt c hchk).2.2 e ans h
    hC hconst x y ts hx hy hexp hlog hgen

/-- **The class of `exp`/`log` towers over a certified plane curve `F(x, y) = 0`.** -/
def clsCurveTower (Fq : BPoly ℚ) (e : EE) : Bool :=
  (curveCertC Fq).isSome && frontOKc Fq e && nodesOKc Fq e

/-- **The total decision for `exp`/`log` towers over a certified plane curve `F(x, y) = 0`.** -/
def decideCurveTower (Fq : BPoly ℚ) (e : EE) : Option Bool :=
  (curveCertC Fq).bind fun bc ↦ algTowerDecide Fq bc.1 bc.2 e

theorem decideCurveTower_total (Fq : BPoly ℚ) (e : EE) (h : clsCurveTower Fq e = true) :
    (decideCurveTower Fq e).isSome = true := by
  simp only [clsCurveTower, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hF⟩, hno⟩ := h
  obtain ⟨⟨b, c⟩, hbc⟩ := Option.isSome_iff_exists.mp hc
  have hchk := curveCertC_chk hbc
  unfold decideCurveTower
  rw [hbc, Option.bind_some]
  unfold algTowerDecide
  rw [dif_pos hchk]
  unfold algTowerTotal
  rw [dif_pos hF, if_pos hno]
  rfl

theorem decideCurveTower_spec (Fq : BPoly ℚ) (e : EE) (ans : Bool)
    (h : decideCurveTower Fq e = some ans)
    {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y : E) (ts : ℕ → E) (hx : x′ = 1)
    (hy : (((toB Fq).map (mapRingHom (algebraMap ℚ Kc))).map (aeval x).toRingHom).eval y = 0)
    (hexp : ∀ i a, e.nodesOf[i]? = some (EE.exp a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ * ts i ∧ ts i ≠ 0)
    (hlog : ∀ i a, e.nodesOf[i]? = some (EE.log a) →
      (ts i)′ = (evNy x y ts e.nodesOf a)′ / evNy x y ts e.nodesOf a)
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin Kc
      (insert x (insert y (ts '' Set.Iio e.nodesOf.length)))) :
    ans = true ↔ HasElementaryIntegral (evNy x y ts e.nodesOf e) := by
  unfold decideCurveTower at h
  obtain ⟨⟨b, c⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact algTowerDecide_spec Fq b c e ans h hC hconst x y ts hx hy hexp hlog hgen

/-! ### Compatibility: `clsCurve` (rational on `F(x, y) = 0`) embeds into `clsCurveTower` -/

lemma evNy_eq_evRaw {M : Type*} [Field M] (x y : M) (ts : ℕ → M) (nodes : List EE) :
    ∀ e : EE, e.nf = true → evNy x y ts nodes e = evRaw x y e
  | EE.x, _ => rfl
  | EE.y, _ => rfl
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp [evNy, evRaw, evNy_eq_evRaw x y ts nodes a h.1, evNy_eq_evRaw x y ts nodes b h.2]
  | EE.mul a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp [evNy, evRaw, evNy_eq_evRaw x y ts nodes a h.1, evNy_eq_evRaw x y ts nodes b h.2]
  | EE.neg a, h => by simp [evNy, evRaw, evNy_eq_evRaw x y ts nodes a h]
  | EE.inv a, h => by simp [evNy, evRaw, evNy_eq_evRaw x y ts nodes a h]
  | EE.exp _, h => by simp [EE.nf] at h
  | EE.log _, h => by simp [EE.nf] at h

lemma belowE_of_nf (nodes : List EE) (k : ℕ) : ∀ e : EE, e.nf = true → belowE nodes k e = true
  | EE.x, _ => rfl
  | EE.y, _ => rfl
  | EE.cst _, _ => rfl
  | EE.add a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp [belowE, belowE_of_nf nodes k a h.1, belowE_of_nf nodes k b h.2]
  | EE.mul a b, h => by
    simp only [EE.nf, Bool.and_eq_true] at h
    simp [belowE, belowE_of_nf nodes k a h.1, belowE_of_nf nodes k b h.2]
  | EE.neg a, h => belowE_of_nf nodes k a h
  | EE.inv a, h => belowE_of_nf nodes k a h
  | EE.exp _, h => by simp [EE.nf] at h
  | EE.log _, h => by simp [EE.nf] at h

lemma nodesOKc_of_nf_empty (Fq : BPoly ℚ) (e : EE) (hnf : e.nf = true)
    (hem : e.nodesOf.isEmpty = true) : nodesOKc Fq e = true := by
  have hnil : e.nodesOf = [] := List.isEmpty_iff.mp hem
  unfold nodesOKc
  rw [hnil]
  simp [belowE_of_nf [] 0 e hnf]

theorem clsCurveTower_of_clsCurve (Fq : BPoly ℚ) (e : EE) (h : clsCurve Fq e = true) :
    clsCurveTower Fq e = true := by
  simp only [clsCurve, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hF⟩, hnf⟩, hem⟩ := h
  simp [clsCurveTower, hc, hF, nodesOKc_of_nf_empty Fq e hnf hem]

end Curves.MT.Front
