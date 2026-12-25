import RischTragerBronstein.Mixed.UnifiedSqrtQuick
import RischTragerBronstein.Mixed.Complete

/-!
# (a235) `uDecideSQ` answers on conics and on a non-constant squared residue

`uDecideSQ` (`Mixed/UnifiedSqrtQuick.lean`) decides `e₁ √a` over one exponential `t` by the first
of several routes. Most of them answer only when a *Manin certificate* is found by a
search and checked (`kePellChk`, `kePellChkG`, `kxPellDOK`, `kxPellEOK` …): that a certificate
exists whenever the class in question is not torsion is the theorem of the kernel of Manin's map,
which the library does not have (it proves its certificates sound, and proves existence only for
the height certificates of curves of genus 1 in another decider, `ExH.certQ_exists_nc`). So for
those routes "an answer exists" cannot be stated as a check on the input today.

Two routes answer without a certificate. With poles: a pole whose **squared residue is not a
constant** (`kxDecidePellE`, its branch `kxConst` false: *not elementary*); `resDry`,
`resDry_dom`, `Uni.clsSQR`, `Uni.uDecideSQ_totalR`. Without poles, the **conic**: `a = α t² + β t + γ` of degree `2` in `t`,
no pole of `e₁` at a finite `t ≠ 0` (`keConic`: the two explicit logarithms and a parametric
Risch equation, `keConic_correct`). This file proves that `uDecideSQ` answers there:

* `Curves.MT.keConic_isSome`: `keConic` answers when the trimmed radicand is `[γ, β, α]`, the
  conic is not degenerate (`conOK`: `α ≠ 0`, `γ ≠ 0`, `β² ≠ 4αγ`) and both sides are decided
  (`conSide γ`, `conSide α`: the coefficient is a square in the tower with a square root found,
  or is proved not to be a square);
* `Curves.MT.Front.conicDry`: these conditions as a solver that answers `some true` exactly on
  them (the Risch equation is not run); `conicDry_dom`: `keEvenSolve` answers wherever it does;
* `Curves.MT.Front.frontSqrtPEvenWith_dom`: the even front end answers wherever it does with a
  solver that answers less often (its checks do not depend on the solver);
* `Uni.runSqrtG_dom`: the same for `runSqrtG` and its front end;
* **`Uni.clsSQ`** (`clsSQC` or `clsSQR`), **`Uni.uDecideSQ_total`**:
  `clsSQ e = true → (uDecideSQ e).isSome = true`. `clsSQC e`: the radicand is not too heavy for the front ends (`sqrtHeavy`), its degree is not
  read as odd (`sqrtOdd`), the reduction `sqrtRedQ` gives a coefficient without pole, and the
  run of `runSqrtG` with the even front end over `conicDry` answers — the checks of the tower,
  of the split `e = e₁ √a`, of the reduced coefficient (`compsAgree`), of the squarefree
  radicand of even degree, and the conditions of the conic above. No Risch equation is solved
  and no certificate is searched in the class; `conSide` solves the first-order homogeneous
  equation `z′ + ½ (c′/c) z = 0` over the base field for each of the two coefficients.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX PellManin

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **`keConic` answers** on a non-degenerate conic both of whose sides are decided. -/
theorem keConic_isSome (m : ℕ) (A B : GPoly (LC m)) (k l : ℕ) (c b a : LC m)
    (hA : GPoly.trim (MO Fc ks m) A = [c, b, a]) (hok : conOK Fc ks m a b c = true)
    (hc : (conSide Fc ks lv m c).isSome = true) (ha : (conSide Fc ks lv m a).isSome = true) :
    (keConic Fc ks lv m A B k l).isSome = true := by
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp ha
  unfold keConic
  rw [hA]
  simp only [if_pos hok, hsc, hsa, Option.isSome_some]

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))]

/-- `S₂` answers wherever `S₁` does. -/
def SolveDom (S₁ S₂ : SqrtPoleExpSolver) : Prop :=
  ∀ K lv m g A B kt l cq, (S₁ K lv m g A B kt l cq).isSome = true →
    (S₂ K lv m g A B kt l cq).isSome = true

/-- **The conditions under which `keConic` answers, as a solver**: no pole, a radicand of degree
`2` whose trimmed list is `[γ, β, α]`, the conic not degenerate, both sides decided. It answers
`some true` on them and nothing else; no Risch equation is run. -/
def conicDry : SqrtPoleExpSolver := fun K lv m _ A _ _ _ cq ↦
  if cq.isEmpty = true ∧ degG (MO Fc K m) A = 2 ∧ (GPoly.trim (MO Fc K m) A).length = 3 ∧
      conOK Fc K m ((GPoly.trim (MO Fc K m) A).getD 2 (MO Fc K m).zero)
        ((GPoly.trim (MO Fc K m) A).getD 1 (MO Fc K m).zero)
        ((GPoly.trim (MO Fc K m) A).getD 0 (MO Fc K m).zero) = true ∧
      (conSide Fc K lv m ((GPoly.trim (MO Fc K m) A).getD 0 (MO Fc K m).zero)).isSome = true ∧
      (conSide Fc K lv m ((GPoly.trim (MO Fc K m) A).getD 2 (MO Fc K m).zero)).isSome = true
  then some true else none

/-- **`keEvenSolve` answers wherever `conicDry` does.** -/
theorem conicDry_dom : SolveDom (conicDry Fc) (keEvenSolve Fc) := by
  intro K lv m g A B kt l cq h
  unfold conicDry at h
  try dsimp only at h
  split_ifs at h with hc
  swap
  · cases h
  obtain ⟨hcq, hdeg, hlen, hok, hs0, hs2⟩ := hc
  have hcq' : cq = [] := List.isEmpty_iff.mp hcq
  subst hcq'
  rcases htA : GPoly.trim (MO Fc K m) A with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨d, r⟩⟩⟩⟩
  · rw [htA] at hlen; simp at hlen
  · rw [htA] at hlen; simp at hlen
  · rw [htA] at hlen; simp at hlen
  · rw [htA] at hok hs0 hs2
    have key := keConic_isSome Fc K lv m A B kt l c b a htA hok hs0 hs2
    unfold keEvenSolve keDecideEven
    simp only [if_pos hdeg]
    exact key
  · rw [htA] at hlen; simp at hlen

/-- **The conditions under which `kxDecidePellE` answers without a certificate, as a solver**:
there are poles, the data pass `kxOK`, and some squared residue is not constant (`kxConst`
fails). It answers `some false` on them and nothing else. -/
def resDry : SqrtPoleExpSolver := fun K _ m g A B kt l cq ↦
  if cq.length ≠ 0 ∧ kxOK Fc K m A B kt l cq = true ∧ kxConst Fc K m g A B kt l cq = false
  then some false else none

/-- **`kxDecidePellE` answers wherever `resDry` does.** -/
theorem resDry_dom : SolveDom (resDry Fc)
    (fun K _ m g A B kt l cq ↦ kxDecidePellE Fc K m g A B kt l cq) := by
  intro K lv m g A B kt l cq h
  unfold resDry at h
  try dsimp only at h
  split_ifs at h with hc
  swap
  · cases h
  obtain ⟨h0, hok, hcst⟩ := hc
  change (kxDecidePellE Fc K m g A B kt l cq).isSome = true
  unfold kxDecidePellE
  rw [if_neg h0, hok, hcst]
  rfl

/-- **The even front end answers wherever it does with a solver that answers less often**: its
checks (the tower, the compiled radicand and coefficient, the squarefree radicand of even
degree, the exact divisions by the poles) do not depend on the solver. -/
theorem frontSqrtPEvenWith_dom {S₁ S₂ : SqrtPoleExpSolver} (hS : SolveDom S₁ S₂) (E a e1 : EE)
    (cs : List EE) (h : (frontSqrtPEvenWith Fc S₁ E a e1 cs).isSome = true) :
    (frontSqrtPEvenWith Fc S₂ E a e1 cs).isSome = true := by
  revert h
  unfold frontSqrtPEvenWith
  repeat' (first
    | (with_reducible exact id)
    | exact hS _ _ _ _ _ _ _ _ _
    | split
    | dsimp only)

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **`runSqrtG` answers wherever it does with a front end that answers less often** (on the
given coefficient and poles). -/
theorem runSqrtG_dom {F₁ F₂ : EE → EE → List EE → Option Bool} (aU : UE) (e1 : EE)
    (cs : List EE) (e : UE)
    (hF : ∀ a, (F₁ a e1 cs).isSome = true → (F₂ a e1 cs).isSome = true)
    (h : (runSqrtG F₁ aU e1 cs e).isSome = true) : (runSqrtG F₂ aU e1 cs e).isSome = true := by
  revert h
  unfold runSqrtG
  generalize toEEt aU = o
  rcases o with _ | ae
  · exact id
  simp only [Option.bind_some]
  generalize toSEr (.root 2 aU) e = o'
  rcases o' with _ | s
  · exact id
  simp only [Option.bind_some]
  split_ifs
  · exact hF ae
  · exact id

/-- The even pole-free front end over the conditions of the conic (`conicDry`). -/
def fKEdry (a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPEvenWith (lineC [0, -1]) (conicDry (lineC [0, -1])) (spE a e1 cs) a e1 cs

/-- **The class `clsSQC` on which `uDecideSQ` answers by the conic**: the radicand is not too heavy for
the front ends, its degree in the exponential is not read as odd, the reduction `sqrtRedQ` gives
a coefficient without pole, and the checks of `runSqrtG` and of the even front end pass, with
the conditions of the conic (`conicDry`). -/
def clsSQC (e : UE) : Bool :=
  !sqrtHeavy e && !(sqrtOdd e == some true) &&
    match sqrtRedQ e with
    | some c => c.2.2.isEmpty && (runSqrtG fKEdry c.1 c.2.1 [] e).isSome
    | none => false

/-- **`uDecideSQ` answers on `clsSQC`.** -/
theorem uDecideSQ_totalC (e : UE) (h : clsSQC e = true) : (uDecideSQ e).isSome = true := by
  unfold clsSQC at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hH, hO⟩, hc⟩ := h
  rcases hr : sqrtRedQ e with _ | c
  · rw [hr] at hc; cases hc
  rw [hr] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hemp, hrun⟩ := hc
  have hF : ∀ a, (fKEdry a c.2.1 []).isSome = true → (fKE a c.2.1 []).isSome = true :=
    fun a ↦ frontSqrtPEvenWith_dom (lineC [0, -1]) (conicDry_dom (lineC [0, -1]))
      (spE a c.2.1 []) a c.2.1 []
  have hKE : (uKEq (some c) e).isSome = true := by
    unfold uKEq
    rw [Option.bind_some, if_pos hemp]
    exact runSqrtG_dom c.1 c.2.1 [] e hF hrun
  have hH' : ¬ (sqrtHeavy e = true) := by simp [hH]
  unfold uDecideSQ
  rw [if_neg hH']
  refine isSome_orElse_right ?_
  rw [hr]
  unfold uKq
  rcases ho : sqrtOdd e with _ | (_ | _)
  · dsimp only
    exact isSome_orElse_left (isSome_orElse_left (isSome_orElse_right hKE))
  · dsimp only
    simp only [Option.isSome_some, ↓reduceIte]
    exact hKE
  · rw [ho] at hO
    simp at hO

/-- The even front end with poles over the conditions of a non-constant squared residue
(`resDry`). -/
def fKXdry (a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPEvenWith (lineC [0, -1]) (resDry (lineC [0, -1])) (spE a e1 cs) a e1 cs

/-- **The class `clsSQR` on which `uDecideSQ` answers by a residue**: the radicand is not too
heavy, the reduction `sqrtRedQ` gives a coefficient with poles, and the run of `runSqrtG` with
the even front end over `resDry` answers — the checks of the tower, of the split, of the
reduced coefficient and of the squarefree radicand, the data of the poles (`kxOK`), and one pole
whose squared residue is not a constant. No certificate is searched in the class. -/
def clsSQR (e : UE) : Bool :=
  !sqrtHeavy e &&
    match sqrtRedQ e with
    | some c => !c.2.2.isEmpty && (runSqrtG fKXdry c.1 c.2.1 c.2.2 e).isSome
    | none => false

/-- **`uDecideSQ` answers on `clsSQR`** (the answer is *not elementary*: the last of the three
routes with poles, `kxDecidePellE`, answers when the two before it do not). -/
theorem uDecideSQ_totalR (e : UE) (h : clsSQR e = true) : (uDecideSQ e).isSome = true := by
  unfold clsSQR at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hH, hc⟩ := h
  rcases hr : sqrtRedQ e with _ | c
  · rw [hr] at hc; cases hc
  rw [hr] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hemp, hrun⟩ := hc
  have hF : ∀ a, (fKXdry a c.2.1 c.2.2).isSome = true →
      (frontSqrtPellE [0, -1] a c.2.1 c.2.2).isSome = true :=
    fun a ↦ frontSqrtPEvenWith_dom (lineC [0, -1]) (resDry_dom (lineC [0, -1]))
      (spE a c.2.1 c.2.2) a c.2.1 c.2.2
  have hE : (uSPPEq (some c) e).isSome = true := by
    unfold uSPPEq withPoles
    have hne : ¬ (c.2.2.isEmpty = true) := by simp [hemp]
    rw [Option.bind_some, if_neg hne]
    exact runSqrtG_dom c.1 c.2.1 c.2.2 e hF hrun
  have hH' : ¬ (sqrtHeavy e = true) := by simp [hH]
  unfold uDecideSQ
  rw [if_neg hH', hr]
  refine isSome_orElse_left ?_
  unfold uSPPFq
  exact isSome_orElse_right hE

/-- **The class of `uDecideSQ`**: by the conic (`clsSQC`) or by a residue (`clsSQR`). -/
def clsSQ (e : UE) : Bool := clsSQC e || clsSQR e

/-- **`uDecideSQ` answers on `clsSQ`.** -/
theorem uDecideSQ_total (e : UE) (h : clsSQ e = true) : (uDecideSQ e).isSome = true := by
  unfold clsSQ at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact uDecideSQ_totalC e h
  · exact uDecideSQ_totalR e h

end Uni
