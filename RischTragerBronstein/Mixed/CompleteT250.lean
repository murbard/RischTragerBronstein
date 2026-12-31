import RischTragerBronstein.Mixed.CompleteXR
import RischTragerBronstein.Mixed.TrigNest3
import RischTragerBronstein.Mixed.AsinMore
import RischTragerBronstein.Mixed.UnifiedNestPrim
import RischTragerBronstein.Mixed.EigSumUni189
import RischTragerBronstein.Mixed.LamTower
import RischTragerBronstein.Mixed.UnifiedHexp
import RischTragerBronstein.Mixed.UnifiedTrigHexp

/-!
# (a250) Classes of the tower routes: `tqChain`, `asTqS`, `asMore`, `tlChain`, `npChain`

The census (`notes/totality-census.md`) lists these routes among those whose vectors are outside
every proved-total class. Read from their definitions, none of them is a search:

* `tqFor1`, `tqFor2`, `tqFor0` (`Mixed/TrigNest.lean`), `TQP.tqFor1P` (`Mixed/AsinMore.lean`) are
  readings of the nodes followed by `Tower.decide3`, a *total* decision (`Bool`) on its
  certificates. They answer exactly when their readings and certificate checks pass. The dry
  functions `tqFor1C` … are the same texts with the decision left out; `tqFor1_isSome` … say that
  the decider answers when the dry function does.
* `tlFor` (`Mixed/TrigNest3.lean`) ends with `Tower.decideEL`, which is partial: its integrand
  `A/D` must have a denominator `D = c t₂ˢ` (a monomial in the top exponential) and **no term
  free of the top exponential** (the coefficient of `t₂ˢ` in `A` zero). `Tower.decideELC` is that
  check (no Risch equation is solved); `Tower.decideEL_isSome`.
* `npDecideN` (`Mixed/UnifiedNestPrim.lean`: towers of logarithms and arctangents) is a reading
  and certificates followed by the total decision `elemN`: `npDecideNC`, `npCore_total`.
* `tqChain`, `tlChain`, `npChain`, `AT.asTqS`, `AT.asMore` are these deciders after readings
  (`twBase`, `twrRead`, `uDecideRtG`, `AT.asTrig`, `IB.ibpX`) which answer wherever their decider
  does (`CX.Mono`).

Classes (Boolean functions of the expression; no decision runs in them):

* `clsTQ` (`tqDecide_total`), `clsTQR = clsOf tqRd clsTQ` (**`tqChain_total`**);
* `clsAsTq = clsOf AT.asTrig clsTQR` (**`asTqS_total`**);
* `clsAsMore` (**`asMore_total`**): `AT.asTrig` over `clsTQP` (`tqDecideP_total`) or over the
  integration by parts `IB.ibpX IB.PR.prop` followed by `clsTQR`. The second clause runs the
  proposer of the integration by parts and its exact check (`ibpRed`: exact arithmetic, no
  decision), so it is a computed check and not a syntactic description;
* `clsTL` (`tlDecide_total`), `clsTLR` (**`tlChain_total`**);
* `clsNP` (`npCore_total`), `clsNPR` (**`npChain_total`**);
* `clsLam` (**`lamDecide_total`**): `Uni.lamDecide` (`Mixed/LamTower.lean`), towers of height one
  or two over `ℚ(log c)(x)`;
* `clsHexp` (**`hexpDecide_total`**, `Mixed/UnifiedHexp.lean`), `clsEH` (**`ehDecide_total`**,
  `Mixed/UnifiedTrigHexp.lean`);
* `clsEigSum` (**`uDecideEigSum_total`**): the checks of `Uni.uDecideEigSum`
  (`Mixed/EigSumUni189.lean`; they compute the reductions whose remainders are the decision).

Correctness is the existing `tqChain_ok`, `AT.asTqS_ok`, `AT.asMore_ok`, `tlChain_ok`,
`npChain_ok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ### `Tower.decideEL` answers when no term is free of the top exponential -/

namespace Tower

open Differential CPoly GenAnti

section DryEL

variable {R : Type} [Field R] [DecidableEq R] [HasNatTest R] [CPoly.HasRatRoots R]

/-- The check of `integrateEL` without its Risch equations: `D = c t₂ˢ` and the coefficient of
`t₂ˢ` in `A` is zero. -/
def integrateELC (Hn Hd : CPoly R) (A D : GPoly (GFrac (GFrac R))) : Bool :=
  match GPoly.trim (ops₂h Hn Hd) (GPoly.splitX (ops₂h Hn Hd) D).2 with
  | [_] => (ops₂h Hn Hd).isZero (A.getD (GPoly.splitX (ops₂h Hn Hd) D).1 (ops₂h Hn Hd).zero)
  | _ => false

lemma integrateEL_isSome (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ)
    (A D : GPoly (GFrac (GFrac R))) (h : integrateELC Hn Hd A D = true) :
    (integrateEL Hn Hd G k A D).isSome = true := by
  unfold integrateELC at h
  unfold integrateEL
  generalize GPoly.trim (ops₂h Hn Hd) (GPoly.splitX (ops₂h Hn Hd) D).2 = l at h ⊢
  rcases l with _ | ⟨c, _ | ⟨c', l⟩⟩
  · cases h
  · dsimp only at h ⊢
    split_ifs
    · rfl
    · rfl
  · cases h

/-- **The class check of `decideEL`**: the integrand is zero, or its denominator is a monomial
`c t₂ˢ` in the top exponential and its numerator has no term in `t₂ˢ`. -/
def decideELC (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ) (cs : ℕ → R) (e : ME) : Bool :=
  GPoly.isZero ((ops₁g R).monomial (hexpW Hn Hd))
      (e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
        (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs)).2 ||
    integrateELC Hn Hd
      (e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
        (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs)).1
      (e.comp (((ops₁g R).monomial (hexpW Hn Hd)).monomial [(ops₂h Hn Hd).zero, gCodeEL G k])
        (atom3 ((ops₁g R).monomial (hexpW Hn Hd)) cs)).2

/-- **`decideEL` answers on its class check.** -/
theorem decideEL_isSome (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ) (cs : ℕ → R) (e : ME)
    (h : decideELC Hn Hd G k cs e = true) : (decideEL Hn Hd G k cs e).isSome = true := by
  unfold decideELC at h
  unfold decideEL
  rw [Bool.or_eq_true] at h
  split_ifs with hz
  · rfl
  · rcases h with h | h
    · exact absurd h hz
    · exact integrateEL_isSome _ _ _ _ _ _ h

end DryEL

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

open CX

/-! ### Transfer of answers through `bind`, `map`, `firstAns` -/

lemma some_bind {α : Type} {o : Option α} {f g : α → Option Bool}
    (h : ∀ a, (f a).isSome = true → (g a).isSome = true) (he : (o.bind f).isSome = true) :
    (o.bind g).isSome = true := by
  cases o with
  | none => cases he
  | some a => exact h a he

lemma some_map {α : Type} {o : Option α} {f g : α → Bool} (he : (o.map f).isSome = true) :
    (o.map g).isSome = true := by
  cases o with
  | none => cases he
  | some a => rfl

lemma firstAns_isSome : ∀ l : List (Option Bool), (∃ o ∈ l, o.isSome = true) →
    (firstAns l).isSome = true
  | [], h => by
    obtain ⟨o, ho, -⟩ := h
    cases ho
  | some b :: l, _ => rfl
  | none :: l, h => by
    obtain ⟨o, ho, hs⟩ := h
    rcases List.mem_cons.mp ho with rfl | ho
    · cases hs
    · exact firstAns_isSome l ⟨o, ho, hs⟩

/-! ### The dry functions: the readings and the certificate checks, the decision left out -/

/-- The checks of `tqFor1`. -/
def tqFor1C (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b).bind fun r ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            if tqEtaChk (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).1
                (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).2
                (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) &&
              (tqSp1 (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2))).certs then
              (toMEθ UT.kap (.exp av) (.exp b) (tqAT ak) e).map fun _ ↦ true
            else none
        | _ => none
    else none
  else none

/-- The checks of `tqFor2`. -/
def tqFor2C (av b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b₁, .exp b₂] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b₁).bind fun r₁ ↦
      (linXR fIae UT.kap (.exp av) b₂).bind fun r₂ ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun _ ↦
            let G₁ := tqRed (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2)
            let G₂ := tqRed (tqEtaN α r₂.1 r₂.2.1 r₂.2.2) (tqEtaD α r₂.2.2)
            let sp : Tower.Tower3Spec (NFC.NF fIae) := .hexpHexp G₁.1 G₁.2
              (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
              (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2))
            if tqEtaChk G₁.1 G₁.2 (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2) &&
                tqEtaChk G₂.1 G₂.2 (tqEtaN α r₂.1 r₂.2.1 r₂.2.2) (tqEtaD α r₂.2.2) &&
                sp.certs then
              (toMEvN UT.kap (.exp av) (.exp b₁) (.exp b₂) e).map fun _ ↦ true
            else none
        | _ => none
    else none
  else none

/-- The checks of `tqFor0`. -/
def tqFor0C (b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp b₁, .exp b₂] then
      (ratKx fIae UT.kap b₁).bind fun r₁ ↦
      (ratKx fIae UT.kap b₂).bind fun r₂ ↦
        let G₁ := tqRed (tqEtaN0 r₁.1 r₁.2) (CPoly.mul r₁.2 r₁.2)
        let G₂ := tqRed (tqEtaN0 r₂.1 r₂.2) (CPoly.mul r₂.2 r₂.2)
        let sp : Tower.Tower3Spec (NFC.NF fIae) := .hexpHexp G₁.1 G₁.2
          (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) G₂.1 G₂.2
          (CPoly.findMu (CPoly.simplePart G₂.2) (CPoly.residuePolyW G₂.1 G₂.2))
        if tqEtaChk G₁.1 G₁.2 (tqEtaN0 r₁.1 r₁.2) (CPoly.mul r₁.2 r₁.2) &&
            tqEtaChk G₂.1 G₂.2 (tqEtaN0 r₂.1 r₂.2) (CPoly.mul r₂.2 r₂.2) && sp.certs then
          (toMEk2 UT.kap (.exp b₁) (.exp b₂) e).map fun _ ↦ true
        else none
    else none
  else none

/-- The checks of `TQP.tqFor1P`. -/
def tqFor1PC (av b e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b).bind fun r ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            if tqEtaChk (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).1
                (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2)).2
                (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2) &&
              (TQP.tqSpP (tqRed (tqEtaN α r.1 r.2.1 r.2.2) (tqEtaD α r.2.2))).certs then
              (toMEθ UT.kap (.exp av) (.exp b) (tqAT ak) e).map fun _ ↦ true
            else none
        | _ => none
    else none
  else none

/-- The checks of `tlFor`: its readings and certificates, and the class check of `decideEL`. -/
def tlForC (av b₁ b₂ e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp av, .exp b₁, .exp b₂] then
      (polyK fIae UT.kap av).bind fun pv ↦
      (linXR fIae UT.kap (.exp av) b₁).bind fun r₁ ↦
      (toMEvN UT.kap (.exp av) (.exp b₁) (.exp b₁) b₂).bind fun tA ↦
        match trim pv with
        | [_, α] =>
          (tqAlpha fIae α).bind fun ak ↦
            let G₁ := tqRed (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2)
            (tlArg G₁.1 G₁.2 (fun _ ↦ NFC.mk fIae [0, 1]) tA).bind fun gk ↦
            if tqEtaChk G₁.1 G₁.2 (tqEtaN α r₁.1 r₁.2.1 r₁.2.2) (tqEtaD α r₁.2.2) &&
                Tower.hexpCerts G₁.1 G₁.2
                  (CPoly.findMu (CPoly.simplePart G₁.2) (CPoly.residuePolyW G₁.1 G₁.2)) &&
                Tower.elCerts gk.1 gk.2 &&
                Tower.elArgChk G₁.1 G₁.2 (fun _ ↦ NFC.mk fIae [0, 1]) tA gk.1 gk.2 then
              (toMEvN UT.kap (.exp av) (.exp b₁) (.exp b₂) e).bind fun t ↦
                if Tower.decideELC G₁.1 G₁.2 gk.1 gk.2 (fun _ ↦ NFC.mk fIae [0, 1])
                    (ME.mul (ME.inv (ME.mul (tqAT ak) (ME.atom 0))) t) then some true else none
            else none
        | _ => none
    else none
  else none

/-! ### The deciders answer when the dry functions do -/

theorem tqFor1_isSome (av b e : UE) (h : (tqFor1C av b e).isSome = true) :
    (tqFor1 av b e).isSome = true := by
  unfold tqFor1C at h
  unfold tqFor1
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  by_cases hn : nodesIn e [UT.kap, .exp av, .exp b] = true
  swap
  · rw [if_neg hn] at h
    cases h
  rw [if_pos hn] at h ⊢
  refine some_bind ?_ h
  clear h
  intro pv h
  refine some_bind ?_ h
  clear h
  intro r h
  try dsimp only at h ⊢
  generalize trim pv = l at h ⊢
  rcases l with _ | ⟨c0, _ | ⟨α, _ | ⟨c2, l⟩⟩⟩
  · cases h
  · cases h
  · dsimp only at h ⊢
    refine some_bind ?_ h
    clear h
    intro ak h
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · exact some_map h
    · cases h
  · cases h

theorem tqFor2_isSome (av b₁ b₂ e : UE) (h : (tqFor2C av b₁ b₂ e).isSome = true) :
    (tqFor2 av b₁ b₂ e).isSome = true := by
  unfold tqFor2C at h
  unfold tqFor2
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  by_cases hn : nodesIn e [UT.kap, .exp av, .exp b₁, .exp b₂] = true
  swap
  · rw [if_neg hn] at h
    cases h
  rw [if_pos hn] at h ⊢
  refine some_bind ?_ h
  clear h
  intro pv h
  refine some_bind ?_ h
  clear h
  intro r₁ h
  refine some_bind ?_ h
  clear h
  intro r₂ h
  try dsimp only at h ⊢
  generalize trim pv = l at h ⊢
  rcases l with _ | ⟨c0, _ | ⟨α, _ | ⟨c2, l⟩⟩⟩
  · cases h
  · cases h
  · dsimp only at h ⊢
    refine some_bind ?_ h
    clear h
    intro ak h
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · exact some_map h
    · cases h
  · cases h

theorem tqFor0_isSome (b₁ b₂ e : UE) (h : (tqFor0C b₁ b₂ e).isSome = true) :
    (tqFor0 b₁ b₂ e).isSome = true := by
  unfold tqFor0C at h
  unfold tqFor0
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  by_cases hn : nodesIn e [UT.kap, .exp b₁, .exp b₂] = true
  swap
  · rw [if_neg hn] at h
    cases h
  rw [if_pos hn] at h ⊢
  refine some_bind ?_ h
  clear h
  intro r₁ h
  refine some_bind ?_ h
  clear h
  intro r₂ h
  try dsimp only at h ⊢
  split_ifs at h ⊢
  · exact some_map h
  · cases h

theorem tqFor1P_isSome (av b e : UE) (h : (tqFor1PC av b e).isSome = true) :
    (TQP.tqFor1P av b e).isSome = true := by
  unfold tqFor1PC at h
  unfold TQP.tqFor1P
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  by_cases hn : nodesIn e [UT.kap, .exp av, .exp b] = true
  swap
  · rw [if_neg hn] at h
    cases h
  rw [if_pos hn] at h ⊢
  refine some_bind ?_ h
  clear h
  intro pv h
  refine some_bind ?_ h
  clear h
  intro r h
  try dsimp only at h ⊢
  generalize trim pv = l at h ⊢
  rcases l with _ | ⟨c0, _ | ⟨α, _ | ⟨c2, l⟩⟩⟩
  · cases h
  · cases h
  · dsimp only at h ⊢
    refine some_bind ?_ h
    clear h
    intro ak h
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · exact some_map h
    · cases h
  · cases h

theorem tlFor_isSome (av b₁ b₂ e : UE) (h : (tlForC av b₁ b₂ e).isSome = true) :
    (tlFor av b₁ b₂ e).isSome = true := by
  unfold tlForC at h
  unfold tlFor
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  by_cases hn : nodesIn e [UT.kap, .exp av, .exp b₁, .exp b₂] = true
  swap
  · rw [if_neg hn] at h
    cases h
  rw [if_pos hn] at h ⊢
  refine some_bind ?_ h
  clear h
  intro pv h
  refine some_bind ?_ h
  clear h
  intro r₁ h
  refine some_bind ?_ h
  clear h
  intro tA h
  try dsimp only at h ⊢
  generalize trim pv = l at h ⊢
  rcases l with _ | ⟨c0, _ | ⟨α, _ | ⟨c2, l⟩⟩⟩
  · cases h
  · cases h
  · dsimp only at h ⊢
    refine some_bind ?_ h
    clear h
    intro ak h
    try dsimp only at h ⊢
    refine some_bind ?_ h
    clear h
    intro gk h
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · refine some_bind ?_ h
      clear h
      intro t h
      try dsimp only at h ⊢
      split_ifs at h with hd
      · exact Tower.decideEL_isSome _ _ _ _ _ _ hd
      · cases h
    · cases h
  · cases h

/-! ### `tqDecide`, `tqDecideP`, `tlDecide` on their classes -/

/-- **The class of `tqDecide`**: one of its orders of the exponential nodes passes the readings
and the certificate checks. -/
def clsTQ (e : UE) : Bool :=
  match expNodes e with
  | [.exp a, .exp b] =>
    (tqFor1C a b e).isSome || (tqFor1C b a e).isSome || (tqFor0C a b e).isSome
  | [.exp a, .exp b, .exp c] =>
    (tqFor2C a b c e).isSome || (tqFor2C b a c e).isSome || (tqFor2C c a b e).isSome
  | _ => false

theorem tqDecide_total (e : UE) (h : clsTQ e = true) : (tqDecide e).isSome = true := by
  unfold clsTQ at h
  unfold tqDecide
  split at h
  next a b heq =>
    simp only [heq]
    simp only [Bool.or_eq_true] at h
    refine firstAns_isSome _ ?_
    rcases h with (h | h) | h
    · exact ⟨_, List.mem_cons_self .., tqFor1_isSome _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), tqFor1_isSome _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        tqFor0_isSome _ _ _ h⟩
  next a b c heq =>
    simp only [heq]
    simp only [Bool.or_eq_true] at h
    refine firstAns_isSome _ ?_
    rcases h with (h | h) | h
    · exact ⟨_, List.mem_cons_self .., tqFor2_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), tqFor2_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        tqFor2_isSome _ _ _ _ h⟩
  next => cases h

/-- **The class of `TQP.tqDecideP`.** -/
def clsTQP (e : UE) : Bool :=
  match expNodes e with
  | [.exp a, .exp b] => (tqFor1PC a b e).isSome || (tqFor1PC b a e).isSome
  | _ => false

theorem tqDecideP_total (e : UE) (h : clsTQP e = true) : (TQP.tqDecideP e).isSome = true := by
  unfold clsTQP at h
  unfold TQP.tqDecideP
  split at h
  next a b heq =>
    simp only [heq]
    simp only [Bool.or_eq_true] at h
    refine firstAns_isSome _ ?_
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self .., tqFor1P_isSome _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), tqFor1P_isSome _ _ _ h⟩
  next => cases h

/-- **The class of `tlDecide`**: one of the six orders of the three exponential nodes passes the
readings, the certificates and the class check of `decideEL`. -/
def clsTL (e : UE) : Bool :=
  match expNodes e with
  | [.exp a, .exp b, .exp c] =>
    (tlForC a b c e).isSome || (tlForC a c b e).isSome || (tlForC b a c e).isSome ||
      (tlForC b c a e).isSome || (tlForC c a b e).isSome || (tlForC c b a e).isSome
  | _ => false

theorem tlDecide_total (e : UE) (h : clsTL e = true) : (tlDecide e).isSome = true := by
  unfold clsTL at h
  unfold tlDecide
  split at h
  next a b c heq =>
    simp only [heq]
    simp only [Bool.or_eq_true] at h
    refine firstAns_isSome _ ?_
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact ⟨_, List.mem_cons_self .., tlFor_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), tlFor_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        tlFor_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))), tlFor_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), tlFor_isSome _ _ _ _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))),
        tlFor_isSome _ _ _ _ h⟩
  next => cases h

/-! ### The readings of the chains -/

lemma mono_id : Mono (fun D ↦ D) := fun _ _ hd ↦ hd

lemma mono_rtG (k : ℕ) : Mono (fun D ↦ uDecideRtG D k) := by
  intro D₁ D₂ hd e he
  try dsimp only at he ⊢
  unfold uDecideRtG at he ⊢
  refine some_bind ?_ he
  intro e' h
  split_ifs at h ⊢
  · exact hd _ h
  · cases h

/-- **The readings of `tqChain`**: as it is, in `u = log x` or `v = exp x` (`twBase`), in
`w = root(x, k)` (`uDecideRtG`), and in `w` then `twBase`. -/
def tqRd (D : UE → Option Bool) (e : UE) : Option Bool :=
  (((D e).orElse fun _ ↦ twBase D e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG D k e) (tqRootKs e)).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (twBase D) k e) (tqRootKs e)

lemma tqChain_eq (e : UE) : tqChain e = tqRd tqDecide e := rfl

/-- **`tqRd` answers wherever its decider does.** -/
lemma mono_tqRd : Mono tqRd :=
  mono_or (mono_or (mono_or mono_id mono_twBase)
    (mono_first (fun k D ↦ uDecideRtG D k) mono_rtG tqRootKs))
    (mono_first (fun k D ↦ uDecideRtG (twBase D) k)
      (fun k D₁ D₂ hd ↦ mono_rtG k _ _ (mono_twBase D₁ D₂ hd)) tqRootKs)

/-- **The class of `tqChain`**: `clsTQ` after one of the readings of `tqRd`. -/
def clsTQR (e : UE) : Bool := clsOf tqRd clsTQ e

/-- **`tqChain` is total on its class.** -/
theorem tqChain_total (e : UE) (h : clsTQR e = true) : (tqChain e).isSome = true := by
  rw [tqChain_eq]
  exact clsOf_total mono_tqRd tqDecide_total e h

/-- The readings of `tlChain`. -/
def tlRd (D : UE → Option Bool) (e : UE) : Option Bool :=
  (D e).orElse fun _ ↦ twBase D e

lemma tlChain_eq (e : UE) : tlChain e = tlRd tlDecide e := rfl

lemma mono_tlRd : Mono tlRd := mono_or mono_id mono_twBase

/-- **The class of `tlChain`.** -/
def clsTLR (e : UE) : Bool := clsOf tlRd clsTL e

/-- **`tlChain` is total on its class.** -/
theorem tlChain_total (e : UE) (h : clsTLR e = true) : (tlChain e).isSome = true := by
  rw [tlChain_eq]
  exact clsOf_total mono_tlRd tlDecide_total e h

/-! ### Arcsines: the reading in `u = asin L`, then through `T = exp(i u)` -/

lemma aDecA_dom {T₁ T₂ : TE → Option Bool}
    (hT : ∀ t, (T₁ t).isSome = true → (T₂ t).isSome = true) (e : UE)
    (he : (AT.aDecA T₁ e).isSome = true) : (AT.aDecA T₂ e).isSome = true := by
  unfold AT.aDecA at he ⊢
  refine dom_findSome _ (fun r h ↦ ?_) he
  try dsimp only at h ⊢
  split_ifs at h ⊢
  · exact hT _ h
  · cases h

/-- **`AT.asTrig` answers wherever its decider does.** -/
lemma mono_asTrig : Mono AT.asTrig := by
  intro D₁ D₂ hd e he
  unfold AT.asTrig at he ⊢
  refine aDecA_dom (fun t h ↦ ?_) e he
  unfold AT.teExp at h ⊢
  split_ifs at h ⊢
  · exact hd _ h
  · cases h

lemma sgnTry_dom (D : UE → Option Bool) (e : UE) (h : (D e).isSome = true) :
    (AT.sgnTry D e).isSome = true := by
  unfold AT.sgnTry
  exact isSome_orElse_left h

/-- **The class of `AT.asTqS`**: the reading in `u = asin L` and through `T = exp(i u)`, the
expression read in `clsTQR`. -/
def clsAsTq (e : UE) : Bool := clsOf AT.asTrig clsTQR e

/-- **`AT.asTqS` is total on its class.** -/
theorem asTqS_total (e : UE) (h : clsAsTq e = true) : (AT.asTqS e).isSome = true :=
  sgnTry_dom _ e (clsOf_total mono_asTrig tqChain_total e h)

lemma mono_ibpX (P : UE → Option (UE × UE × ℕ)) : Mono (IB.ibpX P) := by
  intro D₁ D₂ hd e he
  unfold IB.ibpX at he ⊢
  generalize IB.ibpRed P 4 e = o at he ⊢
  rcases o with _ | e'
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · cases he
    · exact hd _ he

/-- The class of `AT.asMoreD`: `clsTQP`, or the integration by parts of `IB.PR.prop` (run and
checked exactly; no decision) followed by `clsTQR`. -/
def clsAsMoreD (e : UE) : Bool := clsTQP e || clsOf (IB.ibpX IB.PR.prop) clsTQR e

lemma asMoreD_total (e : UE) (h : clsAsMoreD e = true) : (AT.asMoreD e).isSome = true := by
  unfold clsAsMoreD at h
  unfold AT.asMoreD
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact isSome_orElse_left (tqDecideP_total e h)
  · exact isSome_orElse_right (clsOf_total (mono_ibpX _) tqChain_total e h)

/-- **The class of `AT.asMore`.** -/
def clsAsMore (e : UE) : Bool := clsOf AT.asTrig clsAsMoreD e

/-- **`AT.asMore` is total on its class.** -/
theorem asMore_total (e : UE) (h : clsAsMore e = true) : (AT.asMore e).isSome = true :=
  sgnTry_dom _ e (clsOf_total mono_asTrig asMoreD_total e h)

/-! ### Towers of logarithms and arctangents: `npChain` -/

section NP

open Tower.PrimN Tower.NestR

/-- The checks of `npDecideN`: the readings and the certificates, the decision left out. -/
def npDecideNC (nodes : List UE) (e : UE) : Option Bool :=
  if nodes.length ≤ npMax && nodes.all (fun s ↦ (npArg s).isSome) then
    let n := nodes.length
    let ηs := npLook (npEtaL nodes n)
    if nodesIn e nodes && npArgsOK ηs nodes && nestCert ηs n then
      (npComp ηs nodes n e).map fun _ ↦ true
    else none
  else none

theorem npDecideN_isSome (nodes : List UE) (e : UE) (h : (npDecideNC nodes e).isSome = true) :
    (npDecideN nodes e).isSome = true := by
  unfold npDecideNC at h
  unfold npDecideN
  split_ifs at h ⊢
  · dsimp only at h ⊢
    split_ifs at h ⊢
    · exact some_map h
    · cases h
  · cases h

/-- **The class of `npCore`**: the nodes, in the order of the expression, are a tower of
logarithms and arctangents that passes its certificates. -/
def clsNP (e : UE) : Bool := (npDecideNC e.nodes.eraseDups e).isSome

theorem npCore_total (e : UE) (h : clsNP e = true) : (npCore e).isSome = true :=
  npDecideN_isSome _ e h

/-- The readings of `npChain`. -/
def npRd (D : UE → Option Bool) (e : UE) : Option Bool :=
  (((D e).orElse fun _ ↦ twrRead D e).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG D k e) (rpRootKs e)).orElse fun _ ↦
    twFirst (fun k ↦ uDecideRtG (twrRead D) k e) (rpRootKs e)

lemma npChain_eq (e : UE) : npChain e = npRd npCore e := rfl

lemma mono_npRd : Mono npRd :=
  mono_or (mono_or (mono_or mono_id mono_twrRead)
    (mono_first (fun k D ↦ uDecideRtG D k) mono_rtG rpRootKs))
    (mono_first (fun k D ↦ uDecideRtG (twrRead D) k)
      (fun k D₁ D₂ hd ↦ mono_rtG k _ _ (mono_twrRead D₁ D₂ hd)) rpRootKs)

/-- **The class of `npChain`.** -/
def clsNPR (e : UE) : Bool := clsOf npRd clsNP e

/-- **`npChain` is total on its class.** -/
theorem npChain_total (e : UE) (h : clsNPR e = true) : (npChain e).isSome = true := by
  rw [npChain_eq]
  exact clsOf_total mono_npRd npCore_total e h

end NP

/-! ### Sums of terms `R(x) · root(n, G)^e`: `uDecideEigSum` -/

section Eig

open EigU

/-- The checks of `eigSumDec` (the hypotheses of the eigenfunction theorem and the certificates
of the terms; they compute the reductions of the terms, whose remainders are the decision). -/
def eigSumDecC (n : ℕ) (G : CPoly ℚ) (ts : List (ℕ × CPoly ℚ × CPoly ℚ)) : Option Bool :=
  (mkData n G [1] [1]).bind fun d0 ↦
    let f : ℕ → Bool := fun j ↦ decide (j ≠ 0) && !isZero (coef j ts).1
    let td : ℕ → TD := fun j ↦ mkTerm d0.P d0.Θ j (coef j ts)
    if hypOK n G d0.P d0.Θ d0.fs && decide (2 ≤ (trim d0.P).length) &&
        ts.all (fun t ↦ decide (t.1 < n) && !isZero t.2.2) &&
        ((List.range n).filter f).all
          (fun j ↦ termOK n G d0.P d0.Θ d0.fs j (coef j ts) (td j))
    then some true else none

lemma eigSumDec_isSome (n : ℕ) (G : CPoly ℚ) (ts : List (ℕ × CPoly ℚ × CPoly ℚ))
    (h : (eigSumDecC n G ts).isSome = true) : (eigSumDec n G ts).isSome = true := by
  unfold eigSumDecC at h
  unfold eigSumDec
  refine some_bind ?_ h
  clear h
  intro d0 h
  try dsimp only at h ⊢
  split_ifs at h ⊢
  · rfl
  · cases h

/-- The checks of `uDecideEigSum`. -/
def uDecideEigSumC (e : UE) : Option Bool :=
  match e.nodes.head? with
  | some (.root n g) =>
    if nodesIn e [.root n g] = true then
      (polyOf g).bind fun p ↦
        if isZero p || n == 0 then none
        else (readAll (n, g) (summands e)).bind fun ts ↦ eigSumDecC n p (ts.map (normT n p))
    else none
  | _ => none

/-- **The class of `uDecideEigSum`**: one radical `root(n, G)`, a sum of terms
`R(x) · root(n, G)^e`, and the checks of the eigenfunction theorem for sums. -/
def clsEigSum (e : UE) : Bool := (uDecideEigSumC e).isSome

/-- **`uDecideEigSum` is total on its class.** -/
theorem uDecideEigSum_total (e : UE) (h : clsEigSum e = true) :
    (uDecideEigSum e).isSome = true := by
  unfold clsEigSum uDecideEigSumC at h
  unfold uDecideEigSum
  generalize e.nodes.head? = o at h ⊢
  rcases o with _ | nd
  · cases h
  · cases nd <;> try (cases h)
    rename_i n g
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · refine some_bind ?_ h
      clear h
      intro p h
      try dsimp only at h ⊢
      split_ifs at h ⊢
      · cases h
      · refine some_bind ?_ h
        clear h
        intro ts h
        exact eigSumDec_isSome _ _ _ h
    · cases h

end Eig

/-! ### One constant logarithm `λ = log c`: `lamDecide` -/

section Lam

/-- The checks of `lamFor`: the readings and the certificates of the shape, the decision left
out. -/
def lamForC (c : ℚ) (sh : PKKShape) (e : UE) : Option Bool :=
  let rl : UE := .log (.cst c)
  let lam : QL := RFC.tvar
  match sh with
  | .one isA u =>
    (UE.frL rl lam u).bind fun w ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      if etaCOK isA w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r then
        (UE.toMEc (atomKK1 rl rl (primNodeNF isA u)) e).map fun _ ↦ true
      else none
  | .exp1 _ => none
  | .hexp1 arg =>
    (UE.frL rl lam arg).bind fun w ↦
      let η := etaExpR w
      let μ := Tower.hexpMuR η.1 η.2
      if etaExpOK w η && (Tower.Tower2Spec.hyperexp η.1 η.2 μ).certs then
        (UE.toMEc (atomKK1 rl rl (.exp arg : UE)) e).map fun _ ↦ true
      else none
  | .two isA₁ u₁ isA₂ u₂ =>
    (UE.frL rl lam u₁).bind fun w₁ ↦ (UE.frL rl lam u₂).bind fun w₂ ↦
      let η₁ := etaCR isA₁ w₁
      let η₂ := etaCR isA₂ w₂
      let I₁ := CPoly.integrateRational η₁.1 η₁.2
      let I₂ := CPoly.integrateRational η₂.1 η₂.2
      let sp := Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 I₁ I₂
      if etaCOK isA₁ w₁ η₁ && etaCOK isA₂ w₂ η₂ && sp.certs then
        (UE.toMEc (atomKK2 rl rl (primNodeNF isA₁ u₁) (primNodeNF isA₂ u₂)) e).map fun _ ↦ true
      else none
  | .ep isA u arg =>
    (UE.frL rl lam u).bind fun w ↦ (UE.polyL rl arg).bind fun a ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      let sp := Tower.Tower3Spec.expPrim η.1 η.2 Iη a
      if etaCOK isA w η && sp.certs then
        (UE.toMEc (atomKK2 rl rl (primNodeNF isA u) (.exp arg : UE)) e).map fun _ ↦ true
      else none
  | .exp2 _ _ => none
  | .hp isA u arg =>
    (UE.frL rl lam u).bind fun w₁ ↦ (UE.frL rl lam arg).bind fun w₂ ↦
      let η := etaCR isA w₁
      let Iη := CPoly.integrateRational η.1 η.2
      let G := etaExpR w₂
      let μ := Tower.hexpMuR G.1 G.2
      let sp := Tower.Tower3Spec.hexpPrim η.1 η.2 Iη G.1 G.2 μ
      if etaCOK isA w₁ η && etaExpOK w₂ G && sp.certs then
        (UE.toMEc (atomKK2 rl rl (primNodeNF isA u) (.exp arg : UE)) e).map fun _ ↦ true
      else none
  | .eh argH argE =>
    (UE.frL rl lam argH).bind fun w₁ ↦ (UE.polyL rl argE).bind fun a ↦
      let H := etaExpR w₁
      let μ := Tower.hexpMuR H.1 H.2
      let sp := Tower.Tower3Spec.expHexp H.1 H.2 μ a
      if etaExpOK w₁ H && sp.certs then
        (UE.toMEc (atomKK2 rl rl (.exp argH : UE) (.exp argE : UE)) e).map fun _ ↦ true
      else none

lemma lamFor_isSome (c : ℚ) (sh : PKKShape) (e : UE) (h : (lamForC c sh e).isSome = true) :
    (lamFor c sh e).isSome = true := by
  unfold lamForC at h
  unfold lamFor
  cases sh <;> dsimp only at h ⊢ <;>
    first
    | cases h
    | (refine some_bind ?_ h
       clear h
       intro w h
       try dsimp only at h ⊢
       split_ifs at h ⊢
       · exact some_map h
       · cases h)
    | (refine some_bind ?_ h
       clear h
       intro w h
       refine some_bind ?_ h
       clear h
       intro w₂ h
       try dsimp only at h ⊢
       split_ifs at h ⊢
       · exact some_map h
       · cases h)

/-- `lamDecide` with the decision of a shape as a parameter. -/
def lamDecideG (F : ℚ → PKKShape → UE → Option Bool) (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match ns.filterMap (fun s ↦ match s with
      | .log (.cst c) => some c
      | _ => none) with
  | [c] =>
    if c = 1 then none else
    let ts := ns.filter fun s ↦ !decide (s = .log (.cst c))
    (lamShapesOf ts).findSome? fun sh ↦
      if (sh.nodes.all fun s ↦ decide (s ∈ ts)) && (ts.all fun s ↦ decide (s ∈ sh.nodes))
      then F c sh e else none
  | _ => none

lemma lamDecide_eqG (e : UE) : lamDecide e = lamDecideG lamFor e := rfl

lemma lamDecideG_dom {F₁ F₂ : ℚ → PKKShape → UE → Option Bool}
    (hF : ∀ c sh e, (F₁ c sh e).isSome = true → (F₂ c sh e).isSome = true) (e : UE)
    (he : (lamDecideG F₁ e).isSome = true) : (lamDecideG F₂ e).isSome = true := by
  unfold lamDecideG at he ⊢
  dsimp only at he ⊢
  generalize List.filterMap _ e.nodes.eraseDups = L at he ⊢
  rcases L with _ | ⟨c, _ | ⟨c₂, L⟩⟩
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · cases he
    · refine dom_findSome _ (fun sh h1 ↦ ?_) he
      split_ifs at h1 ⊢
      · exact hF _ _ _ h1
      · cases h1
  · cases he

/-- **The class of `lamDecide`**: one constant logarithm node `log c`, `c ≠ 1`, at most two other
nodes, and a shape of tower over `ℚ(log c)(x)` whose readings and certificates pass. -/
def clsLam (e : UE) : Bool := (lamDecideG lamForC e).isSome

/-- **`lamDecide` is total on its class.** -/
theorem lamDecide_total (e : UE) (h : clsLam e = true) : (lamDecide e).isSome = true := by
  rw [lamDecide_eqG]
  exact lamDecideG_dom lamFor_isSome e h

end Lam

/-! ### A primitive and a hyperexponential over it (`hexpDecide`); `exp x`, a power and an
exponential of a polynomial in `exp x` (`ehDecide`) -/

section Hexp

/-- The checks of `runHexpPrim`. -/
def runHexpPrimC (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ) (e : UE) :
    Option Bool :=
  if nodesIn e [primNode isA u, .exp a] && primChk isA u En Ed && !isZero En && !isZero Ed then
    (linNode (primNode isA u) a).bind fun r ↦
      if hexpChk r.1 r.2 En Ed Gn Gd &&
          (Tower.Tower3Spec.hexpPrim En Ed (CPoly.integrateRational En Ed) Gn Gd μ).certs then
        (toMEnn (primNode isA u) (.exp a) e).map fun _ ↦ true
      else none
  else none

lemma runHexpPrim_isSome (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (a : UE) (Gn Gd μ : CPoly ℚ)
    (e : UE) (h : (runHexpPrimC isA u En Ed a Gn Gd μ e).isSome = true) :
    (runHexpPrim isA u En Ed a Gn Gd μ e).isSome = true := by
  unfold runHexpPrimC at h
  unfold runHexpPrim
  split_ifs at h ⊢
  · refine some_bind ?_ h
    clear h
    intro r h
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · exact some_map h
    · cases h
  · cases h

/-- The checks of `hexpTry`. -/
def hexpTryC (isA : Bool) (u a e : UE) : Option Bool :=
  (primEtaR isA u).bind fun η ↦
    (linNode (primNode isA u) a).bind fun r ↦
      let num := trim (CPoly.add (CPoly.smul r.1 η.1) (CPoly.mul (CPoly.deriv r.2) η.2))
      let g := gcdM num η.2
      let Gn := trim (divMod num g).1
      let Gd := trim (divMod η.2 g).1
      runHexpPrimC isA u η.1 η.2 a Gn Gd
        (CPoly.findMu (CPoly.simplePart Gd) (CPoly.residuePolyW Gn Gd)) e

lemma hexpTry_isSome (isA : Bool) (u a e : UE) (h : (hexpTryC isA u a e).isSome = true) :
    (hexpTry isA u a e).isSome = true := by
  unfold hexpTryC at h
  unfold hexpTry
  refine some_bind ?_ h
  clear h
  intro η h
  refine some_bind ?_ h
  clear h
  intro r h
  exact runHexpPrim_isSome _ _ _ _ _ _ _ _ _ h

/-- `hexpDecide` with the decision of a pair of nodes as a parameter. -/
def hexpDecideG (F : Bool → UE → UE → UE → Option Bool) (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun n ↦
    match n with
    | .exp a =>
      e.nodes.eraseDups.findSome? fun m ↦
        match m with
        | .atan u => F true u a e
        | .log u => F false u a e
        | _ => none
    | _ => none

lemma hexpDecide_eqG (e : UE) : hexpDecide e = hexpDecideG hexpTry e := rfl

lemma hexpDecideG_dom {F₁ F₂ : Bool → UE → UE → UE → Option Bool}
    (hF : ∀ b u a e, (F₁ b u a e).isSome = true → (F₂ b u a e).isSome = true) (e : UE)
    (he : (hexpDecideG F₁ e).isSome = true) : (hexpDecideG F₂ e).isSome = true := by
  unfold hexpDecideG at he ⊢
  refine dom_findSome _ (fun n ↦ ?_) he
  cases n <;> first
    | exact id
    | (intro h1
       refine dom_findSome _ (fun m ↦ ?_) h1
       cases m <;> first
         | exact id
         | exact hF _ _ _ _)

/-- **The class of `hexpDecide`**: a primitive `log u` or `atan u` and an exponential `exp a`,
`a` a combination of the primitive and a polynomial, whose readings and certificates pass. -/
def clsHexp (e : UE) : Bool := (hexpDecideG hexpTryC e).isSome

/-- **`hexpDecide` is total on its class.** -/
theorem hexpDecide_total (e : UE) (h : clsHexp e = true) : (hexpDecide e).isSome = true := by
  rw [hexpDecide_eqG]
  exact hexpDecideG_dom hexpTry_isSome e h

lemma hexpDecide_okX : UOK hexpDecide :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦ hexpDecide_spec e ans h hC x ρ hx hR hG

/-- The checks of `ehFor`. -/
def ehForC (a1 b : UE) (e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp .x, .exp a1, .exp b] then
      (polyK fIae UT.kap a1).bind fun p ↦
      (polyKv fIae UT.kap b).bind fun a ↦
        match trim p with
        | [_, c] =>
          if (Tower.Tower3Spec.expHexp [c] [0, 1] [-c, 1] a).certs then
            (toMEv UT.kap (.exp a1) (.exp b) e).map fun _ ↦ true
          else none
        | _ => none
    else none
  else none

lemma ehFor_isSome (a1 b e : UE) (h : (ehForC a1 b e).isSome = true) :
    (ehFor a1 b e).isSome = true := by
  unfold ehForC at h
  unfold ehFor
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  by_cases hn : nodesIn e [UT.kap, .exp .x, .exp a1, .exp b] = true
  swap
  · rw [if_neg hn] at h
    cases h
  rw [if_pos hn] at h ⊢
  refine some_bind ?_ h
  clear h
  intro p h
  refine some_bind ?_ h
  clear h
  intro a h
  try dsimp only at h ⊢
  generalize trim p = l at h ⊢
  rcases l with _ | ⟨c0, _ | ⟨c, _ | ⟨c2, l⟩⟩⟩
  · cases h
  · cases h
  · try dsimp only at h ⊢
    split_ifs at h ⊢
    · exact some_map h
    · cases h
  · cases h

/-- `ehDecide` with the decision of an order of the nodes as a parameter. -/
def ehDecideG (F : UE → UE → UE → Option Bool) (e : UE) : Option Bool :=
  match (expNodes e).filter (fun s ↦ decide (s ≠ UE.exp .x)) with
  | [.exp u, .exp w] => (F u w e).orElse fun _ ↦ F w u e
  | _ => none

lemma ehDecide_eqG (e : UE) : ehDecide e = ehDecideG ehFor e := rfl

lemma ehDecideG_dom {F₁ F₂ : UE → UE → UE → Option Bool}
    (hF : ∀ u w e, (F₁ u w e).isSome = true → (F₂ u w e).isSome = true) (e : UE)
    (he : (ehDecideG F₁ e).isSome = true) : (ehDecideG F₂ e).isSome = true := by
  unfold ehDecideG at he ⊢
  generalize List.filter _ (expNodes e) = L at he ⊢
  split at he
  next u w => exact dom_orElse (hF _ _ _) (hF _ _ _) he
  next => cases he

/-- **The class of `ehDecide`**: the nodes are `i`, `exp x`, `exp(c₀ + c x)` and `exp(a(exp x))`,
and the certificates of the tower pass. -/
def clsEH (e : UE) : Bool := (ehDecideG ehForC e).isSome

/-- **`ehDecide` is total on its class.** -/
theorem ehDecide_total (e : UE) (h : clsEH e = true) : (ehDecide e).isSome = true := by
  rw [ehDecide_eqG]
  exact ehDecideG_dom ehFor_isSome e h

end Hexp

end Uni
