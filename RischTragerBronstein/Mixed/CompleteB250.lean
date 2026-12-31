import RischTragerBronstein.Mixed.CompleteXR
import RischTragerBronstein.Mixed.UnifiedExpSumBase2

/-!
# (a250) A class on which `xbDecideC2` is total: sums of exponentials over `ℚ(i)(x)(eˣ)`

`Uni.xbDecideC2` (`Mixed/UnifiedExpSumBase2.lean`; in the tool `tDecideXBC2 = runTrigN
xbDecideC2`: `x cos(eˣ) cos x`) decides a Laurent polynomial in exponentials `exp(i rⱼ)`,
`rⱼ ∈ ℚ[x, v]`, over `ℚ(i)(x)(v)`, `v = exp a₁`, term by term (`decTB2`), and answers from the
decisions of the terms (`clsAnsB`): *elementary* when every term is, *not elementary* when a term
of non-zero character is not while the other terms of its character are; otherwise nothing.

As for `xpDecide` (`Mixed/CompleteXP.lean`), the class is the set of inputs on which neither gap
can occur. `clsXB2 e`: the checks of `xbForC2`, and for every term `s` of the grouped expansion

* the checks of its decision by `decTB` pass (`decTBC`: the same text with the decisions
  `Tower.decide3`, `Tower.decideExp` left out). The term deciders `qDec`, `vDec` that `decTB2`
  tries after `decTB` are not in the class: `vDec` solves equations that may fail;
* if its character is certified non-zero (`chZero = some false`): every other term has another
  character (`otherChB`);
* otherwise (character zero): its decision is *elementary*. As in `clsXP`, this clause runs the
  decider on these terms.

**`xbDecideC2_total`**: `clsXB2 e = true → (xbDecideC2 e).isSome = true`. Correctness is the
existing `xbDecideC2_ok`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

open CX

lemma xb_bind {α : Type} {o : Option α} {f g : α → Option Bool}
    (h : ∀ a, (f a).isSome = true → (g a).isSome = true) (he : (o.bind f).isSome = true) :
    (o.bind g).isSome = true := by
  cases o with
  | none => cases he
  | some a => exact h a he

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The checks of `termDecA`. -/
def termDecAC (p : CPoly (NFC.NF f)) (tAs : List ME) (v : List ℤ) : Option Bool :=
  (Tower.argCode p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs v)).bind fun a ↦
    if (Tower.Tower3Spec.expArgExp p a).certs then some true else none

/-- The checks of `termDecE`. -/
def termDecEC (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f)))) (v : List ℤ) :
    Option Bool :=
  (qcombO ps v).bind fun q ↦
    if (Tower.Tower3Spec.expExp p q).certs then some true else none

/-- The checks of `termDecG`. -/
def termDecGC (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f)))) (tAs : List ME)
    (v : List ℤ) : Option Bool :=
  (termDecAC f p tAs v).orElse fun _ ↦ termDecEC f p ps v

/-- The checks of `termDecX`. -/
def termDecXC (ps : List (Option (CPoly (NFC.NF f)))) (s : XT) : Option Bool :=
  (toMEc s.2).bind fun t ↦ (qcombO ps s.1).bind fun q ↦
    if trim (CPoly.deriv q) = [] then none else some true

/-- The checks of `termDecB`. -/
def termDecBC (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (s : XT) : Option Bool :=
  ((toMEb base s.2).bind fun t ↦ termDecGC f p ps tAs s.1).orElse fun _ ↦ termDecXC f ps s

/-- The checks of `zDecB`. -/
def zDecBC (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (c : UE) : Option Bool :=
  (toMEb base c).bind fun t ↦ (units tAs.length).findSome? fun u ↦ termDecGC f p ps tAs u

/-- **The checks of `decTB`**: its readings and certificates, the decisions left out. -/
def decTBC (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (s : XT) : Option Bool :=
  (Tower.chZero p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs s.1)).bind fun z ↦
    if z then zDecBC f base p ps tAs s.2 else termDecBC f base p ps tAs s

lemma termDecA_isSome (p : CPoly (NFC.NF f)) (tAs : List ME) (v : List ℤ) (t : ME)
    (h : (termDecAC f p tAs v).isSome = true) : (termDecA f p tAs v t).isSome = true := by
  unfold termDecAC at h
  unfold termDecA
  refine xb_bind ?_ h
  intro a h
  split_ifs at h ⊢
  · rfl
  · cases h

lemma termDecE_isSome (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (v : List ℤ) (t : ME) (h : (termDecEC f p ps v).isSome = true) :
    (termDecE f p ps v t).isSome = true := by
  unfold termDecEC at h
  unfold termDecE
  refine xb_bind ?_ h
  intro q h
  split_ifs at h ⊢
  · rfl
  · cases h

lemma termDecG_isSome (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (v : List ℤ) (t : ME) (h : (termDecGC f p ps tAs v).isSome = true) :
    (termDecG f p ps tAs v t).isSome = true := by
  unfold termDecGC at h
  unfold termDecG
  exact dom_orElse (termDecA_isSome f p tAs v t) (termDecE_isSome f p ps v t) h

lemma termDecX_isSome (ps : List (Option (CPoly (NFC.NF f)))) (s : XT)
    (h : (termDecXC f ps s).isSome = true) : (termDecX f ps s).isSome = true := by
  unfold termDecXC at h
  unfold termDecX
  refine xb_bind ?_ h
  intro t h
  refine xb_bind ?_ h
  intro q h
  split_ifs at h ⊢
  · cases h
  · rfl

lemma termDecB_isSome (base : UE) (p : CPoly (NFC.NF f))
    (ps : List (Option (CPoly (NFC.NF f)))) (tAs : List ME) (s : XT)
    (h : (termDecBC f base p ps tAs s).isSome = true) :
    (termDecB f base p ps tAs s).isSome = true := by
  unfold termDecBC at h
  unfold termDecB
  exact dom_orElse (xb_bind fun t ht ↦ termDecG_isSome f p ps tAs s.1 _ ht)
    (termDecX_isSome f ps s) h

lemma zDecB_isSome (base : UE) (p : CPoly (NFC.NF f))
    (ps : List (Option (CPoly (NFC.NF f)))) (tAs : List ME) (c : UE)
    (h : (zDecBC f base p ps tAs c).isSome = true) :
    (zDecB f base p ps tAs c).isSome = true := by
  unfold zDecBC at h
  unfold zDecB
  refine xb_bind ?_ h
  intro t h
  exact dom_findSome _ (fun u hu ↦ termDecG_isSome f p ps tAs u t hu) h

lemma decTB_isSome (base : UE) (p : CPoly (NFC.NF f))
    (ps : List (Option (CPoly (NFC.NF f)))) (tAs : List ME) (s : XT)
    (h : (decTBC f base p ps tAs s).isSome = true) :
    (decTB f base p ps tAs s).isSome = true := by
  unfold decTBC at h
  unfold decTB
  refine xb_bind ?_ h
  intro z h
  split_ifs at h ⊢
  · exact zDecB_isSome f base p ps tAs s.2 h
  · exact termDecB_isSome f base p ps tAs s h

lemma decTB2_isSome_of_decTB (base : UE) (p : CPoly (NFC.NF f))
    (ps : List (Option (CPoly (NFC.NF f)))) (tAs : List ME) (ns : List UE) (s : XT)
    (h : (decTB f base p ps tAs s).isSome = true) :
    (decTB2 f base p ps tAs ns s).isSome = true := by
  unfold decTB2
  split
  · rfl
  · split
    · rfl
    · simp_all

/-- **The checks of one term**: those of `decTB`; alone with its character when that is
certified non-zero; decided *elementary* otherwise. -/
def xbTermOK (base : UE) (p : CPoly (NFC.NF f)) (ps : List (Option (CPoly (NFC.NF f))))
    (tAs : List ME) (ns : List UE) (L : List XT) (s : XT) : Bool :=
  (decTBC f base p ps tAs s).isSome &&
    (if Tower.chZero p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs s.1) == some false then
      L.all fun t ↦ otherChB f p tAs s t
    else decTB2 f base p ps tAs ns s == some true)

/-- **`clsAnsB` answers** when every term is decided and every term either is alone with a
certified non-zero character or is elementary. -/
lemma clsAnsB_isSome (p : CPoly (NFC.NF f)) (tAs : List ME) (D : XT → Option Bool)
    (L : List XT)
    (hall : ∀ s ∈ L, (D s).isSome = true ∧
      (if Tower.chZero p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs s.1) == some false then
        L.all fun t ↦ otherChB f p tAs s t
      else D s == some true) = true) :
    (clsAnsB f p tAs (L.map fun s ↦ (s, D s))).isSome = true := by
  unfold clsAnsB
  have h1 : ((L.map fun s ↦ (s, D s)).all fun sd ↦ sd.2.isSome) = true := by
    rw [List.all_eq_true]
    intro sd hsd
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    exact (hall s hs).1
  rw [if_pos h1]
  by_cases h2 : ((L.map fun s ↦ (s, D s)).all fun sd ↦ sd.2 == some true) = true
  · rw [if_pos h2]
    rfl
  · rw [if_neg h2]
    have hex : ∃ s ∈ L, D s = some false := by
      by_contra hne
      apply h2
      rw [List.all_eq_true]
      intro sd hsd
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
      have hsome := (hall s hs).1
      rcases hD : D s with _ | b
      · rw [hD] at hsome
        cases hsome
      · cases b
        · exact absurd ⟨s, hs, hD⟩ hne
        · rfl
    obtain ⟨s, hs, hsf⟩ := hex
    have hc := (hall s hs).2
    by_cases hz : (Tower.chZero p (fun _ ↦ NFC.mk f [0, 1]) (ctree tAs s.1) == some false) = true
    · rw [if_pos hz] at hc
      rw [if_pos]
      · rfl
      · rw [List.any_eq_true]
        refine ⟨(s, D s), List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
        simp only [Bool.and_eq_true]
        refine ⟨⟨by rw [hsf]; rfl, hz⟩, ?_⟩
        rw [List.all_eq_true]
        intro td htd
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htd
        rw [Bool.or_eq_true]
        exact Or.inl (List.all_eq_true.mp hc t ht)
    · rw [if_neg hz, hsf] at hc
      exact absurd hc (by decide)

end Dec

/-- The checks of `xbForC2` and of its terms (`xbTermOK`). -/
def xbForC2C (a1 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = UE.exp a1) ||
          decide (s ∈ xbNs a1 e)) &&
        decide (UT.kap ∈ e.nodes) && decide (UE.exp a1 ∈ e.nodes) &&
        (xbNs a1 e).all (gateN (.exp a1)) && kfreeP .x a1 then
      (polyK fIae UT.kap a1).bind fun p ↦
        if isZero (CPoly.deriv p) then none
        else
          (argTrees (.exp a1) (xbNs a1 e)).bind fun tAs ↦
            (xparB (.exp a1) (xbNs a1 e) e).bind fun l ↦
              if (grpX l).all (fun s ↦ xbTermOK fIae (.exp a1) p (polysO fIae (xbNs a1 e)) tAs
                  (xbNs a1 e) (grpX l) s) then some true else none
    else none
  else none

theorem xbForC2_isSome (a1 e : UE) (h : (xbForC2C a1 e).isSome = true) :
    (xbForC2 a1 e).isSome = true := by
  unfold xbForC2C at h
  unfold xbForC2
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  split_ifs at h ⊢
  · refine xb_bind ?_ h
    clear h
    intro p h
    try dsimp only at h ⊢
    split_ifs at h ⊢
    · cases h
    · refine xb_bind ?_ h
      clear h
      intro tAs h
      refine xb_bind ?_ h
      clear h
      intro l h
      try dsimp only at h ⊢
      split_ifs at h with hall
      · refine clsAnsB_isSome fIae p tAs _ (grpX l) ?_
        intro s hs
        have hs' := List.all_eq_true.mp hall s hs
        unfold xbTermOK at hs'
        rw [Bool.and_eq_true] at hs'
        exact ⟨decTB2_isSome_of_decTB fIae _ p _ tAs _ s (decTB_isSome fIae _ p _ tAs s hs'.1),
          hs'.2⟩
      · cases h
  · cases h

/-- **The class of `xbDecideC2`** (see the head of the file). -/
def clsXB2 (e : UE) : Bool :=
  match baseNodes e with
  | [.exp a1] => (xbForC2C a1 e).isSome
  | _ => false

/-- **`xbDecideC2` is total on its class.** -/
theorem xbDecideC2_total (e : UE) (h : clsXB2 e = true) : (xbDecideC2 e).isSome = true := by
  unfold clsXB2 at h
  unfold xbDecideC2
  split at h
  next a1 heq =>
    simp only [heq]
    exact xbForC2_isSome a1 e h
  next => cases h

end Uni
