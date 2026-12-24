import RischTragerBronstein.Mixed.UnifiedExpPolySum

/-!
# Sums of exponentials of polynomials over `ℚ(i)`: the class on which `xpDecide` is total

`Uni.xpDecide` (`Mixed/UnifiedExpPolySum.lean`) decides a Laurent polynomial in exponentials
`exp(pⱼ)`, `pⱼ ∈ ℚ(i)[x]`, with coefficients in `ℚ(i)(x)` term by term: *elementary* when every
term is, *not elementary* when a term alone with its character is not, and **no answer** when a
term that is not elementary shares its character `(∑ vⱼ pⱼ)′` with another term (their monomials
differ by a constant factor that the nodes do not determine) or has the character zero.

This file states the class of the inputs on which neither case can occur, as a check on the
expression (`clsXP`), and proves **`xpDecide_total`**: `clsXP e = true → (xpDecide e).isSome`.

`clsXP e`: the checks of `xpDecide` (`i² + 1` irreducible, the nodes are `i` and exponentials,
`polys`, `xpar` succeed), and for every term `s` of the grouped expansion:

* the checks of its decision (`xpDecTOK`: the coefficient is an expression in `x` and `i`, the
  exponent of the term — or, for a term of character zero, that of the first exponential — is
  not constant); the decision itself (`Tower.decideExp`, a `Bool`) is left out;
* if its character is not zero: no other term has its character (`single`);
* if its character is zero (the monomial is a constant: the term is a rational function of `x`
  over `ℚ(i)` times a constant): its decision is *elementary*. This last clause runs
  `Tower.decideExp` on these terms; it always holds (a rational function has an elementary
  integral), which is not proved here — the clause is what the proof needs, and it is a `Bool`.

With `runTrigN` (`Mixed/CompleteX.lean`) this is the class of the sines and cosines of several
polynomial arguments beside exponentials of polynomials whose characters are pairwise distinct:
`sin(x + 1) cos x`, `e^{2x} cos x cos(x² + x)`, `x sin(x²) cos x`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

section Dec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The checks of `termDec`. -/
def xpTermDecOK (ps : List (CPoly (NFC.NF f))) (s : XT) : Bool :=
  (toMEc s.2).isSome && decide (trim (CPoly.deriv (qcomb ps s.1)) ≠ [])

/-- The checks of `zDec`. -/
def xpZDecOK (ps : List (CPoly (NFC.NF f))) (c : UE) : Bool :=
  match ps with
  | [] => false
  | p :: _ => (toMEc c).isSome && decide (trim (CPoly.deriv p) ≠ [])

/-- The checks of `decT` (the decision left out). -/
def xpDecTOK (ps : List (CPoly (NFC.NF f))) (s : XT) : Bool :=
  if zeroCh f ps s then xpZDecOK f ps s.2 else xpTermDecOK f ps s

lemma termDec_isSome (ps : List (CPoly (NFC.NF f))) (s : XT) (h : xpTermDecOK f ps s = true) :
    (termDec f ps s).isSome = true := by
  unfold xpTermDecOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h.1
  unfold termDec
  rw [ht, Option.bind_some, if_neg h.2]
  rfl

lemma zDec_isSome (ps : List (CPoly (NFC.NF f))) (c : UE) (h : xpZDecOK f ps c = true) :
    (zDec f ps c).isSome = true := by
  cases ps with
  | nil => cases h
  | cons p ps =>
    unfold xpZDecOK at h
    dsimp only at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h.1
    unfold zDec
    dsimp only
    rw [ht, Option.bind_some, if_neg h.2]
    rfl

lemma decT_isSome (ps : List (CPoly (NFC.NF f))) (s : XT) (h : xpDecTOK f ps s = true) :
    (decT f ps s).isSome = true := by
  unfold xpDecTOK at h
  unfold decT
  split_ifs at h ⊢
  · exact zDec_isSome f ps s.2 h
  · exact termDec_isSome f ps s h

/-- **The checks of one term**: those of its decision; alone with its character when that is not
zero; decided *elementary* when it is zero. -/
def xpTermOK (ps : List (CPoly (NFC.NF f))) (l : List XT) (s : XT) : Bool :=
  xpDecTOK f ps s &&
    (if zeroCh f ps s then decT f ps s == some true else single f ps l s)

end Dec

lemma allDec_isSome (D : XT → Option Bool) :
    ∀ l : List XT, (∀ s ∈ l, (D s).isSome = true) → (allDec D l).isSome = true
  | [], _ => rfl
  | s :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h s (List.mem_cons_self ..))
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp
      (allDec_isSome D l fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
    unfold allDec
    rw [hb, Option.bind_some, hb']
    rfl

lemma allDec_false (D : XT → Option Bool) :
    ∀ l : List XT, allDec D l = some false → ∃ s ∈ l, D s = some false
  | [], h => by cases h
  | s :: l, h => by
    unfold allDec at h
    obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₂, h₂, hb⟩ := Option.map_eq_some_iff.mp h
    cases b₁ with
    | false => exact ⟨s, List.mem_cons_self .., h₁⟩
    | true =>
      cases b₂ with
      | false =>
        obtain ⟨t, ht, hD⟩ := allDec_false D l h₂
        exact ⟨t, List.mem_cons_of_mem _ ht, hD⟩
      | true => cases hb

/-- **The class of `xpDecide`** (a check on the expression; see the head of the file). -/
def clsXP (e : UE) : Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    (e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes)) &&
      match polys fIae (expNodes e), xpar (expNodes e) e with
      | some ps, some l => (grpX l).all fun s ↦ xpTermOK fIae ps (grpX l) s
      | _, _ => false
  else false

/-- **`xpDecide` is total on its class.** -/
theorem xpDecide_total (e : UE) (h : clsXP e = true) : (xpDecide e).isSome = true := by
  unfold clsXP at h
  unfold xpDecide
  by_cases hf : Kron.irredQ fIae = true
  swap
  · rw [dif_neg hf] at h
    cases h
  rw [dif_pos hf] at h ⊢
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  rw [Bool.and_eq_true] at h
  obtain ⟨hn, hm⟩ := h
  rw [if_pos hn]
  rcases hps : polys fIae (expNodes e) with _ | ps
  · rw [hps] at hm
    cases hm
  rcases hl : xpar (expNodes e) e with _ | l
  · rw [hps, hl] at hm
    cases hm
  rw [hps, hl] at hm
  dsimp only at hm
  rw [Option.bind_some, Option.bind_some]
  have hall : ∀ s ∈ grpX l, xpTermOK fIae ps (grpX l) s = true := List.all_eq_true.mp hm
  have hsome : ∀ s ∈ grpX l, (decT fIae ps s).isSome = true := fun s hs ↦ by
    have := hall s hs
    unfold xpTermOK at this
    rw [Bool.and_eq_true] at this
    exact decT_isSome fIae ps s this.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (allDec_isSome (decT fIae ps) (grpX l) hsome)
  rw [hb, Option.bind_some]
  cases b with
  | true => rfl
  | false =>
    obtain ⟨s, hs, hsf⟩ := allDec_false (decT fIae ps) (grpX l) hb
    have hok := hall s hs
    unfold xpTermOK at hok
    rw [Bool.and_eq_true] at hok
    have hz : zeroCh fIae ps s = false := by
      by_contra hz
      rw [Bool.not_eq_false] at hz
      have h2 := hok.2
      rw [if_pos hz, hsf] at h2
      cases h2
    have hsing : single fIae ps (grpX l) s = true := by
      have h2 := hok.2
      rw [hz] at h2
      exact h2
    have hany : ((grpX l).any fun s ↦ decT fIae ps s == some false && !zeroCh fIae ps s &&
        single fIae ps (grpX l) s) = true :=
      List.any_eq_true.mpr ⟨s, hs, by rw [hsf, hz, hsing]; rfl⟩
    rw [if_neg (by decide), if_pos hany]
    rfl

end Uni
