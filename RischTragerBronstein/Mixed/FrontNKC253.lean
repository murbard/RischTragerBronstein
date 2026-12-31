import RischTragerBronstein.Mixed.FrontNKC230
import RischTragerBronstein.Mixed.NKExactTREQ237
import RischTragerBronstein.Mixed.NKExactTRExists

/-!
# (a253) Constant curves over an exponential: the trace check and the search on shared fast rows

`frontNKExpCQ` (a237) runs its trace check on the rows computed with `MOr` (`traceCR`, `nkRows`)
and its candidates on the fast rows, computed again by every `exactTREQ`. Here:

* **`traceC_of_traceCRQ`**: for a root `θ` of the curve with independent powers, the trace check
  on the fast rows (`traceCRQ … (nkRowsQ …)`) implies the check `traceC` of the theorems
  (`dThetaC` answers on `MOr` because the curve is separable, `sep_P_const`; the two rows are the
  coordinates of `(θⁱ)′`, equal by independence). So the theorems `nk_iffTRE`, `nk_iffTREQ` apply
  after the fast check.
* `exactTREQr`: `exactTREQ` on given rows; `searchG253`: the candidates grouped by basis (the
  matrix `tgWQ` of a basis computed once for all its shifts and matrices `C`);
  **`searchTREP253`**: grouped candidates on the fast rows, then the candidates `pre` with
  `exactTRE` (rows on `MOr`), then the enumeration `searchTRE`. `searchTREP253_sound` (an answer
  is an answer of `exactTREQ` or of `exactTRE`), `searchTREP253_complete` (it answers wherever
  the enumeration does), **`searchTREP253_of_pre`** (it answers at every bound as soon as
  `exactTRE` answers on one candidate of `pre`).
* **`nk_decidesTREP253`**: the statement of `nk_decidesTREP` for this search.
* `frontNKExpC253`: the front end `frontNKExpC` with the rows `nkRowsQ` computed once, handed to
  the trace check and to the search; `frontNKExpC253_sound`, `frontNKExpC253_decides` and the
  two `Line` forms: the statements of `frontNKExpCQ_sound`, `frontNKExpCQ_decides`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- `exactTREQ` on given rows `tb` (it is `exactTREQ` on `nkRowsQ`, `exactTREQr_eq`). -/
def exactTREQr (m : ℕ) (a : LC m) (rdeD : LC m → List (LC m) → List (List ℚ × LC m)) (r : ℕ → ℤ)
    (N0 : ℕ) (C Ci : List (List ℚ)) (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1))))
    (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1))))) : Option Bool :=
  match tgWQ Fc ks m P Tc Ti f tb with
  | none => none
  | some d => exactWRE Fc ks m a rdeD d.1 (d.2.1.map fun l ↦ l.map (redQ Fc ks m))
      (d.2.2.map (redQ Fc ks m)) r N0 C Ci

lemma exactTREQr_eq (m : ℕ) (a : LC m) (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (r : ℕ → ℤ) (N0 : ℕ) (C Ci : List (List ℚ)) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTREQr Fc ks m a rdeD r N0 C Ci P Tc Ti f (nkRowsQ Fc ks m P) =
      exactTREQ Fc ks m a rdeD r N0 C Ci P Tc Ti f := rfl

/-- Candidates grouped by basis: `(T, T⁻¹)` with its list of `(r, N₀, C, C⁻¹)`. -/
abbrev PreG253 (m : ℕ) := List ((List (List (LC (m + 1))) × List (List (LC (m + 1)))) ×
  List ((ℕ → ℤ) × ℕ × List (List ℚ) × List (List ℚ)))

/-- The grouped candidates on the rows `tb`: the data `tgWQ` of each basis once. -/
def searchG253 (m : ℕ) (a : LC m) (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (preG : PreG253 m) : Option Bool :=
  preG.findSome? fun g ↦
    match tgWQ Fc ks m P g.1.1 g.1.2 f tb with
    | none => none
    | some d => g.2.findSome? fun c ↦
        exactWRE Fc ks m a rdeD d.1 (d.2.1.map fun l ↦ l.map (redQ Fc ks m))
          (d.2.2.map (redQ Fc ks m)) c.1 c.2.1 c.2.2.1 c.2.2.2

/-- **The three-stage search**: the grouped candidates `preG` on the fast rows `tb`, then the
candidates `pre` with `exactTRE`, then the enumeration `searchTRE`. -/
def searchTREP253 (m : ℕ) (a : LC m) (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (preG : PreG253 m) (pre : List (PreTRE m)) (B : ℕ) : Option Bool :=
  match searchG253 Fc ks m a rdeD P f tb preG with
  | some b => some b
  | none =>
    match pre.findSome? (fun c ↦ exactTRE Fc ks m a rdeD c.2.2.1 c.2.2.2.1 c.2.2.2.2.1
        c.2.2.2.2.2 P c.1 c.2.1 f) with
    | some b => some b
    | none => searchTRE Fc ks m a rdeD P f B

/-- **Every answer of `searchTREP253` on the rows `nkRowsQ` is an answer of `exactTREQ` or of
`exactTRE`.** -/
lemma searchTREP253_sound (m : ℕ) (a : LC m) (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (preG : PreG253 m) (pre : List (PreTRE m))
    (B : ℕ) (b : Bool)
    (h : searchTREP253 Fc ks m a rdeD P f (nkRowsQ Fc ks m P) preG pre B = some b) :
    (∃ (r : ℕ → ℤ) (N0 : ℕ) (C Ci : List (List ℚ)) (Tc Ti : List (List (LC (m + 1)))),
      exactTREQ Fc ks m a rdeD r N0 C Ci P Tc Ti f = some b) ∨
    (∃ (r : ℕ → ℤ) (N0 : ℕ) (C Ci : List (List ℚ)) (Tc Ti : List (List (LC (m + 1)))),
      exactTRE Fc ks m a rdeD r N0 C Ci P Tc Ti f = some b) := by
  unfold searchTREP253 at h
  split at h
  · rename_i b' hb
    obtain rfl := Option.some.inj h
    unfold searchG253 at hb
    obtain ⟨g, -, hg⟩ := List.exists_of_findSome?_eq_some hb
    split at hg
    · exact absurd hg (by simp)
    rename_i d hd
    obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hg
    refine Or.inl ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, g.1.1, g.1.2, ?_⟩
    rw [← exactTREQr_eq]
    unfold exactTREQr
    rw [hd]
    exact hc
  · split at h
    · rename_i b' hb
      obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hb
      rw [Option.some.inj h] at hc
      exact Or.inr ⟨_, _, _, _, _, _, hc⟩
    · exact Or.inr (searchTRE_sound Fc ks m a rdeD P f B b h)

/-- **`searchTREP253` answers wherever the enumeration does** (any rows, any candidates). -/
lemma searchTREP253_complete (m : ℕ) (a : LC m)
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (preG : PreG253 m) (pre : List (PreTRE m))
    (hB : ∃ B0, ∀ B, B0 ≤ B → (searchTRE Fc ks m a rdeD P f B).isSome) :
    ∃ B0, ∀ B, B0 ≤ B → (searchTREP253 Fc ks m a rdeD P f tb preG pre B).isSome := by
  obtain ⟨B0, hB0⟩ := hB
  refine ⟨B0, fun B hB ↦ ?_⟩
  unfold searchTREP253
  split
  · rfl
  · split
    · rfl
    · exact hB0 B hB

/-- **`searchTREP253` answers at every bound as soon as `exactTRE` answers on one candidate of
`pre`** (any rows, any grouped candidates). -/
lemma searchTREP253_of_pre (m : ℕ) (a : LC m)
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (preG : PreG253 m) (pre : List (PreTRE m)) (c : PreTRE m) (hc : c ∈ pre)
    (h : (exactTRE Fc ks m a rdeD c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 P c.1 c.2.1 f).isSome)
    (B : ℕ) : (searchTREP253 Fc ks m a rdeD P f tb preG pre B).isSome := by
  unfold searchTREP253
  split
  · rfl
  · split
    · rfl
    · rename_i hnone
      have := List.findSome?_eq_none_iff.mp hnone c hc
      rw [this] at h
      cases h

/-- The candidates `preTRE` grouped (they share one basis; unverified proposals). -/
def preTREG253 (m : ℕ) (Pp : List (GPoly (LC m))) : PreG253 m :=
  match preTRE Fc ks m Pp with
  | [] => []
  | c :: cs => [((c.1, c.2.1), (c :: cs).map fun c ↦ (c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2))]

end Defs

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- The step of `nkCCore253` after the shapes: the trace check on the rows `tb`, then the last
step on the same rows. -/
def nkCTr253 (m : ℕ) (E : EE) (a : LC m) (Pp fp : List (GPoly (LC m)))
    (fin : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) →
      Option (List (GPoly (LC (m + 1)))) → Option Bool)
    (tb : Option (List (GPoly (LC (m + 1))))) : Option Bool :=
  if !(traceCRQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
    (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) tb) then none else fin a Pp fp tb

/-- `nkCCore` (a230) with the rows `nkRowsQ` computed once, for the trace check (`traceCRQ`)
and for the last step `fin`. -/
def nkCCore253 (m : ℕ) (E : EE) (ps es : List EE)
    (fin : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) →
      Option (List (GPoly (LC (m + 1)))) → Option Bool) : Option Bool :=
  if !(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then none else
  match ksOf Fc E m with
  | .prim _ => none
  | .exp a =>
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))),
      allSomeL ((List.range ps.length).map fun j ↦
        (comp Fc E.nodesOf (ksOf Fc E) (m + 1) (es.getD j (EE.cst 0))).bind
          (polyOf Fc m (ksOf Fc E))) with
    | some Pp, some fp =>
      if !(nkShape Fc (ksOf Fc E) m Pp && nkShape0 Fc (ksOf Fc E) m Pp) then none else
      nkCTr253 Fc m E a Pp fp fin (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
    | _, _ => none

/-- The last step of `frontNKExpC253`: the exact part by `searchTREP253` on the candidates
`preTRE` (grouped on the fast rows, then with `exactTRE`), the trace part by `elM`. -/
def finC253 (m : ℕ) (E : EE) (N : ℕ) :
    LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option (List (GPoly (LC (m + 1)))) →
      Option Bool := fun a Pp fp tb ↦
  match searchTREP253 Fc (ksOf Fc E) m a (rdeE Fc (ksOf Fc E) (lvOf Fc E) m)
      (nkPC Fc (ksOf Fc E) m Pp)
      (nkRest Fc (ksOf Fc E) m (nkFl Fc (ksOf Fc E) m fp)
        (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
          (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))))
      tb (preTREG253 Fc (ksOf Fc E) m Pp) (preTRE Fc (ksOf Fc E) m Pp) N,
    elM Fc (ksOf Fc E) (lvOf Fc E) (m + 1)
      (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N with
  | some res, some b => some (res && b)
  | _, _ => none

/-- The last step of the gate: the constant-curve check. -/
def gateC253 (m : ℕ) (E : EE) :
    LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option (List (GPoly (LC (m + 1)))) →
      Option Bool := fun _ Pp _ _ ↦
  if (constCurveC Fc (ksOf Fc E) m Pp).isSome then some true else none

/-- **The front end for a constant curve over an exponential, on shared fast rows**:
`∫ ∑ⱼ eⱼ θʲ`, `θⁿ + ∑ᵢ aᵢ θⁱ = 0`, by `searchTREP253` and `elM` at the bound `N`. -/
def frontNKExpC253 (ps es : List EE) (N : ℕ) : Option Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => none
  | m + 1 => nkCCore253 Fc m (nkE ps es) ps es (finC253 Fc m (nkE ps es) N)

/-- **The gate of `frontNKExpC253_decides`**: the checks of the front end before the exact test
and the curve constant. -/
def frontNKExpC253Gate (ps es : List EE) : Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => false
  | m + 1 => (nkCCore253 Fc m (nkE ps es) ps es (gateC253 Fc m (nkE ps es))).isSome

/-- A cheap filter (unverified, not in any statement): the checks of the front end before the
rows, and the curve constant. -/
def constPre253 (ps es : List EE) : Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => false
  | m + 1 =>
    let E := nkE ps es
    if !(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then false else
    match ksOf Fc E m with
    | .prim _ => false
    | .exp _ =>
      match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
          (polyOf Fc m (ksOf Fc E))) with
      | some Pp => nkShape Fc (ksOf Fc E) m Pp && nkShape0 Fc (ksOf Fc E) m Pp &&
          (constCurveC Fc (ksOf Fc E) m Pp).isSome
      | none => false

/-- What an answer of `nkCCore253` says: the checks passed (the trace check on the fast rows),
the answer is that of the last step on the rows `nkRowsQ`, and with any other last step the
function is that step on the same data. -/
lemma nkCCore253_spec (m : ℕ) (E : EE) (ps es : List EE)
    (fin : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) →
      Option (List (GPoly (LC (m + 1)))) → Option Bool) (b : Bool)
    (h : nkCCore253 Fc m E ps es fin = some b) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    ∃ (a : LC m) (Pp fp : List (GPoly (LC m))), ksOf Fc E m = .exp a ∧
      allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp ∧
      allSomeL ((List.range ps.length).map fun j ↦
        (comp Fc E.nodesOf (ksOf Fc E) (m + 1) (es.getD j (EE.cst 0))).bind
          (polyOf Fc m (ksOf Fc E))) = some fp ∧
      nkShape Fc (ksOf Fc E) m Pp = true ∧ nkShape0 Fc (ksOf Fc E) m Pp = true ∧
      traceCRQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
        (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true ∧
      fin a Pp fp (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = some b ∧
      ∀ fin' : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) →
          Option (List (GPoly (LC (m + 1)))) → Option Bool,
        nkCCore253 Fc m E ps es fin' =
          fin' a Pp fp (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) := by
  unfold nkCCore253 at h
  by_cases hcs : (!(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1))) = true
  · rw [if_pos hcs] at h; cases h
  rw [if_neg hcs] at h
  split at h
  · cases h
  rename_i a hka
  split at h
  swap
  · cases h
  rename_i Pp fp hPp hfp
  by_cases hd1 : (!(nkShape Fc (ksOf Fc E) m Pp && nkShape0 Fc (ksOf Fc E) m Pp)) = true
  · rw [if_pos hd1] at h; cases h
  rw [if_neg hd1] at h
  unfold nkCTr253 at h
  by_cases hd2 : (!traceCRQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
      (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) = true
  · rw [if_pos hd2] at h; cases h
  rw [if_neg hd2] at h
  have hcs' : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true := by
    simpa using hcs
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs'
  have hd1' : nkShape Fc (ksOf Fc E) m Pp = true ∧ nkShape0 Fc (ksOf Fc E) m Pp = true := by
    simpa using hd1
  have hs : traceCRQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
      (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true := by
    simpa using hd2
  refine ⟨hsh, hc, a, Pp, fp, hka, hPp, hfp, hd1'.1, hd1'.2, hs, h, fun fin' ↦ ?_⟩
  unfold nkCCore253
  rw [if_neg hcs]
  simp only [hka, hPp, hfp]
  rw [if_neg hd1]
  unfold nkCTr253
  rw [if_neg hd2]

end Front

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **The trace check on the fast rows implies the trace check `traceC`**, for a root `θ` of
the curve whose powers `1, θ, …, θⁿ⁻¹` are independent over `Fₘ₊₁`. -/
lemma traceC_of_traceCRQ (m : ℕ) (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m))) (θ : L)
    (hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range Pp.length, (a j : L) * θ ^ j = 0 →
      ∀ j < Pp.length, a j = 0)
    (s : List (LC (m + 1)))
    (hs : traceCRQ Fc ks m (nkPC Fc ks m Pp) s (nkRowsQ Fc ks m (nkPC Fc ks m Pp)) = true) :
    traceC Fc ks m (nkPC Fc ks m Pp) s = true := by
  obtain ⟨hs0, hτ⟩ := T.traceCRQ_sound m h1 Pp θ hP s hs
  set M := T.MPr (m + 1) h1 with hM
  set O1 := MOr Fc ks (m + 1) with hO1
  have hlen := length_nkPC (Fc := Fc) (ks := ks) m Pp
  have hPm : (GPoly.toPoly M (nkPC Fc ks m Pp)).Monic := by
    rw [T.toPoly_nkPC m h1 Pp]; exact polyF_monic _ _
  have hPd : (GPoly.toPoly M (nkPC Fc ks m Pp)).natDegree = Pp.length := by
    rw [T.toPoly_nkPC m h1 Pp]; exact polyF_natDegree _ _
  have hcop := T.sep_P_const m h1 (nkPC Fc ks m Pp) hPm Pp.length hPd θ hP hind
  obtain ⟨dθ, hd⟩ := Option.isSome_iff_exists.mp (dThetaC_isSome M (nkPC Fc ks m Pp) hcop)
  unfold traceC
  simp only
  rw [hd]
  simp only
  rw [Bool.and_eq_true, List.all_eq_true, hlen]
  refine ⟨(M.isZero_iff _).mpr ?_, fun i hi ↦ (M.isZero_iff _).mpr ?_⟩
  · rw [M.sem_add, M.sem_neg, M.sem_natCast, hs0, add_neg_cancel]
  · have hi' := List.mem_range.mp hi
    obtain ⟨c, hc1, hc2⟩ := hτ i hi'
    have hMθ := T.deriv_θ_pow_sum m h1 θ (nkPC Fc ks m Pp) hP hPm dθ hd i
    rw [hPd] at hMθ
    have hcj : ∀ j < Pp.length, c j = T.Mθ m h1 (nkPC Fc ks m Pp) dθ i j := by
      intro j hj
      have h0 := hind (fun j ↦ c j - T.Mθ m h1 (nkPC Fc ks m Pp) dθ i j) (by
        have : ∑ j ∈ Finset.range Pp.length,
            (((c j - T.Mθ m h1 (nkPC Fc ks m Pp) dθ i j : T.F (m + 1)) : L)) * θ ^ j =
            ∑ j ∈ Finset.range Pp.length, (c j : L) * θ ^ j -
              ∑ j ∈ Finset.range Pp.length, (T.Mθ m h1 (nkPC Fc ks m Pp) dθ i j : L) * θ ^ j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast
          ring
        rw [this, ← hc1, ← hMθ, sub_self]) j hj
      exact sub_eq_zero.mp h0
    rw [M.sem_add, M.sem_neg, M.sem_deriv, sem_lsumC, List.map_map, add_neg_eq_zero,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← hc2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.comp_apply, M.sem_mul, hcj j (Finset.mem_range.mp hj)]
    rfl

set_option maxHeartbeats 4000000 in
/-- **The decision with the three-stage search** (`searchTREP253` on the rows `nkRowsQ`): the
statement of `nk_decidesTREP`, for any candidates `preG`, `pre`. -/
theorem nk_decidesTREP253 (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hshF : curveShape Fc = true) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {a : LC m} (hk : ks m = .exp a)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true)
    (hsh0 : nkShape0 Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (s : List (LC (m + 1))) (hs : traceC Fc ks m (nkPC Fc ks m Pp) s = true)
    (fp : List (GPoly (LC m)))
    (F0 : ℚ[X][X]) (hF0 : F0.Monic) (hlen : Pp.length = F0.natDegree)
    (hcoef : ∀ i < Pp.length, T.evP m (Pp.getD i []) = aeval (T.ts m) (F0.coeff i))
    (preG : PreG253 m) (pre : List (PreTRE m)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b res,
      elM Fc ks lv (m + 1) (nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s) N = some b ∧
      searchTREP253 Fc ks m a (rdeE Fc ks lv m) (nkPC Fc ks m Pp)
        (nkRest Fc ks m (nkFl Fc ks m fp) (nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s))
        (nkRowsQ Fc ks m (nkPC Fc ks m Pp)) preG pre N =
          some res ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j) ↔
        res = true ∧ b = true) := by
  classical
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  set q := nkTau Fc ks m Pp.length (nkFl Fc ks m fp) s
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  obtain ⟨N₀, hN₀⟩ := elM_decides_any hmon hdeg hshF T' (m + 1) hT'n hc hT'gen q
  -- `L` is algebraic over `F (m + 1)`
  have hmem : ∀ i, T.evP m (Pp.getD i []) ∈ T.F (m + 1) := fun i ↦ T.evP_mem m (T.ev_mem m) _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨polyF (fun i ↦ (⟨T.evP m (Pp.getD i []), hmem i⟩ : T.F (m + 1))) Pp.length,
      polyF_monic _ _, ?_⟩
    rw [← eval_map, polyF_eval_map]
    exact hθ
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have h0 : HasElementaryIntegral (T.ev (m + 1) q) ↔ HasElementaryIntegral (T'.ev (m + 1) q) := by
    rw [← hasElementaryIntegral_isAlgebraic_iff halg]
    rw [show algebraMap (T.F (m + 1)) L (T'.ev (m + 1) q) = T.ev (m + 1) q from
      hT'ev (m + 1) le_rfl q]
  -- the search answers for large bounds
  have hn0' := (T.nkShape_spec m hTr.of_succ Pp hsh).1
  have hPlen : (nkPC Fc ks m Pp).length = F0.natDegree + 1 := by
    have := length_nkPC (Fc := Fc) (ks := ks) m Pp; omega
  have hP : T.evθ m hTr θ (nkPC Fc ks m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  have hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range F0.natDegree, (a j : L) * θ ^ j = 0 →
      ∀ j < F0.natDegree, a j = 0 := by
    rw [← hlen]; exact T.nkCurve_ind m hTr Pp hsh θ hθ
  have hb0 : (T.MP m hTr.of_succ).sem ((MO Fc ks m).deriv a) ≠ 0 := by
    have h1 := (T.expTRE_specs hmon hdeg m hn hc hk).2 1 one_ne_zero 1 one_ne_zero
    simpa using h1
  have hn0 : F0.natDegree ≠ 0 := by omega
  obtain ⟨A, B, Ai, Bi, r, N0, C, Ci, hex⟩ := T.exactTRE_exists m hTr (by omega) hk
    (hTr m (by omega)) (rdeE Fc ks lv m) hb0 F0 hF0 hn0 (nkPC Fc ks m Pp) hPlen
    (T.nkPC_sem_const m hTr Pp F0 hF0 hlen hcoef) θ hP hind (nkRest Fc ks m (nkFl Fc ks m fp) q)
  obtain ⟨B0, hB0⟩ := searchTREP253_complete Fc ks m a (rdeE Fc ks lv m) (nkPC Fc ks m Pp)
    (nkRest Fc ks m (nkFl Fc ks m fp) q) (nkRowsQ Fc ks m (nkPC Fc ks m Pp)) preG pre
    (searchTRE_complete Fc ks m a (rdeE Fc ks lv m) (nkPC Fc ks m Pp)
      (nkRest Fc ks m (nkFl Fc ks m fp) q) F0.natDegree (by omega) A B Ai Bi r N0 C Ci hex)
  refine ⟨max N₀ B0, fun N hN ↦ ?_⟩
  obtain ⟨b, hb, hiff, -⟩ := hN₀ N (le_of_max_le_left hN)
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (hB0 N (le_of_max_le_right hN))
  refine ⟨b, res, hb, hres, ?_⟩
  rcases searchTREP253_sound Fc ks m a _ _ _ preG pre N res hres with
    ⟨r', N0', C', Ci', Tc, Ti, hex'⟩ | ⟨r', N0', C', Ci', Tc, Ti, hex'⟩
  · rw [T.nk_iffTREQ hmon hdeg m hn hc hk Pp hsh hsh0 θ hθ hgen s hs fp r' N0' C' Ci' Tc Ti res
      hex', h0, hiff]
  · rw [T.nk_iffTRE hmon hdeg m hn hc hk Pp hsh hsh0 θ hθ hgen s hs fp r' N0' C' Ci' Tc Ti res
      hex', h0, hiff]


end MTower

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys Tower.NestP

variable {Fc : BPoly ℚ}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of the front end for constant curves is correct** (whatever the curve it
accepted): for every realization `T` of the compiled tower and every root `θ` generating `L`. -/
theorem nkCCore253_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : nkCCore253 Fc m E ps es (finC253 Fc m E N) = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  obtain ⟨hsh, hc, a, Pp, fp, hka, hPp, hfp, hshp, hsh0, hsQ, hfin, -⟩ :=
    nkCCore253_spec Fc m E ps es _ b hb
  obtain ⟨hθ', hint⟩ := nkC_vals hmon hdeg m E ps es hc Pp fp hPp hfp T hn θ hθ
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hs := T.traceC_of_traceCRQ m hTr Pp θ (by rw [T.evθ_nkPC]; exact hθ')
    (T.nkCurve_ind m hTr Pp hshp θ hθ') _ hsQ
  unfold finC253 at hfin
  split at hfin
  swap
  · cases hfin
  rename_i res b' hres hb'
  obtain rfl := (Option.some.inj hfin).symm
  have key : HasElementaryIntegral (∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j) ↔
      res = true ∧ HasElementaryIntegral (T.ev (m + 1)
        (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
          (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)))) := by
    rcases searchTREP253_sound Fc (ksOf Fc E) m a _ _ _ _ _ N res hres with
      ⟨r, N0, C, Ci, Tc, Ti, hex⟩ | ⟨r, N0, C, Ci, Tc, Ti, hex⟩
    · exact T.nk_iffTREQ hmon hdeg m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp r N0 C Ci
        Tc Ti res hex
    · exact T.nk_iffTRE hmon hdeg m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp r N0 C Ci
        Tc Ti res hex
  rw [hint, key, Bool.and_eq_true]
  apply and_congr_right
  intro _
  -- the trace part in the subtower
  obtain ⟨T', hT'n, hT'ev, hT'gen, -⟩ := T.exists_sub (m + 1) (by omega)
  have hmem : ∀ i, T.evP m (Pp.getD i []) ∈ T.F (m + 1) := fun i ↦ T.evP_mem m (T.ev_mem m) _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨polyF (fun i ↦ (⟨T.evP m (Pp.getD i []), hmem i⟩ : T.F (m + 1))) Pp.length,
      polyF_monic _ _, ?_⟩
    rw [← eval_map, polyF_eval_map]
    exact hθ'
  have halg : Algebra.IsAlgebraic (T.F (m + 1)) L := ⟨fun z ↦ by
    have := IntermediateField.isAlgebraic_adjoin_simple hθi
    exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hgen z⟩ :
      IntermediateField.adjoin (T.F (m + 1)) {θ}))).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩
  set τ := nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
    (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) with hτ
  have h0 : HasElementaryIntegral (T.ev (m + 1) τ) ↔ HasElementaryIntegral (T'.ev (m + 1) τ) := by
    rw [← hasElementaryIntegral_isAlgebraic_iff halg]
    rw [show algebraMap (T.F (m + 1)) L (T'.ev (m + 1) τ) = T.ev (m + 1) τ from
      hT'ev (m + 1) le_rfl τ]
  rw [h0]
  exact (elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen _ N b' hb').1

/-- **The front end decides typed constant curves**: when the checks before the exact test
pass and the curve is constant (`gateC253`), for every realization there is a bound from which the
front end answers, correctly. -/
theorem nkCCore253_decides [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (b0 : Bool)
    (hg : nkCCore253 Fc m E ps es (gateC253 Fc m E) = some b0)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, nkCCore253 Fc m E ps es (finC253 Fc m E N) = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) := by
  classical
  obtain ⟨hsh, hc, a, Pp, fp, hka, hPp, hfp, hshp, hsh0, hsQ, hfin, hall⟩ :=
    nkCCore253_spec Fc m E ps es _ b0 hg
  obtain ⟨hθ', hint⟩ := nkC_vals hmon hdeg m E ps es hc Pp fp hPp hfp T hn θ hθ
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hs := T.traceC_of_traceCRQ m hTr Pp θ (by rw [T.evθ_nkPC]; exact hθ')
    (T.nkCurve_ind m hTr Pp hshp θ hθ') _ hsQ
  unfold gateC253 at hfin
  split_ifs at hfin with hcst
  obtain ⟨qss, hq⟩ := Option.isSome_iff_exists.mp hcst
  obtain ⟨F0, hF0, hlen, hcoef⟩ := T.constCurveC_spec m hTr.of_succ Pp qss hq
  obtain ⟨N₀, hN₀⟩ := T.nk_decidesTREP253 hmon hdeg hsh m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp
    F0 hF0 hlen hcoef (preTREG253 Fc (ksOf Fc E) m Pp) (preTRE Fc (ksOf Fc E) m Pp)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨b, res, hb, hres, hiff⟩ := hN₀ N hN
  refine ⟨res && b, ?_, ?_⟩
  · rw [hall]
    unfold finC253
    rw [hres, hb]
  · rw [hint, hiff, Bool.and_eq_true]

/-- **Every answer of `frontNKExpC253` is correct.** -/
theorem frontNKExpC253_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExpC253 Fc ps es N = some b)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  unfold frontNKExpC253 at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  exact nkCCore253_sound hmon hdeg m _ ps es N b hb T hn θ hθ hgen

/-- **`frontNKExpC253` decides typed constant curves**: when `frontNKExpC253Gate` holds, for every
realization `T` of the compiled tower and every root `θ` of the curve generating `L` over it,
there is `N₀` such that for every `N ≥ N₀` the front end answers, and the answer is correct. -/
theorem frontNKExpC253_decides [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE)
    (hg : frontNKExpC253Gate Fc ps es = true)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontNKExpC253 Fc ps es N = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) := by
  unfold frontNKExpC253Gate at hg
  unfold frontNKExpC253
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hg; cases hg
    · exact ⟨m, rfl⟩
  rw [hlen] at hg hn hgen ⊢
  dsimp only at hg ⊢
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hg
  exact nkCCore253_decides hmon hdeg m _ ps es b0 hb0 T hn θ hθ hgen

/-- **`frontNKExpC253_sound` over the line of the command line** (`nkLine`). -/
theorem frontNKExpC253Line_sound (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExpC253 nkLine ps es N = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKExpC253_sound (lineC_monic _) (lineC_deg _) ps es N b hb T hn θ hθ hgen

/-- **`frontNKExpC253_decides` over the line of the command line** (`nkLine`). -/
theorem frontNKExpC253Line_decides (ps es : List EE)
    (hg : frontNKExpC253Gate nkLine ps es = true)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontNKExpC253 nkLine ps es N = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) :=
  frontNKExpC253_decides (lineC_monic _) (lineC_deg _) ps es hg T hn θ hθ hgen

end Front

end Curves.MT
