import RischTragerBronstein.Mixed.NKFast189
import RischTragerBronstein.Mixed.NKExactTEV

/-!
# (a210) The exact part at an exponential level, without recomputation

`exactTG` (the exact part in the basis `w = T θ`, `Mixed/NKExactTG.lean`) takes the entries of
the derivation matrix of the power basis from the function `fun i j ↦ (dPowC O1 P dθ i).getD j 0`:
every entry recomputes the row `(θⁱ)′ mod P`, `N⁴` times for the matrix `(T′ + T M) T⁻¹` (the
recomputation that a189 removed from `exactTLSW`, `Mixed/NKFast189.lean`).

* `exactTGF` — the same function with the rows and `T′ + T M` computed once (`mwFast`);
  **`exactTGF_eq`**: `exactTGF = exactTG`.
* `exactTEVF` — `exactTEV` on `exactTGF`; **`exactTEVF_eq`**: `exactTEVF = exactTEV`.
* `nkRows`, `tgW`, `traceCR` — the rows computed once and shared by the trace check and the exact
  part: **`exactTGF_eq_tgW`**, **`traceCR_eq`**.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX CPoly

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **`exactTG` without recomputation**: the rows `(θⁱ)′ mod P` and `T′ + T M` once. -/
def exactTGF (m : ℕ) (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) : Option Bool :=
  let O1 := MOr Fc ks (m + 1)
  let N := P.length - 1
  let tm : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Tc.getD i []).getD j O1.zero
  let ti : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Ti.getD i []).getD j O1.zero
  if !(O1.isZero (O1.add (P.getD N O1.zero) (O1.neg O1.one))) || N = 0 ||
    !(prodIdC Fc ks m N tm ti && prodIdC Fc ks m N ti tm) then none else
  match dThetaC O1 P with
  | none => none
  | some dθ =>
    let Mw := mwFast O1 N tm ti ((List.range N).map fun i ↦ dPowC O1 P dθ i)
    let fw := (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦ O1.mul (f.getD k O1.zero) (ti k j))
    wex N Mw fw

/-- **`exactTGF` is `exactTG`.** -/
theorem exactTGF_eq (m : ℕ)
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTGF Fc ks m wex P Tc Ti f = exactTG Fc ks m wex P Tc Ti f := by
  unfold exactTGF exactTG
  dsimp only
  split_ifs
  · rfl
  rcases dThetaC (MOr Fc ks (m + 1)) P with _ | dθ
  · rfl
  dsimp only
  rw [mwFast_eq]
  rfl

/-- **`exactTEV` without recomputation.** -/
def exactTEVF (m : ℕ) (a : LC m) (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m))
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    Option Bool :=
  exactTGF Fc ks m (fun N Mw fw ↦ exactWREV Fc ks m a rde dg N
    (Mw.map fun l ↦ l.map (redC Fc ks m)) (fw.map (redC Fc ks m)) r C Ci dg0) P Tc Ti f

/-- **`exactTEVF` is `exactTEV`.** -/
theorem exactTEVF_eq (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m))
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTEVF Fc ks m a rde dg r C Ci dg0 P Tc Ti f =
      exactTEV Fc ks m a rde dg r C Ci dg0 P Tc Ti f := by
  unfold exactTEVF exactTEV
  rw [exactTGF_eq]

/-- The rows `(θⁱ)′ mod P`, `i < N`, of the derivation matrix of the power basis (`none` when
`dThetaC` has no answer). -/
def nkRows (m : ℕ) (P : GPoly (LC (m + 1))) : Option (List (GPoly (LC (m + 1)))) :=
  (dThetaC (MOr Fc ks (m + 1)) P).map fun dθ ↦
    (List.range (P.length - 1)).map fun i ↦ dPowC (MOr Fc ks (m + 1)) P dθ i

/-- The data that `exactTG` hands to its exact test in a basis: the size, the matrix of the
basis `w = T θ` and the coordinates of the integrand, from the rows `tb`. -/
def tgW (m : ℕ) (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1))))
    (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1))))) :
    Option (ℕ × List (List (LC (m + 1))) × List (LC (m + 1))) :=
  let O1 := MOr Fc ks (m + 1)
  let N := P.length - 1
  let tm : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Tc.getD i []).getD j O1.zero
  let ti : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Ti.getD i []).getD j O1.zero
  if !(O1.isZero (O1.add (P.getD N O1.zero) (O1.neg O1.one))) || N = 0 ||
    !(prodIdC Fc ks m N tm ti && prodIdC Fc ks m N ti tm) then none else
  match tb with
  | none => none
  | some tb =>
    some (N, mwFast O1 N tm ti tb, (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦ O1.mul (f.getD k O1.zero) (ti k j)))

/-- **`exactTGF` is its exact test on the data `tgW` of the rows `nkRows`.** -/
theorem exactTGF_eq_tgW (m : ℕ)
    (wex : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → Option Bool)
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTGF Fc ks m wex P Tc Ti f =
      match tgW Fc ks m P Tc Ti f (nkRows Fc ks m P) with
      | none => none
      | some d => wex d.1 d.2.1 d.2.2 := by
  unfold exactTGF tgW nkRows
  dsimp only
  split_ifs
  · rfl
  rcases dThetaC (MOr Fc ks (m + 1)) P with _ | dθ <;> rfl

/-- **`traceC` from the rows `tb`.** -/
def traceCR (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1)))
    (tb : Option (List (GPoly (LC (m + 1))))) : Bool :=
  let O1 := MOr Fc ks (m + 1)
  let N := P.length - 1
  match tb with
  | none => false
  | some tb =>
    O1.isZero (O1.add (s.getD 0 O1.zero) (O1.neg (O1.natCast N))) &&
    (List.range N).all fun i ↦ O1.isZero (O1.add (lsumC O1 ((List.range N).map fun j ↦
      O1.mul ((tb.getD i []).getD j O1.zero) (s.getD j O1.zero)))
      (O1.neg (O1.deriv (s.getD i O1.zero))))

/-- **`traceCR` on the rows `nkRows` is `traceC`.** -/
theorem traceCR_eq (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1))) :
    traceCR Fc ks m P s (nkRows Fc ks m P) = traceC Fc ks m P s := by
  rw [← traceCF_eq]
  unfold traceCR traceCF nkRows
  dsimp only
  rcases dThetaC (MOr Fc ks (m + 1)) P with _ | dθ <;> rfl

end Curves.MT
