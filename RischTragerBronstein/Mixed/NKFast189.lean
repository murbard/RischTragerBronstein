import RischTragerBronstein.Mixed.NKExactWitTL
import RischTragerBronstein.Mixed.NKLogDecide

/-!
# The exact part and the trace check of the non-Kummer deciders, without recomputation (a189)

`exactTLSW` (the exact part in the basis `w = T θ`, with the witness) and `traceC` (the check of
the power sums) take the entries of the derivation matrix of the power basis from the *function*
`fun i j ↦ (dPowC O1 P dθ i).getD j 0`: every entry recomputes the row `(θⁱ)′ mod P` (a product
and a remainder of polynomials over `Fₘ(t)`), `N⁴` times for the matrix `(T′ + T M) T⁻¹` and `N²`
times for the trace check, and the rows of `T′ + T M` are recomputed for each column of `T⁻¹`.

* `exactTLSWF` — the same function with the rows `(θⁱ)′` and the matrix `T′ + T M` computed once;
  **`exactTLSWF_eq`**: `exactTLSWF = exactTLSW`.
* `traceCF` — the same check with the rows computed once; **`traceCF_eq`**: `traceCF = traceC`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX CPoly

/-- An entry of a table over `range N` is the value of the function. -/
lemma getD_map_range {α : Type*} (N : ℕ) (g : ℕ → α) (d : α) (k : ℕ) (hk : k < N) :
    ((List.range N).map g).getD k d = g k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

section Gen

variable {α : Type} (O : COps α)

/-- The matrix `(T′ + T M) T⁻¹` as `exactTLSW` computes it. -/
def mwSlow (N : ℕ) (tm ti mθ : ℕ → ℕ → α) : List (List α) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    lsumC O ((List.range N).map fun l ↦ O.mul (O.add (O.deriv (tm i l))
      (lsumC O ((List.range N).map fun k ↦ O.mul (tm i k) (mθ k l)))) (ti l j))

/-- The matrix `(T′ + T M) T⁻¹`, the rows `tb` of `M` and the matrix `T′ + T M` computed once. -/
def mwFast (N : ℕ) (tm ti : ℕ → ℕ → α) (tb : List (List α)) : List (List α) :=
  let A := (List.range N).map fun i ↦ (List.range N).map fun l ↦ O.add (O.deriv (tm i l))
    (lsumC O ((List.range N).map fun k ↦ O.mul (tm i k) ((tb.getD k []).getD l O.zero)))
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    lsumC O ((List.range N).map fun l ↦ O.mul ((A.getD i []).getD l O.zero) (ti l j))

lemma mwFast_eq (N : ℕ) (tm ti : ℕ → ℕ → α) (g : ℕ → List α) :
    mwFast O N tm ti ((List.range N).map g) =
      mwSlow O N tm ti (fun i j ↦ (g i).getD j O.zero) := by
  unfold mwFast mwSlow
  dsimp only
  refine List.map_congr_left fun i hi ↦ List.map_congr_left fun j _ ↦ ?_
  congr 1
  refine List.map_congr_left fun l hl ↦ ?_
  rw [getD_map_range N _ _ i (List.mem_range.mp hi), getD_map_range N _ _ l (List.mem_range.mp hl)]
  congr 3
  refine List.map_congr_left fun k hk ↦ ?_
  rw [getD_map_range N _ _ k (List.mem_range.mp hk)]

end Gen

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **`exactTLSW` without recomputation**: the rows `(θⁱ)′ mod P` and `T′ + T M` once. -/
def exactTLSWF (m : ℕ) (η : LC m) (solve : SysSolver m) (r : ℕ → ℤ) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) (gs : List (List (LC (m + 1)))) :
    Option (Option (List ℚ × List (LC (m + 1)))) :=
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
    let cw : List (LC (m + 1)) → List (LC (m + 1)) := fun g ↦ (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦ O1.mul (g.getD k O1.zero) (ti k j))
    (exactWRSLW Fc ks m η solve N (Mw.map fun l ↦ l.map (redC Fc ks m))
      ((cw f).map (redC Fc ks m)) (gs.map fun g ↦ (cw g).map (redC Fc ks m)) r).map
        (Option.map fun w ↦ (w.1, thetaY Fc ks m N Tc w.2))

/-- **`exactTLSWF` is `exactTLSW`.** -/
theorem exactTLSWF_eq (m : ℕ) (η : LC m) (solve : SysSolver m) (r : ℕ → ℤ)
    (P : GPoly (LC (m + 1))) (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1)))
    (gs : List (List (LC (m + 1)))) :
    exactTLSWF Fc ks m η solve r P Tc Ti f gs = exactTLSW Fc ks m η solve r P Tc Ti f gs := by
  unfold exactTLSWF exactTLSW
  dsimp only
  split_ifs
  · rfl
  rcases dThetaC (MOr Fc ks (m + 1)) P with _ | dθ
  · rfl
  dsimp only
  rw [mwFast_eq]
  rfl

/-- **`traceC` without recomputation**: the rows `(θⁱ)′ mod P` once. -/
def traceCF (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1))) : Bool :=
  let O1 := MOr Fc ks (m + 1)
  let N := P.length - 1
  match dThetaC O1 P with
  | none => false
  | some dθ =>
    let tb := (List.range N).map fun i ↦ dPowC O1 P dθ i
    O1.isZero (O1.add (s.getD 0 O1.zero) (O1.neg (O1.natCast N))) &&
    (List.range N).all fun i ↦ O1.isZero (O1.add (lsumC O1 ((List.range N).map fun j ↦
      O1.mul ((tb.getD i []).getD j O1.zero) (s.getD j O1.zero)))
      (O1.neg (O1.deriv (s.getD i O1.zero))))

/-- **`traceCF` is `traceC`.** -/
theorem traceCF_eq (m : ℕ) (P : GPoly (LC (m + 1))) (s : List (LC (m + 1))) :
    traceCF Fc ks m P s = traceC Fc ks m P s := by
  unfold traceCF traceC
  dsimp only
  rcases dThetaC (MOr Fc ks (m + 1)) P with _ | dθ
  · rfl
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [getD_map_range _ _ _ i (List.mem_range.mp hi)]

end Curves.MT
