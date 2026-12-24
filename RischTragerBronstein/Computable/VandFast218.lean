import RischTragerBronstein.Computable.VandTrue
import RischTragerBronstein.Computable.SysIndC

/-!
# (a218) The indicial bound without the interpolation check, the Lagrange basis once

`indBound`/`indBound2` (the bound on the indicial roots of a system, used by every exact test of
the non-Kummer deciders) first evaluate `vandCheck (d n)`, the check `∑ₖ (ℓₖ)ⱼ kˡ = δⱼₗ` of the
Lagrange basis at `0, …, d n`, in time `O((d n)⁴)` operations on rationals: 5.5 s of the first
10 s for `y⁴ + eˣ y = eˣ + e³ˣ`. The check is **proved** to hold for every `N`
(`vandCheck_true`, `Computable/VandTrue.lean`), so the compiled code may return `true` at once
(`vandCheck_eq_true218`, `@[csimp]`).

`indCoeffsC` computed the basis polynomial `ℓₖ` anew for every pair `(j, k)`, and each value
`ρ(k)` of the indicial norm (`indValC`) by two Laplace expansions (`detF`) on matrices given as
functions, whose entries were recomputed at every access (the cofactor of a denominator for
`A₀`; a product and a division of polynomials for the multiplication matrix modulo `q`).
`indCoeffsC218` computes the list of the `ℓₖ` once and the values by `indValC218`, on a table of
`A₀` and on the columns of the multiplication matrix (`indValC218_eq`, `indCoeffsC_eq_218`,
`@[csimp]`).

Both are equalities of functions: no value changes.
-/

namespace Tower.Sys

/-- The constant `true`. -/
def vandTrue218 (_ : ℕ) : Bool := true

/-- **The compiled `vandCheck` is `true`** (`vandCheck_true`). -/
@[csimp] theorem vandCheck_eq_true218 : @vandCheck = @vandTrue218 :=
  funext vandCheck_true

lemma getD_map_finRange218 {n : ℕ} {β : Type*} (f : Fin n → β) (z : β) (i : Fin n) :
    ((List.finRange n).map f).getD (i : ℕ) z = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

/-- `indValC` on data: the matrix `A₀` as a table `A0t`, the columns of the multiplication
matrix of the determinant modulo `q` computed once each (in `indValC` every access to an entry
by the Laplace expansion `detF` recomputed the entry: a product and a division of polynomials
for the multiplication matrix, the cofactor of a denominator for `A₀`). -/
def indValC218 {α : Type*} (O : COps α) (d n : ℕ) (q dq : GPoly α)
    (A0t : List (List (GPoly α))) (k : ℕ) : α :=
  let kd := GPoly.mul O [O.natCast k] dq
  let P := pdetC O n (fun (i j : Fin n) ↦
    if i = j then GPoly.sub O ((A0t.getD (i : ℕ) []).getD (j : ℕ) []) kd
    else (A0t.getD (i : ℕ) []).getD (j : ℕ) [])
  let cols := (List.range d).map fun j ↦
    (GPoly.divMod O (GPoly.mul O P (GPoly.monomial O j O.one)) q).2
  detF O.zero O.one O.add O.mul O.neg d
    (fun (i j : Fin d) ↦ (cols.getD (j : ℕ) []).getD (i : ℕ) O.zero)

/-- **`indValC218` on the table of `A₀` is `indValC`.** -/
theorem indValC218_eq {α : Type*} (O : COps α) (d n : ℕ) (q dq : GPoly α)
    (A0 : Fin n → Fin n → GPoly α) (k : ℕ) :
    indValC218 O d n q dq ((List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ A0 i j) k =
      indValC O d n q dq A0 k := by
  unfold indValC218 indValC
  dsimp only
  have hA : (fun (i j : Fin n) ↦
      if i = j then GPoly.sub O ((((List.finRange n).map fun i ↦ (List.finRange n).map
        fun j ↦ A0 i j).getD (i : ℕ) []).getD (j : ℕ) []) (GPoly.mul O [O.natCast k] dq)
      else (((List.finRange n).map fun i ↦ (List.finRange n).map
        fun j ↦ A0 i j).getD (i : ℕ) []).getD (j : ℕ) []) = indMatC O dq A0 k := by
    funext i j
    unfold indMatC
    rw [getD_map_finRange218 (fun i ↦ (List.finRange n).map fun j ↦ A0 i j) [] i,
      getD_map_finRange218 (fun j ↦ A0 i j) [] j]
  rw [hA]
  congr 1
  funext i j
  unfold multMatC
  have hc : ((List.range d).map fun j ↦ (GPoly.divMod O (GPoly.mul O
      (pdetC O n (indMatC O dq A0 k)) (GPoly.monomial O j O.one)) q).2).getD (j : ℕ) [] =
      (GPoly.divMod O (GPoly.mul O (pdetC O n (indMatC O dq A0 k))
        (GPoly.monomial O (j : ℕ) O.one)) q).2 := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rw [hc]

/-- `indCoeffsC` with the Lagrange basis computed once and the values by `indValC218`. -/
def indCoeffsC218 {α : Type*} (O : COps α) (rc : ℚ → α) (d n : ℕ) (q dq : GPoly α)
    (A0 : Fin n → Fin n → GPoly α) : List α :=
  let A0t := (List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ A0 i j
  let vals := (List.range (d * n + 1)).map (indValC218 O d n q dq A0t)
  let Ls := (List.range (d * n + 1)).map (lagrangeL (d * n))
  (List.range (d * n + 1)).map fun j ↦
    ((List.range (d * n + 1)).map fun k ↦
      O.mul (rc ((Ls.getD k []).getD j 0)) (vals.getD k O.zero)).foldr O.add O.zero

/-- **`indCoeffsC` is `indCoeffsC218`.** -/
@[csimp] theorem indCoeffsC_eq_218 : @indCoeffsC = @indCoeffsC218 := by
  funext α O rc d n q dq A0
  unfold indCoeffsC indCoeffsC218
  dsimp only
  have hv : (List.range (d * n + 1)).map (indValC218 O d n q dq
      ((List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ A0 i j)) =
      (List.range (d * n + 1)).map (indValC O d n q dq A0) :=
    List.map_congr_left fun k _ ↦ indValC218_eq O d n q dq A0 k
  rw [hv]
  refine List.map_congr_left fun j _ ↦ ?_
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  have hL : ((List.range (d * n + 1)).map (lagrangeL (d * n))).getD k [] = lagrangeL (d * n) k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  rw [hL]

end Tower.Sys
