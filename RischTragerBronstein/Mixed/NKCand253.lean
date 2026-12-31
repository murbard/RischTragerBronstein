import RischTragerBronstein.Mixed.NKCand230

/-!
# (a253) The order of the bases and of the shifts tried for the exact part over an exponential

Unverified proposals (every candidate is checked by the exact test it is handed to; nothing in
this file needs a proof).

`basesE230` tries the basis `nkTc` (normal at infinity) first, then `nkTc0` (normal at `t = 0`),
then the powers of `θ`; the matrix of `nkTc` is computed (`tgWQ`) and thrown away whenever it has
a pole at `t = 0`, and for every basis the shifts are tried in one order (`shiftsE230`), each
refusal costing the degree test of `dgInfE230`.

* `poleTc253`: the prediction of a pole at `t = 0` of the matrix of `nkTc`, from the exponents:
  with `wᵢ = θⁱ/t^{⌊i d₀/n⌋}` (order `ρᵢ/n` at the place above `0`, `ρᵢ = i d₀ mod n`) and
  `θⁱ/t^{⌊i d/n⌋} = t^{-sᵢ} wᵢ`, the entry `(i, j)` of the matrix of `nkTc` is `t^{sⱼ - sᵢ}` times
  that of `w`, which is regular at `0` and vanishes there when `ρⱼ < ρᵢ`: a pole is predicted
  when `sᵢ - sⱼ ≥ 2`, or `sᵢ - sⱼ = 1` and `ρᵢ < ρⱼ`, for some `i ≠ j`.
* `shiftsE253 … k p`: the shifts of `shiftsE230` for the basis `θ^{p i}/t^{k i}`, those for which
  the rescaled basis `θ^{p i}/t^{k i + r i}` has orders at infinity `(k i + r i) - p i d/n` within
  a range `< 1` first (the others cannot make the rescaled matrix regular at infinity unless
  entries vanish).
* `candsE253`: `candsE230` with the shifts in that order.
* `basesG253`: the bases of `basesE230`, each with its generator of candidates; the basis normal
  at `t = 0` first when `poleTc253` holds.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The prediction: the matrix of the basis `nkTc` has a pole at `t = 0`. -/
def poleTc253 (n d d0 : ℕ) : Bool :=
  (List.range n).any fun i ↦ (List.range n).any fun j ↦
    let si := i * d / n - i * d0 / n
    let sj := j * d / n - j * d0 / n
    i != j && (decide (sj + 2 ≤ si) || (si == sj + 1 && decide (i * d0 % n < j * d0 % n)))

/-- The shifts of `shiftsE230` for the basis `θ^{p i}/t^{k i}`: first those for which the orders
at infinity of the rescaled basis lie within a range `< 1`. -/
def shiftsE253 (m : ℕ) (Pp : List (GPoly (LC m))) (k p : ℕ → ℕ) : List (List ℤ) :=
  let n := Pp.length
  let d := degG (MO Fc ks m) (Pp.getD 0 [])
  let ok : List ℤ → Bool := fun rl ↦
    let o : List ℤ := (List.range n).map fun i ↦
      (n : ℤ) * ((k i : ℤ) + rl.getD i 0) - ((p i * d : ℕ) : ℤ)
    decide (o.foldr max (o.getD 0 0) - o.foldr min (o.getD 0 0) < (n : ℤ))
  let all := shiftsE230 Fc ks m Pp
  all.filter ok ++ all.filter fun rl ↦ !ok rl

/-- **The candidates** of `candsE230` with the shifts in the order of `shiftsE253` (a copy of
`candsE230` with the list of shifts as a parameter). -/
def candsE253 (m : ℕ) (a : LC m) (Pp : List (GPoly (LC m))) (k p : ℕ → ℕ) (N : ℕ)
    (Mc : List (List (LC (m + 1)))) (fc : List (LC (m + 1))) : List (Unit → Option (CandW m)) :=
  let O := MO Fc ks m
  let O1 := MOr Fc ks (m + 1)
  let cs := csE Fc ks m Pp
  let M : List (List (LC (m + 1))) := (List.range N).map fun i ↦
    (List.range N).map fun j ↦ (Mc.getD i []).getD j O1.zero
  let q := lcmGL O (M.flatten.map Prod.snd)
  let hq := lcmGL O (fc.map Prod.snd)
  let A0 : Fin N → Fin N → GPoly (LC m) := fun j i ↦
    GPoly.mul O ((M.getD i []).getD j O1.zero).1 (cofC O q ((M.getD i []).getD j O1.zero).2).2
  let pre : Thunk (Option (List (List (LC m)) × List (List (LC m)) × List (ℚ × ℚ × LC m))) :=
    Thunk.mk fun _ ↦
      if O.isZero (q.getD 0 O.zero) then none else gauge0E Fc ks m a N cs q A0
  let preB : Thunk (Option ℕ) := Thunk.mk fun _ ↦
    indBound237 Fc ks m (degG O q) N q (DzLC O O.zero (O.deriv a) q) A0
  let sh := shiftsE253 Fc ks m Pp k p
  (sh.map fun rl ↦ fun _ ↦ do
    let (C, Ci, dg0) ← pre.get
    let r : ℕ → ℤ := fun i ↦ rl.getD i 0
    let dg ← dgInfE230 Fc ks m a cs N Mc fc q hq 0 r
    pure (rl, dg, C, Ci, dg0)) ++
  (sh.map fun rl ↦ fun _ ↦ do
    let (C, Ci, dg0) ← pre.get
    let B ← preB.get
    if B = 0 then none
    let r : ℕ → ℤ := fun i ↦ rl.getD i 0
    let dg ← dgInfE230 Fc ks m a cs N Mc fc q hq B r
    pure (rl, dg, C, Ci, dg0))

/-- A basis `(T, T⁻¹)` with its generator of candidates. -/
abbrev BasisG253 (m : ℕ) := List (List (LC (m + 1))) × List (List (LC (m + 1))) ×
  (ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m)))

/-- The bases of `basesE230`, each with the candidates `candsE253` for its exponents; the basis
normal at `t = 0` (the powers of `θ` when they are that basis) before `nkTc` when a pole of the
matrix of `nkTc` at `t = 0` is predicted (`poleTc253`). -/
def basesG253 (m : ℕ) (a : LC m) (Pp : List (GPoly (LC m))) : List (BasisG253 m) :=
  let n := Pp.length
  let d := degG (MO Fc ks m) (Pp.getD 0 [])
  let d0 := trailG (MO Fc ks m) (Pp.getD 0 [])
  let π := nkOrd n d
  let bT : BasisG253 m := (nkTc Fc ks m Pp, nkTi Fc ks m Pp,
    candsE253 Fc ks m a Pp (fun r ↦ π.getD r 0 * d / n) (fun r ↦ π.getD r 0))
  let b0 : List (BasisG253 m) := if (n - 1) * d0 / n = 0 then [] else
    [(nkTc0 Fc ks m Pp, nkTi0 Fc ks m Pp, candsE253 Fc ks m a Pp (fun i ↦ i * d0 / n) id)]
  let bI : BasisG253 m := (idC1 Fc ks m n, idC1 Fc ks m n,
    candsE253 Fc ks m a Pp (fun _ ↦ 0) id)
  if poleTc253 n d d0 then b0 ++ [bI, bT] else [bT] ++ b0 ++ [bI]

end Codes

end Curves.MT
