import RischTragerBronstein.Mixed.NKCandE210
import RischTragerBronstein.Mixed.NKSearchTRE

/-!
# (a230) Candidates for the exact part over an exponential: more bases and shifts, and `PreTRE`

Unverified proposals (every candidate is checked by the exact test it is handed to):

* `nkTc0`, `nkTi0`: the basis `θⁱ / t^{⌊i d₀/n⌋}`, normal at the place above `t = 0`;
  `basesE230`: `nkTc` (normal at infinity), `nkTc0`, the powers of `θ`;
* `shiftsE230`: the shifts read on the degrees (`θⁱ ∼ t^{i d/n}` at infinity), then the box
  `shiftsE` of a210; `dgInfE230`: `dgInfE` of a210 with the degree test of `expSysV` first;
  `candsE230`: the candidates `candsE` of a210 with these shifts and `dgInfE230`;
* `preTRE`: **candidates `PreTRE` for `exactTRE`** (`searchTREP`, `nk_decidesTREP`): the basis
  `nkTc0` (its residue matrix at `t = 0` has the eigenvalues `i d₀/n − ⌊i d₀/n⌋ ∈ [0, 1) ∩ (1/n)ℤ`,
  so `N₀ = n`), the shifts `⌈i d/n⌉ − ⌊i d₀/n⌋` (then `⌊i d/n⌋ − ⌊i d₀/n⌋`), and for `C` the
  permutation that orders the basis by its order at infinity (both directions).

Nothing in this file needs a proof.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The basis `θⁱ / t^{⌊i d₀/n⌋}`, `d₀ = ord₀ a₀`: integral and normal at the place above
`t = 0` of the shape `nkShape0` (the exponents `i d₀/n − ⌊i d₀/n⌋` lie in `[0, 1)`), and its
inverse. -/
def nkTc0 (m : ℕ) (Pp : List (GPoly (LC m))) : List (List (LC (m + 1))) :=
  let n := Pp.length
  let d0 := trailG (MO Fc ks m) (Pp.getD 0 [])
  (List.range n).map fun r ↦ (List.range n).map fun c ↦
    if c = r then tInvPowC Fc ks m (r * d0 / n) else (MOr Fc ks (m + 1)).zero
@[inherit_doc nkTc0]
def nkTi0 (m : ℕ) (Pp : List (GPoly (LC m))) : List (List (LC (m + 1))) :=
  let n := Pp.length
  let d0 := trailG (MO Fc ks m) (Pp.getD 0 [])
  (List.range n).map fun r ↦ (List.range n).map fun c ↦
    if c = r then tPowC Fc ks m (r * d0 / n) else (MOr Fc ks (m + 1)).zero

/-- **The shifts tried** (unverified proposals): `0` (the basis `nkTc`, normal at infinity);
the orders at infinity of the powers of `θ` (`θⁱ ∼ t^{i d/n}`, `d = deg a₀`), each rounded down
or up (every combination, at most 32), for the basis `nkTc0` and for the powers of `θ`; then
the box `shiftsE` of a210. The box alone has no shift for the powers of `θ` on
`y³ + (eˣ + e³ˣ) y = eˣ + e⁵ˣ` (the shifts `(0, 2, 3)` are needed: `⌈5/3⌉`, `⌊10/3⌋`), and the
basis `nkTc` has a pole at `t = 0` there. -/
def shiftsE230 (m : ℕ) (Pp : List (GPoly (LC m))) : List (List ℤ) :=
  let n := Pp.length
  let d := degG (MO Fc ks m) (Pp.getD 0 [])
  let d0 := trailG (MO Fc ks m) (Pp.getD 0 [])
  -- the combinations of `⌊i d/n⌋ − bᵢ` and `⌈i d/n⌉ − bᵢ`, `i ≥ 1` (`0` at `i = 0`)
  let combos : (ℕ → ℤ) → List (List ℤ) := fun b ↦
    ((List.range (n - 1)).foldl (fun acc i ↦
      let lo : ℤ := (((i + 1) * d / n : ℕ) : ℤ) - b (i + 1)
      let hi : ℤ := ((((i + 1) * d + n - 1) / n : ℕ) : ℤ) - b (i + 1)
      if lo = hi then acc.map (· ++ [lo])
      else acc.flatMap fun v ↦ [v ++ [lo], v ++ [hi]]) [[0]]).take 32
  let first := ([List.replicate n (0 : ℤ)] ++ combos (fun i ↦ ((i * d0 / n : ℕ) : ℤ)) ++
    combos (fun _ ↦ 0)).eraseDups
  first ++ (shiftsE n).filter fun v ↦ !first.contains v

/-- `dgInfE` of a210 with the degree test of `expSysV` made first (the matrix of the
`W`-system has no pole at infinity): a shift that `exactWREV` would refuse on that test is
refused here, before the exact test is run on it (seconds). -/
def dgInfE230 (m : ℕ) (a : LC m) (cs : List (LC m)) (N : ℕ) (Mc : List (List (LC (m + 1))))
    (fc : List (LC (m + 1))) (q hq : GPoly (LC m)) (B : ℕ) (r : ℕ → ℤ) :
    Option (List (ℚ × ℚ × LC m)) :=
  let O := MO Fc ks m
  let bc := O.deriv a
  let R := ((List.range N).map fun i ↦ (-r i).toNat).foldr max 0
  let E := GPoly.mul O (GPoly.mul O hq (sysPowC O q B)) (sysPowC O (tX Fc ks m) R)
  let Mr := (rescaleME Fc ks m bc N Mc r).map fun l ↦ l.map (redC Fc ks m)
  let fr := (rescaleF Fc ks m N fc r).map (redC Fc ks m)
  let O1 := (MO Fc ks (m + 1)).normalizeBy (redL Fc ks (m + 1))
  let M : List (List (LC (m + 1))) := (List.range N).map fun i ↦
    (List.range N).map fun j ↦ (Mr.getD i []).getD j O1.zero
  let ent := M.flatten
  let q' := lcmGL O (ent.map Prod.snd)
  let hq' := lcmGL O (fr.map Prod.snd ++ [E])
  let A0 : Fin N → Fin N → GPoly (LC m) := fun j i ↦
    GPoly.mul O ((M.getD i []).getD j O1.zero).1 (cofC O q' ((M.getD i []).getD j O1.zero).2).2
  let G : Fin N → GPoly (LC m) := fun j ↦
    GPoly.mul O (fr.getD j O1.zero).1 (cofC O hq' (fr.getD j O1.zero).2).2
  let W := wSysE Fc ks m bc N A0 q' hq' [G] 0
  let δ := degG O W.a
  let okD := W.BWl.all fun l ↦ l.all fun p ↦ decide ((GPoly.trim O p).length ≤ δ + 1)
  if !okD then none else
  let ld := O.inv (leadG O W.a)
  let Λ : Fin N → Fin N → LC m := fun i j ↦
    O.add (O.mul ld ((W.BW i j).getD δ O.zero))
      (if i = j then O.mul (mcst Fc ks m (degG O W.Den)) bc else O.zero)
  let up := (List.finRange N).all fun i : Fin N ↦ (List.finRange N).all fun j : Fin N ↦
    !decide ((j : ℕ) < i) || O.isZero (Λ i j)
  if !up then none else
  (List.finRange N).mapM fun i : Fin N ↦ decompE Fc ks m a N cs (Λ i i)

/-- **The candidates** `(r, dg, C, C⁻¹, dg₀)` for a basis (`candsE` of a210 with the shifts
`shiftsE230`), from the reduced matrix `Mc` of the
basis and the coordinates `fc` of the integrand (the data `tgW` of `exactTG`), as thunks
(computed only when tried; the data that do not depend on the shifts once). The indicial
bound of `exactWREV` (`indBound237`, seconds; the exact test computes it again) is guessed `0`
in a first pass and computed only if no candidate of that pass is accepted. -/
def candsE230 (m : ℕ) (a : LC m) (Pp : List (GPoly (LC m))) (N : ℕ)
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
  -- the indicial bound of `exactWREV`: guessed `0` in the first pass (the exact test computes
  -- it and refuses a diagonal read with the wrong bound), computed for the second pass
  let preB : Thunk (Option ℕ) := Thunk.mk fun _ ↦
    indBound237 Fc ks m (degG O q) N q (DzLC O O.zero (O.deriv a) q) A0
  ((shiftsE230 Fc ks m Pp).map fun rl ↦ fun _ ↦ do
    let (C, Ci, dg0) ← pre.get
    let r : ℕ → ℤ := fun i ↦ rl.getD i 0
    let dg ← dgInfE230 Fc ks m a cs N Mc fc q hq 0 r
    pure (rl, dg, C, Ci, dg0)) ++
  ((shiftsE230 Fc ks m Pp).map fun rl ↦ fun _ ↦ do
    let (C, Ci, dg0) ← pre.get
    let B ← preB.get
    if B = 0 then none
    let r : ℕ → ℤ := fun i ↦ rl.getD i 0
    let dg ← dgInfE230 Fc ks m a cs N Mc fc q hq B r
    pure (rl, dg, C, Ci, dg0))

/-- The bases tried: the basis normal at infinity of the shape (`nkTc`), the basis normal at
`t = 0` (`nkTc0`, when it is not the powers of `θ`), the powers of `θ`. -/
def basesE230 (m : ℕ) (Pp : List (GPoly (LC m))) :
    List (List (List (LC (m + 1))) × List (List (LC (m + 1)))) :=
  let n := Pp.length
  let d0 := trailG (MO Fc ks m) (Pp.getD 0 [])
  [(nkTc Fc ks m Pp, nkTi Fc ks m Pp)] ++
    (if (n - 1) * d0 / n = 0 then [] else [(nkTc0 Fc ks m Pp, nkTi0 Fc ks m Pp)]) ++
    [(idC1 Fc ks m n, idC1 Fc ks m n)]

/-- The permutation matrix over `ℚ` with rows `e_{σ i}`. -/
def permQ (N : ℕ) (σ : List ℕ) : List (List ℚ) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦ if j = σ.getD i 0 then 1 else 0

/-- The transpose of a rational matrix given as lists. -/
def transpQ (N : ℕ) (C : List (List ℚ)) : List (List ℚ) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦ (C.getD j []).getD i 0

/-- **Candidates for `exactTRE`** (unverified): the basis `nkTc0`, the shifts
`⌈i d/n⌉ − ⌊i d₀/n⌋` and `⌊i d/n⌋ − ⌊i d₀/n⌋`, `N₀ = n`, and the permutations ordering the
rescaled basis by its order at infinity, decreasing and increasing (`C⁻¹ = Cᵀ`). -/
def preTRE (m : ℕ) (Pp : List (GPoly (LC m))) : List (PreTRE m) :=
  let n := Pp.length
  let d := degG (MO Fc ks m) (Pp.getD 0 [])
  let d0 := trailG (MO Fc ks m) (Pp.getD 0 [])
  let Tc := nkTc0 Fc ks m Pp
  let Ti := nkTi0 Fc ks m Pp
  let ce : List ℤ := (List.range n).map fun i ↦
    (((i * d + n - 1) / n : ℕ) : ℤ) - ((i * d0 / n : ℕ) : ℤ)
  let fl : List ℤ := (List.range n).map fun i ↦ ((i * d / n : ℕ) : ℤ) - ((i * d0 / n : ℕ) : ℤ)
  -- `n` times the order at infinity of `t^{-⌈i d/n⌉} θⁱ`, and of `t^{-⌊i d/n⌋} θⁱ`
  let vc : ℕ → ℕ := fun i ↦ (n - i * d % n) % n
  let vf : ℕ → ℕ := fun i ↦ i * d % n
  let srt : (ℕ → ℕ) → Bool → List ℕ := fun v up ↦
    (List.range n).mergeSort fun i j ↦ if up then decide (v i ≤ v j) else decide (v j ≤ v i)
  let cs : List (List ℤ × List ℕ) :=
    [(ce, srt vc false), (ce, srt vc true), (fl, srt vf true), (fl, srt vf false)]
  cs.eraseDups.map fun c ↦
    (Tc, Ti, fun i ↦ c.1.getD i 0, n, permQ n c.2, transpQ n (permQ n c.2))

end Codes

end Curves.MT
