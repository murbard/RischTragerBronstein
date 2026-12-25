import RischTragerBronstein.Mixed.NKDecidesTEV
import RischTragerBronstein.Mixed.NKFast210

/-!
# (a210) Candidates for `exactTEV`: the limits at `t = ∞` and `t = 0`, proposed

`exactTEV … dg r C C⁻¹ dg₀ P Tc Ti f` (`Mixed/NKExactTEV.lean`) is correct for **every**
parameter (`exactTEV_correct`, `nk_iffTEV`); it answers when the parameters describe the
derivation matrix of the basis `w = Tc θ` at the two places of the shape: at infinity, the
rescaled matrix (shifts `r`) has an upper triangular limit `Λ` with diagonal
`pᵢ a′ + qᵢ cᵢ′/cᵢ` (`dg`); at `t = 0`, the value `M₀` made upper triangular by a gauge `C`
with diagonal `p⁰ᵢ a′ + q⁰ᵢ c⁰ᵢ′/c⁰ᵢ`, `p⁰ᵢ` not a positive integer (`dg₀`). The existence of such
parameters is `exactTEV_exists`; until now the command line could only reach them by the
`Encodable` enumeration `searchTEV`, which never ends in practice (a193, Not done 4).

`candsE` **proposes** them (unverified code; every candidate is checked by `exactTEV` itself):

* bases `Tc` (`basesE`): the basis normal at infinity of the shape (`nkTc`, `nkTi`), then the
  identity;
* shifts `r` in a small box, the smallest first;
* the gauge at `0`: the permutation matrices (`C`, `C⁻¹ = Cᵀ`), the diagonal of `C M₀ Cᵀ` read
  as `p a′ + q c′/c` (`decompE`: `c` the leading or trailing coefficient of `a₀`, or `1`;
  `q ∈ k/n`; `p` read by `ratValC` and the identity confirmed by the zero test);
* the diagonal at infinity: the limit matrix `lamCE` of the `W`-system that `exactWREV` builds
  (the same computation, repeated here), read in the same way.

`searchTEVQ` tries the candidates in turn (lazily: a candidate is computed only when the ones
before it gave no answer), sharing with the checker the data of `exactTG` (`tgW`: the matrix of
the basis, computed once per basis from the rows `nkRows`, computed once);
**`searchTEVQ_sound`**: an answer is the answer of `exactTEV` for some parameters, so `nk_iffTEV`
applies to it.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The permutations of a list (with fuel: the length). -/
def permsF : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, l => if l.isEmpty then [[]] else
      l.flatMap fun a ↦ (permsF k (l.erase a)).map (a :: ·)

/-- The identity matrix of level `m + 1`, `N × N`. -/
def idC1 (m N : ℕ) : List (List (LC (m + 1))) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if i = j then (MOr Fc ks (m + 1)).one else (MOr Fc ks (m + 1)).zero

/-- The permutation matrix of level `m` with rows `e_{σ i}`. -/
def permC (m N : ℕ) (σ : List ℕ) : List (List (LC m)) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if j = σ.getD i 0 then (MO Fc ks m).one else (MO Fc ks m).zero

/-- The transpose of a code matrix of level `m`. -/
def transpC (m N : ℕ) (C : List (List (LC m))) : List (List (LC m)) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦ cget Fc ks m C j i

/-- **A diagonal entry read as `p a′ + q c′/c`** (unverified reading, confirmed by the zero test
against the code the checkers use, `fCode (frE a 0 (p, q, c))`): `c` among `cs`, `q = k/n` with
`|k| ≤ 2n`, `p` the rational value (`ratValC`) of `(v − q c′/c)/a′`. -/
def decompE (m : ℕ) (a : LC m) (n : ℕ) (cs : List (LC m)) (v : LC m) :
    Option (ℚ × ℚ × LC m) :=
  let O := MO Fc ks m
  let ad := O.deriv a
  let qs : List ℚ := (List.range (4 * n + 1)).map fun k ↦ (((k : ℤ) - 2 * n : ℤ) : ℚ) / n
  (cs.flatMap fun c ↦ qs.map fun q ↦ (q, c)).findSome? fun qc ↦
    let w := O.mul (O.add v (O.neg (O.mul (mcst Fc ks m qc.1) (etaOf O qc.2)))) (O.inv ad)
    match ratValC Fc ks m w with
    | some p =>
      if O.isZero (O.add v (O.neg (fCode O (frE Fc ks m a 0 (p, qc.1, qc.2))))) then
        some (p, qc.1, qc.2)
      else none
    | none => none

/-- The candidates `c` of `decompE` from the curve: `1`, the leading and the trailing coefficient
of `a₀` (the branches `θ ∼ (−c tᵈ)^{1/n}` above `t = ∞` and `t = 0`). -/
def csE (m : ℕ) (Pp : List (GPoly (LC m))) : List (LC m) :=
  let O := MO Fc ks m
  let a0 := GPoly.trim O (Pp.getD 0 [])
  [O.one, leadG O a0, a0.getD (trailG O a0) O.one]

/-- **The gauge at `t = 0`** (`zeroOKV`): a permutation `C` (inverse `Cᵀ`) for which
`C M₀ Cᵀ − C′ Cᵀ` is upper triangular, and its diagonal read by `decompE` with `p⁰` not a
positive integer. -/
def gauge0E (m : ℕ) (a : LC m) (N : ℕ) (cs : List (LC m)) (q : GPoly (LC m))
    (A0 : Fin N → Fin N → GPoly (LC m)) :
    Option (List (List (LC m)) × List (List (LC m)) × List (ℚ × ℚ × LC m)) :=
  let O := MO Fc ks m
  (permsF N (List.range N)).findSome? fun σ ↦
    let C := permC Fc ks m N σ
    let Ci := transpC Fc ks m N C
    let low := (List.finRange N).all fun i : Fin N ↦ (List.finRange N).all fun j : Fin N ↦
      !decide (j < i) || O.isZero (gaugeT Fc ks m N q A0 C Ci i j)
    if !low then none else
    let dg0 := (List.finRange N).mapM fun i : Fin N ↦
      decompE Fc ks m a N cs (gaugeT Fc ks m N q A0 C Ci i i)
    match dg0 with
    | some d =>
      if d.all (fun e ↦ decide (e.1.den ≠ 1 ∨ e.1 ≤ 0)) then some (C, Ci, d) else none
    | none => none

/-- The diagonal data at infinity for the shifts `r` (repeating `exactWREV` and `exactWE` up to
the limit matrix `lamCE` that `expSysV` checks): `none` when the limit is not upper triangular or
a diagonal entry is not read by `decompE`. -/
def dgInfE (m : ℕ) (a : LC m) (cs : List (LC m)) (N : ℕ) (Mc : List (List (LC (m + 1))))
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
  let Λ := lamCE Fc ks m a N A0 q' hq' [G] 0
  let up := (List.finRange N).all fun i : Fin N ↦ (List.finRange N).all fun j : Fin N ↦
    !decide ((j : ℕ) < i) || O.isZero (Λ i j)
  if !up then none else
  (List.finRange N).mapM fun i : Fin N ↦ decompE Fc ks m a N cs (Λ i i)

/-- The shifts tried: `r₀ = 0`, the others in `{−1, 0, 1, 2}`, the smallest `∑ |rᵢ|` first. -/
def shiftsE (N : ℕ) : List (List ℤ) :=
  let box : List (List ℤ) := (List.range (N - 1)).foldr (fun _ acc ↦
    acc.flatMap fun v ↦ ([0, 1, -1, 2] : List ℤ).map fun k ↦ v ++ [k]) [[0]]
  box.mergeSort fun u v ↦ decide ((u.map Int.natAbs).sum ≤ (v.map Int.natAbs).sum)

/-- The part of a candidate that depends on the basis: shifts, diagonal data at infinity, the
gauge at `0` and its diagonal data. -/
abbrev CandW (m : ℕ) :=
  List ℤ × List (ℚ × ℚ × LC m) × List (List (LC m)) × List (List (LC m)) × List (ℚ × ℚ × LC m)

/-- **The candidates** `(r, dg, C, C⁻¹, dg₀)` for a basis, from the reduced matrix `Mc` of the
basis and the coordinates `fc` of the integrand (the data `tgW` of `exactTG`), as thunks
(computed only when tried; the data that do not depend on the shifts once). -/
def candsE (m : ℕ) (a : LC m) (Pp : List (GPoly (LC m))) (N : ℕ)
    (Mc : List (List (LC (m + 1)))) (fc : List (LC (m + 1))) : List (Unit → Option (CandW m)) :=
  let O := MO Fc ks m
  let O1 := MOr Fc ks (m + 1)
  let cs := csE Fc ks m Pp
  let pre : Thunk (Option (GPoly (LC m) × GPoly (LC m) × ℕ × List (List (LC m)) ×
      List (List (LC m)) × List (ℚ × ℚ × LC m))) :=
    Thunk.mk fun _ ↦ do
      let M : List (List (LC (m + 1))) := (List.range N).map fun i ↦
        (List.range N).map fun j ↦ (Mc.getD i []).getD j O1.zero
      let q := lcmGL O (M.flatten.map Prod.snd)
      let hq := lcmGL O (fc.map Prod.snd)
      if O.isZero (q.getD 0 O.zero) then none
      let A0 : Fin N → Fin N → GPoly (LC m) := fun j i ↦
        GPoly.mul O ((M.getD i []).getD j O1.zero).1 (cofC O q ((M.getD i []).getD j O1.zero).2).2
      let (C, Ci, dg0) ← gauge0E Fc ks m a N cs q A0
      let B ← indBound237 Fc ks m (degG O q) N q (DzLC O O.zero (O.deriv a) q) A0
      pure (q, hq, B, C, Ci, dg0)
  (shiftsE N).map fun rl ↦ fun _ ↦ do
    let (q, hq, B, C, Ci, dg0) ← pre.get
    let r : ℕ → ℤ := fun i ↦ rl.getD i 0
    let dg ← dgInfE Fc ks m a cs N Mc fc q hq B r
    pure (rl, dg, C, Ci, dg0)

/-- The bases tried: the basis normal at infinity of the shape (`nkTc`, `nkTi`), then the
powers of `θ`. -/
def basesE (m : ℕ) (Pp : List (GPoly (LC m))) :
    List (List (List (LC (m + 1))) × List (List (LC (m + 1)))) :=
  [(nkTc Fc ks m Pp, nkTi Fc ks m Pp), (idC1 Fc ks m Pp.length, idC1 Fc ks m Pp.length)]

/-- **The search over the proposed candidates**: for each basis, the data of `exactTG` once
(`tgW`, from the rows `tb`), the candidates generated from them (`gen`, unverified), each tried
with `exactWREV`. -/
def searchTEVQ (m : ℕ) (a : LC m) (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m))) :
    Option Bool :=
  bases.findSome? fun TT ↦
    match tgW Fc ks m P TT.1 TT.2 f tb with
    | none => none
    | some d =>
      (gen d.1 (d.2.1.map fun l ↦ l.map (redC Fc ks m)) (d.2.2.map (redC Fc ks m))).findSome?
        fun g ↦ match g () with
          | none => none
          | some c => exactWREV Fc ks m a rde c.2.1 d.1 (d.2.1.map fun l ↦ l.map (redC Fc ks m))
              (d.2.2.map (redC Fc ks m)) (fun i ↦ c.1.getD i 0) c.2.2.1 c.2.2.2.1 c.2.2.2.2

/-- **Soundness of the proposals**: an answer of `searchTEVQ` on the rows `nkRows` is an answer
of `exactTEV`, whatever the bases and the generator. -/
lemma searchTEVQ_sound (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1)))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m)))
    (b : Bool)
    (h : searchTEVQ Fc ks m a rde P f (nkRows Fc ks m P) bases gen = some b) :
    ∃ (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m)))
      (dg0 : List (ℚ × ℚ × LC m)) (Tc Ti : List (List (LC (m + 1)))),
      exactTEV Fc ks m a rde dg r C Ci dg0 P Tc Ti f = some b := by
  obtain ⟨TT, -, hT⟩ := List.exists_of_findSome?_eq_some h
  split at hT
  · exact absurd hT (by simp)
  rename_i d hd
  obtain ⟨g, -, hg⟩ := List.exists_of_findSome?_eq_some hT
  split at hg
  · exact absurd hg (by simp)
  rename_i c hc
  refine ⟨c.2.1, fun i ↦ c.1.getD i 0, c.2.2.1, c.2.2.2.1, c.2.2.2.2, TT.1, TT.2, ?_⟩
  rw [← exactTEVF_eq]
  unfold exactTEVF
  rw [exactTGF_eq_tgW, hd]
  exact hg

end Codes

end Curves.MT
