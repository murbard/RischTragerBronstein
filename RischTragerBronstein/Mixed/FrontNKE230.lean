import RischTragerBronstein.Mixed.FrontNKEW218
import RischTragerBronstein.Mixed.NKDecidesTEVQ230
import RischTragerBronstein.Mixed.NKWitQ230
import RischTragerBronstein.Mixed.NKCand230

/-!
# (a230) The front end for a non-Kummer algebraic function over an exponential, on fast rows

`frontNKExp230`, `frontNKExp230W`: the front ends `frontNKExp` (a210, `Mixed/FrontNKE210.lean`)
and `frontNKExpW` (a218, `Mixed/FrontNKEW218.lean`: the same with the antiderivative) with the
rows `(θⁱ)′ mod P`, the trace check and the matrix of each basis computed on the operations
`MOq` (the checked fast reduction; `Mixed/NKExactTGQ230.lean`): `nkRowsQ`, `traceCRQ`, `tgWQ`,
the entries handed to the exact test reduced by `redQ = redFZ`. The candidates are those of
`candsE` (a210; unverified proposals, checked) with more bases and shifts (`basesE230`,
`shiftsE230`, `candsE230` of `Mixed/NKCand230.lean`: the basis normal at `t = 0`, the shifts read on the degrees), tried by
`searchTEV230` / `searchTEV230W`.

* **`searchTEV230_sound`**: an answer of the search is an answer of `exactTEVQ` for some
  parameters, so `nk_iffTEVQ` applies.
* **`frontNKExp230_sound`**, `frontNKExp230Line_sound`: the statement of `frontNKExp_sound`.
* **`frontNKExp230W_dec`**: the decision of `frontNKExp230W` is `frontNKExp230`;
  **`frontNKExp230W_valid`**, `frontNKExp230WLine_valid`, `frontNKExp230WLine_sound`: the
  statements of a218 for the antiderivative.

The proofs are those of a210 and a218 with `nk_iffTEVQ` (`Mixed/NKDecidesTEVQ230.lean`) and
`exactTLEVSWQ_valid` (`Mixed/NKWitQ230.lean`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX CPoly

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **The search over the proposed candidates**: for each basis, the data of `exactTG` once
(`tgWQ`, from the rows `tb`), the candidates generated from them (`gen`, unverified), each tried
with `exactWREV`. -/
def searchTEV230 (m : ℕ) (a : LC m) (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m))) :
    Option Bool :=
  bases.findSome? fun TT ↦
    match tgWQ Fc ks m P TT.1 TT.2 f tb with
    | none => none
    | some d =>
      (gen d.1 (d.2.1.map fun l ↦ l.map (redQ Fc ks m)) (d.2.2.map (redQ Fc ks m))).findSome?
        fun g ↦ match g () with
          | none => none
          | some c => exactWREV Fc ks m a rde c.2.1 d.1 (d.2.1.map fun l ↦ l.map (redQ Fc ks m))
              (d.2.2.map (redQ Fc ks m)) (fun i ↦ c.1.getD i 0) c.2.2.1 c.2.2.2.1 c.2.2.2.2

/-- **Soundness of the proposals**: an answer of `searchTEV230` on the rows `nkRowsQ` is an answer
of `exactTEVQ`, whatever the bases and the generator. -/
lemma searchTEV230_sound (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1)))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m)))
    (b : Bool)
    (h : searchTEV230 Fc ks m a rde P f (nkRowsQ Fc ks m P) bases gen = some b) :
    ∃ (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m)))
      (dg0 : List (ℚ × ℚ × LC m)) (Tc Ti : List (List (LC (m + 1)))),
      exactTEVQ Fc ks m a rde dg r C Ci dg0 P Tc Ti f = some b := by
  obtain ⟨TT, -, hT⟩ := List.exists_of_findSome?_eq_some h
  split at hT
  · exact absurd hT (by simp)
  rename_i d hd
  obtain ⟨g, -, hg⟩ := List.exists_of_findSome?_eq_some hT
  split at hg
  · exact absurd hg (by simp)
  rename_i c hc
  refine ⟨c.2.1, fun i ↦ c.1.getD i 0, c.2.2.1, c.2.2.2.1, c.2.2.2.2, TT.1, TT.2, ?_⟩
  unfold exactTEVQ exactTGQ
  rw [hd]
  exact hg

/-- **The search over the proposed candidates, with the witness**: `searchTEV230` with
`exactWREVLSW` (the test `exactWREV` with its solution) in place of `exactWREV`, the solution
read in the power basis (`thetaYQ`). -/
def searchTEV230W (m : ℕ) (a : LC m) (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m))) :
    Option (Option (List ℚ × List (LC (m + 1)))) :=
  bases.findSome? fun TT ↦
    match tgWQ Fc ks m P TT.1 TT.2 f tb with
    | none => none
    | some d =>
      (gen d.1 (d.2.1.map fun l ↦ l.map (redQ Fc ks m)) (d.2.2.map (redQ Fc ks m))).findSome?
        fun g ↦ match g () with
          | none => none
          | some c =>
            (exactWREVLSW Fc ks m a
              (fun n A0 q hh G0 ↦ expSysV Fc ks m a rde c.2.1 n A0 q hh G0 0) d.1
              (d.2.1.map fun l ↦ l.map (redQ Fc ks m)) (d.2.2.map (redQ Fc ks m)) []
              (fun i ↦ c.1.getD i 0) c.2.2.1 c.2.2.2.1 c.2.2.2.2).map
                (Option.map fun w ↦ (w.1, thetaYQ Fc ks m d.1 TT.1 w.2))

/-- **`searchTEV230W` decides as `searchTEV230`.** -/
theorem searchTEV230W_isSome (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m))) :
    (searchTEV230W Fc ks m a rde P f tb bases gen).map Option.isSome =
      searchTEV230 Fc ks m a rde P f tb bases gen := by
  unfold searchTEV230W searchTEV230
  rw [findSome?_map218]
  congr 1
  funext TT
  rcases tgWQ Fc ks m P TT.1 TT.2 f tb with _ | d
  · rfl
  dsimp only
  rw [findSome?_map218]
  congr 1
  funext g
  rcases g () with _ | c
  · rfl
  dsimp only
  rw [exactWREV_eq, ← exactWREVLSW_isSome, Option.map_map]
  congr 1
  funext o
  cases o <;> rfl

/-- **A witness of `searchTEV230W` on the rows `nkRowsQ` is a witness of `exactTLEVSWQ`**, whatever
the bases and the generator. -/
lemma searchTEV230W_src (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1)))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m)))
    (o : Option (List ℚ × List (LC (m + 1))))
    (h : searchTEV230W Fc ks m a rde P f (nkRowsQ Fc ks m P) bases gen = some o) :
    ∃ (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m)))
      (dg0 : List (ℚ × ℚ × LC m)) (Tc Ti : List (List (LC (m + 1)))),
      exactTLEVSWQ Fc ks m a (fun n A0 q hh G0 ↦ expSysV Fc ks m a rde dg n A0 q hh G0 0)
        r C Ci dg0 P Tc Ti f [] = some o := by
  obtain ⟨TT, -, hT⟩ := List.exists_of_findSome?_eq_some h
  split at hT
  · exact absurd hT (by simp)
  rename_i d hd
  obtain ⟨g, -, hg⟩ := List.exists_of_findSome?_eq_some hT
  split at hg
  · exact absurd hg (by simp)
  rename_i c hc
  refine ⟨c.2.1, fun i ↦ c.1.getD i 0, c.2.2.1, c.2.2.2.1, c.2.2.2.2, TT.1, TT.2, ?_⟩
  rw [exactTLEVSWQ_eq_tgWQ, hd]
  exact hg

end Codes

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- **The front end for `∫ ∑ⱼ eⱼ θʲ`, `θⁿ + ∑ aᵢ θⁱ = 0`, over an exponential.** -/
def frontNKExp230 (ps es : List EE) (N : ℕ) : Option Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc (nkE ps es)
    let lv := lvOf Fc (nkE ps es)
    if !(curveShape Fc && certC Fc K lv (m + 1)) then none else
    match K m with
    | .prim _ => none
    | .exp a =>
      let cp : EE → Option (GPoly (LC m)) := fun e ↦
        (comp Fc (nkE ps es).nodesOf K (m + 1) e).bind (polyOf Fc m K)
      match allSomeL (ps.map cp), allSomeL ((List.range ps.length).map fun j ↦
          cp (es.getD j (EE.cst 0))) with
      | some Pp, some fp =>
        if !(nkShape Fc K m Pp && nkShape0 Fc K m Pp) then none else
        let s := traceCodes Fc K m (nkPC Fc K m Pp)
        let tb := nkRowsQ Fc K m (nkPC Fc K m Pp)
        if !(traceCRQ Fc K m (nkPC Fc K m Pp) s tb) then none else
        let fr := nkRest Fc K m (nkFl Fc K m fp) (nkTau Fc K m Pp.length (nkFl Fc K m fp) s)
        match searchTEV230 Fc K m a (prdeC Fc K lv m) (nkPC Fc K m Pp) fr tb
            (basesE230 Fc K m Pp) (candsE230 Fc K m a Pp),
          elM Fc K lv (m + 1) (nkTau Fc K m Pp.length (nkFl Fc K m fp) s) N with
        | some res, some b => some (res && b)
        | _, _ => none
      | _, _ => none

/-- `frontNKExp230W` once the height `m + 1` of the tower of `E` is known. -/
def nkEWCore230 (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ) : Option (Bool × Option NKFW) :=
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
      if !(traceCRQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
        (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) then none else
      match searchTEV230W Fc (ksOf Fc E) m a (prdeC Fc (ksOf Fc E) (lvOf Fc E) m)
          (nkPC Fc (ksOf Fc E) m Pp)
          (nkRest Fc (ksOf Fc E) m (nkFl Fc (ksOf Fc E) m fp)
            (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
              (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))))
          (nkRowsQ Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
          (basesE230 Fc (ksOf Fc E) m Pp) (candsE230 Fc (ksOf Fc E) m a Pp),
        elM Fc (ksOf Fc E) (lvOf Fc E) (m + 1)
          (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
            (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N with
      | some w, some b => some (w.isSome && b,
          match w, b with
          | some wt, true =>
            (match elMWFR Fc (ksOf Fc E) (lvOf Fc E) (m + 1)
                (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
                  (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N with
              | some (some wτ) => some (NKFW.mk m wτ wt)
              | _ => none)
          | _, _ => none)
      | _, _ => none
    | _, _ => none

/-- **`frontNKExp230` with the antiderivative**: the decision of `frontNKExp230`
(`frontNKExp230W_dec`) and, for an elementary answer, the antiderivative of the trace part
(`elMWFR`) with the exact part `∑ Yₖ θᵏ` (the solution of the exact test), when `elMWFR`
answers. -/
def frontNKExp230W (ps es : List EE) (N : ℕ) : Option (Bool × Option NKFW) :=
  match (nkE ps es).nodesOf.length with
  | 0 => none
  | m + 1 => nkEWCore230 Fc m (nkE ps es) ps es N

/-- **The decision of `frontNKExp230W` is that of `frontNKExp230`.** -/
theorem frontNKExp230W_dec (ps es : List EE) (N : ℕ) :
    (frontNKExp230W Fc ps es N).map Prod.fst = frontNKExp230 Fc ps es N := by
  unfold frontNKExp230W frontNKExp230
  rcases (nkE ps es).nodesOf.length with _ | m
  · rfl
  dsimp only
  unfold nkEWCore230
  by_cases hcs : (!(curveShape Fc && certC Fc (ksOf Fc (nkE ps es)) (lvOf Fc (nkE ps es))
      (m + 1))) = true
  · rw [if_pos hcs, if_pos hcs]; rfl
  rw [if_neg hcs, if_neg hcs]
  rcases hk : ksOf Fc (nkE ps es) m with η | a
  · rfl
  dsimp only
  rcases allSomeL (ps.map fun e ↦ (comp Fc (nkE ps es).nodesOf (ksOf Fc (nkE ps es)) (m + 1)
    e).bind (polyOf Fc m (ksOf Fc (nkE ps es)))) with _ | Pp
  · rfl
  rcases allSomeL ((List.range ps.length).map fun j ↦ (comp Fc (nkE ps es).nodesOf
    (ksOf Fc (nkE ps es)) (m + 1) (es.getD j (EE.cst 0))).bind (polyOf Fc m (ksOf Fc (nkE ps es))))
    with _ | fp
  · rfl
  dsimp only
  by_cases hd1 : (!(nkShape Fc (ksOf Fc (nkE ps es)) m Pp &&
      nkShape0 Fc (ksOf Fc (nkE ps es)) m Pp)) = true
  · rw [if_pos hd1, if_pos hd1]; rfl
  rw [if_neg hd1, if_neg hd1]
  by_cases hd2 : (!traceCRQ Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp)
      (traceCodes Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))
      (nkRowsQ Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))) = true
  · rw [if_pos hd2, if_pos hd2]; rfl
  rw [if_neg hd2, if_neg hd2]
  rw [← searchTEV230W_isSome]
  rcases searchTEV230W Fc (ksOf Fc (nkE ps es)) m a _ _ _ _ _ _ with _ | w
  · rfl
  rcases elM Fc (ksOf Fc (nkE ps es)) (lvOf Fc (nkE ps es)) (m + 1) _ N with _ | b
  · rfl
  rfl

universe u

variable {Fc} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `frontNKExp230` is correct**: for every realization `T` of the compiled tower
and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ` generating `L` over it. -/
theorem frontNKExp230_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc)
    (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExp230 Fc ps es N = some b)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  unfold frontNKExp230 at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (nkE ps es)) (lvOf Fc (nkE ps es)) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (nkE ps es)) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  split at hb
  · cases hb
  rename_i a hka
  rcases hPp : allSomeL (ps.map fun e ↦ (comp Fc (nkE ps es).nodesOf (ksOf Fc (nkE ps es)) (m + 1)
    e).bind (polyOf Fc m (ksOf Fc (nkE ps es)))) with _ | Pp
  · rw [hPp] at hb; cases hb
  rcases hfp : allSomeL ((List.range ps.length).map fun j ↦ (comp Fc (nkE ps es).nodesOf
    (ksOf Fc (nkE ps es)) (m + 1) (es.getD j (EE.cst 0))).bind (polyOf Fc m (ksOf Fc (nkE ps es))))
    with _ | fp
  · rw [hPp, hfp] at hb; cases hb
  rw [hPp, hfp] at hb
  dsimp only at hb
  -- the values of the compiled coefficients
  have hval : ∀ (e : EE) (p : GPoly (LC m)), (comp Fc (nkE ps es).nodesOf (ksOf Fc (nkE ps es))
      (m + 1) e).bind (polyOf Fc m (ksOf Fc (nkE ps es))) = some p →
      T.evP m p = evE Fc T (nkE ps es).nodesOf e := by
    intro e p hep
    obtain ⟨q, hq, hpq⟩ := Option.bind_eq_some_iff.mp hep
    rw [polyOf_spec T m hTm q p hpq, comp_spec Fc T _ (m + 1) hTr e q hq]
  obtain ⟨hPl, hPv⟩ := allSomeL_spec [] _ Pp hPp
  obtain ⟨hfl, hfv⟩ := allSomeL_spec [] _ fp hfp
  simp only [List.length_map, List.length_range] at hPl hfl
  have hPe : ∀ i < ps.length, T.evP m (Pp.getD i []) = evE Fc T (nkE ps es).nodesOf
      (ps.getD i (EE.cst 0)) := by
    intro i hi
    have := hPv i (by simpa using hi)
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
    rw [hval _ _ this, List.getD_eq_getElem _ _ hi]
  have hfe : ∀ j < ps.length, T.evP m (fp.getD j []) = evE Fc T (nkE ps es).nodesOf
      (es.getD j (EE.cst 0)) := by
    intro j hj
    have := hfv j (by simpa using hj)
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range] at this
    exact hval _ _ this
  by_cases hd1 : (!(nkShape Fc (ksOf Fc (nkE ps es)) m Pp &&
      nkShape0 Fc (ksOf Fc (nkE ps es)) m Pp)) = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  have hshp : nkShape Fc (ksOf Fc (nkE ps es)) m Pp = true := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hd1; exact hd1.1
  have hsh0 : nkShape0 Fc (ksOf Fc (nkE ps es)) m Pp = true := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hd1; exact hd1.2
  by_cases hd2 : (!traceCRQ Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp)
      (traceCodes Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))
      (nkRowsQ Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))) = true
  · rw [if_pos hd2] at hb; cases hb
  rw [if_neg hd2] at hb
  have hs : traceCRQ Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp)
      (traceCodes Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))
      (nkRowsQ Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp)) = true := by
    simpa using hd2
  try dsimp only at hb
  split at hb
  · rename_i res b' hres hb'
    obtain rfl := (Option.some.inj hb).symm
    have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
      rw [hPl, ← hθ]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
    have hint : ∑ j ∈ Finset.range ps.length, evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) *
        θ ^ j = ∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j := by
      rw [hPl]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hfe j (Finset.mem_range.mp hj)]
    obtain ⟨dg, r, C, Ci, dg0, Tc, Ti, hex⟩ :=
      searchTEV230_sound Fc (ksOf Fc (nkE ps es)) m a _ _ _ _ _ res hres
    rw [hint, T.nk_iffTEVQ hmon hdeg m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp dg r C Ci dg0
      Tc Ti res hex, Bool.and_eq_true]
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
    set τ := nkTau Fc (ksOf Fc (nkE ps es)) m Pp.length (nkFl Fc (ksOf Fc (nkE ps es)) m fp)
      (traceCodes Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp)) with hτ
    have h0 : HasElementaryIntegral (T.ev (m + 1) τ) ↔ HasElementaryIntegral (T'.ev (m + 1) τ) := by
      rw [← hasElementaryIntegral_isAlgebraic_iff halg]
      rw [show algebraMap (T.F (m + 1)) L (T'.ev (m + 1) τ) = T.ev (m + 1) τ from
        hT'ev (m + 1) le_rfl τ]
    rw [h0]
    exact (elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen _ N b' hb').1
  · cases hb

/-- **`frontNKExp230` over the line of the command line** (`nkLine`), the hypotheses on the base
curve discharged as in `frontNKLine_sound`. -/
theorem frontNKExp230Line_sound (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExp230 nkLine ps es N = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKExp230_sound (lineC_monic _) (lineC_deg _) ps es N b hb T hn θ hθ hgen

/-- **Every antiderivative returned by `nkEWCore230` is valid**: a valid `elMWFR` witness for the
trace part `τ`, and `∑ⱼ eⱼ θʲ = τ + (∑ₖ Yₖ θᵏ)′`. -/
theorem nkEWCore230_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (b : Bool)
    (hb : nkEWCore230 Fc m E ps es N = some (b, some (.mk k' wτ wt)))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range ps.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr Fc (ksOf Fc E) (k' + 1)).zero) * θ ^ i)′ := by
  classical
  unfold nkEWCore230 at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  split at hb
  · cases hb
  rename_i a hka
  split at hb
  swap
  · cases hb
  rename_i Pp fp hPp hfp
  by_cases hd1 : (!(nkShape Fc (ksOf Fc E) m Pp && nkShape0 Fc (ksOf Fc E) m Pp)) = true
  · rw [if_pos hd1] at hb; cases hb
  rw [if_neg hd1] at hb
  have hshp : nkShape Fc (ksOf Fc E) m Pp = true := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hd1; exact hd1.1
  split_ifs at hb
  split at hb
  swap
  · cases hb
  rename_i w b' hex hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨-, hb⟩ := hb
  split at hb
  swap
  · cases hb
  rename_i wt'
  split at hb
  swap
  · cases hb
  rename_i wτ' hτ
  simp only [Option.some.injEq, NKFW.mk.injEq] at hb
  obtain ⟨rfl, hw0, hw1⟩ := hb
  subst hw0
  subst hw1
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  -- the values of the compiled coefficients
  have hval : ∀ (e : EE) (p : GPoly (LC m)), (comp Fc E.nodesOf (ksOf Fc E)
      (m + 1) e).bind (polyOf Fc m (ksOf Fc E)) = some p →
      T.evP m p = evE Fc T E.nodesOf e := by
    intro e p hep
    obtain ⟨q, hq, hpq⟩ := Option.bind_eq_some_iff.mp hep
    rw [polyOf_spec T m hTm q p hpq, comp_spec Fc T _ (m + 1) hTr e q hq]
  obtain ⟨hPl, hPv⟩ := allSomeL_spec [] _ Pp hPp
  obtain ⟨hfl, hfv⟩ := allSomeL_spec [] _ fp hfp
  simp only [List.length_map, List.length_range] at hPl hfl
  have hPe : ∀ i < ps.length, T.evP m (Pp.getD i []) = evE Fc T E.nodesOf
      (ps.getD i (EE.cst 0)) := by
    intro i hi
    have := hPv i (by simpa using hi)
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
    rw [hval _ _ this, List.getD_eq_getElem _ _ hi]
  have hfe : ∀ j < ps.length, T.evP m (fp.getD j []) = evE Fc T E.nodesOf
      (es.getD j (EE.cst 0)) := by
    intro j hj
    have := hfv j (by simpa using hj)
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range] at this
    exact hval _ _ this
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  have hmem : ∀ i, T.evP m (Pp.getD i []) ∈ T.F (m + 1) := fun i ↦ T.evP_mem m (T.ev_mem m) _
  have hθi : IsIntegral (T.F (m + 1)) θ := by
    refine ⟨polyF (fun i ↦ (⟨T.evP m (Pp.getD i []), hmem i⟩ : T.F (m + 1))) Pp.length,
      polyF_monic _ _, ?_⟩
    rw [← eval_map, polyF_eval_map]
    exact hθ'
  have hE0 := T.isElementary_alg hmon hdeg (m + 1) hn hc θ hθi hgen 0 (Nat.zero_le _)
  refine ⟨_, T.elMWFR_validE hmon hdeg hsh (m + 1) hn hc hE0 (m + 1) le_rfl _ N _ hτ, ?_⟩
  -- the exact part
  obtain ⟨dg, r, C, Ci, dg0, Tc, Ti, hw⟩ := searchTEV230W_src Fc (ksOf Fc E) m a _ _ _ _ _ _ hex
  obtain ⟨hrde, hom⟩ := T.expTEV_specs hmon hdeg m hn hc hka
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ'
  have hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range ((nkPC Fc (ksOf Fc E) m Pp).length - 1),
      (a j : L) * θ ^ j = 0 → ∀ j < (nkPC Fc (ksOf Fc E) m Pp).length - 1, a j = 0 := by
    rw [MTower.length_nkPC]; exact T.nkCurve_ind m hTr Pp hshp θ hθ'
  have hY := T.exactTLEVSWQ_valid m hTr (by omega) hka (hTr m (by omega)) _
    (T.expSpecV (by omega) hTr.of_succ hka _ hrde hom _) hom _ _ _ _
    (nkPC Fc (ksOf Fc E) m Pp) _ θ hP hind _ _ [] _ hw
  have hX := T.nk_explicit_core m hTr Pp (T.nkShape_spec m hTr.of_succ Pp hshp).1 θ []
    (fun _ ↦ 1) (fun i hi ↦ absurd hi (by simp)) (fun i hi ↦ absurd hi (by simp)) fp _ _ hY
  have hX2 := hX.2
  simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero] at hX2
  rw [← hPl, ← hX2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hfe j (by rw [← hPl]; exact Finset.mem_range.mp hj)]

/-- **Every antiderivative returned by `frontNKExp230W` is valid.** -/
theorem frontNKExp230W_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (b : Bool)
    (hb : frontNKExp230W Fc ps es N = some (b, some (.mk k' wτ wt)))
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L)
    (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range ps.length,
          evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr Fc (ksOf Fc (nkE ps es)) (k' + 1)).zero) *
            θ ^ i)′ := by
  unfold frontNKExp230W at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  exact nkEWCore230_valid hmon hdeg m _ ps es N k' wτ wt b hb T hn θ hθ hgen

/-- **`frontNKExp230W_valid` over the line of the command line** (`nkLine`). -/
theorem frontNKExp230WLine_valid (ps es : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (b : Bool)
    (hb : frontNKExp230W nkLine ps es N = some (b, some (.mk k' wτ wt)))
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L)
    (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range ps.length,
          evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr nkLine (ksOf nkLine (nkE ps es)) (k' + 1)).zero) *
            θ ^ i)′ :=
  frontNKExp230W_valid (lineC_monic _) (lineC_deg _) ps es N k' wτ wt b hb T hn θ hθ hgen

/-- **Every decision of `frontNKExp230W` over the line of the command line is correct**
(`frontNKExp230Line_sound` through `frontNKExp230W_dec`). -/
theorem frontNKExp230WLine_sound (ps es : List EE) (N : ℕ) (b : Bool) (o : Option NKFW)
    (hb : frontNKExp230W nkLine ps es N = some (b, o))
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKExp230Line_sound ps es N b (by rw [← frontNKExp230W_dec, hb]; rfl) T hn θ hθ hgen

end Front

end Curves.MT
