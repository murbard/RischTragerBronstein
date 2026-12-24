import RischTragerBronstein.Mixed.FrontNKE210
import RischTragerBronstein.Mixed.FrontNKR189
import RischTragerBronstein.Mixed.NKWitTEV

/-!
# (a218) The antiderivative of a non-Kummer algebraic function over an exponential

`frontNKExp` (a210) decides `∫ ∑ⱼ eⱼ θʲ`, `θⁿ + ∑ᵢ aᵢ θⁱ = 0` over an exponential `t = eᵃ`, and
returns a Boolean. `frontNKExpW ps es N` is the same computation with the antiderivative that
the certificate of an elementary answer carries:

* the exact part `∑ₖ Yₖ θᵏ`: `searchTEVQW`, the search `searchTEVQ` with `exactWREVLSW` (the
  test `exactWREV` with its solution) on the data `tgW` of each basis — the same decision
  (`searchTEVQW_isSome`), and a witness of `exactTLEVSW` (`exactTLEVSW_eq_tgW`,
  `searchTEVQW_src`; the candidates of `candsE` are unverified proposals);
* the antiderivative of the trace part `τ(f)/n`: the witness of `elMWFR`, computed only after an
  elementary answer.

**`frontNKExpW_dec`**: the decision is that of `frontNKExp`, so `frontNKExpWLine_sound`.
**`frontNKExpW_valid`**: for every realization `T` of the compiled tower and every root `θ` of
the curve generating `L` over it, `∑ⱼ eⱼ θʲ = τ + (∑ₖ Yₖ θᵏ)′` with `wτ` a valid antiderivative
of `τ` (`ValidW`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX CPoly

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- `Option.map` through `List.findSome?`. -/
lemma findSome?_map218 {α β γ : Type*} (g : β → γ) (f : α → Option β) (l : List α) :
    (l.findSome? f).map g = l.findSome? fun x ↦ (f x).map g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.findSome?_cons, List.findSome?_cons]
    cases f x with
    | none => exact ih
    | some y => rfl

/-- **`exactTLEVSW` without parameters is its exact test on the data `tgW` of the rows
`nkRows`.** -/
theorem exactTLEVSW_eq_tgW (m : ℕ) (a : LC m) (solve : SysSolver m) (r : ℕ → ℤ)
    (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m)) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTLEVSW Fc ks m a solve r C Ci dg0 P Tc Ti f [] =
      match tgW Fc ks m P Tc Ti f (nkRows Fc ks m P) with
      | none => none
      | some d => (exactWREVLSW Fc ks m a solve d.1 (d.2.1.map fun l ↦ l.map (redC Fc ks m))
          (d.2.2.map (redC Fc ks m)) [] r C Ci dg0).map
            (Option.map fun w ↦ (w.1, thetaY Fc ks m d.1 Tc w.2)) := by
  unfold exactTLEVSW tgW nkRows
  dsimp only
  split_ifs
  · rfl
  rcases dThetaC (MOr Fc ks (m + 1)) P with _ | dθ
  · rfl
  dsimp only [Option.map_some, List.map_nil]
  rw [mwFast_eq]
  rfl

/-- **The search over the proposed candidates, with the witness**: `searchTEVQ` with
`exactWREVLSW` (the test `exactWREV` with its solution) in place of `exactWREV`, the solution
read in the power basis (`thetaY`). -/
def searchTEVQW (m : ℕ) (a : LC m) (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m))) :
    Option (Option (List ℚ × List (LC (m + 1)))) :=
  bases.findSome? fun TT ↦
    match tgW Fc ks m P TT.1 TT.2 f tb with
    | none => none
    | some d =>
      (gen d.1 (d.2.1.map fun l ↦ l.map (redC Fc ks m)) (d.2.2.map (redC Fc ks m))).findSome?
        fun g ↦ match g () with
          | none => none
          | some c =>
            (exactWREVLSW Fc ks m a
              (fun n A0 q hh G0 ↦ expSysV Fc ks m a rde c.2.1 n A0 q hh G0 0) d.1
              (d.2.1.map fun l ↦ l.map (redC Fc ks m)) (d.2.2.map (redC Fc ks m)) []
              (fun i ↦ c.1.getD i 0) c.2.2.1 c.2.2.2.1 c.2.2.2.2).map
                (Option.map fun w ↦ (w.1, thetaY Fc ks m d.1 TT.1 w.2))

/-- **`searchTEVQW` decides as `searchTEVQ`.** -/
theorem searchTEVQW_isSome (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1)))))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m))) :
    (searchTEVQW Fc ks m a rde P f tb bases gen).map Option.isSome =
      searchTEVQ Fc ks m a rde P f tb bases gen := by
  unfold searchTEVQW searchTEVQ
  rw [findSome?_map218]
  congr 1
  funext TT
  rcases tgW Fc ks m P TT.1 TT.2 f tb with _ | d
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

/-- **A witness of `searchTEVQW` on the rows `nkRows` is a witness of `exactTLEVSW`**, whatever
the bases and the generator. -/
lemma searchTEVQW_src (m : ℕ) (a : LC m)
    (rde : FRep (LC m) → List (LC m) → List (List ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1)))
    (bases : List (List (List (LC (m + 1))) × List (List (LC (m + 1)))))
    (gen : ℕ → List (List (LC (m + 1))) → List (LC (m + 1)) → List (Unit → Option (CandW m)))
    (o : Option (List ℚ × List (LC (m + 1))))
    (h : searchTEVQW Fc ks m a rde P f (nkRows Fc ks m P) bases gen = some o) :
    ∃ (dg : List (ℚ × ℚ × LC m)) (r : ℕ → ℤ) (C Ci : List (List (LC m)))
      (dg0 : List (ℚ × ℚ × LC m)) (Tc Ti : List (List (LC (m + 1)))),
      exactTLEVSW Fc ks m a (fun n A0 q hh G0 ↦ expSysV Fc ks m a rde dg n A0 q hh G0 0)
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
  rw [exactTLEVSW_eq_tgW, hd]
  exact hg

end Codes

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- `frontNKExpW` once the height `m + 1` of the tower of `E` is known. -/
def nkEWCore (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ) : Option (Bool × Option NKFW) :=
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
      if !(traceCR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
        (nkRows Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) then none else
      match searchTEVQW Fc (ksOf Fc E) m a (prdeC Fc (ksOf Fc E) (lvOf Fc E) m)
          (nkPC Fc (ksOf Fc E) m Pp)
          (nkRest Fc (ksOf Fc E) m (nkFl Fc (ksOf Fc E) m fp)
            (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
              (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))))
          (nkRows Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
          (basesE Fc (ksOf Fc E) m Pp) (candsE Fc (ksOf Fc E) m a Pp),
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

/-- **`frontNKExp` with the antiderivative**: the decision of `frontNKExp`
(`frontNKExpW_dec`) and, for an elementary answer, the antiderivative of the trace part
(`elMWFR`) with the exact part `∑ Yₖ θᵏ` (the solution of the exact test), when `elMWFR`
answers. -/
def frontNKExpW (ps es : List EE) (N : ℕ) : Option (Bool × Option NKFW) :=
  match (nkE ps es).nodesOf.length with
  | 0 => none
  | m + 1 => nkEWCore Fc m (nkE ps es) ps es N

/-- **The decision of `frontNKExpW` is that of `frontNKExp`.** -/
theorem frontNKExpW_dec (ps es : List EE) (N : ℕ) :
    (frontNKExpW Fc ps es N).map Prod.fst = frontNKExp Fc ps es N := by
  unfold frontNKExpW frontNKExp
  rcases (nkE ps es).nodesOf.length with _ | m
  · rfl
  dsimp only
  unfold nkEWCore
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
  by_cases hd2 : (!traceCR Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp)
      (traceCodes Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))
      (nkRows Fc (ksOf Fc (nkE ps es)) m (nkPC Fc (ksOf Fc (nkE ps es)) m Pp))) = true
  · rw [if_pos hd2, if_pos hd2]; rfl
  rw [if_neg hd2, if_neg hd2]
  rw [← searchTEVQW_isSome]
  rcases searchTEVQW Fc (ksOf Fc (nkE ps es)) m a _ _ _ _ _ _ with _ | w
  · rfl
  rcases elM Fc (ksOf Fc (nkE ps es)) (lvOf Fc (nkE ps es)) (m + 1) _ N with _ | b
  · rfl
  rfl

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every antiderivative returned by `nkEWCore` is valid**: a valid `elMWFR` witness for the
trace part `τ`, and `∑ⱼ eⱼ θʲ = τ + (∑ₖ Yₖ θᵏ)′`. -/
theorem nkEWCore_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (b : Bool)
    (hb : nkEWCore Fc m E ps es N = some (b, some (.mk k' wτ wt)))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ τ : LC (k' + 1), T.ValidW (k' + 1) τ wτ ∧
      (∑ j ∈ Finset.range ps.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (wt.2.getD i (MOr Fc (ksOf Fc E) (k' + 1)).zero) * θ ^ i)′ := by
  classical
  unfold nkEWCore at hb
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
  obtain ⟨dg, r, C, Ci, dg0, Tc, Ti, hw⟩ := searchTEVQW_src Fc (ksOf Fc E) m a _ _ _ _ _ _ hex
  obtain ⟨hrde, hom⟩ := T.expTEV_specs hmon hdeg m hn hc hka
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ'
  have hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range ((nkPC Fc (ksOf Fc E) m Pp).length - 1),
      (a j : L) * θ ^ j = 0 → ∀ j < (nkPC Fc (ksOf Fc E) m Pp).length - 1, a j = 0 := by
    rw [MTower.length_nkPC]; exact T.nkCurve_ind m hTr Pp hshp θ hθ'
  have hY := T.exactTLEVSW_valid m hTr (by omega) hka (hTr m (by omega)) _
    (T.expSpecV (by omega) hTr.of_succ hka _ hrde hom _) hom _ _ _ _
    (nkPC Fc (ksOf Fc E) m Pp) _ θ hP hind _ _ [] _ hw
  have hX := T.nk_explicit_core m hTr Pp (T.nkShape_spec m hTr.of_succ Pp hshp).1 θ []
    (fun _ ↦ 1) (fun i hi ↦ absurd hi (by simp)) (fun i hi ↦ absurd hi (by simp)) fp _ _ hY
  have hX2 := hX.2
  simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero] at hX2
  rw [← hPl, ← hX2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hfe j (by rw [← hPl]; exact Finset.mem_range.mp hj)]

/-- **Every antiderivative returned by `frontNKExpW` is valid.** -/
theorem frontNKExpW_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (b : Bool)
    (hb : frontNKExpW Fc ps es N = some (b, some (.mk k' wτ wt)))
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
  unfold frontNKExpW at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  exact nkEWCore_valid hmon hdeg m _ ps es N k' wτ wt b hb T hn θ hθ hgen

/-- **`frontNKExpW_valid` over the line of the command line** (`nkLine`). -/
theorem frontNKExpWLine_valid (ps es : List EE) (N : ℕ)
    (k' : ℕ) (wτ : ADW (k' + 1)) (wt : List ℚ × List (LC (k' + 1)))
    (b : Bool)
    (hb : frontNKExpW nkLine ps es N = some (b, some (.mk k' wτ wt)))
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
  frontNKExpW_valid (lineC_monic _) (lineC_deg _) ps es N k' wτ wt b hb T hn θ hθ hgen

/-- **Every decision of `frontNKExpW` over the line of the command line is correct**
(`frontNKExpLine_sound` through `frontNKExpW_dec`). -/
theorem frontNKExpWLine_sound (ps es : List EE) (N : ℕ) (b : Bool) (o : Option NKFW)
    (hb : frontNKExpW nkLine ps es N = some (b, o))
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKExpLine_sound ps es N b (by rw [← frontNKExpW_dec, hb]; rfl) T hn θ hθ hgen

/-- **The antiderivative of an answer of `frontNKExpW` as strings**: the tower, the pieces of
the antiderivative of the trace part, the exact part `∑ Yₖ θᵏ`. -/
def nkExpWShow (Fc : BPoly ℚ) (ps es : List EE) (N : ℕ) : NKFW → List String
  | .mk m wτ wt =>
      let E := nkE ps es
      "tower:" :: nodesRender E ++
      "antiderivative of the trace part = sum of the pieces:" ::
        ADW.render Fc (ksOf Fc E) N (m + 1) wτ ++
      ["exact part: " ++ joinSum ((List.range ps.length).filterMap fun k ↦
        if (MOr Fc (ksOf Fc E) (m + 1)).isZero
          (wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) then none
        else some ("(" ++ showLC Fc (ksOf Fc E) (m + 1)
          (wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) ++ ") theta^" ++ toString k))]

end Front

end Curves.MT
