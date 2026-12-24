import RischTragerBronstein.Mixed.FrontNKE210
import RischTragerBronstein.Mixed.NKCand230

/-!
# (a230) Constant curves over an exponential, from typed coefficients: `exactTRE` proposed

`nk_decidesTREP` (`Mixed/NKExpDecideTRE.lean`) decides `∫ ∑ⱼ eⱼ θʲ` on a **constant** curve
`θⁿ + ∑ aᵢ(t) θⁱ = 0` (`aᵢ ∈ ℚ[t]`) over an exponential `t = eᵃ` with single places above `t = 0`
and `t = ∞`: for every large bound `elM` and `searchTREP` answer. Until now nothing generated the
precomputed candidates of `searchTREP` (its `Encodable` enumeration never ends in practice) and
no front end compiled a typed curve to the class of the theorem.

* `preTRE` (`Mixed/NKCand230.lean`): the candidates, unverified.
* `frontNKExpC ps es N`: the front end of `frontNKExp` (a210) with `searchTREP … (preTRE …) N` as
  the exact test. **`frontNKExpC_sound`**: every answer is correct (`nk_iffTRE`,
  `searchTREP_sound`), for every curve the front end accepts, constant or not.
* `constCurveC`: the coefficients of the compiled curve are polynomials in `t` with rational
  coefficients (`ratValC`, confirmed by the exact zero test); `constCurveC_spec`: then the curve
  is `F₀(t, θ)` for a monic `F₀ ∈ ℚ[X][X]`.
* `frontNKExpCGate ps es`: the checks of the front end before the search, and `constCurveC`.
  **`frontNKExpC_decides`**: when the gate holds, for every realization of the compiled tower
  and every root `θ` generating `L` over it, there is `N₀` such that for every `N ≥ N₀` the
  front end answers, and its answer is correct (`nk_decidesTREP`). So on typed constant curves
  of the two shapes the front end is a decision procedure in the bound `N`; the candidates
  `preTRE` only make it answer at small bounds.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- The rational coefficients of a polynomial code whose coefficients are rational constants
(read by `ratValC`, confirmed by the exact zero test). -/
def constPolyC (m : ℕ) : List (LC m) → Option (List ℚ)
  | [] => some []
  | c :: p =>
    match ratValC Fc ks m c, constPolyC m p with
    | some q, some qs =>
      if (MO Fc ks m).isZero ((MO Fc ks m).add c ((MO Fc ks m).neg (mcst Fc ks m q))) then
        some (q :: qs)
      else none
    | _, _ => none

/-- **The constant-curve check**: every coefficient `aᵢ` is a polynomial in `t` with rational
coefficients. -/
def constCurveC (m : ℕ) (Pp : List (GPoly (LC m))) : Option (List (List ℚ)) :=
  Front.allSomeL (Pp.map (constPolyC Fc ks m))

/-- The polynomial with the given rational coefficients. -/
noncomputable def qPoly : List ℚ → ℚ[X]
  | [] => 0
  | q :: qs => C q + X * qPoly qs

end Codes

universe u

section Spec

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- The value of a polynomial code with rational constant coefficients. -/
lemma evP_constPolyC (m : ℕ) (h : T.Tr m) : ∀ (p : List (LC m)) (qs : List ℚ),
    constPolyC Fc ks m p = some qs → T.evP m p = aeval (T.ts m) (qPoly qs)
  | [], qs, hq => by
    simp only [constPolyC, Option.some.injEq] at hq
    subst hq
    rw [qPoly, map_zero]
    rfl
  | c :: p, qs, hq => by
    unfold constPolyC at hq
    split at hq
    swap
    · cases hq
    rename_i q qs' hrv hrec
    split_ifs at hq with hz
    obtain rfl := Option.some.inj hq
    have ih := evP_constPolyC m h p qs' hrec
    have hc : T.ev m c = (q : L) := by
      have h0 := ((T.MP m h).isZero_iff _).mp hz
      rw [(T.MP m h).sem_add, (T.MP m h).sem_neg, T.sem_mcst m h, add_neg_eq_zero] at h0
      rw [← T.sem_MP m h, h0]
      simp
    change T.ev m c + T.ts m * T.evP m p = _
    rw [hc, ih, qPoly, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]

/-- **A curve accepted by `constCurveC` is a constant curve**: `F₀(t, θ)` with `F₀ ∈ ℚ[X][X]`
monic of degree `n`. -/
lemma constCurveC_spec (m : ℕ) (h : T.Tr m) (Pp : List (GPoly (LC m))) (qss : List (List ℚ))
    (hq : constCurveC Fc ks m Pp = some qss) :
    ∃ F0 : ℚ[X][X], F0.Monic ∧ Pp.length = F0.natDegree ∧
      ∀ i < Pp.length, T.evP m (Pp.getD i []) = aeval (T.ts m) (F0.coeff i) := by
  obtain ⟨hl, hv⟩ := Front.allSomeL_spec [] _ qss hq
  simp only [List.length_map] at hl hv
  refine ⟨polyF (fun i ↦ qPoly (qss.getD i [])) Pp.length, polyF_monic _ _,
    (polyF_natDegree _ _).symm, fun i hi ↦ ?_⟩
  rw [polyF_coeff _ _ _ hi]
  have := hv i hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
  rw [List.getD_eq_getElem _ _ hi]
  exact T.evP_constPolyC m h _ _ this

end MTower

end Spec

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- The front end of `frontNKExp` once the height `m + 1` of the tower of `E` is known, up to
the exact test: the last step `fin` gets the exponent `a` of the top exponential, the
coefficients of the curve and of the integrand. -/
def nkCCore (m : ℕ) (E : EE) (ps es : List EE)
    (fin : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option Bool) : Option Bool :=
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
      fin a Pp fp
    | _, _ => none

/-- The last step of `frontNKExpC`: the exact part by `searchTREP` on the candidates `preTRE`,
the trace part by `elM`. -/
def finC (m : ℕ) (E : EE) (N : ℕ) :
    LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option Bool := fun a Pp fp ↦
  match searchTREP Fc (ksOf Fc E) m a (rdeE Fc (ksOf Fc E) (lvOf Fc E) m)
      (nkPC Fc (ksOf Fc E) m Pp)
      (nkRest Fc (ksOf Fc E) m (nkFl Fc (ksOf Fc E) m fp)
        (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
          (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))))
      (preTRE Fc (ksOf Fc E) m Pp) N,
    elM Fc (ksOf Fc E) (lvOf Fc E) (m + 1)
      (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N with
  | some res, some b => some (res && b)
  | _, _ => none

/-- The last step of the gate: the constant-curve check. -/
def gateC (m : ℕ) (E : EE) :
    LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option Bool := fun _ Pp _ ↦
  if (constCurveC Fc (ksOf Fc E) m Pp).isSome then some true else none

/-- **The front end for a constant curve over an exponential**: `∫ ∑ⱼ eⱼ θʲ`,
`θⁿ + ∑ᵢ aᵢ θⁱ = 0`, by `searchTREP` (candidates `preTRE`, then the enumeration up to `N`) and
`elM` at the bound `N`. -/
def frontNKExpC (ps es : List EE) (N : ℕ) : Option Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => none
  | m + 1 => nkCCore Fc m (nkE ps es) ps es (finC Fc m (nkE ps es) N)

/-- **The gate of `frontNKExpC_decides`**: the checks of the front end before the exact test
(tower certified, top exponential, coefficients polynomial in `t`, the two shapes, the power
sums), and the curve constant. -/
def frontNKExpCGate (ps es : List EE) : Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => false
  | m + 1 => (nkCCore Fc m (nkE ps es) ps es (gateC Fc m (nkE ps es))).isSome

/-- What an answer of `nkCCore` says: the checks passed, the answer is that of the last step,
and with any other last step the function is that step on the same data. -/
lemma nkCCore_spec (m : ℕ) (E : EE) (ps es : List EE)
    (fin : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option Bool) (b : Bool)
    (h : nkCCore Fc m E ps es fin = some b) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    ∃ (a : LC m) (Pp fp : List (GPoly (LC m))), ksOf Fc E m = .exp a ∧
      allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp ∧
      allSomeL ((List.range ps.length).map fun j ↦
        (comp Fc E.nodesOf (ksOf Fc E) (m + 1) (es.getD j (EE.cst 0))).bind
          (polyOf Fc m (ksOf Fc E))) = some fp ∧
      nkShape Fc (ksOf Fc E) m Pp = true ∧ nkShape0 Fc (ksOf Fc E) m Pp = true ∧
      traceC Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true ∧
      fin a Pp fp = some b ∧
      ∀ fin' : LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option Bool,
        nkCCore Fc m E ps es fin' = fin' a Pp fp := by
  unfold nkCCore at h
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
  by_cases hd2 : (!traceCR Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))
      (nkRows Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) = true
  · rw [if_pos hd2] at h; cases h
  rw [if_neg hd2] at h
  have hcs' : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true := by
    simpa using hcs
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs'
  have hd1' : nkShape Fc (ksOf Fc E) m Pp = true ∧ nkShape0 Fc (ksOf Fc E) m Pp = true := by
    simpa using hd1
  have hs : traceC Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)
      (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true := by
    rw [← traceCR_eq]; simpa using hd2
  refine ⟨hsh, hc, a, Pp, fp, hka, hPp, hfp, hd1'.1, hd1'.2, hs, h, fun fin' ↦ ?_⟩
  unfold nkCCore
  rw [if_neg hcs]
  simp only [hka, hPp, hfp]
  rw [if_neg hd1, if_neg hd2]

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The values of the compiled coefficients of the curve and of the integrand. -/
lemma nkC_vals [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (Pp fp : List (GPoly (LC m)))
    (hPp : allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp)
    (hfp : allSomeL ((List.range ps.length).map fun j ↦
        (comp Fc E.nodesOf (ksOf Fc E) (m + 1) (es.getD j (EE.cst 0))).bind
          (polyOf Fc m (ksOf Fc E))) = some fp)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0) :
    (θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0) ∧
    ∑ j ∈ Finset.range ps.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j =
      ∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j := by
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
  have hint : ∑ j ∈ Finset.range ps.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) *
      θ ^ j = ∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j := by
    rw [hPl]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hfe j (Finset.mem_range.mp hj)]
  exact ⟨hθ', hint⟩

/-- **Every answer of the front end for constant curves is correct** (whatever the curve it
accepted): for every realization `T` of the compiled tower and every root `θ` generating `L`. -/
theorem nkCCore_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : nkCCore Fc m E ps es (finC Fc m E N) = some b)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  classical
  obtain ⟨hsh, hc, a, Pp, fp, hka, hPp, hfp, hshp, hsh0, hs, hfin, -⟩ :=
    nkCCore_spec Fc m E ps es _ b hb
  obtain ⟨hθ', hint⟩ := nkC_vals hmon hdeg m E ps es hc Pp fp hPp hfp T hn θ hθ
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  unfold finC at hfin
  split at hfin
  swap
  · cases hfin
  rename_i res b' hres hb'
  obtain rfl := (Option.some.inj hfin).symm
  obtain ⟨r, N0, C, Ci, Tc, Ti, hex⟩ := searchTREP_sound Fc (ksOf Fc E) m a _ _ _ _ N res hres
  rw [hint, T.nk_iffTRE hmon hdeg m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp r N0 C Ci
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
  set τ := nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
    (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) with hτ
  have h0 : HasElementaryIntegral (T.ev (m + 1) τ) ↔ HasElementaryIntegral (T'.ev (m + 1) τ) := by
    rw [← hasElementaryIntegral_isAlgebraic_iff halg]
    rw [show algebraMap (T.F (m + 1)) L (T'.ev (m + 1) τ) = T.ev (m + 1) τ from
      hT'ev (m + 1) le_rfl τ]
  rw [h0]
  exact (elM_sound hmon hdeg hsh T' (m + 1) hT'n hc hT'gen _ N b' hb').1

/-- **The front end decides typed constant curves**: when the checks before the exact test
pass and the curve is constant (`gateC`), for every realization there is a bound from which the
front end answers, correctly. -/
theorem nkCCore_decides [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (b0 : Bool)
    (hg : nkCCore Fc m E ps es (gateC Fc m E) = some b0)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, nkCCore Fc m E ps es (finC Fc m E N) = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) := by
  classical
  obtain ⟨hsh, hc, a, Pp, fp, hka, hPp, hfp, hshp, hsh0, hs, hfin, hall⟩ :=
    nkCCore_spec Fc m E ps es _ b0 hg
  obtain ⟨hθ', hint⟩ := nkC_vals hmon hdeg m E ps es hc Pp fp hPp hfp T hn θ hθ
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  unfold gateC at hfin
  split_ifs at hfin with hcst
  obtain ⟨qss, hq⟩ := Option.isSome_iff_exists.mp hcst
  obtain ⟨F0, hF0, hlen, hcoef⟩ := T.constCurveC_spec m hTr.of_succ Pp qss hq
  obtain ⟨N₀, hN₀⟩ := T.nk_decidesTREP hmon hdeg hsh m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp
    F0 hF0 hlen hcoef (preTRE Fc (ksOf Fc E) m Pp)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨b, res, hb, hres, hiff⟩ := hN₀ N hN
  refine ⟨res && b, ?_, ?_⟩
  · rw [hall]
    unfold finC
    rw [hres, hb]
  · rw [hint, hiff, Bool.and_eq_true]

/-- **Every answer of `frontNKExpC` is correct.** -/
theorem frontNKExpC_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExpC Fc ps es N = some b)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  unfold frontNKExpC at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  exact nkCCore_sound hmon hdeg m _ ps es N b hb T hn θ hθ hgen

/-- **`frontNKExpC` decides typed constant curves**: when `frontNKExpCGate` holds, for every
realization `T` of the compiled tower and every root `θ` of the curve generating `L` over it,
there is `N₀` such that for every `N ≥ N₀` the front end answers, and the answer is correct. -/
theorem frontNKExpC_decides [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE)
    (hg : frontNKExpCGate Fc ps es = true)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontNKExpC Fc ps es N = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) := by
  unfold frontNKExpCGate at hg
  unfold frontNKExpC
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hg; cases hg
    · exact ⟨m, rfl⟩
  rw [hlen] at hg hn hgen ⊢
  dsimp only at hg ⊢
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hg
  exact nkCCore_decides hmon hdeg m _ ps es b0 hb0 T hn θ hθ hgen

/-- **`frontNKExpC_sound` over the line of the command line** (`nkLine`). -/
theorem frontNKExpCLine_sound (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExpC nkLine ps es N = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKExpC_sound (lineC_monic _) (lineC_deg _) ps es N b hb T hn θ hθ hgen

/-- **`frontNKExpC_decides` over the line of the command line** (`nkLine`). -/
theorem frontNKExpCLine_decides (ps es : List EE)
    (hg : frontNKExpCGate nkLine ps es = true)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontNKExpC nkLine ps es N = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) :=
  frontNKExpC_decides (lineC_monic _) (lineC_deg _) ps es hg T hn θ hθ hgen

end Front

end Curves.MT
