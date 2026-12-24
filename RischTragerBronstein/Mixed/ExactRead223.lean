import RischTragerBronstein.Mixed.ExactLin223

/-!
# (a223) A proposed antiderivative on a curve of degree one in its top generator; the trace test

* `frontEx cs es ds logs ders` — for the curve `∑ cᵢ Yⁱ = 0` (all its coefficients, as typed:
  it need not be monic, and its leading coefficient may contain the top generator) and the
  integrand `(∑ eⱼ θʲ)/(∑ dⱼ θʲ)`, the coefficients expressions over a tower: the check
  `exLin` (`Mixed/ExactLin223.lean`) of the proposed antiderivative
  `∑ c log U(θ) + ∑ Wn(θ)/Wd(θ)` (`c ∈ ℚ`; `U`, `Wn`, `Wd` polynomials in `θ` with coefficient
  expressions) in the compiled tower. **`frontEx_valid`**: in every realization of the compiled
  tower, for every root `θ` of the curve, the integrand is
  `∑ c U(θ)′/U(θ) + ∑ (Wn(θ)/Wd(θ))′`; **`frontEx_sound`**: it has an elementary integral.
  `frontExLine_valid`, `frontExLine_sound` over the line of the CLI. The curve must have degree
  at most one in the top generator; there is no other condition (any number of places at
  infinity or above `t = 0`, any kind of top level).
* `frontExTr ps es ds logs ders hn hd N` and **`frontExTr_sound`**: the same identity with a
  remainder, `f = Hn(θ)/Hd(θ) + ∑ c U′/U + ∑ (Wn/Wd)′`, on a monic curve with a single place
  at infinity, and the trace test on the remainder: then `∫ f` is not elementary (an exact
  derivative plus a term without `θ` that has no elementary integral in the tower:
  `y³ + y = x + eˣ`, the derivative of `(x + 1)/(y − 1)` plus `eˣ/x`).
* `frontTr ps es ds N` and **`frontTr_sound`**: the trace test of a193 (`nkTrace`,
  `nk_trace_nec`) for any top level (a193's front end `frontNKLogP` asks for a logarithm): a
  single place at infinity (`nkShape`), the integrand reduced modulo the curve (checked), and
  `∫ Tr(f)/n` not elementary one level down: then `∫ f` is not elementary.

Who proposes `logs` and `ders` does not matter (`Mixed/ExProp223.lean`, unverified).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX


universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]


namespace Front

open Curves Curves.LT Curves.MT CPoly Sup

variable (Fc : BPoly ℚ)

/-- A list of coefficient expressions compiled at level `m + 1`. -/
def compL (E : EE) (m : ℕ) (l : List EE) : Option (GPoly (LC (m + 1))) :=
  allSomeL (l.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e)

/-- The proposed logarithms compiled. -/
def compLogs (E : EE) (m : ℕ) : List (ℚ × List EE) → Option (List (ℚ × GPoly (LC (m + 1))))
  | [] => some []
  | cU :: r =>
    match compL Fc E m cU.2, compLogs E m r with
    | some U, some r' => some ((cU.1, U) :: r')
    | _, _ => none

/-- The proposed rational parts compiled. -/
def compDers (E : EE) (m : ℕ) :
    List (List EE × List EE) → Option (List (GPoly (LC (m + 1)) × GPoly (LC (m + 1))))
  | [] => some []
  | W :: r =>
    match compL Fc E m W.1, compL Fc E m W.2, compDers E m r with
    | some a, some b, some r' => some ((a, b) :: r')
    | _, _, _ => none

/-- **The check of a proposed antiderivative of `∫ (∑ eⱼ θʲ)/(∑ dⱼ θʲ)`**, `∑ cᵢ θⁱ = 0`, over
the tower of the curve and the integrand: the logarithms `(c, U)` and the rational parts
`(Wn, Wd)` given by the coefficients of polynomials in `θ` (expressions in the nodes of that
tower). -/
def frontEx (cs es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) : Bool :=
  let E := nkE cs (es ++ ds)
  match E.nodesOf.length with
  | 0 => false
  | m + 1 =>
    let K := ksOf Fc E
    if !(certC Fc K (lvOf Fc E) (m + 1)) then false else
    match allSomeL (cs.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      compLogs Fc E m logs, compDers Fc E m ders with
    | some Pp, some Nu, some De, some lg, some dr =>
      exLin Fc K m Pp Nu De [] [(MOr Fc K (m + 1)).one] lg dr
    | _, _, _, _, _ => false

/-- **A checked antiderivative up to a remainder whose trace is not integrable**: for the monic
curve `Yⁿ + ∑ aᵢ Yⁱ` with a single place at infinity (`nkShape`), the identity
`(∑ eⱼ θʲ)/(∑ dⱼ θʲ) = Hn(θ)/Hd(θ) + ∑ c U′/U + ∑ (Wn/Wd)′` (`exLin`) and the trace test
(`nkTrace`) on the remainder `Hn/Hd`. -/
def frontExTr (ps es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hn hd : List EE) (N : ℕ) : Bool :=
  let E := nkE ps (es ++ ds ++ (hn ++ hd))
  match E.nodesOf.length with
  | 0 => false
  | m + 1 =>
    let K := ksOf Fc E
    if !(curveShape Fc && certC Fc K (lvOf Fc E) (m + 1)) then false else
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (hn.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (hd.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      compLogs Fc E m logs, compDers Fc E m ders with
    | some Pp, some Nu, some De, some Hn, some Hd, some lg, some dr =>
      exLin Fc K m (Pp ++ [[(MOr Fc K m).one]]) Nu De Hn Hd lg dr &&
        (nkTrace Fc m E Pp Hn Hd N).isSome
    | _, _, _, _, _, _, _ => false

/-- **The trace test over any top level**: `true` when the curve has a single place at infinity
(`nkShape`), the integrand reduces modulo the curve (checked) and the integral of its trace is
not elementary one level down. -/
def frontTr (ps es ds : List EE) (N : ℕ) : Bool :=
  let E := nkE ps (es ++ ds)
  match E.nodesOf.length with
  | 0 => false
  | m + 1 =>
    let K := ksOf Fc E
    if !(curveShape Fc && certC Fc K (lvOf Fc E) (m + 1)) then false else
    match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e) with
    | some Pp, some Nu, some De => (nkTrace Fc m E Pp Nu De N).isSome
    | _, _, _ => false

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The value at `θ` of a polynomial in `θ` given by its coefficient expressions. -/
noncomputable def pv {K : (m : ℕ) → KindC m} (T : MTower Fc K Cc L) (nodes : List EE) (θ : L)
    (l : List EE) : L :=
  ∑ j ∈ Finset.range l.length, evE Fc T nodes (l.getD j (EE.cst 0)) * θ ^ j

/-- The value of the proposed logarithmic part `∑ c U′/U`. -/
noncomputable def logsE {K : (m : ℕ) → KindC m} (T : MTower Fc K Cc L) (nodes : List EE) (θ : L)
    (logs : List (ℚ × List EE)) : L :=
  (logs.map fun cU ↦ (cU.1 : L) * logDeriv (pv T nodes θ cU.2)).sum

/-- The value of the proposed rational part `∑ (Wn/Wd)′`. -/
noncomputable def dersE {K : (m : ℕ) → KindC m} (T : MTower Fc K Cc L) (nodes : List EE) (θ : L)
    (ders : List (List EE × List EE)) : L :=
  (ders.map fun W ↦ (pv T nodes θ W.1 / pv T nodes θ W.2)′).sum

lemma compL_val (m : ℕ) (E : EE) (T : MTower Fc (ksOf Fc E) Cc L) (hTr : T.Tr (m + 1)) (θ : L)
    (l : List EE) (Q : GPoly (LC (m + 1))) (hQ : compL Fc E m l = some Q) :
    T.evθ m hTr θ Q = pv T E.nodesOf θ l := by
  unfold compL at hQ
  obtain ⟨hQl, hQv⟩ := allSomeL_spec (MOr Fc (ksOf Fc E) (m + 1)).zero _ Q hQ
  simp only [List.length_map] at hQl
  rw [T.evθ_list m hTr θ, hQl, pv]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have := hQv j (by simpa using hj')
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at this
  rw [T.coe_sem_MPr, comp_spec Fc T _ (m + 1) hTr _ _ this, List.getD_eq_getElem _ _ hj']

lemma compLogs_val (m : ℕ) (E : EE) (T : MTower Fc (ksOf Fc E) Cc L) (hTr : T.Tr (m + 1))
    (θ : L) : ∀ (logs : List (ℚ × List EE)) (lg : List (ℚ × GPoly (LC (m + 1)))),
      compLogs Fc E m logs = some lg → T.logsV m hTr θ lg = logsE T E.nodesOf θ logs
  | [], lg, h => by
    simp only [compLogs, Option.some.injEq] at h
    subst h
    simp [MTower.logsV, logsE]
  | cU :: r, lg, h => by
    simp only [compLogs] at h
    split at h
    · rename_i U r' hU hr
      obtain rfl := Option.some.inj h
      rw [MTower.logsV, List.map_cons, List.sum_cons, ← MTower.logsV, logsE, List.map_cons,
        List.sum_cons, ← logsE, compLogs_val m E T hTr θ r r' hr, compL_val m E T hTr θ _ _ hU]
    · cases h

lemma compDers_val (m : ℕ) (E : EE) (T : MTower Fc (ksOf Fc E) Cc L) (hTr : T.Tr (m + 1))
    (θ : L) : ∀ (ders : List (List EE × List EE))
      (dr : List (GPoly (LC (m + 1)) × GPoly (LC (m + 1)))),
      compDers Fc E m ders = some dr → T.dersV m hTr θ dr = dersE T E.nodesOf θ ders
  | [], dr, h => by
    simp only [compDers, Option.some.injEq] at h
    subst h
    simp [MTower.dersV, dersE]
  | W :: r, dr, h => by
    simp only [compDers] at h
    split at h
    · rename_i a b r' ha hb hr
      obtain rfl := Option.some.inj h
      rw [MTower.dersV, List.map_cons, List.sum_cons, ← MTower.dersV, dersE, List.map_cons,
        List.sum_cons, ← dersE, compDers_val m E T hTr θ r r' hr, compL_val m E T hTr θ _ _ ha,
        compL_val m E T hTr θ _ _ hb]
    · cases h

/-- **`frontEx` certifies the proposed antiderivative**: in every realization `T` of the compiled
tower, for every root `θ` of `∑ cᵢ Yⁱ`, the integrand is
`∑ c U(θ)′/U(θ) + ∑ (Wn(θ)/Wd(θ))′`. -/
theorem frontEx_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (cs es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hb : frontEx Fc cs es ds logs ders = true)
    (T : MTower Fc (ksOf Fc (nkE cs (es ++ ds))) Cc L)
    (hn : T.n = (nkE cs (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : ∑ i ∈ Finset.range cs.length,
      evE Fc T (nkE cs (es ++ ds)).nodesOf (cs.getD i (EE.cst 0)) * θ ^ i = 0) :
    pv T (nkE cs (es ++ ds)).nodesOf θ es / pv T (nkE cs (es ++ ds)).nodesOf θ ds =
      logsE T (nkE cs (es ++ ds)).nodesOf θ logs + dersE T (nkE cs (es ++ ds)).nodesOf θ ders := by
  classical
  unfold frontEx at hb
  dsimp only at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE cs (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE cs (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn
  dsimp only at hb
  by_cases hc : certC Fc (ksOf Fc (nkE cs (es ++ ds))) (lvOf Fc (nkE cs (es ++ ds))) (m + 1) = true
  swap
  · rw [if_pos (by simpa using hc)] at hb; cases hb
  rw [if_neg (by simp [hc])] at hb
  have MS := T.mspecs hmon hdeg (lvOf Fc (nkE cs (es ++ ds))) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  split at hb
  · rename_i Pp Nu De lg dr hPp hNu hDe hlg hdr
    obtain ⟨hPl, hPe, hNe, hDe'⟩ :=
      nkR_vals m (nkE cs (es ++ ds)) cs es ds T hTr Pp Nu De hPp hNu hDe θ
    have hθ' : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
      rw [hPl, ← hθ]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
    have key := T.lin_eq0 m hTr θ Pp hθ' Nu De lg dr hb
    rw [hNe, hDe', compLogs_val m _ T hTr θ logs lg hlg, compDers_val m _ T hTr θ ders dr hdr]
      at key
    exact key
  · cases hb

/-- The proposed logarithmic part has an elementary integral. -/
lemma logsE_elem {K : (m : ℕ) → KindC m} (T : MTower Fc K Cc L) (nodes : List EE) (θ : L) :
    ∀ logs : List (ℚ × List EE), HasElementaryIntegral (logsE T nodes θ logs)
  | [] => by simpa [logsE] using hasElementaryIntegral_of_deriv (0 : L)
  | cU :: l => by
    rw [logsE, List.map_cons, List.sum_cons, ← logsE]
    refine HasElementaryIntegral.add ?_ (logsE_elem T nodes θ l)
    by_cases hu : pv T nodes θ cU.2 = 0
    · rw [hu, logDeriv, div_zero, mul_zero]
      simpa using hasElementaryIntegral_of_deriv (0 : L)
    · exact (hasElementaryIntegral_logDeriv _ hu).const_mul _
        (by rw [← map_ratCast (algebraMap Cc L) cU.1, deriv_algebraMap, T.hC, map_zero])

/-- The proposed rational part has an elementary integral. -/
lemma dersE_elem {K : (m : ℕ) → KindC m} (T : MTower Fc K Cc L) (nodes : List EE) (θ : L) :
    ∀ ders : List (List EE × List EE), HasElementaryIntegral (dersE T nodes θ ders)
  | [] => by simpa [dersE] using hasElementaryIntegral_of_deriv (0 : L)
  | W :: l => by
    rw [dersE, List.map_cons, List.sum_cons, ← dersE]
    exact (hasElementaryIntegral_of_deriv _).add (dersE_elem T nodes θ l)

/-- **`frontEx` is sound**: in every realization `T` of the compiled tower, for every root `θ` of
`∑ cᵢ Yⁱ`, the integrand has an elementary integral. -/
theorem frontEx_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (cs es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hb : frontEx Fc cs es ds logs ders = true)
    (T : MTower Fc (ksOf Fc (nkE cs (es ++ ds))) Cc L)
    (hn : T.n = (nkE cs (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : ∑ i ∈ Finset.range cs.length,
      evE Fc T (nkE cs (es ++ ds)).nodesOf (cs.getD i (EE.cst 0)) * θ ^ i = 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE cs (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE cs (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  have key := frontEx_valid hmon hdeg cs es ds logs ders hb T hn θ hθ
  unfold pv at key
  rw [key]
  exact (logsE_elem T _ θ logs).add (dersE_elem T _ θ ders)

/-- `frontEx` over the line of the command line (`nkLine`): the antiderivative. -/
theorem frontExLine_valid (cs es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hb : frontEx nkLine cs es ds logs ders = true)
    (T : MTower nkLine (ksOf nkLine (nkE cs (es ++ ds))) Cc L)
    (hn : T.n = (nkE cs (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : ∑ i ∈ Finset.range cs.length,
      evE nkLine T (nkE cs (es ++ ds)).nodesOf (cs.getD i (EE.cst 0)) * θ ^ i = 0) :
    pv T (nkE cs (es ++ ds)).nodesOf θ es / pv T (nkE cs (es ++ ds)).nodesOf θ ds =
      logsE T (nkE cs (es ++ ds)).nodesOf θ logs + dersE T (nkE cs (es ++ ds)).nodesOf θ ders :=
  frontEx_valid (lineC_monic _) (lineC_deg _) cs es ds logs ders hb T hn θ hθ

/-- `frontEx` over the line of the command line (`nkLine`): the decision. -/
theorem frontExLine_sound (cs es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hb : frontEx nkLine cs es ds logs ders = true)
    (T : MTower nkLine (ksOf nkLine (nkE cs (es ++ ds))) Cc L)
    (hn : T.n = (nkE cs (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : ∑ i ∈ Finset.range cs.length,
      evE nkLine T (nkE cs (es ++ ds)).nodesOf (cs.getD i (EE.cst 0)) * θ ^ i = 0) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE cs (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE cs (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) :=
  frontEx_sound (lineC_monic _) (lineC_deg _) cs es ds logs ders hb T hn θ hθ

/-- **`frontTr` is sound**: in every realization `T` of the compiled tower, for every root `θ`
of `Yⁿ + ∑ aᵢ Yⁱ` generating the field over the tower, the integrand has no elementary
integral. -/
theorem frontTr_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ)
    (hb : frontTr Fc ps es ds N = true)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  unfold frontTr at hb
  dsimp only at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (nkE ps (es ++ ds)))
      (lvOf Fc (nkE ps (es ++ ds))) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (nkE ps (es ++ ds))) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  split at hb
  · rename_i Pp Nu De hPp hNu hDe
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨hPl, hPe, hNe, hDe'⟩ :=
      nkR_vals m (nkE ps (es ++ ds)) ps es ds T hTr Pp Nu De hPp hNu hDe θ
    have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i =
        0 := by
      rw [hPl, ← hθ]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
    obtain ⟨-, -, hnot⟩ := nkTrace_sound hmon hdeg hsh m (nkE ps (es ++ ds)) Pp Nu De N o ho T hn
      hc hTr θ hθ' hgen
    rw [← hNe, ← hDe']
    exact hnot
  · cases hb

/-- **`frontExTr` is sound**: in every realization `T` of the compiled tower, for every root
`θ` of `Yⁿ + ∑ aᵢ Yⁱ` generating the field over the tower, the integrand has no elementary
integral. -/
theorem frontExTr_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hn hd : List EE) (N : ℕ)
    (hb : frontExTr Fc ps es ds logs ders hn hd N = true)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) Cc L)
    (hnn : T.n = (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin
      (T.F (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf.length) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  unfold frontExTr at hb
  dsimp only at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hnn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) (lvOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  split at hb
  · rename_i Pp Nu De Hn Hd lg dr hPp hNu hDe hHn hHd hlg hdr
    obtain ⟨hlin, htrc⟩ := Bool.and_eq_true_iff.mp hb
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp htrc
    obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m (nkE ps (es ++ ds ++ (hn ++ hd))) ps es ds T hTr Pp Nu De hPp hNu hDe θ
    have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i =
        0 := by
      rw [hPl, ← hθ]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
    have h1 : T.evP m [(MOr Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) m).one] = 1 := by
      have := T.coe_sem_MPr m hTr.of_succ (MOr Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) m).one
      rw [(T.MPr m hTr.of_succ).sem_one] at this
      simp only [MTower.evP, evPL, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
      exact this.symm
    have hθ2 : ∑ i ∈ Finset.range (Pp ++ [[(MOr Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) m).one]]).length,
        T.evP m ((Pp ++ [[(MOr Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) m).one]]).getD i []) * θ ^ i = 0 := by
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, ← hθ', add_comm]
      congr 1
      · have hl : (Pp ++ [[(MOr Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) m).one]]).getD
            Pp.length [] = [(MOr Fc (ksOf Fc (nkE ps (es ++ ds ++ (hn ++ hd)))) m).one] := by
          simp [List.getD_eq_getElem?_getD]
        rw [hl, h1, one_mul]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (Finset.mem_range.mp hi),
          ← List.getD_eq_getElem?_getD]
    have key := T.lin_eq m hTr θ _ hθ2 Nu De Hn Hd lg dr hlin
    obtain ⟨-, -, hnot⟩ := nkTrace_sound hmon hdeg hsh m (nkE ps (es ++ ds ++ (hn ++ hd))) Pp Hn Hd N o ho T hnn hc hTr θ hθ' hgen
    rw [← hNe, ← hDe', key]
    intro hel
    apply hnot
    have := hel.sub ((T.logsV_elem m hTr θ lg).add (T.dersV_elem m hTr θ dr))
    rwa [add_sub_cancel_right] at this
  · cases hb

/-- `frontExTr` over the line of the command line (`nkLine`). -/
theorem frontExTrLine_sound (ps es ds : List EE) (logs : List (ℚ × List EE))
    (ders : List (List EE × List EE)) (hn hd : List EE) (N : ℕ)
    (hb : frontExTr nkLine ps es ds logs ders hn hd N = true)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds ++ (hn ++ hd)))) Cc L)
    (hnn : T.n = (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin
      (T.F (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf.length) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds ++ (hn ++ hd))).nodesOf (ds.getD j (EE.cst 0)) *
            θ ^ j)) :=
  frontExTr_sound (lineC_monic _) (lineC_deg _) ps es ds logs ders hn hd N hb T hnn θ hθ hgen

/-- `frontTr` over the line of the command line (`nkLine`). -/
theorem frontTrLine_sound (ps es ds : List EE) (N : ℕ)
    (hb : frontTr nkLine ps es ds N = true)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L,
      z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ¬ HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) :=
  frontTr_sound (lineC_monic _) (lineC_deg _) ps es ds N hb T hn θ hθ hgen

end Front

end Curves.MT
