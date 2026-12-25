import RischTragerBronstein.Mixed.FrontNKC230
import RischTragerBronstein.Mixed.NKExactTREQ237

/-!
# (a237) Constant curves over an exponential: the front end of a230 with the candidates on the fast rows

`frontNKExpC` (a230, `Mixed/FrontNKC230.lean`) runs the candidates `preTRE` with `exactTRE`
(rows computed with `MOr`). `frontNKExpCQ` is the same front end (`nkCCore`, same checks, same
gate `frontNKExpCGate`) with `searchTREPQ` (`Mixed/NKExactTREQ237.lean`): the candidates with
`exactTREQ` (fast rows), then the enumeration.

* **`frontNKExpCQ_sound`**: every answer is correct (the statement of `frontNKExpC_sound`).
* **`frontNKExpCQ_decides`**: under `frontNKExpCGate`, for every realization and generating
  root there is `N₀` such that the front end answers, correctly, for every `N ≥ N₀` (the
  statement of `frontNKExpC_decides`).
* `frontNKExpCQLine_sound`, `frontNKExpCQLine_decides`: over the line of the command line.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys Tower.NestP

universe u

section Defs

variable (Fc : BPoly ℚ)

/-- The last step of `frontNKExpCQ`: the exact part by `searchTREPQ` on the candidates `preTRE`,
the trace part by `elM`. -/
def finCQ (m : ℕ) (E : EE) (N : ℕ) :
    LC m → List (GPoly (LC m)) → List (GPoly (LC m)) → Option Bool := fun a Pp fp ↦
  match searchTREPQ Fc (ksOf Fc E) m a (rdeE Fc (ksOf Fc E) (lvOf Fc E) m)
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

/-- **The front end for a constant curve over an exponential**: `∫ ∑ⱼ eⱼ θʲ`,
`θⁿ + ∑ᵢ aᵢ θⁱ = 0`, by `searchTREPQ` (candidates `preTRE`, then the enumeration up to `N`) and
`elM` at the bound `N`. -/
def frontNKExpCQ (ps es : List EE) (N : ℕ) : Option Bool :=
  match (nkE ps es).nodesOf.length with
  | 0 => none
  | m + 1 => nkCCore Fc m (nkE ps es) ps es (finCQ Fc m (nkE ps es) N)

end Defs

variable {Fc : BPoly ℚ}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of the front end for constant curves is correct** (whatever the curve it
accepted): for every realization `T` of the compiled tower and every root `θ` generating `L`. -/
theorem nkCCoreQ_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : nkCCore Fc m E ps es (finCQ Fc m E N) = some b)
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
  unfold finCQ at hfin
  split at hfin
  swap
  · cases hfin
  rename_i res b' hres hb'
  obtain rfl := (Option.some.inj hfin).symm
  have key : HasElementaryIntegral (∑ j ∈ Finset.range Pp.length, T.evP m (fp.getD j []) * θ ^ j) ↔
      res = true ∧ HasElementaryIntegral (T.ev (m + 1)
        (nkTau Fc (ksOf Fc E) m Pp.length (nkFl Fc (ksOf Fc E) m fp)
          (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)))) := by
    rcases searchTREPQ_sound Fc (ksOf Fc E) m a _ _ _ _ N res hres with
      ⟨r, N0, C, Ci, Tc, Ti, hex⟩ | ⟨r, N0, C, Ci, Tc, Ti, hex⟩
    · exact T.nk_iffTREQ hmon hdeg m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp r N0 C Ci
        Tc Ti res hex
    · exact T.nk_iffTRE hmon hdeg m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp r N0 C Ci
        Tc Ti res hex
  rw [hint, key, Bool.and_eq_true]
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
theorem nkCCoreQ_decides [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es : List EE) (b0 : Bool)
    (hg : nkCCore Fc m E ps es (gateC Fc m E) = some b0)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, nkCCore Fc m E ps es (finCQ Fc m E N) = some b ∧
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
  obtain ⟨N₀, hN₀⟩ := T.nk_decidesTREPQ hmon hdeg hsh m hn hc hka Pp hshp hsh0 θ hθ' hgen _ hs fp
    F0 hF0 hlen hcoef (preTRE Fc (ksOf Fc E) m Pp)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨b, res, hb, hres, hiff⟩ := hN₀ N hN
  refine ⟨res && b, ?_, ?_⟩
  · rw [hall]
    unfold finCQ
    rw [hres, hb]
  · rw [hint, hiff, Bool.and_eq_true]

/-- **Every answer of `frontNKExpCQ` is correct.** -/
theorem frontNKExpCQ_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExpCQ Fc ps es N = some b)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true := by
  unfold frontNKExpCQ at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  exact nkCCoreQ_sound hmon hdeg m _ ps es N b hb T hn θ hθ hgen

/-- **`frontNKExpCQ` decides typed constant curves**: when `frontNKExpCGate` holds, for every
realization `T` of the compiled tower and every root `θ` of the curve generating `L` over it,
there is `N₀` such that for every `N ≥ N₀` the front end answers, and the answer is correct. -/
theorem frontNKExpCQ_decides [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es : List EE)
    (hg : frontNKExpCGate Fc ps es = true)
    (T : MTower Fc (ksOf Fc (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontNKExpCQ Fc ps es N = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE Fc T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) := by
  unfold frontNKExpCGate at hg
  unfold frontNKExpCQ
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps es).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps es).nodesOf.length with _ | m
    · rw [h0] at hg; cases hg
    · exact ⟨m, rfl⟩
  rw [hlen] at hg hn hgen ⊢
  dsimp only at hg ⊢
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hg
  exact nkCCoreQ_decides hmon hdeg m _ ps es b0 hb0 T hn θ hθ hgen

/-- **`frontNKExpCQ_sound` over the line of the command line** (`nkLine`). -/
theorem frontNKExpCQLine_sound (ps es : List EE) (N : ℕ) (b : Bool)
    (hb : frontNKExpCQ nkLine ps es N = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true :=
  frontNKExpCQ_sound (lineC_monic _) (lineC_deg _) ps es N b hb T hn θ hθ hgen

/-- **`frontNKExpCQ_decides` over the line of the command line** (`nkLine`). -/
theorem frontNKExpCQLine_decides (ps es : List EE)
    (hg : frontNKExpCGate nkLine ps es = true)
    (T : MTower nkLine (ksOf nkLine (nkE ps es)) Cc L) (hn : T.n = (nkE ps es).nodesOf.length)
    (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps es).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps es).nodesOf.length) {θ}) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ b, frontNKExpCQ nkLine ps es N = some b ∧
      (HasElementaryIntegral (∑ j ∈ Finset.range ps.length,
        evE nkLine T (nkE ps es).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) ↔ b = true) :=
  frontNKExpCQ_decides (lineC_monic _) (lineC_deg _) ps es hg T hn θ hθ hgen

end Front

end Curves.MT
