import RischTragerBronstein.Mixed.CompleteMaster
import RischTragerBronstein.Mixed.FrontDecideTotal
import RischTragerBronstein.Mixed.MTBaseCurve

/-!
# Constructive Antiderivative Witness Extraction Across Total Decision Classes (`CompleteWitness`)

In `Complete.lean` and `CompleteMaster.lean`, the total decision functions (`Problem.decideClass`,
`decideMasterE`, `decideMaster`) discard the constructive antiderivative witnesses computed internally
by `integrateRational`, `integrateTF`, `integrateKum`, `integrateTc`, `baseCurveW`, and `antiCheckR`
via `.isSome : Option α → Bool`.

This module exposes **certified constructive witness extraction** across total decision classes:

1. **Explicit `antiCheckR` derivative-certificate specification (`Curves.MT.Front.antiCheckR_spec`)**:
   * Complements `KumAnti.antiCheck_spec` by proving that `antiCheckR n p ks A e = true` certifies
     both `evE (kumC n p) T nodes (antiDR n p A) = evE (kumC n p) T nodes e` and the full Liouville +
     algebraic `RootSum` derivative identity
     `⟦e⟧ = ⟦A.v⟧′ + ∑ cᵢ ⟦uᵢ⟧′/⟦uᵢ⟧ + ∑ ⟦Uₖ⟧′ rₖ(⟦Uₖ⟧)/sₖ(⟦Uₖ⟧)` with `⟦uᵢ⟧ ≠ 0`, `sₖ` squarefree,
     `deg rₖ < deg sₖ`, and `sₖ(⟦Uₖ⟧) ≠ 0` in every realization of the curve.

2. **Tower `ADW` base extraction & constructive number-field `CurveWQ` extraction
   (`adwBase`, `MTower.ValidW.base_hei`, `elMW_base_curveWQ`, `integrateTcW`, `kumDecideTotalW`)**:
   * `adwBase w : LC 0` extracts the level-`0` curve remainder of an `ADW m` tower witness, with
     `T.ValidW m q w → HasElementaryIntegralIn (T.ev 0 (adwBase w))`.
   * `elMW_base_curveWQ` proves by induction on the tower height `m` that whenever
     `elMW Fc ks lv m q N = some (some w)`, either `adwBase w = (MO Fc ks 0).zero` (zero curve
     remainder) or `baseCurveW Fc (adwBase w) N = some (some cw)` for a constructive number-field
     `ℚ[γ]/(M)` curve antiderivative witness `cw : CurveWQ` (certified in every curve realization by
     `baseCurve_explicit` / `baseCurve_explicit_mob`).
   * `integrateTcW` and `kumDecideTotalW` assemble total constructive integrators over arbitrary
     `HasBase` algebraic curves `F(x, y) = 0` and Kummer radical curves `yⁿ = p(x)` (combining
     `antiCheck` / `antiCheckR` derivative certificates with `ADW` + `CurveWQ` witnesses).

3. **Problem-level total constructive witness extraction
   (`UEWitness`, `Witness`, `clsW`, `decideClassW`, `witness_valid`, `decideClassW_none`,
   `decideClassW_isSome_iff`, and `decideClassWF` / `witness_validF`)**:
   * `clsW : MasterProblem → Bool` and `decideClassW (p : MasterProblem) (h : clsW p = true) :
     Option Witness` return `some W` when `p` is elementary (carrying the explicit `RationalIntegral`,
     `ADW` + `baseRat`, `KumWit` / `ADW` + `CurveWQ`, or substituted witness) and `none` when `p` is
     provably non-elementary.
   * **`witness_valid`**: `decideClassW p h = some W` implies `W.Valid Kc E p v` and
     `HasElementaryIntegral v` in every model `p.Model Kc E v`.
   * **`decideClassW_none`** & **`decideClassW_isSome_iff`**: `decideClassW p h = none` implies
     `¬HasElementaryIntegral v`, so `(decideClassW p h).isSome = true ↔ HasElementaryIntegral v`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

/-! ### Part 1: Tower `ADW` Base Extraction & Constructive Number-Field `CurveWQ` Witnesses -/

namespace Curves.MT

open CPoly Sup Curves.LT

/-- Extract the level-`0` base-curve remainder `c₀ : LC 0` at the bottom of a tower antiderivative
witness `ADW m`. -/
def adwBase : {m : ℕ} → ADW m → LC 0
  | 0, w => (w : LC 0)
  | _ + 1, w => adwBase (w : LevelW _ × ADW _).2

lemma adwBase_zeroW (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) :
    ∀ m : ℕ, adwBase (zeroW Fc ks m) = (MO Fc ks 0).zero
  | 0 => rfl
  | m + 1 => adwBase_zeroW Fc ks m

section ValidBase

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- Every valid tower witness `T.ValidW m q w` certifies that its level-`0` curve remainder
`adwBase w` has an elementary integral in `T.F 0`. -/
theorem MTower.ValidW.base_hei (T : MTower Fc ks Cc L) :
    ∀ {m : ℕ} {q : LC m} {w : ADW m},
      T.ValidW m q w → HasElementaryIntegralIn (T.ev 0 (adwBase w))
  | 0, _, _, h => h.2
  | m + 1, _, _, ⟨_, _, hrest⟩ => MTower.ValidW.base_hei (m := m) T hrest

end ValidBase

/-- **Constructive number-field curve witness extraction from `elMW`**: whenever
`elMW Fc ks lv m q N = some (some w)`, either the level-`0` curve remainder `adwBase w` is
identically `(MO Fc ks 0).zero`, or `baseCurveW Fc (adwBase w) N` produces `some (some cw)` for an
explicit number-field curve antiderivative witness `cw : CurveWQ` (certified by
`baseCurve_explicit` / `baseCurve_explicit_mob`). -/
theorem elMW_base_curveWQ (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) :
    ∀ (m : ℕ) (q : LC m) (N : ℕ) (w : ADW m),
      elMW Fc ks lv m q N = some (some w) →
      adwBase w = (MO Fc ks 0).zero ∨
        ∃ cw : CurveWQ, baseCurveW Fc (adwBase w) N = some (some cw)
  | 0, q, N, w, h => by
    simp only [elMW, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, hif⟩ := h
    cases b
    · simp at hif
    · simp only [↓reduceIte] at hif
      obtain rfl := Option.some.inj hif
      have hbw := decideTotalW_isSome Fc ((codeW (cvNorm Fc q)).map trim) (codeQ (cvNorm Fc q)) N
      change (baseCurveW Fc q N).map Option.isSome = _ at hbw
      rw [hb] at hbw
      obtain ⟨o, ho1, ho2⟩ := Option.map_eq_some_iff.mp hbw
      obtain ⟨cw, rfl⟩ := Option.isSome_iff_exists.mp ho2
      exact Or.inr ⟨cw, ho1⟩
  | m + 1, q, N, w, h => by
    unfold elMW at h
    dsimp only at h
    split_ifs at h with hz
    · obtain rfl := Option.some.inj (Option.some.inj h)
      exact Or.inl (adwBase_zeroW Fc ks (m + 1))
    · cases hk : ks m with
      | prim η =>
        rw [hk] at h
        dsimp only at h
        split_ifs at h
        · cases h
        · split at h
          · cases h
          · obtain ⟨o, ho1, ho2⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.mp ho2
            rw [hw0] at ho1
            exact elMW_base_curveWQ Fc ks lv m _ N w0 ho1
      | exp a =>
        rw [hk] at h
        dsimp only at h
        split_ifs at h
        · cases h
        · split at h
          · cases h
          · obtain ⟨o, ho1, ho2⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.mp ho2
            rw [hw0] at ho1
            exact elMW_base_curveWQ Fc ks lv m _ N w0 ho1

end Curves.MT

/-! ### Verified `antiCheckR` Derivative Specification & Constructive Curve/Kummer Integrators -/

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

section AntiCheckRSpec

universe u

variable {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The explicit value of `antiDR` as a Liouville derivative plus rational-over-squarefree
`RootSum` logarithmic derivatives. -/
lemma evE_antiDR (n : ℕ) (hn : 0 < n) (p : CPoly ℚ) (hp : toPoly p ≠ 0)
    (T : MTower (kumC n p) ks Cc L) (nodes : List EE) (A : KAntiR)
    (hv : A.v.nf = true) (hlogs : ∀ cu ∈ A.logs, cu.2.nf = true)
    (hrs : ∀ t ∈ A.rs, t.2.2.nf = true) :
    evE (kumC n p) T nodes (antiDR n p A) =
      (evE (kumC n p) T nodes A.v)′ +
      (A.logs.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum +
      (A.rs.map fun t ↦ (evE (kumC n p) T nodes t.2.2)′ *
        (aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.1) /
          aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1))).sum := by
  unfold antiDR
  have hrec : ∀ l : List (CPoly ℚ × CPoly ℚ × EE), (∀ t ∈ l, t.2.2.nf = true) →
      evE (kumC n p) T nodes (l.foldr (fun t acc ↦
        EE.add (EE.mul (dE n p t.2.2)
          (EE.mul (polyAt t.2.2 t.1) (EE.inv (polyAt t.2.2 t.2.1)))) acc)
        (antiD n p ⟨A.v, A.logs⟩)) =
      evE (kumC n p) T nodes (antiD n p ⟨A.v, A.logs⟩) +
      (l.map fun t ↦ (evE (kumC n p) T nodes t.2.2)′ *
        (aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.1) /
          aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t rest ih =>
      intro hl
      simp only [List.foldr_cons, evE, List.map_cons, List.sum_cons]
      rw [ih fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht'),
        evE_dE n hn p hp T nodes t.2.2 (hl t List.mem_cons_self),
        evE_polyAt, evE_polyAt, ← div_eq_mul_inv]
      ring
  rw [hrec A.rs hrs, evE_antiD n hn p hp T nodes A.v hv A.logs hlogs]

/-- **Explicit derivative certificate specification for `antiCheckR`** (complementing
`KumAnti.antiCheck_spec` and `KumRootSum.antiCheckR_elementary`): if `antiCheckR n p ks A e = true`,
then in every realization `T` of `yⁿ = p(x)`:
1. `evE (kumC n p) T nodes (antiDR n p A) = evE (kumC n p) T nodes e`;
2. `⟦e⟧ = ⟦A.v⟧′ + ∑ cᵢ ⟦uᵢ⟧′/⟦uᵢ⟧ + ∑ ⟦Uₖ⟧′ rₖ(⟦Uₖ⟧)/sₖ(⟦Uₖ⟧)`;
3. every `⟦uᵢ⟧ ≠ 0`, and every `(rₖ, sₖ, Uₖ) ∈ A.rs` has `sₖ` squarefree, `deg rₖ < deg sₖ`, and
   `sₖ(⟦Uₖ⟧) ≠ 0`. -/
theorem antiCheckR_spec (n : ℕ) (p : CPoly ℚ) (A : KAntiR) (e : EE)
    (h : antiCheckR n p ks A e = true) (T : MTower (kumC n p) ks Cc L) (nodes : List EE) :
    evE (kumC n p) T nodes (antiDR n p A) = evE (kumC n p) T nodes e ∧
    evE (kumC n p) T nodes e =
      (evE (kumC n p) T nodes A.v)′ +
      (A.logs.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T nodes cu.2)).sum +
      (A.rs.map fun t ↦ (evE (kumC n p) T nodes t.2.2)′ *
        (aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.1) /
          aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1))).sum ∧
    (∀ cu ∈ A.logs, evE (kumC n p) T nodes cu.2 ≠ 0) ∧
    (∀ t ∈ A.rs, Squarefree (toPoly t.2.1) ∧ (toPoly t.1).degree < (toPoly t.2.1).degree ∧
      aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1) ≠ 0) := by
  have h' := h
  simp only [antiCheckR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨hn, hpz⟩, hv⟩, hlogs⟩, hrs⟩, hz⟩ := h'
  have hp : toPoly p ≠ 0 := fun h0 ↦ by rw [(isZero_iff p).mpr h0] at hpz; cases hpz
  have hzero := zeroE_spec n p _ hz T nodes
  simp only [EE.sub, evE] at hzero
  rw [← sub_eq_add_neg, sub_eq_zero] at hzero
  have hne : ∀ cu ∈ A.logs, evE (kumC n p) T nodes cu.2 ≠ 0 := fun cu hcu h0 ↦ by
    have h1 := zeroE_spec n p _ (hlogs cu hcu).2 T nodes
    simp only [EE.sub, evE, h0, zero_mul, Rat.cast_one, zero_add] at h1
    exact one_ne_zero (neg_eq_zero.mp h1)
  have hrs_ok : ∀ t ∈ A.rs, Squarefree (toPoly t.2.1) ∧
      (toPoly t.1).degree < (toPoly t.2.1).degree ∧
      aeval (evE (kumC n p) T nodes t.2.2) (toPoly t.2.1) ≠ 0 := fun t ht ↦ by
    obtain ⟨⟨⟨_, hsq⟩, hdeg⟩, hs1⟩ := hrs t ht
    refine ⟨squarefreeCheck_sound hsq, degree_lt_of_trim hdeg, fun h0 ↦ ?_⟩
    have h1 := zeroE_spec n p _ hs1 T nodes
    simp only [EE.sub, evE, evE_polyAt, h0, zero_mul, Rat.cast_one, zero_add] at h1
    exact one_ne_zero (neg_eq_zero.mp h1)
  refine ⟨hzero, ?_, hne, hrs_ok⟩
  rw [← hzero]
  exact evE_antiDR n hn p hp T nodes A hv (fun cu hcu ↦ (hlogs cu hcu).1)
    (fun t ht ↦ (hrs t ht).1.1.1)

end AntiCheckRSpec

/-- Constructive `frontIntegrate` base-curve witness lemma. -/
theorem frontIntegrate_base_curveWQ (Fc : BPoly ℚ) (e : EE) (N : ℕ) (w : ADW e.nodesOf.length)
    (h : frontIntegrate Fc e N = some (some w)) :
    adwBase w = (MO Fc (ksOf Fc e) 0).zero ∨
      ∃ cw : CurveWQ, baseCurveW Fc (adwBase w) N = some (some cw) := by
  unfold frontIntegrate at h
  split_ifs at h
  obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp h
  exact elMW_base_curveWQ Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length q N w hq

/-- **Constructive tower + number-field curve antiderivative witness** for an expression `e : EE`
over a plane algebraic curve `Fc : BPoly ℚ`:
* `adw`: the level-by-level `LevelW` rational + `RootSum` tower antiderivative witness;
* `bound`: the bound `N` at which the front end certified `adw`;
* `curveW`: the explicit number-field `ℚ[γ]/(M)` base-curve antiderivative witness `CurveWQ` from
  `baseCurveW Fc (adwBase adw) bound` (`none` only when `adwBase adw` is the zero code). -/
structure CurveTowerWit (Fc : BPoly ℚ) (e : EE) where
  adw : ADW e.nodesOf.length
  bound : ℕ
  curveW : Option CurveWQ

/-- **Total constructive integrator over any `HasBase` algebraic curve `Fc`**: returns `some W`
with a certified `ADW` + `CurveWQ` witness when `e` is elementary, and `none` when `e` is not
elementary. -/
def integrateTcW (Fc : BPoly ℚ) (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true) : Option (CurveTowerWit Fc e) :=
  let N := boundTc Fc hmon hdeg hb e h
  (integrateTc Fc hmon hdeg hb e h).map fun w ↦
    ⟨w, N, (baseCurveW Fc (adwBase w) N).join⟩

/-- **Constructive witness on a Kummer radical curve `yⁿ = p(x)`**:
* `.anti A`: a rational-coefficient Liouville antiderivative verified by `antiCheck`;
* `.antiR A`: a Liouville + algebraic `RootSum` antiderivative verified by `antiCheckR`;
* `.tower W`: a full `ADW` + `CurveWQ` number-field curve witness from `integrateTcW`. -/
inductive KumWit (n : ℕ) (p : CPoly ℚ) (e : EE)
  | anti (A : KAnti)
  | antiR (A : KAntiR)
  | tower (W : CurveTowerWit (kumC n p) e)

/-- **Total constructive integrator over `yⁿ = p(x)`**: checks optional `KAnti` and `KAntiR`
derivative certificates first when `e` has no transcendental nodes, then runs `integrateTcW`. -/
def kumDecideTotalW (candsA : List KAnti) (candsAR : List KAntiR)
    (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE)
    (h : frontOKc (kumC n p) e = true) : Option (KumWit n p e) :=
  let certOpt : Option (KumWit n p e) :=
    if e.nodesOf.isEmpty then
      match candsA.find? (fun A ↦ antiCheck n p (ksOf (kumC n p) e) A e) with
      | some A => some (.anti A)
      | none =>
        (candsAR.find? (fun A ↦ antiCheckR n p (ksOf (kumC n p) e) A e)).map .antiR
    else none
  match certOpt with
  | some kw => some kw
  | none =>
    (integrateTcW (kumC n p) (kumC_monic n (kumOK_pos n p hk) p)
      (kumC_deg n (kumOK_pos n p hk) p) (hasBase_of_kumOK n p hk) e h).map .tower

section CurveTowerSpecs

universe u

/-- Semantic validity of a `CurveTowerWit Fc e` in an `MTower` realization `T`. -/
def CurveTowerWit.Valid {Fc : BPoly ℚ} {e : EE} {Cc L : Type u}
    [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
    [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (W : CurveTowerWit Fc e) (T : MTower Fc (ksOf Fc e) Cc L) : Prop :=
  (∃ q, T.ev e.nodesOf.length q = evE Fc T e.nodesOf e ∧ T.ValidW e.nodesOf.length q W.adw) ∧
  (W.curveW = none → adwBase W.adw = (MO Fc (ksOf Fc e) 0).zero) ∧
  (∀ cw, W.curveW = some cw → baseCurveW Fc (adwBase W.adw) W.bound = some (some cw))

theorem integrateTcW_valid {Fc : BPoly ℚ} (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true)
    (W : CurveTowerWit Fc e) (hW : integrateTcW Fc hmon hdeg hb e h = some W)
    {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
    [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    W.Valid T ∧ HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  unfold integrateTcW at hW
  dsimp only at hW
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hW
  have hfi : frontIntegrate Fc e (boundTc Fc hmon hdeg hb e h) = some (some w) := by
    rw [integrateTc_eq Fc hmon hdeg hb e h, hw]
  refine ⟨⟨integrateTc_some hmon hdeg hb e h w hw T hn hgen, ?_, ?_⟩,
    integrateTc_elementary hmon hdeg hb e h w hw T hn hgen⟩
  · intro hnone
    rcases frontIntegrate_base_curveWQ Fc e _ w hfi with hz | ⟨cw, hcw⟩
    · exact hz
    · rw [hcw] at hnone; cases hnone
  · intro cw hcw
    cases hbw : baseCurveW Fc (adwBase w) (boundTc Fc hmon hdeg hb e h) with
    | none => rw [hbw] at hcw; cases hcw
    | some inner =>
      rw [hbw, Option.join_some] at hcw
      dsimp only at hcw
      rw [hcw]

theorem integrateTcW_none {Fc : BPoly ℚ} (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (hb : HasBase Fc) (e : EE) (h : frontOKc Fc e = true)
    (hW : integrateTcW Fc hmon hdeg hb e h = none)
    {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
    [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  unfold integrateTcW at hW
  dsimp only at hW
  rw [Option.map_eq_none_iff] at hW
  exact integrateTc_none hmon hdeg hb e h hW T hn hgen

/-- Semantic validity of a `KumWit n p e` in an `MTower` realization `T`. -/
def KumWit.Valid {n : ℕ} {p : CPoly ℚ} {e : EE} {Cc L : Type u}
    [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
    [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (kw : KumWit n p e) (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) : Prop :=
  match kw with
  | .anti A =>
    antiCheck n p (ksOf (kumC n p) e) A e = true ∧
    evE (kumC n p) T e.nodesOf e =
      (evE (kumC n p) T e.nodesOf A.v)′ +
      (A.logs.map fun cu ↦ ((cu.1 : ℚ) : L) * logDeriv (evE (kumC n p) T e.nodesOf cu.2)).sum ∧
    (∀ cu ∈ A.logs, evE (kumC n p) T e.nodesOf cu.2 ≠ 0)
  | .antiR A =>
    antiCheckR n p (ksOf (kumC n p) e) A e = true ∧
    evE (kumC n p) T e.nodesOf (antiDR n p A) = evE (kumC n p) T e.nodesOf e ∧
    (∀ cu ∈ A.logs, evE (kumC n p) T e.nodesOf cu.2 ≠ 0) ∧
    (∀ t ∈ A.rs, Squarefree (toPoly t.2.1) ∧ (toPoly t.1).degree < (toPoly t.2.1).degree ∧
      aeval (evE (kumC n p) T e.nodesOf t.2.2) (toPoly t.2.1) ≠ 0)
  | .tower W => W.Valid T

theorem kumDecideTotalW_valid (candsA : List KAnti) (candsAR : List KAntiR)
    (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE) (h : frontOKc (kumC n p) e = true)
    (kw : KumWit n p e) (hkw : kumDecideTotalW candsA candsAR n p hk e h = some kw)
    {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
    [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    kw.Valid T ∧ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumDecideTotalW at hkw
  dsimp only at hkw
  split at hkw
  · rename_i kw₀ hcert
    obtain rfl := Option.some.inj hkw
    split_ifs at hcert with hemp
    split at hcert
    · rename_i A hfind
      obtain rfl := Option.some.inj hcert
      have hchk := List.find?_some hfind
      obtain ⟨hval, hne⟩ := antiCheck_spec n p A e hchk T e.nodesOf
      exact ⟨⟨hchk, hval, hne⟩, antiCheck_elementary n p A e hchk T e.nodesOf⟩
    · obtain ⟨A, hfind, rfl⟩ := Option.map_eq_some_iff.mp hcert
      have hchk := List.find?_some hfind
      obtain ⟨hdr, _, hne, hrs⟩ := antiCheckR_spec n p A e hchk T e.nodesOf
      exact ⟨⟨hchk, hdr, hne, hrs⟩, antiCheckR_elementary n p A e hchk T e.nodesOf⟩
  · obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp hkw
    exact integrateTcW_valid _ _ _ e h W hW T hn hgen

theorem kumDecideTotalW_none (candsA : List KAnti) (candsAR : List KAntiR)
    (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (e : EE) (h : frontOKc (kumC n p) e = true)
    (hkw : kumDecideTotalW candsA candsAR n p hk e h = none)
    {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
    [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  unfold kumDecideTotalW at hkw
  dsimp only at hkw
  split at hkw
  · cases hkw
  · rw [Option.map_eq_none_iff] at hkw
    exact integrateTcW_none _ _ _ e h hkw T hn hgen

end CurveTowerSpecs

end Curves.MT.Front

/-! ### Part 2: Problem-Level Total Constructive Witness Extraction (`decideClassW`, `witness_valid`) -/

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front CPoly Sup Biquad

/-- **Constructive antiderivative witness for a unified expression `UE`**:
* `.rat A D I`: explicit Hermite + Rothstein-Trager `RootSum` antiderivative `I : RationalIntegral ℚ`
  satisfying `rationalCheck A D I = true`;
* `.line t w ratBase`: `MTower` `ADW` witness `w` over `ℚ(x)` together with the rational base
  antiderivative `ratBase = baseRat (lineC [0, -1]) (adwBase w)`;
* `.rad n a p t kw`: constructive Kummer witness (`antiCheck`, `antiCheckR`, or `ADW` + `CurveWQ`)
  over `yⁿ = p(x)`;
* `.subE0`, `.subL0`, `.subA0`, `.subL`, `.subInv`, `.subR2`: constructive witness of the
  variable-substituted or radical-normalized integrand. -/
inductive UEWitness : Type
  | rat (A D : CPoly ℚ) (I : RationalIntegral ℚ)
  | line (t : EE) (w : ADW t.nodesOf.length) (ratBase : Option (RationalIntegral ℚ × GFrac ℚ))
  | rad (n : ℕ) (a : UE) (p : CPoly ℚ) (t : EE) (kw : KumWit n p t)
  | subE0 (e' : UE) (inner : UEWitness)
  | subL0 (g : UE) (inner : UEWitness)
  | subA0 (g : UE) (inner : UEWitness)
  | subL (e' : UE) (inner : UEWitness)
  | subInv (r : ℚ) (n : ℕ) (a e' : UE) (inner : UEWitness)
  | subR2 (j₁ j₂ : ℕ) (a e' : UE) (inner : UEWitness)

/-- **Constructive antiderivative witness for a `MasterProblem`**:
unifies `UEWitness`, trigonometric substitution witnesses (`u = tan(x/2)`, `t = tan x`, and Euler
complex-exponential tower witnesses `τ = cos b + i sin b`), and general `HasBase` algebraic-curve
tower + number-field `CurveWQ` witnesses. -/
inductive Witness : Type
  | uni (w : UEWitness)
  | trigHalf (e' : UE) (inner : UEWitness)
  | trigTan (e' : UE) (inner : UEWitness)
  | trigEuler (b : UE) (u : UT) (inner : UEWitness)
  | curve (F : BPoly ℚ) (e : EE) (W : CurveTowerWit F e)

/-- Core constructive certificate selector on `UE`: rational functions, `exp`/`log` towers over
`ℚ(x)`, and `exp`/`log` towers (including height `0`) over a Kummer radical `ⁿ√p(x)`. -/
def witCoreCert (e : UE) : Option UCert :=
  if e.nodes.isEmpty then
    match ratOf e with
    | some _ => some .rat
    | none => none
  else match toEEt e with
    | some t =>
      if frontOK [0, -1] t && lineOK e t then some .line else none
    | none =>
      match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
      | [.root n a] =>
        match polyOf a, toEEr (.root n a) e with
        | some p, some t =>
          if kumOK n (trim p) && frontOKc (kumC n (trim p)) t && radTowerOK n a (trim p) e t then
            some (.radTower n a)
          else none
        | _, _ => none
      | _ => none

/-- Decidable core constructive witness class on `UE`. -/
def uClassWCore (e : UE) : Bool := (witCoreCert e).isSome

/-- Directed 1-certificate search pointing `uDecideS` at `c₀`. -/
def witSearch (c₀ : UCert) : (α : Type) → (UCert → Option α) → Option α :=
  fun _ f ↦ f c₀

/-- **Core constructive witness extractor on `UE`**:
* `none`: `e` is outside `uClassWCore`;
* `some none`: `e` is certified NOT elementary;
* `some (some W)`: `e` is elementary with certified constructive witness `W : UEWitness`. -/
def uWitnessCore (e : UE) : Option (Option UEWitness) :=
  if _hEmpty : e.nodes.isEmpty then
    match ratOf e with
    | some (A, D) => some (some (.rat A D (CPoly.integrateRational A D)))
    | none => none
  else
    match toEEt e with
    | some t =>
      if hF : frontOK [0, -1] t = true then
        if lineOK e t then
          some ((integrateTF [0, -1] t hF).map fun w ↦
            .line t w (baseRat (lineC [0, -1]) (adwBase w)))
        else none
      else none
    | none =>
      match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
      | [.root n a] =>
        match polyOf a, toEEr (.root n a) e with
        | some p, some t =>
          if hk : kumOK n (trim p) = true then
            if hF : frontOKc (kumC n (trim p)) t = true then
              if radTowerOK n a (trim p) e t then
                some ((kumDecideTotalW [] [] n (trim p) hk t hF).map
                  (.rad n a (trim p) t))
              else none
            else none
          else none
        | _, _ => none
      | _ => none

lemma kumDecideTotalW_nil_isSome (n : ℕ) (p : CPoly ℚ) (hk : kumOK n p = true) (t : EE)
    (hF : frontOKc (kumC n p) t = true) :
    (kumDecideTotalW [] [] n p hk t hF).isSome = (integrateKum n p hk t hF).isSome := by
  by_cases hE : t.nodesOf.isEmpty = true <;> simp [kumDecideTotalW, integrateKum, integrateTcW, hE]

/-- `uWitnessCore` is total on `uClassWCore`, and its Boolean projection equals `uRun c₀ e`. -/
theorem uWitnessCore_eq_uRun (e : UE) (c₀ : UCert) (hc : witCoreCert e = some c₀) :
    (uWitnessCore e).isSome = true ∧
      (uWitnessCore e).map Option.isSome = uRun c₀ e := by
  unfold witCoreCert at hc
  unfold uWitnessCore
  by_cases hEmpty : e.nodes.isEmpty = true
  · rw [if_pos hEmpty] at hc
    rw [dif_pos hEmpty]
    rcases hr : ratOf e with _ | ⟨A, D⟩
    · rw [hr] at hc; cases hc
    · rw [hr] at hc
      obtain rfl := Option.some.inj hc
      simp [uRun, runRat, hr]
  · rw [if_neg hEmpty] at hc
    rw [dif_neg hEmpty]
    rcases ht : toEEt e with _ | t
    · rw [ht] at hc
      dsimp only at hc ⊢
      rcases hflt : (e.nodes.eraseDups.filter fun s ↦ !s.isExpLog) with _ | ⟨hd, tl⟩
      · rw [hflt] at hc; cases hc
      · cases hd with
        | root n a =>
          cases tl with
          | nil =>
            rw [hflt] at hc
            dsimp only at hc ⊢
            rcases hp : polyOf a with _ | p
            · rw [hp] at hc; cases hc
            rw [hp] at hc
            dsimp only at hc
            rcases htr : toEEr (.root n a) e with _ | t
            · rw [htr] at hc; cases hc
            rw [htr] at hc
            dsimp only at hc
            split_ifs at hc with hcond
            obtain rfl := Option.some.inj hc
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨hk, hF⟩, hrok⟩ := hcond
            rw [dif_pos hk, dif_pos hF, if_pos hrok]
            refine ⟨rfl, ?_⟩
            simp only [Option.map_some, Option.isSome_map, kumDecideTotalW_nil_isSome]
            unfold uRun runRadTower
            rw [hp, Option.bind_some, htr, Option.bind_some, dif_pos hk, dif_pos hF, if_pos hrok]
          | cons _ _ => rw [hflt] at hc; cases hc
        | _ => rw [hflt] at hc; cases hc
    · rw [ht] at hc
      dsimp only at hc ⊢
      split_ifs at hc with hcond
      obtain rfl := Option.some.inj hc
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hF, hlok⟩ := hcond
      rw [dif_pos hF, if_pos hlok]
      refine ⟨rfl, ?_⟩
      simp only [Option.map_some, Option.isSome_map]
      unfold uRun runLine
      dsimp only
      rw [ht, Option.bind_some, dif_pos hF, if_pos hlok]

theorem uWitnessCore_total (e : UE) (h : uClassWCore e = true) :
    (uWitnessCore e).isSome = true := by
  obtain ⟨c₀, hc⟩ := Option.isSome_iff_exists.mp h
  exact (uWitnessCore_eq_uRun e c₀ hc).1

lemma uDecideS_witSearch_eq (e : UE) (c₀ : UCert) {b : Bool} (hr : uRun c₀ e = some b) :
    uDecideS (witSearch c₀) e = some b := by
  unfold uDecideS witSearch
  dsimp only
  split
  · rename_i sub hsub
    split at hsub
    · rename_i b' hb'
      obtain rfl := Option.some.inj hsub
      rw [hr] at hb'
      exact hb'.symm
    · cases hsub
  · rename_i hnone
    split at hnone
    · cases hnone
    · rename_i hn
      rw [hr] at hn; cases hn

/-- Boolean decider corresponding to `uWitnessCore`. -/
def uWitnessCoreDec (e : UE) : Option Bool := (uWitnessCore e).map Option.isSome

theorem uWitnessCoreDec_ok : UOK uWitnessCoreDec := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uWitnessCoreDec at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  have hcls : uClassWCore e = true := by
    unfold uClassWCore witCoreCert
    unfold uWitnessCore at ho
    by_cases hEmpty : e.nodes.isEmpty = true
    · rw [dif_pos hEmpty] at ho
      rw [if_pos hEmpty]
      rcases hr : ratOf e with _ | ⟨A, D⟩
      · rw [hr] at ho; cases ho
      · rfl
    · rw [dif_neg hEmpty] at ho
      rw [if_neg hEmpty]
      rcases ht : toEEt e with _ | t
      · rw [ht] at ho
        dsimp only at ho ⊢
        rcases hflt : (e.nodes.eraseDups.filter fun s ↦ !s.isExpLog) with _ | ⟨hd, tl⟩
        · rw [hflt] at ho; cases ho
        · cases hd with
          | root n a =>
            cases tl with
            | nil =>
              rw [hflt] at ho
              dsimp only at ho ⊢
              rcases hp : polyOf a with _ | p
              · rw [hp] at ho; cases ho
              rw [hp] at ho
              dsimp only at ho
              rcases htr : toEEr (.root n a) e with _ | t
              · rw [htr] at ho; cases ho
              rw [htr] at ho
              dsimp only at ho
              split_ifs at ho with hk hF hrok
              simp [hk, hF, hrok]
            | cons _ _ => rw [hflt] at ho; cases ho
          | _ => rw [hflt] at ho; cases ho
      · rw [ht] at ho
        dsimp only at ho ⊢
        split_ifs at ho with hF hlok
        simp [hF, hlok]
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hcls
  have hrun := (uWitnessCore_eq_uRun e c₀ hc₀).2
  rw [ho, Option.map_some] at hrun
  exact uRun_spec c₀ e o.isSome hrun.symm hC hconst x ρ hx hR hG

/-- **Certified semantic validity of a `UEWitness`** on `(Kc, E, x, ρ, e)`. -/
def UEWitness.Valid (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (x : E) (ρ : UE → E) : UEWitness → UE → Prop
  | .rat A D I, e =>
    ratOf e = some (A, D) ∧ isZero D = false ∧ rationalCheck A D I = true ∧
      UE.val x ρ e = P x A / P x D ∧ HasElementaryIntegral (UE.val x ρ e)
  | .line t w ratBase, e =>
    toEEt e = some t ∧ frontOK [0, -1] t = true ∧ lineOK e t = true ∧
      ratBase = baseRat (lineC [0, -1]) (adwBase w) ∧
      (∃ T : MTower (lineC [0, -1]) (ksOf (lineC [0, -1]) t) (constants E) E, ∃ q,
        T.ev t.nodesOf.length q = UE.val x ρ e ∧ T.ValidW t.nodesOf.length q w ∧
        (∀ I R, ratBase = some (I, R) →
          T.ev 0 (adwBase w) =
            (aeval T.S.x (toPoly I.gn) / aeval T.S.x (toPoly I.gd) +
              aeval T.S.x (toPoly I.Q))′ +
            aeval T.S.x (toPoly I.r) / aeval T.S.x (toPoly I.s) ∧
          Squarefree (toPoly I.s) ∧ (toPoly I.r).degree < (toPoly I.s).degree ∧
          aeval T.S.x (toPoly I.s) ≠ 0)) ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .rad n a p t kw, e =>
    kumOK n p = true ∧ toEEr (.root n a) e = some t ∧
      frontOKc (kumC n p) t = true ∧ radTowerOK n a p e t = true ∧
      (∃ T : MTower (kumC n p) (ksOf (kumC n p) t) Kc E,
        T.n = t.nodesOf.length ∧ (∀ z : E, z ∈ T.F t.nodesOf.length) ∧
        evE (kumC n p) T t.nodesOf t = UE.val x ρ e ∧ kw.Valid T) ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .subE0 e' _, e =>
    chkE0 e = true ∧ e' = expSubE e ∧ uClassWCore e' = true ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .subL0 g _, e =>
    divX e = some g ∧ chkL0 e g = true ∧ uClassWCore (sigL g) = true ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .subA0 g _, e =>
    divX2 e = some g ∧ chkA0 e g = true ∧ uClassWCore (sigA g) = true ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .subL e' _, e =>
    logSubOK e = true ∧ e' = logSubE e ∧ uClassWCore e' = true ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .subInv r n a e' _, e =>
    (∃ p ze, polyOf a = some p ∧ invRadE r n a p e = some ze ∧ ze.2 = e' ∧
      chkInv n a e ze = true) ∧ uClassWCore e' = true ∧
      HasElementaryIntegral (UE.val x ρ e)
  | .subR2 j₁ j₂ a e' _, e =>
    (∃ p, polyOf a = some p ∧ r2Sig j₁ j₂ a e = some e' ∧
      chkR2 j₁ j₂ (Nat.gcdA j₁ j₂) (Nat.gcdB j₁ j₂) a e p e' = true) ∧
      uClassWCore e' = true ∧ HasElementaryIntegral (UE.val x ρ e)

theorem UEWitness.Valid.hei {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    {x : E} {ρ : UE → E} {W : UEWitness} {e : UE} (h : W.Valid Kc E x ρ e) :
    HasElementaryIntegral (UE.val x ρ e) := by
  cases W with
  | rat => exact h.2.2.2.2
  | line => exact h.2.2.2.2.2
  | rad => exact h.2.2.2.2.2
  | subE0 => exact h.2.2.2
  | subL0 => exact h.2.2.2
  | subA0 => exact h.2.2.2
  | subL => exact h.2.2.2
  | subInv => exact h.2.2
  | subR2 => exact h.2.2

/-- **`uWitnessCore` soundness**: whenever `uWitnessCore e = some (some W)`, `W.Valid` holds in
every exact model of `e`. -/
theorem uWitnessCore_valid {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (W : UEWitness) (hW : uWitnessCore e = some (some W))
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    W.Valid Kc E x ρ e := by
  have hhei : HasElementaryIntegral (UE.val x ρ e) := by
    have hdec : uWitnessCoreDec e = some true := by simp [uWitnessCoreDec, hW]
    exact (uWitnessCoreDec_ok e true hdec Kc E hC hconst x ρ hx hR hG).mp rfl
  unfold uWitnessCore at hW
  by_cases hEmpty : e.nodes.isEmpty = true
  · rw [dif_pos hEmpty] at hW
    rcases hr : ratOf e with _ | ⟨A, D⟩
    · rw [hr] at hW; cases hW
    · rw [hr] at hW
      obtain rfl := Option.some.inj (Option.some.inj hW)
      have hD : isZero D = false := ratOf_den e (A, D) hr
      have hDpoly : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hD; cases hD
      have hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0 := fun q hq ↦ P_ne_zero hC x hx q hq
      exact ⟨hr, hD, rationalCheck_integrateRational A D hDpoly,
        ratOf_val x ρ hP e (A, D) hr, hhei⟩
  · rw [dif_neg hEmpty] at hW
    rcases ht : toEEt e with _ | t
    · rw [ht] at hW
      dsimp only at hW
      rcases hflt : (e.nodes.eraseDups.filter fun s ↦ !s.isExpLog) with _ | ⟨hd, tl⟩
      · rw [hflt] at hW; cases hW
      · cases hd with
        | root n a =>
          cases tl with
          | nil =>
            rw [hflt] at hW
            dsimp only at hW
            rcases hp : polyOf a with _ | p
            · rw [hp] at hW; cases hW
            rcases htr : toEEr (.root n a) e with _ | t
            · rw [hp, htr] at hW; cases hW
            rw [hp, htr] at hW
            dsimp only at hW
            split_ifs at hW with hk hF hrok
            obtain ⟨kw, hkw, rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj hW)
            obtain ⟨ts, hval, hexp, hlog, hgen⟩ := radTower_nat n a (trim p) e t htr hrok x ρ hR hG
            have hrok' := hrok
            simp only [radTowerOK, Bool.and_eq_true, decide_eq_true_eq] at hrok'
            obtain ⟨⟨⟨hno, -⟩, -⟩, hmem⟩ := hrok'
            have hy : ρ (.root n a) ^ n = aeval x ((toPoly (trim p)).map (algebraMap ℚ Kc)) := by
              rw [aeval_map_algebraMap, toPoly_trim]
              exact (hR.1 n a hmem).trans (polyOf_val x ρ a p hp)
            obtain ⟨T, hnT, hgenT, hvalT⟩ :=
              natTowerKum n (trim p) t x (ρ (.root n a)) ts hk hF hno hC hconst hx hy hexp hlog hgen
            obtain ⟨hkwV, -⟩ := kumDecideTotalW_valid [] [] n (trim p) hk t hF kw hkw T hnT hgenT
            exact ⟨hk, htr, hF, hrok,
              ⟨T, hnT, hgenT, hvalT.trans hval, hkwV⟩, hhei⟩
          | cons _ _ => rw [hflt] at hW; cases hW
        | _ => rw [hflt] at hW; cases hW
    · rw [ht] at hW
      dsimp only at hW
      split_ifs at hW with hF hlok
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj hW)
      obtain ⟨ts, hval, hexp, hlog, hgen⟩ := line_nat e t ht hlok hC x ρ hR hG
      have hno : nodesOK [0, -1] t = true := by
        simp only [lineOK, Bool.and_eq_true] at hlok
        exact hlok.1.1
      obtain ⟨_, T, q, hq, hvw⟩ := integrateTF_some_nat [0, -1] t x ts hx hF hno hexp hlog hgen w hw
      refine ⟨ht, hF, hlok, rfl, ⟨T, q, hq.trans hval, hvw, fun I R hbr ↦ ?_⟩, hhei⟩
      exact T.baseRat_spec rfl (adwBase w) I R hbr

/-! ### Constructive substitution classes & full `UE` constructive witness integrator -/

def clsE0W (e : UE) : Bool := chkE0 e && uClassWCore (expSubE e)

def clsL0W (e : UE) : Bool :=
  match divX e with
  | some g => chkL0 e g && uClassWCore (sigL g)
  | none => false

def clsA0W (e : UE) : Bool :=
  match divX2 e with
  | some g => chkA0 e g && uClassWCore (sigA g)
  | none => false

def clsLW (e : UE) : Bool := logSubOK e && uClassWCore (logSubE e)

def clsInvWAt (r : ℚ) (n : ℕ) (a e : UE) : Bool :=
  match polyOf a with
  | some p =>
    match invRadE r n a p e with
    | some ze => chkInv n a e ze && uClassWCore ze.2
    | none => false
  | none => false

def clsInvW (e : UE) : Bool := (invCands e).any fun c ↦ clsInvWAt c.1 c.2.1 c.2.2 e

def clsR2WAt (j₁ j₂ : ℕ) (a e : UE) : Bool :=
  match polyOf a with
  | some p =>
    match r2Sig j₁ j₂ a e with
    | some e' => chkR2 j₁ j₂ (Nat.gcdA j₁ j₂) (Nat.gcdB j₁ j₂) a e p e' && uClassWCore e'
    | none => false
  | none => false

def clsR2W (e : UE) : Bool := (r2Cands e).any fun c ↦ clsR2WAt c.1 c.2.1 c.2.2 e

/-- **Decidable constructive witness class on `UE`**: core constructive routes plus all six
variable and radical substitutions. -/
def uClassW (e : UE) : Bool :=
  uClassWCore e || clsE0W e || clsL0W e || clsA0W e || clsLW e || clsInvW e || clsR2W e

def runSubE0W (e : UE) : Option (Option UEWitness) :=
  if chkE0 e && uClassWCore (expSubE e) then
    (uWitnessCore (expSubE e)).map fun o ↦ o.map (.subE0 (expSubE e))
  else none

def runSubL0W (e : UE) : Option (Option UEWitness) :=
  (divX e).bind fun g ↦
    if chkL0 e g && uClassWCore (sigL g) then
      (uWitnessCore (sigL g)).map fun o ↦ o.map (.subL0 g)
    else none

def runSubA0W (e : UE) : Option (Option UEWitness) :=
  (divX2 e).bind fun g ↦
    if chkA0 e g && uClassWCore (sigA g) then
      (uWitnessCore (sigA g)).map fun o ↦ o.map (.subA0 g)
    else none

def runSubLW (e : UE) : Option (Option UEWitness) :=
  if logSubOK e && uClassWCore (logSubE e) then
    (uWitnessCore (logSubE e)).map fun o ↦ o.map (.subL (logSubE e))
  else none

def runSubInvWAt (r : ℚ) (n : ℕ) (a e : UE) : Option (Option UEWitness) :=
  (polyOf a).bind fun p ↦
    (invRadE r n a p e).bind fun ze ↦
      if chkInv n a e ze && uClassWCore ze.2 then
        (uWitnessCore ze.2).map fun o ↦ o.map (.subInv r n a ze.2)
      else none

def runSubInvW (e : UE) : Option (Option UEWitness) :=
  (invCands e).findSome? fun c ↦ runSubInvWAt c.1 c.2.1 c.2.2 e

def runSubR2WAt (j₁ j₂ : ℕ) (a e : UE) : Option (Option UEWitness) :=
  (polyOf a).bind fun p ↦
    (r2Sig j₁ j₂ a e).bind fun e' ↦
      if chkR2 j₁ j₂ (Nat.gcdA j₁ j₂) (Nat.gcdB j₁ j₂) a e p e' && uClassWCore e' then
        (uWitnessCore e').map fun o ↦ o.map (.subR2 j₁ j₂ a e')
      else none

def runSubR2W (e : UE) : Option (Option UEWitness) :=
  (r2Cands e).findSome? fun c ↦ runSubR2WAt c.1 c.2.1 c.2.2 e

/-- **Constructive witness runner on `UE`**. -/
def uRunW (e : UE) : Option (Option UEWitness) :=
  ((((((uWitnessCore e).orElse fun _ ↦ runSubE0W e).orElse fun _ ↦ runSubL0W e).orElse
    fun _ ↦ runSubA0W e).orElse fun _ ↦ runSubLW e).orElse
    fun _ ↦ runSubInvW e).orElse fun _ ↦ runSubR2W e

private lemma isSome_orElse_l {α : Type*} {a : Option α} {b : Unit → Option α}
    (h : a.isSome = true) : (a.orElse b).isSome = true := by
  cases a with
  | none => cases h
  | some _ => rfl

private lemma isSome_orElse_r {α : Type*} {a : Option α} {b : Unit → Option α}
    (h : (b ()).isSome = true) : (a.orElse b).isSome = true := by
  cases a with
  | none => exact h
  | some _ => rfl

private lemma orElse_some {α : Type*} {a : Option α} {b : Unit → Option α} {v : α}
    (h : a.orElse b = some v) : a = some v ∨ b () = some v := by
  cases a with
  | none => exact Or.inr h
  | some _ => exact Or.inl h

private lemma findSome_isSome_any {α β : Type*} {l : List β} {f : β → Option α} {k : β → Bool}
    (hk : ∀ c, k c = true → (f c).isSome = true) (h : l.any k = true) :
    (l.findSome? f).isSome = true := by
  induction l with
  | nil => cases h
  | cons c rest ih =>
    rw [List.findSome?_cons]
    cases hf : f c with
    | some _ => rfl
    | none =>
      simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · have hsome := hk c h; rw [hf] at hsome; cases hsome
      · exact ih h

theorem uRunW_total (e : UE) (h : uClassW e = true) : (uRunW e).isSome = true := by
  simp only [uClassW, Bool.or_eq_true] at h
  unfold uRunW
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact isSome_orElse_l (isSome_orElse_l (isSome_orElse_l (isSome_orElse_l
      (isSome_orElse_l (isSome_orElse_l (uWitnessCore_total e h))))))
  · refine isSome_orElse_l (isSome_orElse_l (isSome_orElse_l (isSome_orElse_l
      (isSome_orElse_l (isSome_orElse_r ?_)))))
    unfold clsE0W at h; unfold runSubE0W
    rw [if_pos h, Option.isSome_map]
    exact uWitnessCore_total _ (Bool.and_eq_true _ _ |>.mp h).2
  · refine isSome_orElse_l (isSome_orElse_l (isSome_orElse_l (isSome_orElse_l (isSome_orElse_r ?_))))
    unfold clsL0W at h; unfold runSubL0W
    rcases hd : divX e with _ | g
    · rw [hd] at h; cases h
    · rw [hd] at h; rw [Option.bind_some, if_pos h, Option.isSome_map]
      exact uWitnessCore_total _ (Bool.and_eq_true _ _ |>.mp h).2
  · refine isSome_orElse_l (isSome_orElse_l (isSome_orElse_l (isSome_orElse_r ?_)))
    unfold clsA0W at h; unfold runSubA0W
    rcases hd : divX2 e with _ | g
    · rw [hd] at h; cases h
    · rw [hd] at h; rw [Option.bind_some, if_pos h, Option.isSome_map]
      exact uWitnessCore_total _ (Bool.and_eq_true _ _ |>.mp h).2
  · refine isSome_orElse_l (isSome_orElse_l (isSome_orElse_r ?_))
    unfold clsLW at h; unfold runSubLW
    rw [if_pos h, Option.isSome_map]
    exact uWitnessCore_total _ (Bool.and_eq_true _ _ |>.mp h).2
  · refine isSome_orElse_l (isSome_orElse_r (findSome_isSome_any (fun c hc ↦ ?_) h))
    unfold clsInvWAt at hc; unfold runSubInvWAt
    rcases hp : polyOf c.2.2 with _ | p
    · rw [hp] at hc; cases hc
    rw [hp] at hc; dsimp only [Option.bind_some] at hc ⊢
    rcases hz : invRadE c.1 c.2.1 c.2.2 p e with _ | ze
    · rw [hz] at hc; cases hc
    rw [hz] at hc
    dsimp only [Option.bind_some] at hc ⊢
    rw [if_pos hc, Option.isSome_map]
    exact uWitnessCore_total _ (Bool.and_eq_true _ _ |>.mp hc).2
  · refine isSome_orElse_r (findSome_isSome_any (fun c hc ↦ ?_) h)
    unfold clsR2WAt at hc; unfold runSubR2WAt
    rcases hp : polyOf c.2.2 with _ | p
    · rw [hp] at hc; cases hc
    rw [hp] at hc; dsimp only [Option.bind_some] at hc ⊢
    rcases hz : r2Sig c.1 c.2.1 c.2.2 e with _ | e'
    · rw [hz] at hc; cases hc
    rw [hz] at hc
    dsimp only [Option.bind_some] at hc ⊢
    rw [if_pos hc, Option.isSome_map]
    exact uWitnessCore_total _ (Bool.and_eq_true _ _ |>.mp hc).2

private lemma sub_core_iff {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    {x : E} {ρ : UE → E} {e : UE}
    (e' : UE) (o : Option UEWitness) (hcore : uWitnessCore e' = some o) (hcls : uClassWCore e' = true)
    {ans : Bool} (hans : o.isSome = ans)
    (F : ((α : Type) → (UCert → Option α) → Option α) → Option Bool)
    (hF : ∀ c₀, uDecideS (witSearch c₀) e' = some ans → F (witSearch c₀) = some ans)
    (hFspec : ∀ search, F search = some ans → (ans = true ↔ HasElementaryIntegral (UE.val x ρ e))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hcls
  have hrun := (uWitnessCore_eq_uRun e' c₀ hc₀).2
  rw [hcore, Option.map_some, hans] at hrun
  exact hFspec (witSearch c₀) (hF c₀ (uDecideS_witSearch_eq e' c₀ hrun.symm))

theorem uRunW_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (o : Option UEWitness) (ho : uRunW e = some o)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    (∀ W, o = some W → W.Valid Kc E x ρ e) ∧
    (o = none → ¬HasElementaryIntegral (UE.val x ρ e)) := by
  have finishSub : (o.isSome = true ↔ HasElementaryIntegral (UE.val x ρ e)) →
      (∀ W, o = some W → W.Valid Kc E x ρ e) →
      (∀ W, o = some W → W.Valid Kc E x ρ e) ∧
        (o = none → ¬HasElementaryIntegral (UE.val x ρ e)) := by
    intro hiff hv
    refine ⟨hv, fun hnone hE ↦ ?_⟩
    have := hiff.mpr hE
    rw [hnone] at this; cases this
  unfold uRunW at ho
  rcases orElse_some ho with ho | ho
  · rcases orElse_some ho with ho | ho
    · rcases orElse_some ho with ho | ho
      · rcases orElse_some ho with ho | ho
        · rcases orElse_some ho with ho | ho
          · rcases orElse_some ho with ho | ho
            · have hdec : uWitnessCoreDec e = some o.isSome := by simp [uWitnessCoreDec, ho]
              have hiff := uWitnessCoreDec_ok e o.isSome hdec Kc E hC hconst x ρ hx hR hG
              refine finishSub hiff (fun W hW ↦ ?_)
              rw [hW] at ho
              exact uWitnessCore_valid e W ho hC hconst x ρ hx hR hG
            · unfold runSubE0W at ho
              split_ifs at ho with hok
              obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
              simp only [Bool.and_eq_true] at hok
              have hiff : (o'.map (UEWitness.subE0 (expSubE e))).isSome = true ↔
                  HasElementaryIntegral (UE.val x ρ e) := by
                rw [Option.isSome_map]
                exact sub_core_iff (x := x) (ρ := ρ) (e := e) (expSubE e) o' ho' hok.2 rfl
                  (fun s ↦ uDecideE0 s e)
                  (fun c₀ hs ↦ by
                    have h1 := hok.1; unfold chkE0 at h1
                    unfold uDecideE0; rw [if_pos h1]; exact hs)
                  (fun s hs ↦ uDecideE0_spec s e _ hs hC hconst x ρ hx hR hG)
              refine finishSub hiff (fun W hW ↦ ?_)
              obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hW
              exact ⟨hok.1, rfl, hok.2, hiff.mp (by rw [hW]; rfl)⟩
          · unfold runSubL0W at ho
            obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
            split_ifs at ho with hok
            obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
            simp only [Bool.and_eq_true] at hok
            have hiff : (o'.map (UEWitness.subL0 g)).isSome = true ↔
                HasElementaryIntegral (UE.val x ρ e) := by
              rw [Option.isSome_map]
              exact sub_core_iff (x := x) (ρ := ρ) (e := e) (sigL g) o' ho' hok.2 rfl
                (fun s ↦ uDecideL0 s e)
                (fun c₀ hs ↦ by
                  have h1 := hok.1; unfold chkL0 at h1
                  unfold uDecideL0; rw [hg, Option.bind_some, if_pos h1]; exact hs)
                (fun s hs ↦ uDecideL0_spec s e _ hs hC hconst x ρ hx hR hG)
            refine finishSub hiff (fun W hW ↦ ?_)
            obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hW
            exact ⟨hg, hok.1, hok.2, hiff.mp (by rw [hW]; rfl)⟩
        · unfold runSubA0W at ho
          obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
          split_ifs at ho with hok
          obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
          simp only [Bool.and_eq_true] at hok
          have hiff : (o'.map (UEWitness.subA0 g)).isSome = true ↔
              HasElementaryIntegral (UE.val x ρ e) := by
            rw [Option.isSome_map]
            exact sub_core_iff (x := x) (ρ := ρ) (e := e) (sigA g) o' ho' hok.2 rfl
              (fun s ↦ uDecideA0 s e)
              (fun c₀ hs ↦ by
                have h1 := hok.1; unfold chkA0 at h1
                unfold uDecideA0; rw [hg, Option.bind_some, if_pos h1]; exact hs)
              (fun s hs ↦ uDecideA0_spec s e _ hs hC hconst x ρ hx hR hG)
          refine finishSub hiff (fun W hW ↦ ?_)
          obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hW
          exact ⟨hg, hok.1, hok.2, hiff.mp (by rw [hW]; rfl)⟩
      · unfold runSubLW at ho
        split_ifs at ho with hok
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
        simp only [Bool.and_eq_true] at hok
        have hiff : (o'.map (UEWitness.subL (logSubE e))).isSome = true ↔
            HasElementaryIntegral (UE.val x ρ e) := by
          rw [Option.isSome_map]
          exact sub_core_iff (x := x) (ρ := ρ) (e := e) (logSubE e) o' ho' hok.2 rfl
            (fun s ↦ uDecideL s e)
            (fun c₀ hs ↦ by unfold uDecideL; rw [if_pos hok.1]; exact hs)
            (fun s hs ↦ uDecideL_spec s e _ hs hC hconst x ρ hx hR hG)
        refine finishSub hiff (fun W hW ↦ ?_)
        obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hW
        exact ⟨hok.1, rfl, hok.2, hiff.mp (by rw [hW]; rfl)⟩
    · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some ho
      unfold runSubInvWAt at hc
      obtain ⟨p, hp, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨ze, hze, hc⟩ := Option.bind_eq_some_iff.mp hc
      split_ifs at hc with hok
      obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [Bool.and_eq_true] at hok
      have hiff : (o'.map (UEWitness.subInv c.1 c.2.1 c.2.2 ze.2)).isSome = true ↔
          HasElementaryIntegral (UE.val x ρ e) := by
        rw [Option.isSome_map]
        exact sub_core_iff (x := x) (ρ := ρ) (e := e) ze.2 o' ho' hok.2 rfl
          (fun s ↦ uDecideInv s c.1 c.2.1 c.2.2 e)
          (fun c₀ hs ↦ by
            have h1 := hok.1; unfold chkInv at h1
            unfold uDecideInv
            rw [hp, Option.bind_some, hze, Option.bind_some, if_pos h1]
            exact hs)
          (fun s hs ↦ uDecideInv_spec s c.1 c.2.1 c.2.2 e _ hs hC hconst x ρ hx hR hG)
      refine finishSub hiff (fun W hW ↦ ?_)
      obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hW
      exact ⟨⟨p, ze, hp, hze, rfl, hok.1⟩, hok.2, hiff.mp (by rw [hW]; rfl)⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some ho
    unfold runSubR2WAt at hc
    obtain ⟨p, hp, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨e', he', hc⟩ := Option.bind_eq_some_iff.mp hc
    split_ifs at hc with hok
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hc
    simp only [Bool.and_eq_true] at hok
    have hiff : (o'.map (UEWitness.subR2 c.1 c.2.1 c.2.2 e')).isSome = true ↔
        HasElementaryIntegral (UE.val x ρ e) := by
      rw [Option.isSome_map]
      exact sub_core_iff (x := x) (ρ := ρ) (e := e) e' o' ho' hok.2 rfl
        (fun s ↦ uDecideR2 s c.1 c.2.1 (Nat.gcdA c.1 c.2.1) (Nat.gcdB c.1 c.2.1) c.2.2 e)
        (fun c₀ hs ↦ by
          have h1 := hok.1; unfold chkR2 at h1
          unfold uDecideR2
          rw [hp, Option.bind_some, he', Option.bind_some, if_pos h1]
          exact hs)
        (fun s hs ↦ uDecideR2_spec s c.1 c.2.1 _ _ c.2.2 e _ hs hC hconst x ρ hx hR hG)
    refine finishSub hiff (fun W hW ↦ ?_)
    obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hW
    exact ⟨⟨p, hp, he', hok.1⟩, hok.2, hiff.mp (by rw [hW]; rfl)⟩

/-- Boolean decider corresponding to `uRunW`, proved `UOK`. -/
def uRunWDec (e : UE) : Option Bool := (uRunW e).map Option.isSome

theorem uRunWDec_ok : UOK uRunWDec := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold uRunWDec at h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hval, hnone⟩ := uRunW_spec e o ho hC hconst x ρ hx hR hG
  cases o with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hnone rfl
  | some W =>
    simp only [Option.isSome_some, true_iff]
    exact (hval W rfl).hei

/-! ### Trigonometric & Curve-Tower Constructive Witness Runners and `MasterProblem` Assembly -/

def clsHalfW (e : TE) : Bool :=
  match TE.sig e with
  | some e' => halfOK e e' && uClassW (.mul dxdu e')
  | none => false

def clsTanW (e : TE) : Bool :=
  match tanSig e with
  | some e' => tanOK e e' && uClassW (tanE e')
  | none => false

def clsTrigBW (b : UE) (u : UT) : Bool :=
  trigChk b u && uClassW (u.read b)

def clsTrigTEW (e : TE) : Bool :=
  clsHalfW e || clsTanW e || liftTrigCls (clsTrigBW .x) e

def runTrigBW (b : UE) (u : UT) : Option (Option Witness) :=
  if trigChk b u then
    (uRunW (u.read b)).map fun o ↦ o.map (.trigEuler b u)
  else none

theorem runTrigBW_total (b : UE) (u : UT) (h : clsTrigBW b u = true) :
    (runTrigBW b u).isSome = true := by
  simp only [clsTrigBW, Bool.and_eq_true] at h
  unfold runTrigBW
  rw [if_pos h.1, Option.isSome_map]
  exact uRunW_total _ h.2

def runTrigTEW (e : TE) : Option (Option Witness) :=
  let rHalf : Option (Option Witness) :=
    (TE.sig e).bind fun e' ↦
      if halfOK e e' then (uRunW (.mul dxdu e')).map fun o ↦ o.map (.trigHalf (.mul dxdu e'))
      else none
  let rTan : Unit → Option (Option Witness) := fun _ ↦
    (tanSig e).bind fun e' ↦
      if tanOK e e' then (uRunW (tanE e')).map fun o ↦ o.map (.trigTan (tanE e'))
      else none
  let rEuler : Unit → Option (Option Witness) := fun _ ↦
    match e.toUT with
    | some u => runTrigBW .x u
    | none => none
  (rHalf.orElse rTan).orElse rEuler

theorem runTrigTEW_total (e : TE) (h : clsTrigTEW e = true) :
    (runTrigTEW e).isSome = true := by
  simp only [clsTrigTEW, Bool.or_eq_true] at h
  unfold runTrigTEW
  dsimp only
  rcases h with (h | h) | h
  · refine isSome_orElse_l (isSome_orElse_l ?_)
    unfold clsHalfW at h
    rcases hd : TE.sig e with _ | e'
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Bool.and_eq_true] at h
      rw [Option.bind_some, if_pos h.1, Option.isSome_map]
      exact uRunW_total _ h.2
  · refine isSome_orElse_l (isSome_orElse_r ?_)
    unfold clsTanW at h
    rcases hd : tanSig e with _ | e'
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Bool.and_eq_true] at h
      rw [Option.bind_some, if_pos h.1, Option.isSome_map]
      exact uRunW_total _ h.2
  · refine isSome_orElse_r ?_
    unfold liftTrigCls at h
    rcases hd : e.toUT with _ | u
    · rw [hd] at h; cases h
    · rw [hd] at h
      exact runTrigBW_total .x u h

def runCurveWAt (F : BPoly ℚ) (byWt : Bool) (c : ℚ) (e : EE) : Option (Option Witness) :=
  if hchk : curveChk F byWt c = true then
    if hF : frontOKc F e = true then
      if nodesOKc F e = true then
        let hmon := (curveChk_spec.{0} F byWt c hchk).1
        let hdeg := (curveChk_spec.{0} F byWt c hchk).2.1
        let hb := hasBase_of_geomIrr F hmon (curveChk_spec.{0} F byWt c hchk).2.2
        some ((integrateTcW F hmon hdeg hb e hF).map (.curve F e))
      else none
    else none
  else none

def runCurveW (F : BPoly ℚ) (e : EE) : Option (Option Witness) :=
  (curveCertC F).bind fun bc ↦ runCurveWAt F bc.1 bc.2 e

theorem runCurveW_total (F : BPoly ℚ) (e : EE) (h : clsCurveTower F e = true) :
    (runCurveW F e).isSome = true := by
  simp only [clsCurveTower, Bool.and_eq_true] at h
  obtain ⟨⟨hcert, hF⟩, hno⟩ := h
  obtain ⟨⟨byWt, c⟩, hbc⟩ := Option.isSome_iff_exists.mp hcert
  have hchk := curveCertC_chk hbc
  unfold runCurveW
  rw [hbc, Option.bind_some]
  unfold runCurveWAt
  rw [dif_pos hchk, dif_pos hF, if_pos hno]
  rfl

/-- **Decidable total constructive witness class on `MasterProblem`**. -/
def clsW : MasterProblem → Bool
  | .uni e => uClassW e
  | .trig e => clsTrigTEW e
  | .trigB b u => clsTrigBW b u
  | .trigN _ _ => false
  | .curve F e => clsCurveTower F e

def runMasterW : MasterProblem → Option (Option Witness)
  | .uni e => (uRunW e).map fun o ↦ o.map .uni
  | .trig e => runTrigTEW e
  | .trigB b u => runTrigBW b u
  | .trigN _ _ => none
  | .curve F e => runCurveW F e

theorem runMasterW_total (p : MasterProblem) (h : clsW p = true) :
    (runMasterW p).isSome = true := by
  cases p with
  | uni e =>
    simp only [runMasterW, Option.isSome_map]
    exact uRunW_total e h
  | trig e => exact runTrigTEW_total e h
  | trigB b u => exact runTrigBW_total b u h
  | trigN _ _ => cases h
  | curve F e => exact runCurveW_total F e h

/-- **Total constructive decision with antiderivative witness extraction (`decideClassW`)**:
returns `some W` (elementary, with certified witness `W : Witness`) or `none` (certified not
elementary) for every `p : MasterProblem` in `clsW`. -/
def decideClassW (p : MasterProblem) (h : clsW p = true) : Option Witness :=
  (runMasterW p).get (runMasterW_total p h)

/-- **Certified semantic validity of a `Witness` on `MasterProblem`**. -/
def Witness.Valid (Kc E : Type) [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] :
    Witness → MasterProblem → E → Prop
  | .uni w, .uni e, v =>
    (∃ x ρ, x′ = 1 ∧ Realizes x ρ e ∧ Gen Kc x ρ e ∧ v = UE.val x ρ e ∧ w.Valid Kc E x ρ e) ∧
      HasElementaryIntegral v
  | .trigHalf e' _, .trig e, v =>
    (∃ e0, TE.sig e = some e0 ∧ halfOK e e0 = true ∧ e' = .mul dxdu e0) ∧
      HasElementaryIntegral v
  | .trigTan e' _, .trig e, v =>
    (∃ e0, tanSig e = some e0 ∧ tanOK e e0 = true ∧ e' = tanE e0) ∧
      HasElementaryIntegral v
  | .trigEuler b u _, .trig e, v =>
    b = .x ∧ e.toUT = some u ∧ trigChk .x u = true ∧ HasElementaryIntegral v
  | .trigEuler b u _, .trigB b' u', v =>
    b = b' ∧ u = u' ∧ trigChk b u = true ∧ HasElementaryIntegral v
  | .curve F e W, .curve F' e', v =>
    F = F' ∧ e = e' ∧ (toB F).Monic ∧ (toB F).natDegree = cvN F ∧
      (curveCertC F).isSome = true ∧ frontOKc F e = true ∧ nodesOKc F e = true ∧
      (∃ T : MTower F (ksOf F e) Kc E,
        T.n = e.nodesOf.length ∧ (∀ z : E, z ∈ T.F e.nodesOf.length) ∧
        evE F T e.nodesOf e = v ∧ W.Valid T) ∧
      HasElementaryIntegral v
  | _, _, _ => False

theorem Witness.Valid.hei {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    {W : Witness} {p : MasterProblem} {v : E} (h : W.Valid Kc E p v) :
    HasElementaryIntegral v := by
  unfold Witness.Valid at h
  cases W <;> cases p <;> try exact False.elim h
  case uni.uni => exact h.2
  case trigHalf.trig => exact h.2
  case trigTan.trig => exact h.2
  case trigEuler.trig => exact h.2.2.2
  case trigEuler.trigB => exact h.2.2.2
  case curve.curve => exact h.2.2.2.2.2.2.2.2

private lemma runTrigBW_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (u : UT) (o : Option Witness) (ho : runTrigBW b u = some o)
    (hC : ∀ c : Kc, c′ = 0) (v : E) (hv : (Problem0.trigB b u).Model Kc E v) :
    (∀ W, o = some W → ∃ w', W = .trigEuler b u w' ∧ trigChk b u = true ∧
      HasElementaryIntegral v) ∧
    (o = none → ¬HasElementaryIntegral v) := by
  unfold runTrigBW at ho
  split_ifs at ho with hts
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨x, S, C, ρ, hx, hR, hS, hCd, hSC, hG, rfl⟩ := hv
  have htrig : runTrigG uRunWDec b u = some o'.isSome := by
    unfold runTrigG uRunWDec
    have hts' : (decide (UT.kap ∉ (u.shadow b).nodes) &&
        decide (UT.tau b ∉ (u.shadow b).nodes) &&
        decide (UT.tau b ∈ (u.read b).nodes)) = true := hts
    rw [if_pos hts', ho', Option.map_some]
  have hiff := runTrigG_spec uRunWDec uRunWDec_ok b u o'.isSome htrig hC x ρ S C hx hR hS hCd hSC hG
  refine ⟨fun W hW ↦ ?_, fun hnone hE ↦ ?_⟩
  · obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hW
    exact ⟨w', rfl, hts, hiff.mp (by rw [hw']; rfl)⟩
  · rw [Option.map_eq_none_iff] at hnone
    have := hiff.mpr hE
    rw [hnone] at this; cases this

/-- **`witness_valid`**: when `decideClassW p h = some W`, `W` is a valid constructive witness for
`p` and `v` has an elementary integral in every model `p.Model Kc E v`. -/
theorem witness_valid {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : clsW p = true) (W : Witness) (hW : decideClassW p h = some W)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    W.Valid Kc E p v ∧ HasElementaryIntegral v := by
  have hrun : runMasterW p = some (some W) := by
    rw [← hW]; exact (Option.some_get _).symm
  suffices hV : W.Valid Kc E p v from ⟨hV, hV.hei⟩
  cases p with
  | uni e =>
    simp only [runMasterW, Option.map_eq_some_iff] at hrun
    obtain ⟨o, ho, w, rfl, rfl⟩ := hrun
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    have hwv := (uRunW_spec e (some w) ho hC hconst x ρ hx hR hG).1 w rfl
    exact ⟨⟨x, ρ, hx, hR, hG, rfl, hwv⟩, hwv.hei⟩
  | trigB b u =>
    simp only [runMasterW] at hrun
    obtain ⟨w', rfl, hts, hhei⟩ := (runTrigBW_spec b u (some W) hrun hC v hv).1 W rfl
    exact ⟨rfl, rfl, hts, hhei⟩
  | trig e =>
    simp only [runMasterW, runTrigTEW] at hrun
    rcases orElse_some hrun with hrun | hrun
    · rcases orElse_some hrun with hrun | hrun
      · obtain ⟨e0, he0, hrun⟩ := Option.bind_eq_some_iff.mp hrun
        split_ifs at hrun with hok
        obtain ⟨o', ho', hw⟩ := Option.map_eq_some_iff.mp hrun
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
        obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
        have hh : hDecideG uRunWDec e = some true := by
          unfold hDecideG uRunWDec
          rw [he0, Option.bind_some, if_pos hok, ho', hw']; rfl
        have hhei := (hDecideG_spec uRunWDec
          (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
            uRunWDec_ok e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
          e true hh hC hconst x S C ρ hx hS hCd hSC hR hG).mp rfl
        exact ⟨⟨e0, he0, hok, rfl⟩, hhei⟩
      · obtain ⟨e0, he0, hrun⟩ := Option.bind_eq_some_iff.mp hrun
        split_ifs at hrun with hok
        obtain ⟨o', ho', hw⟩ := Option.map_eq_some_iff.mp hrun
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
        obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
        have ht : tDecTanG uRunWDec e = some true := by
          unfold tDecTanG uRunWDec
          rw [he0, Option.bind_some, if_pos hok, ho', hw']; rfl
        have hhei := (tDecTanG_spec uRunWDec
          (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
            uRunWDec_ok e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
          e true ht hC hconst x S C ρ hx hS hCd hSC hR hG).mp rfl
        exact ⟨⟨e0, he0, hok, rfl⟩, hhei⟩
    · rcases hut : e.toUT with _ | u
      · rw [hut] at hrun; cases hrun
      · rw [hut] at hrun
        have hvB : (Problem0.trigB .x u).Model Kc E v :=
          (model_trig_iff_trigB hut v).mp hv
        obtain ⟨w', rfl, hts, hhei⟩ := (runTrigBW_spec .x u (some W) hrun hC v hvB).1 W rfl
        exact ⟨rfl, hut, hts, hhei⟩
  | trigN _ _ => cases h
  | curve F e =>
    simp only [runMasterW, runCurveW] at hrun
    obtain ⟨⟨byWt, c⟩, hbc, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    unfold runCurveWAt at hrun
    split_ifs at hrun with hchk hF hno
    have hmon := (curveChk_spec.{0} F byWt c hchk).1
    have hdeg := (curveChk_spec.{0} F byWt c hchk).2.1
    have hirr := (curveChk_spec.{0} F byWt c hchk).2.2
    have hb := hasBase_of_geomIrr F hmon hirr
    obtain ⟨cw, hcw, hwEq⟩ := Option.map_eq_some_iff.mp (Option.some.inj hrun)
    rw [← hwEq]
    obtain ⟨x, y, ts, hx, hy, hexp, hlog, hgen, rfl⟩ := hv
    obtain ⟨T, hnT, hgenT, hvalT⟩ :=
      natTowerGeom F hmon hdeg hirr e x y ts hF hno hC hconst hx hy hexp hlog hgen
    obtain ⟨hcwV, hheiT⟩ := integrateTcW_valid hmon hdeg hb e hF cw hcw T hnT hgenT
    rw [hvalT] at hheiT
    have hcert : (curveCertC F).isSome = true := by rw [hbc]; rfl
    exact ⟨rfl, rfl, hmon, hdeg, hcert, hF, hno, ⟨T, hnT, hgenT, hvalT, hcwV⟩, hheiT⟩

/-- **`decideClassW_none`**: when `decideClassW p h = none`, `v` has NO elementary integral in any
model `p.Model Kc E v`. -/
theorem decideClassW_none {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : clsW p = true) (hW : decideClassW p h = none)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    ¬HasElementaryIntegral v := by
  have hrun : runMasterW p = some none := by
    rw [← hW]; exact (Option.some_get _).symm
  cases p with
  | uni e =>
    simp only [runMasterW, Option.map_eq_some_iff, Option.map_eq_none_iff] at hrun
    obtain ⟨o, ho, rfl⟩ := hrun
    obtain ⟨x, ρ, hx, hR, hG, rfl⟩ := hv
    exact (uRunW_spec e none ho hC hconst x ρ hx hR hG).2 rfl
  | trigB b u =>
    simp only [runMasterW] at hrun
    exact (runTrigBW_spec b u none hrun hC v hv).2 rfl
  | trig e =>
    simp only [runMasterW, runTrigTEW] at hrun
    rcases orElse_some hrun with hrun | hrun
    · rcases orElse_some hrun with hrun | hrun
      · obtain ⟨e0, he0, hrun⟩ := Option.bind_eq_some_iff.mp hrun
        split_ifs at hrun with hok
        obtain ⟨o', ho', hnone⟩ := Option.map_eq_some_iff.mp hrun
        rw [Option.map_eq_none_iff] at hnone
        subst hnone
        obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
        have hh : hDecideG uRunWDec e = some false := by
          unfold hDecideG uRunWDec
          rw [he0, Option.bind_some, if_pos hok, ho']; rfl
        have hiff := hDecideG_spec uRunWDec
          (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
            uRunWDec_ok e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
          e false hh hC hconst x S C ρ hx hS hCd hSC hR hG
        exact fun hE ↦ Bool.false_ne_true (hiff.mpr hE)
      · obtain ⟨e0, he0, hrun⟩ := Option.bind_eq_some_iff.mp hrun
        split_ifs at hrun with hok
        obtain ⟨o', ho', hnone⟩ := Option.map_eq_some_iff.mp hrun
        rw [Option.map_eq_none_iff] at hnone
        subst hnone
        obtain ⟨x, S, C, ρ, hx, hS, hCd, hSC, hR, hG, rfl⟩ := hv
        have ht : tDecTanG uRunWDec e = some false := by
          unfold tDecTanG uRunWDec
          rw [he0, Option.bind_some, if_pos hok, ho']; rfl
        have hiff := tDecTanG_spec uRunWDec
          (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
            uRunWDec_ok e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
          e false ht hC hconst x S C ρ hx hS hCd hSC hR hG
        exact fun hE ↦ Bool.false_ne_true (hiff.mpr hE)
    · rcases hut : e.toUT with _ | u
      · rw [hut] at hrun; cases hrun
      · rw [hut] at hrun
        have hvB : (Problem0.trigB .x u).Model Kc E v :=
          (model_trig_iff_trigB hut v).mp hv
        exact (runTrigBW_spec .x u none hrun hC v hvB).2 rfl
  | trigN _ _ => cases h
  | curve F e =>
    simp only [runMasterW, runCurveW] at hrun
    obtain ⟨⟨byWt, c⟩, -, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    unfold runCurveWAt at hrun
    split_ifs at hrun with hchk hF hno
    have hmon := (curveChk_spec.{0} F byWt c hchk).1
    have hdeg := (curveChk_spec.{0} F byWt c hchk).2.1
    have hirr := (curveChk_spec.{0} F byWt c hchk).2.2
    have hb := hasBase_of_geomIrr F hmon hirr
    have hnone : integrateTcW F hmon hdeg hb e hF = none :=
      Option.map_eq_none_iff.mp (Option.some.inj hrun)
    obtain ⟨x, y, ts, hx, hy, hexp, hlog, hgen, rfl⟩ := hv
    obtain ⟨T, hnT, hgenT, hvalT⟩ :=
      natTowerGeom F hmon hdeg hirr e x y ts hF hno hC hconst hx hy hexp hlog hgen
    rw [← hvalT]
    exact integrateTcW_none hmon hdeg hb e hF hnone T hnT hgenT

/-- **Bidirectional constructive decision theorem**: `(decideClassW p h).isSome = true` iff `v` has
an elementary integral, with `some W` yielding the verified witness (`witness_valid`). -/
theorem decideClassW_isSome_iff {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : clsW p = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) :
    (decideClassW p h).isSome = true ↔ HasElementaryIntegral v := by
  cases hW : decideClassW p h with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact decideClassW_none p h hW hC hconst v hv
  | some W =>
    simp only [Option.isSome_some, true_iff]
    exact (witness_valid p h W hW hC hconst v hv).2

/-! ### Function-Semantics (`ModelF` / `normDep`) Extension of Constructive Witness Extraction -/

/-- Constructive witness class in function semantics `ModelF` (including dependent exponential &
radical normalization `normDep`). -/
def clsWF : MasterProblem → Bool
  | .uni e => uClassW e || (depOK e && uClassW (normDep e))
  | p => clsW p

def runMasterWF : MasterProblem → Option (Option Witness)
  | .uni e =>
    ((uRunW e).map fun o ↦ o.map .uni).orElse fun _ ↦
      if depOK e then
        (uRunW (normDep e)).map fun o ↦ o.map .uni
      else none
  | p => runMasterW p

theorem runMasterWF_total (p : MasterProblem) (h : clsWF p = true) :
    (runMasterWF p).isSome = true := by
  cases p with
  | uni e =>
    simp only [clsWF, Bool.or_eq_true, Bool.and_eq_true] at h
    unfold runMasterWF
    rcases h with h | ⟨hdok, hcls⟩
    · refine isSome_orElse_l ?_
      rw [Option.isSome_map]
      exact uRunW_total e h
    · refine isSome_orElse_r ?_
      rw [if_pos hdok, Option.isSome_map]
      exact uRunW_total _ hcls
  | trig e => exact runTrigTEW_total e h
  | trigB b u => exact runTrigBW_total b u h
  | trigN _ _ => cases h
  | curve F e => exact runCurveW_total F e h

/-- Total constructive witness decision in function semantics `ModelF` (covering `normDep`). -/
def decideClassWF (p : MasterProblem) (h : clsWF p = true) : Option Witness :=
  (runMasterWF p).get (runMasterWF_total p h)

theorem decideClassWF_isSome_iff {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E]
    [Differential Kc] [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (p : MasterProblem) (h : clsWF p = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.ModelF Kc E v) :
    (decideClassWF p h).isSome = true ↔ HasElementaryIntegral v := by
  have hrun : runMasterWF p = some (decideClassWF p h) := (Option.some_get _).symm
  cases p with
  | uni e =>
    obtain ⟨x, ρ, hx, hRF, hG, rfl⟩ := hv
    simp only [runMasterWF] at hrun
    rcases orElse_some hrun with h1 | h2
    · obtain ⟨o, ho, heq⟩ := Option.map_eq_some_iff.mp h1
      rw [← heq, Option.isSome_map]
      have hdec : uRunWDec e = some o.isSome := by simp [uRunWDec, ho]
      exact uRunWDec_ok e o.isSome hdec Kc E hC hconst x ρ hx hRF.1 hG
    · split_ifs at h2 with hdok
      obtain ⟨o, ho, heq⟩ := Option.map_eq_some_iff.mp h2
      rw [← heq, Option.isSome_map]
      have hdep : depRun uRunWDec e = some o.isSome := by
        unfold depRun uRunWDec
        rw [if_pos hdok, ho, Option.map_some]
      exact depRun_spec uRunWDec uRunWDec_ok e o.isSome hdep hC hconst x ρ hx hRF hG
  | trig e =>
    have hrun' : runMasterW (.trig e) = some (decideClassWF (.trig e) h) := hrun
    have heq : decideClassWF (.trig e) h = decideClassW (.trig e) h :=
      Option.some.inj (hrun'.symm.trans (Option.some_get _).symm)
    rw [heq]
    exact decideClassW_isSome_iff (.trig e) h hC hconst v hv.model
  | trigB b u =>
    have hrun' : runMasterW (.trigB b u) = some (decideClassWF (.trigB b u) h) := hrun
    have heq : decideClassWF (.trigB b u) h = decideClassW (.trigB b u) h :=
      Option.some.inj (hrun'.symm.trans (Option.some_get _).symm)
    rw [heq]
    exact decideClassW_isSome_iff (.trigB b u) h hC hconst v hv.model
  | trigN _ _ => cases h
  | curve F e =>
    have hrun' : runMasterW (.curve F e) = some (decideClassWF (.curve F e) h) := hrun
    have heq : decideClassWF (.curve F e) h = decideClassW (.curve F e) h :=
      Option.some.inj (hrun'.symm.trans (Option.some_get _).symm)
    rw [heq]
    exact decideClassW_isSome_iff (.curve F e) h hC hconst v hv.model

end Uni
