import RischTragerBronstein.Mixed.MTFastW
import RischTragerBronstein.Mixed.MTFastR
import RischTragerBronstein.Mixed.MTKindRed
import RischTragerBronstein.Mixed.FrontFast
import RischTragerBronstein.Mixed.FrontIntegrate

/-!
# The expression front end with antiderivatives, fast over the line

`frontIntegrateF` is `frontIntegrate` with `elMWFR` in place of `elMW`: `elMWF` (the base
integrand on a line answered at once) with the integrand of every level reduced by the checked
fast reduction `redFast` (a123: the compiled codes are unreduced nested fractions, on which the
Hermite reduction let the coefficients explode).
`frontIntegrateF_valid`: every returned antiderivative is valid; `frontIntegrateF_none`: the
answer "not elementary" is correct; `frontIntegrateF_elementary`: an antiderivative means
elementary. `integrateShowF` prints the answer.

(a125) The kinds `ksOf` carry unreduced codes (`ηₘ = g′/g`, `aₘ`) that enter every derivation of
the tower; `frontIntegrateF` runs on the **reduced kinds** `redKinds` (each code replaced by its
checked fast reduction) when they pass the certificate `certC` too, else on `ksOf`. A realization
of the tower of `ksOf` is a realization of the tower of the reduced kinds with the same fields and
values (`MTower.reKind`, `kindsEqv_redKinds`), and a witness valid for the reduced kinds is valid
for `ksOf` (`reKind_validW`): the statements are unchanged. The kinds and logarithm arguments are
tabulated once at the call site (`memoTbl`, `memoFn_memoTbl`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup EE

variable (Fc : BPoly ℚ)

/-- **The front end with the antiderivative, fast over the line**, on the reduced kinds when they
are certified. -/
def frontIntegrateF (e : EE) (N : ℕ) : Option (Option (ADW e.nodesOf.length)) :=
  let n := e.nodesOf.length
  let ks := memoFn (memoTbl n (ksOf Fc e)) (ksOf Fc e)
  let lv := memoFn (memoTbl n (lvOf Fc e)) (lvOf Fc e)
  let ksR := memoFn (memoTbl n (redKinds Fc ks)) (redKinds Fc ks)
  if curveShape Fc && certC Fc ks lv n then
    (comp Fc e.nodesOf ks n e).bind fun q ↦
      if certC Fc ksR lv n then elMWFR Fc ksR lv n q N else elMWFR Fc ks lv n q N
  else none

/-- The definition of `frontIntegrateF` without the tables. -/
lemma frontIntegrateF_eq (e : EE) (N : ℕ) : frontIntegrateF Fc e N =
    if curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length then
      (comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e).bind fun q ↦
        if certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length then
          elMWFR Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length q N
        else elMWFR Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length q N
    else none := by
  unfold frontIntegrateF
  simp only [memoFn_memoTbl]

/-- **Integrate and print**, fast over the line. -/
def integrateShowF (e : EE) (N : ℕ) : List String :=
  match frontIntegrateF Fc e N with
  | none => ["no answer at this bound"]
  | some none => ["not elementary"]
  | some (some w) => "elementary; tower:" :: nodesRender e ++
      "antiderivative = sum of the pieces:" :: ADW.render Fc (ksOf Fc e) N _ w

universe u

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- The two branches of `frontIntegrateF`: the reduced kinds (certified), or `ksOf`. -/
lemma frontIntegrateF_cases (e : EE) (N : ℕ) (r : Option (ADW e.nodesOf.length))
    (h : frontIntegrateF Fc e N = some r) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length = true ∧
      ∃ q, comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e = some q ∧
        ((certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length = true ∧
          elMWFR Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length q N = some r) ∨
         elMWFR Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length q N = some r) := by
  rw [frontIntegrateF_eq] at h
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length) = true
  swap
  · rw [if_neg hcs] at h; cases h
  rw [if_pos hcs] at h
  simp only [Bool.and_eq_true] at hcs
  obtain ⟨hsh, hc⟩ := hcs
  obtain ⟨q, hq, hw⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨hsh, hc, q, hq, ?_⟩
  by_cases hcR : certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length = true
  · rw [if_pos hcR] at hw
    exact Or.inl ⟨hcR, hw⟩
  · rw [if_neg hcR] at hw
    exact Or.inr hw

/-- **Every antiderivative returned by `frontIntegrateF` is valid.** -/
theorem frontIntegrateF_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (e : EE) (N : ℕ) (w : ADW e.nodesOf.length) (h : frontIntegrateF Fc e N = some (some w))
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ q, T.ev e.nodesOf.length q = evE Fc T e.nodesOf e ∧
      T.ValidW e.nodesOf.length q w := by
  obtain ⟨hsh, hc, q, hq, hw⟩ := frontIntegrateF_cases e N _ h
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs hmon hdeg (lvOf Fc e) e.nodesOf.length (by omega) hc).hyp.tr
  refine ⟨q, comp_spec Fc T e.nodesOf e.nodesOf.length hTr e q hq, ?_⟩
  rcases hw with ⟨hcR, hw⟩ | hw
  · have hK := T.kindsEqv_redKinds (hn ▸ hTr)
    have hV := (T.reKind _ hK).elMWFR_valid hmon hdeg hsh e.nodesOf.length hn hcR
      (fun z ↦ by rw [MTower.reKind_F]; exact hgen z) e.nodesOf.length le_rfl q N w hw
    exact T.reKind_validW hK _ (by omega) q w hV
  · exact T.elMWFR_valid hmon hdeg hsh e.nodesOf.length hn hc hgen e.nodesOf.length le_rfl q N w hw

/-- **The answer "not elementary" of `frontIntegrateF` is correct.** -/
theorem frontIntegrateF_none (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (e : EE) (N : ℕ) (h : frontIntegrateF Fc e N = some none)
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  obtain ⟨hsh, hc, q, hq, hw⟩ := frontIntegrateF_cases e N _ h
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs hmon hdeg (lvOf Fc e) e.nodesOf.length (by omega) hc).hyp.tr
  rw [← comp_spec Fc T e.nodesOf e.nodesOf.length hTr e q hq]
  rcases hw with ⟨hcR, hw⟩ | hw
  · have hK := T.kindsEqv_redKinds (hn ▸ hTr)
    exact (T.reKind _ hK).elMWFR_none hmon hdeg hsh e.nodesOf.length hn hcR
      (fun z ↦ by rw [MTower.reKind_F]; exact hgen z) q N hw
  · exact T.elMWFR_none hmon hdeg hsh e.nodesOf.length hn hc hgen q N hw

/-- **The answer "elementary" of `frontIntegrateF` is correct.** -/
theorem frontIntegrateF_elementary (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (e : EE) (N : ℕ) (w : ADW e.nodesOf.length) (h : frontIntegrateF Fc e N = some (some w))
    (T : MTower Fc (ksOf Fc e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE Fc T e.nodesOf e) := by
  obtain ⟨hsh, hc, q, hq, hw⟩ := frontIntegrateF_cases e N _ h
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs hmon hdeg (lvOf Fc e) e.nodesOf.length (by omega) hc).hyp.tr
  rw [← comp_spec Fc T e.nodesOf e.nodesOf.length hTr e q hq]
  rcases hw with ⟨hcR, hw⟩ | hw
  · have hK := T.kindsEqv_redKinds (hn ▸ hTr)
    exact (T.reKind _ hK).elMWFR_elementary hmon hdeg hsh e.nodesOf.length hn hcR
      (fun z ↦ by rw [MTower.reKind_F]; exact hgen z) q N w hw
  · exact T.elMWFR_elementary hmon hdeg hsh e.nodesOf.length hn hc hgen q N w hw

end Curves.MT.Front
