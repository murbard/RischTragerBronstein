import RischTragerBronstein.Mixed.FrontNKRes219

/-!
# (a241) The non-Kummer front end of a219 without the exact part after a Hermite reduction

`frontNK241` is `frontNK219` (`Mixed/FrontNKRes219.lean`) with one difference: after a checked
Hermite reduction on the curve whose remainder is not zero, a189's route (the residue-free
certificate and the exact part `exactTLSWF`, which has no clock: 8 to 15 s on
`2 log(x)/(x(3y^2+1)) - 2 log(x)/(x(3y^2+1)(y-1)^2) where y^3 + y = log(x)^2` when a219 measured
it) is not run; the trace test and the residue criterion are. The command line uses it under the
time limit, so that the routes tried afterwards have their time; when they give no answer it
runs `frontNK219` last, in its own thread (the refusal says so: `nkWhy241`).

Every answer is correct and every antiderivative valid (`frontNK241_sound`, `frontNK241_valid`):
the proofs are those of a219 with the route switched off (`nkHermR_sound` at `oη = none`).

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT Curves.MT.FR CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-- (text) The refusal after a Hermite reduction `h`; when a189's route would run on the
remainder (its gate: `D` squarefree and `P219.resGate`), the sentence that the command line
looks for (`was left for last`). -/
def nkWhy241 (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (c : Red m)
    (h : P219.Herm m) : Unit → String := fun _ ↦
  nkWhy Fc m E oη Pp c ++
    if oη.isSome && GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) h.D &&
        P219.resGate Fc (ksOf Fc E) m Pp h.fp h.D then
      "; the exact part on the remainder of the Hermite reduction (exactTLSWF, which has no " ++
      "clock) was left for last and gave no answer within its time limit (RTB_MS241 " ++
      "milliseconds; --no-limit runs it to its end)"
    else ""

/-- **Hermite reduction on the curve, then the routes without a189's** (`nkHerm` at `none`, the
refusal `nkWhy241`). -/
def nkHerm241 (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) : Option (RB m) :=
  if P219.hermNeeded Fc (ksOf Fc E) m c.D then
    match dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with
    | none => none
    | some dθ =>
      match P219.hermProp Fc (ksOf Fc E) m Pp dθ c.fp c.D with
      | none => none
      | some h => nkHermK Fc m E none Pp N c dθ h (nkWhy241 Fc m E oη Pp c h)
  else none

/-- **The routes on a proposed reduction** `c` of `Nu/De`: the reduction is checked
(`nkTrChkP`); over an exponential nothing more is tried when the gate `P219.expGate` finds
neither a multiple root of `D` nor a place with a non-constant residue. -/
def nkMain241 (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (c : Red m) : RB m :=
  if oη.isNone && !(P219.expGate Fc (ksOf Fc E) m Pp c.fp c.D) then .no nkWhyNoPole
  else if !(nkTrChkP Fc (ksOf Fc E) m Pp Nu De c) then
    .no (whenLog oη ("the reduction of the integrand modulo the curve was not " ++
      "confirmed (nkTrChkP: the denominator may not be invertible modulo the curve)"))
  else
    match nkHerm241 Fc m E oη Pp N c with
    | some r => r
    | none =>
      match nkRed Fc m E oη Pp N c true with
      | .run o => .ans (o.map fun w ↦ ⟨w.1, w.2, [], []⟩)
      | .res => .res
      | .none => .no (nkWhy Fc m E oη Pp c)

/-- **The decision**, the coefficients compiled; `oη = some η` over a logarithm of derivative
`η`, `none` over an exponential. -/
def nkBody241 (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) : RB m :=
  if !(nkShape Fc (ksOf Fc E) m Pp) then .no (whenLog oη nkWhyShape) else
  match nkFirstG Fc m E oη Pp Nu De N with
  | some r => .ans r
  | none =>
    nkMain241 Fc m E oη Pp Nu De N (P219.redQ Fc (ksOf Fc E) m Pp Nu De)

/-- `frontNK241` once the height `m + 1` of the tower of `E` is known. -/
def nk241Core (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ) : RB m :=
  if !(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then .no "" else
  match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
      (polyOf Fc m (ksOf Fc E))),
    allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e),
    allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) with
  | some Pp, some Nu, some De =>
    match ksOf Fc E m with
    | .prim η => nkBody241 Fc m E (some η) Pp Nu De N
    | .exp _ => nkBody241 Fc m E none Pp Nu De N
  | _, _, _ => .no ""

/-- **The front end for `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)`, `θⁿ + ∑ aᵢ θⁱ = 0`, over a logarithm or an
exponential** (a single place at infinity): the routes of a193 and a209 on one reduction, the
residue criterion for either kind, Hermite reduction on the curve. -/
def frontNK241 (ps es ds : List EE) (N : ℕ) : R219 :=
  match (nkE ps (es ++ ds)).nodesOf.length with
  | 0 => .no ""
  | m + 1 => (nk241Core Fc m (nkE ps (es ++ ds)) ps es ds N).up

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

section Tails

variable (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
  (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (Pp : List (GPoly (LC m)))
  (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
  (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true)
  (hTr : T.Tr (m + 1)) (θ : L)
  (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
  (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})

include hmon hdeg hsh hn hc hθ hgen

/-- **Every answer of `nkHerm241` is correct and its antiderivative valid.** -/
theorem nkHerm241_spec (oη : Option (LC m)) (N : ℕ) (c : Red m) (r : RB m)
    (hr : nkHerm241 Fc m E oη Pp N c = some r) :
    r.Sound (T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2) ∧
      r.Valid T hTr Pp.length θ
        (T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2) := by
  unfold nkHerm241 at hr
  by_cases hnd : P219.hermNeeded Fc (ksOf Fc E) m c.D = true
  swap
  · simp only [hnd, ↓reduceIte] at hr
    cases hr
  simp only [hnd, ↓reduceIte] at hr
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  rcases hd : dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with _ | dθ
  · rw [hd] at hr; cases hr
  rw [hd] at hr
  dsimp only at hr
  have hθ' := T.deriv_θ m hTr θ _ hP dθ hd
  rcases hp : P219.hermProp Fc (ksOf Fc E) m Pp dθ c.fp c.D with _ | h
  · rw [hp] at hr; cases hr
  rw [hp] at hr
  dsimp only at hr
  unfold nkHermK at hr
  by_cases hchk : nkTrChkP Fc (ksOf Fc E) m Pp (hermND Fc m E c dθ h).1
      (hermND Fc m E c dθ h).2 (hermRed Fc m E c h) = true
  swap
  · simp only [hchk, ↓reduceIte] at hr
    cases hr
  simp only [hchk, ↓reduceIte] at hr
  obtain rfl := Option.some.inj hr
  exact ⟨nkHermR_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen none
      (fun η h' ↦ by cases h') N c dθ hθ' h _ hchk,
    nkHermR_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen none
      (fun η h' ↦ by cases h') N c dθ hθ' h _ hchk⟩

/-- **Every answer of `nkMain241` is correct.** -/
theorem nkMain241_sound (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (c : Red m) :
    (nkMain241 Fc m E oη Pp Nu De N c).Sound (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkMain241
  split_ifs with hgate hchk
  · exact RB.sound_no _ _
  · exact RB.sound_no _ _
  have hchk' : nkTrChkP Fc (ksOf Fc E) m Pp Nu De c = true := by simpa using hchk
  obtain ⟨-, e⟩ := T.nkTrP_eq m hTr Pp Nu De c hchk' θ hθ
  have e2 : T.evθ m hTr θ Nu / T.evθ m hTr θ De =
      T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 :=
    e.trans (T.redND_val m hTr θ c Pp.length (MTower.nkTrChkP_shape m Pp Nu De c hchk').2).symm
  rw [e2]
  rcases hh : nkHerm241 Fc m E oη Pp N c with _ | r
  · dsimp only
    obtain ⟨h1, h2⟩ := nkRed_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c true
    rcases hr : nkRed Fc m E oη Pp N c true with o | _ | _
    · dsimp only
      refine RB.sound_ans _ ?_
      rw [h1 o hr]
      cases o <;> simp
    · exact RB.sound_not rfl (h2 hr)
    · exact RB.sound_no _ _
  · exact (nkHerm241_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη N c r hh).1

/-- **Every antiderivative returned by `nkMain241` is valid.** -/
theorem nkMain241_valid (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (c : Red m) :
    (nkMain241 Fc m E oη Pp Nu De N c).Valid T hTr Pp.length θ
      (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  intro w hw
  unfold nkMain241 at hw
  split_ifs at hw with hgate hchk
  have hchk' : nkTrChkP Fc (ksOf Fc E) m Pp Nu De c = true := by simpa using hchk
  obtain ⟨-, e⟩ := T.nkTrP_eq m hTr Pp Nu De c hchk' θ hθ
  have e2 : T.evθ m hTr θ Nu / T.evθ m hTr θ De =
      T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 :=
    e.trans (T.redND_val m hTr θ c Pp.length (MTower.nkTrChkP_shape m Pp Nu De c hchk').2).symm
  rw [e2]
  rcases hh : nkHerm241 Fc m E oη Pp N c with _ | r
  · rw [hh] at hw
    dsimp only at hw
    rcases hr : nkRed Fc m E oη Pp N c true with o | _ | _
    · rw [hr] at hw
      dsimp only at hw
      rcases o with _ | w'
      · cases hw
      obtain rfl : (⟨w'.1, w'.2, [], []⟩ : PW m) = w := by simpa using hw
      obtain ⟨τ, hv, e'⟩ := nkRed_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c
        true w'.1 w'.2 hr
      refine ⟨τ, hv, ?_⟩
      rw [e']
      simp [MTower.logsV, MTower.dersV]
    · rw [hr] at hw; cases hw
    · rw [hr] at hw; cases hw
  · rw [hh] at hw
    dsimp only at hw
    exact (nkHerm241_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη N c r hh).2 w hw

/-- **Every answer of `nkBody241` is correct.** -/
theorem nkBody241_sound (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) :
    (nkBody241 Fc m E oη Pp Nu De N).Sound (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkBody241
  split_ifs with hshp
  · exact RB.sound_no _ _
  rcases hf : nkFirstG Fc m E oη Pp Nu De N with _ | r
  · exact nkMain241_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk Nu De N _
  · obtain ⟨η, rfl, hf'⟩ := nkFirstG_eq m E oη Pp Nu De N r hf
    exact (nkFirst_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen η (hk η rfl) Nu De N r hf').1

/-- **Every antiderivative returned by `nkBody241` is valid.** -/
theorem nkBody241_valid (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) :
    (nkBody241 Fc m E oη Pp Nu De N).Valid T hTr Pp.length θ
      (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  intro w hw
  unfold nkBody241 at hw
  split_ifs at hw with hshp
  rcases hf : nkFirstG Fc m E oη Pp Nu De N with _ | r
  · rw [hf] at hw
    exact nkMain241_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk Nu De N _ w hw
  · rw [hf] at hw
    obtain ⟨η, rfl, hf'⟩ := nkFirstG_eq m E oη Pp Nu De N r hf
    exact (nkFirst_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen η (hk η rfl) Nu De N r
      hf').2 w hw

end Tails

/-- What `nk241Core` computes when it answers. -/
lemma nk241Core_inv (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (h : ∀ w, nk241Core Fc m E ps es ds N ≠ .no w) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    ∃ Pp Nu De,
      allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp ∧
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Nu ∧
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some De ∧
      ∃ oη : Option (LC m), (∀ η, oη = some η → ksOf Fc E m = .prim η) ∧
        nk241Core Fc m E ps es ds N = nkBody241 Fc m E oη Pp Nu De N := by
  unfold nk241Core at h ⊢
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) = true
  swap
  · rw [ite_cond_eq_true _ _ (by rw [Bool.not_eq_true']; simpa using hcs)] at h
    exact absurd rfl (h _)
  rw [ite_cond_eq_false _ _ (by rw [hcs]; simp)] at h ⊢
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  refine ⟨hsh, hc, ?_⟩
  split at h
  swap
  · exact absurd rfl (h _)
  rename_i Pp Nu De hPp hNu hDe
  refine ⟨Pp, Nu, De, hPp, hNu, hDe, ?_⟩
  split
  · rename_i η hkη
    exact ⟨some η, fun η' h' ↦ (by cases h'; exact hkη), rfl⟩
  · exact ⟨none, fun η' h' ↦ (by cases h'), rfl⟩

/-- **Every answer of `nk241Core` is correct.** -/
theorem nk241Core_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    (nk241Core Fc m E ps es ds N).Sound
      ((∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  by_cases hno : ∃ w, nk241Core Fc m E ps es ds N = .no w
  · obtain ⟨w, hw⟩ := hno
    rw [hw]
    exact RB.sound_no _ _
  obtain ⟨hsh, hc, Pp, Nu, De, hPp, hNu, hDe, oη, hk, e⟩ := nk241Core_inv m E ps es ds N
    (fun w hw ↦ hno ⟨w, hw⟩)
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [← hNe, ← hDe', e]
  exact nkBody241_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ' hgen oη hk Nu De N

/-- **Every antiderivative returned by `nk241Core` is valid.** -/
theorem nk241Core_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (w : PW m) (hb : nk241Core Fc m E ps es ds N = .ans (some w))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ (hTr : T.Tr (m + 1)) (τ : LC (m + 1)), T.ValidW (m + 1) τ w.wτ ∧
      (∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (m + 1) (w.wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ +
        T.logsV m hTr θ w.logs + T.dersV m hTr θ w.ders := by
  classical
  obtain ⟨hsh, hc, Pp, Nu, De, hPp, hNu, hDe, oη, hk, e⟩ := nk241Core_inv m E ps es ds N
    (fun w' hw ↦ by rw [hb] at hw; cases hw)
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [e] at hb
  obtain ⟨τ, hv, e'⟩ := nkBody241_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ' hgen oη hk Nu De N
    w hb
  refine ⟨hTr, τ, hv, ?_⟩
  rw [← hNe, ← hDe', ← hPl]
  exact e'

/-- **Every decision of `frontNK241` is correct**: for every realization `T` of the compiled
tower (the top generator a logarithm or an exponential) and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ`
generating `L` over it, the integrand `(∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` has an elementary integral iff the
decision is `some true`. -/
theorem frontNK241_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ) (b : Bool)
    (hb : (frontNK241 Fc ps es ds N).dec = some b)
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      b = true := by
  unfold frontNK241 at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  rw [RB.dec_up] at hb
  exact nk241Core_sound hmon hdeg m _ ps es ds N T hn θ hθ hgen b hb

/-- **Every antiderivative returned by `frontNK241` is valid.** -/
theorem frontNK241_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (w : PW k') (hb : frontNK241 Fc ps es ds N = .ans (some (.mk k' w)))
    (T : MTower Fc (ksOf Fc (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ∃ (hTr : T.Tr (k' + 1)) (τ : LC (k' + 1)), T.ValidW (k' + 1) τ w.wτ ∧
      (∑ j ∈ Finset.range es.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (w.wt.2.getD i (MOr Fc (ksOf Fc (nkE ps (es ++ ds))) (k' + 1)).zero) *
            θ ^ i)′ +
        T.logsV k' hTr θ w.logs + T.dersV k' hTr θ w.ders := by
  unfold frontNK241 at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  rcases hr : nk241Core Fc m (nkE ps (es ++ ds)) ps es ds N with o | _ | _ | w0
  · rw [hr] at hb
    rcases o with _ | w'
    · cases hb
    have hb' : NKPW.mk m w' = NKPW.mk k' w := by
      simpa [RB.up] using hb
    cases hb'
    exact nk241Core_valid hmon hdeg _ _ ps es ds N w hr T hn θ hθ hgen
  · rw [hr] at hb; cases hb
  · rw [hr] at hb; cases hb
  · rw [hr] at hb; cases hb

/-- **Every decision of `frontNK241` over the line of the CLI is correct.** -/
theorem frontNK241Line_sound (ps es ds : List EE) (N : ℕ) (b : Bool)
    (hb : (frontNK241 nkLine ps es ds N).dec = some b)
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      b = true :=
  frontNK241_sound (lineC_monic _) (lineC_deg _) ps es ds N b hb T hn θ hθ hgen

/-- **Every antiderivative returned by `frontNK241` over the line of the CLI is valid.** -/
theorem frontNK241Line_valid (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (w : PW k') (hb : frontNK241 nkLine ps es ds N = .ans (some (.mk k' w)))
    (T : MTower nkLine (ksOf nkLine (nkE ps (es ++ ds))) Cc L)
    (hn : T.n = (nkE ps (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE nkLine T (nkE ps (es ++ ds)).nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (nkE ps (es ++ ds)).nodesOf.length) {θ}) :
    ∃ (hTr : T.Tr (k' + 1)) (τ : LC (k' + 1)), T.ValidW (k' + 1) τ w.wτ ∧
      (∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE ps (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j) =
        T.ev (k' + 1) τ + (∑ i ∈ Finset.range ps.length,
          T.ev (k' + 1) (w.wt.2.getD i (MOr nkLine (ksOf nkLine (nkE ps (es ++ ds))) (k' + 1)).zero) *
            θ ^ i)′ +
        T.logsV k' hTr θ w.logs + T.dersV k' hTr θ w.ders :=
  frontNK241_valid (lineC_monic _) (lineC_deg _) ps es ds N k' w hb T hn θ hθ hgen

end Curves.MT.Front
