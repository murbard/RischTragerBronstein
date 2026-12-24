import RischTragerBronstein.Mixed.NKResProp219
import RischTragerBronstein.Mixed.FrontNKRes209

/-!
# (a219) The non-Kummer front end over a logarithm or an exponential: one reduction without
fractions, the residue criterion for either kind, Hermite reduction on the curve

`frontNK219 ps es ds N` treats `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)`, `θⁿ + ∑ᵢ aᵢ θⁱ = 0` over a tower whose
top generator `t` is a logarithm or an exponential, the curve with a single place at infinity
(`nkShape`). It is the chain of a193 (`frontNKLogP`) and a209 (`frontNKLogF`) with

* **one reduction modulo the curve, checked without fractions.** The coordinates `(fp, D)` of
  the integrand, `f = ∑ⱼ (fpⱼ/D) θʲ`, are proposed once (`P219.redQ`, unverified) and checked
  once (`nkTrChkP`, `MTower.nkTrP_eq`). The routes then run on the *reduced pair*
  `(∑ fpⱼ Yʲ, D)` (`redND`), whose denominator is a constant in `Y`, so that the checks of a189
  and a193 (`nkRChk`, `nkTrChk`) on it cost nothing.
* **the residue criterion for either kind** (`nkFinResW`, `MTower.nk_not_elem_finResW`): over an
  exponential `t = exp u` the finite places are those with `t₀ ≠ 0`, the residue is
  `A/(u′ t₀ D′(t₀))`. Over an exponential the routes are this criterion and then the trace
  test, and they are tried only when `D` has a multiple root other than `0` or a place with a
  non-constant residue is found (`P219.expGate`): otherwise the refusal is immediate.
* **Hermite reduction** (`nkHerm`): before the routes when `D` has a multiple root
  (`P219.hermNeeded`), unverified code (`P219.hermProp`) proposes `W = Wn(θ)/Wd` and the
  coordinates of `f − W′`; the function forms `f − W′` (`nkSubW`, a193's `nkSubC`, with `θ′`
  from `dThetaC`), checks the proposed coordinates (`nkTrChkP`) and runs the routes on them.
  Since `W′` has an elementary integral whatever `W` is, the answer for `f − W′` is the answer
  for `f`. When `f − W′ = 0` the answer is `W`.

Answers (`R219`): `ans o` (`some w` elementary with the antiderivative, `none` not elementary),
`res` (not elementary: a non-constant residue), `resH` (not elementary: a non-constant residue
after the Hermite reduction), `no why`.

Theorems: `nkRunV_sound`, `nkRunV_valid`, `nkTraceV_sound`, `nkFinResW_sound`,
`MTower.nkSubW_spec`, **`frontNK219_sound`**, **`frontNK219_valid`**, and `frontNK219Line_sound`,
`frontNK219Line_valid` over the line of the CLI.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

/-- `Nu/De − (Wn/Wd)′` as a quotient: a193's `nkSubC` with the single polar part `W`. -/
def nkSubW {α : Type} (O : COps α) (dθ Nu De : GPoly α) (W : GPoly α × GPoly α) :
    GPoly α × GPoly α :=
  nkSubC O dθ (Nu, De) [] [W]

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **The subtraction of `W′` is exact and does not change the decision**: if the new
denominator does not vanish at `θ`, neither does the old one, `Nu/De = Nu′/De′ + W′`, and
`∫ Nu/De` is elementary iff `∫ Nu′/De′` is. -/
theorem nkSubW_spec (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (dθ : GPoly (LC (m + 1)))
    (hθ' : θ′ = T.evθ m h1 θ dθ) (Nu De : GPoly (LC (m + 1)))
    (W : GPoly (LC (m + 1)) × GPoly (LC (m + 1)))
    (h : T.evθ m h1 θ (nkSubW (MOr Fc ks (m + 1)) dθ Nu De W).2 ≠ 0) :
    T.evθ m h1 θ De ≠ 0 ∧
      (HasElementaryIntegral (T.evθ m h1 θ Nu / T.evθ m h1 θ De) ↔
        HasElementaryIntegral (T.evθ m h1 θ (nkSubW (MOr Fc ks (m + 1)) dθ Nu De W).1 /
          T.evθ m h1 θ (nkSubW (MOr Fc ks (m + 1)) dθ Nu De W).2)) ∧
      T.evθ m h1 θ Nu / T.evθ m h1 θ De =
        T.evθ m h1 θ (nkSubW (MOr Fc ks (m + 1)) dθ Nu De W).1 /
          T.evθ m h1 θ (nkSubW (MOr Fc ks (m + 1)) dθ Nu De W).2 +
        T.logsV m h1 θ [] + T.dersV m h1 θ [W] := by
  unfold nkSubW at h ⊢
  obtain ⟨hD, e⟩ := T.nkSubC_spec m h1 θ dθ hθ' (Nu, De) [] [W] h
  refine ⟨hD, ?_, e⟩
  have e' : T.evθ m h1 θ Nu / T.evθ m h1 θ De = _ := e
  rw [e', hasElementaryIntegral_add_iff_left (T.dersV_elem m h1 θ _),
    hasElementaryIntegral_add_iff_left (T.logsV_elem m h1 θ [])]

/-- The value of the reduced pair `(∑ fpⱼ Yʲ, D)`. -/
lemma redND_val (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (c : Red m) (n : ℕ)
    (hl : c.fp.length = n) :
    T.evθ m h1 θ (c.fp.map (polyCode Fc ks m)) / T.evθ m h1 θ [polyCode Fc ks m c.D] =
      ∑ j ∈ Finset.range n, T.evP m (c.fp.getD j []) / T.evP m c.D * θ ^ j := by
  rw [T.evθ_map_polyCode, T.evθ_polyCode1, hl, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The value of the zero code. -/
lemma ev_zeroR (m : ℕ) (h : T.Tr m) : T.ev m (MOr Fc ks m).zero = 0 := by
  rw [← T.sem_MP m h, ← T.MPr_sem m h, (T.MPr m h).sem_zero]
  rfl

end MTower

end Curves.MT

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT Curves.MT.FR CPoly Sup Tower.NestM Tower.NestX Tower.Sys

variable (Fc : BPoly ℚ)

/-! ### The three routes, the reduction given -/

/-- **a189's decision for a quotient of two codes, the reduction given**: as `nkRun`, with the
inverse `V` of the denominator and the coordinates `fD` as arguments (checked by `nkRChk`);
no answer at once when `D` is not squarefree. -/
def nkRunV (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ) (V : GPoly (LC (m + 1)))
    (fD : List (GPoly (LC m)) × GPoly (LC m)) :
    Option (Option (ADW (m + 1) × (List ℚ × List (LC (m + 1))))) :=
  let K := ksOf Fc E
  let P := nkPC Fc K m Pp
  if !(GPoly.squarefreeCheck (MO Fc K m) fD.2) then none else
  let kU := nkResK Fc K m Pp fD.1 fD.2 Pp.length
  let s := traceCodes Fc K m P
  if !(nkRChk Fc K m Pp ND.1 ND.2 V fD.1 fD.2 kU.1 kU.2 s) then none else
  let τ := nkTau Fc K m Pp.length (nkFlR m fD.1 fD.2) s
  let c := nkCandV Fc K m Pp
  match exactTLSWF Fc K m η
      (fun n A0 q hh G0 ↦ primSysV Fc K m η (prdeC Fc K (lvOf Fc E) m) c.2.2.2 n A0 q hh G0)
      c.2.2.1 P c.1 c.2.1 (nkRest Fc K m (nkFlR m fD.1 fD.2) τ) [],
    elMWFR Fc K (lvOf Fc E) (m + 1) τ N with
  | some o1, some o0 => some (match o1, o0 with
    | some wt, some wτ => some (wτ, wt)
    | _, _ => none)
  | _, _ => none

/-- **The trace test, the inverse of the denominator given** (as `nkTrace`). -/
def nkTraceV (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) (N : ℕ)
    (V0 : GPoly (LC (m + 1))) : Option (Option (PW m)) :=
  let K := ksOf Fc E
  let P := nkPC Fc K m Pp
  let fl := nkFlU Fc K m P Nu V0 Pp.length
  if nkTrChk Fc K m Pp Nu De V0 fl then
    match elMWFR Fc K (lvOf Fc E) (m + 1)
        (nkTau Fc K m Pp.length fl (traceCodes Fc K m P)) N with
    | some none => some none
    | _ => none
  else none

/-- **The residue test, the reduction given**: `true` only if the integrand `Nu(θ)/De(θ)` has a
finite place with a simple pole and a non-constant residue (`finResChkW`), the top generator a
logarithm or an exponential. -/
def nkFinResW (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (Nu De V0 : GPoly (LC (m + 1)))
    (fD : List (GPoly (LC m)) × GPoly (LC m)) : Bool :=
  nkTrChk Fc (ksOf Fc E) m Pp Nu De V0 (nkFlR m fD.1 fD.2) &&
    match P219.finResFindW Fc (ksOf Fc E) m Pp fD.1 fD.2 with
    | some cp => finResChkW Fc (ksOf Fc E) m Pp fD.1 fD.2 cp
    | none => false

/-- The answer at the level `m + 1`. -/
inductive RB (m : ℕ) where
  | ans (o : Option (PW m))
  | res
  | resH
  | no (why : String)

/-- The decision of an answer: `some true` elementary, `some false` not elementary. -/
def RB.dec {m : ℕ} : RB m → Option Bool
  | .ans o => some o.isSome
  | .res => some false
  | .resH => some false
  | .no _ => none

/-! ### The routes on a reduced pair -/

/-- The reduced pair `(∑ fpⱼ Yʲ, D)` of a reduction. -/
def redND (m : ℕ) (E : EE) (c : Red m) : GPoly (LC (m + 1)) × GPoly (LC (m + 1)) :=
  (c.fp.map (polyCode Fc (ksOf Fc E) m), [polyCode Fc (ksOf Fc E) m c.D])

/-- The inverse `1/D` of the denominator of the reduced pair. -/
def redV (m : ℕ) (E : EE) (c : Red m) : GPoly (LC (m + 1)) :=
  [(MOr Fc (ksOf Fc E) (m + 1)).inv (polyCode Fc (ksOf Fc E) m c.D)]

/-- The answer of the routes on a reduced pair. -/
inductive RC (m : ℕ) where
  | run (o : Option (ADW (m + 1) × (List ℚ × List (LC (m + 1)))))
  | res
  | none

/-- a189's route on a reduced pair, over a logarithm, when `D` is squarefree and a
residue-free certificate is possible (`P219.resGate`). -/
def nkRunG (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) : Option (Option (ADW (m + 1) × (List ℚ × List (LC (m + 1))))) :=
  match oη with
  | some η =>
    if GPoly.squarefreeCheck (MO Fc (ksOf Fc E) m) c.D &&
        P219.resGate Fc (ksOf Fc E) m Pp c.fp c.D then
      nkRunV Fc m E η Pp (redND Fc m E c) N (redV Fc m E c) (c.fp, c.D)
    else none
  | none => none

/-- The trace test on a reduced pair, if asked for. -/
def nkTraceG (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (N : ℕ) (c : Red m) (tr : Bool) :
    Bool :=
  tr && (nkTraceV Fc m E Pp (redND Fc m E c).1 (redND Fc m E c).2 N (redV Fc m E c)).isSome

/-- **The routes on a reduced pair**: a189's route (over a logarithm `oη = some η`), the trace
test (if `tr`), the residue criterion; over an exponential the residue criterion comes before
the trace test. -/
def nkRed (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) (tr : Bool) : RC m :=
  match nkRunG Fc m E oη Pp N c with
  | some o => .run o
  | none =>
    if nkTraceG Fc m E Pp N c (tr && oη.isSome) then .run none
    else if nkFinResW Fc m E Pp (redND Fc m E c).1 (redND Fc m E c).2 (redV Fc m E c)
        (c.fp, c.D) then .res
    else if nkTraceG Fc m E Pp N c (tr && oη.isNone) then .run none
    else .none

/-! ### Hermite reduction -/

/-- The polar part `Wn(θ)/Wd` of a Hermite proposal as a quotient of codes. -/
def hermW (m : ℕ) (E : EE) (h : P219.Herm m) : GPoly (LC (m + 1)) × GPoly (LC (m + 1)) :=
  (h.Wn.map (polyCode Fc (ksOf Fc E) m), [polyCode Fc (ksOf Fc E) m h.Wd])

/-- `f − W′` for the reduced pair of `c`, as a quotient. -/
def hermND (m : ℕ) (E : EE) (c : Red m) (dθ : GPoly (LC (m + 1))) (h : P219.Herm m) :
    GPoly (LC (m + 1)) × GPoly (LC (m + 1)) :=
  nkSubW (MOr Fc (ksOf Fc E) (m + 1)) dθ (redND Fc m E c).1 (redND Fc m E c).2 (hermW Fc m E h)

/-- The reduction proposed for `f − W′`: its denominator is the constant `D · Wd²`. -/
def hermRed (m : ℕ) (E : EE) (c : Red m) (h : P219.Herm m) : Red m :=
  { Vt := [[(MOr Fc (ksOf Fc E) m).one]]
    R := GPoly.mul (MOr Fc (ksOf Fc E) m) c.D (GPoly.mul (MOr Fc (ksOf Fc E) m) h.Wd h.Wd)
    fp := h.fp
    D := h.D }

/-- **The routes after a checked Hermite proposal**: if the coordinates of `f − W′` are zero
the answer is `W`; otherwise the routes on the reduced pair. -/
def nkHermR (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) (h : P219.Herm m) (why : Unit → String) : RB m :=
  if h.fp.all (GPoly.isZero (MOr Fc (ksOf Fc E) m)) then
    match elMWFR Fc (ksOf Fc E) (lvOf Fc E) (m + 1) (MOr Fc (ksOf Fc E) (m + 1)).zero N with
    | some (some wτ) => .ans (some ⟨wτ, ([], []), [], [hermW Fc m E h]⟩)
    | _ => .no (why ())
  else
    match nkRed Fc m E oη Pp N (hermRed Fc m E c h) true with
    | .run o => .ans (o.map fun w ↦ ⟨w.1, w.2, [], [hermW Fc m E h]⟩)
    | .res => .resH
    | .none => .no (why ())

/-- **A Hermite proposal, checked**: the proposed coordinates of `f − W′` are checked
(`nkTrChkP`); no value when they are not confirmed. -/
def nkHermK (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) (dθ : GPoly (LC (m + 1))) (h : P219.Herm m) (why : Unit → String) :
    Option (RB m) :=
  if nkTrChkP Fc (ksOf Fc E) m Pp (hermND Fc m E c dθ h).1 (hermND Fc m E c dθ h).2
      (hermRed Fc m E c h) then some (nkHermR Fc m E oη Pp N c h why)
  else none

/-- **Hermite reduction on the curve, then the routes**, when `D` has a multiple root that is a
finite place; no value when there is no checked proposal. -/
def nkHerm (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) (why : Unit → String) : Option (RB m) :=
  if P219.hermNeeded Fc (ksOf Fc E) m c.D then
    match dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with
    | none => none
    | some dθ =>
      match P219.hermProp Fc (ksOf Fc E) m Pp dθ c.fp c.D with
      | none => none
      | some h => nkHermK Fc m E oη Pp N c dθ h why
  else none

/-! ### The chain -/

/-- a193's proposal of logarithmic and polar parts at the rational places, if there is one. -/
def nkFirst (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) : Option (Option (PW m)) :=
  let pr := P193.nkProp Fc (ksOf Fc E) m η Pp Nu De
  if pr.1.isEmpty && pr.2.isEmpty then none else
  match dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with
  | none => none
  | some dθ => nkTry Fc m E η Pp dθ Nu De N pr

/-- `nkFirst` over a logarithm, nothing over an exponential. -/
def nkFirstG (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) : Option (Option (PW m)) :=
  match oη with
  | some η => nkFirst Fc m E η Pp Nu De N
  | none => none

section Why

/-- (text) A text over a logarithm, nothing over an exponential (the refusal of the routes
tried afterwards is the one to print). -/
def whenLog {m : ℕ} (oη : Option (LC m)) (s : String) : String :=
  match oη with
  | some _ => s
  | none => ""

/-- (text) The refusal for a curve that has not the shape of a single place at infinity. -/
def nkWhyShape : String :=
  "the curve y^n + sum a_i y^i has not the shape of a single place at infinity over " ++
    "the top logarithm t (nkShape: deg_t a_0 = d > 0, gcd(n, d) = 1, " ++
    "n deg_t a_i < d (n - i)); the deciders for several places (nk_decidesTR, " ++
    "nkInfVG) have no front end"

/-- (text) The refusal over an exponential when the gate finds nothing to test. -/
def nkWhyNoPole : String :=
  "the top generator t of the tower is an exponential and, reduced modulo the curve, the " ++
    "integrand sum_j (b_j(t)/D(t)) y^j has no multiple root t0 != 0 of D and no place " ++
    "t = t0 != 0 with a simple pole and a non-constant residue was found (P219.expGate): " ++
    "the residue criterion at a finite place (nk_not_elem_finResW) has nothing to test, " ++
    "and the non-Kummer deciders over an exponential (nk_decidesTEV, nk_decidesTRE) have no " ++
    "front end"

/-- (text) Why the routes give no answer, the reduction given. -/
def nkWhy (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (c : Red m) :
    String :=
  let K := ksOf Fc E
  let sD := showLC Fc K (m + 1) (polyCode Fc K m c.D)
  let tried := "; the trace test (nk_trace_nec), the residue criterion at the finite places " ++
    "found (nk_not_elem_finResW) and the Hermite reduction on the curve (P219.hermProp) do " ++
    "not settle the question either"
  match oη with
  | none =>
    "the top generator t of the tower is an exponential: the trace test (nk_trace_nec) does " ++
      "not settle the question, and reduced modulo the curve the integrand is " ++
      "sum_j (b_j(t)/D(t)) y^j with D = " ++ sD ++
      ", where no place t = t0 != 0 with a simple pole and a non-constant residue was " ++
      "found (finResChkW), before or after the Hermite reduction on the curve; the " ++
      "non-Kummer deciders over an exponential (nk_decidesTEV, nk_decidesTRE) have no front end"
  | some _ =>
    if !(GPoly.squarefreeCheck (MO Fc K m) c.D) then
      "reduced modulo the curve the integrand is sum_j (b_j(t)/D(t)) y^j with D = " ++ sD ++
        ", not squarefree in the top logarithm t: poles of higher order above its " ++
        "multiple roots, outside the proved class (nk_iffTVR: D squarefree and the " ++
        "residue-free certificate)" ++ tried
    else if !(P219.resGate Fc K m Pp c.fp c.D) then
      "reduced modulo the curve the integrand is B/D = sum_j (b_j(t)/D(t)) y^j with D = " ++
        sD ++ ", and there is no residue-free certificate B^k = U D modulo the curve " ++
        "(resCert, k <= " ++ toString Pp.length ++ "): B does not vanish at every " ++
        "place above the roots of D, so the integrand has a pole at an unramified place " ++
        "above a root of D (a logarithm with a new argument is possible there), outside " ++
        "the proved class (nk_iffTVR)" ++ tried
    else
      "reduced modulo the curve the integrand is B/D = sum_j (b_j(t)/D(t)) y^j with D = " ++
        sD ++ ": the residue-free certificate (resCert), the power sums of the curve " ++
        "(traceC) or the exact part (exactTLSWF on the basis of the shape, nkCandV) gave " ++
        "no answer" ++ tried

end Why

/-- **The routes on a proposed reduction** `c` of `Nu/De`: the reduction is checked
(`nkTrChkP`); over an exponential nothing more is tried when the gate `P219.expGate` finds
neither a multiple root of `D` nor a place with a non-constant residue. -/
def nkMain (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (c : Red m) : RB m :=
  if oη.isNone && !(P219.expGate Fc (ksOf Fc E) m Pp c.fp c.D) then .no nkWhyNoPole
  else if !(nkTrChkP Fc (ksOf Fc E) m Pp Nu De c) then
    .no (whenLog oη ("the reduction of the integrand modulo the curve was not " ++
      "confirmed (nkTrChkP: the denominator may not be invertible modulo the curve)"))
  else
    match nkHerm Fc m E oη Pp N c fun _ ↦ nkWhy Fc m E oη Pp c with
    | some r => r
    | none =>
      match nkRed Fc m E oη Pp N c true with
      | .run o => .ans (o.map fun w ↦ ⟨w.1, w.2, [], []⟩)
      | .res => .res
      | .none => .no (nkWhy Fc m E oη Pp c)

/-- **The decision**, the coefficients compiled; `oη = some η` over a logarithm of derivative
`η`, `none` over an exponential. -/
def nkBody (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) : RB m :=
  if !(nkShape Fc (ksOf Fc E) m Pp) then .no (whenLog oη nkWhyShape) else
  match nkFirstG Fc m E oη Pp Nu De N with
  | some r => .ans r
  | none =>
    nkMain Fc m E oη Pp Nu De N (P219.redQ Fc (ksOf Fc E) m Pp Nu De)

/-- `frontNK219` once the height `m + 1` of the tower of `E` is known. -/
def nk219Core (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ) : RB m :=
  if !(curveShape Fc && certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1)) then .no "" else
  match allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
      (polyOf Fc m (ksOf Fc E))),
    allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e),
    allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) with
  | some Pp, some Nu, some De =>
    match ksOf Fc E m with
    | .prim η => nkBody Fc m E (some η) Pp Nu De N
    | .exp _ => nkBody Fc m E none Pp Nu De N
  | _, _, _ => .no ""

/-- The answer of `frontNK219`. -/
inductive R219 where
  | ans (o : Option NKPW)
  | res
  | resH
  | no (why : String)

/-- The decision of an answer: `some true` elementary, `some false` not elementary. -/
def R219.dec : R219 → Option Bool
  | .ans o => some o.isSome
  | .res => some false
  | .resH => some false
  | .no _ => none

/-- The answer with its level. -/
def RB.up {m : ℕ} : RB m → R219
  | .ans o => .ans (o.map (NKPW.mk m))
  | .res => .res
  | .resH => .resH
  | .no w => .no w

lemma RB.dec_up {m : ℕ} (r : RB m) : r.up.dec = r.dec := by
  cases r with
  | ans o => cases o <;> rfl
  | res => rfl
  | resH => rfl
  | no w => rfl

/-- **The front end for `∫ (∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)`, `θⁿ + ∑ aᵢ θⁱ = 0`, over a logarithm or an
exponential** (a single place at infinity): the routes of a193 and a209 on one reduction, the
residue criterion for either kind, Hermite reduction on the curve. -/
def frontNK219 (ps es ds : List EE) (N : ℕ) : R219 :=
  match (nkE ps (es ++ ds)).nodesOf.length with
  | 0 => .no ""
  | m + 1 => (nk219Core Fc m (nkE ps (es ++ ds)) ps es ds N).up

/-! ### Proofs -/

/-- What an answer of `nkRunV` consists of. -/
lemma nkRunV_inv (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ) (V : GPoly (LC (m + 1)))
    (fD : List (GPoly (LC m)) × GPoly (LC m))
    (o : Option (ADW (m + 1) × (List ℚ × List (LC (m + 1)))))
    (hb : nkRunV Fc m E η Pp ND N V fD = some o) :
    ∃ k U,
      nkRChk Fc (ksOf Fc E) m Pp ND.1 ND.2 V fD.1 fD.2 k U
        (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)) = true ∧
      ∃ o1 o0,
        exactTLSWF Fc (ksOf Fc E) m η
          (fun n A0 q hh G0 ↦ primSysV Fc (ksOf Fc E) m η (prdeC Fc (ksOf Fc E) (lvOf Fc E) m)
            (nkCandV Fc (ksOf Fc E) m Pp).2.2.2 n A0 q hh G0)
          (nkCandV Fc (ksOf Fc E) m Pp).2.2.1 (nkPC Fc (ksOf Fc E) m Pp)
          (nkCandV Fc (ksOf Fc E) m Pp).1 (nkCandV Fc (ksOf Fc E) m Pp).2.1
          (nkRest Fc (ksOf Fc E) m (nkFlR m fD.1 fD.2) (nkTau Fc (ksOf Fc E) m Pp.length
            (nkFlR m fD.1 fD.2) (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp)))) [] =
            some o1 ∧
        elMWFR Fc (ksOf Fc E) (lvOf Fc E) (m + 1) (nkTau Fc (ksOf Fc E) m Pp.length
          (nkFlR m fD.1 fD.2) (traceCodes Fc (ksOf Fc E) m (nkPC Fc (ksOf Fc E) m Pp))) N =
            some o0 ∧
        o = (match o1, o0 with
          | some wt, some wτ => some (wτ, wt)
          | _, _ => none) := by
  unfold nkRunV at hb
  dsimp only at hb
  split_ifs at hb with hsq hchk
  refine ⟨_, _, by simpa using hchk, ?_⟩
  split at hb
  swap
  · cases hb
  rename_i o1 o0 hex hτ
  exact ⟨o1, o0, hex, hτ, (Option.some.inj hb).symm⟩

universe u

variable {Fc}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every answer of `nkRunV` is correct**, whatever reduction is given. -/
theorem nkRunV_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ) (V : GPoly (LC (m + 1)))
    (fD : List (GPoly (LC m)) × GPoly (LC m))
    (o : Option (ADW (m + 1) × (List ℚ × List (LC (m + 1)))))
    (hb : nkRunV Fc m E η Pp ND N V fD = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    T.evθ m hTr θ ND.2 ≠ 0 ∧
      (HasElementaryIntegral (T.evθ m hTr θ ND.1 / T.evθ m hTr θ ND.2) ↔ o.isSome = true) := by
  classical
  obtain ⟨k, U, hchk, o1, o0, hex, hτ, rfl⟩ := nkRunV_inv Fc m E η Pp ND N V fD o hb
  refine ⟨(T.nkR_eq m hTr Pp ND.1 ND.2 V fD.1 fD.2 k U _ hchk θ hθ).1, ?_⟩
  rw [T.nkR_iff hmon hdeg m hn hc hk hTr Pp ND.1 ND.2 V fD.1 fD.2 k U _ hchk θ hθ hgen _ _ _ _ o1
      hex,
    tauP_iff hmon hdeg hsh m T hn hc θ (nkθ_integral T m Pp θ hθ) hgen _ N o0 hτ]
  cases o1 <;> cases o0 <;> simp

/-- **Every antiderivative returned by `nkRunV` is valid.** -/
theorem nkRunV_valid (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (η : LC m) (Pp : List (GPoly (LC m)))
    (ND : GPoly (LC (m + 1)) × GPoly (LC (m + 1))) (N : ℕ) (V : GPoly (LC (m + 1)))
    (fD : List (GPoly (LC m)) × GPoly (LC m))
    (wτ : ADW (m + 1)) (wt : List ℚ × List (LC (m + 1)))
    (hb : nkRunV Fc m E η Pp ND N V fD = some (some (wτ, wt)))
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true) (hk : ksOf Fc E m = .prim η)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    ∃ τ : LC (m + 1), T.ValidW (m + 1) τ wτ ∧
      T.evθ m hTr θ ND.1 / T.evθ m hTr θ ND.2 =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range Pp.length,
          T.ev (m + 1) (wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ := by
  classical
  obtain ⟨k, U, hchk, o1, o0, hex, hτ, ho⟩ := nkRunV_inv Fc m E η Pp ND N V fD _ hb
  rcases o1 with _ | wt'
  · cases ho
  rcases o0 with _ | wτ'
  · cases ho
  simp only [Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  have hE0 := T.isElementary_alg hmon hdeg (m + 1) hn hc θ (nkθ_integral T m Pp θ hθ) hgen 0
    (Nat.zero_le _)
  exact ⟨_, T.elMWFR_validE hmon hdeg hsh (m + 1) hn hc hE0 (m + 1) le_rfl _ N _ hτ,
    T.nkR_valid hmon hdeg m hn hc hk hTr Pp ND.1 ND.2 V fD.1 fD.2 k U _ hchk θ hθ _ _ _ _ _ hex⟩

/-- **The trace test is correct**, whatever inverse is given: its only answer is "not
elementary" (the top generator a logarithm or an exponential). -/
theorem nkTraceV_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (V0 : GPoly (LC (m + 1))) (o : Option (PW m))
    (hb : nkTraceV Fc m E Pp Nu De N V0 = some o)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    o = none ∧ T.evθ m hTr θ De ≠ 0 ∧
      ¬ HasElementaryIntegral (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkTraceV at hb
  dsimp only at hb
  split_ifs at hb with hchk
  split at hb
  swap
  · cases hb
  rename_i hτ
  obtain ⟨hne, e⟩ := T.nkTr_eq m hTr Pp Nu De _ _ hchk θ hθ
  refine ⟨(Option.some.inj hb).symm, hne, fun hf ↦ ?_⟩
  have hshp : nkShape Fc (ksOf Fc E) m Pp = true := by
    simp only [nkTrChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1
  rw [e] at hf
  have h1 := T.nk_trace_nec hmon hdeg m hn hc Pp hshp θ hθ hgen _ hTr hf
  rw [tauP_iff hmon hdeg hsh m T hn hc θ (nkθ_integral T m Pp θ hθ) hgen _ N _ hτ] at h1
  simp at h1

/-- **The residue test is correct**, whatever reduction is given: its answer `true` proves that
the integral is not elementary (the top generator a logarithm or an exponential). -/
theorem nkFinResW_sound (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (Nu De V0 : GPoly (LC (m + 1)))
    (fD : List (GPoly (LC m)) × GPoly (LC m))
    (hb : nkFinResW Fc m E Pp Nu De V0 fD = true)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
    (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true)
    (hTr : T.Tr (m + 1)) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    T.evθ m hTr θ De ≠ 0 ∧
      ¬ HasElementaryIntegral (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkFinResW at hb
  rw [Bool.and_eq_true] at hb
  obtain ⟨hchk, hfind⟩ := hb
  split at hfind
  swap
  · cases hfind
  rename_i cp _
  obtain ⟨hne, e⟩ := T.nkTr_eq m hTr Pp Nu De _ _ hchk θ hθ
  refine ⟨hne, ?_⟩
  have hshp : nkShape Fc (ksOf Fc E) m Pp = true := by
    simp only [nkTrChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1
  have hl : fD.1.length = Pp.length := by
    simp only [nkTrChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact (List.length_map _).symm.trans hchk.2
  rw [e]
  simp only [T.sem_nkFlR m hTr]
  exact T.nk_not_elem_finResW hmon hdeg m hn hc Pp hshp θ hθ hgen _ hl _ cp hfind

/-- The statement of an answer at the level `m + 1`: the decision. -/
def RB.Sound {m : ℕ} (r : RB m) (f : L) : Prop :=
  ∀ b : Bool, r.dec = some b → (HasElementaryIntegral f ↔ b = true)

lemma RB.sound_no {m : ℕ} (w : String) (f : L) : (RB.no w : RB m).Sound f := fun b hb ↦ by
  cases hb

lemma RB.sound_not {m : ℕ} {r : RB m} (hr : r.dec = some false) {f : L}
    (hf : ¬ HasElementaryIntegral f) : r.Sound f := fun b hb ↦ by
  rw [hr] at hb
  obtain rfl := Option.some.inj hb
  simpa using hf

lemma RB.sound_ans {m : ℕ} (o : Option (PW m)) {f : L}
    (hf : HasElementaryIntegral f ↔ o.isSome = true) : (RB.ans o).Sound f := fun b hb ↦ by
  obtain rfl : o.isSome = b := Option.some.inj hb
  exact hf

/-- The statement of an answer at the level `m + 1`: the antiderivative. -/
def RB.Valid {ks : (m : ℕ) → KindC m} {m : ℕ} (r : RB m) (T : MTower Fc ks Cc L)
    (hTr : T.Tr (m + 1)) (n : ℕ) (θ f : L) : Prop :=
  ∀ w : PW m, r = .ans (some w) →
    ∃ τ : LC (m + 1), T.ValidW (m + 1) τ w.wτ ∧
      f = T.ev (m + 1) τ + (∑ i ∈ Finset.range n,
          T.ev (m + 1) (w.wt.2.getD i (MOr Fc ks (m + 1)).zero) * θ ^ i)′ +
        T.logsV m hTr θ w.logs + T.dersV m hTr θ w.ders

/-- The only answer of the trace test is "not elementary". -/
lemma nkTraceV_none (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1)))
    (N : ℕ) (V0 : GPoly (LC (m + 1))) (o : Option (PW m))
    (hb : nkTraceV Fc m E Pp Nu De N V0 = some o) : o = none := by
  unfold nkTraceV at hb
  dsimp only at hb
  split_ifs at hb with hchk
  split at hb
  swap
  · cases hb
  exact (Option.some.inj hb).symm

/-- What an answer of `nkRunG` is. -/
lemma nkRunG_eq (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m))) (N : ℕ)
    (c : Red m) (o : Option (ADW (m + 1) × (List ℚ × List (LC (m + 1)))))
    (h : nkRunG Fc m E oη Pp N c = some o) :
    ∃ η, oη = some η ∧
      nkRunV Fc m E η Pp (redND Fc m E c) N (redV Fc m E c) (c.fp, c.D) = some o := by
  unfold nkRunG at h
  rcases oη with _ | η
  · dsimp only at h
    cases h
  · dsimp only at h
    split_ifs at h
    exact ⟨η, rfl, h⟩

/-- What a positive trace test is. -/
lemma nkTraceG_eq (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (N : ℕ) (c : Red m) (tr : Bool)
    (h : nkTraceG Fc m E Pp N c tr = true) :
    ∃ o, nkTraceV Fc m E Pp (redND Fc m E c).1 (redND Fc m E c).2 N (redV Fc m E c) =
      some o := by
  rw [nkTraceG, Bool.and_eq_true] at h
  exact Option.isSome_iff_exists.mp h.2

/-- What an answer of `nkFirstG` is. -/
lemma nkFirstG_eq (m : ℕ) (E : EE) (oη : Option (LC m)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (r : Option (PW m))
    (h : nkFirstG Fc m E oη Pp Nu De N = some r) :
    ∃ η, oη = some η ∧ nkFirst Fc m E η Pp Nu De N = some r := by
  unfold nkFirstG at h
  rcases oη with _ | η
  · dsimp only at h
    cases h
  · exact ⟨η, rfl, h⟩

/-- A list of zero polynomials has a zero value. -/
lemma herm_zero (m : ℕ) (E : EE) (Pp : List (GPoly (LC m))) (T : MTower Fc (ksOf Fc E) Cc L)
    (hTr : T.Tr (m + 1)) (θ : L) (h : P219.Herm m)
    (hz : h.fp.all (GPoly.isZero (MOr Fc (ksOf Fc E) m)) = true)
    (hl : h.fp.length = Pp.length) :
    ∑ j ∈ Finset.range Pp.length, T.evP m (h.fp.getD j []) / T.evP m h.D * θ ^ j = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' : j < h.fp.length := by rw [hl]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ hj',
    T.evP_eq_zero_of_test m (MTower.Tr.of_succ T hTr) _
      (List.all_eq_true.mp hz _ (List.getElem_mem hj')),
    zero_div, zero_mul]

section Tails

variable (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
  (hsh : curveShape Fc = true) (m : ℕ) (E : EE) (Pp : List (GPoly (LC m)))
  (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1)
  (hc : certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true)
  (hTr : T.Tr (m + 1)) (θ : L)
  (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
  (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})

include hmon hdeg hsh hn hc hθ hgen

/-- **Every answer of the routes on a reduced pair is correct.** -/
theorem nkRed_sound (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (N : ℕ) (c : Red m) (tr : Bool) :
    (∀ o, nkRed Fc m E oη Pp N c tr = .run o →
      (HasElementaryIntegral (T.evθ m hTr θ (redND Fc m E c).1 /
        T.evθ m hTr θ (redND Fc m E c).2) ↔ o.isSome = true)) ∧
    (nkRed Fc m E oη Pp N c tr = .res →
      ¬ HasElementaryIntegral (T.evθ m hTr θ (redND Fc m E c).1 /
        T.evθ m hTr θ (redND Fc m E c).2)) := by
  unfold nkRed
  rcases hr : nkRunG Fc m E oη Pp N c with _ | o
  · dsimp only
    split_ifs with ht hres ht2
    · refine ⟨fun o ho ↦ ?_, fun h ↦ (by cases h)⟩
      obtain rfl : none = o := RC.run.inj ho
      obtain ⟨o', ho'⟩ := nkTraceG_eq m E Pp N c _ ht
      have h3 := (nkTraceV_sound hmon hdeg hsh m E Pp _ _ N _ o' ho' T hn hc hTr θ hθ hgen).2.2
      simpa using h3
    · exact ⟨fun o ho ↦ (by cases ho), fun _ ↦
        (nkFinResW_sound hmon hdeg m E Pp _ _ _ _ hres T hn hc hTr θ hθ hgen).2⟩
    · refine ⟨fun o ho ↦ ?_, fun h ↦ (by cases h)⟩
      obtain rfl : none = o := RC.run.inj ho
      obtain ⟨o', ho'⟩ := nkTraceG_eq m E Pp N c _ ht2
      have h3 := (nkTraceV_sound hmon hdeg hsh m E Pp _ _ N _ o' ho' T hn hc hTr θ hθ hgen).2.2
      simpa using h3
    · exact ⟨fun o ho ↦ (by cases ho), fun h ↦ (by cases h)⟩
  · dsimp only
    refine ⟨fun o' ho ↦ ?_, fun h ↦ (by cases h)⟩
    obtain rfl : o = o' := RC.run.inj ho
    obtain ⟨η, rfl, hrun⟩ := nkRunG_eq m E oη Pp N c o hr
    exact (nkRunV_sound hmon hdeg hsh m E η Pp _ N _ _ o hrun T hn hc (hk η rfl) hTr θ hθ
      hgen).2

/-- **Every antiderivative returned by the routes on a reduced pair is valid.** -/
theorem nkRed_valid (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (N : ℕ) (c : Red m) (tr : Bool) (wτ : ADW (m + 1)) (wt : List ℚ × List (LC (m + 1)))
    (h : nkRed Fc m E oη Pp N c tr = .run (some (wτ, wt))) :
    ∃ τ : LC (m + 1), T.ValidW (m + 1) τ wτ ∧
      T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 =
        T.ev (m + 1) τ + (∑ i ∈ Finset.range Pp.length,
          T.ev (m + 1) (wt.2.getD i (MOr Fc (ksOf Fc E) (m + 1)).zero) * θ ^ i)′ := by
  unfold nkRed at h
  rcases hr : nkRunG Fc m E oη Pp N c with _ | o
  · rw [hr] at h
    dsimp only at h
    split_ifs at h
    all_goals cases h
  rw [hr] at h
  dsimp only at h
  obtain rfl : o = some (wτ, wt) := RC.run.inj h
  obtain ⟨η, rfl, hrun⟩ := nkRunG_eq m E oη Pp N c _ hr
  exact nkRunV_valid hmon hdeg hsh m E η Pp _ N _ _ wτ wt hrun T hn hc (hk η rfl) hTr θ hθ hgen

/-- What a checked Hermite proposal gives: the reduced pair of `c` is, up to `W′`, the reduced
pair of `hermRed`. -/
lemma hermK_spec (c : Red m) (dθ : GPoly (LC (m + 1))) (hθ' : θ′ = T.evθ m hTr θ dθ)
    (h : P219.Herm m)
    (hchk : nkTrChkP Fc (ksOf Fc E) m Pp (hermND Fc m E c dθ h).1 (hermND Fc m E c dθ h).2
      (hermRed Fc m E c h) = true) :
    (HasElementaryIntegral (T.evθ m hTr θ (redND Fc m E c).1 /
        T.evθ m hTr θ (redND Fc m E c).2) ↔
      HasElementaryIntegral (T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).1 /
        T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).2)) ∧
    T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 =
      T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).1 /
        T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).2 +
      T.logsV m hTr θ [] + T.dersV m hTr θ [hermW Fc m E h] ∧
    T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).1 /
        T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).2 =
      ∑ j ∈ Finset.range Pp.length, T.evP m (h.fp.getD j []) / T.evP m h.D * θ ^ j := by
  obtain ⟨hne', e'⟩ := T.nkTrP_eq m hTr Pp _ _ _ hchk θ hθ
  obtain ⟨-, hiff, e⟩ := T.nkSubW_spec m hTr θ dθ hθ' (redND Fc m E c).1 (redND Fc m E c).2
    (hermW Fc m E h) hne'
  have hl : (hermRed Fc m E c h).fp.length = Pp.length :=
    (MTower.nkTrChkP_shape m Pp _ _ _ hchk).2
  have e2 : T.evθ m hTr θ (hermND Fc m E c dθ h).1 / T.evθ m hTr θ (hermND Fc m E c dθ h).2 =
      T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).1 /
        T.evθ m hTr θ (redND Fc m E (hermRed Fc m E c h)).2 :=
    e'.trans (T.redND_val m hTr θ (hermRed Fc m E c h) Pp.length hl).symm
  have hiff' : HasElementaryIntegral (T.evθ m hTr θ (redND Fc m E c).1 /
        T.evθ m hTr θ (redND Fc m E c).2) ↔
      HasElementaryIntegral (T.evθ m hTr θ (hermND Fc m E c dθ h).1 /
        T.evθ m hTr θ (hermND Fc m E c dθ h).2) := hiff
  have e3 : T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 =
      T.evθ m hTr θ (hermND Fc m E c dθ h).1 / T.evθ m hTr θ (hermND Fc m E c dθ h).2 +
        T.logsV m hTr θ [] + T.dersV m hTr θ [hermW Fc m E h] := e
  rw [e2] at hiff' e3
  exact ⟨hiff', e3, e2.symm.trans e'⟩

/-- **Every answer after a checked Hermite proposal is correct.** -/
theorem nkHermR_sound (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (N : ℕ) (c : Red m) (dθ : GPoly (LC (m + 1))) (hθ' : θ′ = T.evθ m hTr θ dθ)
    (h : P219.Herm m) (why : Unit → String)
    (hchk' : nkTrChkP Fc (ksOf Fc E) m Pp (hermND Fc m E c dθ h).1 (hermND Fc m E c dθ h).2
      (hermRed Fc m E c h) = true) :
    (nkHermR Fc m E oη Pp N c h why).Sound
      (T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2) := by
  obtain ⟨hiff, -, e0⟩ := hermK_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen c dθ hθ' h hchk'
  unfold nkHermR
  split_ifs with hz
  · rw [herm_zero m E Pp T hTr θ h hz (MTower.nkTrChkP_shape m Pp _ _ _ hchk').2] at e0
    split
    · refine RB.sound_ans _ ?_
      rw [hiff, e0]
      simpa using hasElementaryIntegral_of_deriv (0 : L)
    · exact RB.sound_no _ _
  · obtain ⟨h1, h2⟩ := nkRed_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N
      (hermRed Fc m E c h) true
    rcases hr : nkRed Fc m E oη Pp N (hermRed Fc m E c h) true with o | _ | _
    · dsimp only
      refine RB.sound_ans _ ?_
      rw [hiff, h1 o hr]
      cases o <;> simp
    · exact RB.sound_not rfl (by rw [hiff]; exact h2 hr)
    · exact RB.sound_no _ _

/-- **Every antiderivative returned after a checked Hermite proposal is valid.** -/
theorem nkHermR_valid (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (N : ℕ) (c : Red m) (dθ : GPoly (LC (m + 1))) (hθ' : θ′ = T.evθ m hTr θ dθ)
    (h : P219.Herm m) (why : Unit → String)
    (hchk' : nkTrChkP Fc (ksOf Fc E) m Pp (hermND Fc m E c dθ h).1 (hermND Fc m E c dθ h).2
      (hermRed Fc m E c h) = true) :
    (nkHermR Fc m E oη Pp N c h why).Valid T hTr Pp.length θ
      (T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2) := by
  intro w hw
  obtain ⟨-, e, e0⟩ := hermK_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen c dθ hθ' h hchk'
  unfold nkHermR at hw
  by_cases hz : h.fp.all (GPoly.isZero (MOr Fc (ksOf Fc E) m)) = true
  · simp only [hz, ↓reduceIte] at hw
    rw [herm_zero m E Pp T hTr θ h hz (MTower.nkTrChkP_shape m Pp _ _ _ hchk').2] at e0
    split at hw
    swap
    · cases hw
    rename_i wτ hτ
    obtain rfl : (⟨wτ, ([], []), [], [hermW Fc m E h]⟩ : PW m) = w := by simpa using hw
    have hE0 := T.isElementary_alg hmon hdeg (m + 1) hn hc θ (nkθ_integral T m Pp θ hθ) hgen 0
      (Nat.zero_le _)
    refine ⟨_, T.elMWFR_validE hmon hdeg hsh (m + 1) hn hc hE0 (m + 1) le_rfl _ N _ hτ, ?_⟩
    rw [e, e0]
    simp [T.ev_zeroR (m + 1) hTr]
  · simp only [hz, ↓reduceIte] at hw
    rcases hr : nkRed Fc m E oη Pp N (hermRed Fc m E c h) true with o | _ | _
    · rw [hr] at hw
      dsimp only at hw
      rcases o with _ | w'
      · cases hw
      obtain rfl : (⟨w'.1, w'.2, [], [hermW Fc m E h]⟩ : PW m) = w := by simpa using hw
      obtain ⟨τ, hv, e'⟩ := nkRed_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N
        (hermRed Fc m E c h) true w'.1 w'.2 hr
      exact ⟨τ, hv, by rw [e, e']⟩
    · rw [hr] at hw; cases hw
    · rw [hr] at hw; cases hw

/-- **Every answer of `nkHerm` is correct and its antiderivative valid.** -/
theorem nkHerm_spec (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (N : ℕ) (c : Red m) (why : Unit → String) (r : RB m)
    (hr : nkHerm Fc m E oη Pp N c why = some r) :
    r.Sound (T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2) ∧
      r.Valid T hTr Pp.length θ
        (T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2) := by
  unfold nkHerm at hr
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
  exact ⟨nkHermR_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c dθ hθ' h why hchk,
    nkHermR_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c dθ hθ' h why hchk⟩

/-- **Every answer of `nkMain` is correct.** -/
theorem nkMain_sound (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (c : Red m) :
    (nkMain Fc m E oη Pp Nu De N c).Sound (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkMain
  split_ifs with hgate hchk
  · exact RB.sound_no _ _
  · exact RB.sound_no _ _
  have hchk' : nkTrChkP Fc (ksOf Fc E) m Pp Nu De c = true := by simpa using hchk
  obtain ⟨-, e⟩ := T.nkTrP_eq m hTr Pp Nu De c hchk' θ hθ
  have e2 : T.evθ m hTr θ Nu / T.evθ m hTr θ De =
      T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 :=
    e.trans (T.redND_val m hTr θ c Pp.length (MTower.nkTrChkP_shape m Pp Nu De c hchk').2).symm
  rw [e2]
  rcases hh : nkHerm Fc m E oη Pp N c (fun _ ↦ nkWhy Fc m E oη Pp c) with _ | r
  · dsimp only
    obtain ⟨h1, h2⟩ := nkRed_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c true
    rcases hr : nkRed Fc m E oη Pp N c true with o | _ | _
    · dsimp only
      refine RB.sound_ans _ ?_
      rw [h1 o hr]
      cases o <;> simp
    · exact RB.sound_not rfl (h2 hr)
    · exact RB.sound_no _ _
  · exact (nkHerm_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c _ r hh).1

/-- **Every antiderivative returned by `nkMain` is valid.** -/
theorem nkMain_valid (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) (c : Red m) :
    (nkMain Fc m E oη Pp Nu De N c).Valid T hTr Pp.length θ
      (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  intro w hw
  unfold nkMain at hw
  split_ifs at hw with hgate hchk
  have hchk' : nkTrChkP Fc (ksOf Fc E) m Pp Nu De c = true := by simpa using hchk
  obtain ⟨-, e⟩ := T.nkTrP_eq m hTr Pp Nu De c hchk' θ hθ
  have e2 : T.evθ m hTr θ Nu / T.evθ m hTr θ De =
      T.evθ m hTr θ (redND Fc m E c).1 / T.evθ m hTr θ (redND Fc m E c).2 :=
    e.trans (T.redND_val m hTr θ c Pp.length (MTower.nkTrChkP_shape m Pp Nu De c hchk').2).symm
  rw [e2]
  rcases hh : nkHerm Fc m E oη Pp N c (fun _ ↦ nkWhy Fc m E oη Pp c) with _ | r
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
    exact (nkHerm_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk N c _ r hh).2 w hw

/-- **Every answer of a193's proposal is correct and its antiderivative valid.** -/
theorem nkFirst_spec (η : LC m) (hk : ksOf Fc E m = .prim η) (Nu De : GPoly (LC (m + 1)))
    (N : ℕ) (r : Option (PW m)) (hf : nkFirst Fc m E η Pp Nu De N = some r) :
    (RB.ans r).Sound (T.evθ m hTr θ Nu / T.evθ m hTr θ De) ∧
      (RB.ans r).Valid T hTr Pp.length θ (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkFirst at hf
  dsimp only at hf
  split_ifs at hf
  have hP : T.evθ m hTr θ (nkPC Fc (ksOf Fc E) m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  rcases hd : dThetaC (MOr Fc (ksOf Fc E) (m + 1)) (nkPC Fc (ksOf Fc E) m Pp) with _ | dθ
  · rw [hd] at hf; cases hf
  rw [hd] at hf
  dsimp only at hf
  have hθ' := T.deriv_θ m hTr θ _ hP dθ hd
  refine ⟨RB.sound_ans _ (nkTry_sound hmon hdeg hsh m E η Pp dθ Nu De N _ r hf T hn hc hk hTr θ
    hθ hgen hθ').2, fun w hw ↦ ?_⟩
  obtain rfl : r = some w := by simpa using hw
  exact nkTry_valid hmon hdeg hsh m E η Pp dθ Nu De N _ w hf T hn hc hk hTr θ hθ hgen hθ'

/-- **Every answer of `nkBody` is correct.** -/
theorem nkBody_sound (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) :
    (nkBody Fc m E oη Pp Nu De N).Sound (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  unfold nkBody
  split_ifs with hshp
  · exact RB.sound_no _ _
  rcases hf : nkFirstG Fc m E oη Pp Nu De N with _ | r
  · exact nkMain_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk Nu De N _
  · obtain ⟨η, rfl, hf'⟩ := nkFirstG_eq m E oη Pp Nu De N r hf
    exact (nkFirst_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen η (hk η rfl) Nu De N r hf').1

/-- **Every antiderivative returned by `nkBody` is valid.** -/
theorem nkBody_valid (oη : Option (LC m)) (hk : ∀ η, oη = some η → ksOf Fc E m = .prim η)
    (Nu De : GPoly (LC (m + 1))) (N : ℕ) :
    (nkBody Fc m E oη Pp Nu De N).Valid T hTr Pp.length θ
      (T.evθ m hTr θ Nu / T.evθ m hTr θ De) := by
  intro w hw
  unfold nkBody at hw
  split_ifs at hw with hshp
  rcases hf : nkFirstG Fc m E oη Pp Nu De N with _ | r
  · rw [hf] at hw
    exact nkMain_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen oη hk Nu De N _ w hw
  · rw [hf] at hw
    obtain ⟨η, rfl, hf'⟩ := nkFirstG_eq m E oη Pp Nu De N r hf
    exact (nkFirst_spec hmon hdeg hsh m E Pp T hn hc hTr θ hθ hgen η (hk η rfl) Nu De N r
      hf').2 w hw

end Tails

/-- What `nk219Core` computes when it answers. -/
lemma nk219Core_inv (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (h : ∀ w, nk219Core Fc m E ps es ds N ≠ .no w) :
    curveShape Fc = true ∧ certC Fc (ksOf Fc E) (lvOf Fc E) (m + 1) = true ∧
    ∃ Pp Nu De,
      allSomeL (ps.map fun e ↦ (comp Fc E.nodesOf (ksOf Fc E) (m + 1) e).bind
        (polyOf Fc m (ksOf Fc E))) = some Pp ∧
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some Nu ∧
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf (ksOf Fc E) (m + 1) e) = some De ∧
      ∃ oη : Option (LC m), (∀ η, oη = some η → ksOf Fc E m = .prim η) ∧
        nk219Core Fc m E ps es ds N = nkBody Fc m E oη Pp Nu De N := by
  unfold nk219Core at h ⊢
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

/-- **Every answer of `nk219Core` is correct.** -/
theorem nk219Core_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (T : MTower Fc (ksOf Fc E) Cc L) (hn : T.n = m + 1) (θ : L)
    (hθ : θ ^ ps.length + ∑ i ∈ Finset.range ps.length,
      evE Fc T E.nodesOf (ps.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ}) :
    (nk219Core Fc m E ps es ds N).Sound
      ((∑ j ∈ Finset.range es.length, evE Fc T E.nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length, evE Fc T E.nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) := by
  classical
  by_cases hno : ∃ w, nk219Core Fc m E ps es ds N = .no w
  · obtain ⟨w, hw⟩ := hno
    rw [hw]
    exact RB.sound_no _ _
  obtain ⟨hsh, hc, Pp, Nu, De, hPp, hNu, hDe, oη, hk, e⟩ := nk219Core_inv m E ps es ds N
    (fun w hw ↦ hno ⟨w, hw⟩)
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [← hNe, ← hDe', e]
  exact nkBody_sound hmon hdeg hsh m E Pp T hn hc hTr θ hθ' hgen oη hk Nu De N

/-- **Every antiderivative returned by `nk219Core` is valid.** -/
theorem nk219Core_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (E : EE) (ps es ds : List EE) (N : ℕ)
    (w : PW m) (hb : nk219Core Fc m E ps es ds N = .ans (some w))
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
  obtain ⟨hsh, hc, Pp, Nu, De, hPp, hNu, hDe, oη, hk, e⟩ := nk219Core_inv m E ps es ds N
    (fun w' hw ↦ by rw [hb] at hw; cases hw)
  have MS := T.mspecs hmon hdeg (lvOf Fc E) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  obtain ⟨hPl, hPe, hNe, hDe'⟩ := nkR_vals m E ps es ds T hTr Pp Nu De hPp hNu hDe θ
  have hθ' : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
    rw [hPl, ← hθ]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
  rw [e] at hb
  obtain ⟨τ, hv, e'⟩ := nkBody_valid hmon hdeg hsh m E Pp T hn hc hTr θ hθ' hgen oη hk Nu De N
    w hb
  refine ⟨hTr, τ, hv, ?_⟩
  rw [← hNe, ← hDe', ← hPl]
  exact e'

/-- **Every decision of `frontNK219` is correct**: for every realization `T` of the compiled
tower (the top generator a logarithm or an exponential) and every root `θ` of `Yⁿ + ∑ aᵢ Yⁱ`
generating `L` over it, the integrand `(∑ⱼ eⱼ θʲ)/(∑ⱼ dⱼ θʲ)` has an elementary integral iff the
decision is `some true`. -/
theorem frontNK219_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ) (b : Bool)
    (hb : (frontNK219 Fc ps es ds N).dec = some b)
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
  unfold frontNK219 at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  rw [RB.dec_up] at hb
  exact nk219Core_sound hmon hdeg m _ ps es ds N T hn θ hθ hgen b hb

/-- **Every antiderivative returned by `frontNK219` is valid.** -/
theorem frontNK219_valid [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (w : PW k') (hb : frontNK219 Fc ps es ds N = .ans (some (.mk k' w)))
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
  unfold frontNK219 at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE ps (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE ps (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hn hgen
  dsimp only at hb
  rcases hr : nk219Core Fc m (nkE ps (es ++ ds)) ps es ds N with o | _ | _ | w0
  · rw [hr] at hb
    rcases o with _ | w'
    · cases hb
    have hb' : NKPW.mk m w' = NKPW.mk k' w := by
      simpa [RB.up] using hb
    cases hb'
    exact nk219Core_valid hmon hdeg _ _ ps es ds N w hr T hn θ hθ hgen
  · rw [hr] at hb; cases hb
  · rw [hr] at hb; cases hb
  · rw [hr] at hb; cases hb

/-- **Every decision of `frontNK219` over the line of the CLI is correct.** -/
theorem frontNK219Line_sound (ps es ds : List EE) (N : ℕ) (b : Bool)
    (hb : (frontNK219 nkLine ps es ds N).dec = some b)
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
  frontNK219_sound (lineC_monic _) (lineC_deg _) ps es ds N b hb T hn θ hθ hgen

/-- **Every antiderivative returned by `frontNK219` over the line of the CLI is valid.** -/
theorem frontNK219Line_valid (ps es ds : List EE) (N : ℕ)
    (k' : ℕ) (w : PW k') (hb : frontNK219 nkLine ps es ds N = .ans (some (.mk k' w)))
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
  frontNK219_valid (lineC_monic _) (lineC_deg _) ps es ds N k' w hb T hn θ hθ hgen

section Show

variable (Fc : BPoly ℚ)

/-- **An answer of a193's kind as strings** (the rendering of `frontNKLogPShow`): the tower, the
pieces of the trace part, the exact part `∑ Yₖ θᵏ`, the logarithms and the polar parts. -/
def nkPWShow (ps es ds : List EE) (N : ℕ) : Option NKPW → List String
  | none => ["not elementary"]
  | some (.mk m w) =>
      let E := nkE ps (es ++ ds)
      "elementary; tower:" :: nodesRender E ++
      "antiderivative of the trace part = sum of the pieces:" ::
        ADW.render Fc (ksOf Fc E) N (m + 1) w.wτ ++
      ["exact part: " ++ joinSum ((List.range ps.length).filterMap fun k ↦
        if (MOr Fc (ksOf Fc E) (m + 1)).isZero
          (w.wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) then none
        else some ("(" ++ showLC Fc (ksOf Fc E) (m + 1)
          (w.wt.2.getD k (MOr Fc (ksOf Fc E) (m + 1)).zero) ++ ") theta^" ++ toString k))] ++
      (w.logs.map fun cU ↦ "logarithmic part: (" ++ toString cU.1 ++ ")*log(" ++
        showθP Fc (ksOf Fc E) m cU.2 ++ ")") ++
      (w.ders.map fun W ↦ "polar part: (" ++ showθP Fc (ksOf Fc E) m W.1 ++ ")/(" ++
        showθP Fc (ksOf Fc E) m W.2 ++ ")")

end Show

end Curves.MT.Front
