import RischTragerBronstein.Mixed.ThetaTower233
import RischTragerBronstein.Mixed.ExactRead223
import RischTragerBronstein.Mixed.FrontIntegrate

/-!
# (a233) The decision in `θ` on a `where` curve of degree one in its exponential

`frontThG disp cs es ds N` — for the curve `∑ cᵢ Yⁱ = 0` (its coefficients as typed, expressions
over a tower whose top generator is an exponential `t`, the curve of degree at most one in `t`
with the coefficient of `t` free of `Y`) and the integrand `(∑ eⱼ θʲ)/(∑ dⱼ θʲ)`, a polynomial in
`θ` over the field below `t` once `t = P(θ)` is substituted: the decision `thT`
(`Mixed/ThetaTower233.lean`) and `elMWFR` on the remaining term `r` without `θ`.

* `(true, _)`: `f = (W(θ))′ + r` and `∫ r` is elementary in the tower;
* `(false, _)`: only with the gate `thIrr` (a single place above `t = 0`, proved for
  `P = κ (α(Y) + c + d·x)` over a line): no Liouville form.

**`frontThG_sound`**: in every realization of the compiled tower, for every root `θ` of the curve
generating the field, `∫ (∑ eⱼ θʲ)/(∑ dⱼ θʲ)` is elementary iff the answer is `true`.
`disp` (what is printed) is a parameter: the statement holds for every `disp`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

universe u

namespace Front

open Curves Curves.LT Curves.MT CPoly Sup

variable (Fc : BPoly ℚ)

/-- **The decision in `θ` on a curve of degree one in its exponential** (`disp`: what is shown of
the polynomial part `W` and of the witness of `∫ r`). -/
def frontThG {β : Type} (disp : (m : ℕ) → (K : (m : ℕ) → KindC m) → GPoly (LC m) →
    Option (ADW (m + 1)) → β) (cs es ds : List EE) (N : ℕ) : Option (Bool × β) :=
  let E := nkE cs (es ++ ds)
  match E.nodesOf.length with
  | 0 => none
  | m + 1 =>
    let K := ksOf Fc E
    if !(curveShape Fc && certC Fc K (lvOf Fc E) (m + 1)) then none else
    match allSomeL (cs.map fun e ↦ (comp Fc E.nodesOf K (m + 1) e).bind (polyOf Fc m K)),
      allSomeL (es.map fun e ↦ comp Fc E.nodesOf K (m + 1) e),
      allSomeL (ds.map fun e ↦ comp Fc E.nodesOf K (m + 1) e) with
    | some Pp, some Nu, some De =>
      match thT Fc K (lvOf Fc E) m Pp Nu De with
      | some (W, none) => if thIrr Fc K m Pp then some (false, disp m K W none) else none
      | some (W, some r) =>
        match elMWFR Fc K (lvOf Fc E) (m + 1) ([r], [(MOr Fc K m).one]) N with
        | some (some w) => some (true, disp m K W (some w))
        | some none => if thIrr Fc K m Pp then some (false, disp m K W none) else none
        | none => none
      | none => none
    | _, _, _ => none

/-- The polynomial part `W(y)`, as text. -/
def thShowW (K : (m : ℕ) → KindC m) (m : ℕ) (W : GPoly (LC m)) : String :=
  joinSum ((List.range W.length).filterMap fun i ↦
    let a := W.getD i (MO Fc K m).zero
    if (MO Fc K m).isZero a then none
    else some (monoStr ("(" ++ showLC Fc K m a ++ ")") "y" i))

/-- What the command line shows: `W(y)` and the pieces of `∫ r`. -/
def thDisp (N : ℕ) (m : ℕ) (K : (m : ℕ) → KindC m) (W : GPoly (LC m))
    (w : Option (ADW (m + 1))) : List String :=
  thShowW Fc K m W :: (match w with
    | some w => ADW.render Fc K N (m + 1) w
    | none => [])

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`frontThG` decides**: in every realization `T` of the compiled tower, for every root `θ` of
`∑ cᵢ Yⁱ` generating the field over the tower, the integrand has an elementary integral iff the
answer is `true`. -/
theorem frontThG_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) {β : Type}
    (disp : (m : ℕ) → (K : (m : ℕ) → KindC m) → GPoly (LC m) → Option (ADW (m + 1)) → β)
    (cs es ds : List EE) (N : ℕ) (b : Bool) (x : β)
    (hb : frontThG Fc disp cs es ds N = some (b, x))
    (T : MTower Fc (ksOf Fc (nkE cs (es ++ ds))) Cc L)
    (hnn : T.n = (nkE cs (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : ∑ i ∈ Finset.range cs.length,
      evE Fc T (nkE cs (es ++ ds)).nodesOf (cs.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin
      (T.F (nkE cs (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE Fc T (nkE cs (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE Fc T (nkE cs (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔ b = true := by
  classical
  unfold frontThG at hb
  dsimp only at hb
  obtain ⟨m, hlen⟩ : ∃ m, (nkE cs (es ++ ds)).nodesOf.length = m + 1 := by
    rcases h0 : (nkE cs (es ++ ds)).nodesOf.length with _ | m
    · rw [h0] at hb; cases hb
    · exact ⟨m, rfl⟩
  rw [hlen] at hb hnn hgen
  dsimp only at hb
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc (nkE cs (es ++ ds))) (lvOf Fc (nkE cs (es ++ ds))) (m + 1)) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hcs)] at hb; cases hb
  rw [if_neg (by rw [hcs]; decide)] at hb
  obtain ⟨hsh, hc⟩ := Bool.and_eq_true_iff.mp hcs
  have MS := T.mspecs hmon hdeg (lvOf Fc (nkE cs (es ++ ds))) (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  split at hb
  · rename_i Pp Nu De hPp hNu hDe
    obtain ⟨hPl, hPe, hNe, hDe'⟩ :=
      nkR_vals m (nkE cs (es ++ ds)) cs es ds T hTr Pp Nu De hPp hNu hDe θ
    have hθ' : ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0 := by
      rw [hPl, ← hθ]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hPe i (Finset.mem_range.mp hi)]
    rw [← hNe, ← hDe']
    split at hb
    · rename_i W hT
      split_ifs at hb with hI
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        simp only [Bool.false_eq_true, iff_false]
        exact T.thT_not hmon hdeg m hnn hc Pp hI θ hθ' hgen Nu De hTr W hT
    · rename_i W r hT
      split at hb
      · rename_i w hw
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        simp only [iff_true]
        exact T.thT_pos hmon hdeg hsh m hnn hc Pp θ hθ' hgen Nu De hTr W r hT N w hw
      · rename_i hw
        split_ifs at hb with hI
        · simp only [Option.some.injEq, Prod.mk.injEq] at hb
          rw [← hb.1]
          simp only [Bool.false_eq_true, iff_false]
          intro hf
          have := (T.thT_decides hmon hdeg hsh m hnn hc Pp hI θ hθ' hgen Nu De hTr W r hT N none
            hw).mp hf
          simp at this
      · cases hb
    · cases hb
  · cases hb

/-- `frontThG` over the line of the command line (`nkLine`). -/
theorem frontThGLine_sound {β : Type}
    (disp : (m : ℕ) → (K : (m : ℕ) → KindC m) → GPoly (LC m) → Option (ADW (m + 1)) → β)
    (cs es ds : List EE) (N : ℕ) (b : Bool) (x : β)
    (hb : frontThG nkLine disp cs es ds N = some (b, x))
    (T : MTower nkLine (ksOf nkLine (nkE cs (es ++ ds))) Cc L)
    (hnn : T.n = (nkE cs (es ++ ds)).nodesOf.length) (θ : L)
    (hθ : ∑ i ∈ Finset.range cs.length,
      evE nkLine T (nkE cs (es ++ ds)).nodesOf (cs.getD i (EE.cst 0)) * θ ^ i = 0)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin
      (T.F (nkE cs (es ++ ds)).nodesOf.length) {θ}) :
    HasElementaryIntegral
      ((∑ j ∈ Finset.range es.length,
          evE nkLine T (nkE cs (es ++ ds)).nodesOf (es.getD j (EE.cst 0)) * θ ^ j) /
        (∑ j ∈ Finset.range ds.length,
          evE nkLine T (nkE cs (es ++ ds)).nodesOf (ds.getD j (EE.cst 0)) * θ ^ j)) ↔
      b = true :=
  frontThG_sound (lineC_monic _) (lineC_deg _) disp cs es ds N b x hb T hnn θ hθ hgen

end Front

end Curves.MT
