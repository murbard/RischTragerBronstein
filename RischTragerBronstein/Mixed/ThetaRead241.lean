import RischTragerBronstein.Mixed.ThetaTower241
import RischTragerBronstein.Mixed.ThetaRead233

/-!
# (a241) The decision in `θ` on a `where` curve `exp(a) = p ∏ (y − a_j)^{μ_j}`

`frontThM disp cs es ds rs N` — for the curve `∑ cᵢ Yⁱ = 0` (its coefficients as typed, over a
tower whose top generator is an exponential `t`, of degree at most one in `t` with the
coefficient of `t` free of `Y`), the integrand `(∑ eⱼ θʲ)/(∑ dⱼ θʲ)`, a polynomial in `θ` over
the field below `t`, and proposed roots `rs` (expressions with their multiplicities) of
`P = −A₀/c₁` in the field below `t`: the decision `thTM` (`Mixed/ThetaTower241.lean`) and
`elMWFR` on the remaining term `ρ` without `θ`.

**`frontThM_sound`**: in every realization of the compiled tower, for every root `θ` of the
curve generating the field, `∫ (∑ eⱼ θʲ)/(∑ dⱼ θʲ)` is elementary iff the answer is `true`.
The roots are not trusted (`T241.mGate` checks the factorization of `P`); `disp` is a parameter.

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

/-- The proposed roots, compiled in the field below the top generator (not trusted). -/
def thRoots (E : EE) (m : ℕ) (rs : List (EE × ℕ)) : List (LC m × ℕ) :=
  rs.filterMap fun r ↦
    ((comp Fc E.nodesOf (ksOf Fc E) (m + 1) r.1).bind (polyOf Fc m (ksOf Fc E))).map fun p ↦
      (p.getD 0 (MOr Fc (ksOf Fc E) m).zero, r.2)

/-- **The decision in `θ` on a curve `exp(a) = p ∏ (Y − a_j)^{μ_j}`** (`disp`: what is shown of
the polynomial part `W`, of the constants `γ_j` and of the witness of `∫ ρ`). -/
def frontThM {β : Type} (disp : (m : ℕ) → (K : (m : ℕ) → KindC m) → GPoly (LC m) →
    List (LC m) → Option (ADW (m + 1)) → β) (cs es ds : List EE) (rs : List (EE × ℕ)) (N : ℕ) :
    Option (Bool × β) :=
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
      match thTM Fc K (lvOf Fc E) m Pp Nu De (thRoots Fc E m rs) with
      | some (W, none) => some (false, disp m K W [] none)
      | some (W, some (r, gs)) =>
        match elMWFR Fc K (lvOf Fc E) (m + 1) ([r], [(MOr Fc K m).one]) N with
        | some (some w) => some (true, disp m K W gs (some w))
        | some none => some (false, disp m K W gs none)
        | none => none
      | none => none
    | _, _, _ => none

/-- What the command line shows: `W(y)`, the constants `γ_j` and the pieces of `∫ ρ`. -/
def thDispM (N : ℕ) (m : ℕ) (K : (m : ℕ) → KindC m) (W : GPoly (LC m)) (gs : List (LC m))
    (w : Option (ADW (m + 1))) : List String × List String × List String :=
  ([thShowW Fc K m W], gs.map (showLC Fc K m), match w with
    | some w => ADW.render Fc K N (m + 1) w
    | none => [])

variable {Fc} {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`frontThM` decides**: in every realization `T` of the compiled tower, for every root `θ` of
`∑ cᵢ Yⁱ` generating the field over the tower, the integrand has an elementary integral iff the
answer is `true`. -/
theorem frontThM_sound [Fact (Irreducible (toPoly (fKc Fc)))] (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) {β : Type}
    (disp : (m : ℕ) → (K : (m : ℕ) → KindC m) → GPoly (LC m) → List (LC m) →
      Option (ADW (m + 1)) → β)
    (cs es ds : List EE) (rs : List (EE × ℕ)) (N : ℕ) (b : Bool) (x : β)
    (hb : frontThM Fc disp cs es ds rs N = some (b, x))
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
  unfold frontThM at hb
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
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      simp only [Bool.false_eq_true, iff_false]
      exact T.thTM_not hmon hdeg m hnn hc Pp θ hθ' hgen Nu De _ hTr W hT
    · rename_i W r gs hT
      split at hb
      · rename_i w hw
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        simp only [iff_true]
        exact (T.thTM_decides hmon hdeg hsh m hnn hc Pp θ hθ' hgen Nu De _ hTr W r gs hT N
          (some w) hw).mpr rfl
      · rename_i hw
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        simp only [Bool.false_eq_true, iff_false]
        intro hf
        have := (T.thTM_decides hmon hdeg hsh m hnn hc Pp θ hθ' hgen Nu De _ hTr W r gs hT N none
          hw).mp hf
        simp at this
      · cases hb
    · cases hb
  · cases hb

/-- `frontThM` over the line of the command line (`nkLine`). -/
theorem frontThMLine_sound {β : Type}
    (disp : (m : ℕ) → (K : (m : ℕ) → KindC m) → GPoly (LC m) → List (LC m) →
      Option (ADW (m + 1)) → β)
    (cs es ds : List EE) (rs : List (EE × ℕ)) (N : ℕ) (b : Bool) (x : β)
    (hb : frontThM nkLine disp cs es ds rs N = some (b, x))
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
  frontThM_sound (lineC_monic _) (lineC_deg _) disp cs es ds rs N b x hb T hnn θ hθ hgen

end Front

end Curves.MT
