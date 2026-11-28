import RischTragerBronstein.Mixed.KumCert
import RischTragerBronstein.Mixed.FrontNatural

/-!
# One total decision for expressions in `x`, at most one radical, `exp` and `log`

`Base` is the line or a radical curve `yⁿ = p(x)`. For an expression `e` over the base whose
tower passes the decidable check `Base.ok` (over the line: `frontOK`; over a radical curve:
`kumOK` — `n ≥ 1`, `p` squarefree of positive degree — and `frontOKc`), **`exprDecide`** is a
Boolean:

* over the line, the total integrator `integrateTF` (`some` or `none`);
* over a radical curve, `kumDecideTotal`: the certificates first, then the total integrator
  `integrateKum`.

**`exprDecide_spec`**: in every realization of the tower of `e` over the base generating its
field, `exprDecide … = true` iff the value of `e` has an elementary integral. A total function
and an iff: no bound, no `none`, for any list of certificates.

`integrateTF_elementary`: the answer `some w` of the fast integrator over the line means
elementary, in every realization (the statement that `FrontNatural.lean` has for the natural
semantics).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`some w` means elementary**, for the fast total integrator over the line. -/
theorem integrateTF_elementary {c0 : CPoly ℚ} (e : EE) (h : frontOK c0 e = true)
    (w : ADW e.nodesOf.length) (hw : integrateTF c0 e h = some w)
    (T : MTower (lineC c0) (ksOf (lineC c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE (lineC c0) T e.nodesOf e) := by
  have he := integrateTF_eq c0 e h
  rw [hw] at he
  have hok := h
  simp only [frontOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hsh, hc⟩, -⟩ := hok
  unfold frontIntegrateF at he
  rw [if_pos (by rw [hsh, hc]; rfl)] at he
  obtain ⟨q', hq', hw'⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨N', hN'⟩ := elMWF_elMW
    (fun hl q0 ↦ elM_line (lineC_monic c0) (lineC_deg c0) hsh T e.nodesOf.length hc hl q0)
    e.nodesOf.length q' _ _ hw'
  have h1 := elMW_isSome (lineC c0) (ksOf (lineC c0) e) (lvOf (lineC c0) e) e.nodesOf.length q' N'
  rw [hN'] at h1
  have h2 := (elM_sound (lineC_monic c0) (lineC_deg c0) hsh T e.nodesOf.length hn hc hgen q' N'
    true h1.symm).1
  have hTr : T.Tr e.nodesOf.length :=
    (T.mspecs (lineC_monic c0) (lineC_deg c0) (lvOf (lineC c0) e) e.nodesOf.length (by omega)
      hc).hyp.tr
  rw [← comp_spec (lineC c0) T e.nodesOf e.nodesOf.length hTr e q' hq']
  exact h2.mpr rfl

/-- The base of an expression: the line `y = −c₀(x)`, or a radical curve `yⁿ = p(x)`. -/
inductive Base
  | line
  | rad (n : ℕ) (p : CPoly ℚ)

/-- The curve of a base. -/
def Base.curve (c0 : CPoly ℚ) : Base → BPoly ℚ
  | .line => lineC c0
  | .rad n p => kumC n p

/-- The decidable conditions: the base is admissible and the tower of `e` is certified
independent. -/
def Base.ok (c0 : CPoly ℚ) : Base → EE → Bool
  | .line, e => frontOK c0 e
  | .rad n p, e => kumOK n p && frontOKc (kumC n p) e

/-- **The total decision.** -/
def exprDecide (c0 : CPoly ℚ) (cs : List KumCert) : (b : Base) → (e : EE) →
    b.ok c0 e = true → Bool
  | .line, e, h => (integrateTF c0 e h).isSome
  | .rad n p, e, h =>
    kumDecideTotal cs n p (by rw [Base.ok, Bool.and_eq_true] at h; exact h.1) e
      (by rw [Base.ok, Bool.and_eq_true] at h; exact h.2)

/-- **One function, one theorem**: `exprDecide … = true` iff the value of `e` has an
elementary integral, in every realization of the tower of `e` over the base generating its
field. -/
theorem exprDecide_spec (c0 : CPoly ℚ) (cs : List KumCert) (b : Base) (e : EE)
    (h : b.ok c0 e = true)
    (T : MTower (b.curve c0) (ksOf (b.curve c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    exprDecide c0 cs b e h = true ↔
      HasElementaryIntegral (evE (b.curve c0) T e.nodesOf e) := by
  cases b with
  | line =>
    change (integrateTF c0 e h).isSome = true ↔ _
    rcases hw : integrateTF c0 e h with _ | w
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact integrateTF_none e h hw T hn hgen
    · simp only [Option.isSome_some, true_iff]
      exact integrateTF_elementary e h w hw T hn hgen
  | rad n p => exact kumDecideTotal_spec cs n p _ e _ T hn hgen

end Curves.MT.Front
