import RischTragerBronstein.Mixed.NKNormalDec253
import RischTragerBronstein.Mixed.FrontNKC253

/-!
# (a253) The three-stage search answers at every bound on smooth constant curves of the shape

`searchTREP253_normal`: on the class of `preTRE_complete_nk` (a constant curve over an
exponential of the shapes `nkShape`, `nkShape0`, with `U F₀ + V ∂F₀/∂Y = tᵏ S₁`, `S₁` squarefree,
`S₁(0) ≠ 0`), the search `searchTREP253` of the front end `frontNKExpC253`, run with the
candidates `preTRE` at its second stage (as the front end does), **answers at every bound `B`**,
whatever the rows and the grouped candidates of its first stage: the enumeration `searchTRE` is
never needed there. (The first stage, on the fast rows, has no completeness statement: its
reduction of the rows is checked by its values, not predicted.)

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Polynomial IntermediateField Differential

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **`searchTREP253` with the candidates `preTRE` answers at every bound** (see the header). -/
theorem searchTREP253_normal (m : ℕ) (h1 : T.Tr (m + 1)) (hm : m < T.n) {a : LC m}
    (hk : ks m = .exp a) (htr : Transcendental (T.F m) (T.ts m))
    (rdeD : LC m → List (LC m) → List (List ℚ × LC m))
    (hb0 : (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) ≠ 0)
    (Pp : List (GPoly (LC m))) (hsh : nkShape Fc ks m Pp = true)
    (hsh0 : nkShape0 Fc ks m Pp = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0)
    (F0 : ℚ[X][X]) (hF0 : F0.Monic) (hlen : Pp.length = F0.natDegree)
    (hcoef : ∀ i < Pp.length, T.evP m (Pp.getD i []) = aeval (T.ts m) (F0.coeff i))
    (U V : ℚ[X][X]) (k : ℕ) (S1 : ℚ[X]) (hS1 : S1.coeff 0 ≠ 0) (hS1sq : Squarefree S1)
    (hUV : U * F0 + V * derivative F0 = C (X ^ k * S1))
    (f : List (LC (m + 1))) (tb : Option (List (GPoly (LC (m + 1))))) (preG : PreG253 m)
    (B : ℕ) :
    (searchTREP253 Fc ks m a rdeD (nkPC Fc ks m Pp) f tb preG (preTRE Fc ks m Pp) B).isSome := by
  obtain ⟨c, hc, hex⟩ := T.preTRE_complete_nk m h1 hm hk htr rdeD hb0 Pp hsh hsh0 θ hθ F0 hF0 hlen
    hcoef U V k S1 hS1 hS1sq hUV f
  exact searchTREP253_of_pre Fc ks m a rdeD (nkPC Fc ks m Pp) f tb preG (preTRE Fc ks m Pp) c hc
    hex B

end MTower

end Curves.MT
