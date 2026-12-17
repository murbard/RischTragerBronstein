import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Schanuel's theorem (the project's single admitted axiom)

**Provenance.** Schanuel's conjecture was proved in Lean 4 / Mathlib in the repository
`openai/math` (https://github.com/openai/math), commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, module `OAI.NumberTheory.Transcendence.Schanuel`,
theorem `OAI.NumberTheory.Transcendence.schanuel` (statement in
`lean/OAI/NumberTheory/Transcendence/Schanuel/Statement.lean`, `Schanuel.Conjecture`), built on
Mathlib `d13f23b7` with Lean `v4.34.1`. The build and the kernel replays were checked
independently by Andrew Sutherland, https://math.mit.edu/~drew/schanuel/ (last updated
2026-12-14); `#print axioms` there: `propext`, `Classical.choice`, `Quot.sound`.

Importing that repository (5,984 modules, 1.4M lines) is not worth it here, so the proved
statement is admitted **verbatim** as one `axiom` (decided by the user, 2026-12-17). It is the
only axiom of the project: no other statement is admitted anywhere, no `sorry`, no
`native_decide`. `#print axioms` lists `RTB.Schanuel.schanuel` for exactly the theorems that use
it (those of `Transcendence/SchanuelLog.lean` and `Mixed/SchanuelReal.lean`; no decider of the
tool depends on it: their theorems keep the hypotheses as arguments).

`Statement` is `Schanuel.Conjecture` of `openai/math` word for word; its imports are those of the
statement file there (`Mathlib.Analysis.Complex.Exponential`,
`Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis`). It is marked `noncomputable`
because the Lean compiler rejects a `def` mentioning `Complex.instField` (its type and value are
unchanged; `#print RTB.Schanuel.Statement` shows the statement). Our Mathlib pin (`5ed29652`,
Lean `v4.34.0`) has the same `Algebra.trdeg`, `IntermediateField.adjoin`, `Complex.exp`.

**Consequences** (from the axiom and the three standard axioms): `Transcendence/SchanuelLog.lean`
(algebraic independence of `ℚ`-linearly independent `zᵢ` with algebraic `exp zᵢ`,
Lindemann–Weierstrass, Hermite–Lindemann, transcendence and algebraic independence of the
logarithms of multiplicatively independent positive rationals, Gelfond–Schneider for their
ratios) and `Mixed/SchanuelReal.lean` (the named hypotheses of the tool, `LogQ`, `LogRel`,
`LogRelGS`, the logarithm clause of `Realizes`, the two constants of `lam2Decide`, `UOKS`,
`MuIndep`, hold for the real logarithm and the complex exponential).
-/

namespace RTB.Schanuel

/-- **Schanuel's statement**, verbatim from `openai/math` (`Schanuel.Conjecture`): for
`ℚ`-linearly independent complex numbers `z₁, …, zₙ`, the field
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`. -/
noncomputable def Statement : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- **Schanuel's theorem**, proved in `openai/math` as `OAI.NumberTheory.Transcendence.schanuel`
(commit `0a7d702b`, verified at https://math.mit.edu/~drew/schanuel/); admitted here, the
project's only axiom. -/
axiom schanuel : Statement

end RTB.Schanuel
