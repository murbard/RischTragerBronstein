# Schanuel's theorem: the project's one axiom (a148, 2026-12-17)

## What is admitted
`RischTragerBronstein/Transcendence/Schanuel.lean`: `RTB.Schanuel.Statement` is
`Schanuel.Conjecture` of openai/math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
`lean/OAI/NumberTheory/Transcendence/Schanuel/Statement.lean`) word for word, with the same two
imports; `axiom RTB.Schanuel.schanuel : Statement` stands for
`OAI.NumberTheory.Transcendence.schanuel` (Mathlib d13f23b7, Lean v4.34.1; verified by
A. Sutherland, https://math.mit.edu/~drew/schanuel/, 2026-12-14). The only change: `noncomputable`
on the `def` (the Lean compiler rejects a `def` that mentions `Complex.instField`; the type and the
value are unchanged). `#print RTB.Schanuel.Statement` on our pin (Mathlib 5ed29652, Lean v4.34.0):
`∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z → ↑n ≤ Algebra.trdeg ℚ
↥(IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))`.
No other axiom anywhere (`grep -rn "^axiom "`: this file only). Not imported by `CLI/Parse.lean`
or by any decider: the deciders keep their hypotheses as arguments; the axiom is used only to
prove those hypotheses for the real functions.

## The route from the axiom (`Transcendence/SchanuelLog.lean`)
* Work inside `K = ℚ(z, exp z)` as a type (`SF z`). `isAlgebraic_of_gens`: if every generator is
  algebraic over `ℚ(s)` (`s ⊆ K`) then `K` is algebraic over `Algebra.adjoin ℚ s`
  (`IntermediateField.isAlgebraic_adjoin_iff_top`, then `algebraicClosure` of `ℚ(s)` in `K`,
  restricted to `ℚ`, mapped to `ℂ`, contains the generators, hence all of `K`).
* `algebraicIndependent_of_gens`: when each generator is algebraic over `ℚ` or one of `y₁ … yₙ`,
  the `yᵢ` form a transcendence basis (`isTranscendenceBasis_of_le_trdeg_of_finite` with
  `#Fin n = n ≤ trdeg`), so they are algebraically independent; mapped to `ℂ` by `K.val`.
  Corollaries: `algebraicIndependent_of_isAlgebraic_exp` (`y = z`), `lindemannWeierstrass`
  (`y = exp z`), `transcendental_of_exp`, `transcendental_exp` (Hermite–Lindemann),
  `transcendental_complex_log`, `transcendental_exp_I_mul`, `transcendental_cos` (via
  `μ² − 2 cos h μ + 1 = 0` over `ℚ(cos h)`).
* `linearIndependent_real_log` (no axiom): clear denominators, `∏ cᵢ^{kᵢ} = 1`.
  `algebraicIndependent_real_log` (through `ofReal`), `algebraicIndependent_real_log₂`,
  `transcendental_div_of_algebraicIndependent` (no axiom), `transcendental_log_div`
  (Gelfond–Schneider for logarithms of rationals), `transcendental_real_log`,
  `transcendental_real_log'` (`c ≠ 0, ±1`).

## The named hypotheses in the real model (`Mixed/SchanuelReal.lean`)
Any field `E` with `[Algebra ℝ E]`, the constant logarithm nodes valued `algebraMap ℝ E (Real.log c)`:
`logQ_real` (`LogQ`), `logRel_real` (`LogRel`), `logRelGS_real` (`LogRelGS`), `realizes_log_real`
(fifth clause of `Realizes`; needs `c ≠ 0, −1`: `Real.log (−1) = 0`, so the clause is false for
`log(−1)` in the real model), `lam2_transc_real` / `lam2_embed_real` (`ℚ(M)(L)` embeds,
`L ↦ log c₁`, `M ↦ log c₂`), `logLin_real` (no axiom). Through any `f : ℂ →+* F`:
`mu_transc_of_algebraic` (`UOKS`: `exp(i h)`, `exp h` transcendental; `cos h` transcendental, the
hypothesis of `tDecideSA`/`tDecideSN`), `muIndep_of_algebraic` (`MuIndep`).

## Not done
* `ExpConstRel` (`daDecideH`): its relation part is a statement about the functions, the
  transcendence of `κ = exp(c₀)` follows from `transcendental_exp` but the Prop is not wired.
* The `W ≠ 0` hypotheses (full Lindemann–Weierstrass: linear independence over `ℚ̄` of `e^{βⱼ}`
  for distinct algebraic `βⱼ`): derivable from Schanuel (algebraic independence of `exp` of a
  `ℚ`-basis, distinct monomials), not done; their certificate lines are unchanged.
* No decider was changed: the theorems of the deciders still take the hypotheses as arguments; a
  composed "decides the real functions" theorem (instantiating, e.g., `cxDecide_spec` with
  `realizes_log_real`) needs the remaining `Realizes` clauses for real functions and was not done.
