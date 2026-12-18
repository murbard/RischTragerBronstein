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

## a150 (2026-12-17): Lindemann–Weierstrass, the real model, `W ≠ 0` and `ExpConstRel`

### Lindemann–Weierstrass, linear form (`Transcendence/LindemannLinear.lean`)
`RTB.Schanuel.lindemannWeierstrass_linear`: for distinct algebraic `β₁, …, βₙ` and algebraic
`a₁, …, aₙ`, `∑ aⱼ e^{βⱼ} = 0` forces every `aⱼ = 0`. `lindemannWeierstrass_ne_zero` is the
"not all zero, so the sum is nonzero" form. Proof:

1. Take a `ℚ`-basis `b` of `span_ℚ {βⱼ}` and a common denominator `D`, and set `γ = b/D`. Then
   `βⱼ = ∑ kⱼₗ γₗ` with `kⱼₗ ∈ ℤ` (`int_coord`).
2. The `e^{γₗ}` are algebraically independent over `ℚ` (`lindemannWeierstrass` of
   `SchanuelLog`), hence over `ℚ̄ = algebraicClosure ℚ ℂ` (`AlgebraicIndependent.algebraicClosure`).
3. Multiply by `∏ e^{N γₗ}`. The sum becomes the value of an `MvPolynomial` over `ℚ̄` on the
   pairwise distinct monomials `X^{kⱼ + N}`, so every coefficient is zero.

### The germ field (`Transcendence/GermField.lean`, no axiom)
* `RTB.Germ.Mer z₀`: the germs at `𝓝[≠] z₀` of functions meromorphic at `z₀`. It is a field
  (the inverse is the pointwise inverse), with derivation `deriv` (`deriv_congr` on eventually
  equal functions).
* Its constants are `ℂ` (`const_of_deriv_eq_zero`: the punctured disc is preconnected, as the
  image of `Ioo × univ` under the polar map).
* `DS T` is the differential closure of a set `T` (the least intermediate field closed under `′`).
  It equals `adjoin ℂ T` when the derivatives of `T` are in that adjoin (`DS_eq_adjoin`).
* `DF T` is the differential field, with `DF_const` and `DF_gen`.

### The real model (`Mixed/RealModel.lean`, namespace `Uni.RM`)
* `fv ov e`: the complex function of `e`. `ov` gives constant values to placeholder exponential
  nodes.
* `Good z₀ ov e`: the conditions listed in the README paragraph.
* `RF z₀ ov e = DF (T z₀ ov e)`, where `T` is the set of `z` and the germs of the nodes.
* `realizes_R` and `gen_R` prove all five clauses of `Realizes` and `Gen`. The fifth clause uses
  `transcendental_complex_log`. The derivative of an `arctan` uses the formula
  `arctan w = −i/2 · log((1 + iw)/(1 − iw))`, whence the slit-plane condition.
* Composed theorems, each "`ans = true ↔ HasElementaryIntegral (gR z₀ ov e)`":
  * `uok_real` (any `UOK` decider) and `uDecideS_real`.
  * `uoks_real` (the `μ` node set to a transcendental constant) and `uoks2_real` (`exp(α₀)`,
    `exp(α₁)` with `α` algebraic and `ℚ`-linearly independent, via `muIndep_of_algebraic`).
  * `daDecideH_real`, which takes `c₀ ≠ 0` and no placeholder. Its `ExpConstRel` comes from
    `expConstRel_R`: `κ = exp(c₀)` is transcendental by `transcendental_exp`, and
    `p a − q b = m c₀` gives `exp(a)^p = κ^m exp(b)^q` pointwise.
* `rv` and `fv_ofReal`: on a real interval where the arguments are positive, `fv` is the real
  function (`Real.log`, `Real.arctan`, `rpow`).

### `W ≠ 0` (`Mixed/LWCheck.lean`, namespace `Uni.LW`)
* `nf look w`: the normal form `∑ (a + b j) e^{h_r + j h_i} ∏ u_p^{v_p}` (`Tm`), with `j = ±i`.
  Products are expanded. An inverse is taken of a single term only. `κ` is the term `j`, and the
  other nodes go through the table `look`.
* `nf_sound` (no axiom): the value under `ρ'` is `φ` of the normal form's value, for any ring
  hom `φ`.
* `lwOK`: the terms share one monomial, and the terms are merged by their constant exponent
  (`merge`, keys `Nodup`); one merged coefficient is nonzero. `lw_ne` then gives a nonzero value,
  by `lindemannWeierstrass_ne_zero` (the `βₖ = h_r + j h_i` are distinct because `j ∉ ℝ`).
* `lookR` handles `runRealK`:
  * `exp(i·0) = 1`;
  * `exp(p)` for a node of `e` with `p = polyQ a` a polynomial (rational constants may be
    inverted) is `e^{p − p_k} u_k`, where `u_k` is the pivot of its class (`pivots`, checked by
    `pvOK`), or `e^p` when `p` is constant (`ρR_expC`, `ρR_expR` in the germ field).
* `runRealK_real`: in the germ field, `i = φ(±I)`. An answer `some r` of `runRealK D`, `D`
  `UOKN`, with `lwChk e w` for `r = some w`, means that `e(z)` has no elementary integral.
* CLI: the `sumXK` and `sumXMK` routes run `lwChk` and print `lwText` (naming `runRealK_real`).
  Otherwise they keep the hypothesis line. Of the 29 new vectors, 21 discharge `W ≠ 0`.

### Sines and cosines (`tokn_real`)
* The model is `eT bs e = shadow + ∑ τ(bⱼ)`, with `κ ↦ I` (`fv_kap`: `(−1)^{1/2} = I`),
  `sinG = (τ − τ⁻¹)/(2I)` and `cosG = (τ + τ⁻¹)/2`.
* `hS`, `hCd` and `hSC` are algebra: `τ′ = I b′ τ` and `(τ⁻¹)′ = −I b′ τ⁻¹`.
* Generation: `κ` is the constant `I`, and `τⱼ = cosG + I sinG`.
* `W`: `i = φ(±I)`. `C + jS` is `τ` or `τ⁻¹`, and `lookT` reads `exp(i b)`, for `b = bₘ` with
  polynomial value `B`, as `e^{j(B − B_k)} (C_k + j S_k)`.
* CLI: `trigPK` (`tDecideXPCKM`, `tDecideXLCKM`) runs `lwChkT` and prints `lwTextT`.

### Not done (a150)
* `W ≠ 0` for `trigDepK_spec` (dependent exponentials in the arguments, `cos(eˣ) + cos(eˣ + 1)`)
  and for the `multiK` trigonometric rules. The model of `tokn_real` should extend: the
  arguments are no longer polynomials, so the table needs the classes of `b` up to constants for
  `b` in `ℚ(x)[exp nodes]`.
* `RealizesF` and the composed theorems for the trigonometric deciders.
* `TrigMu2` speed (task 3). The route is wired (`a144Mu2Text`, after `a144ExpMuText`).
  `sin(x+1)cos(x+√2)/(2+cos x)` gives E in 30 s and `exp(sin(x+1))cos(x+√2)` gives N in 26 s;
  `tan(x+1)tan(x+√2)` stays outside the class (the gate `a133InvExp > 1`).
  * Profile: 92% of the samples are in `GenAnti.ME.comp` of `Tower.decide3`, which does
    unreduced monomial arithmetic at levels 2 and 3 over `ℚ(i)(μ₁)(μ₂)`.
  * The translation `x ↦ x − h` gives one offset, and the existing `a142MuText` and
    `a142ShiftText` then answer the last two targets in 0.8–3.9 s (measured). This needs a
    theorem that translation preserves elementary integrability (for example, translation of
    germs as an isomorphism of differential fields). It is not wired without that theorem.

<!-- continues notes/schanuel-notes.md (after the a150 section) -->

## a157: the trigonometric routes for the functions; `W ≠ 0` from checked integer relations

**Function model for the trigonometric routes** (`Mixed/RealModelTrig.lean`). The setting is the germ field `RF z₀ ov₀ (eT bs e)` (a150's `RM.T`, with no overrides), plus `sinG`, `cosG` defined from the node `τ = exp(i b)` and the constant `i = algebraMap ℂ I`. The file proves:
- `RealizesF` in the germ model (`RM.expRel_R`, `RM.rootRel_R`, `RM.realizesF_R`, the last using Schanuel through a150's root lemmas), and hence `RM.uokf_real`;
- the trigonometric equations `S' = b' C`, `C' = −b' S`, `S² + C² = 1` (`sinG_deriv`, `cosG_deriv`, `sinG_cosG`) and generation (`gen_T`);
- `TrigRel` (`trigRel_T`): `QuadraticAlgebra.lift` at `±I` sends `Cⱼ + i Sⱼ` to the germ `exp(± I bⱼ)` (`EG_coe`), and an integer relation `∑ mⱼ bⱼ = 0` between functions gives `∏ exp(± I bⱼ)^{mⱼ} = 1` (`prodE_germ`).
Composed with the `_spec` theorems, these give `tok_real`, `trigDep_real`, `tokr_real`, `trigDepR_real`, `trigLin_real`, `trigLinK_none_real`, `trigDepK_none_real` and `tokn_none_real`. Each states `answer ↔ HasElementaryIntegral` of the integrand read in the germ field.

**`W ≠ 0` with dependent exponentials** (`Mixed/LWCheckG.lean`). a150's `lwChkT` needs the nodes of `W` to be `exp(i bⱼ)` of the listed arguments, with constant offsets only. In `cos(eˣ) + cos(eˣ+1)`, by contrast, `W` contains `exp(i(eˣ+1)) / exp(i eˣ)`, and in `exp(2x)…` it contains `exp(2x)/exp(x)²`. The generalized table `GD` has three parts:
- real pivots `pr`: arguments `a` with `exp(a)` in the shadow;
- trigonometric pivots `pt`: indices of arguments, whose pivot is `Cₘ + i Sₘ`;
- one entry per node of `W`: `(exp a, ⟨1, 0, h, 0, v⟩)` or `(exp(i u), ⟨1, 0, 0, h, 0…0 ++ v⟩)`.

`gdOK` checks each entry through the zero Laurent normal form of `a − (h + ∑ vₖ aₖ)` (`relE`, `TL.zt`), with every node a subnode of the shadow (`subSh`). `rel_germ` turns this into eventual equality of functions, so the node equals `e^h ∏ pivotₖ^{vₖ}` as a germ (`mono_germ`). `lwG_ne` then reduces to a150's `lw_ne` (Lindemann–Weierstrass over the distinct constants `h`).
The table is computed by an untrusted proposer, `gdProp`. It takes the Laurent normal form over `x` and the shadow nodes for each argument, separates the constant monomial, sorts by size, and runs incremental Gaussian elimination over ℚ, keeping only integral coordinates. Wiring:
- `trigPK` and `trigMK` (all `TOKN` deciders) cite `tokn_realG` when `lwChkPN` passes (`tauInBs`: every τ node of the table is an argument of the list);
- `trigLK` cites `trigLinK_realG` when `depOK` fails (no `normDep`) and `lwChkP` passes, the values `∏ (Cⱼ + i Sⱼ)^{gⱼ}` of the new arguments being the germs `exp(± I u)` (`prodE_germ`).

Result: 16 of the 18 hypothesis lines are discharged, at unchanged run time (0.2–3.6 s).

**MuIndep.** `Uni.muLinIndep`: `![I(η₁√a), I(η₂√b)]` is ℚ-linearly independent when `ab` is not a square and `η₁, η₂ ≠ 0`. It follows from `irrational_sqrt_natCast_iff` and `LinearIndependent.pair_iff`. `isAlgebraic_muArg` and `Uni.RM.uoks2_real_sqrt` derive the decision for the functions `exp(I cₖ √mₖ)` from `muIndep_of_algebraic`. The tool checks non-squareness with `Nat.sqrt` (`Uni.not_isSquare_of_sqrt`) and prints a "certified decision" line in place of "under the hypothesis MuIndep".

**Not covered.**
- The two `trigDepK` lines with a dependent normalization (`x cos(e²ˣ+eˣ) cos x + x cos(e²ˣ+eˣ+1) cos x` and `x e²ˣ cos(eˣ) + cos(eˣ+1)`) still carry the hypothesis `W ≠ 0`. Here `W` lives in the field of the `normDep` normal form, which uses new nodes from `DepPlan`. Discharging it needs the germ values of the plan's `rho` and a transport of the realization between `RF (eT bs e)` and the normalized reading; `trigLinK_realG` likewise needs `depOK = false`.
- The theorems are stated in the germ field at `z₀` and need `Good z₀ ov₀ (eT bs e)`, a point where the node functions are analytic and nonzero. The tool does not print such a point.
