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

<!-- continues notes/schanuel-notes.md (after the a157 section) -->

## a159: `W ≠ 0` after `normDep`, a checked good point, TrigMu2 speed

### `W ≠ 0` for the `normDep` normal form (`Mixed/LWCheckDep.lean`, namespace `Uni.LW`)

a157 left two `trigDepK` lines under the hypothesis `W ≠ 0`
(`x cos(e²ˣ+eˣ) cos x + x cos(e²ˣ+eˣ+1) cos x`, `x e²ˣ cos(eˣ) + cos(eˣ+1)`): their `W` is
written over the nodes of the normal form `D.sub sh` of the plan `D = depPlan sh`, realized by
`D.rho sh ρ` (a kept node keeps its value, a new node `exp(pb)` gets the Bézout word
`∏ ρ(tᵢ)^{cᵢ}` of the members `exp(kᵢ pb)` of its family, `∑ cᵢ kᵢ = 1`). The transport, when the
plan has no root family (`D.rt = []`, checked by the tool):

* `fv_sub`: the function of `D.sub u` is the function of `u` (an exponential rewritten as
  `depPowZU (exp(polyT pb)) k` has the function `exp(pb)^k = exp(k pb)`, `fv_of_expOf` from
  `ex`'s `p − k·pb = 0`); `good_sub`: `Good` passes to the normal form;
* `rho_germ`: for every node `t'` of `D.sub sh`, `D.rho sh ρM t' = ρM t'` in the germ field
  (kept nodes by `rho_kept` and `fv_sub`; new nodes by `wprod_pow`: every member is
  `exp(pb)^{kᵢ}` as a germ, so the word is `exp(pb)^{∑ cᵢ kᵢ} = exp(pb)`); `rho_coe`: the same
  for the values in `RF z₀ ov₀ (eT bs e)` (`rho_map`, `rho_congr`);
* `lwG_ne_dep`: a157's `lwG_ne` with the table checked on `(bs.map D.sub, e.mapU D.sub)` and the
  realization `D.rho sh ρR` of the normal form (pivots nonzero by `DepPlan.realizes_sub`,
  relations by `rel_germ_dep` on the normal form, arguments by `fv_arg_dep`);
* `trigDepK_realG` (hypothesis of `trigDepK_spec` discharged, `lwChkPN` on the normalized data)
  and `trigLinK_realG'` (`TL.trigLinK` with `depOK = true`, `LinHypT` through the plan: the
  values `∏ (Cⱼ + i Sⱼ)^{βⱼ}` are the germs `exp(± I u)` since the normalized arguments have the
  values of the arguments, `DepPlan.val_sub`).

Wiring (`CLI/Parse.lean`): `trigDPK` prints the `lwTextG` line citing `trigDepK_realG` when
`depPlan.rt = []` and `lwChkPN` passes on the normal form; `trigLK` cites `trigLinK_realG'` when
`depOK`, `rt = []` and `lwChkP` pass on the normal form. Both lines now print "certified
decision" (3.9 s, 0.7 s; the checks cost < 0.1 s).

### A checked good point (`Mixed/GoodPoint.lean`, namespace `Uni.RM`)

`gk ovs t e : Option (Option (ℚ × ℚ))` at a rational point `t`: `some r` means `Good t ov e`,
the function analytic at `t`, and (for `r = some (lo, hi)`) a real value in `[lo, hi]`.
Enclosures are outward-rounded to `2⁻⁶⁰` (`rdD`, `rdU`); `exp` by the degree-13 Taylor polynomial
and the remainder of `Real.exp_bound` after `k` halvings, squared back with rounding
(`expB_spec`); roots by an untrusted bisection whose endpoints are checked (`aⁿ ≤ lo`,
`hi ≤ bⁿ`, `rootIv_spec`); `log v ∈ [1 − 1/v, v − 1]`; `arctan v ∈ [−2, 2]` (and the slit-plane
condition of `arctan` holds at every real value, `atan_slit`); `1/v` needs `0 ∉ [lo, hi]` or an
`x`-free argument (constant function); an overridden exponential needs an `x`-free argument.
`gk_good` proves soundness for every `ov` whose overrides lie in `ovs` with nonzero values;
`goodPt ovs e` tries `1, 2, 1/2, 3, 1/3, …` (`goodPts`); `goodPt_spec`, `goodPt_spec₀`.

Printed (`goodLine`, `goodTrig`) after the certificate of every trigonometric real-model line
(`tokn_real`, `tokn_realG`, `trigDep_real`, `trigDepK_none_real`, `trigDepK_realG`,
`trigLin_real`, `trigLinK_none_real`, `trigLinK_realG`, `trigLinK_realG'`; checked on
`eT bs e`), of the `runRealK_real` lines and of `daDecideH_real` (checked on the parsed `ue`):
" [good point z0 = 2: Uni.RM.goodChk at z0 passed …, Good z0 by Uni.RM.goodPt_spec]". For
`cos(x²)/(x−1) + cos(x²+1)/(x−1)` the point is `2` (at `1` the inverse fails the check).

### TrigMu2 speed (`Mixed/RatFuncCFast.lean`, namespace `RFC`)

Profile (macOS `sample`) of `exp(sin(x+1)) cos(x+√2)`: 81 % of the time in `RFC.normPair` on
`R2 = ℚ(i)(μ₁)(μ₂)`, almost all of it the egcd of the inner `RatFuncC` normalizing pairs whose
denominator is a monomial `c μᵏ`. `normPairF` handles that case directly (strip the common
power of `μ`, divide by `c`) and falls back to `normPair` otherwise (`normPairF_spec`:
same value). `fastField : Field (RatFuncC K)` uses it in `+ · − ⁻¹ ^`, every field proved equal to
`instField`'s, and `@[csimp] instField_eq_fastField` makes the compiled code of every module
importing `RatFuncCFast` (TrigMu2 and its dependants, including the CLI) use it. Nothing in
`muLinIndep` or the deciders changed. `--ref`: 19.1 s → 1.6 s, 18.4 s → 0.33 s, 25.2 s → 0.42 s
(load 10–14; outputs byte-identical); in the default mode the three inputs were cut by the 16 s
budget ("unsupported") and are now decided in 0.6–0.8 s.

### Not done (a159)

* Plans with a root family (`D.rt ≠ []`) are not transported (`rho_germ` needs the branch of
  `wprod ρ r.2.2` to be the principal root of the radicand; not proved). No current vector needs
  it.
* The good-point line is printed for the trigonometric, `runRealK` and `daDecideH` lines; the
  `uoks_real`/`uoks2_real` (TrigMu) and `lamRead_real` lines do not print it yet: their
  expressions (`ov` with the `μ` placeholders, `lcRead b e`) are not at hand where the line is
  built. `gk_good` covers them (`ovs` = the `μ` nodes).
* `log` enclosures are loose (`[1 − 1/v, v − 1]`); a nested `log(log …)` near `1` can fail the
  check at every candidate, which is then printed as "no good point among the candidates".

## a165: the single μ proved transcendental, good points on the μ and λ lines, tighter logarithms

### `μ` transcendental (`Mixed/MuTransc.lean`, namespace `Uni.RM`)

a136 (`a136MuText`, `TrigNestMu`), a142 (`a142MuText`) and a144 (`a144ExpMuText`, `TrigExpMu`)
read the constant offsets of the arguments with one constant node `US.mu η` standing for
`exp(i h)` (or `exp h`), and their deciders are `UOKS η`: correct when that node is
transcendental. `uoks_real` had the transcendence as a hypothesis, printed as such. Now:

* `uoks_real_rat`: `ov (US.mu η) = exp(I h₀)`, `h₀ ≠ 0` rational (a136: `exp(sin(x+1)) cos(x+2)`);
* `uoks_real_expRat`: `ov (US.mu η) = exp h₀` (a144: `sin(e^{x+1}) cos eˣ`);
* `uoks_real_sqrt`: `ov (US.mu η) = exp(I (a + b √m))`, `m ≥ 0` rational and not a square (checked
  by the integer square roots of numerator and denominator, `not_isSquare_rat`), `(a, b) ≠ 0`
  (`isAlgebraic_add_sqrt`, `add_sqrt_ne`; a142: `exp(sin(x + √2)) cos x`).

All three are `uoks_real` with `transc_mu` (Hermite–Lindemann from `RTB.Schanuel.schanuel`); the
module is added to `schanuelModules` of `scripts/audit/Axioms.lean`. The tool checks `η ≠ 0`,
`US.mu η ∈ ue.nodes` (and the square-root test) and prints "certified decision: mu = exp(i*h),
h = 1 a nonzero rational, is transcendental over Q by Hermite-Lindemann (…)"; otherwise the old
hypothesis line.

### Good points (`Mixed/GoodPoint.lean`, `CLI/Parse.lean`)

* `goodLine [US.mu η] ue` after the a136/a142/a144 lines, `goodLine [US.mu 1, US.mu 2] ue` after
  the TrigMu2 (`uoks2_real`, `uoks2_real_sqrt`) lines, `goodLine [] e2` after the `lamRead_real`
  (a154, a158 single base) and `lam2Read_real` lines: the expression of the theorem is the one
  at hand where the line is built (the `μ` nodes are the overridden ones, `gk_good`'s `ovs`).
* These readings contain `1/τ` for `τ = exp(i b)`, which has no real enclosure: `gk` failed on
  every such inverse. `nzE` (nonzero constants, exponentials — an overridden one has a nonzero
  value —, products, negatives, inverses, roots) and `nzE_ne` (the function has no zero at all;
  `Complex.cpow_eq_zero_iff` for roots) let `gk` accept `1/a` with `nzE a`, analytic by
  `AnalyticAt.inv`. All the printed points are `z0 = 1` on the examples.
* Logarithms: `log v ∈ [64 (1 − 1/a), 64 (b − 1)]` with `a ≤ lo^{1/64}`, `hi^{1/64} ≤ b` from the
  checked bisection of a159 (`logLo_le`, `le_logHi`: `log r ≥ 1 − 1/r`, `log r ≤ r − 1` at
  `r = v^{1/64}`), each side the better of this and the old bound. `1/log(log x)`: the old
  enclosures contain 0 at every candidate (`log(log 10) ∈ [−0.11, 8]`); now `log(log 2) ∈
  [−0.3730, −0.3601]` and the point is 2.

### Not done (a165)

* `DepPlan` root families in `lwG_ne_dep` (`D.rt ≠ []`): not attempted (no vector needs it; the
  principal-branch proof of the root word through RealBranch's certificate is still open).
* The `cos h` lines of `tDecideSN`/`tDecideSA` (`trigS`, `a142ShiftText`) keep their hypothesis:
  their theorem lives in the abstract fields with constants `P = cos h`, `Q = sin h`, and no
  germ-model version (`…_real`) exists to which `transc_mu` could be applied.

---

<!-- continues notes/schanuel-notes.md (append at the end) -->

## a228 (2026-12-24): the hypotheses RealBranch, ProdBranch, ExpInv, ExpHom, LogQ, LogLin as theorems in the field of the functions; the sampled readings proved

Built and measured on the Hyperstack VM. Files: `Mixed/HypReal228.lean`, `Mixed/PowRead228.lean`
(no Schanuel), `Mixed/HypRealModel228.lean` (Schanuel through `realizes_R`, `logQ_real`; in
`schanuelModules`); edits: `Mixed/GoodPoint.lean` (one case of `gk`), `CLI/Parse.lean` (tag texts
and point checks only).

### 1. The model

`RF z₀ ov0 e` is the differential field generated over ℂ by the germs at `z₀` of `x` and of the
node functions of `e` (`Mixed/RealModel.lean`); `ρR` sends a node to its germ when the germ lies
in the field (and to 0 otherwise), `gR` is the germ of `e`. All a228 statements are about
`(xR, ρR)` with no overridden node (`ov0`).

### 2. The hypotheses, proved (HypReal228, no Schanuel unless said)

* `realBranch_fv : brChk t pl → fv (root pl.n pl.a) =ᶠ[𝓝 t] fv pl.term` — `brChk`: the plan's own
  identity `a = rⁿ s` (`realOK`), `σ r > 0` and `s > 0` at `t` by the enclosures of `gk`
  (`rposChk`), the two denominators nonzero (`nzChk`). Proof through `Uni.GE.rootProd_fv`.
* `realBranch_R : Good t e → brOK t pl e → RealBranch (xR t e) (ρR t e) pl` — `brOK` adds: the
  root is a node of `e`, the nodes of the term are nodes of `e` or have their germ in the field
  (`brNodes`), `goodChk t pl.term`.
* `prodBranch_fv`, `prodBranch_R` (the same for `PBPlan`, `pbChk`/`pbOK`).
* `expInv_R : Good z₀ e → exp(−b) ∈ e.nodes → ExpInv (xR) (ρR) b` (an identity of `Complex.exp`).
* `expHom_R e : Good z₀ e → ExpHom (xR) (ρR) e` (HypRealModel228; no Schanuel), `logLin_R`
  (no Schanuel: unique factorisation, through `Uni.logLin_real`), `logQ_R` (Schanuel: the
  transcendence clause of `LogQ`, `Uni.logQ_real`).

### 3. The deciders under the hypotheses decide the functions (HypRealModel228)

Generic transfers `rb_real0/1/12/2`: a spec quantified over all realizations with `RealizesF` and
the branch hypothesis, instantiated at `(xR, ρR)`. Instances, each of the form
`D e = some ans → Good t e → (∀ pl, brFind e = some pl → brOK t pl e) → (ans = true ↔
HasElementaryIntegral (gR t e))`: `brDecide_real`, `brDecideD_real`, `asnDB_real`, `asnDBF_real`,
`axBC_real`, `axBCF_real`, `axB_real`, `axBX_real`, `axB2_real`, `axQ1_real`, `axQ2_real`,
`axQD_real`, `asnP1B_real`, `asnEvB_real`, `asBr_real`, `spxB_real`, `lgB_real`, `lgBM_real`,
`qrB_real`, `qkB_real`, `akB_real`, `rsB_real`, `acBr_real`, `lgBMA_real`, `qrBA_real`;
`pbDecide_real`, `expInvRun_real`; without a branch plan `cbDecideT_real`, `ceDecide_real`,
`cnDecide_real`, `cnDecideD_real`, `logLinDecide_real`, `lpDecide_real`, `poleDecide_real`,
`prodLLDecide_real` (`Good z₀ e` alone). All use Schanuel through `realizes_R` (the transcendence
clause of `Realizes`), as `uok_real` does.

### 4. Readings (HypReal228, PowRead228; no Schanuel)

`hei_repl`: a subterm replaced by an expression with the same function near `z₀` — input and
reading have an elementary integral together, each over its own field (`hei_germ_eq'`).
Instances `hei_expInv`, `hei_brRead`, `hei_prodRead`. For the readings formerly only sampled
(`ueGuard`): `feq t a b` (same constructor, or `exp(u)` against a product of powers `b` with
`lgOK t b` and `u = lg b` as polynomials in atoms — `pnf`, `pzero` — or `root(n, A)` against a
product of `n`-th roots and positive rationals, `rootR`), `feq_spec : feq t a b → fv a =ᶠ fv b`,
`hei_feq`; `fv_negFold`, `hei_negFold`. With the deciders: `read_real` (any `UOK` decider),
`rexDecideN_read`, `uDecideS_read`, `axS_read`, `rtDecide_read`, `cfDecideG_negFold`
(HypRealModel228).

### 5. The good-point checker

`Uni.RM.gk` enclosed every arctangent in `(−2, 2)`, so no point passed for an expression with
`root(atan …)`, `log(atan …)` or `1/atan(…)` (the parser's `asin`, `acos`): 36 of the 112
RealBranch vectors. The enclosure is now `[min(lo/2, 1/2), 2)` when the argument is `≥ lo > 0`
(`arctan_lb`: `tan c ≤ c/(1 − c²/2)`); `gk_good` adjusted in that case only. More expressions have
a good point; `goodPt` can return an earlier candidate than before for such expressions (texts
`z0 = …` only).

### 6. Counts (212 vectors of tests/integrals.txt with a hypothesis tag at faf1f18, default mode)

| tag | before | now a theorem | left |
|---|---|---|---|
| RealBranch (one or two plans) | 112 | 107 | 5 |
| RealBranch with r = c (a155RadText) | 6 | 3 | 3 |
| ProdBranch | 11 | 11 | 0 |
| ExpInv | 5 | 5 | 0 |
| ExpHom and LogQ | 34 | 34 | 0 |
| LogLin only | 26 | 26 | 0 |
| reading checked numerically (ueGuard) | 18 | 18 | 0 |

Left: 5 with a root of a radicand negative on the whole real line (`(−x² + x − 2)^(2/3)`,
`(−x² − 2x − 1)^(1/4)` beside `asin`) — no real point is good, the hypothesis stays; 3 readings of
proportional radicands beside `sin`/`cos`/`tan` (no `UE` of the input; `feq` is on `UE`).

### 7. Open

* ProdBranch / ExpInv / proportional radicands are stated as "input and reading have an
  elementary integral together" (the reading is decided by the whole chain, whose certificate
  line carries its own semantics); `pbDecide_real`, `expInvRun_real` exist but the CLI routes do
  not call `pbDecide`/`expInvRun` on these vectors.
* A reading beside sines and cosines needs `feq` on `Uni.RM.UET` (GermEq183 has the same-function theorem beside sines and cosines, section "With sines and cosines").
* The other `ueGuard` sites of `CLI/Parse.lean` (trigonometric readings `ut.read`, lines ~3038–3118
  and ~17021–17367) emit no "checked numerically" tag on any vector of the test file and were not
  touched.
* `goodChk` for negative arguments of an arctangent still returns `(−2, …)`.
