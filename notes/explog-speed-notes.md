# a123: exp/log towers over the line — speed notes

## Profile findings
- `rtb --quick` on `d/dx[1/((3x+1)(log(eˣ+1)+3))]`: all time in
  `frontIntegrateF → elMWF → stepMW → GPoly.hermiteLoop → solveBezout → egcd → divModAux → GPoly.mul`,
  i.e. polynomial products in `t₀` of length > 20 (GMP `Rat` arithmetic underneath).
- Root cause is not the Euclid alone but its *input*: `comp` compiles the expression with the
  unreducing fraction operations `MO` (`COps.monomial`: `a/b + c/d = (ad+cb)/bd`, no gcd), so the
  integrand code carries every factor of every subexpression's denominator (e.g. `(eˣ+1)²(L+3)²`
  repeated). `elMWF` on the same integrand with its code reduced (`redL`) answers in 23 ms instead
  of > 40 s.
- `redL` itself (gcd by the executable Euclid over the nested unreduced fractions) explodes on
  deeper codes (0151, 0156, 0178: no result in 30 s): the reduction must not use `MO`'s Euclid.
- Normalising every operation (`(MO m).normalizeBy redL`, also with a recursively normalised
  Euclid) is no cure: 14 s for 0156's compilation alone (the per-operation gcds at the `ℚ(x)`
  level dominate: `__gmpn_hgcd2`, `Rat.mul`).
- After reduction of the integrand the remaining hot spots are one level down: the code passed
  down by a step (`mconst`/`Λ`) is again unreduced (0897, 0900: `stepMW` at level 1 →
  `hermiteLoop`); then inside the Risch equation solvers (`rdeSolM → prdeC → paramLimC →
  expLimStepC → limN`, `mchainW → expLimStepC → hermite`) on codes built from unreduced
  logarithmic derivatives `ηₘ = g′/g` of the kinds (`ksOf`).
- The representation matters: a candidate with *polynomial* coefficients over a common
  denominator (denominator `1` at every inner level) made Hermite slower than `redL`'s form
  (0175: 5.8 s vs 80 ms); the canonical form of `redL` (denominator monic in the last variable,
  coefficients recursively such fractions) is the fast one.

## What changed (and why it is sound)
- `Mixed/MTRedFast.lean` (new): `RFP`, untrusted dense recursive multivariate polynomials over
  `ℚ` (`x, t₀, …`), gcd by primitive pseudo-remainder sequences with recursive contents,
  `RFP.toRF` (code → one reduced fraction `N/D`), `RFP.fromRF` (back to a code in `redL`'s
  canonical form). `redFast Fc ks m q` takes this candidate `A'/B'` for `q = A/B` only when
  `redFastOK`: `B ≠ 0`, `B' ≠ 0` and `A'B − AB' = 0` by the exact zero test of `MO m`; else `q`.
  `MTower.ev_redFast` / `ev_redFastL`: same value (in every realization with the transcendence
  `T.Tr (m+1)`). Nothing about the untrusted part is used in a proof.
- `Mixed/MTFastR.lean` (new): `elMWFR` = `elMWF` with `redFast` applied to the integrand of every
  level before `stepMW`. Theorems: `elMWFR_elM` (an answer is `elM`'s answer at some bound on the
  same code: through `elMW_succ`/`elMW_isSome` on the reduced code, then `elM_value`: two codes
  of equal value get the same `elM` answer, by `elM_sound` and `elM_decides_any` on the sub-tower
  of that height), `elMWFR_valid` (`stepMW_levelOK`: the step that passes a code down is a valid
  `LevelOK`, by `levelOK_prim`/`levelOK_exp`; `LevelOK`/`ValidW` depend on the integrand only
  through its value), `elMWFR_none`, `elMWFR_elementary`, `elMWFR_isSome_line`.
- `Mixed/FrontFastW.lean`: `frontIntegrateF` runs `elMWFR` (statements unchanged).
- `Mixed/FrontTotal.lean`: `frontIntegrateF_isSome_of` now for lines (`isLine Fc`), from
  `elMWFR_isSome_line`; `isLine_lineC`; `frontF_terminates` unchanged in statement.
- `Mixed/FrontDecideTotal.lean`, `Mixed/FrontNatural.lean`: "elementary" via
  `elMWFR_elementary` (statements unchanged).
- Everything that uses `integrateTF`/`frontIntegrateF` (default `lineShow`/`lineTotal`, `--total`,
  `--ref`/`--nocert` through `Uni.runLine` → `integrateTF`) gets the speed-up.

## Results (Mac mini, loaded by other agents)
- a120's 41 exp/log-tower inputs (timeouts, > 2 s, no answer; no radicals/trig): default
  timeouts 12 → 4, total 241 s → 86 s; `--ref` timeouts 21 → 6, 540 s → 163 s. Minimal
  reproducer: > 40 s → 98 ms (default), 54 ms (`--ref`). No answer changed.
- 60 fresh random derivatives (height 2 and 3, `work/gen123.py`): default 54 → 58 answered,
  93 s → 32 s; `--ref` 9 timeouts → 1, 249 s → 51 s.
- README exp/log examples: unchanged (40–110 ms).
- Benchmarks (3123 vectors): all four modes wrong 0, timeout 0, no answer changed; the vectors
  "slower by > 0.5 s" than the reference baselines were rerun old vs new binary back to back:
  equal within noise (they do not reach the changed code: cbrt/root/asin/trig).

## What remains slow and why
- 0105, 0178, 0709, 0882 (no answer in 16 s, all modes), 0128/0152 in `--ref` only (default
  answers via `towerText`), 0159 (3.8 s default), r3_30 (13 s), r3_16 (4 s), r3_18 (`--ref`).
  Profiles: the time is inside the Risch-equation machinery one level down (`rdeSolM → prdeC →
  paramLimC → expLimStepC → limN → expSplit/hermite`; `mchainW → expLimStepC → hermite`), on
  codes that `stepMW` builds by unreduced arithmetic (`Λ`, `mcst · a`) and on the kinds: the
  logarithmic derivatives `ηₘ = g′/g` of `ksOf` are unreduced and enter every derivation
  (`wKC`). Experiment (diag harness): with the kinds' codes reduced by `redFast`, 0128 25 s → 0.85 s,
  0678 1.46 s → 0.1 s, 0178 → 8.9 s. Doing this soundly needs either reduced kinds in `ksOf`
  (`FrontExpr.lean`, then `natTower`/`comp_spec` with `ev_redFast`, which needs transcendence) or a
  transfer of a realization `MTower Fc ks` to `MTower Fc ks'` with value-equal kinds (same `S`,
  `ts`; `ValidW` through models whose `sem` agree). Reducing inside the solvers would need their
  specs (`levelOK_exp`'s `hys`, `rdeOKM_iff`) for value-equal inputs.
- 0159 (one exponential over `ℚ(x)`, 1.5 s in `elMWFR` alone; not profiled separately): only the
  `ℚ(x)` level is involved, whose operations reduce by Euclid over `ℚ` at every step (`redFrac`,
  `Rat`/GMP gcds dominate the other profiles); a faster `ℚ(x)` gcd with a `csimp` equality (the
  reduced monic form is canonical) is the likely fix.
- `--ref` on 0152 (log(exp(a)) nodes): the route is not `integrateTF` (dependent generator).

## a125: reduced kinds through a transfer of realizations

### What changed (and why it is sound)
- `Mixed/MTKindRed.lean` (new):
  - `redKinds Fc ks`: every kind's code (`ηₘ` of a logarithmic level, `aₘ` of an exponential
    level) replaced by its checked fast reduction `redFastL` (a123's `redFast`: untrusted RFP gcd,
    kept only when `A′B = AB′`, `B, B′ ≠ 0` by the exact zero test of `MO`).
  - `MTower.KindsEqv T ks'`: below the height, `ks'` has the constructors of `T`'s kinds and codes
    of the same values (`T.ev`).
  - `MTower.reKind T ks' h : MTower Fc ks' Cc L`: the same curve, generators, height and
    constants. The structure's data never depend on the kinds except through `ht`/`hts0`, so the
    fields `F m` and the values `ev` of the new realization are those of `T` **definitionally**
    (`reKind_F`, `reKind_ev`, `reKind_Tr`; `F` is structurally recursive, and with
    `smartUnfolding` off the elaborator unfolds it like the kernel, so `↥(T'.F m)` and `↥(T.F m)`
    are the same type and no transport is needed).
  - `reKind_sem`, `reKind_toPoly`, `reKind_ηeK`, `reKind_levelOK`, **`reKind_validW`**: a valid
    antiderivative witness for the new kinds is valid for `T` (`LevelOK` sees the kinds only
    through `ηeK`, i.e. through their values, and the models only through `sem`).
  - **`kindsEqv_redKinds`**: with `T.Tr T.n`, `redKinds` are value-equal kinds (`ev_redFastL`).
  - `memoTbl`/`memoFn`/`memoFn_memoTbl` (`memoFn (memoTbl n f) f = f`): the kinds of the front
    end (`ksOf`, a chain of closures that recompute `kindAt`/`comp` at every access) and `lvOf`
    tabulated once at the call site (eta-expansion memo gotcha).
- `Mixed/FrontFastW.lean`: `frontIntegrateF` runs `elMWFR` on the reduced kinds when they pass
  `certC` too (it is checked, not proved: `certC` is cheap, 0–60 ms on the slow inputs), else on
  `ksOf` as before; `frontIntegrateF_eq` (the definition without the tables),
  `frontIntegrateF_cases`; `frontIntegrateF_valid`/`_none` re-proved with unchanged statements
  (the realization `T` of `ksOf` has `T.Tr n` from `certC ksOf` via `mspecs`; `T.reKind` is a
  realization of the reduced tower with the same `F n`, so `elMWFR_valid`/`_none` apply to it, and
  `reKind_validW` brings the witness back); new `frontIntegrateF_elementary`.
- `Mixed/FrontTotal.lean` (`frontIntegrateF_isSome_of`: both branches answer on a line),
  `Mixed/FrontNatural.lean`, `Mixed/FrontDecideTotal.lean` (use `frontIntegrateF_elementary`
  instead of unfolding `frontIntegrateF`). All statements unchanged.

### Experiments that did not help
- Reduced logarithm arguments `lv` too (any `lv` passing `certC` is allowed, no transfer needed):
  no measurable effect (0178 8.1 → 7.9 s, others equal); not kept.
- The ℚ(x) item (0159): the time is not a gcd but `curveRdeL → curveRdeG → rdeColsG →
  scaledWs`: the dense linear-algebra RDE solver multiplies all column denominators together
  (`prodQs`, a product, not an lcm) with `Rat`-coefficient `CPoly.mul`. A `@[csimp]` for
  `CPoly.mul` (integer arithmetic) or an lcm in `scaledWs` would have to live in
  `Computable/CPoly.lean` / `Mixed/CurveRde*.lean` (the compiled callers are specialised copies
  in already-built modules), i.e. a rebuild of nearly the whole library; 0159 is at 1.4 s in
  `frontIntegrateF` and below 5 s end-to-end, so it was left.
- `--ref` on 0152: the reference chain reaches `exDecide` (28 s: `EXS.sysRows`/`LD.cleanH`); the
  default mode answers via `normalize2` (`log(exp a) = a`), which is not valid in the differential
  semantics of `--ref` (`log(exp a) = a + c`); no cheap sound route.

### What remains slow and why
The remaining slow inputs spend their time *inside one level*: the
Risch-equation solvers (`rdeSolM → prdeC → prdePrimC → limN → paramLimC → primLimStepC /
expLimStepC → hermite / lcombCode`, 0105, 0178) and the residue computation of the level step
(`stepMW → residueCheck → residuePoly → solveBezout`, 0709) work over the level-`m` codes with the
unreducing operations `MO`, so the coefficients of the polynomials in `tₘ` explode within one
call. Fixing this needs either reducing operations (`MO` with a checked reduction per operation;
`CField.normalizeBy` already gives the model, but `MO` is the root of the whole library), or
solver variants that reduce their inputs at the recursive calls (`paramLimC (m+1) W` on
`W.map redFast`), with `MSpecs`, `levelOK_prim/exp` and the completeness steps `elM_step_prim/exp`
re-proved for them (the `LimSpec`/`RdeSpecK` specifications see the inputs only through `sem`, so
the parametric step lemmas `prdePrimX_spec` etc. should carry over; `elM_step_*` are monolithic).
