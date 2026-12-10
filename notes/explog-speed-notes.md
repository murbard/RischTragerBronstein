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
