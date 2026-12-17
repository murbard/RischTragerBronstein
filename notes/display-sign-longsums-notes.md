# a139: printed antiderivatives where the radical's factor is negative; long sums term by term

Two glue findings of a138's survey (`notes/survey138.md` §3, findings 1 and 2). No theorem, no
reader with a `_spec` and no line of `CLI/Parse.lean` changed: two new CLI modules
(`CLI/RadSign.lean`, `CLI/LongSum.lean`, both importing `CLI/Parse.lean`) and hooks in `Main.lean`.

## 1. `√(s²q) = s√q`: the printed antiderivative on the whole real domain

**Where the rewrite is used for display.** One place reads radicals up to a sign for the
answers that print antiderivatives: `PE.simpRad` at the top of `integratePE` (the default and
`--total` chains; also each term of `termwise`), which writes `ⁿ√(p/q)` (n even) as `(r/q)·ⁿ√s`
with `p qⁿ⁻¹ = s rⁿ`. Every route after it prints `y` with `y^n = s` (`where y^2 = …`,
`substitution: y^2 = …, u = …`, `antiderivative, with y^2 = …`, the Euler/conic displays
`conicDecide1`, `curveParam`, `lineShow`, `kumTotal`), or the radical inline as `root(s, n)`; when
`s` is a constant square the radical disappears (`√(x²) e^{x²}` read as `x e^{x²}`). Routes on the
input tree (`Lev.spec`, `rexDecide`, `uRun`, `kumConic` with `treeOKc`) print the radical of the
input itself and are right everywhere. The acsch/asech readings (`applyFn`) are not a separate
place: `acsch z = log(1/z + √(1/z² + 1))` is then normalised by `simpRad` (`√(1 + 1/z²) =
√(z² + 1)/z`), which is why sympy's derivative of `acsch` showed the error.

**Fix (display only, `Main.lean` → `CLI/RadSign.lean`).** For each even radical `R = ⁿ√a` of the
input with `a` rational, `radRead` recomputes `simpRad`'s reading `R = co·ⁿ√s`, `co = r/q`.
* `s` not constant, and every radical of the input read with the same `s` (up to a constant
  `kⁿ`) has a factor of the same sign on the real domain (`radRedef`): every printed
  definition `y^n = s` (names `y`, `w`, `v`) becomes `y = R/co, y^n = s`, and an inline
  `root(s, n)` becomes `(R/co)`. With this `y` (a root of `yⁿ = s` on each interval, `±ⁿ√s`)
  the printed `F(x, y)` is an antiderivative of the input wherever it is real: the identity
  `F′ = f` holds in `ℚ(x, y)` for any branch `y`, so for the branch `R/co` (the automorphism
  `y ↦ −y` of the field is why the decision never depended on it).
* otherwise — `s` constant (the radical disappears: `√(x²)`, `√(4x²)`, `√((x+1)²)`), or `s`
  shared with a radical whose factor has the other sign (`√(x²(x+1)) + √(x+1)`) — the answer holds
  where `co > 0`; when exactly one radical is concerned and the input is real somewhere with
  `co < 0` (`RF.positiveOn`: sampled at `k/8`, `|k| ≤ 320`, where `PE.evR` gives a real value),
  `rtb` answers the input with `R` replaced by `−R` too (8 s limit; `radSignBranch`), which the
  reading turns into the integrand where `co < 0`, and prints
  `(display: R = co… where co > 0: the answer above holds there)` and
  `branch where co < 0, the input with the opposite sign of the radical, …:` with that answer.
  No branch when the antiderivative is printed with the radical of the input itself (routes on
  the input tree). With two or more such radicals, a note gives the domain (`radSignNote`).
* the words of the branch's own decision are rephrased (`without elementary antiderivative`,
  `beyond the class`) so that `scripts/bench.py` and a138's `classify.py` keep reading the
  decision of the input.

**A decision that depends on the branch (degenerate radicals).** `(√(x²) − x) e^{x²}/x` is `0`
for `x > 0` and `−2e^{x²}` for `x < 0`; the tool answers *elementary* (the reading `√(x²) = x`;
`signGuard` compares the reading at its first three candidate points, all positive), and now
prints `branch where x < 0: there the integrand has no elementary antiderivative`. Such inputs are
not functions of one differential field (`√(x²)/x` is a locally constant sign); the decision of
the reading is that of `x > 0`. Not changed (no answer of the tests changes); shown by the branch.

**Checks** (`gen/adcheck3.py`: a138's `adcheck2.py` — 4 complex points plus up to 16 real points
in (−4, 4) where the input is real — with the definitions `y = R/co`, the branch blocks checked on
their domains, and the zero antiderivative):
* 48 new inputs (`sign/sign_in.txt`: 24 derivatives of `F` with `√(s²q)`, `√(q/s²)`,
  `acsch`/`asinh(1/x)` built with sympy, 24 classical forms; 47 E, 1 N): before 20 of 47
  printed antiderivatives wrong on `x < 0` (`REALMISMATCH`) and 4 partial at the complex points;
  after 47/47 right at the complex points and on the whole real line (40 with `y = R/co`, 7 with
  a branch).
* a138's survey, every default-mode E answer whose input has a radical (1094 inputs,
  `sign/surveyrad_*`): no decision changed; 25 outputs differ — `y = R/co` in 6 (0202, 0271,
  0720, n389, n391, n396), p05's branch, 14 long sums now term by term, and 4 only in the time of
  an abandoned antiderivative search (load) — and the 5 `REALMISMATCH` of the survey (0271, 0720,
  p05, n391, n396) are now right on the whole real line.
* the 1078 E vectors of `tests/integrals.txt` with a radical (default mode, `sign/benchrad.jsonl`,
  `adc_benchrad.jsonl`): all E; 541 printed antiderivatives parsed and right at the complex
  points, 529 on the real line (1 with a branch: `exp(x^2)*sqrt(x^2)`); one `REALMISMATCH`,
  `(acos(x)+asin(x))*x` at `|x| > 1`, the same output as before a139 (the input is `πx/2` there
  but each inverse function is complex: outside the real domains of the functions).

## 2. Long sums: term by term first

`rtb` (all four modes) now runs `CLI/LongSum.lean` first on a sum of at least `longSumMin = 6`
top-level terms: the terms in turn, stopping at the first without an answer.
* default: a term is elementary by a certified antiderivative of `integrateCore`, else by a
  certified "elementary" of `totalPE`; `--total`: by `totalPE`; `--ref`/`--nocert`: by `refTextE`
  (with the mode's search and certificate flags).
* every term elementary: the sum is (`HasElementaryIntegral.add`, `over_ext`; the display of
  `termwise` / of `totalPE`'s sum block);
* exactly one term not elementary, certified by the reference function in the field of its own
  nodes (`refNot`), every other term elementary: the sum is not (`termwise_not` with
  `hei_iff_steps` — the argument of a127's `termwiseRef` with the terms as its parts; grouping by
  common nodes is not needed for this direction: `f₁ + f₂` elementary with `f₂` elementary gives
  `f₁` elementary over the field of the sum, hence over its own field);
* otherwise (a term without answer, two terms not elementary) the chain runs as before.

a138's 40 long sums, four modes, before (rtb-a138 = dc5bd47) → after, 40 s limit (`ls_before.jsonl`,
`ls_after_final.jsonl`, `gen/lscmp.py`):

| mode | answered | wrong | median time | slowest answered |
|---|---|---|---|---|
| default | 30 → 40 | 0 | 3.6 → 0.3 s | 1.6 s |
| `--total` | 32 → 39 | 0 | 1.7 → 0.3 s | 4.1 s |
| `--ref` | 30 → 40 | 0 | 0.8 → 0.2 s | 1.5 s |
| `--nocert` | 30 → 40 | 0 | 0.4 → 0.1 s | 0.2 s |

No answer changed. `n333` stays unanswered in `--total` (its radicals `x^(1/3)`, `√x log x` are
merged into powers of `x^(1/6)` and one term is outside `totalPE`). **q12** (the 10-term trig/hyp
sum with no answer in any mode at 40 s) is E in 0.2 s (default) — the whole sum was one group of
`termGroups` (eˣ sin x links the sine and exponential terms), decided as one slow integrand.

## Left

* The 109 inputs refused only after the full 16 s (`sin(x) asin(x)`: `--quick` and `--ref` give
  no answer in 60 s; `--total` "outside the class" after 16 s): not investigated (the Mac was
  needed for the benchmarks). The routes that burn the budget are inside `refTextE`'s chain.
* `n333 --total`; two or more radicals needing a branch get a note only.

## Vectors

`newvectors.txt`: 50 vectors answered in all four modes (26 radical-sign inputs, 23 long sums
of a138's family not yet in its vectors, q12); `newvectors-proposal-only.txt`: 11 radical-sign
inputs right in the default, `--total` and `--ref` modes and "outside the class" in `--nocert`
(`√(x²(x²+1))`, `1/√(x²(x²+2))`, `√((x²+1)/x²)`, `√(−x⁴−2x³+3x²)`: `--nocert` has no reading of a
radicand with a square factor without certificate data — a coverage gap of `--nocert`, not of
this round); `display-only-inputs.txt`: 9 inputs answered by the default mode only (sympy's forms
of the derivatives of `eᵏˣ acsch(…)`, `eˣ asinh(1/(x−2))`, `√(4x²) cos x`, `acsch(2x+1)`,
`√(x²(x²+1)) e^{x²}`; `--total`/`--ref` "outside the class"), used for the display checks only.
