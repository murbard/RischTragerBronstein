# verified-risch port notes (a153, 2026-12-17)

Source: https://github.com/juniper-here/verified-risch at commit
5094a236c4c65b759959521ecb2a87473c540e43 (Apache License 2.0, copyright line of the LICENSE
template unfilled, no NOTICE file; no per-file copyright lines). Taken: their `compare/`
harness (rubi_extract.py, run_rtb.py, run_cas.py, summarize.py) into `scripts/rubi/`, and their
audit scripts (audit/RtbAxioms.lean, audit/RtbAxiomsTargeted.lean, scripts/PrintAxioms.lean,
scripts/DepCode.lean, scripts/dep_scan.py) merged into `scripts/audit/Axioms.lean` and
`scripts/audit/audit.py`. Each file carries a header with the origin, the commit, the licence
and the list of changes; NOTICE and README say so. Not taken: their `VerifiedRisch/` core
library (re-derives what we have), `AntiderivCheck/` (dropped by decision: our certificate
theorems already prove F′ = f in the differential field, and the transfer to real functions is a
one-time model theorem, agent a150), `node_tests.tsv`/`run_node_tests.py`/`lean_check.py`/
`check_known.py` (tied to their node tests and AntiderivCheck), `fricas_check.py` (hard-coded paths
of their machine; FriCAS is not installed here), their results files, and no GitHub Actions
workflow (the library does not build on a CI runner).

## Audit (scripts/audit/, run 2026-12-17 on the Mac mini clone of 133e4b9)

`python3 scripts/audit/audit.py`: source scan, then the Lean half on every built module, in about
five minutes after the import (~15 GB resident at peak, mostly mapped .olean pages).
* Source scan: 2460 files, 50 findings, all at known places: 49 `partial def` (the CLI parser and
  front-end readings in `CLI/Parse.lean`, `Main.lean`'s REPL, the unverified Zassenhaus factoriser
  `Algebraic/NFRootsZ.lean`, the untrusted `RFP` arithmetic of `Mixed/MTRedFast.lean`) and the
  axiom `RTB.Schanuel.schanuel`. No `sorry`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque` anywhere in the library sources.
* Lean: the only axiom declared in the library is `RTB.Schanuel.schanuel`; it is used by 23
  declarations, all in `Transcendence/SchanuelLog.lean` (14) and `Mixed/SchanuelReal.lean` (9);
  no other declaration of the library depends on it. 52537 theorems and 29666 definitions (plus
  the 3 deferred modules) use nothing beyond `propext`, `Classical.choice`, `Quot.sound`
  otherwise: no `sorryAx`, no `Lean.ofReduceBool`/`trustCompiler`. 178 headline theorems in the main run (205 lines with the deferred run, `axioms.txt`) (the
  README status table, verified-risch's list, the spec-review additions `integrateTF_some(_sem)`,
  `antiCheck_spec`, `super_decides_pow(_gen)`, `hypDecideAll_spec`, `front_sound`,
  `Problem.decideClass_spec`, and `uRun_spec`, `uDecideS_spec`, `elMW_valid`) all on the three
  standard axioms (`axioms.txt`). Not found: `elT_decides`, `elT_decides_cert` (module
  `Mixed.LTMain` is not built on the Mac) and two README tokens that are not theorem names.
* Opaque declarations (from `partial`): `CLI.Parse`, `Mixed.MTRedFast`, `Algebraic.NFRootsZ`,
  plus a derived `Repr` instance in `Mixed.UnifiedNestEx`.
* **Finding 1: the root module does not elaborate.** `Mixed/KXPellExample.lean` and
  `Mixed/KXMWExample5.lean` both declare `Curves.MT.KXEx.hcst5` (same namespace, both imported by
  `RischTragerBronstein.lean`), so `import RischTragerBronstein` fails with "environment already
  contains 'Curves.MT.KXEx.hcst5'". The audit works around it (KXPellExample and its importers in a
  second run); the fix is a namespace rename in one of the two files.
* **Finding 2: 64 root modules are not built on the Mac** (19 without .olean, 45 importing one of
  them): the heavy examples (`Torsion.TriExample`, `EllElemExample`, the `NKInf*ExRes/ExThm`
  families, `Algebraic.Sup*Example`), but also `Mixed.LTMain` (headline `elT_decides`),
  `Mixed.KYWit`, `KZWit`, `KVWit`, `Mixed.CurveRdeFast(+Examples)`. These were not audited.

## What verified-risch found about rtb, SymPy and FriCAS (their docs/COMPARISON.md, docs/FRICAS_DRAFT.md, docs/RTB_AUDIT.md, docs/RTB_SPEC_REVIEW.md at 5094a23)

Their comparison (14 Dec 2026) ran rtb at our commit abeb546, FriCAS 1.3.10 `integrate` and
SymPy 1.14 `risch_integrate` with 30 s each (rtb inside its own 16 s limit), 2 GB for the CAS.

* **rtb: no wrong answer** on either set. On our `tests/integrals.txt` (3432 vectors then):
  rtb 3421 agree, 0 disagree, 3 no decision, 8 timeouts (the 30 s harness limit). On Rubi's
  "0 Independent test suites" (1719 kept of 1872, parameters replaced by small primes): rtb
  1572 E / 86 N / 27 no answer / 34 time; its 18 "disagreements" are all label errors of the
  harness (Rubi's hypergeometric/version-switch answers, elementary once the parameters are
  numbers: `1/(3x⁴+7)`, `sin²x`, `log(log x)²/x`, `(2^{3x}+1)⁵`, …). rtb's 61 refusals there:
  34 on the 16 s limit (cube/fourth roots of polynomials, trig with radicals; FriCAS answered
  19 of those), 27 "no answer" (several different radicals, a radical inside exp/log, trig of
  non-linear arguments, inverse trig with a non-conic radical, "no answer at this bound").
* **SymPy `risch_integrate`: 12 wrong "non-elementary" claims**, mostly `exp(x + exp(x))`-type
  integrands (the structure-theorem step does not rewrite exp(x + exp x) as eˣ·exp(eˣ)), plus a
  missed zero test on constants (`exp(x log 4 − 2x log 2)/x`) and `1/(exp(√3 x)+1)` (it marks
  ∫1 dx non-elementary). SymPy decides only ~1/3 of the Rubi set.
* **FriCAS: 2 wrong unevaluated integrals** on our set, both radicals over an exponential over a
  radical: `(2x−1)e^{√x}/(4√x (x+√x)^{3/2})` (antiderivative `e^{√x}/√(x+√x)`) and a
  sibling; FriCAS returns `integral(...)`, which by its own convention claims non-elementarity.
  Smallest case: `D(exp(√x)/√(√x+1))`. Their FRICAS_DRAFT traces it to `hdenom` in
  `oderf.spad` (PrimitiveRatDE, unchanged since Bronstein's 2007 Axiom code): the denominator
  bound of a rational ODE solution ignores the poles of the right-hand side when they sit at a
  root of a balanced factor of the leading coefficient, so `ratDsolve` misses `1/(x−1)` and the
  parametric Risch DE "has no solution". They have a three-line patch (pass the RHS denominator
  to `balancedFactorisation`), regression-checked on FriCAS's integ/lode tests, and a second,
  unrelated `ratDsolve0` gap; nothing had been posted upstream. FriCAS answered 1185 E / 1153 N
  of our set, with 698 no decision and 338 timeouts; 21 disagreements with our labels, of which
  17 are a reading difference: FriCAS reads √((x−5)²(1−x³)) as (x−5)√(1−x³), rtb as
  |x−5|√(1−x³) (both consistent; they integrate different functions).
* **Their audit of our repo at abeb546** (RTB_AUDIT.md): full build 2 h 55 min on 4 cores /
  15 GB; 14 example modules OOM-killed (4 still OOM alone: `Torsion.EllElemExample`,
  `Mixed.NKInf2NExRes`, `Mixed.NKInfRVExpExRes`, `Mixed.NKInf2KExpExRes`); all 27 headline
  theorems + `erf_not_elementary` on the three standard axioms (before Schanuel was added).
* **Their spec review** (RTB_SPEC_REVIEW.md): the headline theorems are decisions, the
  antiderivatives come from `integrateTF_some(_sem)`, `antiCheck_spec` etc., which they asked to
  add to the audit list (done in our `scripts/audit/headline-extra.txt`); the "eventually
  answers" theorems have an uncomputed N₀, soundness at every bound being separate
  (`hypDecideAll_spec`, `elM_sound`, `front_sound`, `decideTotal_mono`); `super_decides` covers
  power k = 1 only, the README row's general k is `super_decides_pow(_gen)`; for
  `NestTower`/`NestMTower`/`MixTower` with fixed constants they found no lemma that a realization
  exists (non-vacuity rests on the mathematics); whether the real functions of a formula form a
  realization is not proved in Lean (the front reading; agent a150's model theorem addresses this).

## Rubi differential run (scripts/rubi/, 2026-12-17, binary of commit 133e4b9, default mode)

Inputs: Rubi's MathematicaSyntaxTestSuite at 32b79ce (MIT): all 1719 problems of "0 Independent
test suites" that `rubi_extract.py` keeps (the same 1719 as verified-risch's run), plus random
samples (`--seed 1`) of 700 from "2 Exponentials" + "3 Logarithms" (4050 problems) and 500 from
"1 Algebraic functions" (25854 problems): 2919 integrands. One `rtb --time` process per integrand,
30 s per process (rtb's own limit 16 s), `nice -n 15`, one at a time on the Mac mini.

| set | n | E | N | time | no answer | WRONG |
|---|---|---|---|---|---|---|
| independent suites | 1719 | 1574 | 86 | 35 | 24 | 0 |
| exp + log sample | 700 | 276 | 329 | 49 | 46 | 0 |
| algebraic sample | 500 | 412 | 53 | 20 | 15 | 0 |
| total | 2919 | 2262 | 468 | 104 | 85 | 0 |

* **No wrong answer.** No rtb N meets a verified elementary Rubi reference; every rtb E on an
  E-labelled problem agrees with Rubi (2181 references verified numerically by `check_rubi.py`,
  8 not checkable: 3 references for another parameter regime or a parse of `0`, 5 with
  exponents like 2^(7429x) beyond the 30-digit check). All 73 "rtb E, Rubi N" are Rubi's
  hypergeometric/incomplete-gamma forms for symbolic parameters that are elementary once the
  parameters are numbers (`1/(3x⁴+7)`, `x⁵√(3x+2)`, `(3 log(5x⁷)+2)¹¹/x⁴`, `2^(35x+21)(13x+11)¹⁷`, …).
  All 468 rtb N carry a certificate tag and Rubi's answer uses special functions for every one.
* **SymPy 1.14 `risch_integrate`** (20 s, same inputs): on the independent suites 548 E / 40 N /
  1127 no decision — the same counts as verified-risch's run; its only conflicts with rtb are its
  known wrong N on `exp(x+exp x)` and `(eˣ−e⁻ˣ) log(e²ˣ+1)` (rtb E, certified). SymPy answers 9
  integrands rtb refuses: `5^(2+3/x)/x⁷`, `2^(3+5/(11x+7))/(11x+7)⁶` and two siblings, four
  `log(c·x^k)`-power products (rtb hits its 16 s limit or the parser's "normalized" refusal),
  `(3 log(56994475926865715 (13x+11)^323)+2)⁴`. FriCAS is not installed on the workstation.
* **Refusals, by cause** (189 = 104 time + 85 no answer):
  - 99 × rtb's 16 s limit, 5 × the 30 s process limit: products of different linear radicals
    `(3x+2)^(1/3)(7x+5)^(2/3)/(13x+11)`, `(3x+2)^(−5/2)(7x+5)^(−7/6)` (genus 0, the radicals are
    the same curve after a change of variable); powers of quadratics with high exponents
    `1/((3−2x)^(21/2)(2x²+x+1)¹⁰)`; `x·(3 log(5x¹³)+2)/(11x¹⁷+7)²`-type integrands with large
    degrees; trig with radicals `cos²x/√(cos⁴x+cos²x+1)`; mixed radicals with a third root.
  - 35 × "unsupported: the logarithm of a constant": `a^(r(x))` with `r` a non-polynomial rational
    function (`5^(2+3/x) x²`, `2^(3+5/(11x+7))/(11x+7)⁶`): the constant `log 5` sits in a
    hyperexponential's η with a pole. The single largest new practical gap in the exp/log sample.
  - 29 × "several different radicals" (√x·(1−x)^(1/4)…, `√(−x²+√(x⁴+1))`, `x^(3/2)(2−3x²)^(−2)(5−7x²)^(−1/2)`).
  - 6 × "a root of a constant that is not a perfect power in Q": radicals equal up to a constant
    factor, `(13x+11)√(5x²+3x+2)/(35x²+21x+14)^(3/2)` (35x²+21x+14 = 7(5x²+3x+2), so √7 is needed),
    `√19 (17x+13)(3 log(5(11x²+7)²³)+2)/(361 x^(3/2))`, `1/(3·5^(3/7)(x⁷)^(3/7)+2)`.
  - 4 × the parser's "normalized:" message on products of powers of `log(c x^k)` with two
    different logs (`(3 log(5x¹⁷)+2)¹⁹(11 log(13x²³)+7)`: log 5 and log 13 constants).
  - 2 × "no answer at this bound": `2^x/√(3·4^x+2)`, `4^x/√(2+3/2^x)`.
  - 2 × sines/arctangents together with a non-conic radical, 2 × "the reading of the radicals",
    3 × trig with logarithms, 1 × trig of non-linear arguments, 1 × radical inside exp/log
    (`exp(x)·asin(tanh x)`).
* **Proposed vectors**: `rubi-newvectors.txt`, 1902 `E | …` lines (rtb E with a certificate tag,
  under 5 s in the default mode, Rubi's reference verified, integrand not already in
  `tests/integrals.txt` as a SymPy expression), each with its Rubi file:line and reference. Not
  benchmarked in the four modes: a subset should be taken (say 100–200, one per Rubi section) and
  run through `scripts/bench.py` in all four modes before appending; if appended, keep the MIT
  attribution of the Rubi suite in NOTICE.

## The untrusted printer (where it sits, what a re-parse check would need)

The certified objects are data: `LC m` codes and the witness of `integrateTF`/`frontIntegrate`
(`ADW`), `CurveWQ` (radical curves, `renderCurveW`), `KAntiR` (one radical with log sums,
`antiStr`), the trig and change-of-variable answers, and so on. What `rtb` prints is produced from
that data by about fifteen String functions (`Mixed/FrontIntegrate.lean`: `showLC`,
`nodesRender`, `ADW.render`, `renderCurveW`; `CLI/Parse.lean`: `polyStr`, `antiStr`, the
`"sum over the roots a of …"` printers around lines 4230/4389/4541/5797, the trig/substitution
printers, `radSignLines` in `Main.lean`), none of which carries a theorem. A wrong printer would
show a correct certificate as a wrong formula. A re-parse check is not cheap: (1) the printed
language is larger than the input language (`tK := …` bindings, `y` with `yⁿ = s(x)`,
`sum over the roots a of P of R(a)·log(…)`, `[t0 := a]`, `with u = tan(x/2)`), so the
`partial` parser `pExpr` cannot read it; (2) it needs, per printer, a total parser back into the
certified datatype and either an exact equality test at run time or a round-trip lemma
`parse (show d) = some d`. A cheaper partial step: for answers without root sums (no
`sum over the roots`), parse the printed formula with the existing parser after substituting the
`tK :=` and `yⁿ =` bindings and compare it with the certified term by the exact zero test of the
tower (`MO`) — this covers exp/log towers and one-radical answers, not root sums.
