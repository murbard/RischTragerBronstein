<!-- a227. This section STARTS a new notes file, `notes/totality-census.md` (the header of
`Mixed/CompleteX.lean` refers to it). It continues no existing notes file; the README section
"The total decision" (classes of `Mixed/Complete*.lean`) is what it measures. -->

# Totality census (2026-12-24, a227, tree faf1f18)

## What is measured

A *class* is a Boolean function of the input for which a theorem says: the decider answers
(`cls e → (D e).isSome`), and the answer is the decision (`decideClass_spec`). The tool answers many
more inputs through *partial* deciders (`UOK D`, `UCorrect`: every answer is the decision, but
nothing says when there is one). The census counts, for the 6296 vectors of `tests/integrals.txt`,
which are in a class, and for those that are not, which route answers them.

* **Class evaluator**: `ClassEval.lean` (executable `clseval`; the `ClassEval.lean` the README
  mentioned is in no commit). It parses the input with `RTB.CLI.parse` and reads it as the tool's
  first readings do (`PE.toUE`; `PE.toTE`, `PE.toUTrig` on `polyBase`, `PE.toUTN` on
  `trigBasesOf`; `curveOf`/`PE.toEExy` for `where`), then prints each class function as a flag. No
  decider runs. `clseval --run` prints the value of the total decision instead.
* **The class is measured on the input as parsed**, not on what the routes of `Main.lean` rewrite it
  to before a decider sees it. An input that the tool rewrites into a class (a product of radicals
  read as one radical, `2^x` read as `exp(x log 2)` …) counts as *outside*: no theorem covers the
  rewriting as part of a total decision.
* **Route** of a vector: the first certificate tag of the answer (`scripts/census/routekey.py`), in
  the default mode (a221's dump of faf1f18, 30 s) and in `--nocert` (a227's dump, 60 s). In the
  default mode an elementary answer usually carries the tag of the *integrator* (`Lev.spec`,
  `integrateTF`), not of a decider: the `--nocert` table is the one that names the deciders.
* Scripts: `scripts/census/census_run.py` (runs `clseval`, one JSON line per vector),
  `census_tab.py` / `mkreport.py` (tables). Time limit of a class check: 180 s (1800 s for 8 slow
  vectors); 6 vectors stay unknown.

## Result

| | vectors |
|---|---|
| all | 6296 |
| in a class of faf1f18 (`Problem.cls`, `clsR`, `clsRP`, `clsRG`, `clsD`, `Problem0.cls`, `clsK`) | 2765 |
| added by `ProblemX.cls` (this work) | 608 |
| **in `ProblemX.cls`** | **3373** (53.6 %) |
| class check over the time limit (unknown) | 6 |
| outside every class | 2908 |

By kind of input: unified expressions 4607 (3005 in the class), sines and cosines 1465 (332),
`where`-curves 224 (43).

The 2908 outside are all answered by partial deciders or integrators (default mode: 1534 *not
elementary*, 557 with a certified antiderivative, 790 *elementary* without antiderivative, 29
without certified answer).

Classes of faf1f18, first theorem that applies:

| theorem | sub-class | vectors |
|---|---|---|
| `Problem.decideClass_spec` | `uClass` 1341, `clsHalf` 63, `clsCurve` 43, `clsL0` 27, `clsL` 16, `clsE0` 15, `clsR2` 15, `clsInv` 14, `clsA0` 8, `clsTan` 6 | 1548 |
| `Problem.decideClassR/RP/RG_spec` | `clsRT` 93, `clsRTP` 12, `clsRTG` 2 | 107 |
| `Problem.decideClassD_spec` | `normDep` then `uClassC`/`clsRT` | 836 |
| `Problem0.decideClass_spec` | `uClass0` 128, `tClass0` 127 | 255 |
| `Problem0.decideClassK_spec` | `tClassKL` 8, `tClassKK` 6, `kkClass` 5 (`klClass` 0) | 19 |

Added by `ProblemX.decideClass_spec` (first sub-class that applies):

| sub-class | vectors |
|---|---|
| `normDep`, then `clsU2` (the normal form, then readings) | 182 |
| `twrRead`, then `clsU0` | 115 |
| `asRead`, then `clsU0` | 106 |
| `daPost`, then `clsU0` | 53 |
| `mrgRun`, then `clsU0` | 20 |
| two readings, then `clsU0` | 13 |
| `runTrigN` over `clsU2` (several arguments) | 70, of which 33 need `clsXP` |
| `runTrigG` over `clsU2` (one argument) | 45 |
| `hDecideG` over `clsU2` (`tan(x/2)`) | 4 |
| `clsXP` on a unified expression (no sine or cosine) | 0 |

## The three families, and why these

The partial routes are of three sorts, and only the first can have a class today:

1. **A reading, then a decider that is total on its class.** `R : (UE → Option Bool) → UE →
   Option Bool` with `UOK D → UOK (R D)`. The answer exists as soon as the checks of the reading
   pass and the expression read is in the class of the decider. This is a check on the input.
2. **A search for a certificate** (`uDecideS`: a non-torsion or a torsion certificate;
   `nestXDecideN`, `acsDecideP`, `akcDecideA`, `uDecideSQ`, `nqDecide` …). The class would be "a
   certificate exists and the search finds it": a theorem of existence (as `certExists_of_curve`
   for curves over `ℚ`), route by route. Not a check on the input.
3. **A checker of a proposed antiderivative** (`Lev.spec`, `apRun_anti`, `asAnti_eq`,
   `exAntiFindN_deriv`, `rtDecideE`): answers *elementary* only. A class needs the other half of
   the decision.

Families of sort 1 proved total here (`Mixed/CompleteXR.lean`, `CompleteXP.lean`,
`CompleteX.lean`):

* **(F1) Readings of a unified expression, once or twice, before the classes proved apart**
  (489 vectors): `CX.rdX` = `twrRead` (`v = exp x`, `u = log x`, affine changes), `daPost` (a
  constant factor out), `mrgRun` (exponentials merged), `asRead` (a line of a conic as the
  variable), also after `normDep`. Decider `decU2`, class `clsU2`; `decU2_total`, `decU2_ok`.
* **(F2) Sines and cosines over that class** (119 vectors): of several arguments (`runTrigN`, not
  in any class before), of one argument (`runTrigG`), `tan(x/2)`, `tan x`, each read expression
  decided by `decU2`.
* **(F3) Sums of exponentials of polynomials over `ℚ(i)`** (`xpDecide`; 33 vectors, all through
  F2): `clsXP`, `xpDecide_total`.

The construction (`namespace Uni.CX`): a class `C` is itself a decision function `ofCls C`
(`some true` on the class); **the class of a reading `R` over `C` is `clsOf R C e :=
(R (ofCls C) e).isSome`**; `Mono R` says that `R D₂` answers wherever `R D₁` does when `D₂`
answers wherever `D₁` does; **`clsOf_total`: `Mono R`, `D` total on `C` ⟹ `R D` total on
`clsOf R C`**. `Mono` is a property of the *definition* of the reading and is proved by unfolding
(`mono_twrRead`, `mono_daPost`, `mono_mrgRun`, `mono_asRead`; `runTrigN_dom`, `runTrigG_dom`,
`hDecideG_dom`, `tDecTanG_dom`). So a further monotone reading costs one lemma of ten lines, and
no new theorem about integration.

**Not monotone**: `cfLin` (`D r == some true`) and `sgnQDecide` (two branches whose answers must
agree) compare the *values* of the answers; `asRead2`, `depPostCF`, `depPostCFK` use them. The
class function cannot stand for the decider there. A potential measured on the first 442 vectors
outside (not a class: an upper bound): `depPostCF` 63, `asRead2` 41.

**The theorem.** `ProblemX` = `uni e | trig e | curve Fq e | trigB b e | trigN bs e`;

```
theorem ProblemX.decideClass_spec {Kc E : Type} … (p : ProblemX) (h : p.cls = true)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (v : E) (hv : p.Model Kc E v) : p.decideClass h = true ↔ HasElementaryIntegral v
```

with `cls_ofP_RG`, `cls_ofP_D`, `cls_ofP0_K`: `ProblemX.cls` contains `Problem.clsRG`,
`Problem.clsD`, `Problem0.clsK` (hence every class proved before). Limits of the statement, as
for its parts: models in `Type` (the universe of `UOK`); for a unified expression the models are
those of the function semantics `Problem.ModelF` (needed by `normDep`) — for `e` in `clsU2`
every model of `Problem.Model` will do (`decideClass_uni_spec`).

**One clause of `clsXP` runs a decider.** A term of character zero must be elementary
(`decT = some true`, `Tower.decideExp`): `clsXP` is a check on the input for the terms of non-zero
character, and for the others it is the statement "this term is elementary", computed. The clause
is needed: `xpDecide` gives no answer when a term of character zero is not elementary.

## Check of the total decision on the vectors

`clseval --run` evaluates `ProblemX.run` (the function of the theorem, compiled) on the vectors
of the class and compares with the expected answer: Run on 1301 of the 3373 vectors of the class (`clseval --run`, 30 s per vector for class check and decision together, on a VM at load 50–65; stopped there for time): **1077 give the expected answer, 0 another answer, 0 no answer, 224 exceed the 30 s** (curves `where`, radicals of degree ≥ 3, `√` over `exp`: the total decision is the function of the theorem, not the fast route of the tool). The other 2072 vectors of the class were not run..

## The largest families outside (what a next extension would need)

By route of `--nocert`, vectors outside the class (all routes: `census-by-route-nocert.tsv` in
a227's deliverables). **The columns "sort" and "what a class needs" are a227's reading of the
docstrings of the routes, not of their proofs: a first triage, to be checked route by route.**

| route | outside | sort | what a class needs (conjectured) |
|---|---|---|---|
| `uDecideS` | 183 | 2 | existence of the certificates the search looks for |
| `nestXDecideN` | 161 | 2 | a class for nested exponentials and sines `exp(cos(log x))` |
| `uDecideSQ` | 94 | 2 | `√` over an exponential with a polynomial part: the reading to the inputs of the proved deciders is in no class |
| `nqDecide` | 77 | 2 | nested square roots `√(x + √(x²+1))` |
| `tDecideT4` | 72 | 1 | sines of `exp x` and of `x` together: a reading over `xbDecideC2`; the class of `xbForC2` is missing (what `clsXP` is for `xpDecide`) |
| `apRun_anti`, `asAnti_eq`, `rtDecideE`, `exDecideN` | 59 + 26 + 58 + 36 | 3 | the *not elementary* half |
| `acsDecideP`, `akcDecideA`, `akzDecideX`, `uDecideCurveNF` | 50 + 37 + 30 + 28 | 2 | curves and conics over a number field `ℚ(√2)` (`decideTotal_decides` is over `ℚ`) |
| `asTqS`, `asMore`, `asnTP3`, `asNew` | 46 + 45 + 18 + 17 | 1 | arcsines with other nodes; `asRead2` is not monotone (above) |
| `sfDecide` | 43 | 1 | sines of `x + √2` |
| `tlChain`, `tqChain`, `npChain` | 40 + 39 + 21 | 1 | chains of substitutions: monotone if each link is |

If the sort-1 rows are what they seem, about 400 vectors (`tDecideT4`, `as*`, `sfDecide`, the
chains, `uDecideRelXEWK` 37, `daDecide` 18) are within reach of the same construction: a `Mono`
lemma per reading and, for `tDecideT4`, a class for `xbForC2`.

<!-- a235: this section continues notes/totality-census.md (append at its end) -->

## Extension of 2026-12-25 (a235, tree 05ba615): `ProblemW`, existence for `uDecideS` and `uDecideSQ`

### Why the two routes had no class

`uDecideS` is `uDecide` with a search that only proposes certificates. In `--nocert` the tag
`uDecideS` is `uDecide` without the search, which is total on `uClass` (the class of
`Problem.cls`). So the vectors answered by `uDecideS` and outside every class are
outside **because the tool rewrites the input before it calls the decider**, not because a
certificate is missing: of the 183 of the first census, about 88 are `where` curves read in the
variable `y`, 9 are products of two square roots read as one, 13 are sign readings of
`sqrt(x^2)`, and the rest are sums decided part by part and readings with a numerical or a
branch hypothesis. A class for them is a class for the *reading*, with a theorem about the
input as given.

`uDecideSQ` (`e₁ √a` over one exponential) is the first of several routes. All but two of them
answer when a Manin certificate is found by a search and passes its check. That a certificate
exists whenever the answer is *not elementary* is the theorem of the kernel of Manin's map, which
the library does not have. The two routes that need no certificate are the conic (`keConic`:
`a` of degree 2 in the exponential, no pole) and the residue test with poles (`kxDecidePellE`,
branch `kxConst` false: a pole whose squared residue is not a constant).

### What is proved (`Mixed/CompleteXW.lean`, `CompleteXS.lean`, `CompleteXY.lean`)

| class (a Boolean function of the input) | "an answer exists" | correctness |
|---|---|---|
| `CW.clsLog Q e`: integrand `e` in `x`, `y`, `log x` on the curve `log x = Q(y)`; the reading `LS202.lsRead` exists and the tree read is in `clsU2` | `CW.decLog_total` | `CW.decLog_spec` (a202's `lsDecideD_spec` with `decU2`) |
| `CW.clsExp N M e`: integrand in `x`, `y`, `exp(j x)` on `N(y) = eˣ M(y)`; the reading `CW.rdE` exists, the checks `EC215.ecrOK` pass with the Bézout pair computed by `CW.bez`, and the tree read is in `clsU2` | `CW.decExp_total` | `CW.decExp_spec` (a215's `ecrSpec` with `decU2`, and `CW.rdE_val`: the value of the tree read is the value of the integrand as given) |
| `clsOf pfRd clsU2`: a product of two square roots read as one fresh square root (`pfRun` at the first candidate of `pfCands` that passes), the expression read in `clsU2` | `clsOf_total mono_pfRd decU2_total` | `pfRd_ok` (a165's `pfRun_spec`) |
| `clsSQC`: `e₁ √a`, `a` of degree 2 in one exponential, no pole, the conic not degenerate, both leading-side tests decided | `uDecideSQ_totalC` (from `keConic_isSome`, `conicDry_dom`, `frontSqrtPEvenWith_dom`, `runSqrtG_dom`) | `uDecideSQ_spec` (existing) |
| `clsSQR`: `e₁ √a` over one exponential with poles, one of which has a non-constant squared residue | `uDecideSQ_totalR` (from `resDry_dom`) | the same |

`ProblemW` = `X p` (a problem of `ProblemX`) | `uni e` (decided by `decW` = `decU2`, then `pfRd
decU2`, then `uDecideSQ`; class `clsW`) | `logCurve Q e` | `expCurve N M e`.
**`ProblemW.decideClass_spec`**: on `ProblemW.cls` the total decision is `true` exactly when the
value has an elementary integral, in every model in `Type` (for `uni`: the models of
`Problem.Model`; for the curves: `x′ = 1`, `x t′ = 1`, `Q(y) = t`, resp. `t′ = t`, `t ≠ 0`,
`N(y) = t M(y)`, the field generated by `x, y, t` over the constants). `ProblemW.cls_X`: the class
contains `ProblemX.cls`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The technique for `uDecideSQ` is a *dry solver*: the front end `frontSqrtPEvenWith` is
parametrized by its solver, and its checks do not depend on the solver; `conicDry` and `resDry`
answer exactly on the conditions under which the real solvers answer without a certificate, so
the class is "the front end answers with the dry solver", a check that runs no Risch equation
and no search.

### Result (census of `tests/integrals.txt` at 05ba615: 6531 lines, 6522 distinct formulas)

Counts over distinct formulas, as in the tables above (the "3373 of 6296" of the first census is
3373 of the 6287 distinct formulas of faf1f18).

| | faf1f18 (a227) | 05ba615 before | 05ba615 with `ProblemW` |
|---|---|---|---|
| distinct formulas | 6287 | 6522 | 6522 |
| in a class proved before a227 | 2765 | 2788 | 2788 |
| added by `ProblemX.cls` | 608 | 623 | 623 |
| added by `ProblemW.cls` | — | — | **153** |
| in a proved-total class | 3373 | 3411 | **3564** |
| unknown (class check over the limit) | 6 | 7 | 7 |
| outside | 2908 | 3104 | 2951 |

(The column "before" is the same run read without the flags of `ProblemW`: one census, not two.)

The 153 by sub-class: `clsLog` 49, `clsExp` 49, `clsSQC` 27, `pfRd` 15, `clsSQR`
13. By the route that answers them in `--nocert`:

| route (`--nocert`) | lines | outside before | newly in the class | outside now |
|---|---|---|---|---|
| `uDecideS` | 693 | 184 | 80 | 104 |
| `uDecideSQ` | 138 | 94 | 26 | 68 |

(The other 47 vectors of `ProblemW.cls` are answered by other routes of the tool in
`--nocert`: `uDecideRelXEWK`, `exDecideN`, `rtDecideE`, …; they are in the class because the
class is on the input, not on the route.)

Time limit of a class check 180 s; 10 of the 16 that exceeded it were run again with 1800 s
(900 s for four), the six others are those unknown in the first census. VM at load 30–70.

### Check of the total decision on the new class

`clseval --run` (the function `ProblemW.run` of the theorem, compiled) on the 153 vectors, 300 s
per vector: **147 give the expected answer, 0 another answer, 0 no answer, 6 exceed
300 s** (all 6 in `pfRd`: the expression read goes to the general deciders of `clsU2`).

### Not done, and why

* `uDecideSQ`, 68 vectors: a Manin certificate is needed (odd degree, even degree ≥ 4, or
  poles with constant residues). Existence = Manin's kernel theorem; not in the library.
* `uDecideS`, 104 vectors: (a) sign readings of `sqrt(x^2)` and other readings that compare
  the answers of two branches (not monotone); (b) sums decided part by part across routes
  (`termwiseRef` works on the parsed expression and gives no answer when two parts are not
  elementary: a class would be "at most one part not elementary", which is the decision itself);
  (c) curves `where` read by `EC215.ecrSpecN` / `xrSpecN` (a realization hypothesis on the read
  tree, no theorem about the integrand as given) and curves in several exponentials; (d)
  readings with a numerical guard or a branch hypothesis.
* The class of `clsExp` asks for an integrand written with `x`, `y`, `exp(j x)`, `j ∈ ℤ`; the tool
  also accepts `exp` of other arguments there.
* `Main.lean` is not changed: the tool does not print "in the total class".
