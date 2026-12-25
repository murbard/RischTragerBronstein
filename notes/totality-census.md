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

<!-- a236. This section CONTINUES `notes/totality-census.md` (append at its end). -->

## The route `nestXDecideN`, and the class line of the tool (2026-12-24/25, a236, tree 05ba615)

### 1. Why `nestXDecideN` has no theorem of existence, and what it has instead

The census lists `nestXDecideN` as the second largest route outside the classes (195 vectors with
the tag `nestXDecideN 1`, 12 with the depth-5 search `nestXDecide`) and asks for "a class for
nested exponentials and sines". Read from the proofs and not from the docstrings, the situation
is this.

* **Depth 1 is the route `nestQ` of the tool** (`Uni.NE.nestQCert`, a221). Its only certificates
  are the exact derivatives `f = q F′` without remainder. The candidates `F` come from
  `NE.exCands`: products `(t/u′)·u` for a term `t` and a node `u`, **combined by a least squares
  fit in floating point** (`solveQ`, `lsq`, `rowsX`), with a floating-point test of
  proportionality in the cancellation (`ratioQ`) and rational reconstruction (`ratOfF`).
* The operations of `Float` are opaque to the kernel. No theorem can say that `exCands f`
  contains anything, for any `f`. **So no class of inputs, however small, can be proved to be
  answered by `nestXDecideN`**: the obstacle is not the size of the proof.
* What is proved (`Mixed/CompleteNX.lean`):
  - `nestXDecideN_one_iff`: `(nestXDecideN 1 search cert f).isSome ↔ ∃ FR ∈ exCands (push f),
    FR.2 = 0 ∧ exROK (push f) FR.1 FR.2`. The domain of depth 1 is *exactly* "the proposer lists
    a candidate without remainder that passes the exact check".
  - `nestQCert_isSome_iff`, `nestQCert_iff_nestXDecideN_one`: the same for the tool's `nestQCert`;
    the two answer on the same inputs (`idCheckQ_of`, `exROKQ_of`: the checks that return their
    ratio answer wherever the Boolean checks hold — the converse of a221's `idCheckQ_spec`).
  - `nestXDecideN_of_cand`: at every depth `n + 1`, such a candidate is enough.
  The floats are therefore the *only* unproved link of the existence.

* **A proposer without floats** (`exCandsX`, `exFindX`, `nestQX`): the same candidates
  `(t/u′)·u`; the factors of `u′` cancelled against equal factors of `t`, or against factors
  proportional to them **by the exact identity check** (`ratioX`: `idCheckQ` on the two factors,
  tried when one of them is a sum; `4x + exp x` against `2·2x + exp x`); a factor that does not
  cancel goes to the denominator, and the exact check decides whether it may be inverted. In
  place of the least squares, one combination: when every term of a sum is itself an exact
  derivative found this way, the sum of the antiderivatives (`exSumX`). Every proposal is checked
  by the same `exROKQ` as before. At most 12 candidates for the integrand and for each term.
* **The class `NE.clsNX f := (nestQX f).isSome`** and the decider `nxDecide` (`nestQX`, else
  `nestQCert`): `nxDecide_total` (answers on `clsNX`), `nxDecide_spec` (every answer is the
  decision), `nxCert_spec` (with the antiderivative `q F`), `nxDecideClass_spec`,
  `nxDecide_of_nestXDecideN` (`nxDecide` answers wherever `nestXDecideN 1` does).
* **What kind of class this is.** `clsNX` is a Boolean function of the input computed in exact
  arithmetic, but it is *the run of a search with a check*, not a syntactic description of a
  family (as `clsXP` runs a decider on its terms of character zero). A syntactic class ("every
  `H(g)·g′` with `H` in a class") needs the **completeness of the normal form `EX.nf3`** on a
  family of atoms: equal values ⟹ the identity check passes. That is a structure theorem
  (algebraic independence of the atoms over the tower) which the library does not have for nested
  sines; with it, the existence would follow for the syntactic derivatives `dNE F`, and still not
  for an integrand written differently from `dNE F`. Not attempted.
* **Measure** (`clseval --nx`, 90 s per vector, the input as parsed, the 207 vectors of the
  census with a `nestX…` tag at faf1f18):

  | census route | vectors | `nestQCert` answers | in `clsNX` | both |
  |---|---|---|---|---|
  | `nestXDecideN 1` | 195 | 182 | **151** | 150 |
  | `nestXDecide` (depth 5) | 12 | 0 | 0 | 0 |

  (13 of the 195 are not answered by `nestQCert` on the input as parsed: the tool reaches the
  route on one part of a sum that it splits into parts without common nodes; the first census tag
  is then that of the part. One vector is in `clsNX` and not answered by `nestQCert`.)
  Without the exact proportionality test: 144 of 207; with it: 149; with the term-by-term sums:
  151. The 44 outside are derivatives of a combination of candidates (`exp(x²) x sin(x²)`:
  `F = exp(x²)(sin x² − cos x²)/4`, two candidates, coefficients from a linear system), or need
  more than 12 candidates (164 of 207 with 40), or a cancellation of two factors against one.
* **Cost.** The exact search is slower than the float route whenever its first candidate is not
  the right one: every failed candidate costs a normal form (median 0.16 s, 90 % under 2.2 s,
  worst 35 s for the 12 candidates on a VM at load 60; the float route: median 0.03 s). This is
  why `clsNX` is **not** printed by the tool (below) and `nxDecide` is not a route of the tool.

### 2. The class line of the tool

`rtb` now appends, to an answer with a verdict, the line

```
[total class: the input as parsed is in Uni.ProblemX.cls (a236Find_cls; ProblemX.run_total: the
 total decision answers on it without certificate search, ProblemX.decideClass_spec: its answer
 is the decision)]
```

when `RTB.CLI.a236Find s` returns a problem (`CLI/Class236.lean`); **`a236Find_cls`** proves that
this problem is in `ProblemX.cls` and that `ProblemX.run` answers on it. The readings of the
input are those of `ClassEval.lean` (a unified expression; `sin x`, `cos x`; the multiples of one
argument; several arguments). No `where` curve.

**The brief asked for a syntactic test under 5 ms. The class functions are not that cheap**, and
this is the main finding of the wiring. Measured in process (`uClass`, `clsUX` per vector, VM at
load 50–60, so perhaps 1.5–2× a quiet machine):

| nodes of the input | vectors | `uClass` median / worst | `clsUX` median / worst | not done in 1.5 s |
|---|---|---|---|---|
| none (rational functions) | 12 | 0.04 / 0.1 ms | 0.03 / 0.1 ms | 0 |
| one `exp` | 25 | 1.2 / 2.8 ms | 1.2 / 10 ms | 0 |
| one `log` | 13 | 4.4 / 13 ms | 4.3 / 12 ms | 0 |
| one square root | 112 | 2.4 / 19 ms | 2.4 / 17 ms | 0 |
| one cube root | 68 | 7.8 / 345 ms | 11 / 379 ms | 1 |
| one `√` over `exp`s, 3–4 nodes | 541 | — / 64 ms | 817 / 1316 ms | 154 |
| one root of order 6 | 21 | 600 ms and more | — | 21 |

(the first 2837 vectors of `tests/integrals.txt`, each check timed apart with a limit of 1.5 s per
vector; data and script in a236's deliverables: `cls-partial.jsonl`, `files/gate_an.py`,
`files/NxEval.lean`). Of the 1283 unified vectors of that part that are in the class and whose
checks ended, **445 have a class test under 5 ms** even in the cheapest order.
A syntactic gate that guarantees 5 ms would keep the
rational functions and little else.

**What is implemented instead.** The class test runs **beside** the answer: `a236Start` starts it
in its own thread when the answer starts, `a236Finish` consults it when the answer is ready, gives
it at most 5 ms more, and otherwise abandons it (the tool then leaves without waiting, as for its
other abandoned computations). So:

* the answer waits at most 5 ms for the test. Measured against the binary of 05ba615 on 297
  vectors (every 22nd of the test file), three runs each, the best taken, VM at load 30–60: on
  the 35 answers under 50 ms, +0 ms median, +9 ms at the 90th percentile, +21 ms at worst; on
  the sum of the 297, +0.9 % (280.1 s → 282.7 s); the output without the class line was
  identical to an output of the old binary for all 297;
* no verdict can change: the test reads the input string alone and is consulted after the answer;
* the order of the checks is the cheapest first (`a236QuickU`: `uClass`; `depOK` and `clsU0` of
  the normal form; then `clsUX` — equivalent to `clsUX`, `a236QuickU_cls`);
* a syntactic gate bounds the abandoned work (`a236GateS`, `a236GateU`: no `where`, at most 300
  characters, at most 6 distinct nodes, no root of order above 4, at most 4 trigonometric
  arguments). Inside the gate the slowest class tests seen take 1–5 s and 90 MB.

**Consequences, to be read with the count.** *No line does not mean outside the class*: the
input may be outside the gate, or its class test slower than its answer. And the line is **not
deterministic** for the inputs whose class test and answer take about the same time: it can
appear in one run and not in the next. The count of vectors that print the line therefore
depends on the mode and on the machine (a faster answer leaves less time for the test).

**Count** (the four benchmark runs of a236 on the VM, 6531 vectors, load 30–75; a copy of
`scripts/bench.py` that also records the vectors whose answer carries the line):

| mode | vectors with the line | of them *elementary* / *not elementary* |
|---|---|---|
| default | **2975** | 1495 / 1480 |
| `--total` | 2977 | 1494 / 1483 |
| `--ref` | 2833 | 1379 / 1454 |
| `--nocert` | 2819 | 1368 / 1451 |

2772 distinct formulas carry it in all four modes, 3002 in at least one (the faster modes leave
the class test less time). On a sample of 297 vectors run three times in the default mode: 132,
131, 131 lines; 130 formulas in all three runs, 133 in at least one. Against the census of a227
(6296 vectors, 3373 in `ProblemX.cls`): of the vectors its data put in the class, 2947 print
the line in the default mode (about 87 %); no vector that the census puts outside the class
prints it; 28 of the 235 vectors added since print it. Not printed although in the class: the
`where` curves (43 in `clsCurve`; the gate), and the inputs whose class test is slower than
their answer or outside the gate.

**In REPL mode** an abandoned class test keeps its thread until it ends (seconds); the tool does
not wait for it.

### 3. What a next step would need

* A cheap class: the cost is in `uAuto`/`baseCerts` (certificates of the curve of a radical) and
  in the readings of `clsU1`, `clsU2` (each runs `clsU0` on the expression read). A class test
  that only *checks shapes* would need the classes restated without building the certificates.
* `clsNX` in the tool: only with a search whose failures are cheap (a numerical filter before the
  exact check is harmless to the theorem — it can only remove candidates — but then the class is
  again a function of floats; an exact filter modulo a prime would do).
* The completeness of `EX.nf3` on a family of atoms, for a syntactic class of nested sines.
