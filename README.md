# RischTragerBronstein

A Lean 4 / Mathlib formalisation of symbolic integration in finite terms (Liouville, Risch, Trager,
Bronstein), built so that **both answers are theorems**:

* if an integrator answers *yes*, the integrand has an elementary integral
  (`Differential.HasElementaryIntegral`, Bronstein Def. 5.1.3 — constants may grow);
* if it answers *no*, **no** elementary extension contains an antiderivative.

**Known defects of the command-line tool (review of 2026-12-25; state after the six fixes of round 13, 2026-12-31).**
The theorems below are about the library's deciders. Between the text typed and those deciders the tool `rtb`
runs unverified code (rewrites of the input, sign choices for radicals, readings of symbolic constants, `where`
curves read as radicals), and a review (summary tables and the status of each finding in
`notes/review-2026-12-25.md`) found inputs on which it printed a **wrong verdict**, some with a "[certified …]"
tag: `(sqrt((x+41)^2) - (x+41))*exp(x^2)` (answered elementary with antiderivative 0),
`exp(x)/(y + sqrt(x) + 1) where y^2 = x` (answered not elementary "for every root"),
`(log(6)-log(2)-log(3))*sqrt(atan(2*x))*(12*x^2+3)^(5/2)` (the integrand is 0; answered not elementary),
`sin(exp(x+1))*(cos(1)-(exp(1)+exp(-1))/2)` (answered elementary), `0^x`; and 63 answers of the test file carried
neither a theorem nor a stated assumption. No theorem of the library was wrong in these cases; the claim printed
was not the theorem's. Six fixes are in the tree (a255–a260; one paragraph each further down, before
"Radicals of transcendental functions"). Each replaced a sampled or missing test by one of three things:

* **A proved test** (the theorem is about the object tested, for the input at hand).
  The sign of a factor taken out of an even root, on the real domain of the integrand: a checked certificate,
  `RealSign.posCert_spec` (a255). An exponent read as `∑ log(cⱼ) qⱼ(x)`: `Uni.LL257.linChk_spec`; the
  placeholder constant of the readings with an offset: `Uni.MF257.input_of_muChkG`, for two of the three
  routes that use one (a257). A constant factor set aside: `Uni.CF.constFactorN_real`, nonzero in every
  realization (a258). A quadratic `where` curve: both expressions of `y` are answered, and every root is the
  value of one of them (`Uni.WR256.rad2_two`, `sq_two`, `sqNM_two`); the node hypotheses of
  `whereRad_spec` for `yⁿ = a`, `n > 2`: `Uni.WR256.whereRad_chk` (a256). A logarithm of, or a division by,
  an expression that is zero as a polynomial in its subterms: `Uni.Deg.logZero_no_model`, `invZero_spec`
  (a260; the input is then refused).
* **A stated reading** (the answer line says what is assumed; *not proved*). The branch on which a radical
  is read when its sign is not certified, with the other branch answered below it (a255; that the
  classifier `rd255` computes the factor that `simpRad` takes out is not proved: the same formulas written
  twice). The irreducibility of `yⁿ − a`, `n > 2`, over the field of the integrand (a256; tested by
  unverified exact code). The decision of a substituted integrand, of the tool's canonical form, of merged
  roots or merged logarithms of constants: printed as `[after the change of variable …]` or
  `[unverified reading: …]`, no longer as a certified decision "on the input expression" (a259). The
  transcendence of `log(c)` assumed by the theorems cited, as one more line (a260). Antiderivative lines
  assembled by unverified code under a certified decision say "not covered by a theorem" (a260: the routes
  a193, a212, a218, a221, a233).
* **A refusal** (`unsupported`; a refusal claims nothing). A verdict line with no tag line is not printed:
  `a259Gate`, with `a259Gate_spec` — a property of the list of printed lines, not of the mathematics (a259).
  A reading whose sampled guard has no point to evaluate (a259: `RTB.NumEval.agree` returned `true` there).
  A constant factor not proved nonzero (a258). A `where` curve whose two roots have different answers, or a
  reducible `yⁿ = a`, `n > 2` (a256). A sine, cosine or arctangent that the tree in `x, y` would read as the
  radical; a placeholder constant that is a node of the input (a257). A logarithm argument or a denominator
  that cancels numerically at the sample points (a260; no theorem, and none needed for a refusal).

**Still wrong after these fixes (found on 2026-12-31 by two reviews of the fixes, run on the merged tool; being fixed).** Of 673 further inputs written to break the fixes, 39 + 70 are flagged by `scripts/soundness.py` (part of them inputs whose verdict differs by branch, where a first-line verdict with branch notes is counted as wrong and has to be read case by case). Plain wrong verdicts among them: a division by, or a logarithm of, a constant or expression that is zero in disguise — `1/((I^2+1)*x + (I^2+1)*x^2)`, `1/sqrt(I^2+1)`, `1/log(exp(2)/exp(1)^2)`, `1/(exp(10000*x)^2 - exp(20000*x))` — answered `elementary`; a zero denominator created by a reading — `exp(x^2)/(sqrt(x^2)-x)`, `exp(x^2)/(y^2-x) where y^2 = x`; radicals whose radicand is not rational in `x` (`sqrt(log(x)^2)`, `sqrt((exp(x)-4)^2)`, `sqrt(sin(x)^2)`), read with one sign and no branch note. The degenerate-input gate looks at the typed text only; the numerical guard of the readings accepts on one usable sample point. The lists are `agents/a264/suspects.txt` and `agents/a265/suspects.txt` of the scratch directory; they join `tests/soundness.txt` with the fixes.

**What the fixes cost** (correct answers no longer given; measured by each agent on its own build, on the
build VM under load — on the merged tree, Mac mini: `tests/integrals.txt` 6588 of 6588 in the four modes after one vector was moved
to `tests/soundness.txt` — `sqrt(x)*log(sqrt(-3*x - 2))`, which has no real point and is now refused;
`scripts/soundness.py` on the 261 inputs: wrong 0 in the four modes, 38 correct verdicts refused in default
mode and 43 in the three others; one vector, `x**(7/3)/(1 + 3/x)**(1/6)`, went from 1.0 s to 8.9 s because
the branch of the other sign of its radical runs to its 8 s clock without an answer). a256: reducible curves
`yⁿ = a`, `n > 2`, whose components agree — `exp(x^2)*(y - x) where y^3 = x^3`,
`exp(x^2)*(y^2 - x) where y^4 = x^2`, `exp(x^2)*(y^3 - x) where y^6 = x^2`, `y*exp(x) where y^3 = 2*x^3`,
`log(x)*y where y^3 - 3*x*y^2 + 3*x^2*y - x^3 = 0` (all elementary, now `unsupported`). a258: three "not
elementary" whose constant factor is outside the proved class — `atan(1)*…`, `(log(3)-log(2))*…`,
`…/log(1/2)` times `sqrt(atan(2*x))*(12*x^2+3)^(5/2)`; and the inputs whose constant factor is zero are
refused, not answered "elementary". a259: the three bare "not elementary" of `log(x)*sin(x)/(x+cos(x))`,
`log(x)*cos(x)/(x+sin(x))`, `log(x)/(x+sin(x))` (right, with no theorem) are refused; inputs whose real domain
contains none of the 24 sample points lose the readings behind a guard — on the test file 32 elementary
answers keep a certified decision and lose their certified antiderivative (27 in `--total`), and
`sqrt(x)*log(sqrt(-3*x - 2))` loses its answer; an answer without a `[certified` line waits up to 3 s (5 s
with no tag at all) for the decision routes. a257: no correct answer of its 25 regression inputs is lost (10
are refused: 9 were answered wrongly before, one was refused already); an exponent that is `k log(c) x` only after
a cancellation (`exp(log(2)*x^2/x)`) is no longer read as `c^(k x)` and is treated as a new exponential.
a255: no lost answer is known; an input with one radical read on a branch is answered twice (the second
under an 8 s clock), with two or more such radicals only the branch where every factor is positive is
answered, and the benchmark of a255's last build did not complete. a260: no vector of the test file is
refused; the count "complete certified answers" of `scripts/bench.py` drops for the answers whose
antiderivative line lost the word "certified" (number not computed).

**Still open** (ids of `notes/review-2026-12-25.md`; its section "Round 13" has the full list, finding by
finding). Wrong or unsupported output that no fix addresses: c01 B1 (`atanh(tanh(root(-1,2)*x))*exp(x^2)`
answered by "identities of the real functions" with no realness test; not re-run after the fixes), c03 F2
(the "real form" antiderivative of a fifth root omits four logarithms under a certified tag; the verdict is
right), c04 C04-04 (`radCurveParts`/`swapCurveParts` print "holds on the curve by radDecideD_spec" over the
verdict of an unverified chain, also on reducible curves), c22 F3 (`integrateS_none/_some` are still cited;
their hypotheses have no model). From the fix reports: none of the readings is proved in Lean — the
substitution chain, `PE.canon`, `normExp`, the root merge, `simpRad` (the tool's expression type `PE` has no
semantics in the library); the sampled guard (three of 24 points, in about [−3.6, 7.4]) is still the only
link between the typed text and the tree after a reading when it can evaluate; `a144Mu2Text` (two
placeholders) has the freshness test but not the proved transfer (`input_of_muChk2` is in the library and is
not called); the zero test of a260 does not use root relations (`1/(I^2+1)` is refused by the numerical test
only) and `exp(x)/y where y^2 = x - x` is still answered; the expansion of a typed curve equation in `y` is
unverified; the notes "for a decider proved UOK" of the readings in `u = y` (c01 A3) are unchanged; with two
or more radicals read on a branch the other branches are not answered; the tags of `a181EigText`,
`a189EigSumText` and `CLI/EC223.lean` still say "decision and antiderivative" for an antiderivative line
that no theorem covers; several tags still say "no transcendence assumed" above the new line that states
the transcendence of `log(c)` as a hypothesis (c02 14, c03 F4). Of the review's findings about tag wording
and sums (c01 M8, F2, D2, D3, DE1, C6; c02 12–19; c03 F5–F16; c04 C04-06–C04-12; c05 12–21) most are open.
Until they are closed: an answer is covered by a theorem about the input as typed only when its certificate
line names a theorem about the parsed input and no line of the answer states a reading (`read as …`,
`(reading of the radicals: …)`, `[unverified reading: …]`, `[after the change of variable …]`, a `where`
note); under a stated reading the verdict is the theorem's verdict for the expression so read, and the
reading is the tool's.

No `sorry`, no `native_decide`, and **one axiom**: `RTB.Schanuel.schanuel`
(`Transcendence/Schanuel.lean`), Schanuel's theorem stated verbatim as it is proved in Lean in
[`openai/math`](https://github.com/openai/math) (commit `0a7d702b`, theorem
`OAI.NumberTheory.Transcendence.schanuel`; build and kernel replays checked independently at
https://math.mit.edu/~drew/schanuel/), admitted instead of importing that repository. It is used only by theorems of the modules listed in `schanuelModules` (`scripts/audit/Axioms.lean`: `Transcendence/*` and 15 modules of `Mixed/`), among them `Transcendence/SchanuelLog.lean`,
`Transcendence/LindemannLinear.lean`, `Mixed/SchanuelReal.lean`, `Mixed/RealModel.lean`,
`Mixed/LWCheck.lean` and `Mixed/HypRealModel228.lean`. These prove the named transcendence hypotheses of the deciders: `LogQ`, the logarithm clause of `Realizes`, the two constants of `lam2Decide`, `UOKS`,
`MuIndep`, `ExpConstRel`, and `W ≠ 0` when `Uni.LW.lwChk` or `Uni.LW.lwChkT` accepts `W`, in the differential field of the
functions (complex-analytic, principal branches, germs at a point where `Uni.RM.Good` holds), where they also prove that the main deciders decide those functions (`Uni.RM.uDecideS_real`, `uok_real`); and `LogRel`, `LogRelGS` for the values of the real logarithm in any field containing `ℝ` (`Uni.logRel_real`, `logRelGS_real`) — for these two there is no composed theorem in a field of functions (deciders `prodDecideL`, `ratioDecide`). Every decider, every
headline theorem and every other theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`. Kernel computations use `decide +kernel`.

## Status — what is decided, with verified procedures

The procedures are Lean definitions with the theorem named in the last column. Most are compiled
into `rtb`; `Jac.hypDecideAll` and its chain (`hypDecideOdd`, `hypDecideEvenQ`, `hypDecideQ`,
`hypDecideNF`, `torsNF`), `ellDecideQ` and `ellDecideGenQ` are `noncomputable def`s: not compiled,
not called by `rtb`, evaluated only by the kernel (`hypDecideNF` in `Jacobian/HypDecideNFExample.lean`).

| Field | Procedure | Theorem |
|---|---|---|
| `R(x)` | `CPoly.integrateRational` | `integrateRational_correct`, `ratFunc_hasElementaryIntegral` |
| `R(x)(t)`, `t′ = η ∈ R(x)` any primitive (`log x`, `log b(x)`, `arctan x`, …) | `Tower.integratePrim` | `Tower.integratePrim_decides` (iff) |
| `R(x)(t)`, `t = exp a(x)`, `a ∈ R[x]` | `Tower.integrateExp` | `Tower.integrateExp_decides` (iff) |
| `R(x)(t)`, `t′ = η t`, `η = Gn/Gd ∈ R(x)` in lowest terms, `η ≠ 0`, without simple poles, at infinity included (every prime factor of `Gd` repeated and `deg Gn + 1 ≠ deg Gd`; e.g. `t = exp a(x)`, `a ∈ R(x)` not constant) | `Tower.integrateHyperexp` | `Tower.integrateHyperexp_decides` (iff) |
| `R(x)(t)`, `t′ = η t`, **`η ∈ R(x)` arbitrary** (simple poles allowed: `exp (arctan x)`, `η = 1/(x²+1)`, …; `t` certified to be a monomial by `CPoly.hyperexpMonomialCheck`; constants with `HasRatRoots`/`HasNatTest`, e.g. `ℚ`) | `Tower.integrateHyperexpW` | `Tower.integrateHyperexpW_decides` (iff) |
| `R(x)(t₁)(t₂)`, two independent primitives over `R(x)` (`log x`, `log (x + 1)`, …) | `Tower.integratePrim2` | `Tower.integratePrim2_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, nested logarithm `t₂ = log u`, `u ∈ R(x)(t₁) ∖ R(x)` (`log log x`, `log (x + log x)`, …) | `Tower.integrateNestedLog` | `Tower.integrateNestedLog_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, non-elementary nested primitive `t₂′ = W ∈ R(x)(t₁)`, the residues of `W` not constant (`li x = ∫ dx / log x`, …) | `Tower.integrateLi` | `Tower.integrateLi_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **mixed tower**: `t₁` a primitive, `t₂ = exp a(x)`, `a ∈ R[x]` (`ℚ(x, log x, eˣ)`, …) | `Tower.integrateExpPrim` | `Tower.integrateExpPrim_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **two exponentials** `t₁ = exp a₁`, `t₂ = exp a`, `a₁, a ∈ R[x]` independent (`ℚ(x, e^{x²}, eˣ)`, …) | `Tower.integrateExpExp` | `Tower.integrateExpExp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **two exponentials with exponents independent over `ℤ`** (not necessarily over `R`: `ℚ(i)(x, eˣ, e^{ix})`, the field of `x`, `eˣ`, `sin x`, `cos x`) | `Tower.integrateExpExp` with the certificate `Tower.expIndZCheck` / `Tower.expIndZNF` (`b′ = c a′` with `c` not rational) | `Tower.integrateExpExp_decidesZ` (iff), `Tower.expIndZCheck_sound`, `NFC.ratTest_ratCast` |
| `R(x)(t₁)(t₂)`, **logarithm over an exponential** `t₁ = exp a₁`, `t₂ = log U`, `U ∈ R(x)(t₁)` (`ℚ(x, eˣ, log (eˣ + 1))`, …) | `Tower.integratePrimExp` | `Tower.integratePrimExp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **non-elementary primitive over an exponential** `t₁ = exp a₁`, `t₂′ = W ∈ R(x)(t₁)` with non-constant residues (`t₂ = ∫ dx / (eˣ + x)`, …) | `Tower.integrateLiExp` | `Tower.integrateLiExp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, `t₁` primitive, **`t₂′ = η t₂` with `η ∈ R(x)` arbitrary** (certified monomial; `ℚ(x, log x, exp (arctan x))`, …) | `Tower.integrateHexpPrim` | `Tower.integrateHexpPrim_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **logarithm over a general hyperexponential** `t₁′ = η t₁`, `η ∈ R(x)` arbitrary (certified monomial), `t₂ = log U`, `U ∈ R(x)(t₁)` (`ℚ(x, exp (arctan x), log (exp (arctan x) + x))`, …) | `Tower.integratePrimHexp` | `Tower.integratePrimHexp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **non-elementary primitive over a general hyperexponential** `t₁′ = η t₁`, `η ∈ R(x)` arbitrary (certified monomial), `t₂′ = W ∈ R(x)(t₁)` with non-constant residues (`t₂ = ∫ dx / (exp (arctan x) + x)`, …) | `Tower.integrateLiHexp` | `Tower.integrateLiHexp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **exponential over a general hyperexponential** `t₁′ = η t₁`, `η ∈ R(x)` arbitrary (certified monomial), `t₂ = exp a(x)`, `a ∈ R[x]`, independent (certified by `CPoly.hexpExpIndep`; `ℚ(x, exp (arctan x), eˣ)`, …) | `Tower.integrateExpHexp` | `Tower.integrateExpHexp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **two general hyperexponentials** `t₁′ = η₁ t₁`, `t₂′ = η₂ t₂`, `ηᵢ ∈ R(x)` arbitrary (certified monomials), independent (certified by `CPoly.hexpHexpIndep`; `ℚ(x, exp (arctan x), exp (1/x))`, …) | `Tower.integrateHexpHexp` | `Tower.integrateHexpHexp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, **exponential with argument in a general hyperexponential tower** `t₁′ = η t₁`, `η ∈ R(x)` arbitrary (certified monomial), `t₂ = exp a`, `a ∈ R(x)[t₁]`, `a′` of positive `t₁`-degree (`exp (exp (arctan x))`, …) | `Tower.integrateExpArgHexp` | `Tower.integrateExpArgHexp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `Kc(x)(t₀)(t₁)…(t_{n-1})` (`Kc ⊇` all constants; integrand with coefficients in `ℚ`: a code `A : Code (n + 1)`), **any number `n` of primitives** `tₘ′ = ηₘ ∈ ℚ(x)` (`log x, log (x + 1), …, arctan x, …`), independent (certified by `Tower.PrimN.primCert`, which is itself decided by the algorithm at lower heights) | `Tower.PrimN.elemP` (with parametric limited integration `limIntP` at every level) | `Tower.PrimN.PrimTower.primN_decides` (iff, **every height**, in every tower `T : PrimTower Kc E ηs` with `T.F n = ⊤`, i.e. `E` generated by `x, t₀, …, t_{n-1}` over its constants `Kc`; no such tower is constructed in Lean, so the theorem and the examples at heights 2, 3, 4 in `Computable/PrimNExample.lean` are relative to an assumed model) |
| `Kc(x)(t₀)…(t_{n-1})` (integrand with coefficients in `ℚ`), **mixed towers of any height**: each `tₘ` a primitive `tₘ′ = ηₘ ∈ ℚ(x)` or an exponential or hyperexponential `tₘ′ = bₘ tₘ`, `bₘ ∈ ℚ(x)` (`exp ∫ bₘ`, e.g. `exp(1/x)`, `exp(arctan x)`), in any order (`ℚ(x, log x, eˣ)`, `ℚ(x, eˣ, exp(x²))`, `ℚ(x, log x, log (x+1), eˣ)`, `ℚ(x, log x, exp(1/x))`, `ℚ(x, log x, eˣ, exp(arctan x))`, …); certificate `Tower.MixN.mixCert` (primitives not derivatives; exponents `ℚ`-independent, and no `ℚ`-combination of them a logarithmic derivative: `logIndepCert`) | `Tower.MixN.elemM` (with the Risch equation `rdeM` and limited integration `limIntM` at every level) | `Tower.MixN.MixTower.mixN_decides` (iff, **every height**, in every tower `T : MixTower Kc E ks` with `T.F n = ⊤`; no such tower is constructed in Lean; examples, each for an assumed tower generating `E`: `∫ exp(x²)`, `∫ eˣ log x`, `∫ eˣ exp(x²)`, `∫ exp(1/x)`, `∫ exp(1/x) log x`, `∫ exp(arctan x) log x` not elementary, in `Computable/MixNExample.lean`) |
| `Kc(x)(t₀)…(t_{n-1})`, **primitives with nested data, any height** (data and integrand with coefficients in `ℚ`): `tₘ′ = ηₘ ∈ ℚ(x, t₀, …, t_{m-1})` (`log x`, `log log x`, `li`-type primitives `∫ dx/log x`, …); certificate `Tower.NestP.nestCert` (no `ηₘ` a derivative in `F m`, decided by parametric limited integration) | `Tower.NestP.elemN` (parametric elementary integration `paramElem`, with parametric limited integration `paramLim` at every level) | `Tower.NestP.NestTower.nestN_decides` (iff, **every height**, in every tower `T : NestTower Kc E ηs` with `T.F n = ⊤`; no such tower is constructed in Lean; examples, each for an assumed tower generating `E`: `∫ dx/log x`, `∫ log log x dx` not elementary, `∫ (log log x + 1/log x) dx` elementary, in `Computable/NestPExample.lean`) |
| `Kc(x)(t₀)…(t_{n-1})`, **exponentials with nested arguments, any height** (data and integrand with coefficients in `ℚ`): `tₘ = exp aₘ`, `aₘ ∈ ℚ(x, t₀, …, t_{m-1})` (`eˣ`, `exp(eˣ)`, `e^{x²}`, `exp(x eˣ)`, …); certificate `Tower.NestM.expCertM` (each `aₘ′` is not a `ℚ`-combination of the previous exponents' derivatives, decided by a constant system) | `Tower.NestM.elemNM` (parametric elementary integration `paramElemM`, with parametric limited integration `paramLimM` and the **parametric Risch differential equation** `prde` at every level) | `Tower.NestM.NestMTower.nestM_decides` (iff, **every height**, in every tower `T : NestMTower Kc E (expK as)` with `T.F n = ⊤`; no such tower is constructed in Lean; examples, each for an assumed tower generating `E`: `∫ exp(eˣ) dx`, `∫ e^{x²} dx` not elementary, `∫ eˣ exp(eˣ) dx`, `∫ x e^{x²} dx` elementary, in `Computable/NestMExample.lean`) |
| `Kc(x)(t₀)…(t_{n-1})`, **mixed towers of logarithms and exponentials with nested data, any height**: each `tₘ = log vₘ` (`tₘ′ = ηₘ = vₘ′/vₘ`) or `tₘ = exp aₘ`, with `vₘ, aₘ ∈ ℚ(x, t₀, …, t_{m-1})` (and the integrand with coefficients in `ℚ`), in any order (`xˣ = exp(x log x)`, `√x eˣ = exp(x + ½ log x)`, `log(eˣ+1)`, `exp(log² x)`, …); certificate `Tower.NestX.certX` (each `ηₘ = vₘ′/vₘ` has no antiderivative in `F m`, decided by `paramLimX`; each `aₘ′` is not a `ℚ`-combination of the previous generators' derivatives, decided by a constant system) | `Tower.NestX.elemNX` (parametric elementary integration `paramElemX`, parametric limited integration `paramLimX`, and the **parametric Risch equation `prdeX` for `f = h′ + ∑ cⱼ wⱼ′/wⱼ`** at every level) | `Tower.NestM.NestMTower.nestX_decides` (iff, **every height**, in every tower `T : NestMTower Kc E ks` with `T.F n = ⊤`; the only towers built in Lean are from hypotheses on a given field, in `Algebraic/Genus0Tower.lean`, `Genus0Auto.lean`; examples, each for an assumed tower generating `E`: `∫ xˣ dx`, `∫ √x eˣ dx`, `∫ log(eˣ+1) dx` not elementary, `∫ (1 + log x) xˣ dx` elementary, in `Computable/NestXExample.lean`) |
| `R(x)(t₁)(t₂)`, `t₁` primitive, **`t₂ = exp a` with `a ∈ R(x)[t₁]`**, `deg_{t₁} a′ ≥ 1` (`x^x = exp (x log x)`, `exp (log² x)`, …) | `Tower.integrateExpArgPrim` | `Tower.integrateExpArgPrim_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `R(x)(t₁)(t₂)`, `t₁ = exp a₁`, **`t₂ = exp a` with `a ∈ R(x)[t₁]`**, `a′` of positive `t₁`-degree (`e^{eˣ}`, `exp (x eˣ)`, `exp (eˣ + 2x)`, …; constants with `HasNatTest`, e.g. `ℚ`) | `Tower.integrateExpArgExp` | `Tower.integrateExpArgExp_decides`, `_decides_val`, `_decides_concrete` (iff) |
| `Kc(x, y)`, `y² = q(x)`, **`q ∈ ℚ[x]` squarefree of any degree ≥ 1** (genus 0, elliptic, hyperelliptic of any genus, odd or even degree, no rational point needed), integrand **`A/D + (B/C) y`** arbitrary | `Jac.hypDecideAll` (a `noncomputable def`: a specification, not compiled and not called by `rtb`; Hermite reduction, splitting fields `splitFieldG`/`towerEven`, torsion by reduction at two good primes, logarithmic certificates) | `Jac.hypDecideAll_decides` (iff; the procedure answers for every large search bound `N`; constants `Kc` algebraically closed and containing every constant of `Kc(x, y)`) |
| `Kc(x, y)`, **superelliptic `yⁿ = p(x)`**, `p ∈ F[x]` squarefree, `gcd(n, deg p) = 1` (`F` any computable char-0 field ⊆ constants), integrand **`B(x) yʲ / p(x)ᵏ`**, `0 < j < n`, `k ≥ 1`, i.e. **`∫ B(x) p(x)^{a/n} dx` for every exponent `a/n ∉ ℤ`** (residue-free class; `∫ dx/∛(x²+1)`, `∫ ∛(x²+1) dx`, `∫ dx/(x²+1)^{4/3}` not elementary, `∫ x dx/∛(x²+1)`, `∫ x dx/(x²+1)^{4/3}` elementary) | `CPoly.supHerm` (Hermite steps on the power of `p`) then `CPoly.supRed` (reduction `B = C′p + (j/n) C p′ + B₀`, `deg B₀ ≤ deg p − 2`) | `Differential.super_decides_pow` / `super_decides` (iff; examples in `Algebraic/SuperExample.lean`) |
| `Kc(x, y)`, superelliptic `yⁿ = p(x)` as above, integrand **`A/D + ∑_c B_c y^{j_c}/p^{k_c}`** (rational part plus any number of residue-free radical terms) | `CPoly.superFront n p D cs` (`Algebraic/SuperFront.lean`): `true` if every term passes `super_decides_pow`, `false` if exactly one fails, no answer if several fail | `CPoly.superFront_spec` (every answer is correct; any constants) |
| `Kc(x, y)`, `y² = f(x)` of even degree, integrand `A₀/D + (A₁/D) y`, **over the field of a single branch point** | `Sup.hypMobFront M e f A D B` (`Algebraic/SupMobFront.lean`): `superFrontMob` at the root `e` of `f` in `ℚ[θ]/(M)`, oracles `torsSearch` then `torsOracle` (primes below `B`), poles with coordinates in that field | `Sup.hypMobFront_spec` (every answer is correct) |
| `Kc(x, y)`, `y² = f(x)` of odd degree, integrand `A₀/D + (A₁/D) y` with poles at points with coordinates in `ℚ[θ]/(M)` | `Sup.hypPtsFront M f A D B` (`superFrontPts`: roots and square roots from untrusted finders, checked; then `superFront`) | `Sup.hypPtsFront_spec`, `superFrontPts_spec` (every answer is correct); for any `n` with a primitive `n`-th root of unity `z` in the field: `Sup.supPtsFront`, `Sup.supMobFront` (`supPtsFront_spec`, `supMobFront_spec`) |
| `Kc(x, y)`, **arbitrary curve `F(x, y) = 0` over `ℚ`** (`F` monic in `y`, irreducible over `Kc(x)`), integrand `A(x, y)/D(x)` with `shapeOK` (a decidable shape condition on the input lists) | `decideTotal Fc A D N` (automatic pipeline `decideCurveQ`, then exhaustive enumeration of certificates: number field, branch data, Möbius transformation, logarithmic and non-torsion witnesses) | `decideTotal_decides` (`Torsion/CertExistsFinal.lean`): for every large `N` it answers, and the answer is the iff; the enumeration is a proof of decidability, not a practical search |
| `Kc(x, y)(t)`, **one exponential `t = exp a` over an arbitrary curve** (`a ∈ Kc(x, y)`, curve over `ℚ`, integrand `A(t)/D(t)` with coefficients in the function field; e.g. `∫ eˣ/√(x³+1)`) | `integrateExpCurve Fc a A D N` (Hermite in `t`, residue test, Risch equations on the curve by `curveRde`, constant term by `decideTotal`) | `integrateExpCurve_decides` (`Mixed/ExpCurveMain.lean`): for every large `N` it answers, and the answer is the iff |
| `Kc(x, y)(t)`, **one logarithm `t = log u` over an arbitrary curve** (`u ∈ Kc(x, y)`, curve over `ℚ`; e.g. `∫ log x/√(x³+1)`, `∫ 1/(x log x)`) | `integrateLogCurve Fc u A D N` (Hermite in `t`, residue test, polynomial part by the limited-integration chain `primChain` on the curve, constant term by `decideTotal`) | `integrateLogCurve_decides` (`Mixed/LogCurveMain.lean`): for every large `N` it answers, and the answer is the iff |
| `Kc(x, y)(t₀)…(t_{k-1})`, **towers of logarithms of any height over an arbitrary curve** (`tₘ = log uₘ`, `uₘ` in the previous level: `log x`, `log log x`, `log(y + log x)`, …; curve over `ℚ`) | `Curves.LT.elT Fc us k q N` (at each level: Hermite in `tₘ`, residue test, the limited-integration chain `lchain` with the parametric exact solver `lex` one level down, constant term one level down; at the base `decideTotal`) | `Curves.LT.elT_decides` (`Mixed/LTMain.lean`): for every realization of height `k` with algebraically closed constants, for every large `N` it answers, and the answer is the iff (plus an integral over every elementary extension) |
| `Kc(x, y)(t₀)…(t_{k-1})`, **mixed towers of logarithms and exponentials of any height over an arbitrary curve** (`tₘ′ = ηₘ` with `ηₘ = vₘ′/vₘ`, or `tₘ = exp aₘ`; `ηₘ, vₘ, aₘ` in the previous level; curve over `ℚ`; e.g. `eˣ`, `log(eˣ + 1)`, `exp(log x · y)`) | `Curves.MT.elM Fc ks lv k q N` (log level: Hermite, residue test, chain `mchain` with parametric limited integration `paramLimC` one level down, constant term one level down; exp level: split `tⁿ`, Hermite, residue test, Risch equations by the parametric solver `prdeC` one level down, constant term one level down; base `decideTotal`) | `Curves.MT.elM_decides_any` (`Mixed/MTFinal.lean`): for every realization of height `k` generating `L`, whose certificate `certC` holds (computable; it proves transcendence and no new constants), **over any constant field of characteristic zero**, for every large `N` it answers, and the answer is the iff (plus an integral over every elementary extension); **every answer at any bound is correct** (`elM_sound`, `Mixed/MTSound.lean`: answers persist for larger bounds, `elM_mono`, since the base search is a prefix search). Height `0` is the curve itself: `decideTotal` over any constants |
| **Elementary expressions** over an arbitrary curve (`x`, `y`, rationals, `+`, `·`, `−`, `⁻¹`, `exp`, `log`, nested; e.g. `exp(x²)`, `1/log x`, `log log x`, `exp(eˣ) eˣ`, `log x/y` on a conic) | `Curves.MT.Front.frontDecide Fc e N` (`Mixed/FrontExpr.lean`): the `exp`/`log` subexpressions become the levels of a tower (`nodesOf`, kinds `ksOf` built level by level), the expression is compiled to a code (`comp`), the tower is certified (`certC`), then `elM` | `Curves.MT.Front.front_decided`: for every realization of the compiled tower generated by it, for every large `N` it answers, and the answer is the iff (the code has the value of the expression, `comp_spec`; the generators are exponentials/logarithms of the subexpressions, `front_nodes`). Dependent generators (`exp x` with `exp 2x`) fail `certC`: `none`; `frontDecideN` first normalizes (`exp(a + b) = exp a exp b`, `exp(n a) = (exp a)ⁿ`, `exp(log a) = a`, `log(a b) = log a + log b`, `log(exp a) = a`), so `∫ eˣ e^{2x}`, `∫ e^{x + log x}`, `∫ log(x²)/x` are decided (the guarantee is for the normalized expression). `frontDecideN2` also picks common generators for rational multiples (`exp(c u) = exp(u/D)^{cD}`), so `∫ e^{x/2} eˣ` is decided; only relations with non-zero additive constants (`exp(x + 1)` with `exp x`) remain `none`. Every answer is correct at any bound (`front_sound`). Kernel-checked theorems in `Mixed/FrontExprExamples.lean` for every realization over any constants: **`∫ dx/log x`, `∫ exp(x²)`, `∫ log log x` not elementary, `∫ x exp(x²)` elementary**. With a radical of a rational function (`Mixed/FrontRadical.lean`, `frontDecideR`, `frontDecideR_sound`): `root n a`, `a = p/q`, gives the base curve `yⁿ = p qⁿ⁻¹` with `y/q` an `n`-th root of `a` (`root_value`); e.g. `∫ x/√(x² + 1)` is answered `true` (`#eval`, about 2.5 min). **With a square root over the top level** (`Mixed/FrontSqrt.lean`, `frontSqrt a e₁`): `∫ e₁ √a` for expressions `a`, `e₁`, when `a` compiles to a squarefree polynomial `A(t)` of odd degree in the top generator and the denominator of `e₁` is `c tᵏ Aˡ` (found by exact divisions, `stripG`), dispatched to `keDecide` below an exponential and to `kpDecideK` below a logarithm; `frontSqrt_sound`: every answer is correct for every realization and every square root `θ` of `a` generating `L`. Examples (`Mixed/FrontSqrtExamples`, `#guard`, seconds): `∫ √(eˣ + 1)`, `∫ eˣ√(eˣ + 1)`, `∫ 1/√(eˣ + 1)`, `∫ √(log x)/x`, `∫ (1 + 1/x)/√(x + log x)` elementary; `∫ √(eˣ + x)`, `∫ √(log x)`, `∫ √(x + log x)` not elementary. With the antiderivative (`Mixed/FrontSqrtW.lean`): `frontSqrtEW` mirrors `frontSqrtE` (`frontSqrtEW_isSome`) and returns the witness of `keDecideCW` below an exponential or `y` from `kpSolveK` below a logarithm (`kpK_antiderivative`: `(y θ)′ = B/Aᵏ θ`), valid for every realization (`frontSqrtEW_valid`, `SqW.Valid`); `frontSqrtShow` prints it (`Mixed/FrontSqrtWExamples`, `#guard`: `∫ √(eˣ + 1) = 2√(eˣ + 1) + 2 log(1 − √(eˣ + 1)) − log(−eˣ)`, `∫ eˣ√(eˣ + 1) = (2/3)(1 + eˣ)√(eˣ + 1)`, `∫ √(log x)/x = (2/3) log x √(log x)`, `∫ (1 + 1/x)/√(x + log x) = 2√(x + log x)`). **With poles** (`Mixed/FrontSqrtPole.lean`, `frontSqrtP a e₁ cs`): the poles `c_q` given as expressions one level below the top, the denominator of `e₁` checked to be `c tᵏ ∏(t − c_q) Aˡ` by exact divisions (`divLins`), dispatched to `kqDecide` (logarithm) or `kxDecide` (exponential); `frontSqrtP_sound` (`ev_pair_scale`). Examples (`Mixed/FrontSqrtPoleExamples`): `∫ √(log x)/(x(log x − 1))`, `∫ √(eˣ + 1)/(eˣ − 1)` elementary, `∫ √(log x)/(log x − 1)` not. **With an `n`-th root over a logarithm** (`Mixed/FrontRoot.lean`, `frontRootLog n a [e₀, e₁, …]`): `∫ ∑ⱼ eⱼ θʲ`, `θⁿ = a`, with `a` a squarefree polynomial in the top logarithm, `gcd(n, deg a) = 1`, denominators `c aᵏ` for `j ≥ 1`: `e₀` by `elM`, the others by `kpDecideK` (the components decouple, `kl_iff`); `frontRootLog_sound`. Examples (`Mixed/FrontRootExamples`): `∫ (log x)^{1/3}/x`, `∫ (1 + (log x)^{2/3})/x` elementary, `∫ (log x)^{1/3}` not. **Whole integrands `e₀ + e₁ √a`** over a top level of either kind (`Mixed/FrontSqrtSum.lean`, `frontSqrtSum`): `e₀` by `elM`, `e₁ √a` by `frontSqrtE`, elementary iff both are (`kl_componentsW`; conversely `add_in` with `e₀` integrable over every elementary extension, lifted by `isElementary_alg`); `frontSqrtSum_sound`. Examples (`Mixed/FrontSqrtSumExamples`): `∫ (eˣ + √(eˣ + 1))`, `∫ (1 + √(log x))/x` elementary; `∫ (eˣ/x + √(eˣ + 1))`, `∫ (1/log x + √(log x)/x)` not. With the antiderivatives: `frontSqrtSumW` (`elMW` pieces for `e₀`, the square-root witness for `e₁ √a`; `frontSqrtSumW_isSome`, `frontSqrtSumW_valid`, printed by `frontSqrtSumShow`, `Mixed/FrontSqrtSumWExamples`), and `frontSqrtPW` with poles (the witnesses of `kqDecideCW`/`kxDecideCW`; `frontSqrtPW_isSome`, `frontSqrtPW_valid`, `Mixed/FrontSqrtPoleW`). **Arbitrary rational expressions in `√a`** (`Mixed/FrontSqrtAuto.lean`, `frontSqrtAuto a s`): `s : SE` has `√a` as an atom (`exp`/`log` of `√a`-free arguments); `SE.split` rewrites it as `e₀ + e₁ √a` by arithmetic in the quadratic extension (`(u₀ + u₁θ)⁻¹ = (u₀ − u₁θ)/(u₀² − u₁²a)`), then `frontSqrtSum`; `SE.split_spec` (correct when `θ` is not in a field containing the values, also at `0⁻¹ = 0`), `theta_notMem` (`X² − A` is the minimal polynomial over `Fₘ₊₁`), `frontSqrtAuto_sound`, and `frontSqrtAutoW_valid` with the antiderivative. Examples (`Mixed/FrontSqrtAutoExamples`): `∫ 1/√(eˣ + 1)`, `∫ eˣ/(√(eˣ + 1) + 1)`, `∫ (1 + √(log x))²/x` elementary, `∫ (log x)^{3/2}` not. **Arbitrary rational expressions in an `n`-th root over a logarithm** (`Mixed/FrontRootAuto.lean`, `frontRootAuto n a s`): `SE.splitN` rewrites `s` as `∑_{j<n} eⱼ θʲ`, products by the multiplication matrix (`mul_lemma`), inverses by the first column of the adjugate over the determinant (symbolic determinants `detE`; `inv_lemma` in `Mixed/RootArith.lean`, valid also for the element `0`), then `frontRootLog`; `SE.splitN_spec` (needs `1, θ, …, θⁿ⁻¹` independent over a field containing the values: `theta_indep`, `Xⁿ − A` is the minimal polynomial over `Fₘ₊₁`), `frontRootAuto_sound`, `frontRootAutoW_valid`. Examples (`Mixed/FrontRootAutoExamples`): `∫ 1/(x (log x)^{1/3}) = (3/2)(log x)^{2/3}`, `∫ (1 + (log x)^{1/3})²/x`, `∫ (θ + 1)/(xθ)` elementary, `∫ (log x)^{-1/3}`, `∫ (log x)^{2/3}` not. Inverses whose norm is not a power of `a` (e.g. `1/(1 + θ)`) give denominators outside `frontRootLog`'s shape: answer `none` (such integrands, with the poles and a number field for the residues given, are decided by `kvDecide`, see below, reached from expressions by `frontRootAutoP`). **`n`-th roots with poles, from expressions** (`Mixed/FrontRootPole.lean`, `FrontRootSumP.lean`, `FrontRootAutoP.lean`): `frontRootP M n j zN gs a e₁ cs` decides `∫ e₁ θʲ`, `θⁿ = a` over a logarithm, the denominator of `e₁` checked to be `c ∏(t − c_q) Aˡ` by exact divisions and dispatched to `kvDecide` with the number field `ℚ[X]/(M)` (`frontRootP_sound`); `frontRootSumP` decides whole integrands `∑_{j<n} eⱼ θʲ` (`e₀` by `elM`, pole-free components by `kpDecideK`, components with poles by `kvDecide`; `frontRootSumP_sound`: the components decouple by `kl_componentsW`, and conversely positive answers hold over every elementary extension — `kvDecide_in`, `Mixed/KVIn.lean` — so they add up); `frontRootAutoP` splits an arbitrary rational expression in `θ` by `SE.splitN` first (`frontRootAutoP_sound`). Examples (`Mixed/FrontRootPoleExamples`, `FrontRootSumPExamples`, `FrontRootAutoPExamples`, `#guard`, 2–4 min each file): `∫ ∛(log x)/(x(log x − 1))`, `∫ (1/x + θ/(x(log x − 1)) + θ²/x)`, **`∫ dx/(x(1 + ∛(log x)))`** elementary; `∫ ∛(log x)/(log x − 1)`, `∫ dx/(1 + ∛(log x))` not. **With poles** (`Mixed/FrontSqrtSumP.lean`): `frontSqrtPE` is `frontSqrtP` over a given tower expression; `frontSqrtSumP a e₀ e₁ cs` (`e₀` by `elM`, `e₁ √a` with poles `cs` by `frontSqrtPE`; `frontSqrtSumP_sound`, `frontSqrtSumPW_valid`) and `frontSqrtAutoP a s cs` (`s` rational in `√a`, split by `SE.split`; `frontSqrtAutoP_sound`, `frontSqrtAutoPW_valid`). Examples (`Mixed/FrontSqrtSumPExamples`): `∫ 1/(x(1 + √(log x)))` elementary, `∫ 1/(1 + √(log x))` not (seconds). **Non-Kummer algebraic functions over a logarithm** (`Mixed/FrontNK.lean`, `frontNKLog ps es`): `∫ ∑ⱼ eⱼ θʲ` for `θⁿ + ∑ aᵢ θⁱ = 0`, the coefficients compiling to polynomials in the top logarithm and the curve with a single place at infinity (`nkShape`): power sums `traceCodes` (checked by `traceC`), the candidate from the shape (`nkCandV`) in `searchTVP`, the trace part by `elM`; `frontNKLog_sound` (via `nk_iffTV`). Examples (`Mixed/FrontNKExamples`, about 30 s each): for `θ³ + θ = x log x`, `∫ θ` and `∫ θ²` are not elementary. **Antiderivatives from every front end**: `frontRootLogW` (`elMW` pieces for `e₀`, `yⱼ` with `(yⱼ θʲ)′ = eⱼ θʲ` from `kpSolveK`; `frontRootLogW_isSome`, `frontRootLogW_valid`, `frontRootLogShow`, `Mixed/FrontRootW`), `frontNKLogW` (the trace part by `elMW`, the exact part `∑ Yₖ θᵏ` by `exactTLSW` on the shape candidate; `frontNKLogW_isSome`, `frontNKLogW_valid`: `∑ eⱼ θʲ = τ + (∑ Yₖ θᵏ)′`, `frontNKLogShow`, `Mixed/FrontNKW`), besides `frontSqrtEW`, `frontSqrtSumW`, `frontSqrtPW` above |
| **Rational expressions in an `n`-th root over the top level** (`θⁿ = a`, `a` an expression compiling to a squarefree polynomial `A(t)` of degree prime to `n` in the top generator `t`, a logarithm **or an exponential**; e.g. `∛(x + eˣ)`, `∛(1 + eˣ)/(eˣ − x)`, `1/(1 + ∛(log x))`) | `Curves.MT.Front.frontRootAutoX M n zN a s pls gss` (`Mixed/FrontRootAutoX.lean`): the expression `s : SE` rational in `θ` is split as `∑_{j<n} eⱼ θʲ` (`SE.splitN`, adjugate inverses in `K(θ)`), and `frontRootSumX` (`Mixed/FrontRootSumX.lean`) decides the components: `e₀` by `elM`; below a logarithm `rootComp` (`kpDecideK` without poles, `kvDecide` with the poles `pls[j]`); below an exponential `rootCompE` (denominator `c tᵏ ∏(t − c_q) Aˡ` by exact divisions; `krDecide` without poles, `kyDecide` with poles and the roots `gss[j]` of the residue invariants in the number field `ℚ[X]/(M)`). Logarithmic top levels alone: `frontRootSumP`, `frontRootAutoP` (`Mixed/FrontRootSumP.lean`, `FrontRootAutoP.lean`) | `frontRootAutoX_sound`, `frontRootSumX_sound`: every answer is correct for every realization of the compiled tower and every `n`-th root `θ` of `a` generating `L`. The components decouple (`kl_componentsW`) and, conversely, integrable components add up by **`HasElementaryIntegral.sum`** (`Elementary/CommonExt.lean`: elementary integrals persist over every differential extension field and therefore add — no common-extension hypothesis). Examples (`Mixed/FrontRootXExamples`, `FrontRootAutoPExamples`, `#guard`): `∫ ∛(x + eˣ)` and `∫ ∛(1 + eˣ)/(eˣ − x)` not elementary, `∫ (eˣ + ∛(1 + eˣ))` elementary; `∫ 1/(1 + ∛(log x))` not elementary, `∫ 1/(x(1 + ∛(log x)))` elementary |
| **Square root of a cubic over an exponential level, with poles: the Mordell–Weil case** (`θ² = A(t)`, `deg A = 3`, `t = exp`, linear base, any level; e.g. `∫ √(e³ˣ − eˣ + x²)/(x(eˣ − 1))`) | `Curves.MT.MTower.kxDecideNC` / `kxSearch` / `kxAuto` (`Mixed/KXAllLevels.lean`, `KXSearch.lean`, `KXAuto.lean`), from expressions `Curves.MT.Front.frontSqrtPAuto` (`Mixed/FrontSqrtPoleNC.lean`): relation search for dependent classes, otherwise independence certificates in the Mordell–Weil group of the elliptic curve over `Kₘ(X)` — Manin-map certificates (fast path), canonical-height certificates, descent for curves constant up to scaling (`stepI`, `recKF`) | **`kxDecideNC_decides`**, **`kxAuto_decides`**, **`frontSqrtPAuto_decides`**: eventual, persistent, correct answers — **unconditionally** (standard axioms). Completeness of the height certificate is **`ExH.certQ_exists_nc`** (`Mixed/ExH*.lean`): on every `y² = x³ + A x + B` over `K(X)` not constant up to scaling, `k · ĥ` is natural-valued for some `k > 0` and `ĥ` vanishes only on torsion (`ExH.hint_htor`), proved elementarily (points of everywhere non-singular reduction form a subgroup of finite exponent on which the weighted height quadruples exactly under doubling); no Manin kernel theorem, no Lang–Néron theorem |
| **Antiderivatives**, not only answers: elementary expressions and mixed towers over a curve | `Curves.MT.elMW` (`Mixed/MTWit.lean`) mirrors `elM` and returns, when the integral is elementary, the pieces of an antiderivative per level `tₘ`: the Hermite part `gn/gd`, the polynomial part (the limited-integration chain `mchainW` below a logarithm, the Risch-equation solutions `rdeSolM` below an exponential, `pc/t^kk`) and the logarithmic part `∑_{s(α)=0} r(α) log (t − α)` (`log (1 − α/t)` below an exponential; `r` the residue polynomial); at the base, the remaining integrand on the curve. `Curves.MT.Front.frontIntegrate` / `integrateShow` (`Mixed/FrontIntegrate.lean`) print it | `elMW_isSome` (answers exactly as `elM`), `MTower.elMW_valid` (`Mixed/MTWitSound.lean`: every returned witness is valid — `q = (gn/gd + pc/t^kk)′ + b/s + c₀` level by level, `s` separable, residue test passed, the base integrand has an elementary integral), `LevelOK.rootSum` (`b/s = ∑ r(α) (t − α)′/(t − α) − (∑ r(α)) e` with constant `r(α)` in any extension where `s` splits; `Differential.rootSum_explicit`, `Liouville/RootSumExplicit.lean`), `frontIntegrate_valid`. Examples (`Mixed/FrontIntegrateExamples.lean`, `#guard`): `∫ x e^{x²} = ½ e^{x²}`, `∫ dx/(x log x) = log log x`, `∫ 2 log x/(x(log² x − 2)) = ∑_{a²=2} log(log x − a)`, `∫ e^{eˣ} eˣ = e^{eˣ}`, `∫ dx/(x² + 1) = ∑_{a²+1=0} log(x − a)/(2a)`. **The base part** is explicit when the base curve is a line (base `ℚ(x)`: `baseRat`, `integrateRational`, `baseRat_spec`, `ratLog_explicit` in `Mixed/MTBaseLine.lean`); on any other curve the total decision returns its witness (`decideTotalW`, mirrored through `decideLogW`, `decideAutoFullW`, `stageNFW`, `decideLoopW`, `CertQ.runW`, `decideEnumW`, answering exactly as `decideTotal`: `decideTotalW_isSome`, `Torsion/CurveWit*.lean`): the number field `ℚ[g]/(M)`, the exact part `v = Wsol(cs)/R0` and the logarithms `cⱼ log (Wⱼ(x, y)/Qⱼ(x))`, with `f = v′ + ∑ cⱼ uⱼ′/uⱼ` proved for every realization of the curve and every embedding of the number field into the constants (`CurveWQ.valid`, `baseCurve_explicit` in `Mixed/MTBaseCurve.lean`); a witness found through a Möbius-transformed certificate is an antiderivative in the variables `X = 1/(x − e)`, `Y = y Xᵏ⁰` for the original derivation (`mob_curve`, `CurveWQ.validMob`, `baseCurve_explicit_mob`: valid on the transformed curve for the derivation rescaled by `dx/dX`, multiplied back) |
| **Antiderivatives for the algebraic (radical) deciders** | `kpSolve` (`Mixed/KPWit`), `keDecideCW` (`KEWit`), `kqDecideCW` (`KQWit`), `kxDecideCW` (`KXWit`), `kqmDecideCW` (`KQMWit`), `krDecideCW` (`KRWit`), `kyDecideCW` (`KYWit`), `kzDecideCW` (`KZWit`): each mirrors its decider and returns, with a `true` answer, the solution of the (parametric) Risch equation and the logarithmic columns | `…_isSome` (answers exactly as the decider) and `…_valid`. For `kpSolve`, `keDecideCW`, `kqDecideCW`, `krDecideCW` the validity predicate is the identity: `∫ B θʲ = y θʲ` (`kp_antiderivative`, plain cases), or `∫ f = (y/q₀) θʲ + ∑ₖ (−qₖ/q₀) ∫ colₖ θʲ` (`prde_param_eqN`). For `kxDecideCW`, `kqmDecideCW`, `kyDecideCW`, `kzDecideCW` the predicate `Valid` says only that the returned `(q, y)` is in the output of the parametric solver `prdeC` on the integrand and the returned columns, that `q₀ ≠ 0`, and that every column is a twist of the stated form (`SqCol.Good`; `kyColM … = some cols` with `Â = (zⁿ/κ) θⁿ`); the identity then follows by `sqcols_antiderivative` (resp. `prde_param_eqN`), a step that no theorem takes for these four. The columns, where a theorem gives them: square roots `ρ (log(W₀ + W₁ Y) − ½ log N)`, `Y² = Â` (`SqCol.logs`, `colY_logDeriv`, `ke_param_antiderivative`, `kq_param_antiderivative`); `n`-th roots `∑_k (sʲ/n) ζ^{(n−j)k} log W(ζᵏ Y₀)` (`kr_col_logs`), and for number-field residues `ky_root_logs` gives the image of each column under each embedding of `N` (the coordinates would follow by the Vandermonde system in the roots of `M`; that step is not formalized) — in any extension with the constants `√κ`, `ⁿ√κ`, `ζₙ` |
| **Antiderivatives for the non-Kummer deciders** (non-constant curves `θⁿ + ∑ aᵢ(t) θⁱ = 0` with an Eisenstein certificate `eisCk`: a squarefree non-constant `q(t)` dividing every `aᵢ`, `i < n`, and prime to `a₀/q`; several places at infinity — split or ramified — and above `t = 0`, logarithmic and exponential levels) | `nkInfVGW`, `nkInfVRW` (`Mixed/NKWitInfVG.lean`, `NKWitInfVR.lean`), `nkETVGW`, `nkETVRW`, `nkET0W`, `nkET0RW` (`Mixed/NKWitET.lean`): the trace part through `elMW`, the exact part through witness mirrors of the whole exact-part pipeline — the system solution `(e, Z)` with common denominator `D` gives `Yᵢ = Zᵢ/(e₀ D)`, `cᵢ = −eᵢ₊₁/e₀` (`exactWLEW`, `Mixed/NKExactWit.lean`), rescaled by `t^{−rᵢ}` (`exactWRSLW`, `exactWREVLSW`) and moved to the power basis `Yθₖ = ∑ᵢ Yᵢ Tᵢₖ` (`exactTLVGW`, `exactTLEVGW`) — and the accepted candidate's units (`searchPW`, generic, `Mixed/NKSearchW.lean`) | `nk_integrateInfVGPW`, `nk_integrateInfVRPW`, `nk_integrateETInfVGPW`, `nk_integrateETInfVRPW`, `nk_integrateETInf0PW`, `nk_integrateETInf0RPW`, several slopes `nk_integrateInfVMRPW`, `nk_integrateETInfVMRPW` (`Mixed/NKMultiRWit`), `nk_integrateETInf0MRPW` (`Mixed/NKMultiR0Wit`), with residue-free poles `nk_integrateInfVMRRPW`, `nk_integrateETInfVMRRPW` (`Mixed/NKMultiRRWit`), and for single places at infinity (and above `0`) `nk_integrateTV`, `nk_integrateTEV` (any coefficients), `nk_integrateTR`, `nk_integrateTRE` (constant curves; `Mixed/NKWitTV`, `NKWitTEV`, `NKWitTR`, `NKWitTRE` — the single-place tests are the parametric pipeline without parameters, `exactTV_eq`, `exactTEV_eq`, `exactTR_eq`; the rationally gauged `exactWRE` has its own mirror `exactWREW`): for every large bound the procedure answers, the answer is `some _` exactly when the integral is elementary, and then it carries a valid antiderivative of the trace part `τ` (`ValidW`) and units `uᵢ ≠ 0` (S-units `uᵢ t^{−jᵢ}` above `t = 0`) with `f(θ) = τ + (∑ₖ Yₖ θᵏ)′ + ∑ᵢ cᵢ uᵢ′/uᵢ` (`nk_explicit_core`, `NKExpl`). `elMW_validE` needs only `L` elementary over `F₀` (`isElementary_alg`: `L = Fₙ(θ)` with `θ` integral). With precomputed candidates first: `nk_integrateTRP`, `nk_integrateTREP` (`Mixed/NKWitP`, generic prefix `prefW`). Example (`Mixed/NKWitExamples`, `#guard`): over `t = log x`, `θ³ + tθ = t²`, the pipeline returns the exact part `Y = (0, 1, 0)` of `θ′`, i.e. `∫ θ′ = θ`. Residue-free finite poles: `nk_integrateTVR`, `nk_integrateTEVR` (single places, `Mixed/NKWitTVR`, `NKWitTEVR`; the constructive counterparts of `nk_decidesR`, `nk_decidesRE`); non-zero residues with a logarithm certificate: `nk_integrateTVC`, `nk_integrateTEVC`, `nk_integrateInfVMRC`, `nk_integrateETInfVMRC` (`Mixed/NKWitC`, `integrate_of_logs`). Places at infinity (or above `0`) that become rational after a change of base curve: `bc_integrates` (`Mixed/NKBCW`, generic: the witness is valid in a tower `T′` over the new base curve inside an algebraic extension `L′ ⊇ L`, where the translated codes take the original values) with instances `nk_integrateInfVMR_bc`, `nk_integrateETInfVMR_bc` (`Mixed/NKBCW`, `NKBCWE`), `nk_integrateETInfVGP_bc`, `nk_integrateETInfVRP_bc`, `nk_integrateETInf0P_bc`, `nk_integrateETInf0RP_bc` (`Mixed/NKBCW3`), `nk_integrateInfVGP_bc`, `nk_integrateInfVRP_bc` (`Mixed/NKBCW2`); the `indepC`/`indepWC` certificates are turned into the `…PW` hypothesis by `hli_of_indepC`, `hli_of_indepWC0` (`Mixed/NKIndepPW`, `NKIndepPW0`). Not yet constructive: the first NK deciders with supplied bases (`nk_decides`, `nk_decidesT`, `…E`, `…ET`, `…2`, `…ET2`, superseded by the constructive versions above), and `searchTVP` (precomputed candidates only). Units over `ℚ(α)` (constant curves): `nk_integrateRNTR`, `nk_integrateETRNTRE` (`Mixed/NKWitRNTR`, `NKWitTREL`; `exactTRL` is the parametric pipeline `exactTLS` (`exactTRL_eq`), and the exponential one gets a witness mirror with parameters, `exactTRELW_valid`), with the explicit form `NKExplRN`: `f(θ) = τ + (∑ₖ Yₖ θᵏ)′ + ∑_{p,i} e_{p,i} u_{p,i}′/u_{p,i}` for the conjugate units `u_{p,i} = U_p(αᵢ)` and `e = c · V(α)⁻¹` (`rn_explicit`) |
| **One function on expressions** (`x`, rationals, `+`, `·`, `−`, `⁻¹`, roots, `exp`, `log`): towers of `exp`/`log` over `ℚ(x)` or over one root of a squarefree polynomial; rational functions; one root of a polynomial, or of a rational function (square roots; any exponent when the numerator or the denominator is linear); two roots, one of a linear polynomial (also nested); two square roots; algebraic constants in a rational function, or with one or two exponentials (this includes `sin`, `cos` read through `exp(i a)`) | `Uni.uDecide`, `Uni.uDecide0` (`Mixed/Unified.lean`, `Mixed/UnifiedConst.lean`): the class is read from the nodes of the expression, no search; `Uni.uDecideS`: the same with any search for certificates as an argument; `Uni.uRun`, `Uni.uRun0` run a certificate found by the tool | `uDecide_spec`, `uDecide0_spec`, `uRun_spec`, `uRun0_spec` (also: any number of square roots, a root of `c qᵏ`, a root over a tower of exponentials and logarithms, one arctangent of a rational function): the answer is the decision for the value of the expression (`UE.val`; the inverse is that of the field, `0⁻¹ = 0`, and the tool refuses a denominator that its tests find identically zero, `CLI/Deg260.lean`) in every differential field in which its nodes are a root, an exponential, a logarithm of their arguments and which is generated by `x` and their values over its constants; `uDecide_total`: on the decidable class `uClass` the function answers |

The height-two towers (primitive, exponential with polynomial argument, hyperexponential with
arbitrary `η`) are reachable through `Tower.Tower2Spec R` / `Tower.integrate2_decides`
(`Computable/Integrate2.lean`); all height-three towers above are reachable through one entry point: `Tower.Tower3Spec R`
describes the tower (fifteen shapes), `Tower3Spec.certs` are its executable side conditions,
`Tower3Spec.integrate3` dispatches, and `Tower.integrate3_decides` (`Computable/Integrate3.lean`)
states, for every shape with valid certificates and every `A / D` of the field,
`HasElementaryIntegral (A / D) ↔ integrate3 s A D = true` — over the concrete differential fields
`RatFunc (RatFunc (RatFunc R))` with `x′ = 1`, `t₁′ = s.w₂`, `t₂′ = s.w₃`.

All tower integrators accept an **arbitrary** element `A / D` of the field (only `D ≠ 0` is assumed)
and make no assumption on constants. Examples proved by kernel evaluation: `∫ dx / log x`,
`∫ e^{-x²} dx`, `∫ e^{1/x} dx`, `∫ log² x / (x + 1) dx` are not elementary; `∫ dx / (x (log² x + 1))`,
`∫ log² x dx` are.

The pipeline: Hermite reduction (generic, totally correct at every tower level whose relevant
primes are normal) → polynomial / Laurent part (recursive limited integration `primLoop`, resp. one
Risch differential equation `rdeRational` per power of `t`) → logarithmic part by a
**resultant-free Rothstein–Trager test** (`Differential.residueTest`, `GPoly.residueCheck`):
with `r s′ ≡ b (mod s)`, all residues of `b / s` are constants iff
`s ∣ r^κ ∂ₜs − ∂ₜr s^κ`. Necessity is `dvd_residueTest`, sufficiency
`hasElementaryIntegral_of_residueTest` (splitting field, `∑ r(α) log (t − α)`); no algebraic numbers
are needed at run time.

**Height three** is decided completely for two primitives: `Tower.integratePrim2` = Hermite
reduction at `t₂` over the computable field `R(x)(t₁)`, residue test, and the polynomial part
`CPoly.integratePrim2PolyGen` (one parametric limited-integration problem in `R(x)(t₁)` per power
of `t₂`, ending in the height-two integrator). Kernel-checked examples
(`Computable/IntegratePrim2Example.lean`): `∫ log x log (x+1)`, `∫ 1 / (log x log (x+1))`,
`∫ log (x+1) / log x` are not elementary; `∫ (log (x+1)/x + log x/(x+1))`,
`∫ 1 / ((x+1) log (x+1))` are.

**Nested logarithms** (`t₂′ = W = u′ / u ∈ R(x)(t₁)`): in-field integration in `R(x)(t₁)`
(`Tower.isDerivPrim`, complete over every constant extension — the certificate that `t₂` is a new
transcendental), limited integration with a parameter function having simple poles
(`Tower.limitedPrimW`: the simple parts must cancel, `r_G s_W = c r_W s_G`, by
`Differential.deriv_eq_poly_add_two_proper`), the loop `Tower.prim2LoopW`, and at level `0` the
observation that `c₀ u′ / u` is just one more logarithmic derivative. Kernel-checked
(`Computable/IntegrateNestedLogExample.lean`): `∫ log log x dx`, `∫ dx / log log x` are not
elementary; `∫ dx / (x log x log log x)`, `∫ log log x / x dx`, `∫ log log x / (x log x) dx` are.

**Non-elementary nested primitives** (`li x`-type): at level `0` the constant `c₀` of Liouville's
theorem is pinned down because the residue test is *affine* in `c₀`
(`Differential.dvd_residueTest_affine`, `Tower.nestedConst`, `Tower.nestedConst_complete`); then
`∫ ρ = c₀ t₂ + ∫ (ρ - c₀ W)` is handed to the height-two integrator. Kernel-checked
(`Computable/IntegrateLiExample.lean`): `∫ li x dx`, `∫ dx / li x` are not elementary over
`ℚ(x, log x, li x)`; `∫ li x / x dx`, `∫ dx / log² x`, `∫ li x / log x dx`, `∫ dx / (log x li x)` are.

**Mixed towers** (`t₂ = exp a` over `R(x)(t₁)`): the Risch differential equation over a primitive
extension, `Tower.rdePrim` — denominator by `Differential.rde_denominator_regular`, polynomial part
by top-coefficient recursion (`Tower.rde_poly_top`), each step one `rdeRational` over `R(x)`; sound
and complete (`rdePrim_complete`, uniqueness `eq_zero_of_rde_homogeneous`). Kernel-checked
(`Computable/IntegrateExpPrimExample.lean`): `∫ eˣ log x`, `∫ eˣ / log x`, `∫ log x / eˣ`,
`∫ eˣ / x` are not elementary over `ℚ(x, log x, eˣ)`; `∫ eˣ (log x + 1/x)`, `∫ eˣ/(eˣ+1)` are.

**Logarithms over an exponential** (`t₂′ = W = U′ / U ∈ R(x)(eᵃ)`): in-field integration in
`R(x)(eᵃ)` (`Tower.isDerivExp`, complete over every constant extension; `Tower.derivExpSol`
returns the antiderivative), limited integration with a parameter function
(`Tower.limitedExpW` / `Tower.limitedExpSol`: the constant is forced either by the proper parts,
`r_G s_W = c r_W s_G` (`Differential.deriv_eq_laurent_add_two_proper_exp`), by a parametric Risch
equation `y′ + (j − k) a′ y = Gⱼ − c Wⱼ` over `R(x)` (`CPoly.prdeRationalG`), or by rational limited
integration at the constant term), the loop `Tower.primExpLoopW`, and at level `0` the observation
that `c₀ U′ / U` is one more logarithmic derivative. Kernel-checked
(`Computable/IntegratePrimExpExample.lean`): `∫ log (eˣ + 1) dx`, `∫ dx / log (eˣ + 1)` are not
elementary; `∫ eˣ log (eˣ + 1) dx`, `∫ eˣ log (eˣ + 1) / (eˣ + 1) dx`,
`∫ eˣ / ((eˣ + 1) log (eˣ + 1)) dx` are.

**Non-elementary primitives over an exponential** (`t₂′ = W ∈ R(x)(eᵃ)`, the proper part of `W`
at `eᵃ` failing the residue test): the Liouville constant is again pinned down by the
residue-affine test (`Tower.nestedConstE`, `Tower.nestedConstE_complete`; the Laurent parts at
`eᵃ` are absorbed into the cofactor of `dvd_residueTest_mul`), a Laurent polynomial minus `c W`
has constant residues only for `c = 0` (`Tower.laurent_const_eq_zero`), and
`∫ ρ = c t₂ + ∫ (ρ - c W)` goes to `integrateExp`. Kernel-checked
(`Computable/IntegrateLiExpExample.lean`, `t₂ = ∫ dx / (eˣ + x)`): `∫ x t₂ dx`, `∫ dx / t₂` are
not elementary; `∫ t₂ dx = (x − 1) t₂ − x + log (eˣ + x)`, `∫ t₂ / (eˣ + x) dx` are.

Intermediate decided classes at height three (two independent primitives `t₁, t₂` over `R(x)`, e.g.
`log x`, `log (x + 1)`): `A ∈ R(x)[t₁]` viewed in `R(x)(t₁)(t₂)` (`CPoly.prim2Base_decides`) and
`A(t₁) · t₂` (`CPoly.integratePrim2Times_decides`) and, more generally, all polynomials
`∑ Aₖ(x, t₁) t₂ ^ k` with `Aₖ ∈ R(x)[t₁]` (`CPoly.integratePrim2Poly`,
`CPoly.integratePrim2Poly_decides`, both directions), simple poles at `t₂`
(`CPoly.prim2Residue_decides`) and their combination (`CPoly.prim2Full_decides`);
`CPoly.Prim2Example.log_mul_log_not_elementary` proves, by kernel computation, that
`∫ log x · log (x + 1) dx` is not elementary. With **arbitrary** coefficients `Aₖ ∈ R(x)(t₁)`:
`CPoly.integratePrim2PolyGen` / `CPoly.integratePrim2PolyGen_decides` (iff) decide `∑ Aₖ t₂ ^ k`,
and `CPoly.prim2BaseGen_decides` shows that every element of `R(x)(t₁)` viewed in the larger field
is decided by the height-two integrator.

## Command-line tool

`lake build rtb` produces `.lake/build/bin/rtb` (a few minutes the first time; start-up 0.06 s).
Formulas are arguments or lines of standard input; `--time` prints the time per formula;
`--total` answers only with the total integrators that have a theorem (no substitution, no
search bound) and says `outside the class of the total integrators` otherwise; `--ref` prints
a value of the verified function `Uni.uDecideS` (`uDecide0` with algebraic constants) on the
parsed expression — correct and total on its class whatever its search argument
(`uDecideS_spec`, `uDecideS_total`; see *One statement* below) — or, under the search budget of
`--ref`, the first answer of the budgeted search (`Uni.uSearchAns`, correct by
`uSearchAns_spec`); when the budget cuts a certificate and nothing answered, `--ref` refuses
(`no answer: search budget exhausted`), also on inputs of `uClass`: totality is a theorem about
`uDecideS`, not about what `--ref` prints.

```
$ rtb 'x*exp(x^2)' '1/log(x)' '1/(x*sqrt(log(x)))' 'sqrt(x^2+1)'
```

Each answer first echoes the integrand as it was understood, then `elementary` with the pieces of
the antiderivative, `not elementary`, or `no answer at this bound`.

| input | route | time (native, this machine) |
|---|---|---|
| rational functions, towers of `exp`/`log` over `ℚ(x)`; hyperbolic functions (rewritten with `exp`); `a^b` with a non-constant exponent (read as `exp(b log a)`) | `integrateShowF` (`frontIntegrateF_valid`, `frontIntegrateF_none`) | 1–90 ms |
| one square root of an `exp`/`log` expression, any rational expression in it | `frontSqrtAutoShow` | ≈ 0.1 s |
| one `n`-th root (`n ≥ 3`) of an expression with a logarithm on top | `frontRootAutoShow` | ≈ 0.15 s |
| radicals of `exp`/`log` expressions **with poles outside the branch points** (`1/(1+√(log x))`, `√(x+log x)/(log x − 1)`, `∛(log x)/(x(log x − 1))`, `∛(x+eˣ)`, and the Mordell–Weil case `√(e³ˣ−eˣ+x²)/(x(eˣ−1))`) | the tool writes each component as `N(T)/D(T)` in the top generator `T` over `ℚ(x)`, reduces it and finds the poles `T = c_q ∈ ℚ(x)` (`polesOf`, untrusted; the front ends check them), then `frontSqrtSumP` (`kq`/`kx` deciders), `frontSqrtPAuto` (Mordell–Weil relations), `frontRootSumP` / `frontRootSumX` over `ℚ(ζₙ)` for `n = 3, 4, 6` (`kv`/`ky`/`kr` deciders; the `n`-th roots of the residue invariants are searched in a short list); decision only | 35 ms – 0.3 s; cube roots with a torsion class 20–40 s; Mordell–Weil 2–3 s in every mode (`uDecideSP_spec` in the reference decision, after reading `exp(3x)` as `exp(x)³`) |
| `a^(1/n)` with `a` linear in `x` (any `n`; several root indices of one radicand are merged, `√x + ∛x` is a rational expression in `x^(1/6)`), `sqrt` of a quadratic with a rational point (or square leading coefficient), also inside `exp`/`log` | rationalising substitution to `ℚ(u)`, then the first route | 1–30 ms |
| `yⁿ = p(x)`, `p` squarefree, `gcd(n, deg p) = 1`, integrand `A/D + ∑ⱼ Bⱼ yʲ/pᵏ` (`x/√(x³+x+1)`, `1/∛(x²+1)`, …) | **`CPoly.superFront`** (`superFront_spec`, `Algebraic/SuperFront.lean`): Hermite steps and the reduction `supRed`, all over `ℚ`; the antiderivative is printed and re-checked by differentiation | < 5 ms |
| `y² = p(x)` of even degree `≥ 4`, integrand `A₀/D + (A₁/D) y` with poles at the branch points, at infinity and at points with coordinates in the field used (`1/√(x⁴+1)`, `(2x³+1)/√(x⁴+2x+3)`, `1/(x√(x⁴+x+1))`, …) | **`Sup.hypMobFront`** (`hypMobFront_spec`, `Algebraic/SupMobFront.lean`): a branch point is moved to infinity (`superFrontMob`) over the field `ℚ[θ]/(M)` of that single point | 20 ms – 5 s |
| `y² = p(x)` of odd degree with poles at rational points outside the branch points (`1/((x−2)√(x³+1))`, `(x+1)/((x−2)√(x³+1))`) | **`Sup.hypPtsFront`** (`hypPtsFront_spec`): `superFront` over `ℚ` or over the quadratic field of `√p(a)`, torsion by reduction at primes; the antiderivative is printed (`supPtsShow`) | 30 ms – 2 s |
| `yⁿ = p(x)` for `n = 3, 4, 6` with poles outside the branch points, or with `n ∣ deg p` and a rational root (`1/(x∛(x²+1))`, `1/∛(x³+1)`, `∛(x³+x)`) | **`Sup.supPtsFront`**, **`Sup.supMobFront`** (`supPtsFront_spec`, `supMobFront_spec`) over `ℚ(ζₙ)` with the `n`-th roots of `p(a)` at the rational poles adjoined (`extNth`; variants `supPtsFrontA`, `supMobFrontA` find `ζₙ` in the field; `supPtsFrontC` splits the residues along a `ℚ`-basis adapted to them, `coordsOf`, checked at run time, which keeps the divisors given to the torsion oracle small); antiderivative printed (`supPtsShow`, `supMobShow`) | 25 ms – 2 s; with non-torsion poles in a field of degree 4–6 (`1/((x−1)∛(x²+1))`, `1/((x−1)(x−2)√(x³+x+1))`) 50–90 s |
| the same radicals when `p` and `x·Rⱼ(x)` are functions of `xᵏ` (`x/√(x⁴+1)`, `x²/√(x⁶+1)`) | substitution `u = xᵏ`, then the routes above | 1–10 ms |
| `sqrt` of a quadratic without rational point (`1/√(2x²+3)`) | genus zero: always elementary (`genus0_elementary_gen`); antiderivative with `√a` printed when the poles are at the branch points | 1 ms |
| `yⁿ = c (x+b₁)^i (x+b₂)^j` with `n ∣ i+j` (`∛(x²(x+1))`), and composite indices `n = n₁n₂` with `w^(n₁) = p` parametrisable (`(x²+1)^(1/4)`) | substitutions `z = (x+b₁)/(x+b₂)`, resp. `w = y^(n₂)` and the parametrisation, then the routes above | 1–30 ms |
| several different radicals, nested radicals (`√(1+√x)`, `√x + √(x+1)`, `√(x+√(x²+1))`) | a radical whose curve has a rational parametrisation is eliminated first, then again | 1–20 ms |
| radicals of expressions in `exp(q x)` not covered above (`∛(eˣ+1)`) | substitution `u = exp(q₀ x)` | 1–30 ms |
| `c^(k x)` for one constant `c` (`2^x`, `1/(2^x+1)`), also in sums of terms homogeneous in the other occurrences of `x` and of `log c` (`x·2^x`, `2^x/x`, `2^x/x − 2^x/(log(2) x²)`: with `t = log(c)·x` a term of degree `k` is `log(c)^(−k−1)` times a term free of `log c`; the groups of each degree are integrated separately) | substitution `u = log(c)·x`; the printed antiderivative is to be divided by `log c` | 1–100 ms |
| any rational expression in `x`, `log c` and `c^(k x)` for one constant `c` (`2^x/(x+1)`, `(2^x log 2 + 1)/(2^x + x)`) | `log c` is a transcendental constant `L`: the integrand lies in `ℚ(L)(x)(t)`, `t = exp(L x/d)`, and **`Tower.integrateExp`** over the computable constant field `ℚ(L)` (`RFC.RatFuncC ℚ`) decides it (`integrateExp_decides`, an iff); decision only | 20–100 ms |
| rational expressions in `x` and `atan(u)`, `u ∈ ℚ(x)`; `asin`, `acos`, `acot` (read as arctangents, after the radical is rationalised); `asinh`, `acosh`, `atanh` (rewritten with `log`) | `atan(u)` is a primitive `t`, `t′ = u′/(1+u²)`: **`Tower.integratePrim`** (`integratePrim_decides`); the antiderivative is printed (`primShow`) | 1–5 ms |
| rational expressions in `sin`, `cos`, `tan`, `cot`, `sec`, `csc` of multiples of one angle `q x` (no other occurrence of `x`) | substitution `u = tan(q₀ x/2)`, or `u = tan(q x)` when only `tan`/`cot` of one angle occur (`√(tan x)`) | 1–15 ms |
| rational expressions in `x` and the trigonometric functions of multiples of one angle (`x sin x`, `sin x / x`, `x/(1+cos x)`) | `u = tan(q₀ x/2)` and `t = arctan u = q₀ x/2`: the integrand lies in `ℚ(u)(t)`, `t′ = 1/(1+u²)`, decided by **`Tower.integratePrim`** (`integratePrim_decides`, an iff); the antiderivative is printed in `u` and `t` | 1–10 ms |
| **any rational expression in `x`, the exponentials of the integer multiples of a polynomial `b(x)` and the sines and cosines of the integer multiples of a polynomial `a(x)`** (`eˣ sin x`, `eˣ sin(x)/x`, `x e²ˣ cos 3x`, the Fresnel integrands `sin(x²)`, `x² sin(x²)`, `e^{−x²} cos 2x`) | the field is `ℚ(i)(x)(t₁)(t₂)`, `t₁ = exp(b)`, `t₂ = exp(i a)`: two exponentials whose exponents are proportional over `ℚ(i)` but independent over `ℤ` (`Tower.expIndZNF`), decided by **`Tower.integrateExpExp`** over the computable field `ℚ(i)` — **`integrateExpExp_decidesZ`** (`Computable/IntegrateExpExpZ.lean`), the two-exponential theorem with the independence hypothesis weakened from `a′ ∉ R·a₁′` to `Tower.ExpIndZ` (no integer relation), which is all its proof uses; decision only | 20–60 ms (denominators mixing `eˣ` and `sin x`, e.g. `1/(2 + sin x + eˣ)`, do not finish in a minute) |
| the same with one logarithm of such an expression (`log(x) sin(x)`, `log(x) cos(x) + sin(x)/x`) | over `ℚ(u)(t)(log U)` by **`Tower.integrateNestedLog`** (`integrateNestedLog_decides`, an iff; its hypotheses are checked at run time); decision only | 15–80 ms |
| other radicals of rational functions of `x` (radicands with factors of different multiplicities beyond two linear ones, `1 < gcd(n, deg p) < n` when no divisor of `n` gives a parametrisable curve, poles at irrational points when the field of their coordinates has degree above 4 (`Sup.extField` adjoins the coordinates; `1/((x²−2)√(x³+1))` takes 40 s, `1/((x²+1)√(x³+1))` does not finish in 2 min); a radicand `c·Qᵉ` with `Q` squarefree is rewritten as a power of a root of `Q`) | base curve `yⁿ = s(x)`, general-curve decider | **slow**: seconds to minutes, sometimes no answer |

Why the general-curve route is slow, and what replaced it for the standard integrals. The general
decider works with points: it needs a number field containing every branch point `a` *and* the
Puiseux coefficients there (`√(s′(a))`), so `y² = x³+x+1` asks for a field of degree 24 and the
conic `y² = 2x²+3` for one of degree 16, and the irreducibility test for the defining polynomials
of such fields (whose Galois group has no element of full order, so that no degree pattern modulo
a prime can certify them) falls back on the exhaustive Kronecker search. The routes above avoid
this: `superFront` never leaves `ℚ`, and `hypMobFront` uses the field generated by *one* branch
point (`ℚ` itself when the radicand has a rational root, `ℚ[θ]/(M)` for an irreducible factor `M`
otherwise) with `torsSearch` then the reduction oracle `torsOracle` for torsion (`torsOr_spec`);
`hypPtsFront` does the same for odd degree with poles; the compiled code computes the
Hermite data once (`superFrontF`, `superFrontMobF`, proved equal to `superFront`, `superFrontMob`).
All are theorems about the echoed integrand: `superFront_spec` (any constants `Kc`),
`hypMobFront_spec` and `hypPtsFront_spec` (algebraically closed constants), standard axioms.

Speed of the general-curve route itself: the compiled code of several functions is replaced,
through proved equalities (`@[csimp]`), by versions that share work — the rows of the linear
system for the exact part (`rowsFin_eq_rowsFinF`, `rowsInf_eq_rowsInfF`, `cols_eq_colsF`), Newton's
iteration for Puiseux expansions (`evalBT_eq_evalBTF`, `newtonT_eq_newtonTF`), the choice of
primes (`autoPairs_eq_autoPairsF`) — and irreducibility over `ℚ` first tries a certificate by
factor degrees modulo primes (`Computable/DegCert.lean`: distinct-degree factorisation,
`primeSums_sound`; `irredQ_eq_irredQF`, `findFactor_eq_findFactorF`) before the exhaustive
Kronecker search. No theorem changes: the logical definitions are the old ones.

*Irreducibility by a large prime* (`Computable/BigPrime.lean`, `big_sound`, `bigK_sound`). The
factor degrees modulo small primes cannot certify a polynomial whose Galois group has no element
of a suitable cycle type — the defining polynomial of a splitting field, where every pattern is
`d, d, …, d` — and the exhaustive search enumerates the divisors of the values `F(a)`, which is
hopeless for the polynomials of degree 12 that the fields of branch points produce. For these,
`irredQ` now factors `F` modulo a Mersenne prime `p` (`2^127 − 1`, `2^521 − 1` or `2^1279 − 1`,
proved prime by the Lucas–Lehmer test of Mathlib): `F ≡ L g₁ ⋯ g_r`, each `gᵢ` checked
irreducible modulo `p` by the distinct-degree computation (`irrChk_sound`). An integral factor
of degree `e`, scaled to the leading coefficient `L`, is congruent to `L ∏_{i ∈ S} gᵢ` for a
sublist `S` (`exists_sublist_of_dvd`), and its coefficients are bounded through its values at
`e + 1` integers `a`, where it divides `L F(a)` (`coeff_lagr_le`, by Lagrange interpolation: no
bound on complex roots is needed). When `p` exceeds twice the bound, the factor *is* the
symmetric lift of `L ∏_S gᵢ`, so the lifts of the sublists of total degree `e` are tested by
division. The factorisation modulo `p` is an untrusted search (`factorU`: distinct-degree, then
equal-degree splitting); the test is compiled into `irredQ` through `irredQ_eq_irredQF`, after
the small primes, which are now tried one at a time and only while a degree remains
(`remDegs`). The extension steps of the general-curve route that hung on such a polynomial now
take milliseconds to seconds; the route itself remains slow when the branch points generate a
field of degree 12 or more (47 s for `∫ x dx` on `y³ + x y + 1 = 0`).

`tests/integrals.txt` lists standard integrals with the expected answer; `scripts/bench.sh [limit]`
runs them (one process each) and reports answer, expected answer and time; `tests/baseline.txt` is
the last recorded run: **198/198 correct, the slowest about 2 s** (`tests/slow.txt`: six more that need 15–100 s) (before these routes: 76/80 with
four timeouts at 30 s and two answers after 10 s and 13 s).

`tests/soundness.txt` (260 inputs: 101 labelled `E`, 90 `N`, 36 `M`, 33 `REJECT`; `label | input`) holds
the inputs on which the review of 2026-12-25 and the fixes of round 13 found a wrong verdict or an
unsupported claim of the reading layer, with control inputs near them, in one section per fix (a255–a260).
`scripts/soundness.py [seconds, default 30] [file] [--total|--ref|--nocert]` runs them (one process each;
`RTB_BIN` names the binary) under one rule: **never the wrong verdict; refusing is allowed.** For `E` and
`N` the first answer line must be that verdict or a refusal (`unsupported`, `outside the class`,
`no answer`, a timeout); the opposite verdict is `WRONG`. For `M` (a `where` curve whose roots have
different answers) and `REJECT` (the text denotes no function: `log(0)`, a division by an expression that
is identically zero) any verdict `elementary` / `not elementary` is `WRONG`. The exit status is 1 when a
line is `WRONG`; the last line gives the number of vectors, of wrong ones, of those answered as labelled
(or refused where no verdict exists) and of correct verdicts refused. The script reads the first answer
line only: it does not check tags, stated readings or antiderivatives. For an input whose radical is read
on a branch (sections a255, a259) the label is the verdict of the branch named on the first answer line.
The label of each input is justified independently of the tool in the `checks.tsv` of the agent's report,
which is not in the repository. The file is separate from `tests/integrals.txt` because the benchmark
counts a refusal as a failure and this test does not.


**How the benchmark reads an answer** (a203). `scripts/bench.py` reads the verdict from the
answer line alone. `rtb` prints the head `∫ <input> dx` and then the answer lines, each indented
by two spaces. First come the readings and the integrand (`read as …`, `integrand = …`,
`substitution: …`). Then one line starts with a fixed word: `elementary`, `not elementary`,
`outside the class`, `no answer`, `unsupported` or `parse error`. After it come the
antiderivative, the certificate tags `[…]` and notes. Sub-answers, such as the terms of a long
sum or the branch for the other sign of a radical, are indented further. The first line of the
answer block that starts with a fixed word (as a whole word) is the verdict, and no other text
counts. Before a203 the harness classified an answer by any unbracketed line that contained the
words. A refusal or a reading note that mentions "elementary" was then read as a decision. a193's
non-Kummer refusal ("… does not prove that the integral is not elementary", reworded by a202) was
read as N. The note of the reading `log(root(a, n)) = log(a)/n` ("the input and the reading have
an elementary integral together"), followed by `no answer within the time limit`, was read as E;
`log(sqrt(x^2+1))*root(x^5+x+1,3)/sqrt(x)` is an example. Both reading notes (`a179Pre`, `a196Pre`)
now say "HasElementaryIntegral holds for the input and the reading together". The curve front
end's refusal "unsupported: the integrand is outside the class of the curve front end" was counted
as *outside the class*. In the default mode that count was not even printed. The refusal now says
"beyond the class". The harness still computes the old classification and lists every vector
whose class differs (`changed … old X -> Y`) before the three summary lines. On the 6082 suite
vectors no class changed in any of the four modes, so no vector was counted correct through a
misread. `RTB_BIN` runs the harness on another executable. `scripts/bench.sh` and
`scripts/bench-total.sh` now call `scripts/bench.py`, so they read the answer the same way.

What is and is not verified here: the parser, the rewriting `(p/q)^(1/n) = r s^(1/n)/q`, the
canonical form `∑ⱼ Rⱼ(x) yʲ` of an expression in a radical, and the substitutions (rationalising
substitutions, `u = xᵏ`, `u = exp(q x)`, `u = log(c) x`, `u = tan(q x/2)`, `u = tan(q x)`, `x = 2 arctan(u)/q`) are ordinary unverified code (the
genus-zero substitutions are proved correct for the decision in `Genus0AutoPt`/`Genus0AutoSq`, but
the tool applies them to the expression itself); every substitution is printed, and the theorems
apply to the echoed integrand. Not accepted: trigonometric functions together with logarithms
and exponentials at once, with several logarithms, or inside radicals (the mixed towers have rational constants, and their certificate asks every
primitive level to be the logarithm of a field element, which `arctan u` is not over `ℚ`), logarithms of several different constants (`2^x 3^x`), radicals that are neither
of one of the classes above nor reducible to them (the general-curve decider is tried and may
not answer in reasonable time). The pole and `n`-th-root routes print the antiderivative through `Sup.supPtsShow` /
`Sup.supMobShow` (Hermite part, exact part and the logarithms `cⱼ log(Wⱼ/∏(x − aᵢ)^e)` with
constants in the number field used; for the Möbius route in the variables `t = 1/(x − e)`,
`w = y tᵐ`): this display recomputes the data of the decision and is not itself a theorem.
For trigonometric functions mixed with `x` the antiderivative is rebuilt from the data of
`Tower.integratePrim` (`primShow`: Hermite part, polynomial part in `t`, logarithmic part, and
the remaining rational integral in `u`); likewise a display, checked on the test integrals by
hand and numerically.

## Theory

Liouville's theorem (logarithmic, exponential, algebraic steps; towers; strong form with constant
field extension), structure theorems for primitive and exponential monomials (including Laurent
polynomials), Hermite reduction in monomial extensions, residue criterion and its converse, RDE
criteria and denominator bounds over `C(x)`, limited integration over `C(x)`, transcendence criteria
for primitives and exponentials, closure of `HasElementaryIntegral` under sums.

**Elementary integrals persist and add** (`Elementary/CommonExt.lean`, standard axioms): two
elementary extensions of `F` need not visibly have a common extension, but
**`HasElementaryIntegral.over_ext`** shows that an elementary integral of `f` over `F` gives one
over *every* differential extension field `E ⊇ F` — by the strong Liouville theorem the integral
is `v + ∑ cᵢ log uᵢ` over `F(c₁, …, c_r)` for finitely many new constants, and constants can be
adjoined to `E` simultaneously (`exists_ext_adjoin_const`: a transcendental one as the new
constant `X` of `E(X)`, an algebraic one in a finite extension; `exists_ext_adjoin_consts`). Hence
`HasElementaryIntegral.hasElementaryIntegralIn` (the extension-stable form `HasElementaryIntegralIn`
used throughout is *equivalent* to `HasElementaryIntegral`, `hasElementaryIntegralIn_iff`) and
**`HasElementaryIntegral.add`**, `.sub`, `.sum`, `hasElementaryIntegral_add_iff_left`: sums of
elementarily integrable functions are elementarily integrable, with no hypothesis beyond
characteristic `0` (`.const_mul`, `.linear` for constant coefficients;
`hasElementaryIntegral_elementary_iff`: integrability over `F` and over any elementary extension
of `F` are the same). **The constants do not matter** (`Elementary/ConstExt.lean`):
`hasElementaryIntegral_of_liouvilleIn_constField` is the converse of the strong Liouville theorem
(a Liouville form over `F(Const K)` in *any* differential field `K ⊇ F` gives an elementary
integral over `F`; adjoining finitely many constants is an elementary tower, a constant being a
logarithm of `1`), so Liouville's theorem is an equivalence (`hasElementaryIntegral_iff_liouvilleIn`),
and **`hasElementaryIntegral_constGen_iff`**: if `E ⊇ F` is generated over `F` by constants, `∫ f`
is elementary over `E` iff it is over `F` — the field of constants may be enlarged or shrunk
freely.

**Local expansions on superelliptic curves** (`Algebraic/Super*.lean`, standard axioms): for
`yⁿ = p(x)` (`p` squarefree, `gcd(n, deg p) = 1`) over constants `C`, ring embeddings of
`C⟮x⟯⟮y⟯` into Laurent series `K⸨s⸩` (`K` algebraically closed) at every place — ordinary points
(`embXY`, `x = α + s`, `y` = Hensel `n`-th root), branch points (`embB`, `x = e + sⁿ`,
`y = s U(s)`), infinity (`embI`, `x = s⁻ⁿ`, `y = s⁻ᵈ W(s)`); orders `ordAt`/`ordInf` (independent of
the chosen branch), a valuation on each (`SuperOrd`); derivations become
`(dX̂/ds)⁻¹ d/ds` (`embG_derivG`), so the residue of a Liouville form `v′ + ∑ cᵢ uᵢ′/uᵢ` at any
place is `∑ cᵢ ord uᵢ` (`res_liouville`, `res_liouville_branch`, `res_liouville_inf`);
conjugations `y ↦ ζy`, Fourier inversion, the norm, and the **degree theorem**
(`degree_le'`, `degree_eq'`: finite zeros of an integral function = its pole order at infinity,
via base change to `K(x, y)` so no roots of unity are needed in `C`); **integral closure**
`integral_of_regular'` (no finite poles ⇒ `∑ Pᵢ(x) yⁱ`), `const_of_ordAt_zero`;
**Abel's direction** `super_abel` (from a Liouville form with residues `r(Q)` and `ℚ`-linear `Λ`,
a multiple of the residue divisor becomes principal, witnessed by an integral function —
`abel_core`, `IsPrincipalS`); **residue-free Liouville forms are exact** (`super_second_kind`).

## Infrastructure for general towers

* Computable towers of any height (`Tower.Code`, `Tower.level`), generic polynomial arithmetic, gcd,
  Bézout, Hermite reduction (with completeness) and the residue test over any computable model
  (`COps` / `CField`).
* Models over **extended constants**: `CField.ofHom`, `CField.monomialIn`, `CField.mapHom`,
  `GFrac.semIn_mapHom`, `GPoly.hermiteCheck_sound_in` — the generic algorithms are correct in every
  fraction-field model, which is what the non-elementarity proofs need (the constants of the
  hypothetical elementary extension are adjoined first).
* Parametric problems over `R(x)`: verified linear solver (`CPoly.linSolve`), limited integration
  with several parameters (`CPoly.limitedCritN`), limited integration inside `R(x)(t₁)` for general
  elements (`Tower.limitedPrimGen`, sound and complete), the general `t₂`-loop
  (`Tower.prim2LoopGen`) with `CPoly.not_hasElementaryIntegral_prim2PolyGen`.
* `CPoly.Model2.of`: the two-level model hypotheses from two executable certificates.
* The Risch differential equation `y′ + g y = A/(tᵐ D₁)` over an exponential extension `R(x)(exp a)`,
  `a, g ∈ R[x]`, `t ∤ D₁` (`Tower.rdeExp`, sound; complete when `g + z a′ ≠ 0` for every integer `z`:
  `rdeExp_complete`; `RDE/ExponentialDenominator.lean`, `Computable/RDEExp*.lean`),
  with the independence certificate `Tower.expIndep` (`a′, b′` not proportional) and uniqueness
  `Tower.eq_zero_of_rde_homogeneous_exp`; kernel-checked (`Computable/IntegrateExpExpExample.lean`):
  `∫ e^{x²} eˣ dx`, `∫ e^{x²} dx` are not elementary over `ℚ(x, e^{x²}, eˣ)`, `∫ (2x+1) e^{x²} eˣ dx` is.
* The **parametric** Risch differential equation `y′ + g y = A₀ / D - c A₁ / D` over `R(x)` with one
  unknown constant `c` (`CPoly.prdeRationalG`, sound; complete over every constant extension for
  `g = Gn/Gd ≠ 0` in lowest terms without simple poles and with `deg Gn + 1 ≠ deg Gd`
  (`prdeRationalG_complete`); for the other `g` see `CPoly.prdeRationalW` below:
  `Computable/PRDEPoly.lean`, `Computable/PRDERational.lean`) — the ingredient of a primitive on
  top of an exponential.
* For **any** nested primitive `t₂′ = W ∈ R(x)(t₁)` with non-zero Hermite remainder (including
  `li x`): the polynomial-part loop (`CPoly.not_elementary_prim2PolyW`,
  `Tower.prim2LoopW_antiderivative`) and the residue test at `t₂` (`CPoly.prim2ResidueW_decides`).

**Towards exponentials with arguments in the tower** (`t₂ = exp a`, `a ∈ K[t₁]` of positive
degree, e.g. `x^x = exp (x log x)`, `e^{eˣ}`): the Risch differential equation
`y′ + g y = A / D` with `deg_t₁ g ≥ 1` is the *non-cancellation* case — the coefficients of
`Y = y D` are determined from the top by division, with no lower-level equation.
`GPoly.rdeNC` is the generic executable solver (any tower level given by its `COps` and the
code of `t′`), `GPoly.rdeNC_sound` / `GPoly.rdeNC_complete` its correctness (assuming only
`deg P′ ≤ deg P`). `Differential.transcendental_exp_arg` and
`Differential.exp_arg_no_new_constants` (`RDE/ExpArgConstants.lean`) show that such a `t₂` is a
monomial with no new constants (degree count: `n a′` is never a logarithmic derivative).
The tower `R(x)(t₁)(exp a)`, `t₁` primitive, `a ∈ R(x)[t₁]` with `deg_{t₁} a′ ≥ 1`, is
decided by `Tower.integrateExpArgPrim` (`expSplit`, Hermite reduction at `exp a`, residue test,
one `rdeNC` per power of `exp a`, `integratePrim` at level `0`). Kernel-checked
(`Computable/IntegrateExpArgPrimExample.lean`): `∫ x^x dx`, `∫ x^x log x dx`, `∫ dx / x^x` are
not elementary; `∫ (1 + log x) x^x dx = x^x`, `∫ 2 (1 + log x) x^{2x} dx = x^{2x}` are.
Over an exponential `t₁ = exp a₁` the special prime `t₁` needs the denominator bound
`Differential.rde_denominator_exp_poly` (`RDE/ExponentialDenominatorPoly.lean`: for a
polynomial coefficient only its constant term `g₀` matters at `t₁`). A pole of order `r` above
that of the right-hand side needs `e′ + (g₀ − r a₁′) e = 0` to be solvable in `R(x)`, which forces
the polynomial part of `g₀` to be `r a₁′` (`RDE/HomogeneousPolyPart.lean`); `r` is read off the
leading coefficients (`Tower.specialBound`, using the `HasNatTest` structure on the constants —
integers must be recognisable), and `Tower.rdeNCExpB` solves with denominator `t₁^{max(m, r)} D₁`
(`rdeNCExpB_complete`). The tower `R(x)(eᵃ¹)(exp a)` is decided by
`Tower.integrateExpArgExp`; e.g. `∫ e^{-x} exp (eˣ + 2x) dx = e^{-2x} exp (eˣ + 2x)` is found
through a pole of order `2` at `eˣ` where the integrand has order `1`
(`Tower.ExpArgExpExamples2.run_cancel`). Kernel-checked (`Computable/IntegrateExpArgExpExample.lean`):
`∫ e^{eˣ} dx`, `∫ e^{-eˣ} dx`, `∫ e^{eˣ} / x dx` are not elementary; `∫ eˣ e^{eˣ} dx = e^{eˣ}`,
`∫ 2 eˣ e^{2eˣ} dx` are.

### Hyperexponentials with simple poles (weak normalisation)

For `t′ = η t` with `η = Gn / Gd ∈ R(x)` arbitrary, the Risch differential equations
`y′ + n η y = f` can cancel at a simple pole `p` of `η` whose residue is a positive integer, and at
infinity when `deg Gn + 1 = deg Gd` (Bronstein, §6.1). `RDE/RationalCoeffW.lean` proves the
denominator bound `y D E ∈ C[x]` with `E = ∏ gcd(S, r - k)^k` (`S` the product of the simple primes
of `Gd`, `r Gd′ ≡ Gn (mod S)` the residue polynomial, `k` over the natural roots of any polynomial
`μ` with `S ∣ μ(r)`), the pivot bound `k∞ = deg(D E) - lc Gn / lc Gd`, and that `y′ = c η y`
(`c ∈ ℤ ∖ {0}`) has only the zero solution when `η` is not a logarithmic derivative of a radical
(certified by a repeated factor of `Gd`, or `deg Gn ≥ deg Gd`, or a simple prime whose residue is
no rational root of `μ`). No resultants and no factorisation: `μ` is found as a linear dependency among
`1, r, r², … (mod S)` by a verified elimination (`CPoly.depend`, `CPoly.depend_spec`;
`CPoly.muCheck_findMu`: the check `S ∣ μ(r)`, `μ ≠ 0` always succeeds); the rational roots of `μ`
come from the rational root theorem
(`CPoly.HasRatRoots`, instance for `ℚ`). `CPoly.rdeRationalW` is the resulting solver (sound and
complete; `CPoly.prdeRationalW` its parametric version with one unknown constant),
`Tower.rdePrimW` the corresponding RDE over `R(x)(t₁)` with a rational coefficient
(`Computable/RDEPrimW.lean`, `RDEPrimWComplete.lean` — the ingredient for a general
hyperexponential on top of a primitive tower, not yet assembled), `Tower.integrateHyperexpW` the
integrator, and `Tower.exp_arctan_not_elementary`
(`Computable/IntegrateHyperexpW.lean`) the kernel-checked statement that `∫ exp (arctan x) dx` is
not elementary, `Tower.exp_arctan_div_elementary` that `∫ exp (arctan x) / (x² + 1) dx` is
(both kernel-checked); `∫ (x² + x + 1) exp (arctan x) / (x² + 1) dx = x exp (arctan x)` is found by
`#eval`.

## Mixed algebraic–transcendental towers (in progress)

`Mixed/`, standard axioms only. Towers of logarithms and exponentials over the function field of a
curve `F(x, y) = 0` over `ℚ`:

* **Computable function fields of curves** (`Computable/CAlgVia.lean`, `Computable/CurveModel.lean`):
  `CField.algVia` models any algebraic extension of a computable differential field (products and
  zero tests modulo the minimal polynomial, inverses by the extended Euclidean algorithm,
  `y′ = −P^D(y)/P_Y(y)`); `curveModel` is the model of `Kc(x, y)`.
* **The parametric Risch equation on a curve** (`Mixed/CurveRde*.lean`): `curveRde Fc h ws`
  returns a basis of the pairs `(β, z)` with `z′ + h′ z = ∑ βⱼ wⱼ`. It is proved sound
  (`curveRde_sound`) and complete over the constants (`curveRde_complete`). Completeness uses
  pole bounds along every branch (`rde_local_lowerBd`: the potential is a derivative, so the
  leading terms cannot cancel), the ansatz `z · discR · Q = W(x, y)` (`rde_ansatz`), and
  irreducibility of `F`.
* **Elementary integrals on curves are explicit Liouville forms** (`Mixed/CurveRosenlicht.lean`,
  `curve_liouvilleForm`). With algebraically closed constants, an elementary integral is
  `v′ + ∑ cᵢ uᵢ′/uᵢ` over `Kc(x, y)` itself. This comes from the certificates:
  `certExists_of_curve`, plus the positive answers of the curve decision, which build the form.
* **One exponential over an arbitrary base** (`Mixed/ExpGen.lean`). `expGen_decides` is the
  structure theorem for `F₀(t)`, `t = exp`, given a *lift* of the base into every elementary
  extension (`ExpLift`). For curves the lift is `curve_expLift`: the curve over the new constants
  (`curve_over_constants`); transcendence and descent of Risch solutions come from
  `curveRde_complete`.
* **Decision for one exponential over a curve** (`Mixed/ExpCurveMain.lean`,
  `integrateExpCurve_decides`). Examples, by `#eval` on `y² = x³ + 1`: `∫ eˣ/√(x³+1)` is not
  elementary, and `∫ (e^y)′` is.
* **One logarithm over an arbitrary base** (`Mixed/PrimGen.lean`): with a lift of the base,
  an elementary integral of `A(t) + b(t)/sd(t)` (`t′ = η`) forces the residue test
  (`residue_of_lift_prim`) and gives the coefficient recurrence `pⱼ′ + (j + 1) η pⱼ₊₁ = Aⱼ` in the
  lift, with `A₀ − η p₁` integrable (`poly_of_lift_prim`, `prim_sum_deriv`).
* **Decision for one logarithm over a curve** (`Mixed/LogCurveMain.lean`,
  `integrateLogCurve_decides`): `t = log u`, `u` in the function field. The algorithm
  `integrateLogCurve` runs Hermite reduction, the residue test, then the polynomial part top down
  (`primChain`: `Qⱼ′ + γ η = aⱼ − (j + 1) η Qⱼ₊₁`, each solved by `curveRde` with right-hand sides
  `[·, η]`; sound and complete, `primChain_sound`/`primChain_complete`, transferred to every
  elementary extension by `curve_primLift`), and decides the constant term `a₀ − η Q₁` by
  `decideTotal`. Examples by `#eval` on `y² = x³ + 1`, `t = log x`: `∫ 1/log x` and
  `∫ log x/√(x³+1)` are not elementary; `∫ 1/(x log x)`, `∫ log x / x` and `∫ (log x)²` are.
* **Towers of logarithms over a curve, any height** (`Mixed/LT*.lean`, `Curves.LT.elT_decides`).
  The tower is realized in any differential field (`LTower`, height `n`); the same codes are
  realized in every elementary extension over its constants (`exists_lift`) and, as the top of
  a sub-tower, inside every level (`exists_sub`). Transcendence of the generators transfers
  between any two realizations (`Tr_transfer`: completeness of the solver in one, soundness in
  the other). The solvers, each sound and complete for constant coefficients in every
  realization: constant relations `lrel` (`LCols_spec`; at the base, relations among curve
  values are relations among bivariate numerators by irreducibility of the curve), parametric
  exact integration `lex` (`lex_spec`, ported from towers over `ℚ(x)`: Hermite reduction, sums of
  proper fractions are not derivatives, the parametric polynomial problem), the
  limited-integration chain `lchain`, and elementary integration `elT` by induction on the height
  (`elT_step`): the constant term of level `m + 1` is decided at level `m` inside the field
  `F m`. Only single-integrand tests reach the curve: the free constant of the chain multiplies
  `uₘ′/uₘ`, which always has an elementary integral. Examples by `#eval` on `y² = x³ + 1`:
  `∫ 1/log x` (height 1) and `∫ 1/log log x` (height 2) are not elementary;
  `∫ 1/(x log x log log x)` (height 2) is. The transcendence of the generators is certified by
  computation: `ltCert` (no `ηₘ` has an antiderivative in `F m`, by `lex`) proves it
  (`LTower.Tr_of_cert`), and `elT_decides_cert` needs no transcendence hypothesis
  (`ltCert` holds for `log x, log log x` over `y² = x³ + 1`, by `#eval`).

* **Mixed towers of logarithms and exponentials over a curve, any height** (`Mixed/MT*.lean`,
  `Curves.MT.elM_decides`). The tower data is `ks : (m : ℕ) → KindC m` (`.prim ηₘ` or `.exp aₘ`,
  codes of level `m`) and `lv` (`vₘ` with `ηₘ = vₘ′/vₘ`), realized in any differential field
  (`MTower`, height `n`). The machinery of mixed towers over `ℚ(x)` (`Computable/NestX*.lean`) is
  ported to the curve (mostly mechanically: codes `LC m`, operations `MO`): constant relations
  `mrel`, the parametric Risch equation `prdeC` for `f = h′ + ∑ cⱼ wⱼ′/wⱼ` (exponential level:
  special denominator bound through the logarithmic-derivative bound `pldC`, degree bound,
  coefficient loop; logarithmic level: degree bound through limited integration one level down)
  and parametric limited integration `paramLimC`. New at the base: `curveRdeL`, the Risch
  equation on the curve with potential `h′ + ∑ cⱼ uⱼ′/uⱼ` (`cⱼ ∈ ℚ`: the local bound at a branch
  loses at most `|residue|`, so the `x`-denominator of the ansatz is enlarged by
  `∏ (Qⱼ Q′ⱼ)^⌈|cⱼ|⌉`, `Qⱼ, Q′ⱼ` the `x`-denominators of `uⱼ` and `uⱼ⁻¹`; sound and complete over
  any constant field), and the structure theorem on the curve (`logsum_const_gen`: `Z′ = ∑ c u′/u`
  with `Z` in the function field forces `Z` constant — a function without poles is algebraic over
  the constants, `algebraic_of_noPoles`). The computable certificate `certC` proves, in every
  realization, the structure-theorem hypotheses (transcendence, no new constants, `ηₘ = vₘ′/vₘ`).
  `mspecs`: `prdeC` and `paramLimC` are sound and complete at every certified level
  (`MTSpecs.lean`). Elementary integration `elM` (`MTElem.lean`) then goes by induction on the
  height: a logarithmic level as for log towers (chain `mchain` on `paramLimC`); an exponential
  level by the generic one-exponential theorem `expGen_decides` with the lift property
  `MTower.expLift` (in every elementary extension, the realization over its constants; a
  solution there of a Risch equation with code data descends by completeness of `prdeC` there and
  soundness in `L`). Examples by `#eval` on `y² = x³ + 1`, `t₀ = eˣ`, `t₁ = log(eˣ + 1)`: the
  certificate holds; `∫ eˣ √(x³+1)` is not elementary (11 s), `∫ (eˣ √(x³+1))′` is; at height 2,
  `∫ log(eˣ + 1) · eˣ/(eˣ + 1)` is elementary and `∫ log(eˣ + 1)` is not (5 min for both).

**Scope.** Every sub-problem of the recursion is a single-integrand question at the base or a
linear-algebra question (relations, Risch equations, limited integration) that is solved exactly.
For an exponential level the constant term is a single integrand; for a logarithm `tₘ` the free
constant of the chain multiplies `ηₘ = vₘ′/vₘ`, which always has an elementary integral. So the
parametric elementary problem "which constant vectors `c` make `∑ cⱼ wⱼ` elementary", which on a
curve of genus ≥ 1 would need ℚ-linear relations among divisor classes in the Jacobian modulo
torsion (Mordell–Weil ⊗ ℚ, Néron–Tate heights), never arises for these towers. It is not decided
here (it is not needed by the algorithm).

**Algebraic functions of one logarithm or exponential** (`Mixed/MTRescale.lean`,
`elM_decides_rescaled`): with `u` a new base variable (`∫ f dx = ∫ (f/u′) du`, invariance of
elementary integrability under rescaling the derivation), an algebraic function of `u` becomes
part of the base curve and `x` becomes `exp u` or `log u`. Example by `#eval`: `∫ √(log x) dx`
(curve `w² = u`, `x = exp u`, integrand `w · x`) is not elementary; `∫ (x √(log x))′ dx` is
(16 s for both).

**Kummer radicals over a logarithmic level — the first genuinely mixed case**
(`Mixed/KP*.lean`, `Curves.MT.MTower.kp_decides`). Over a certified mixed tower whose top level
`t` is logarithmic, with `θⁿ = a(t)`, `a ∈ Fₘ[t]` squarefree of degree prime to `n` (both checked on
the codes), `∫ B(t) θʲ` (`B ∈ Fₘ[t]`, `0 < j < n`) is elementary iff the Risch equation
`y′ + (j/n)(a′/a) y = B` has a solution at the top level (`kpDecide`, through `prdeC` with the
logarithmic potential `(j/n, a)`), over any constants. This is a curve `yⁿ = p(x)` over a
*differential* base (`x′ = η ∈ Fₘ`): the superelliptic embeddings are reused, with the Laurent
derivation `δ + s d/dX` (`KPLaurent`: coefficient derivation; `KPEmbed`: the embeddings are
differential; `s = η − α′` at an ordinary point, `(η − e′)/n · X^{1−n}` at a branch point, non-zero
because `η` has no antiderivative, not even an algebraic one, `not_deriv_of_integral`). The residue
of a Liouville form vanishes where the integrand has no pole (`residue_eq_zero`), so the
logarithms have no zeros or poles and lie in the base (`logs_in_base`), and the `yʲ`-coordinate of
`v` is an antiderivative (`kp_liouville`). Examples by `#eval` (3 s): `∫ √(x + log x)` and
`∫ √(log x)` are not elementary; `∫ √(log x)/x` and `∫ (3/2)(1 + 1/x) √(x + log x)` are.
**Denominators `a(t)ᵏ`** (`kp_decides_pow`, `kpDecideK`): at the branch points the integrand may
then have poles, and the residue argument runs on the part with exponents divisible by `n`
(`KPClass`: the substitution `X ↦ ζX` commutes with the local derivation; `KPBranchClass`: the
expansion of `y` at a branch point is `X·U(Xⁿ)`, by uniqueness of `n`-th roots, so `b yʲ` has no
such part). Examples (50 s): `∫ dx/√(x + log x)` is not elementary; `∫ (1 + 1/x)/(2√(x + log x))`
and `∫ dx/(x √(log x))` are. **General integrands in `θ`** (`Mixed/KLProj.lean`,
`KLDecide.lean`, `kl_iff`, `kl_decides`): `∫ (g₀ + ∑_{0<j<n} Bⱼ(t)/a(t)^{kⱼ} θʲ)` (`g₀` any element
of the tower field) is elementary iff `∫ g₀` is (decided by `elM`, through the invariance under the
algebraic extension `Fₘ₊₁(θ)`) and every `kpDecideK` answers `true`. The `⇒` direction is a Galois
projection: after adjoining a primitive `n`-th root of unity (a finite, hence elementary, step),
the automorphisms `θ ↦ ζᵏθ` commute with the derivation, and averaging a Liouville form against
`ζ^{−jk}` gives a Liouville form for the `θʲ`-component (`proj_liouville`, `kl_components`).
Not treated yet: other denominators (poles at the ordinary places,
where logarithmic parts appear), an exponential base (the places over `t = 0` split:
`∫ √(1 + eˣ)` has a logarithmic part), and general algebraic `θ` over a transcendental level.
Towers with dependent data (`exp(x/2)` over `exp x`) fail `certC` and must be rewritten.

**Square roots over an exponential level, with logarithmic parts** (`Mixed/KW*.lean`,
`Mixed/KE*.lean`, `Curves.MT.MTower.keDecide_correct`). The top level `t` is an exponential
(`t′ = a′t`), `θ² = A(t)` with `A` squarefree of odd degree and `A(0) ≠ 0`, and the integrand is
`B(t) θ / (tᵏ A(t)ˡ)` (poles at the branch points are handled by the class argument of `KPClass`,
ported to `x′ = ω(x)` in `KWClass`). Here the logarithmic part can be non-trivial (`∫ √(1 + eˣ) = 2√(1 + eˣ) +
log((√(1 + eˣ) − 1)/(√(1 + eˣ) + 1))`). The local theory of `KP` is redone for `x′ = ω(x)` (`KWEmbed`,
`KWMain`, `KWExact`): the logarithms have no zeros or poles over `t ≠ 0` (no algebraic
`α′ = ηα`, `not_exp_of_integral`), so their divisors lie on `P± = (0, ±√A(0))` and `∞`
(`KELiouville`). If `A(0)` is not a constant times a square in `Fₘ`, `P₊ − ∞` is not torsion
(`nontors_of_nonsquare`) and there is no logarithmic part. Otherwise, after normalizing `θ̂ = θ z/√κ`
(so `P± = (0, ±1)` are rational over the code field), the logarithmic part is `c W′/W` for the
function `W` with divisor `N(P₊ − ∞)` when that class is torsion (`ke_liouville_tors`), and there is
none when it is not (`ke_liouville_nontors`). **Torsion is decided over the function field of the
codes** by the two-primes oracle of the superelliptic theory, which needs no new geometry: the code
fields are made computable Lean fields (`Computable/RatFuncC.lean`: `K(t)` with gcd-normalized
fractions; `Computable/NFK.lean`: `K[y]/(f)`; `Mixed/KECodes.lean`: `LC m → Kₘ` and back, with an
injective evaluation into any realization), and their reductions modulo `p` (`Mixed/KEReduce.lean`,
`Algebraic/SupRedRF.lean`, `SupRedNFK.lean`) are induced by embeddings into `ℚ_p` that send the
transcendentals to transcendental `p`-adic integers with prescribed residues (`ℤ_p` is uncountable,
`Algebraic/PadicTransc.lean`) and `y` to a Hensel root. The witness `W` then gives the extra column
`B_W` of a parametric Risch equation. `keDecide_correct`: **whenever `keDecide` answers, the answer is
correct** (standard axioms). It always answers when `A(0)` is not a constant times a square;
otherwise it answers when the torsion oracle does (its completeness over function fields, i.e.
that good primes and certificates always exist, is not yet proved). Examples (`KEExamples.lean`,
`#guard`, 4 s): `∫ √(1 + eˣ)`, `∫ eˣ√(1 + eˣ)`, `∫ √(1 + eˣ)/eˣ` and `∫ √(1 + e³ˣ)` (3-torsion on
`θ² = 1 + t³`), `∫ 1/√(1 + eˣ)` and `∫ eˣ/√(1 + eˣ)` are elementary; `∫ √(x + eˣ)`,
`∫ 1/√(x + eˣ)`, `∫ x√(1 + eˣ)` and `∫ √(1 + eˣ + e³ˣ)` (no torsion) are not. **General integrands** `g₀ + B(t) θ / tᵏ` (`g₀` any element of the tower field;
`Mixed/KEFull.lean`, `ke_full_decides`, also with `B(t)/(tᵏ A(t)ˡ)`): the `θ`-component is split off by the Galois projection,
ported to `x′ = ω(x)` (`KWProj`, `kl_componentsW`, valid for a top level of either kind), `g₀` is
decided by `elM` and the rest by `keDecide`.

**Square roots over a logarithmic level with poles at ordinary places** (`Mixed/KQ*.lean`,
`Curves.MT.MTower.kqDecide_correct`). The top level `t` is a logarithm (`t′ = η`), `θ² = A(t)`
(`A` squarefree of odd degree) and the integrand is `B(t) θ / (D(t) A(t)ˡ)` with
`D = ∏_q (t − c_q)`, the `c_q ∈ Fₘ` given as codes (distinct, `A(c_q) ≠ 0`, `B(c_q) ≠ 0`, checked).
The poles of the integrand at the ordinary points `(c_q, ±√A(c_q))` force logarithmic parts. New
local theory: **the residue formula at a simple pole** for the derivation `δ + s d/dX`
(`KQLocal`: `(∑ κᵢ ord Uᵢ) s₀ = F₋₁`; a pole of `V` would propagate below `−1`) and the expansion of
`b y` at a pole of `b` (`KQExpand`). `KQLiouville`: the residues `ρ_q = r_q √A(c_q)/(η − c_q′)` must be
constants (`kq_resid_const`; the algorithm tests that `Q_q = ρ_q²` has derivative `0`, else **not
elementary**), and when they all lie in one class `ℚ √s`, each logarithm has divisor `λ_j Δ`,
`Δ = ∑ m_q ((c_q, β_q) − (c_q, −β_q))` (`kq_core`), so: if `Γ = ∑ m_q (c_q, β_q)` is not torsion there is
no Liouville form (`kq_liouville_nontors`), and if `W = W₀ + W₁y` has divisor `N Γ − (N deg Γ)∞`,
then `b y = (a y)′ + e B_W y` (`kq_liouville_tors`). Over the codes the points are rational after
the twist `ỹ = √s θ` (`ỹ² = s A`), so torsion is decided by the function-field oracle of the
exponential case, for several points (`KQBridge`: `not_isPrincipalS_gen`, `ordAt_witW_gen`).
`kqDecide_correct` (standard axioms): **whenever `kqDecide` answers, the answer is correct**.
**Residues in several classes** (`Mixed/KQM*.lean`, `Curves.MT.MTower.kqmDecide_correct`; library
only: no front end and no route of `rtb` calls `kqmDecide`, `frontSqrtPE` calls `kqDecide`, which
answers `none` on several classes): the squared residues `κ_q ∈ ℚ` are written `c_q² ∏_{i ∈ T_q} gᵢ` over greedily
chosen generators `gᵢ` that are multiplicatively independent modulo squares (`KQMCodes`: `gensOf`,
decided exactly by `inGB`, with `qsqrt_sq` the completeness of the rational square root). New
algebra (`Algebraic/SqrtIndep.lean`, not in Mathlib): **in any field of characteristic `0`, the
`2ᵏ` products of square roots of multiplicatively independent rationals are `ℚ`-linearly independent**
(`prods_indep`, via `mem_closure_insert`: elements of `F(y)`, `y² ∈ F`, are `u + v y`). So the class
values `∏_{i ∈ T} √gᵢ` are independent (`prodRoots_indep`), a separating `ℚ`-linear functional exists
(`exists_sep_functional`), and the Liouville form splits by class (`KQMulti`: `kqm_core`,
`kqm_liouville_nontors`, `kqm_liouville_tors`, with `kqm_log_gen` for logarithms with
proportional divisors). Each class is tested on its own twist `ỹ² = s_T A` over the code field and
read back on `y² = A` (`KQTwist`: `vanishAtN_scale`, `principalMulN_scale`; `KQMBridge`:
`class_not_principal`, `class_witness`); the answer is the parametric Risch equation with one
column per class. `kqmDecide` answers whenever the per-class torsion oracles do. Examples
(`KQMExamples.lean`, `#guard`, 5 s): `∫ √(log x)/(x(log x − 1)(log x − 2))` (classes `ℚ` and
`ℚ√2`) is elementary; `∫ √(log³x + 1)/(x log x (log x − 1))` is not (the `√2`-class point is not
torsion). Examples
(`KQExamples.lean`, `#guard`): `∫ (1 − 2 log x)/(√(log x)(log x − x²))` (=
`log((√(log x) − x)/(√(log x) + x))`, a pole at `log x = x²`) and `∫ √(log³x + 1)/(x log x)` (3-torsion
on `θ² = t³ + 1`) are elementary; `∫ √(log x)/(log x − 1)` (residue `x`),
`∫ (1 − 2x²)/x² · √(log x)/(log x − x²)` and `∫ √(log³x + log x + 1)/(x log x)` (no torsion) are not.
**Code reduction** (`Computable/GReduce.lean`, `Mixed/MTRed.lean`): the log-level Risch solver
`prdePrimC` now reduces (by a checked gcd division, `redFrac`, value preserved: `ev_redL`) the
columns it passes one level down; without it the unreduced fractions (`x¹⁶/x¹⁷`) made the
genus-1 examples run for more than 10 minutes, with it the coefficient loop takes under a second
(`RdeSpecK.map_input` transports the specification). Moreover the operations on the base codes
`ℚ(x)` now reduce every fraction by its gcd (`xOpsR`, `COps.normalizeBy` with `redFrac`, the model
`xModel` unchanged in value), which speeds up every algorithm on curves.
**Ordinary poles over an exponential level** (`Mixed/KX*.lean`,
`Curves.MT.MTower.kxDecide_correct`, standard axioms): `∫ B(t) θ/(tᵏ ∏ (t − c_q) A(t)ˡ)` with
`t = e^g`, `θ² = A(t)`, poles at `c_q ≠ 0` whose residues lie in any number of classes `ℚ√s`. At
`t = 0` the residues say nothing (`α′ = η α` has the solution `α = 0`), so the logarithms may carry
a multiple of `δ₀ = P₊ − P₋` (`P± = (0, ±√A(0))`). The abstract theory (`KXPrep`, `KXMulti`,
`KXExp`, `KXExp2`) normalizes each logarithm to `w² x^{−(r+s)}`, whose divisor is
`∑ 2λ_k Δ_k + (r − s) δ₀` (`kxe_norm`), and splits into three cases: `√A(0) ∉ Fₘ` forces `r = s`
(`KXSym.ordAt_pm`: the two branches over `x = 0` are conjugate, `kxe_mu0_sym`); `P₊ − ∞` torsion
with witness `W₀` kills `δ₀` (`kxe_kill_W0`) and adds one column (`kxe_tors_W0`); `P₊ − ∞` not
torsion forces `r = s` when every class is torsion (`kxe_mu0_nt`). Then a non-torsion class with a
non-zero residue leaves no Liouville form (`kxe_nontors`), and with all classes torsion
`b y = (a y)′ + ∑ e_i B_i y` (`kxe_tors_mu0`, `kxe_tors_W0`). The algorithm `kxDecide` (`KXCodes`)
tests constancy of the squared residues `B(c)²A(c)/((η c − c′) R)²`, the classes, the torsion of
each class and of `P₊ − ∞` (on the twist `(z/√κ)² A`, `κ = z² A(0)`), and solves the parametric
Risch equation. It answers `none` only when a torsion oracle gives no answer within its bounds or
when some class and `P₊ − ∞` are both non-torsion (then a relation between them in the
Mordell–Weil group decides: independence certificates `kxDecideMW…` and the relation search
`kxDecideD`, see the Mordell–Weil section). Examples (`KXExamples.lean`, `#guard`,
under 15 s): `∫ √(1 + eˣ)/(eˣ − 1)`, `∫ √(1 + eˣ)/((eˣ − 1)(eˣ − 3))` (two classes), `∫ √(2 + eˣ)/(eˣ − 1)`,
`∫ (eˣ(x − 2) − x)/((eˣ + x − x²)√(x + eˣ))` (`A(0) = x`, not a square) are elementary;
`∫ √(x + eˣ)/(eˣ − 1)`, `∫ √(1 + e³ˣ)/(eˣ − 1)` (non-torsion class) and `∫ √(1 + e³ˣ)/(eˣ − 2)` are
not. Performance note: on `θ² = 1 + t + t³` the per-class torsion oracle with primes `5, …, 37`
did not finish in 150 s (with `17, 19, 23` it answers at once); the oracle is shared infrastructure.
Not treated: poles over irreducible factors of `D` of degree `> 1`, ordinary poles for `n > 2`
(the radicals of higher order below have no poles away from `t = 0` and the zeros of `A`), and
the Mordell–Weil relation case above.


**Radicals of any order over an exponential level** (`Mixed/KR*.lean`, `Algebraic/Ramanujan.lean`,
`Algebraic/KRDft.lean`, `Curves.MT.MTower.krDecide_correct`, standard axioms):
`∫ B(t) θʲ/(tᵏ A(t)ˡ)` with `t = e^g`, `θⁿ = A(t)` (`A` squarefree, `gcd(n, deg A) = 1`, `A(0) ≠ 0`,
`0 < j < n`, `gcd(j, n) = 1`). The logarithms of a Liouville form have zeros and poles only over
`x = 0` and `∞` (`kr_prep`); the automorphism `σ : y ↦ ζy` and the projection
`four j = ∑_k ζ^{k(n−j)} σ_k` (`KRFourier`) isolate the `yʲ`-part. At the points
`P_k = (0, ζᵏβ₀)` (`β₀ⁿ = A(0)`): if `β₀ ∉ Fₘ` a Galois automorphism shifts the `P_k` and the
projection of every logarithm vanishes (`galois_shift`, `four_dl_shift`); otherwise the divisor
`Ψ = ∑_k c_n(k) P_k` (Ramanujan sums, `ramC_eq`, `sum_ramC_mul_pow`) governs it: not torsion ⇒
the projections vanish (`four_dl_nontors`, a DFT argument `corr_core`); `N Ψ` principal with
witness `W₀` ⇒ every projection is a constant multiple of that of `W₀` (`four_dl_tors`), one
column. The algorithm `krDecide` (`KRCodes`) finds `z` with `zⁿ A(0) = κ ∈ ℚ` (a kernel of the Risch
solver), asks the torsion oracle about `Γ = ∑ (c_n(k) + M₀)(0, ζᵏ)` on the twist `(zⁿ/κ) A` over the
cyclotomic extension `Kₘ(ζ)` of the code field (`NFz`, `Φₙ` computed as `cycloQ`, `cycloQ_spec`),
builds the witness there, takes its norm `∏_{u ∈ (ℤ/n)ˣ} τ_u W` (checked to descend to `Kₘ`;
`kr_norm_witness`: divisor `φ(n) N Γ`), and computes the column `zʲ Dⱼ/g` by an extended gcd
modulo `Yⁿ − Â` over `K_{m+1}` (`krCol_spec`, `twist_dlog`). The column is elementary through the
identity `∑_k ζ^{(n−j)k} W(ζᵏỹ)′/W(ζᵏỹ) = n Dⱼ ỹʲ/g` (`twist_sum`, `kr_col_hei`, over an extension
with `ζ` and `ⁿ√κ`, `root_zeta_ext`). The oracle over `Kₘ(ζ)` needs `Φₙ` irreducible over `Kₘ`,
proved for the base `ℚ(x)` and any tower above it (`cycK_irr_linear`, Gauss's lemma and `t ↦ 0`).
It answers `none` only when the torsion oracle gives no answer within its bounds or a runtime
check on the witness fails. Examples (`KRExamples.lean`, `#guard`): `∫ ∛(1 + eˣ)` is elementary
(torsion path, about 2.5 min), `∫ x ∛(1 + eˣ)` is not (torsion path, the parametric equation
fails), `∫ ∛(x + eˣ)` is not (`A(0) = x` has no cube root in `ℚ(x)`); by
`#eval` (10 min, not in the build) `∫ ∛(1 + e²ˣ)` is elementary (the points over `t = 0` are the
2-torsion points of `t² = u³ − 1`).

**Radicals of any order with ordinary poles over an exponential level** (`Mixed/KY*.lean`,
`Curves.MT.MTower.kyDecide_correct`, standard axioms): `∫ B(t) θʲ/(tᵏ ∏_q (t − c_q) A(t)ˡ)` with
`t = e^g`, `θⁿ = A(t)` as above, and simple poles at distinct `c_q ∈ Fₘ`, `c_q ≠ 0`, `A(c_q) ≠ 0`.
The residue at `P_{q,k} = (c_q, ζᵏβ_q)` is `ρ_q (ζᵏβ_q)ʲ` with
`ρ_q = B(c_q)/((g′c_q − c_q′) R_q(c_q))` (`ky_prep0`, `ky_resid_const`). It must be constant, so
`κ_q = ρ_qⁿ A(c_q)ʲ ∈ ℚ` (`kyConst`); otherwise the integral is not elementary
(`ky_forward_const`). The caller supplies a number field `N = ℚ[X]/(M)` with a primitive `n`-th
root of unity `ζ` and elements `γ_q` with `γ_qⁿ = κ_q`, all checked at runtime (`kyFieldOK`;
irreducibility of `M` over the code fields is a `Fact`, proved for the base `ℚ(x)` by
`liftQ_irr_linear`). Then `β_q = (γ_q/ρ_q)^a A(c_q)^b` with `aj + bn = 1` (`kummer_root`), and the
residues are ℚ-combinations of a power basis of `N`. By duality (`exists_comb`), the orders of the
logarithms at the poles are rational combinations of the components `D_f` (the coordinates of
`ζ^{kj}γ_q`, `ky_orders`). Each component goes to the torsion oracle over `Kₘ ⊗ N` (`NFM`,
`redAtNFM`).

* **All components torsion.** The witnesses give columns. Their coordinates are computed by an
  extended gcd over `K_{m+1} ⊗ N` (`kyColM`, `kyColM_spec`).
* **The fibre over `t = 0`.** It is handled as in `krDecide`, but over `Kₘ ⊗ N` and without a norm
  (`ky_zfacts`, `ky_hnt`, `ky_psi_wit`).
* **The parametric Risch equation** with all the columns then decides (`ky_forward_pos`,
  `ky_backward`).

The columns are elementary. Each embedding of `N` (a root of `M` in a splitting extension,
`split_ext`) turns a column into `(sʲ/n) ∑_k ζ^{(n−j)k} W(ζᵏỹ)′/W(ζᵏỹ)` (`ky_root_hei`). The
coordinates are recovered by inverting the Vandermonde matrix of the roots over the constant
subfield (`vandermonde_const`, `ky_col_hei`).

A component that is not torsion makes the integral non-elementary (`ky_nontors`,
`ky_forward_neg`) whenever the orders over `t = 0` can be killed. That happens in two cases:

* `A(0)` has no `ℓ`-th root in `Fₘ` for any prime `ℓ ∣ n` (full Galois orbit, `galois_full`,
  `kill_full`);
* every point `(0, ζᵏβ₀)` of the twist is torsion (`kyZeroTors`, `kill_tors`).

Otherwise `kyDecide` answers `none`. That remaining case is a non-torsion component together with
a non-torsion fibre over `t = 0`, a Mordell–Weil relation question.

Examples (`KYExamples.lean`, with `N = ℚ(ζ₃)`):

* `#guard`, about 4 s: `∫ ∛(1 + eˣ)/(eˣ − x)` is not elementary (the residue is not constant).
* `#eval`, about 15 min each, not in the build:
  * `∫ 7∛(1 + eˣ)/(eˣ − 7)` is elementary;
  * `∫ (7 + x(eˣ − 7)) ∛(1 + eˣ)/(eˣ − 7)` is not.

**Pole factors that split over a number field** (`Mixed/KZ*.lean`,
`Curves.MT.MTower.kzDecide_correct`, standard axioms). This is the same setting as `kyDecide`,
but with a denominator `D(t) ∈ Fₘ[t]` whose roots `c_q` lie in `Kₘ ⊗ N` rather than in `Fₘ`. An
example is `D = e²ˣ + 1`, with poles `±i`. The poles are given by their coordinates, and
`D = ∏ (t − c_q)` is checked over `Kₘ ⊗ N` (`kzOK`, `nfmProd`).

The following are computed in `Kₘ ⊗ N`:

* the residues `ρ_q = B(c_q)/((η c_q − c_q′) R_q)`;
* their constancy, with the derivation acting on the coordinates (`nfmD`, `psi_nfmD`);
* `κ_q ∈ N`, whose coordinates must be rational (`kzK`, `kzConst_spec`);
* the points (`kzBeta`).

The rest is `kyDecide`'s: the components, the torsion oracle over `Kₘ ⊗ N`, the fibre over
`t = 0` and the columns.

The proofs reuse the abstract theory unchanged, because after the lift (`ky_lift`) a root of `M`
is a constant, so it lies in every level. The poles `ψ c_q` then belong to `Fₘ` (`kz_data`,
`kz_points`, `kz_forward_pos/neg/const`, `kzDecide_correct`). Irreducible factors whose roots
generate a non-constant extension (such as `t² − x`) are not covered.

Examples (`KZExamples.lean`, `#guard`), over `t = e²ˣ` with `N = ℚ(i)` and poles `±i`:

* `∫ √(e²ˣ + 3/4)/(e²ˣ + 1)` is elementary (about 80 s).
* `∫ x √(e²ˣ + 3/4)/(e²ˣ + 1)` is not: the residues are not constant.
* `∫ (1 + x(e⁴ˣ + 1)) √(e²ˣ + 3/4)/(e²ˣ + 1)` is not: the residues are the same, but the parametric
  equation has no solution (about 80 s).

The common denominator of a component's coordinates (`kyDen`) is a least common multiple, not a
product. With a product, the divisor multiplicities blow up: here one oracle call went from over
300 s to 5 s after the change.

**Changing the base curve** (`Mixed/KB*.lean`, `Curves.MT.MTower.kzDecide_bc_correct`, standard
axioms). This handles pole factors whose roots generate a non-constant extension of the base field
`F₀` of the tower, such as `t² − x` over `ℚ(x)`. The base is changed once and the whole tower is
translated, so the pole factor may sit at any level `m`. For example, `t₁² − x` with `t₁ = log x`
above `t₀ = eˣ` is covered. The base curve is changed to a curve `Fc'(x, w) = 0`
over which the factor splits (here `w² = x`, poles `±w`).

The user gives:

* the new curve `Fc'`;
* the old `y` as a code `Yc` on it;
* the minimal polynomial `Q` of `w` over the old base field.

Two identities are checked in `K₀[W]/(Q)`: `Fc'(x, W) = 0` and `Yc(x, W) = y` (`bcOK`). Codes of every
level are translated (`tauC`, `tauK`, `tau_evL`). For any root `w'` of `Q`, the field `L' = L(w')`
carries a realization of the translated tower over the new base curve, with the same values
(`base_change`).

The irreducibility of `Fc'` over the constants of `L'`, which may be larger than those of `L`, is
required as geometric irreducibility (`GeomIrr`: irreducible over `K[x]` for every field `K ⊇ ℚ`).
It has two certificates:

* Eisenstein's criterion at some `x = c` (`eisC`, `eis_irr`);
* Eisenstein at a squarefree `p(x)`, with Bezout certificates `a p + b p′ = 1` and `c p + e r = 1`,
  where `r = a₀/p` (`eisPC`, `eisP_irr`). The argument works at a prime factor of `p` over `K`.
  This covers, for example, `w² = x² + 1`.

The minimality of the root then follows (`curve_irr`). Eisenstein's criterion also gives the `Fact`s
over the code fields (`fKc_irr_eis`, `qK_irr_linear`).

Elementary integrability is invariant under the algebraic extension `L ⊆ L'`, so `kzDecide` over
the new tower decides the original integral. Pole factors whose roots are algebraic over a transcendental level
and not over `F₀` are not covered, for example `√(x + eˣ)` as a root of `t₁² − x − t₀`.

Examples (`KBExamples.lean`), over `t = eˣ` with base `ℚ(x)`, `A = (t + 1)(t² − x) + 1` and poles
at the roots `±√x` of `e²ˣ − x`. The new base is `w² = x`, and every `Fact` is proved from
Eisenstein's criterion.

* `#guard`: the base-change checks hold.
* `#guard`: `∫ √A(eˣ)/(e²ˣ − x)` is not elementary, because its residue is not constant.
* `#eval` (about 10 min, not in the build): `∫ (2x − 1)√A(eˣ)/(e²ˣ − x)` is not elementary. Its
  residues are constant, but the residue component is not torsion and `A(0) = 1 − x` has no
  square root.

**Any constant field** (`Elementary/AlgDescent.lean`, `AlgDeriv.lean`, `AlgBase.lean`). The
decision on the curve (`decideTotal_decides`) needs algebraically closed constants. That
restriction is removed by a general theorem: **elementary integrability is invariant under
algebraic extensions of the base**, finite or not (`hasElementaryIntegral_isAlgebraic_iff`,
`HasElementaryIntegralIn.of_isAlgebraic`). Descent is a finite-support argument (an elementary
tower over `K` only uses finitely many elements of `K`, which are algebraic over `F` and can be
adjoined first). Ascent puts `K` and an elementary extension `E` in the algebraic closure of
`E`, whose derivation is built here (`algDifferential`: the formula `z′ = −p^D(z)/p′(z)` is a
derivation because it agrees with Mathlib's derivation on every finite subextension). With
`isAlgClosed_constants` (the constants of an algebraically closed differential field are
algebraically closed), `elM_decides_any` lifts any realization to the algebraic closure, decides
there, and transfers the answer back.

## Decided algebraic classes: details

The following classes were open earlier and are now decided; the notes record how.

* **Superelliptic curves `yⁿ = p(x)`** (`gcd(n, deg p) = 1`): the residue-free class
  `∫ B(x) p(x)^{a/n} dx` (`n ∤ a`) is decided (`super_decides_pow`), and the geometric theory (local
  expansions at all places, degree theorem, integral closure, Abel's direction, residue-free ⇒
  exact) is in place, over any perfect constant field in which `n` is invertible (so also over
  `𝔽̄_p`). Proved for the torsion theory of superelliptic Jacobians (standard axioms): a computable
  principality test `supPrincipalC` (sound and complete); the kernel of reduction has no
  prime-to-`p` torsion (`Sup.kernel_no_torsion_N`, any DVR, under a non-speciality hypothesis on
  the base points); **`Sup.torsion_descends_N`** (Henselian DVR: a class of order prime to `p`
  that is trivial modulo `ϖ` is trivial), via the exact divisor of the reduced auxiliary function
  (`structure_k`, `norm_structure`), Hensel lifting of the residual zeros and a disc-uniqueness
  argument (`residual_zeros_N`, `disc_unique_N`), and the `ℓ`-th power step. Also proved: the
  two-prime criterion `torsion_iff_two_primes_N`, finiteness of `Pic⁰` over finite fields
  (`exists_principalMulN`), checked good-prime certificates (`supBaseCheck_spec`) and a torsion
  decision for points over `ℚ` (`torsionDecideN_iff`). **The logarithmic part is decided**
  (`Algebraic/SupLog*.lean`, standard axioms): `Sup.superLogDecide f n ζ tors B B₁ a b G`
  handles `∫ (B(x,y) + B₁(x,y)/p(x) + ∑ᵢ Gᵢ(x,y)/(x − aᵢ)) dx` (data in a field with a computable
  `ℚ`-basis containing a primitive `n`-th root `ζ`, `B₁` without `y⁰` term, `p(aᵢ) ≠ 0`).
  It splits the residues `Gᵢ(aᵢ, ζᵏbᵢ)` along the basis, asks a torsion oracle about each
  component, builds the logarithms from `supPrincipalC` witnesses, and decides the remainder with
  a linear exactness test (`exactTest`). `Sup.superLogDecide_spec`: given any oracle satisfying
  `TorsSpecN`, every answer is correct (`some true` ⟺ elementary). The key theorems are
  `log_exact` (a residue-free remainder of a Liouville form is `(elemW V)′` with bounded
  support), `abel_component`, `exact_complete` and `superLog_sound`. With the search oracle
  `torsSearch` (positive answers only, `torsSearch_spec`), examples are run by the kernel
  (`Algebraic/SupLogExample.lean`): on `y² = x³ + 1`, `∫ √(x³+1)/x dx` is elementary (log part of
  order 3), `∫ (√(x³+1)/x − (3/2) x/√(x³+1)) dx` and `∫ dx/√(x³+1)` are not. **A torsion oracle
  with non-torsion proofs** (`Algebraic/SupRed*.lean`): `torsOracle redAt ps bound f n` works over any
  field with computable reductions (`RedFns`: `ℚ` via `ratFns`, number fields `ℚ[θ]/(M)` via
  `nfRedAt`, with the embedding into `ℚ_p` from Hensel's lemma). It searches the candidate primes for
  roots of unity, base points and a non-speciality certificate (linear algebra mod `p`), checks them
  (`supCheckR`, `supCheckR_spec`), computes the orders `m_p, m_q` and tests principality at
  `gcd(m_p p^k, m_q q^k)` (`torsDecideR_spec`). `torsOracle_spec`: it satisfies `TorsSpecN`.
  Kernel-checked examples: `∫ (1/2 + y/10)/(x − 3) dx` on `y² = x³ − 2` is not elementary
  (`(3, 5)` has infinite order; `SupRedExample`); over `ℚ(ζ₃)`, `∫ ∛(x²+1)/x dx` is elementary and
  `∫ ∛(x²+1) dx` is not (`SupRedNFExample`). **General integrands** (`Algebraic/SupFront*.lean`,
  `HermiteSup*.lean`): `superFront f n ζ tors A D a b` takes `∫ ∑_{j<n} (Aⱼ/D) yʲ dx`. The rational
  part is always elementary. For each `j ≥ 1`, Hermite reduction for `L_{j/n}(U) = U′f + (j/n)Uf′`
  is solved by linear algebra (`hermiteS_solve_ne_none`: always solvable, through a general
  existence theorem `hermite_existsS`). Partial fractions are taken at the given roots `aᵢ` of the
  non-branch part of `D`, then `superLogDecide` runs. `superFront_spec`: every answer is correct;
  `superFront_ne_none`: it always answers on valid splitting data when the oracle answers.
  **Good primes** (`Algebraic/SupRedG*.lean`, `SupFrontEvent.lean`): with global base points
  `(xᵢ, yᵢ)` and a global non-speciality certificate over `K = NF M` (`globalCert`), all large
  primes at which `M` has a simple root (Schur's theorem) are good (`goodPrime_eventually`, via the
  reduction homomorphism `psiRed` on the `p`-integral subring). So the oracle eventually answers
  (`torsOracleG_eventually`), and `superFront_eventually` shows the front end answers for every
  large bound. **Rational input, end to end** (`Algebraic/SupDecideQ.lean`):
  `superDecideQ f n A D B fuel` (`f, Aⱼ, D ∈ ℚ[x]`) builds the number field itself: it splits
  `Xⁿ − 1` and the non-branch part of `D`, and adjoins `n`-th roots of `f` at those roots
  (`splitLoop`, `nthLoop`). It then runs `superDecideM M` over the field `ℚ[θ]/(M)`, which finds and
  checks the data and runs `superFront` with the search oracle.
  `superDecideQ_spec` and `superDecideM_spec` (the latter for any irreducible `M`): every answer
  is correct (constants algebraically closed). Kernel-checked (`SupDecideQExample`): on
  `y³ = x² + 1`, `∫ ∛(x²+1)/x dx` is elementary and `∫ ∛(x²+1) dx` is not, with `ℚ(ζ₃)` constructed
  automatically. The kernel evaluates this in stages (`superDecideQ_eq`): first the field `M` is
  computed and checked to be a literal, then `superDecideM` runs over that literal. Inside a single
  `match`, the unevaluated `M` would be recomputed and exhaust memory. Kronecker's search now
  discards candidates cheaply, by integrality (`intC`) and by divisibility of values at extra
  points (`valTest`), before the expensive trial division over `ℚ`. Both filters are proved
  harmless (`intC_of_toPoly_eq`, `valTest_of_toPoly_eq`), so `irredQ_sound` and `factorQ_spec` are
  unchanged. **`n ∣ deg f`** (`Algebraic/SupMobius.lean`, `SupDecideAll.lean`): infinity is then
  unramified (`n` places). `superFrontMob` moves a branch point `e` to infinity: with `t = 1/(x − e)`
  and `w = y t^{deg f / n}`, we get `wⁿ = P(t)` with `deg P = deg f − 1`, which is coprime to `n`.
  The derivation is rescaled by `−1/t²` (`hasElementaryIntegral_rescale_iff`), the integrand is
  rewritten over a common denominator (`mobData`), and `superFront` runs on the new curve
  (`superFrontMob_spec`). `superDecideMobQ` builds the field (it also contains the roots of `f` and
  an `n`-th root of its leading coefficient). `superDecideAll` dispatches on
  `gcd(n, deg f) = 1` versus `n ∣ deg f`; `superDecideAll_spec` shows every answer is correct. For
  prime `n` this covers every squarefree `f`. Kernel-checked (`SupDecideAllExample`): on the Fermat
  cubic `y³ = x³ + 1`, `∫ x²/y² dx` is elementary and `∫ ∛(x³+1) dx` is not. Completeness
  (all done; see `superDecideFull_complete` below):
  * the field loops always succeed: done (`Algebraic/SupFieldComplete.lean`).
    `nthLoop_spec` and `buildField_spec` show the loops succeed once `fuel > max(n, deg S)`.
    `superDecideM_ne_none` then shows that `superDecideM` answers over a field `ℚ[θ]/(M)` satisfying
    the exit conditions of the loops, if the search oracle of that field and bound `B` answers every
    valid query (`TorsAnswers`). The supporting lemmas
    are: a primitive root exists among `n` distinct roots of unity (`exists_primRoot_of_roots`),
    and the non-branch part over `K` splits as `lc·∏(X − aᵢ)` over the roots found
    (`nbPart_split`, proved through the algebraic closure). The lemmas `superDecideQ_ne_none_of`,
    `superDecideMobQ_ne_none_of`, `superDecideCover_ne_none_of` ask for that hypothesis with one
    bound `B` and *every* number field `M`, which no `B` satisfies (a field with no simple root of
    `M` modulo any prime below `B`); they have no instance and nothing rests on them. Completeness is
    `superDecideFull_complete` below, with no oracle hypothesis. For the other
    two cases (`Algebraic/SupMobComplete.lean`, `SupSupComplete.lean`):
    * `superFrontMob_ne_none` works over any field containing the non-branch roots of `D`, `n`-th
      roots of `f` there and an `n`-th root of `lc f`. It rests on the facts that `P` is squarefree
      with `P(0) = lc f` and `P(β) = βᵈ f(e + 1/β)`, and on locating every new non-branch point
      through the algebraic closure.
    * `buildFieldMob_spec` proves the field construction for this case succeeds.
    * `coverC_spec` shows the chosen `c` is not a root of `f`, and `squarefree_comp_shiftPow` shows
      `f(c + Xᵏ)` is then squarefree.
    * `superDecideSup_eventually`: for every squarefree `f ∈ ℚ[x]` of positive degree, every
      `n ≥ 1` and every `D ≠ 0`, `superDecideSup` answers for all large `fuel` if, for the given `B`,
      the search oracle of every number field answers every valid query — a hypothesis that no `B`
      satisfies, so the lemma has no instance (the fast `superDecideSup` has no completeness
      theorem; `superDecideFull` falls back on `superDecideCoverC`).
  * **The oracle hypothesis is discharged** (`SupNonSpecial`, `SupGlobalCert`, `SupCertSearch`,
    `SupOracleFB`, `SupCands`, `SupDecideC`, `SupDecideFull`). **Global non-special base points
    exist** (`exists_nonspecial`, `exists_lam`, `exists_cert_lists`). The certificate identity is
    equivalent to invertibility of the matrix `(xᵢˢ yᵢ⁻ʲ)` of the holomorphic monomials
    `xˢ dx/yʲ`, `n(s+1) < dj`; there are exactly `g` of them (`exists_hol`, pairing `j ↔ n − j`).
    The proof uses:
    * duality in the space of weighted monomials (`mem_span_of_iInf_ker_le_ker`);
    * discrete Fourier inversion on each fibre (`dft_const`, `dft_zero`);
    * the Lagrange identity `∑ p(xᵢ)/∏(xᵢ − x_l) = 0` (`Lagrange.coeff_eq_sum`);
    * an inductive choice of points: a non-zero combination cannot vanish on all `n` conjugates
      over a good `x` (`exists_good_point`).

    `solveLamF` (sound and complete linear algebra) and `certSearch` (all ordered choices among
    candidate points) find a certificate. `torsOracleFB` runs the search oracle and then the
    global-certificate oracle; it is sound (`torsOracleFB_spec`) and answers every valid query for
    large bounds (`torsOracleFB_eventually`). `buildFieldAll` adds `n`-th roots of `f` at
    `candQ` rational candidates. `superDecideMobMC`, `superDecideMobQC` and `superDecideCoverC` use
    this oracle; their completeness goes through `superFrontMob_data`, whose transformed data do
    not depend on the oracle, so the finitely many queries get a common bound.
  * **`superDecideFull`** (`n ≤ 1`: rational integrand, always elementary by
    `hasElementaryIntegral_rational_in`; otherwise fast `superDecideSup`, then complete
    `superDecideCoverC`):
    * `superDecideFull_spec`: every answer is correct;
    * **`superDecideFull_complete`: for every squarefree `f ∈ ℚ[x]` of positive degree, every `n`
      and every `D ≠ 0`, there is `B₀` such that it answers for every `B ≥ B₀` and every fuel.**

    So for superelliptic integrands with rational data the procedure is a sound and complete
    decision procedure, with no remaining hypothesis. (The complete fallback is exponential and
    builds large fields, so it is not practical for kernel evaluation; the kernel-checked
    examples are answered by the fast path.)
  * general algebraic curves beyond the superelliptic ones — see *General algebraic curves*
    below (sound decision with verified certificates; the non-torsion theory is proved, its
    certificate layer is still missing).

  **`1 < gcd(n, deg f) < n`, through a cover** (`Elementary/FiniteBase.lean`,
  `Algebraic/SupCover.lean`). Elementary integrability is invariant under finite extensions of the
  base: `hasElementaryIntegral_finite_iff` says `h ∈ E` has an elementary integral over a finite
  differential extension `E'` iff it has one over `E`. For `→`, the elementary extension `L` of `E`
  is enlarged to a splitting field over which `E'` embeds, compatibly with derivations
  (`algHom_deriv'`), and the tower is changed to base `E'` (`IsElementaryTower.baseChange`). With
  `k = n / gcd(n, deg f)` and `c ∈ ℚ`, the procedure adjoins `s` with `sᵏ = x − c`, taking a root of
  an irreducible factor of `Sᵏ − (x − c)` in `AdjoinRoot` with Mathlib's derivation. Over `Kc(s)`
  the curve is `yⁿ = f(c + sᵏ)`, whose degree is divisible by `n`. Rescaling the derivation by
  `k sᵏ⁻¹` makes `s′ = 1`, so `superDecideCover` runs `superDecideMobQ` on the substituted rational
  data (`superDecideMobQ_cover_spec`). `superDecideSup` dispatches all three cases;
  `superDecideSup_spec` shows every answer is correct for every squarefree `f` and every `n`.
  Kernel-checked (`SupCoverExample`): on `y⁴ = x² − 1`, where `gcd(4, 2) = 2`, the procedure uses
  the cover `s² = x`, on which the curve is `y⁴ = s⁴ − 1` of genus 3 over `ℚ(i)`. There,
  `∫ x y/(2x² − 2) dx` is elementary and `∫ ∜(x² − 1) dx` is not. With the default bound `B = 30`
  the torsion search found no certificate on that genus-3 cover; `B = 60` was used. An integrand
  with a genuinely logarithmic part (`∫ dx/√(x² − 1)`) exceeded a 16G kernel budget at `B = 60`.
  This is a practical limit of the kernel search, not of soundness.

  **Faster Kronecker search in the kernel.** Before any rational interpolation or division,
  candidate tuples of values pass an integer filter (`zFilter`). It computes `W·g` from the
  precomputed integer basis `basisZ`, and requires `W` to divide every coefficient and `g(b)` to
  divide `F(b)` at a few points. `zFilter_of` proves that every integral factor passes, so
  `irredQ_sound`, `noFactor_complete` and `factorQ_spec` hold unchanged.
* **Genus ≥ 1 (hyperelliptic) — now decided for every `∫ A dx/(D √q)` with `q ∈ ℚ[x]`
  squarefree of degree ≥ 3, odd or even** (`hypDecideOdd_decides`, `hypDecideEvenQ_decides`,
  below; like every `hypDecide…_spec`/`_decides` theorem of this item, over algebraically closed
  constants). Curves over a number field are decided by `hypDecideNFC` / `hypDecideEvenK` once the
  field contains the splitting data. Still open: building that field automatically for a curve
  with irrational coefficients (splitting polynomials over a number field). The elementary direction was already
  automated (`hypDecideAllLog`). The torsion theory
  for hyperelliptic Jacobians `y² = f(x)`, `deg f = 2g+1`, is now proved in `Jacobian/` (standard
  axioms only), without formal groups: divisors in "ψ-form" (`ψ = a + b y` vanishing along branch
  jets, `PrincipalMul`); the kernel of reduction has no prime-to-`p` torsion
  (`kernel_no_torsion`, any DVR); `torsion_descends`, `principal_of_reduction`;
  `torsion_iff_two_primes` (`D` torsion ⟺ `(m_p m_q) D` principal); `not_torsion_of_orders`
  (exact orders at two primes with `m_p pᶜ ≠ m_q qᵈ` ⇒ not torsion); a computable principality
  test `principalC` (sound, complete over field extensions) and kernel-checkable certificates
  `principalCert`; Abel's direction in any genus `hyp_principal_of_elementary` (elementary ⇒ the
  residue divisor is torsion). Example (`Jacobian/Genus2Example.lean`,
  `genus2_not_elementary`): `∫ dx / (x √(x⁵ − 2x² − 3x + 1))` is **not elementary** (orders 7
  mod 7 and 13 mod 11, certificates checked by `decide +kernel`). **Semi-automated, any genus**
  (`Jacobian/CertCheck.lean`, `Jacobian/NonElemCheck.lean`): for `f ∈ ℤ[x]` and simple poles at
  integral points `(aᵢ, bᵢ)` with integer residues `zᵢ`, the Boolean `nonElemCheck` (local
  checks at two primes: `E₀` modulo `p` lifted by Hensel, a `principalCert` for `m Γ̄`,
  `principalC … = none` for `(m/r) Γ̄`, an incompatibility witness `r^k`) implies
  `¬ HasElementaryIntegral ((B(x) + ∑ zᵢ bᵢ/(x − aᵢ)) / y)` for **any** `B`
  (`not_elementary_of_check`). `findCert` searches primes and orders (untrusted; its output is
  re-checked by the kernel). Still missing: rational/irrational residues and poles in general
  position (number fields), the combination with Hermite reduction and the elementary side into
  one procedure, and **completeness**. Finiteness of `Pic⁰` over finite fields is now proved
  (`Jacobian/PicFinite.lean`, `exists_principalMul`: over a finite field of odd
  characteristic every `Γ` on non-branch points has a principal positive multiple). The proof
  identifies the ring of integers of `k(x)[y]/(y² − f)` with `k[x] ⊕ k[x] y` (`f`
  squarefree), uses Mathlib's finite class group of function fields, and shows `I·σ(I) = (w)` for
  the ideal `I` of `Γ` (Chinese remainders for the branch jets). **Torsion is now decided
  unconditionally** (`Jacobian/TorsionDecide.lean`, `GoodPrimes.lean`, `TorsionDecideU.lean`):
  `torsionDecide` computes the orders modulo two good primes by `Nat.find` over `principalC`
  (terminating by `exists_principalMul`), then runs one `principalC` test over `ℚ`
  (`torsionDecide_iff`). `exists_goodPrime` produces good primes: primes `p ≡ 1 (mod 8∏|f(aᵢ)|)`
  make every `f(aᵢ)` a square by quadratic reciprocity, and `f` stays squarefree mod `p` by a
  Bézout identity over `ℤ`. `findE0_good` shows that the search for `E₀` is complete, and
  `torsionDecideU_iff` gives, for every squarefree `f ∈ ℤ[x]` of degree `2g + 1` and every
  divisor on integral non-branch points, a total procedure deciding whether it is torsion.
  **Complete decision on the integrand level** (`Jacobian/HypDecideG.lean`, `hypDecideG_iff`):
  for `y² = f(x)`, `f ∈ ℤ[x]` squarefree of degree `2g + 1`, `hypDecideG` decides elementarity
  of every `∫ (B(x) + ∑ (zᵢ/D) bᵢ/(x − aᵢ)) dx / y` with `B ∈ ℚ[x]` and poles at integral
  non-branch points `(aᵢ, bᵢ)`. If the residue divisor is not torsion, the answer is "not
  elementary". Otherwise `principalC` computes `A + B y` with divisor `n Γ`, and
  `1/(nD)·log(A + B y)` is split off. This step is checked by `certCheck`, which always succeeds
  by `certCheck_ok_odd`, the elliptic `certCheck_ok_gen` generalised to any odd degree. The
  residue-free remainder is then decided by `hyp_decides`. **Hermite front end**
  (`Jacobian/HypDecideGenQ.lean`, `hypDecideGenQ_spec`): arbitrary `∫ A dx/(D √f)` with
  `A, D ∈ ℚ[x]`. The Hermite reduction `A/(Dy) = (W/D·y)′ + T/(S y)` is linear algebra, the
  partial fractions of `T/S` are re-checked, and the result goes to `hypDecideR`. Every answer
  is proved correct. The procedure answers whenever the non-branch poles are **rational** points
  of the curve; completeness of this front end is not yet proved. `hypDecideR` (rational points)
  decides torsion by rescaling `(x, y) ↦ (d²x, d^{2g+1}y)` to an integral model
  (`Jacobian/Scale.lean`, `principalMul_scale_iff`, `TorsionDecideR.lean`). `torsionDecide`
  first tries the cheap incompatible-orders test (`findWitness`, `not_torsion_of_orders`).
  **Decision theorem** (`Jacobian/HypDecideGen.lean`, `hypDecideGen_decides`): for
  `∫ A dx/(D √f)` with `D` split over `ℚ` and every root of `D` off the branch points under a
  rational point, `hypDecideGen` always answers, and the answer is proved correct. It reuses the
  elliptic Hermite/partial-fraction solver `ellHermite`, whose completeness proof is
  degree-generic, and `hypDecideR_ne_none` / `torsionDecideR_ne_none`: the rescaled points are
  integral (`ScaleInt.lean`), and rescaling keeps `f` squarefree. Speed: orders modulo `p` are
  proposed by Cantor's algorithm (`Jacobian/Cantor.lean`, untrusted) and verified by
  `principalC` (`orderOk` + `exact_order`), with `Nat.find` as fallback; residue numerators are
  divided by their gcd before the torsion test. Examples (`HypDecideGenQExample.lean`, `#eval`,
  about 2 s each): `∫ dx/(x√(x⁵+1))` elementary; `∫ dx/(x√(x⁵−2x²−3x+1))` and
  `∫ dx/((4x−9)√(x⁵−2x²−2x−2))` (pole at the rational point `(9/4, 205/32)`) not elementary.
  **Irrational poles and residues** (`Jacobian/HypDecideK.lean`, `NFEmbed.lean`,
  `CertCheckK.lean`, `TorsionDecideK.lean`, `NFSplitG.lean`, `HypDecideNF.lean`):
  - `hypDecideK` handles poles and residues in a number field with a ℚ-basis (`QCoords`). It
    splits the residues along the basis, as `ellDecideK` does, and then runs one torsion test per
    coordinate.
  - The torsion tests are answered by the oracle `torsNF`. For `K = NF M` it reduces at two good
    primes (`embedZ`, `exists_lift_NF`, `baseCheckK_spec`, `torsFrom_spec`), and `torsNF_spec`
    proves its answers correct.
  - `hypDecideQ` runs the whole chain for arbitrary `∫ A dx/(D√f)` over `ℚ`: Hermite reduction,
    then `splitFieldG` (the elliptic splitting field generalised to any curve), then `rootsIn`,
    `sqrtNF` and `hypDecideADK`.
  - `hypDecideQ_spec`: every answer is correct (constants algebraically closed).
  - **Completeness** (`Jacobian/GoodPrimesK.lean`, `TorsNFComplete.lean`,
    `HypDecideNFComplete.lean`, `HypDecideQComplete.lean`). `exists_goodK` produces good primes
    above any bound (Schur's theorem for `M`, Hensel, reductions `redL` of all relevant
    elements, `findE0K_good`). At a good prime the reduced divisor has finite order
    (`exists_principalMul`), so `ordZ` succeeds, and `torsNF_eventually` follows. For this,
    `hypDecideQ` also splits `S ∏ (X − aᵢ)` for `g` integers `aᵢ` (`baseAs`, `baseS`), so that
    the field contains base points `(aᵢ, √f(aᵢ))`. `hypDecideNF_eventually` and
    `hypDecideQ_eventually` then show that the procedure answers for all large bounds `B`.
  - **Decision theorem** `hypDecideQ_decides`: for `f ∈ ℤ[x]` squarefree of degree `2g + 1`
    (leading coefficient last) and any `A, D ∈ ℚ[x]`, `D ≠ 0`, there is `B₀` such that for all
    `B ≥ B₀` the procedure `hypDecideQ f g A D B` returns `some ans`, with `ans = true` iff
    `∫ A dx/(D y)` is elementary (constants algebraically closed; standard axioms only).
  - **Rational coefficients and even degree** (`Jacobian/HypDecideRat.lean`,
    `HypDecideEven.lean`). `hypDecideOdd` takes `q ∈ ℚ[x]` of degree `2g + 1` and passes the
    integral model `Y = m y`, `Y² = m² q` (`sqModel`, `m` a common denominator) to
    `hypDecideQ`. `hypDecideEven` takes `q` of degree `2g + 2` with `q(e) = 0` and
    substitutes `t = 1/(x − e)`, `Y = y t^{g+1}`. This gives `Y² = P(t)` with `deg P = 2g + 1`,
    where `P` is the reversal of `q(x + e)/x`; squarefreeness is kept by `squarefree_reflect`
    and `squarefree_comp_add_C`. Rescaling the derivation by `−1/t²` makes `t′ = 1`, as for
    quartics in genus 1.
    - `hypDecideOdd_decides` and `hypDecideEven_decides`: for all large bounds the procedure
      answers, and the answer is correct (constants algebraically closed).
  - **Curves over a number field** (`Jacobian/HypKc.lean`, `HypDecideKF.lean`,
    `CertCheckKF.lean`, `TorsionDecideKF.lean`, `GoodPrimesKF.lean`, `TorsNFFComplete.lean`,
    `HermiteK.lean`, `HypDecideNFC.lean`, `HypDecideNFCComplete.lean`). The same pipeline
    handles `y² = f(x)` with `f ∈ K[x]`, `K = NF M`, and `A, D ∈ K[x]`:
    - the theory (Abel's direction, the residue-free remainder) for a curve over any
      `F ⊆ Kc` (`hyp_principal_of_elementaryKc`, `hyp_no_elemKc`, `hyp_decidesKc`);
    - `hypDecideKF`, the torsion oracle `torsNFF`: the curve is reduced coefficientwise, and
      `baseCheckKF` lifts it to `F ∈ ℤ_p[x]`;
    - good primes above any bound (`exists_goodKF`): Bézout and `bᵢ² = f(aᵢ)` are lifted to
      `ℤ_p` and reduced;
    - Hermite reduction over `K` (`hermite_solve_ne_noneK`, through the algebraic closure
      of `K`).
    `hypDecideNFC_spec`: every answer is correct, for any embedding `K → Kc`.
    `hypDecideNFC_eventually`: the procedure answers for all large bounds, provided the
    non-branch part of `D` splits over `K` with `f` a non-zero square at its roots, and `K`
    contains `g` base points (with abscissae in `K`).
  - **Even degree without a rational root** (`Jacobian/NFTower.lean`, `HypDecideEvenK.lean`,
    `HypDecideEvenKComplete.lean`, `HypDecideEvenQ.lean`). `hypDecideEvenQ` works as follows:
    - `towerEven` builds a number field `K` by chaining `splitLoop` and `sqLoopG`. The loops
      extend their input field (`splitLoop_emb`, `sqLoopG_emb`), and roots and square roots
      transport along the embeddings (`roots_map`, `sqFacts_map`).
    - In `K`: the non-branch part of `D` splits, `q` is a non-zero square at its roots and at
      `g` integer base abscissae, `lc(q)` is a square, and `q` splits.
    - A root `e ∈ K` of `q` gives `t = 1/(x − e)`, `Y = y t^{g+1}` over `K` (`evenDataK`), and
      `hypDecideNFC` decides the resulting odd-degree integral.
    - In the `t`-model the poles are `t = 0` and `1/(α − e)`, where `P(0) = lc(q)` and
      `P(1/(α − e)) = (α − e)^{-(2g+2)} q(α)`. The non-branch part splits because its roots in
      `K̄` lie in `K`.
    `hypDecideEvenQ_decides`: for `q ∈ ℚ[x]` squarefree of degree `2g + 2` and any `A`, `D ≠ 0`,
    the procedure answers for all large bounds, and correctly (constants algebraically closed).
  The number-field pipeline runs in the kernel, and `torsFrom` first tests `lcm(m_p, m_q)`.
  Example (`Jacobian/HypDecideNFExample.lean`): `x5_elementary`, a theorem that
  `∫ dx/(x√(x⁵+1))` is elementary, with the answer `hypDecideNF … = some true` checked by
  `decide +kernel` (4 s). The splitting-field search (`splitFieldG`) is too slow for the kernel,
  so kernel-checked examples supply the field. The example `∫ dx/((x²−2)√(x⁵+x³+11))` over
  `ℚ(√2)` exhausts 8 GB in the kernel. So the decision is proved, but kernel evaluation over
  non-trivial number fields is currently impractical.
* **Elliptic curves with irrational residues — now closed for curves over `ℚ`**: with
  `ellDecideGenQ` (below) every `∫ A(x) dx / (D(x) √(x³+ax²+bx+c))`, `A, D ∈ ℚ[x]`, is decided
  (sound and complete). What remains open in genus 1 is only curves whose coefficients are
  themselves irrational. The history of this item: `Elliptic/DV/` generalises the Nagell–Lutz filtration argument to any
  characteristic-zero field with a discrete valuation normalised by `v(p) = 1`. It proves the
  kernel of reduction is torsion-free (`EllDV.torsion_integral_y`) and, over `ℚ_p` (`p` odd,
  good reduction), the kernel lemma (`kernel_big`) and the **torsion bound**
  `addOrderOf P ≤ #(Option Ẽ(𝔽_p))` (`torsion_order_le`). A number field `ℚ(α)` embeds in
  `ℚ_p` whenever `α`'s minimal polynomial has a simple root mod `p`. This is now proved
  (`Elliptic/DV/Embed.lean`): `hensel_root`, `torsion_order_le_field` (any field with a
  `ℚ`-embedding into `ℚ_p`, via Mathlib's `Point.map`), and `torsion_order_le_adjoin` for
  `ℚ[x]/(f)`. Good reduction is a finite check mod `p` (`goodRedMod`, `goodRed_of_mod`).
  **Verified torsion test over number fields** (`Elliptic/DV/Chain.lean`). Point arithmetic in
  `ℚ[x]/(f)` (`addPt`, `mulPt`; inverses by the extended Euclidean algorithm) is proved to agree
  with Mathlib's group law (`addPt_spec`, `mulPt_spec`). `torsionTestK_spec`: with `N` at least
  the reduction bound, `torsionTestK` is `true` **iff** the point has finite order. **Abel's
  direction with arbitrary residues** (`Algebraic/EllFunctional.lean`, `ell_torsion_functional`):
  for points `Pᵢ` and residues `rᵢ` in the constant field (not necessarily rational), if the
  integral is elementary then `Σ zᵢ Pᵢ` has finite order for **every** `ℚ`-linear functional `Λ`
  with `Λ(rᵢ) = zᵢ/D`. The proof uses `ell_glue`, Abel's theorem for each logarithm, and an
  extension of `Λ` to the constants of the elementary extension (`LinearMap.exists_extend`).
  Together with `torsionTestK` this gives computable "not elementary" certificates for irrational
  residues whenever the residue field is available, e.g. a quadratic orbit with `r = u + v√d`:
  test `u(P + σP)` and `v(P − σP)`. `not_elem_of_nontorsion` packages this: a non-torsion point
  over any field `K` embedded in the constants refutes elementarity. **Example**
  (`Algebraic/EllIrrationalExample.lean`): `∫ (4x+4) dx/((x²−2)√(x³+x²+1))`, with **irrational**
  residues `±√2` at `P = (√2, 1+√2)` and `σP`, is proved **not elementary** (constants containing
  `√2`). The certificate is that `P − σP = (−1/2, −¾√2)` has infinite order in `E(ℚ(√2))`, from
  `torsionTestK` at `p = 7` in the kernel. **The elementary direction over number fields**
  (`Algebraic/HypLogField.lean`). Log certificates `A/(Dy) = (W/V·y)′ + Σ κₖ uₖ′/uₖ` may have
  coefficients in any computable field `F` embedded in the constants, for example Mathlib's
  `QuadraticAlgebra ℚ d 0 = ℚ(√d)` (`logCheckF`, sound by `logCheckF_sound`). The Riemann–Roch
  search runs over `F` (`logCertF`). **Example** (`Algebraic/EllIrrationalElemExample.lean`):
  on `y² = x³+2x²−2x`, `P = (√2, 2)` and `σP` satisfy `2(P − σP) = 0`, and
  `∫ (2x²+4) dx/((x²−2)√(x³+2x²−2x)) = (√2/2)·log((a+by)/(x²−2)²)` with `a, b ∈ ℚ(√2)[x]`. The
  certificate is checked by the kernel, so the integral is proved **elementary**. The torsion
  conditions alone are not enough: for `8/((x²−2)y)` the same log part leaves the holomorphic
  remainder `−2dx/y`. Certificates with a remainder (`logCheckFB`, `Algebraic/EllQuadOrbit.lean`)
  give both answers. If the remainder is zero the integral is elementary (`elem_of_logCheckFB`).
  If it is a non-zero rational polynomial of degree `≤ deg p − 2`, the integral is **not
  elementary** (`not_elem_of_logCheckFB`: subtract the logarithms, then `hyp_no_elem`). The
  example `ex_irrational_remainder_not_elementary` proves `∫ 8dx/((x²−2)√(x³+2x²−2x))` is not
  elementary. Point arithmetic and the torsion
  test also run directly over any computable field embedded in `ℚ_p`, such as `ℚ(√d)`
  (`Elliptic/DV/ChainF.lean`: `addPtF_spec`, `mulPtF_spec`, `torsionTestF_spec`). So both
  directions now use one representation of the residue field. **Decision procedure for one
  quadratic orbit** (`Algebraic/EllQuadDecide.lean`, `quadOrbitDecide`). Input: `y² = x³+ax²+bx+c`
  and `A/(Dy)`, where `D` is a monic quadratic with a root `α ∈ ℚ(√d) \ ℚ` over which `p` takes a
  non-zero square value. It also needs a good odd prime `p` with `√d ∈ 𝔽_p`. The procedure
  computes the residue `r = u + v√d` (`orbitData`, with complete square-root searches in `ℚ` and
  `ℚ(√d)`). It then runs `torsionTestF` on `P + σP` (if `u ≠ 0`) and on `P − σP` (if `v ≠ 0`). A
  point of infinite order gives **not elementary** (`not_elem_of_nontorsion` with `Λ = re`,
  resp. `im`). Otherwise, with `n` the order of the point, a linear solve over `ℚ(√d)` finds
  `A + B y` with the right divisor, and the kernel check removes that logarithmic part
  (`certPart_spec`, via `ell_log_decompK` for constant coefficients). The polynomial remainder is
  reduced by `hypRed` over `ℚ(√d)`. The integral is elementary **iff** the holomorphic remainder
  vanishes (`hyp_decidesF`, via `hyp_no_elemK`: `B₀ dx/y` with arbitrary constant coefficients
  has no elementary integral). Both directions are proved:
  * `quadOrbitDecide_spec`: every answer is correct;
  * `quadOrbitDecide_ne_none` and `orbitData_ne_none`: on the class the procedure always
    answers. The certificate is found because the ideal of the divisor is principal in the
    Dedekind coordinate ring over `ℚ(√d)` (`EllAlgo.exists_localW`; `EllSolve`, `EllCertValid`,
    `EllExist` and `HypRed` are now stated over any field of characteristic zero);
  * `quadOrbitDecide_decides` combines the two.

  **Examples** (`Algebraic/EllQuadDecideExample.lean`, where the kernel runs the procedure):
  `(4x+4)/((x²−2)√(x³+x²+1))`, `(2x²+4)/((x²−2)√(x³+2x²−2x))` and `8/((x²−2)√(x³+2x²−2x))` are
  decided as non-elementary, elementary and non-elementary.

  **Any number of conjugate pairs and rational points at once** (`Algebraic/EllDecideF.lean`,
  `ellDecideF`). Input: `∫ (B(x) + Σ rᵢ βᵢ/(x − αᵢ)) dx / y` with poles at points `(αᵢ, βᵢ)` of
  `E(ℚ(√d))` (distinct `αᵢ`, `βᵢ ≠ 0`), residues `rᵢ ∈ ℚ(√d)` and `B ∈ ℚ(√d)[x]`. The procedure
  splits the residues along `1, √d`. It tests `Σ (L₁ re rᵢ) Pᵢ` and `Σ (L₂ im rᵢ) Pᵢ` for torsion
  over `ℚ(√d)`; if either has infinite order the answer is **not elementary**
  (`not_elem_of_nontorsionK`, now with constant-coefficient `B`). Otherwise it removes both
  logarithmic parts by certificates (`partCert`) and reduces the remainder. Proved:
  `ellDecideF_spec` (every answer is correct), `ellDecideF_ne_none` (valid data is always
  decided) and `ellDecideF_decides`. A kernel-run example mixes a conjugate pair with the rational
  point `(1, 1)` (`auto_mixed_not_elementary`).

  **Front end for `∫ A dx / (D √p)`** (`Algebraic/EllDecideAD.lean`, `ellDecideAD`). It factors `D`
  over `ℚ` (Kronecker, `Kron.factorQ`, complete). It takes the roots of the linear and quadratic
  factors in `ℚ(√d)` (`rootsFac`), the ordinates by `sqrtF` and the residues
  `A(α)/(D′(α)β)`, and then runs `ellDecideF`. The partial-fraction identity comes from Lagrange
  interpolation (`partial_frac`, via Mathlib's `Lagrange.eval_interpolate_not_at_node`).
  `ellDecideAD_spec`: every answer is correct. `ellDecideAD_ne_none`/`ellDecideAD_decides`: it always
  answers when `D` is squarefree and splits over `ℚ(√d)`, and `p` takes non-zero square values at
  the roots of `D`. Along the way: an irreducible rational polynomial with a root in `ℚ(√d)` has
  degree `≤ 2` (`natDegree_le_two_of_root`); each factor of a split polynomial has one of the roots
  (`exists_root_of_dvd`); a squarefree polynomial has distinct roots (`nodup_of_squarefree`).
  Example: `∫ dx / ((x²−2)(x−1)√(x³+2x²−2x))` is proved not elementary by the kernel
  (`auto_AD_not_elementary`).

  **Any number field of constants** (`Algebraic/EllDecideK.lean`, `Algebraic/NumField.lean`).
  `ellDecideK` is `ellDecideF` for any field `K` of characteristic zero with a computable ℚ-basis
  (`QCoords K`). Residues are split along the basis, with one torsion test and one certificate per
  coordinate. `ellDecideK_spec` (every answer is correct when the torsion bound `N` is at least
  `#E(𝔽_p) + 1` for an odd prime `p` of good reduction with an embedding `K → ℚ_p`; for smaller `N`
  the procedure can answer `some false` wrongly) and `ellDecideK_ne_none` (valid data always gets an
  answer, for every `N`) are proved. `NF f` is a **computable number field** `ℚ[x]/(f)` for any
  irreducible `f`. Elements are reduced coefficient lists, and the field structure is transported
  from Mathlib's `AdjoinRoot` along an injective map (`Function.Injective.field`). `NF f` has the
  power basis as its `QCoords`, and `exists_embedNF` embeds it into `ℚ_p` by Hensel from a simple
  root mod `p`. `ℚ(√d)` is also an instance. Example (`Algebraic/NumFieldExample.lean`, over the
  **non-normal cubic field** `ℚ(∛12)`, curve `y² = x³ − 3`, point `(∛12, 3)` of order 3, all
  run in the kernel): `∫ 3 dx/((x − ∛12)y)` is not elementary, and
  `∫ (∛144/6 + 3/(x − ∛12)) dx/y` is elementary.

  **Rational integrands with residue fields of any degree, from checked splitting data**
  (`Algebraic/EllDecideADK.lean`, `ellDecideADK`). Given rational `A, D` and pairs `(αᵢ, βᵢ)` in a
  number field `K`, it checks by computation that `D = lc ∏ (X − αᵢ)` over `K` (`splitCheck`) and
  that `βᵢ² = p(αᵢ)`. It then computes the residues and runs `ellDecideK`. `ellDecideADK_spec`:
  every answer is correct, for `N ≥ #E(𝔽_p) + 1` at an odd prime `p` of good reduction with `K → ℚ_p`.
  `ellDecideADK_ne_none`: correct splitting data always gets an answer.
  Example: over the cyclic cubic field `ℚ(θ)`, `θ³ − 3θ + 1 = 0`,
  `∫ dx / ((x³ − 3x + 1)√(x³ + x² − x + 2))` is proved not elementary (`cyclic_not_elementary`).

  **Root finding in number fields (Trager's norm method)** (`Computable/ResultantC.lean`,
  `Algebraic/NFNorm.lean`, `Algebraic/NFRoots.lean`):
  * `resC` is a computable Euclidean resultant, proved equal to Mathlib's Sylvester resultant
    (`resC_eq`).
  * `normPoly g s` computes the norm `N_s(x) = Res_y(f(y), g(x − s y, y))` of `g ∈ K[x]` by
    interpolation. Over any field where `f` splits it equals `lc(f)^e ∏_θ g_θ(x − sθ)`
    (`normPoly_map`, via `resultant_eq_prod_eval`).
  * `rootsIn g` searches `s` with `N_s` squarefree, factors `N_s` over `ℚ` (Kronecker), and reads
    each root off a linear `gcd_K(g, M(x + sθ))`.
  * Both directions are proved: `rootsIn_sound` (only roots are returned) and `rootsIn_complete`
    (for squarefree `g`, an admissible `s` exists in the search range and every root is returned).
    The proof uses the Galois action on `ℚ̄` (`minpoly.exists_algEquiv_of_root'`) and a collision
    count for the bad shifts `s`.

  With this, **`ellDecideNF`** (`Algebraic/EllDecideNF.lean`) computes the splitting data itself:
  the roots of `D` in `K` and square roots of `p(α)`. `ellDecideNF_spec`: every answer is correct, for `N ≥ #E(𝔽_p) + 1` at an odd prime `p` of good reduction with `K → ℚ_p`.
  `ellDecideNF_ne_none`: it always answers when `D` is squarefree and splits over `K`, and `p`
  takes non-zero square values there. Kernel-checked examples over `ℚ(√2)`
  (`Algebraic/EllDecideNFExample.lean`): `∫ (2x²+4)/((x²−2)√(x³+2x²−2x))` is elementary and
  `∫ 8/((x²−2)√(x³+2x²−2x))` is not, with all roots found by the kernel. Norms of degree 9 (cubic
  fields) exceed the kernel's memory in practice, so the cubic examples use checked data.


  **Splitting fields and the fully automatic elliptic decision** (`Algebraic/NFAdjoin.lean`,
  `NFSplit.lean`, `Schur.lean`, `GoodPrime.lean`, `EllDecideQ.lean`):
  * `adjoinStep` is Trager's primitive-element step. For `h ∈ K[x]` and an irreducible factor `M` of
    the norm `N_t`, `θ` is recovered in `ℚ[γ]/(M)` as the root of a linear gcd, and `γ − tθ` is a
    root of `h`. Proved: `adjoinStep_sound`, and `adjoinStep_complete` (via the collision lemma).
  * `splitLoop`/`sqLoop`/`splitField` build, from `ℚ = ℚ[x]/(x)`, a number field over which `D`
    splits and `p` is a non-zero square at each root of `D` (`splitField_spec`). Each round adds a
    root (`growStep_spec`) or a square root (`sqLoop_spec`), transported along the embeddings.
  * **Schur's theorem** (`Schur.exists_prime_dvd_eval`, not in Mathlib): a non-constant integer
    polynomial has roots modulo infinitely many primes. Consequence `exists_good_prime`: there is
    an odd prime of good reduction at which the field polynomial has a simple root.
  * `ellDecideQ a b c A D B` puts these together: splitting field, then the first good prime
    `< B`, then `ellDecideNF`. **`ellDecideQ_spec`**: every answer is correct (constants
    algebraically closed). **`ellDecideQ_complete`**: if `D` is squarefree and coprime to `p`,
    every large enough bound `B` gives an answer. So `∫ A dx / (D √(x³+ax²+bx+c))` with simple
    finite poles off the branch points is **decided for every such integrand with rational
    coefficients**, including residue fields of any degree. (Kernel evaluation is practical only
    for small fields; the proofs cover all cases.)
  * **Arbitrary denominators** (`Algebraic/HermiteExistK.lean`, `HermitePolyK.lean`,
    `HermiteBoundK.lean`, `EllDecideGenQ.lean`). The Hermite decomposition on the elliptic curve
    is proved over any field of characteristic zero (`hermite_polyK`, degree bound
    `hermite_deg_boundK`). `ellDecideGenQ a b c A D B` takes any `D ≠ 0` (higher-order poles,
    poles at branch points): with `S` the part of the squarefree part of `D` coprime to `p`, it
    solves `2ADS = S·L_D(W) + 2D²T` over `ℚ` (`linSolve`), which gives
    `A/(Dy) = (W/D·y)′ + T/(Sy)`, then calls `ellDecideQ` on `T/(Sy)`. **`ellDecideGenQ_decides`**:
    for every `D ≠ 0` there is a bound beyond which it answers, and every answer is correct. So
    `∫ A(x) dx / (D(x) √(x³+ax²+bx+c))` with `A, D ∈ ℚ[x]` is **decided in full** (constants
    algebraically closed). Completeness of the linear step: the decomposition exists over `ℚ̄`
    with bounded degrees, so the rational system is solvable (`linSolve_complete_map`).
  The latter is `ell_glue` over the constant field, which already allows arbitrary residues, plus
  the ℚ-basis decomposition. That decomposition needs arithmetic in the Galois closure of the
  residue field: the residue divisors `Σ λ(σ r)·P_σ` are defined only there.
* **Elliptic orbits of degree ≥ 4**: `ellDecideOrbit` is sound but not proved complete (a Cantor
  step can create new non-linear or non-simple factors); this is now superseded by `ellDecideQ` /
  `ellDecideGenQ`, which are complete.

## Coupled Risch systems (in progress)

Needed for the exact part of non-Kummer algebraic integrands: `Y′ + A Y = ∑ cₗ Gₗ` for vectors
`Y ∈ Fₘ(t)ⁿ`. Proved (standard axioms only):

* **Denominators** (`Computable/SysDenG`, `sys_den_bound`): for `A = A₀/q`, every solution has
  denominator dividing `h q^B S` once every natural indicial root at the factors of `q` is
  `≤ B` (`p ∣ det(A₀ − e D(q) I)`, `sys_den_indicial`, `den_local`). `B` is computed
  (`indBound`, `indBound_spec`): the indicial norm `N_{K[t]/(q)} det(A₀ − E q′ I)` is evaluated by
  a computable determinant (`DetF`) and remainders, interpolated (`vandCheck`, `coeff_eq_interp`),
  and its natural roots bounded through `ℚ`-relations and a Cauchy bound (`intRootBound_spec`).
* **Degrees at a primitive level** (`Computable/SysDeg`, `sys_deg_prim`): beyond the right-hand
  side, the degree is a *special degree* (a nonzero constant `c` with `(D η + β) c` a derivative);
  these are bounded by `specBound` (`specBound_spec`: parametric integration per component,
  annihilators, roots of a pencil determinant).
* **The coefficient loop** on codes (`loopC_stage`), vector parametric integration
  (`vecLim_spec`), the final constant filter (`relRun_inv`), assembled in `polySysC`
  (`polySysC_sound`, `polySysC_complete`).
* **Primitive levels** (`Mixed/SysPrim`, `primSysC_sound`, `primSysC_complete`): for `q`, `h`
  monic and `deg A₀ < deg q` (the matrix vanishes at infinity), every rational solution is a
  constant combination of the returned `W/Den`; otherwise the answer is `none`. **In that regime
  the solver always answers** (`primSysC_isSome`, `primSysC_isSome_sq`, `Mixed/SysPrimSome`):
  `q` squarefree, `h` monic, `deg A₀ < deg q`, `η` not a derivative suffice. The bounds were made
  complete for this: the indicial bound (`indBound2`: the indicial norm is not identically zero,
  `indNorm'_ne_zero`; interpolation always valid, `vandCheck_true`; a root bound through
  `ℚ`-coordinates, `intRootBound2`) and the special-degree bound (`specBound2`: Gram determinant of
  the pencil, never identically zero when `η` is not a derivative, `specBound2_isSome`, through
  annihilator duality `ann_dual`).
  Consequently **the exact-part test in a basis answers** (`exactW_isSome`, `Mixed/NKExactWSome`)
  with solver `primSysC` whenever the basis derivation matrix has entries vanishing at infinity
  with squarefree denominators: the executable lcm is monic, a common multiple, and squarefree
  when the inputs are (`lcmGL_spec`, `Mixed/LcmGL`), so the `cofC` checks pass.
  **Known denominators** (`Mixed/SysPrimK`): `primSysB … B` takes the exponent `B` of
  `Den = h q^B` instead of computing it; it is sound, complete for the solutions whose denominator
  divides `h q^B` (`primSysB_complete`), and answers for monic `q`, `h`, `deg A₀ < deg q`, `η` not a
  derivative, with no condition on the factors of `q` (`primSysB_isSome`). `exactWE`
  (`Mixed/NKExactWE`, `exactWE_correct`, `exactWE_isSome`) is the exact test with such a solver
  and an extra denominator bound `E`.
  **Rescaling at infinity** (`Mixed/NKExactWR`): `exactWR` takes a basis `w` with derivation matrix
  `M` and integer shifts `rᵢ`; it bounds the coordinate denominators of any antiderivative by
  `h q^B` (indicial bound in `w`, `sys_den_bound`), passes to `w̃ᵢ = t^{−rᵢ} wᵢ` (matrix
  `M̃ᵢⱼ = t^{rⱼ−rᵢ} Mᵢⱼ − δᵢⱼ rᵢ η/t`, `rescale_deriv`), and runs `exactWE` with
  `E = h q^B t^R`. **It is correct for every basis and shifts** (`exactWR_correct`) and **answers
  whenever the matrix of `w` has squarefree denominators and the rescaled matrix vanishes at
  infinity** (`exactWR_isSome`) — the situation of an integral basis normal at infinity with its
  exponents at infinity as shifts.
  **Existence of such bases** (`Curves/IntBasisLog`, `IntBasisFin`, `IntBasisInf`,
  `IntBasisMain`): for every curve `F(x, y) = 0` over a field of characteristic `0`,
  **`exists_logBasis`** gives a basis `wᵢ` of `C(x, y)` over `C(x)`, shifts `rᵢ ≥ 0`, a squarefree
  `S₀` and polynomials `Pᵢⱼ` with `S₀ wᵢ′ = ∑ Pᵢⱼ wⱼ` and `deg (x^{rⱼ+1} Pᵢⱼ − δᵢⱼ rᵢ x^{rᵢ} S₀) ≤
  rᵢ + deg S₀` (the rescaled matrix vanishes at infinity). Proof: Mathlib's integral closure of
  `C[x]` is free of rank `n` (`exists_intBasis`, `exists_IBasis`); integral ⇔ no finite pole along
  the Puiseux branches (`regularFinite_of_integral`, `integral_of_regular`); logarithmic stability
  `rad(Q) f′` integral when `f′ = W/Q` (`regularFinite_rad_deriv`: `(x − a) d/dx = (T/N) d/dT`) and
  `x d/dx` at infinity (`infOrd_x_deriv`); a reduction descent at infinity (`exists_reduced`,
  terminating since a non-zero integral element has no zero at infinity beyond its pole order,
  `infOrd_nonneg`, via `algebraic_of_regular`) and normality of reduced bases
  (`reduced_normal`).
  **Transfer to a tower level** (constant curves `F₀ ∈ ℚ[t][Y]` over a primitive level):
  `exists_logBasis_scaled` (`Curves/IntBasisScaled`: any derivation with `x′ = e ≠ 0` killing `ℚ`,
  by applying `exists_logBasis` to `e⁻¹ D`), `const_logBasis` (`Mixed/NKConstBasis`: matrices `T`,
  `T⁻¹` of quotients of polynomials over `ℚ` with `S₀ wᵢ′ = η ∑ Pᵢⱼ wⱼ`), `exactTR`
  (`Mixed/NKExactTR`: `exactT` with gcd-reduced entries `redC` and `exactWR`; `exactTR_correct` for
  any `T`, `T⁻¹`, `r`; `exactTR_isSome` in the regime, `Mixed/NKExactTRSome`), **`exactTR_exists`**
  (`Mixed/NKExactTRExists`: codes `matQ` and shifts for which `exactTR` answers; `θ′` computable
  since `P` is the minimal polynomial, `sep_P_const`), the complete search `searchTR`
  (`Mixed/NKSearchTR`: an `Encodable` enumeration of candidates; sound, and answering for every large
  bound, `searchTR_complete`) and **`nk_decidesTR`** (`Mixed/NKDecidesTR`, with `nk_iffTR`,
  `Mixed/NKLogDecideTR`): **for `θⁿ + ∑ aᵢ(t) θⁱ = 0` over a logarithmic level with constant
  coefficients `aᵢ ∈ ℚ[t]` and a single place at infinity, `∫ ∑ bⱼ θʲ` is decided for every large
  bound, with no basis, shift or certificate supplied** (the trace part by `elM`).
  **Exponential levels** (`t′ = a′ t`): `expSysB` (`Mixed/SysExpB`: known denominator `h q^B`,
  rational triangular limit at infinity; sound, complete, answering), the place `t = 0` without
  triangularization (`Computable/SysDenAnn`: `A₀(0) = q(0) a′ Λ₀` with `∏_{k<N₀} (Λ₀ − k/N₀) = 0`
  bounds the pole order at `0` by that of the right-hand side, via Lagrange idempotents),
  `exactWRE` (`Mixed/NKExactWRE`: rescaling `t^{rⱼ−rᵢ} Mᵢⱼ − δᵢⱼ rᵢ a′` and conjugation by a
  constant rational `C`; `exactWRE_correct` for all parameters, `exactWRE_isSome`), `exactTRE`
  (`Mixed/NKExactTRE`, `NKExactTRESome`). The residue matrices of an integral basis are
  annihilated by `∏_{k<n!} (X ∓ k/n!)` at `x = 0` and at infinity (`Curves/IntBasisAnn`:
  `resid0_ann`, `resInf_ann`; the Puiseux exponents have denominators `≤ n` because `T ↦ ζT` with
  `ζᴺ = 1` permutes the roots, `Curves/LScale`: `branch_support`), so `Λ∞` is diagonalizable over
  `ℚ` (`Mixed/QDiag`: `exists_diag_of_ann`) and `exists_logBasisA`/`const_logBasisG` give
  **`exactTRE_exists`** (`Mixed/NKExactTREExists`). With the complete search `searchTRE`
  (`Mixed/NKSearchTRE`) and `nk_iffTRE`: **`nk_decidesTRE`** (`Mixed/NKExpDecideTRE`): **for
  constant curves over an exponential level with single places above `t = 0` and `t = ∞`,
  `∫ ∑ bⱼ θʲ` is decided for every large bound, with no basis or certificate supplied** (with
  precomputed candidates first: `searchTREP`/`nk_decidesTREP`; `Mixed/NKDecidesTREExamples`: on
  `θ³ + tθ = t + t²` over `eˣ` the power basis with shifts `(0, 1, 2)`, `N₀ = 3` and the reversing
  permutation answers at bound `0`: `∫ θ dx` is not elementary, `∫ θ′ = θ`).
  **Parametric versions** (is `f − ∑ cᵢ gᵢ` exact for some constants, as needed with several
  places at infinity): `exactWEL` (`Mixed/NKExactWEL`), `exactWRL` (`Mixed/NKExactWRL`),
  `exactWREL` (`Mixed/NKExactWREL`), the generic `exactTGL` with `exactTRL`, `exactTREL`
  (`Mixed/NKExactTGL`), all correct for every parameter, answering in the same regimes
  (`Mixed/NKExactTRLSome`) and with existing parameters for constant curves
  (`Mixed/NKExactTRLExists`); complete searches `searchTRL`, `searchTREL` (`Mixed/NKSearchTRL`).
  Hence **`nk_decidesRNTR`, `nk_decidesETRNTRE`** (`Mixed/NKInfRNTR`): with several places at
  infinity (units over `ℚ(α)` supplied, as in `nk_iffRN`, `nk_iffETRN`; the constants contain all
  the roots of `μ` and the field of the place data) the exact part needs no
  supplied basis for constant curves.
  **Non-constant coefficients over a logarithm (Risch's mixed case, one place at infinity).** For
  `θⁿ + ∑ aᵢ(t) θⁱ = 0` with `aᵢ ∈ Fₘ[t]` arbitrary codes (a curve over `Fₘ(t)` whose derivation is
  non-trivial on `Fₘ`) and the weighted shape of `nkShape`, the limit of the rescaled derivation
  matrix at infinity is no longer `0`: it acts on the residue algebra through the coefficient
  derivation. The pieces: a system solver with a non-zero limit matrix `Λ` (`primSysBL`,
  `Mixed/SysPrimL`; degree bound `specBoundL` from a Gram determinant plus the `ℚ`-relations of the
  homogeneous solutions, `Mixed/SysSpecialL`, `Computable/RatProj`), with the triangular solver one
  level down after checking `Λ` triangular with logarithmic-derivative diagonal (`primSysV`,
  `Mixed/SysPrimV`); the tests `exactWRV`/`exactTV` and the decision `nk_iffTV`
  (`Mixed/NKLogDecideTV`, no constant-curve hypothesis); finite places with a coefficient
  derivation (`regularFinite_rad_derivW`, `Mixed/IntBasisLogW`); the place at infinity by weights,
  without Puiseux expansions (`root_lead_inf`, `eval_lead_inf`, `Mixed/NKInfLead`): along any branch
  the first `N` coefficients are differentiated coefficientwise, so the expansion matrix satisfies
  `A′ = Λ A` with independent rows, `Λ` is triangular in the order of the weights with diagonal
  `(j₀/n) c′/c` (`nk_inf_struct`, `Mixed/NKInfStruct`), and the limit system is non-degenerate
  because `η` is not a derivative in the algebraic closure (`nondeg_of_gauge`); echelon integral
  bases at the single place at infinity (`exists_echelon`, `Mixed/NKEchelon`;
  `exists_nkBasis`, `Mixed/NKBasisExists`), taken over the field of code values
  (`nkCurveQ`, `Mixed/NKCodeField`) so that codes exist; `exactTV_exists`
  (`Mixed/NKExactTVExists`); a complete search over all codes (`searchTV`, `Encodable` codes) and
  **`nk_decidesTV`** (`Mixed/NKDecidesTV`): `elM` and `searchTV` decide whether
  `∑ bⱼ(t) θʲ` has an elementary integral, nothing supplied. Example (`Mixed/NKDecidesTVExamples`,
  candidate `nkCandV` from the shape, `#guard`): for `θ³ + θ = x log x`, `∫ θ′ = θ` and **`∫ θ dx`
  is not elementary**.
  **Non-constant coefficients over an exponential** `t = eᵃ` (single place at infinity, `nkShape`,
  and single place above `t = 0`, `nkShape0`): at infinity the branch derivation is
  `δ − (a′/N) s d/ds`, so the limit is triangular with diagonal `p a′ + q c′/c`
  (`nk_inf_struct_exp`, `exists_nkBasisE`, `Mixed/NKExpCurve`); the system solver `expSysV`
  (`Mixed/SysExpV`; degree bound `sys_deg_triV`: special degrees only at `k = −pᵢ` by transcendence
  of `eᵃ`); at `t = 0`, a finite place of the integral basis, poles of solutions are excluded by a
  runtime-checked gauge `C, C⁻¹` making `C M(0)ᵀ C⁻¹ − C′ C⁻¹` triangular with diagonal
  `p₀ a′ + q₀ c′/c`, `p₀` not a positive integer (`sys_den_zero_gauge`, `Computable/SysDenTV`;
  `zeroOKV`, `exactWREV`, `Mixed/NKExactWREV`). The gauge exists: the elements `yʲ/t^{⌊jd₀/n⌋}`
  are integral, of orders `(jd₀ mod n)/n` above `0` (`root_lead_zero`, `Mixed/NKExp0Lead`); their
  coordinates at `0` are invertible and give the triangular `Λ₀ = (U′ + U M(0)) U⁻¹` with diagonal
  `((jd₀ mod n)/n) a′ + j c′/(n c)`, `c = tc(a₀)` (`exists_gauge0`, `Mixed/NKExp0Gauge`). Then
  `nk_iffTEV` (`Mixed/NKExpDecideTEV`), `exactTEV_exists` (`Mixed/NKExactTEVExists`) and
  **`nk_decidesTEV`** (`Mixed/NKDecidesTEV`, complete search `searchTEV` over all codes):
  decided, nothing supplied. Example (`Mixed/NKDecidesTEVExamples`, `#guard`): for `θ² = x eˣ`,
  `∫ θ′ = θ` and **`∫ √(x eˣ) dx` is not elementary**.
  **Several places at infinity for non-constant coefficients** (logarithmic level): for any
  curve, units at the finite places have order sum `0` along a branch system above infinity
  (`unit_sum_inf`: the norm is a constant), so if that system has `n` roots and `n − 1` given units
  are multiplicatively independent modulo `Fₘ`, every unit is a power product of them up to
  constants (`mem_pow_units_inf`, `Mixed/NKUnitsInf`) — no certificate for the places is needed;
  geometric irreducibility of a curve with coefficients in `Fₘ[t]` comes from an Eisenstein
  certificate at a separable common factor (`eisCk`, `irreducible_map_of_eis`,
  `Mixed/NKEisGeo`); the exact part with logarithmic-derivative parameters in a rescaled basis
  (`exactWLE`, `exactWRVL`, `exactTLV`); **`nk_iffInfV`** (`Mixed/NKInfRV`): `∫ f` is elementary
  iff `f − τ(f)/n − ∑ cᵢ uᵢ′/uᵢ` is exact for some constants and `∫ τ(f)/n` is elementary. Example
  (`Mixed/NKInfRVExample`, `#guard`): `θ² = log² x + x`, unit `u₀ = −(θ + log x)²/x`:
  **`∫ √(log² x + x) dx` is not elementary**. Over an exponential level with a single place above
  `t = 0` the same holds (**`nk_iffETInfV`**, `Mixed/NKInfRVExp`; `unit_pow_expU_inf`,
  `nk_liouvilleEU_inf`, `Mixed/NKUnitsInfExp`; exact part `exactWREVL`/`exactTLEV` with the
  gauge at `0`); example (`Mixed/NKInfRVExpExample`): `θ² = e²ˣ + x eˣ`, unit
  `u₀ = −4 (θ + eˣ + x/2)²/x²`, **`∫ √(e²ˣ + x eˣ) dx` is not elementary**.
  **Completeness for curves split at infinity** (logarithmic level): when the leading polynomial
  `L(Z) = ∑ [aᵢ]_{(n−i)s} Zⁱ` has `n` distinct roots in `Fₘ` (`splitShapeC`), the values `A` at the
  places at infinity of the rescaled integral basis form an invertible matrix with `A′ = Λ A`
  (`split_gauge`, `Mixed/NKSplitGauge`: branches through the powers of `y/xˢ`, Vandermonde, a
  power-series inverse; `leadPoly_eq_prod`, `Mixed/NKSplitInf`), so the limit matrix is
  gauge-trivial over the code values; the solver accepts a runtime-checked gauge at infinity
  (`primSysVG`, `sysSpecAt_gauge`, `Mixed/SysPrimVG`), and `exactTLVG` answers for the gauge `Aᵀ`
  (`exactTLVG_exists`, `Mixed/NKExactTLVGExists`; the limit system is non-degenerate because the
  gauge trivializes it and `η` is not a derivative). **`nk_decidesInfVG`** (`Mixed/NKDecidesInfVG`):
  for such curves with an Eisenstein certificate (`eisCk`, above) and `n − 1` independent units, `elM` and a complete search over all codes
  (units, basis, shifts, gauge) decide `∫ ∑ bⱼ θʲ`. **The same completeness over an exponential
  level** (single place above `t = 0`): any coupled-system solver can be put behind a
  runtime-checked constant gauge (`gaugeSolver`, `gaugeSolver_spec`, `Mixed/SysGauge`: the gauged
  system `C A₀ C⁻¹ − q C′ C⁻¹`, `sysSol_gauge`, `gaugeA_inv`, limit `gaugeA_lim`); the exact-part
  tests take any solver meeting the specification (`exactWREVLS`, `exactTLEVS`), and with the
  gauged `expSysV` (`expSysVG`, `exactTLEVG`, `Mixed/NKExactTLEVG`) they answer for the gauge
  `Aᵀ` at infinity and the gauge of `exists_gauge0` at `0` (`split_gaugeE`, `exists_nkBasisEG`,
  `Mixed/NKSplitGaugeE`: above infinity `x′ = a′x` acts on the coefficient of `T⁰` as the
  coefficient derivation; `exactTLEVG_isSome`, `exactTLEVG_exists`); **`nk_iffETInfVG`**
  (`Mixed/NKInfRVExpG`) and **`nk_decidesETInfVG`** (`Mixed/NKDecidesETInfVG`): `elM` and a
  complete search (units, basis, shifts, both gauges) decide `∫ ∑ bⱼ θʲ`. **The data are
  computed** (`Mixed/NKSplitCand`, untrusted, re-checked by the kernel checks): branches at the
  places at infinity over the code field (`expandInfS`), units as kernels of the linear conditions
  `ord_{Pₖ} u ≥ cₖ` (`unitSearchS`, Gauss–Jordan over any code field `rrefO`), normalized to norm
  `1` (`uⁿ/N(u)`, so that `τ(u′/u) = 0`), logarithmic derivatives and the independence
  certificate (`splitUnits`), basis `θʲ/t^{⌊j d₀/n⌋}`, the Vandermonde gauge at infinity and the
  sorting permutation at `0` (`splitCandsL`, `splitCandsE`); `searchIVGP`/`searchETVGP` try them
  before enumerating (**`nk_decidesInfVGP`**, **`nk_decidesETInfVGP`**). Examples
  (`Mixed/NKSplitCandExamples`, `#guard`, nothing supplied by hand): the searches answer at
  bound `0` — **`∫ √(log² x + x) dx`** and **`∫ √(e²ˣ + x eˣ) dx`** are not elementary.
  **Ramified places at infinity** (a single slope `s'/e`, `gcd(s', e) = 1`, residual polynomial
  `∏ₖ (Zᵉ − γₖ)` with distinct `γₖ ∈ Fₘ`, `ramShapeC`): the leading values of the branches at a
  fractional slope (`leadPolyR_eq_prod`, `Mixed/NKRamLead`); roots with the same `e`-th power of
  their leading value are rotations `T ↦ ζT` of each other, so all functions have the same orders
  along them, and `n/e − 1` independent units span the units (`rot_class`, `cover_ram`,
  `mem_pow_units_cls`, `unitsSpan_ram`, `Mixed/NKRamUnits`; the Liouville-form theorems now take
  any `UnitsSpan`); `nk_iffInfVR`/`nk_iffETInfVR` (`Mixed/NKInfRVR`, `NKInfRVExpR`). Completeness:
  the basis is expanded in the monomials `θʲ/x^{⌈j s'/e⌉}` (bounded coefficients through a
  Vandermonde matrix in the distinct leading values, `bounded_ram`, `Mixed/NKRamExpand`; values at
  infinity invertible by normality, `ram_binf`); the jets `[T^{N'h}]` along one root per place give
  `T Z = Z′ − Z D` for a level-triangular `Z` (`tri_of_TZ`, `Mixed/NKRamAlg`), so a constant gauge
  (a level-graded Vandermonde matrix) makes the limit level-triangular with diagonal
  `(t/e) γₖ′/γₖ` (log) or `(t/e) γₖ′/γₖ − (R/e) a′` (exp) (`ram_gauge`, `ram_gaugeE`), and the jets
  make the log limit system non-degenerate (`nondeg_of_gauge'`); `exactTLVG_exists_ram`,
  `exactTLEVG_exists_ram` (`Mixed/NKRamExists`, `NKRamExistsE`); **`nk_decidesInfVR`**,
  **`nk_decidesETInfVR`** (`Mixed/NKDecidesInfVR`, `NKDecidesETInfVR`): with `n/e − 1` units the
  procedure decides. **Computed candidates** (`Mixed/NKRamCand`): the units come from the split
  subcurve `φ = θᵉ` when `P = M̃(θᵉ)` (`ramUnits`: `splitUnits` on `φ`, lifted), the basis `θʲ`
  with level shifts, and the level-graded Vandermonde gauge (`ramGaugeC`, `ramCandsL`,
  `ramCandsE`); **`nk_decidesInfVRP`**, **`nk_decidesETInfVRP`**. Examples
  (`Mixed/NKRamCandExamples`, `#guard`, about 1.5 minutes per search): **`∫ (log² x + x)^{1/4} dx`** and
  **`∫ (e²ˣ + x eˣ)^{1/4} dx`** are not elementary, while `∫ θ′` is found elementary. (A
  performance note: Lean's compiler eta-expands a definition whose value is a function, so
  `vecM`-style memoization inside such a definition recomputes on every access. Matrices that are
  accessed repeatedly are therefore passed as data (`matFn (matData …)`, `Mixed/SysPrimL`), which
  took this example from more than 28 minutes to under 2.)
  **Several places above `t = 0`** (exponential levels; previously a single totally ramified place
  was required, `nkShape0`): the logarithmic derivatives are regular above `t = 0`, so the logarithms
  of a Liouville form are S-units for `S` = the places at infinity and above `0`. For such units
  `N₀ ∑_∞ ord + N ∑_0 ord = 0` (`unit_sum_inf0`), and `x` with `m` independent S-units, `m + 2` the
  number of roots above infinity and `0`, span the S-units (`mem_pow_units_inf0`, Cramer step
  `pow_units_cramer`, `Mixed/NKUnitsInf0`); `nk_liouvilleEU_span0` (`Mixed/NKUnitsInfExp0`) needs no
  condition at `0`. Units are certified as `U/tʲ` with `U V ≡ tᵏ` and `g tᵏ + j a′ tᵏ ≡ U′ V`
  (`unitsC0`, so norm-`1` normalizations are allowed), independence by a generalized Wronskian
  (`indepWC`: positions and derivative orders with an inverse; `indepC` cannot certify more than
  `n − 1` units), `Mixed/NKUnits0Decide`; **`nk_iffETInf0`** (`Mixed/NKInf0Exp`). Completeness for
  a fibre `F(0, Y) = ∏ (Y − βₖ)` with distinct `βₖ ∈ Fₘ` (`split0C`): the Hensel branches above `0`
  and the Lagrange elements of the fibre give a gauge at `0` whose limit vanishes
  (`exists_gauge0_split`, `Mixed/NKExp0Split`), `exactTLEVG_exists0`; **`nk_decidesETInf0`**,
  `nk_decidesETInf0P` (`Mixed/NKDecidesETInf0`, `NKSplit0Cand`). Example (`Mixed/NKSplit0Examples`):
  `split0CandsA` finds the S-units (kernels of order conditions at infinity and along the Hensel
  branches above `0`, `unitSearch0S`, normalized to norm `1`), the logarithmic derivatives, the
  Wronskian certificate and both gauges — only the leading values `±1` and the fibre roots `±x` are
  given: **`∫ √(e²ˣ + x eˣ + x²) dx` is not elementary** (about 20 s), `∫ θ′` is found. Still
  open there: ramified or non-rational places above `0` among several. (The Wronskian
  certificate always exists when the units' logarithmic derivatives are independent:
  `nk_decidesETInf0PW`, see below.)
  **A ramified place at infinity with several places above `0`** (`Mixed/NKUnitsCls0`,
  `NKInf0ExpR`, `NKRamExistsE0`, `NKDecidesETInf0R`, `NKRam0Cand`): S-units are spanned when the
  roots above infinity and above `0` are covered by classes with equal orders (`mem_pow_units_cls0`,
  rows = class representatives, the last class forced by the product formula; `unitsSpan0_ram` with
  the rotation classes `cover_ram`); **`nk_iffETInf0R`**, `exactTLEVG_exists_ram0` (ramified gauge
  at infinity, Lagrange gauge at `0`), **`nk_decidesETInf0R`**, `nk_decidesETInf0RP`; `ram0Cands`
  finds the S-units for a single ramified place at infinity (`findUnit0R`: monomials of bounded
  order at infinity, Hensel branches above `0`, norm by the determinant of the multiplication
  matrix). Example (`Mixed/NKRam0Examples`, a few seconds): **`∫ √(x eˣ + 1) dx` is not
  elementary**, `∫ θ′` is found; with a base change (`nk_decidesETInf0RP_bc`, `Mixed/NKBC0R`,
  `NKBC0RExamples`, over `w² = x`): **`∫ √(x eˣ + x) dx` is not elementary**; and on a curve of
  genus `1`, where the S-unit comes from a `3`-torsion point (`θ² = t³ + w²`, the flexes
  `(0, ±w)`): **`∫ √(e³ˣ + x) dx` is not elementary** (seconds, `#guard`). (Square roots of
  odd degree in `eˣ` such as these are also within the scope of `keDecide`, which decides the torsion
  question by an oracle; the point of the `NK` route is that it applies to any `θⁿ + ∑ aᵢ θⁱ`, given
  the S-units. The split examples of even degree are not covered by `keDecide`.)
  **Non-rational places through a base change** (`Mixed/NKBC`): when the residual roots (`γₖ` at
  infinity, `βₖ` above `0`) are algebraic over the base `F₀`, changing the base curve to one whose
  function field contains them (`MTower.base_change`, as for `kzDecide_bc_correct`) makes the places
  rational; `bc_decides` transfers any decision over the new tower (translated codes) to the
  original integral along the algebraic extension, giving **`nk_decidesETInf0P_bc`**,
  `nk_decidesETInfVGP_bc`, `nk_decidesInfVGP_bc`, `nk_decidesETInfVRP_bc`, `nk_decidesInfVRP_bc`.
  Example: `θ² = x e²ˣ + eˣ` has leading values `±√x` at infinity; over `w² = x` the search answers in
  seconds (`#guard`): **`∫ √(x e²ˣ + eˣ) dx` is not elementary**, `∫ θ′` is found. Example (`Mixed/NKBCExamples`):
  `θ² = e²ˣ + x eˣ + x` has a single place above `t = 0` with residue field `ℚ(x)(√x)`; over the base
  `w² = x` all certificates are checked by `#guard` and the S-units are found; the search
  (about 10 minutes, run by `#eval`, documented in the file) answers `some false`:
  **`∫ √(e²ˣ + x eˣ + x) dx` is not elementary**. This covers residue fields generated over `F₀`;
  residue fields that are algebraic over `Fₘ` but not over `F₀` (for `m > 0`) are not covered.
  **Practicality beyond the first level:** all examples above live at the first level over `ℚ(x)`.
  At higher levels (e.g. `θ² = t₁² + t₀t₁ + t₀²` with `t₀ = eˣ`, `t₁ = e^{t₀}`) the candidate
  generators find the units (about 3 minutes, with normalized arithmetic in the expansions), but
  the logarithmic derivatives and the search did not finish within 20 minutes: nested fractions of
  codes swell without normalization and are expensive to normalize. A representation with cleared
  denominators would be needed; the theorems themselves are stated for any level.
  **Independence certificates are no longer inputs.** `indepC gls J H` is now the generalized
  Wronskian `indepWC gls J D H` whose derivative orders `D` are the entries of `J` after the first
  `k = #gls` (`J` of length `k`: the plain minor, so all earlier certificates are unchanged).
  **Wronskian certificates exist** (`exists_wronsk`, `indepWC_exists_of_logs`,
  `Mixed/NKWronskExists`: the columns `((gᵢⱼ)^{(d)})ᵢ` span, else a minimal-support relation
  normalizes to a constant one) whenever the logarithmic derivatives `gᵢ` are linearly independent
  over the constants of the code field modulo `Fₘ₊₁`. Hence `nk_decidesInfVGPW`,
  `nk_decidesETInfVGPW`, `nk_decidesInfVRPW`, `nk_decidesETInfVRPW`, `nk_decidesETInf0PW`,
  `nk_decidesETInf0RPW` (`Mixed/NKWronskDecide`) take only `unitsC`/`unitsC0`-certified units with
  that independence (a mathematical hypothesis; the search finds the certificate). **Multiplicative
  independence suffices** (`Mixed/NKMultLin`, `Mixed/NKDecidesPM`): the constants among the code
  values are rational (`codeVals_const_rat`: at the base a constant `W(x, y)/Q(x)` with
  `deg_y W < n` is a constant polynomial by the minimality of the curve equation, and over each
  level `P(t)/Q(t)` constant forces `P = cQ` by transcendence), so a relation `∑ cᵢ uᵢ′/uᵢ = f ∈
  Fₘ₊₁` is rational, has `f = 0` by the trace (`trace_kill`: the rows have zero trace, `s₀ = n`),
  and clears to `∏ uᵢ^{aᵢ}` constant (`rat_logDeriv_rel`); hence `hli_of_mult` (`unitsC`) and
  `hli_of_mult0` (the S-units `uᵢ t^{−jᵢ}` of `unitsC0`), and the decisions
  `nk_decidesInfVGPM`, `nk_decidesETInfVGPM`, `nk_decidesInfVRPM`, `nk_decidesETInfVRPM`,
  `nk_decidesETInf0PM`, `nk_decidesETInf0RPM` assume only certified units that are
  multiplicatively independent modulo the constants. Still not formalized: that the units
  themselves exist (full rank of the S-unit group — otherwise this is the non-torsion case), and
  the analogue for `indepCN` over `ℚ(α)` (`NKInfRN`).
  Still open for non-constant coefficients: curves *without* enough units (a
  non-torsion question for the places at infinity, or the residue approach), places at infinity
  with residue fields larger than `Fₘ` not generated by elements algebraic over `F₀` (several
  slopes are decided: `nk_decidesInfVMR`, `nk_decidesETInfVMR`, `nk_decidesETInf0MR`, and with
  `nk_decidesInfVMRPM`, `nk_decidesETInfVMRPM`, `nk_decidesETInf0MRPM` assuming only certified
  multiplicatively independent units). In all these searches
  the enumeration is only the fallback that makes the procedure complete; computed candidates are
  tried first (above for split curves; `searchTRP`/`nk_decidesTRP` with the basis normal at
  infinity `nkTc` for a single place), and a candidate generator that provably always succeeds is
  not formalized (`Mixed/NKDecidesTRExamples`: on `θ³ + tθ = t²` over `log x` the search
  answers at bound `0`: `∫ θ dx` has no exact part, `∫ θ′ = θ`).

* **Exponential levels** (`Mixed/SysExp`, `expSysC_sound`, `expSysC_complete`): `t = exp a`, for
  `A₀` vanishing at `t = 0` and `deg A₀ < deg q`, `q(0) ≠ 0` (checked): the special place `t = 0` is
  bounded by the right-hand side (`sys_den_zero`, using that `z′ + j a′ z = 0` has no nonzero
  solution), the degree by `sys_deg_exp`, and the stages one level down are diagonal Risch
  equations solved componentwise (`vecRde_spec`). Examples: `Mixed/SysExpExamples`.

* **Exact part over non-Kummer extensions of a logarithm** (`Mixed/NKExact`, `exactC_correct`): for
  `θ` a root of any monic `P(t, Y)` over a primitive level (powers of `θ` independent), `exactC`
  decides whether `f = ∑ fⱼ θʲ` has an antiderivative `∑ Yᵢ θⁱ` in `Fₘ(t)(θ)`: `θ′` from a Bezout
  identity for `P, P_Y`, the derivation matrix of the power basis, and `primSysC`. Example
  (`Mixed/NKExactExamples`): `θ³ − θ − log x = 0`, `∫ θ′ = θ` found, `∫ θ` proved not in the field.
  The same over an exponential level (`exactCE`, `exactCE_correct`), within the regime of
  `expSysC`, and with a rational upper triangular limit `a′Λ` at infinity (`exactCT`,
  `exactCT_correct`, over `expSysT`: special degrees from the diagonal of `Λ`, `sys_deg_tri`;
  triangular systems one level down by back-substitution, `triSys_spec`; rational exponents,
  `hom_rat`). Example: `θ³ − θ − eˣ = 0`, `∫ θ′ = θ` found, `∫ θ` proved not in `ℚ(x, eˣ, θ)`.
  At `t = 0` the matrix may have a rational triangular limit `a′Λ₀` without positive integer
  diagonal entries (`zeroOK`, `sys_den_zero_tri`: a pole of order `e` at `t = 0` forces
  `Λ₀ᵢᵢ = e`). Example: `θ³ − θ² − eˣ = 0` (ramified above `t = 0`, `Λ₀` with diagonal
  `0, 1/2, 0`): `∫ θ′ = θ` found, `∫ θ` proved not in `ℚ(x, eˣ, θ)`.
* **Separate denominators** (`Mixed/NKExactG`, `exactG`, `exactG_correct`): one correctness proof
  for any system solver meeting `SolverSpec` (instances `primSpec`, `expSpec`, `expTSpec`), with
  the derivation matrix cleared by its own denominators `q` and the integrand by `h`, so that
  multiple poles of `f` at places where the matrix is regular no longer make the indicial norm
  vanish. Example (`Mixed/NKExactGExamples`): over `θ³ − θ − log x`, `1/log² x` proved to have no
  antiderivative in `ℚ(x, log x, θ)`, `(1/log x)′` found exact.
* **Any basis** (`Mixed/NKExactW`, `exactW_correct`; `Mixed/NKExactT2`, `exactT`, `exactT_correct`):
  the exact test in a basis `w = T θ` (`T` and `T⁻¹` supplied as codes, both products checked;
  derivation matrix `(T′ + T M) T⁻¹`). With an integral basis the double poles with singular
  leading matrix of the power basis at singular points of the curve disappear. Example
  (`Mixed/NKExactT2Examples`): `θ² + t θ − t³ = 0` (singular at `t = 0`), basis `(1, θ/t)`:
  `∫ θ′ = θ` found, `∫ θ` proved not in `ℚ(x, log x, θ)` (the power basis gives `none`).
* Integer-root bounds are refined to the actual natural roots below the Cauchy bound
  (`maxRootLE`), which keeps the loops short.

* **Full decision for non-Kummer `θ` over a logarithmic level, single place at infinity**
  (`Mixed/NKLog`, `Mixed/NKLogDecide`, `nk_iff`, `nk_decides`): `θⁿ + ∑ aᵢ(t) θⁱ = 0` with
  `deg a₀ = d`, `gcd(n, d) = 1`, `n deg aᵢ < d (n − i)` (`nkShape`), and `f = ∑ bⱼ(t) θʲ`
  (polynomial coordinates, so no finite poles). Then `∫ f` is elementary iff `f − τ(f)/n` is exact
  in `Fₘ(t)(θ)` (`exactC`) and `τ(f)/n ∈ Fₘ(t)` has an elementary integral (`elM`), where `τ` is a
  trace functional supplied as codes `s` and checked by `traceC` (`s₀ = n`, `∑ⱼ Mᵢⱼ sⱼ = sᵢ′`).
  The proof: the root orders above infinity (`root_order_inf`), the weighted order of `W(x, y)`
  is branch-independent (`eval_order_inf`), the curve is irreducible over any constant field
  (`irr_of_weights`), units without finite zeros are constants (`mem_const_of_unit_inf`), so the
  logarithms of a Liouville form lie in `Fₘ` (`logs_in_base_inf`, `nk_liouville`), and the
  trace splits off the log part (`trace_split`). Example (`Mixed/NKLogExamples`; `#guard` evaluations of `nkShape`, `traceC` and `exactC … = some false`, the Boolean hypotheses of `nk_iff` — the theorem is not instantiated, the file has no theorem):
  `θ³ − θ − log x = 0`, **`∫ θ` is not elementary**; `∫ 1` passes the exact test.
* **Residue-free finite poles** (`Mixed/NKLogRes`, `nk_iffR`, `nk_decidesR`): `f = ∑ bⱼ(t) θʲ / D(t)`
  with `D` squarefree and a certificate `Bᵏ ≡ U D mod P` (`resCert`, checked), so that `B`
  vanishes at every point above a root of `D` and `f dx` has no pole there. Along each branch the
  integrand then has order `≥ 1 − N` (`logs_zero_branchR`), the logarithms are still constants
  (`logs_in_base_infR`), and the same criterion holds with `exactG` for the exact part. Example
  (`Mixed/NKLogResExamples`; `#guard` evaluations of `squarefreeCheck`, `resCert` and `exactG … = some false`, the Boolean hypotheses of `nk_iffR`, which is not instantiated): over `θ³ − θ − log x`, **`∫ (θ² − (3/2) log x · θ − 2/3)/(27 log² x − 4)
  dx` is not elementary** (poles at the ramified places, `k = 2`).
* **Non-zero residues with a logarithm certificate** (`Mixed/NKLogCert`, `nk_iffC`): given
  `(uⱼ, cⱼ)` (`uⱼ ∈ Fₘ₊₁[θ]`, `cⱼ ∈ ℚ`) with `f − g − ∑ cⱼ uⱼ′/uⱼ ≡ 0 mod P` (`logCert`, with
  `uⱼ′/uⱼ` computed from `θ′` and a Bezout inverse) and `g` residue-free (`resCert`), `∫ f` is
  elementary iff `∫ g` is, decided as above — in both directions. Example
  (`Mixed/NKLogCertExamples`; `#guard` evaluations of `resCert`, `logCert` and `exactG … = some false`, the Boolean hypotheses of `nk_iffC`, which is not instantiated): **`∫ (θ + θ′/θ)` is not elementary** over `θ³ − θ − log x`. The
  certificate is exactly a torsion witness for the residue divisors; when none is supplied (or
  none exists, the non-torsion case) the answer is still open.
  **Irrational residues** (`Mixed/NKLogCertN`, `nk_iffCN`): the coefficients may lie in a number
  field `ℚ(α)` (`α` a root of a monic `μ ∈ ℤ[X]`; `nk_iffCN'` needs no root among the constants:
  it passes to the splitting field of `μ`, a finite extension, via `exists_lift` and
  `hasElementaryIntegral_finite_iff`) and the logarithms
  are `N`-codes `∑ αᵏ Aₖ(θ)` (`logCertN`: inverses modulo `P` with coefficients in `Fₘ₊₁`, the
  logarithmic derivatives `logDerChkN`, and the identity as an `N`-code modulo `μ` and `P`).
  Example (`Mixed/NKLogCertNExamples`; `#guard` evaluations of `logCertN`, `resCert` and `exactG … = some false`, the Boolean hypotheses of `nk_iffCN`, which is not instantiated): over `θ³ − θ − log x`, with `α = √2`, `u = θ ∓ α`,
  **`∫ (θ + 4θ′/(θ² − 2))` is not elementary** (residues `±√2`).
  **Found automatically** (`Mixed/NKSearchN`, untrusted, checked by `logCertN`): the search
  runs over `N`-codes (`nOps`: number-field arithmetic over any code field, inverse by Gaussian
  elimination), splits the residues into their `αᵏ`-coordinates and searches one Riemann–Roch
  element per coordinate (`findCertN`). Example (`Mixed/NKSearchNExamples`): on
  `θ² = t³ + t + 19/2`, `t = log x`, `f = θ + √2 (u₁′/u₁ − u₂′/u₂)` (tangent lines over `ℚ(√2)`,
  residues `±2√2, ±√2`) — given only `f` and the fibres over the poles, the certificate is found
  and the checks of `nk_iffCN'` pass (one `#guard`, about 3 min; the theorem is not instantiated): **`∫ f` is not elementary** by `nk_iffCN'`.
* **Automatic certificates** (`Mixed/NKSearch`, untrusted search, output checked by `logCert`,
  `resCert`): Newton branches at the `Fₘ`-rational points above the poles (`branchSer`), the
  residues (`resAt`, required rational), and the minimal-weight element of the Riemann–Roch space
  with the prescribed orders (`searchW`, Gaussian elimination over codes) give `(u, c)` and the
  residue-free `g`. Example (`Mixed/NKSearchExamples`): for `θ + 2θ′/θ − ½(θ−1)′/(θ−1)` the search
  finds `c = ½`, `div u = 4(0,0) − (0,1) − 3∞`, and the checks of `nk_iffC` pass (`#guard`; the theorem is not instantiated), so `∫ f` is not elementary, with no
  certificate given by hand. Limits: poles at unramified points over `Fₘ` or `Fₘ ⊗ N` (given as hints),
  residues in `ℚ` (`findCert`) or a number field `N` (`findCertN`), and torsion divisors
  (non-torsion still undecided).
* **The trace test** (`Elementary/TraceDeriv`, `Mixed/NKTrace`, `nk_trace_nec`, `nk_trace_decides`):
  for a finite extension of differential fields in characteristic `0`, `Tr(z′) = Tr(z)′` and
  `Tr(u′/u) = N(u)′/N(u)` (`trace_deriv`, `trace_logDeriv`, via embeddings into `K̄`), and
  `Tr(θⁱ)` is computed in the power basis (`PowerBasis.trace_gen_pow`, codes `traceCodes`). Hence
  for **any** `f = ∑ fⱼ θʲ` (any poles and residues): if `∫ f` is elementary so is `∫ Tr(f)/n`, and
  `elM` proving the latter non-elementary proves `∫ f` non-elementary. Example
  (`Mixed/NKTraceExamples`; `#guard` evaluations of `traceCodes` and of `elM … 3 = some false` at the one bound 3; no theorem is instantiated — the conclusion is by `nk_trace_nec` and `elM_sound`, both examples): **`∫ θ²/(log x − x) dx` is not elementary** over `θ³ − θ − log x`
  (non-zero residues, no certificate). The test holds at logarithmic and exponential levels
  alike: over `θ³ − θ − eˣ`, **`∫ x θ²/(eˣ − 1) dx` is not elementary**.
* **Non-torsion residue divisors** (`Mixed/NKTorsion`, `Mixed/NKNonTors`, `nk_not_elementary`):
  for a Liouville form `f = v′ + ∑ dⱼ wⱼ′/wⱼ` on the curve over `Fₘ` and a good place, the residue
  fixes the orders: `∑ dⱼ ord wⱼ = ρ` (`sum_ord_eq_res`). Projecting by a `ℚ`-linear
  `Λ : Fₘ → ℚ` gives a function `γ = ∏ wⱼ^{M Λ(dⱼ)}` (times powers of `t − αⱼ`)
  with `div γ ≥ M Γ − M c ∞ₓ` whenever `Γⱼₖ = s Λ(ρⱼₖ) + eⱼ` (`divGEU_of_liouville`). Simple poles
  are expanded along unramified branches (`embG_simple_pole`: `(B/D)₋₁ = B(α, y₀)/D′(α)`). The
  non-torsion certificates over a computable field `F` embedded in the constants
  (`not_torsion_of_cert_map`) then refute every Liouville form. The theorem covers curves defined
  over `ℚ` at a logarithmic level with one place at infinity, integrands `η B(t, θ)/∏(t − αⱼ)`
  (`B` over `ℚ`, `αⱼ` and the fibres `yⱼₖ` in `F`), residues `ρⱼₖ ∈ F` (possibly irrational) and
  any `ℚ`-linear `λ : F → ℚ` (extended to `Λ` along `F → Fₘ`, `exists_proj`). Example
  (`Mixed/NKNonTorsExample`, every check `decide +kernel`): over `θ² = t(t + 27)(t − 48)`,
  `t = log x`, **`∫ θ/(72 x (log x + 24)) dx` is not elementary** (an elliptic integral of the third
  kind; `P = (−24, 72)` has infinite order, certified over `ℚ(i)` at the primes `13` and `193`).
* **Residue divisors at any places** (`Mixed/NKTorsionP`, `Mixed/NKNonTorsP`,
  `nk_not_elementary_P`, `nk_not_elementary_TW`): the same with poles at arbitrary, possibly
  ramified, places above the roots of `D` — the degree argument at infinity along Puiseux roots
  (`order_inf_of_places`), simple poles along `x = α + Tᴺ` (`embG_pole_N`: residue
  `N B(α, y(0))/D′(α)`), `divGE_of_liouville`, and the place certificates of
  `not_torsion_places_map`. These are exactly the certificates of the automatic constant-curve
  pipeline (`emitCurveQ` on `∫ B/D dt`), so non-elementarity proofs over a logarithm are produced
  without hand work. Example (`Mixed/NKRamExample`, certificates from `emitCurveQ` over
  `ℚ[γ]/(γ² + 1296)`, all `decide +kernel`): over `θ² = t(t + 27)(t − 48)`, `t = log x`,
  **`∫ (θ/(72(log x + 24)) + 1/log x) dx/x` is not elementary** (one pole at the ramified place
  `(0, 0)`).
* **Non-Kummer `θ` over an exponential level** (`Mixed/NKExp0`, `Mixed/NKExpLog`,
  `Mixed/NKExpDecide`, `nk_iffE`, `nk_decidesE`): `t = exp(a)`, `θⁿ + ∑ aᵢ(t) θⁱ = 0` with a single
  place above `t = ∞` (`nkShape`) and a single place above `t = 0` (`nkShape0`: `ord₀ a₀ = d₀`,
  `gcd(n, d₀) = 1`, `n ord₀ aᵢ > d₀(n − i)`), `f = ∑ bⱼ(t) θʲ`. Above `0` every branch gives the same
  weighted order (`eval_order_zero`), so a unit of a Liouville form is `c tᵏ` up to an `n`-th power
  (`unit_pow_exp`) and its logarithmic derivative lies in `Fₘ` (`nk_liouvilleE`): `f` is
  elementary iff `f − τ(f)/n` is exact (`exactG` with the exponential solver `expSysT`) and
  `τ(f)/n` is (`elM`). Example (`Mixed/NKExpExamples`; `#guard` evaluations of `certC`, `nkShape`, `nkShape0`, `traceC` and `exactG … = some false`, resp. `exactT … = some false` for the second example — the Boolean hypotheses of `nk_iffE`, `nk_iffET`, which are not instantiated): **`∫ (eˣ + e²ˣ)^{1/3} dx` is not
  elementary** (genus `1`). Any basis `w = Tc θ` may be used (`exactT`, `nk_iffET`,
  `nk_decidesET`); with a basis normal at infinity the degree bound holds, and the limit at
  `t = 0` need only be triangular after a permutation (`sys_den_zero_perm`, `zeroOK`). Example: on
  the non-Kummer curve `θ³ + eˣθ = eˣ + e²ˣ`, in the basis `(1, θ²/t, θ)`, **`∫ θ dx` is not
  elementary** and `∫ θ′ = θ` is found. The basis normal at infinity is computed (`nkTc`, `nkTi`:
  `θ^{π r}/t^{⌊π(r) d/n⌋}`, ordered by the fractional weights). The same holds at logarithmic levels
  (`Mixed/NKLogDecideT`, `nk_iffT`, `nk_decidesT`): on `θ³ + (log x)θ = (log x)²` the power basis
  gives `none` while in the normal basis `exactT` answers `some false`, so that by `nk_iffT` **`∫ θ dx` is not elementary** (`Mixed/NKLogTExamples`; `#guard` evaluations of `nkShape`, `traceC`, `exactT`; the theorem is not instantiated).
  At `t = 0` any rational limit with rational eigenvalues is accepted: `zeroOK` tries the
  permutations, then a rational similarity `C Λ₀ C⁻¹` (upper triangular, found by the untrusted
  `triCQ`: characteristic polynomial by Faddeev–LeVerrier, invariant flag by nullspaces; checked;
  `sys_den_zero_sim`). At infinity, `exactTA` (`Mixed/NKExpAuto`, `nk_iffETA`) computes the limit
  matrix, triangularizes it over `ℚ` and retries in the basis `C w` (example
  `Mixed/NKExpAutoExamples`). At finite poles, `exactTS` (`Mixed/NKShear`, `nk_iffTS`, `nk_iffETS`)
  searches the shearings `wᵢ ↦ wᵢ/gᵏ` (the elementary steps of Moser reduction) by the repeated part
  and the linear factors of the matrix denominator: on `θ² + tθ = t³` over `log x` it finds the
  integral basis `(1, θ/t)` from the power basis (`Mixed/NKShearExamples`). `exactTI`
  (`Mixed/NKIntBasis`, decisions `nk_iffTI`, `nk_iffETI`) computes an integral basis normalized at
  infinity (Trager, `autoIntBasis` from Puiseux certificates at the rational singular points;
  untrusted, inverted by Gauss–Jordan and checked by `exactT`): on
  `θ² + (t + 2)θ + 1 + t − t³` the power basis gives `none` and shearing finds nothing (search
  stopped after 25 minutes), while the basis `(1, (θ + 1)/t)` answers (`Mixed/NKIntBasisExamples`).
  Irrational singular points are handled with rational codes (`finIntBasis`): at an irreducible
  factor `p` with `p² ∣ disc`, combinations `∑ cⱼ(t) Bⱼ/(D p)` (`deg cⱼ < deg p`) are made integral
  along the branches at one root of `p` over `ℚ[X]/(p)`; example `(θ + t)² = (t² − 2)²(2t + 3)`
  (basis `(1, (θ + t)/(t² − 2))`, power basis `none`).
  Still `none`:
  irrational eigenvalues, and cases needing non-linear shearing factors or several reduction steps
  beyond the search.
* **Finite poles over an exponential level** (`Mixed/NKExpRes`): residue-free poles
  (`nk_iffRE`, `nk_decidesRE`, certificate `resCert`) and non-zero residues with a logarithm
  certificate (`nk_iffCE`, `logCert`), as at logarithmic levels. Examples
  (`Mixed/NKExpResExamples`; `#guard` evaluations of `resCert`, `logCert`, `nkShape`, `nkShape0`, `traceC` and `exactG … = some false`, the Boolean hypotheses of `nk_iffRE`, `nk_iffCE`, which are not instantiated): **`∫ (eˣ + e²ˣ)^{1/3}/(eˣ + 1) dx`** and **`∫ (θ + θ′/θ) dx`**
  (`θ³ = eˣ + e²ˣ`) are not elementary.
* **Curves depending on `x`** (`Mixed/NKNonTorsRF`, `nk_not_elementary_RF`): the certificates may
  be over `F = N(x)` (`RatFuncC N`, `N` a number field embedded in the constants), so the curve
  `θⁿ + ∑ aᵢ(x, t) θⁱ` need not be defined over the constants (non-isotrivial curves). The
  realization `psiN : N(x) → L` sends the translated codes `trRF q` to their values
  (`psiN_trRF`); the reductions modulo `p` of `N(x)` send `x` to a transcendental `p`-adic integer
  (`rfFns_exists`). Covered: towers over the line `y = x`, level `0`, constant unramified pole
  points, rational residues. The certificates over `ℚ(i)(x)` are expensive to compute (the global
  certificate of an elliptic curve with degree-`8` coefficients takes about 20 minutes by
  `#eval`); a kernel-checked example is not yet in the build.

* **Two places at infinity** (`Mixed/NKInf2`, `Mixed/NKInf2Log`, `Mixed/NKInf2Decide`): for a
  constant, geometrically irreducible curve `θⁿ + ∑ aᵢ(t) θⁱ = 0` over a logarithmic level with
  two places `P₁, P₂` at infinity, a unit at the finite places has divisor `a(P₁ − P₂)` (degree
  `0`); if `P₁ − P₂` is non-torsion, units are constants, the logarithms of a Liouville form lie in
  the base and the decision is that of a single place (`nk_iff2`, `nk_decides2`: `∫ f` elementary
  iff `f − τ(f)/n` is exact and `∫ τ(f)/n` is elementary; the constants must contain the field `F`
  of the certificate, `ιC : F →+* Cc` — there is no descent to smaller constants, here and in
  the variants below). The non-torsion of `P₁ − P₂` is
  certified on the inverted curve `x′ = 1/x`, `y′ = y x′ᵏ` (`mobCurve`), where both places lie
  above `x′ = 0` (`TwoPlaceCertP`: a `PlaceCert` with one fibre and two places, `Γ = (g + m₀e₁)P₁ +
  (m₀e₂ − h)P₂`, checked by `not_torsion_places_map`). The proof (`mem_const_of_unit_two`): the
  unit and its inverse are integral over `C[1/x′]` (`orderTop_nonneg_of_inv_integral`), so they
  have order `0` off `x′ = 0`; the orders above `x′ = 0` sum to `0` (`fibre_sum_zero`, norm
  argument) and are constant on places (`order_rCC_place`, rotations of one Puiseux
  representative); a non-zero order vector is proportional to `Γ − cΓ N`, giving `γ = uᵃ x′^{M cΓ}`
  with `div γ ≥ M Γ − M cΓ ∞′` (contradiction); then `u` is algebraic over `C`
  (`algebraic_of_regularG`) and constant by geometric irreducibility (`mem_const_of_alg_geo`).
  The two charts agree on branches (`embG_mob`). Example (`Mixed/NKInf2Example`): `θ² = t (1 +
  25t)(1 − 2t)(1 − 50t)`, `t = log x` (inverted: `y′² = (x′ + 25)(x′ − 2)(x′ − 50)`, the point
  `(0, 50)` of infinite order; certificates over `ℚ(i)` at `13`, `17`, kernel-checked):
  `not_elementary` proves `∫ θ dx` not elementary over algebraically closed constants
  (`[IsAlgClosed Cc]`, which gives `ℚ(i) → Cc`), with the `exactC` answer `some false` as a
  hypothesis checked by `#guard` (its kernel evaluation exceeds 30 GB). The same holds over an
  exponential level with a single place above `t = 0` (`Mixed/NKInf2Exp`: `unit_pow_exp2`,
  `nk_liouvilleE2`; `Mixed/NKInf2ExpDecide`: `nk_iffET2`, `nk_decidesET2`); example
  `Mixed/NKInf2ExpExample`: `∫ √(eˣ(1 + 25eˣ)(1 − 2eˣ)(1 − 50eˣ)) dx` is not elementary (`not_elementary`, over algebraically closed constants).
  **A torsion difference** (`Mixed/NKInf2Unit`, `NKInf2UnitLog`, `NKInf2UnitDecide`): given a
  non-constant unit `u₀ = ∑ Uⱼ θʲ` with polynomial inverse (`unitC`), every unit is `c u₀^{b/a}`
  (`mem_pow_unit`: orders along the roots above `x′ = 0` are constant on the two places and sum to
  `0`, so one vanishing order forces all, `fibre_orders_zero_of_one`); the log part is
  `κ u₀′/u₀ + ℓ` (`nk_liouville_unit`), and, when `τ(u₀′/u₀) = 0` (checked), `∫ f` is elementary iff
  `f − τ(f)/n − c u₀′/u₀` is exact for some constant `c` and `∫ τ(f)/n` is elementary (`nk_iff2U`);
  the parametric exactness test is `exactC2` (`exactC2_correct`: the coupled system with the two
  right-hand sides `f, g`). `u₀′/u₀` is certified without gcds (`logDerChk`: `θ′` and `1/P_θ` given,
  unnormalized code arithmetic, so the kernel checks stay cheap). Example
  (`Mixed/NKInf2UnitExample`): `θ² = t² + t`, `u₀ = θ + t + 1/2`: `∫ √(log²x + log x) dx` is not
  elementary (`not_elementary`, over algebraically closed constants; `exactC2` answer by `#guard`). Over an exponential level with a single place above
  `t = 0` (`Mixed/NKInf2UnitExp`: `unit_pow_exp2U`, `nk_liouvilleE2U`;
  `Mixed/NKInf2UnitExpDecide`: `nk_iffET2U`, with the parametric `exactT2` in any basis,
  `Mixed/NKExactW2`, `Mixed/NKExactT2P`); example `Mixed/NKInf2UnitExpExample`:
  **`∫ √(e²ˣ + eˣ) dx` is elementary** (`elementary`; the logarithm is the unit `u₀`).
* **Any number `r` of places at infinity with `r − 1` independent units** (`Mixed/NKInfRDecide`,
  `Mixed/NKInfRLog`, `Mixed/NKInfRUnitExp`, `Mixed/NKInfRExp`): when the `r` places lie in one
  fibre of the inverted curve (`RPlaceDataP`, checked) and units `u₁, …, u_{r−1}` are given
  (`unitsC`: inverses, `uᵢ′/uᵢ` by `logDerChk`, `τ(uᵢ′/uᵢ) = 0`) that are multiplicatively
  independent modulo `Fₘ` (`indepC`: a right inverse of the `(j ≥ 1)`-coordinate minor of the
  `uᵢ′/uᵢ`, unnormalized code arithmetic; `indepC_sound`), every unit is `c ∏ uᵢ^{aᵢ}` up to a
  power (`mem_pow_units`), the log part is `∑ κᵢ uᵢ′/uᵢ + ℓ` (`nk_liouville_units`,
  `nk_liouvilleEU`), and `∫ f` is elementary iff `f − τ(f)/n − ∑ cᵢ uᵢ′/uᵢ` is exact for some
  constants and `∫ τ(f)/n` is elementary (`nk_iffInf` at a logarithmic level, `nk_iffETInf` over an
  exponential level with a single place above `t = 0`). The exactness test with several parameters
  is `exactWL` / `exactTL` (`Mixed/NKExactWL`, `Mixed/NKExactTL`, any solver with a `SolverSpec`);
  the trace check `traceW` uses the `θ′` certificate (the gcd-based `traceC` exceeds 14 GB in the
  kernel for cubics). Examples, for `θ³ + t θ² − t = 0` (`θ = 1/s`, `t = 1/(s³ − s)`, three
  places at infinity, units `1 ∓ θ`): over `t = log x`, **`∫ θ dx` is not elementary**
  (`Mixed/NKInfRExample`); over `t = eˣ`, **`∫ θ dx` is elementary** (`Mixed/NKInfRExpExample`).
  The `exactTL` answers enter as hypotheses checked by `#guard` (too costly for the kernel); both theorems are over algebraically closed constants (`[IsAlgClosed Cc]`).
  **Units over a number field** (`Computable/NCodes`, `Mixed/NKUnitN`, `Mixed/NKInf2N`): when the
  places at infinity are Galois-conjugate (e.g. `θ ≈ ±i t`), no non-constant unit has rational
  coefficients. A unit `u = ∑ αᵏ Aₖ` (`α` a root of a monic `μ ∈ ℤ[X]`, codes `Aₖ` over `ℚ`;
  arithmetic in `ℚ(α)` by convolution and reduction modulo `μ` by structural recursion) is
  certified by `unitCN` (`u v ≡ 1`), `logDerChkN` (`u′ = (∑ αᵏ gₖ) u`, `gₖ` over `ℚ`) and `ncC`
  (a coordinate of `∑ αᵏ gₖ` is invertible, so `u ∉ Fₘ`), all valid at every root of `μ`.
  `nk_iff2N`, when the constants contain `deg μ` distinct roots of `μ` (`αs`, `hαinj`, `hαμ`) and the field of the place data (`ιC`): `∫ f` is elementary iff `f − τ(f)/n − ∑ₖ cₖ gₖ` is exact for some constants and
  `∫ τ(f)/n` is elementary (`⇐`: each `gₖ` is a constant combination of the logarithmic
  derivatives of the conjugate units, by inverting a Vandermonde matrix, `gk_eq_sum`; `⇒`:
  `cₖ = κ αᵏ`). Example (`Mixed/NKInf2NExample`): **`∫ √(1 − log²x)/x dx` is elementary**
  (`elementary`, over algebraically closed constants, the `exactTL` answer a hypothesis; `u = log x + i√(1 − log²x)`, the arcsine of `log x`). Over an exponential level
  with a single place above `t = 0`: `nk_iffET2N` (`Mixed/NKInf2NExp`); example
  (`Mixed/NKInf2NExpExample`): **`∫ √(eˣ − e²ˣ) dx` is elementary** (`u = 1 − 2eˣ + 2i√(eˣ − e²ˣ)`).
  For `r` places with `r − 1` units over `ℚ(α)` (`Mixed/NKInfRN`: `unitsRNC`, the independence
  certificate `indepCN` — a right inverse over `ℚ(α)` of a minor of the coordinates — and
  `nk_iffRN`, exactness against all components `gᵢₖ`); example (`Mixed/NKInfRNExample`):
  `θ³ − t θ² − t = 0` over `t = log x` has places at infinity `s = 0, ±i` (`θ = 1/s`), rational
  units of rank `1` only, and the independent units `1 ∓ iθ`: **`∫ θ dx` is not elementary** (`not_elementary`, over algebraically closed constants, the `exactTL` answer a hypothesis).
  Over an exponential level (`Mixed/NKInfRNExp`, `nk_iffETRN`); example
  (`Mixed/NKInfRNExpExample`): the same curve over `t = eˣ`, **`∫ θ dx` is elementary**
  (`θ dx = d(1/s − 2 arctan s)`).
  **The units are found automatically** (`Mixed/NKUnitFind`, untrusted, every output re-checked
  by the theorems' checks): a unit with divisor `∑ c_π P_π` supported at infinity is a non-zero
  solution of the linear conditions `ord_π u ≥ c_π` along the Puiseux branches of the inverted
  curve (degree `0` forces the exact divisor and no finite zero); `autoInfUnits` produces the
  units `P_i − P_{r−1}` and their inverses over `ℚ(α)`, the components of their logarithmic
  derivatives, the independence certificate (Gauss–Jordan over `ℚ(α)(x, t)`), the trace codes and
  the place certificate. Examples (`Mixed/NKUnitFindExamples`): all the certificates of the
  three-place curves `θ³ ∓ t θ² − t` (over `ℚ` and `ℚ(i)`) are regenerated and pass the checks.
  Not covered: the search is bounded (multiples and degrees), so it is a practical procedure, not
  proved to find units whenever they exist (they are certificates; in genus `0` they always exist), the case where the
  classes of the places at infinity have rank `< r − 1` with no units supplied (Mordell–Weil
  relations), non-constant (`x`-dependent) curves.

Not done yet: for supplied bases (`exactT`), matrices whose limits at `t = 0` or at infinity are
not rational triangular (non-rational or non-triangularizable in the given basis, or `Λ₀` with
positive integer diagonal entries) — for constant curves the search `searchTRE` avoids this
(`nk_decidesTRE`); and multiple factors `p²∣q` of the matrix denominator where the leading
matrix is singular mod `p` (then the indicial norm vanishes identically; this needs Moser
reduction, or a better basis: `exactT` with an integral basis supplied). Multiple factors with an
invertible leading matrix are handled: `sys_den_pole` then
gives `p ∣ det A₀`, a contradiction, so the pole order is that of the right-hand side (checked:
`Y′ + Y/t² = 1/x + 1/t` over `t = log x` returns the solution `Y = t`) (these need
systems one level down or Moser/Barkatou reduction; the solvers answer `none`); the log part for
non-Kummer `θ` with several places at infinity without a full set of supplied units, or over exponential levels beyond single places
above `0` and `∞` (`nk_iffE`, `nk_iffRE`, `nk_iffCE`); with finite poles
of non-zero residue, only the two sides with certificates are done (a logarithm certificate:
`nk_iffC`; a non-torsion certificate for a curve over `ℚ` with unramified `F`-rational poles:
`nk_not_elementary`, at any places: `nk_not_elementary_P`); poles at
points not rational over a computable `F`, and the completeness of the torsion test (a curve over
a function field: specialization) are open. Examples (`Mixed/SysPrimExamples`, `#guard`, seconds each): `Y′ = 1`,
`Y′ + Y/(x log x) = 2/x` (solution `log x`, homogeneous `1/log x`), and the coupled system
`Y₁′ + Y₂/(x log x) = 1/x`, `Y₂′ = 1/x` (solution `(0, log x)`).

## Where completeness stands

**The target** (section "The completeness theorem"): one total function on all elementary
expressions, answering *not elementary* or *elementary, and here it is*, with one theorem. Every
Lean function terminates, so "total" means here: **no `none`** — the function returns a `Bool`
and the theorem is an iff in every realization.

**What is proved today, in one statement** (`Mixed/Complete.lean`, 2026-11-29). The input type

    inductive Uni.Problem
      | uni (e : UE)                       -- x, ℚ, +, ·, −, ⁻¹, root, exp, log, atan
      | trig (e : TE)                      -- the same with sin x, cos x
      | curve (F : BPoly ℚ) (e : EE)       -- rational in x, y with F(x, y) = 0

has a decidable class `Problem.cls : Problem → Bool` and a total decision

    Problem.decideClass : (p : Problem) → p.cls = true → Bool

with **`Problem.decideClass_spec`**: for every differential field `E` over its constants `Kc`
(any universe, characteristic zero) and every value `v` of `p` in `E` (`Problem.Model`: `x′ = 1`,
the nodes realized by their equations — `θⁿ = a`, `θ′ = a′θ`, `θ′ = a′/a`, `θ′ = a′/(1 + a²)` —,
`S′ = C`, `C′ = −S`, `S² + C² = 1` for `sin x`, `cos x`, `y` a root of `F(x, ·)`, and `E` generated
over `Kc` by `x` and these values),

    p.decideClass h = true ↔ HasElementaryIntegral v.

Standard axioms only. No bound, no certificate, no search argument (`Problem.run_total`: the
underlying `Option Bool` function answers on the class). Nothing new about integration is proved
there: it is the assembly of the total pieces below, each class being *"the reading checks pass and
the read expression is in `uClass`"* — a check on the input, not a run of the integrator.

| sub-class (`Problem.cls`) | reading | theorems assembled | example |
|---|---|---|---|
| `uClass e` | none | `uDecide_spec`, `uDecide_total` (`Mixed/Unified.lean`) | `exp(x²)`, `x^x`, `log log x`, `1/√(x³+1)`, `eˣ/√(x³+1)`, `√(x²+1) √(x²+2)` |
| `clsE0 e` | `e = g(eˣ)`, decided as `g(v)/v` | `uDecideE0_spec` | `√(eˣ+1)`, `∛(eˣ+1)` |
| `clsL0 e` | `e = g(log x)/x`, decided as `g(u)` | `uDecideL0_spec` | `√(log x)/x`, `1/(x √(log³ x + 1))` |
| `clsA0 e` | `e = g(atan x)/(1+x²)` | `uDecideA0_spec` | `log(atan x)/(1+x²)`, `exp(atan x)/(1+x²)` |
| `clsL e` | `u = log x` (derivation `x d/dx`) | `uDecideL_spec` | `√(log x)`, `x ∛(log x)`, `1/(1 + ∛(log x))` |
| `clsInv e` | `s = 1/(x − r)`, `r` a rational root of the radicand | `uDecideInv_spec` | `∛(x²(x+1))`, `⁴√(x(x−1)³)` |
| `clsR2 e` | `ʲ¹√a`, `ʲ²√a` as powers of `ʲ¹ʲ²√a` | `uDecideR2_spec` | `∛x + ⁴√x`, `√(x³+1) ∛(x³+1)` |
| `clsHalf e` (trig) | `u = tan(x/2)` | `hDecideG_spec` with `uDecide` | `1/(2 + cos x)`, `log(2 + cos x)`, `√(sin x)`, `exp(sin x)` |
| `clsTan e` (trig) | `t = tan x` | `tDecTanG_spec` with `uDecide` | `√(tan x)`, `√(1 + sin² x)`, `1/(1 + ∛(tan x))` |
| `clsCurve F e` | none; `F` certified geometrically irreducible (`curveCertC`) | `algDecide_spec`, `algTotal` (`Mixed/CurveGeneral.lean`) | `1/y` on `y² = x³ + 1`, `y` on `y³ − 3y = x` |

`uClass` itself (`uAuto` reads the certificate from the nodes) is: rational functions; towers of
`exp`/`log` over `ℚ(x)` with algebraically independent nodes (`frontOK`, the total integrator
`integrateTF`); one root of a squarefree polynomial, of `c qᵏ`, or of a rational function; one
root of a squarefree polynomial with an independent `exp`/`log` tower over it (`radTower`,
`integrateKum`); two roots, one of a linear polynomial; two square roots of polynomials
(`biquadT`); three or more square roots of polynomials (`multiT`).

**Measured** on `tests/integrals.txt` (612 vectors; `Problem.cls` evaluated on the parsed input,
`ClassEval.lean`): **351 in the class** (`uClass` 256, `clsHalf` 23, `clsL0` 18, `clsL` 10,
`clsInv` 10, `clsCurve` 8, `clsA0` 8, `clsE0` 7, `clsTan` 6, `clsR2` 5); 261 outside it. `rtb --nocert` answers 580: 348 of them inside the class, the other 232 come from
deciders that are correct whenever they answer but have no totality theorem (below); 21 are
outside every decider and 8 time out at 60 s (three of these are *inside* the class —
`⁸√(x⁸+1)`, `∛((x²+1)/(x−1))` and a multiple — where the total integrator `integrateKum` is
correct but too slow without a certificate).

### The map of the input language of `rtb`

**Total (Bool, iff in every realization):** the class above. Over its own types also the tower
deciders `Tower.integrate3_decides` (used by `rtb` for two generators over `ℚ(x)`, `Tower3Spec`),
`Tower.NestM.NestMTower.nestX_decides` (used by `rtb` only inside the conic deciders,
`Algebraic/Genus0Auto.lean`) and `Tower.MixN.MixTower.mixN_decides` (library only: no route of
`rtb` uses it); none of the three is reached through `integrateTF`, whose theorems are
`integrateTF_some`, `integrateTF_none` (`Mixed/FrontTotal.lean`); `exprDecide_spec` (`Mixed/FrontDecideTotal.lean`, contained
in `uClass` for `UE` inputs), `kumDecideTotal_spec` (one radical with a tower, contained in
`radTower`).

**Partial (`Option Bool`, every answer correct, no totality theorem):**

| class | decider (theorem) | example | what is missing for totality |
|---|---|---|---|
| algebraic constants (`√2`, `i`, `ⁿ√c` as nodes) | `uDecide0` (`uDecide0_spec`, every universe) | `1/(x²+√2)`, `√2·exp(x²)`, `exp(√2 x)/x` | a class `cls0` with `(uRun0 c e).isSome` on it: by unfolding for `expK`/`expExpK` when `kⁿ − c` is irreducible (`Kron.irredQ`), the tower certificates `Tower3Spec.certs`, `expIndZNF` and `polyK` being decidable checks. When `kⁿ − c` is reducible the answers on the factors may differ — then the answer genuinely depends on which root realizes the node, and `none` is the right answer |
| `atan` other than `g(atan x)/(1+x²)` | `uDecide0` (`atanPrim`, `prim2`, `expPrim`) | `atan x`, `x atan x`, `atan² x`, `eˣ atan x`, `log x atan x` | as above (`runAtan`, `runPrim2`, `runExpPrim` are total when their certificates pass) |
| `sin`, `cos` with `x` or `exp`, or of a polynomial | `tDecide`, `tDecideEP`, `tDecideKL`, `runTrig` (through `exp(i b)`, `i` an algebraic constant) | `x sin x`, `sin x/x`, `eˣ sin x`, `sin(x²)`, `sin(log x)` | totality of `uDecide0` on the read expression (item above) |
| asin/acos (primitive over the conic `y² = 1 − x²`) | `conDecide` | `asin x`, `log(x + √(1−x²))` | a class for `runCon` |
| exact derivatives, sums of logarithmic derivatives, `a xᵏ u` | `epDecide`, `ldDecide`, `exDecide`, `tDecideLD`, `tDecideEX` | `eˣ·e^{x+1}`, `√x + ∛(x+1) + ⁵√(x+2)` | these answer *elementary* only; their complement is not decided |
| hyperexponential `exp(q t + p(x))` over a primitive `t` | `hexpDecide` | | a class for its run |
| constants `cˣ` | `ratioDecide`, `prodDecideL` (conditional on `LogRel`, `LogRelGS` — Hermite–Lindemann, Gelfond–Schneider; proved for the real logarithms from Schanuel's theorem, `Uni.logRel_real`, `Uni.logRelGS_real`), `prodDecideG` | `2ˣ 3ˣ/x` | the transcendence hypotheses |
| dependent exponentials `exp(k b)` | the `pow` route (`pRun_spec`, `uRun_spec`): the tool reads `exp(k b)` as `exp(b)ᵏ` | `exp(2x)/(eˣ+1)`, `sinh x/x` | a theorem relating the realizations: in the `Realizes` semantics `exp(2x)` is any solution of `θ′ = 2θ`, i.e. `c·exp(x)²` for a constant `c`, and the answer can depend on `c` (`(exp(2x) − exp(x)²)/x` is `0` under the reading, not elementary for `c ≠ 1`); the function semantics `FrontSem` (`ExpLog`, `normalizeS`) is the right one and is not yet the semantics of `UE` |
| several radicals through a substitution | `uDecideSg`, `uDecideProd`, `uDecideEuler`, `covDecide` (cover data from tool code), `tDecideRt`, `tDecideRtN`, `sqDecideX` | `√(x²+1) + ⁴√(x²+1)`, `cbrt(x²(x²+1))` with a certificate | classes as for `clsInv`; for `covDecide`, the cover must be computed by library code |
| roots over a transcendental level | the certificates `rootTower`, `sqrtTower`, `sqrtTowerP`, `rootTowerX` (`UCert.cls = false`) | `x √(eˣ+1)`, `√(eˣ+x)`, `∛(x+eˣ)`, `√(log x + x)/(log x − 1)` | **eventual answers**: `∀ e, clsRT e → ∃ N, (uRun (.rootTower n a N) e).isSome` (proved in the library for the underlying deciders on their tower types — `kr_decided`, `kx_decided`, `kxDecideNC_decides`, `frontSqrtPAuto_decides` — but not stated for `uRun` on `UE`); with it `Nat.find` gives the total function as `front_terminates` did for `integrateTF` |

**No decider:**

| class | example |
|---|---|
| nested radicals | `√(x + √(x²+1))`, `log x √(x + √x)` |
| several radicals of different radicands, not all square roots, not one linear | `√(x³+1) ∛(x²+1)` |
| radicands with factors of different multiplicities and no rational branch point (without tool certificates) | `∛(x²(x²+1))`, `∛(x(x²+1)²)` |
| `atan` of a non-rational argument, nested | `atan(eˣ)`, `atan(atan x)` |
| exponentials or logarithms on a curve given by its equation | `eˣ y where y² = x³+1` (the library has `integrateTc` over such towers; `algTotal` requires no node) |
| `sin`, `cos` under a radical with `x`, mixed exp/sin denominators (time) | `x √(1 + sin(x²))`, `1/(eˣ + sin x)` (60 s) |

### The missing lemmas, as statements

1. **Roots over a tower, total.** For the class `clsRT` of `uRun (.rootTowerX …)` without the
   search bound (`a` compiling to a squarefree polynomial of degree prime to `n` in the top
   generator): `∃ N, (runRootTowerX useP n a pls gss N e).isSome = true`, with `pls`, `gss`
   (poles, residue fields) computed by library code. Then
   `decideRT e h := (runRootTowerX … (Nat.find (ex e h)) e).get _` is total and correct by
   `runRootTowerX_spec`.
   *Done without poles* (`Mixed/CompleteRoot.lean`): not through `runRootTowerX`, whose bound
   reaches only `elM` (the components run `krDecide`/`kyDecide` with fixed primes, bound 30 and
   residues 2, while the eventual-answer theorems are about `krDecideL`/`kyDecideL`), but through a
   new runner whose search argument controls every bound: `frontRootNP_total`,
   `runRootNP_total`, `decideNP` by `Nat.find` with `decideNP_spec`, and the class extended
   (`Problem.clsR`, `Problem.decideClassR_spec`): 357 of 612 vectors (351 before), e.g.
   `x√(eˣ+1)`, `∛(x+eˣ)`, `1/√(e²ˣ−1)`. *Remaining*: over an exponential with poles, the
   completeness of `kyDecideL` in the Mordell–Weil case and a computable choice of the residue
   fields `(M, zN, gs)`. *Narrowed since*: the relation branch (`kyDecideRL`, `ky_rel_neg`,
   `ky_decided_rel`) answers when a relation holds; for cube roots of a quadratic with rational
   data (`ky3OK`) the independence certificate **`kyIndep3`** (Néron–Tate heights over `ℚ` on
   the Jacobian `Y² = X³ + B`; the complex multiplication `[ζ](X, Y) = (ζX, Y)` reduces a relation
   to `3(NU + αe₀) = 3(NV + βe₀) = 0` for rational points, `cm_key`) is sound and complete
   (`kyIndep3_sound`, `kyIndep3_complete`, `Mixed/KYIndep3*.lean`, Abel's theorem for
   `y³ = quadratic` in `Mixed/Abel3Sum.lean`), and `ky_decided_rel3` leaves the exception only
   when `ky3OK` fails (`n = 4, 6`, `deg A ≠ 2`, or data outside `ℚ`, `ℚ·ζʲ`). For a rational pole `c` with `A(c)` not a cube the mathematical step is proved (`Mixed/Ell3Twist.lean`, `twist_indep`: the class is independent of the fibre over `t = 0` as soon as the rational point `(a₂d, d(a₂²c + a₂a₁/2))` of the cubic twist `Y² = X³ + B d²`, `d = A(c)`, is not torsion; `Mixed/Ell3Abel.lean`, `abel3_points`: Abel's theorem for points with any coordinates; `Mixed/Ell3CMSub.lean`, `cm_key_sub`: `cm_key` over any field without `ζ`); the certificate **`kyIndep3T`** (`Mixed/KYIndep3T.lean`, `kyIndep3T_sound`) and the decision **`kyDecideRC3T`** (`MTower.kyDecideRC3T_correct`: `kyDecideRC3`, then the twist branch, which answers only *not elementary*) run it for one rational pole `c` with `A(c)` not a cube and `A(0)` a non-zero cube, over a field `N` that contains `ζ` and `∛A(c)` (`Mixed/Ell3TwistGlue.lean`, `twist_glue`, `twistRel_sound`). Library only: the tool's cube-root route works over the fixed field `ℚ(ζ)` and does not build `N`. *Done since*: over a logarithm with poles, **`MTower.kv_decided`**
   (`Mixed/KVDecides.lean`), and the class with simple poles (`Mixed/CompleteRootP.lean`,
   `Problem.decideClassRP_spec`; over an exponential when `krZ` excludes the Mordell–Weil
   case, the residue field chosen by the search and checked completely by `fieldOK`,
   `fieldOK_of_monic`); components with `gcd(j, n) > 1` by restriction to `F_{m+1}(θ^g)`
   (`MTower.exists_restrict`, `MTower.root_reduce`, `Mixed/RootRestrict.lean`; `kr_decidedG`,
   `kv_decidedG`, `ky_decidedG`, `Problem.decideClassRG_spec` in `Mixed/CompleteRootG.lean`:
   every composite index over an exponential, `x·⁴√(eˣ+1)²`, `⁶√(eˣ+1)³`). Dependent nodes
   (missing lemma 3) under the function semantics `RealizesF` (`Realizes` plus `ExpRel`:
   `m·a = n·b ⇒ (exp a)^m = (exp b)^n`, and `RootRel`: the roots of one radicand are powers of
   one root, both true of the real functions on an interval): `normDep_spec`,
   `Problem.decideClassD_spec` (`Mixed/CompleteDep.lean`), 390 of 634 vectors.
2. **Algebraic constants.** `uRun0_total : cls0 c e = true → (uRun0 c e).isSome = true` for
   `cls0` the conjunction of the checks of each run (an unfolding, as `uRun_total`), with `uAuto0`
   choosing the single factor `kⁿ − c` when `Kron.irredQ (powSubC n c)`; this brings `atan`, two
   primitives, and all of `tDecide` (sines and cosines through `exp(i b)`) into the class.
   *Done* (`Mixed/Complete0.lean`): `cls0`, the conjunction of one check per run (each stops
   before the `Bool` decision; `…_isSome`), **`uRun0_total`**, `uDecide0_total`, `tDecide_total`
   (with `trigChk`, the check of `runTrigG`), the type `Problem0` (`.of p`, and `.trigB b e` for
   sines and cosines of `b`), **`Problem0.decideClass_spec`** in every universe, and
   `Problem0.decideClass_spec_univ` (on the old class). 498 of 617 vectors in the
   class (351 before; 79 by `uClass0`: `atan x`, `2ˣ/x`, `1/(x²+√2)`, `x^√2`; 68 by `tClass0`:
   `x sin x`, `sin(log x)`, `1/(eˣ + sin x)`). Left: `kⁿ − c` reducible (excluded by design: the
   answer can depend on the root), several algebraic constants (`2ˣ sin x`: a field
   `ℚ(λ, i)`), and a theorem identifying `Problem.Model (.trig e)` with the model of
   `.trigB x e`.
3. **Dependent nodes.** A verified normalization in the `Realizes` semantics: either restrict
   `Realizes` to the function semantics (`exp(a + b) = exp a · exp b`, as `FrontSem.ExpLog`), or
   state the answer for every value of the new constants (`exp(2x) = c · exp(x)²`).
4. **Algebraic functions in general.** A verified reading of an expression with several
   algebraic nodes as one curve `F(x, y) = 0` plus `e'(x, y)` (primitive element, minimal
   polynomial by elimination, checked), so that `clsCurve` applies; then nested and mixed
   radicals reduce to `algDecide` — and to `elM` over the curve once `algTotal` accepts
   `exp`/`log` nodes (a raw-to-`MTower` realization theorem over a `HasBase` curve, the
   analogue of `integrateKum_none_nat`).

**So, today:** the Lean program that the user asked for exists on the class `Problem.cls`: it
terminates with *elementary* or *not elementary*, and `decideClass_spec` certifies the answer in
every realization. Outside the class it answers `none` (or a partial decider answers, correctly).
The claim "the implementation of RLB is 100 % complete" is not a theorem of the library: items 1–4
are the distance, item 4 being the largest.

## The completeness theorem: target and distance

**Target.** One total Lean function `integrate` on a Lean type of elementary expressions, and one
theorem: for every expression `e` and every realization of `e` in a differential field generated
by `x` and the transcendental and algebraic nodes of `e`, `integrate e` terminates with

* `notElementary`, and then `⟦e⟧` has no elementary integral, or
* `elementary F`, and then `⟦F⟧′ = ⟦e⟧`.

No bound argument, no `none`, no unverified reading of the input. The test files and the `rtb`
tool are a way to find which piece of theory to add next; the certificate is this theorem.

**One total function with one iff, on a class** (`Mixed/FrontDecideTotal.lean`, 2026-11-28).
`Base` is the line or a radical curve `yⁿ = p(x)`; `Base.ok` is a decidable check (over the
line `frontOK`; over a radical curve `kumOK` — `n ≥ 1`, `p` squarefree of positive degree — and
`frontOKc`: the tower of `e` is certified independent). `exprDecide c0 cs b e h : Bool` is the
total integrator `integrateTF` over the line and `kumDecideTotal` (certificates, then the total
integrator `integrateKum`) over a radical curve. **`exprDecide_spec`**: in every realization
of the tower of `e` over the base generating its field,
`exprDecide … = true ↔` the value of `e` has an elementary integral. So for expressions in
`x`, at most one radical of a squarefree polynomial, `exp` and `log`, with independent nodes,
the first half of the target holds as stated: a total function, no bound, no `none`, an iff.
What separates it from the target: the antiderivative is returned by `integrateTF` /
`integrateKum` (`integrateTF_some`, `integrateKum_some`) but not by the certificates; the
hypotheses `Base.ok` (items 1 and 2 below); the front of `rtb` (item 4); and the running time
of `integrateKum` when no certificate applies.

**What already has this form, up to hypotheses.** `Curves.MT.Front.front_decided`
(`Mixed/FrontExpr.lean`): for an expression in `x`, `y`, `exp`, `log` over a base curve, for every
realization `MTower` generated by its tower, `frontDecide e N` answers for all large `N` and the
answer is the iff; `frontIntegrateF_valid` gives the antiderivative. Its hypotheses are exactly
the distance to the target on this class:

1. **`certC … = true`**: the nodes of `e` are algebraically independent (each logarithm is new,
   no rational relation among the exponents). A dependent node must be eliminated first — the
   Risch structure theorem as a verified rewriting. This brings in (a) new constants
   (`log(2x) = log x + κ`: the answer can depend on `κ`, so the statement is about realizations in
   which the new constants are independent transcendentals, and the deciders must work over
   `ℚ(κ₁, …)` and over number fields at every height, not only at heights ≤ 3 as the generic
   towers `Tower.integrate3` do today), and (b) algebraic nodes (`exp(log(x)/2) = √x`), i.e. the
   next item.
   **New constants, done for the towers over the line of height ≤ 3**
   (`Elementary/ConstDescent.lean` and the files listed under "From the canonical tower to any
   differential field" below, 2026-11-27): by the descent of constants the decisions
   `decideExp`, `decidePrim`, `decideExpExp`, `decide3` hold in every differential field
   generated by the generators and *any* constants, so a constant such as `κ` or `i` in the
   field of the integrand does not change the answer.
   **Dependent exponentials, done** (`Mixed/FrontSem.lean`, 2026-11-27). The semantics is by
   functions: `ExpLog L` is a pair of maps `exp, log : L → L` with `(exp a)′ = a′ exp a`,
   `exp a ≠ 0`, `(log a)′ = a′/a`, and `evF X x e` the value of `e` by recursion on `e`
   (`integrateTF_none_sem`, `integrateTF_some_sem`: the total integrator is about `evF`). When
   `exp` is additive, `normalizeS` (`exp(a + b) = exp a exp b`, `exp(n a) = (exp a)ⁿ`, rational
   factors extracted by `scal`, one generator `exp(u/D)` for the rational multiples of `u`)
   preserves the value (`evF_normalizeS`), hence `integrateS_none`, `integrateS_some`: the
   integrator applied to `normalizeS e` decides `e`. `rtb` uses it (`exp(2x) + exp(x)`, `cosh x`,
   `exp(x/2)/(1 + exp(x))`, `sinh(x)/x`). No law is assumed on `log`: `log(a b) = log a + log b`,
   `log(exp a) = a` hold up to additive constants only (assuming them together with
   `exp(log a) = a` is contradictory: `2 log(−1) = log 1 = 0`), so the logarithmic rewritings of
   the tool stay unverified and are exactly the "new constants" case (a).
2. **Algebraic functions over a transcendental level, in general** (first item of *Not done*):
   decided today for the shapes listed there (Kummer radicals with poles, the Mordell–Weil case,
   non-Kummer with torsion data), not for an arbitrary algebraic extension of an arbitrary level.
3. **For all large `N` instead of a total function** — *closed over the line (2026-11-27)*.
   `MTower.exists_line` (`Mixed/MTCanon.lean`): a realization of every height exists over the
   line `y = −c₀(x)`, generating its field, with no hypothesis on the tower — the base is `ℚ(x)`,
   each step is the monomial extension `L(t)` with the derivative prescribed by the kind
   (`MTower.exists_succ`), and the constant field of the realization is the field of constants of
   the result, whatever it is. Hence `front_terminates`: for every expression passing the
   decidable check `frontOK` the front end answers at some bound, and
   **`Front.integrateT` / `Front.integrateTF`** (`Mixed/FrontTotal.lean`) are total functions
   with no bound argument: `none` is "not elementary" in every realization (`integrateTF_none`),
   `some w` a valid antiderivative witness in every realization (`integrateTF_some`).
   `integrateLine e = none` means exactly `frontOK e = false`. Standard axioms. `rtb` uses
   `integrateTF` for expressions in `x`, `exp`, `log` and marks these answers `[certified]`;
   `scripts/bench.sh` counts them.
   **Over radical curves** (`Mixed/FrontTotalCurve.lean`, 2026-11-27). The only fact about the
   line used above is that a realization of height `0` exists. `HasBase Fc` states it for a curve
   `Fc`; `MTower.exists_of_base`, `front_terminates_c`, `integrateTc` are the same development
   for any monic curve with a base. **`hasBase_kumC`**: the curves `yⁿ = p(x)`, `p ∈ ℚ[x]`
   squarefree of positive degree, have a base — the field is `ℚ(x)[y]/(yⁿ − p)` with the
   derivation extending `d/dx`, over its own constants `C`; `yⁿ − p` stays irreducible over `C[x]`
   by Eisenstein at a simple factor of `p`, so it is a curve over `C`. Hence **`integrateKum`**:
   a total integrator for expressions in `x`, `ⁿ√p`, `exp`, `log` with an independent tower
   (`integrateKum_none`, `integrateKum_some`), used by `rtb` for exponentials and logarithms over
   such a radical (`exp(x) √(x³+1)`, `log(x)/√(x³+1)`). Still to do: curves that are not of this
   form (a base needs the constants of the function field, i.e. geometric irreducibility), and
   radicands that are not squarefree.
   **Fast and from the expression tree** (`Mixed/KumFast.lean`): `kumFast n p e` compiles `e`
   (`comp`), reduces it modulo the curve to `(W₀ + W₁ y + ⋯)/Q`, rewrites each term as `B yʲ/pᵏ`
   (checked by `Q·B = Wⱼ pᵏ`) and applies the residue-free decider `superFront`.
   `kumFast_spec` is the same statement as `integrateKum_none/_some` (every realization of the
   curve generating its field), so the canonical form is inside the theorem; `decideKum` /
   `decideKum_spec` combine the two into a total decision that takes milliseconds on the
   residue-free class (`(3x²+1)/√(x³+x+1)`: 0.08 s, against more than 30 s through the general
   curve decision).
   **Poles, over number fields** (`Mixed/KumPoles.lean`, `Algebraic/SupMobFrontIota.lean`). The
   front ends `hypPtsFront`, `hypMobFront`, `supPtsFrontC`, `supMobFrontA` work over a number
   field `ℚ[γ]/(M)`; their specifications assumed algebraically closed constants, but only to
   embed that field (`…_specI`: the embedding as a hypothesis). `MTower.exists_nf` pushes a
   realization into the finite extension `L(γ)`: `γ` is a constant, `L(γ)` is generated by `x, y`
   over its constants, and elementary integrability is unchanged because the extension is finite
   (`hasElementaryIntegral_elementary_iff`). `kumData` gives `⟦e⟧ = ∑ⱼ Aⱼ/D · yʲ` in lowest terms
   (`kumData_val`, the reduction checked by multiplication), and `kum_transfer` yields
   `kumHypPts_spec`, `kumHypMob_spec`, `kumSupPts_spec`, `kumSupMob_spec`: the same statement
   as `kumFast_spec`, in every realization, with no hypothesis on the constants. The number
   field and the point of the Möbius transformation are still found by tool code, but they are
   parameters of a theorem that holds for every value of them.
   **Conics** (`Mixed/KumConic.lean`): `kumConic` / `kumConic_spec`, the genus-zero decider
   `conicDecide` on the data of the tree.
   **Strict mode.** `rtb --total` (`totalPE`) uses only functions whose theorem speaks of the
   input tree: `integrateTF`, `normalizeS`, `kumFast`, `kumConic`, the four number-field front
   ends, `integrateKum`. `scripts/bench-total.sh` counts what it answers; the difference with
   `scripts/bench.sh` is the list of routes still to be brought under one theorem.
   **Stated without the compiled tower** (`Mixed/FrontNatural.lean`): `integrateTF_none_nat`,
   `integrateTF_some_nat`. The hypothesis is a differential field `L`, `x` with `x′ = 1`, and for
   each node of `e` an element `ts i` with `(ts i)′ = ⟦a⟧′ · ts i`, `ts i ≠ 0` for a node `exp a`
   and `(ts i)′ = ⟦a⟧′/⟦a⟧` for a node `log a`, `L` being generated over its constants by `x` and
   the `ts i`; the conclusion is about `⟦e⟧` (`evN`, the evaluation of the expression itself).
   `natTower` builds the realization from these data. The decidable check `nodesOK e` (each
   argument compiles and refers to earlier nodes) is run by `rtb`; it holds on every vector of
   the test file.
   **Conics with a rational point** (2026-11-27): `Tower.Genus0Auto.conicDecide`
   (`Algebraic/Genus0Front.lean`) is a sound decider (`Option Bool`, no totality theorem) for
   `u(x) + v(x) y`, `y² = q(x)` of degree `1` or `2`: it answers when `conicParams` finds a rational
   parametrisation (a rational root of `q`, a rational square leading coefficient, or a rational
   point with `x₀ = ±n/m`, `n ≤ 20`, `m ≤ 6`), and `none` otherwise, also on some conics with a
   rational point; `conicDecide_spec`: every answer is the iff, the substitution
   being inside the theorem (`genus0_root_decides`, `genus0_pt_decides`, `genus0_sq_decides`).
   `rtb` answers these integrands by it; the antiderivative it prints afterwards still comes from
   its own substitution and is a display. `conicDecide1` / `conicDecide1_spec`: the same with one
   exponential or logarithm on top of the conic (`exp(√x)`, `log(x + √(x²+1))`, `√x eˣ`), total
   up to the certificate of the tower.
4. **The front of `rtb`**: the parser, the rewriting of radicals, the canonical forms and every
   substitution (rationalising substitutions, `u = xᵏ`, `u = exp(q x)`, `u = tan(q x/2)`, the
   reading of `sin`, `cos`, `atan`, `asin`) are unverified code in `CLI/Parse.lean`. Each must
   become a theorem relating the realizations of the input expression to those of the expression
   handed to a decider (`hasElementaryIntegral_rescale_iff` is the tool for changes of variable).
5. **Antiderivatives.** `frontIntegrateF_valid`, `baseCurve_explicit`, the `…W_valid` theorems
   give verified antiderivatives on their classes; the displays `supPtsShow`, `supMobShow`,
   `primShow` of `rtb` are not theorems, and several routes return the decision only.
   **Checked candidates** (`Mixed/KumAnti.lean`, 2026-11-27): on a radical curve `yⁿ = p(x)` a
   candidate `v + ∑ cᵢ log uᵢ` (`v`, `uᵢ` expressions in `x`, `y`; `cᵢ ∈ ℚ`) is differentiated
   symbolically (`dE`, `y′ = y p′/(n p)`) and `v′ + ∑ cᵢ uᵢ′/uᵢ − e = 0` is tested by the normal
   form of the compiled expression (`zeroE`). `antiCheck_spec`: if the test passes then
   `⟦e⟧ = ⟦v⟧′ + ∑ cᵢ ⟦uᵢ⟧′/⟦uᵢ⟧` in every realization, with `⟦uᵢ⟧ ≠ 0`; `antiCheck_elementary`:
   hence `∫ e` is elementary. The candidate can come from anywhere — `rtb` feeds it the pieces
   of the residue-free class and, on conics and radicals of linear polynomials (also after
   `u = xᵏ`), the integral of the rationalised integrand with `u` replaced by its expression in
   `x, y` (`conicCand`) — because the theorem is about the check: this is "elementary, and here
   it is" without verifying the substitution. Example: `rtb '1/(x sqrt(x^3+1))'` prints
   `(1/3)*log(-1 + y) + (-1/3)*log(1 + y)` with `[certified antiderivative: antiCheck_spec]`.
   **Algebraic constants** (`Elementary/RootSum.lean`, `Mixed/KumRootSum.lean`): the integral
   of a rational function has terms `∑_{s(a)=0} r(a)/s′(a) · log(U − a)`. Their derivative is
   `U′ r(U)/s(U)`, an expression over `ℚ`, so the check stays over `ℚ` (`antiCheckR`).
   `partial_fractions` (from Lagrange interpolation) and `hasElementaryIntegral_rootSum`: for
   `s` squarefree, `deg r < deg s` and `s(w) ≠ 0`, `w′ r(w)/s(w)` is the derivative of that sum
   over the splitting field of `s`, a finite extension in which the roots are constants.
   `antiCheckR_elementary` is the resulting theorem. With it every integrand on a conic with a
   rational parametrisation, or in `x` and `ⁿ√(bx + c)`, gets a certified antiderivative
   (`1/√(1−x²)`: 24 ms; `1/((x−2)(x−3)(x+5)√(x+1))`: 30 ms, where the total integrator with its
   witness needs more than 30 s), up to a size bound on the candidate.
   **Any tower with a computable model** (`Mixed/GenAnti.lean`, `Mixed/MonoModels.lean`).
   `gCheck` is the same check written once for an arbitrary model `M : CField α L O` of a
   differential field: the derivative of the candidate is computed by `O.deriv` and compared
   with the integrand by `O.isZero`, both correct by the axioms of `CField`
   (`gCheck_spec`, `gCheck_elementary`). Models are stacked with `CField.monomialVia` (a
   generator `t`, `t′ = w(t)`, transcendental over the level below) and `CField.algVia` (a
   radical): `trigMod` is `ℚ(x)(u)`, `u = tan(x/2)`, `u′ = (1 + u²)/2`, with
   `sin kx`, `cos kx` as elements of it (no `i`) — `trig_spec`, `trig_elementary`;
   `mono1_elementary` is `ℚ(x)(t)` for any `w` (`atan_elementary`: `θ′ = 1/(1 + x²)`);
   `rad1_elementary` is `ℚ(x)(t)(y)`, `yⁿ = c(x, t)` (`√(eˣ + 1)`, `∛(log x)`). The hypotheses
   on the field are the differential equations of the generators and their transcendence
   (resp. degree) over the level below. `rtb` builds candidates for these classes (integration
   by parts in `x`, rational integration in `u`, the conic candidates after `u = eˣ` or
   `u = log x`) and prints the answer only when the check passes:
   `∫√(eˣ+1) dx = 2y + log(y − 1) − log(y + 1)` (24 ms), `∫x sin x dx = −x cos x + sin x`,
   `∫atan(x)/x² dx`.
   **One theorem for all towers** (`Mixed/TowerAnti.lean`). `CLev` is the computable
   description of a tower (codes, operations, atoms); `cBase` is `ℚ(x)` and `cPrim` (`arctan g`
   or `log g`), `cExp`, `cTan`, `cRad`, `cConst` add a generator defined by an expression in
   the previous ones. `Lev L c` is a realization in a differential field; `baseLev`, `Lev.prim`,
   `Lev.exp`, `Lev.tan`, `Lev.rad`, `Lev.const` build it from the differential equation of the
   new generator and its transcendence (degree, for a radical) over the level below.
   `Lev.spec`, `Lev.elementary`: in every realization a candidate passing `gCheck` is an
   antiderivative. `rtb` uses it for `asin`, `acos`, `asinh`, `acosh` and their powers and
   products with polynomials (`ℚ(x)(y)(θ)`, by parts from the top power of `θ`, the constants
   of integration chosen so that each step stays algebraic), and for polynomials times
   `e^{ax} cos bx`, `e^{ax} sin bx` (`ℚ(x)(eˣ)(tan(x/2))`).
   **A generic candidate search** (`towerAnti` in `CLI/Parse.lean`, tool code): for an
   integrand in `x`, one constant `L = log c`, `exp`, logarithms and arctangents of earlier
   generators, `sin kx`, `cos kx`, the tower is described as a `CLev`, a basis of monomials in
   the generators (and the inverse denominators of the integrand) is formed, and the rational
   coefficients of `∑ qᵢ mᵢ + ∑ cⱼ log Dⱼ` are found by linear algebra modulo a prime on the
   values at pseudo-random points, then lifted to `ℚ`. The result is printed only if `gCheck`
   accepts it, so the search needs no proof: `∫dx/(2ˣ+1) = x − log(2ˣ+1)/log 2`,
   `∫(eˣ atan x + eˣ/(1+x²)) dx = eˣ atan x`, `∫(log x cos x + sin x/x) dx = log x sin x`,
   `∫ log(atan x)/(1+x²) dx`.
   The search also covers radicals (a radical takes the root, modulo the prime, of the value
   of its radicand at the point), exponentials and logarithms of radicals, nested radicals,
   `sin`, `cos` of a polynomial, and sums over roots with unknown numerators
   `∑_{s(a)=0} r(a)/s′(a) log(U − a)` for `U` a radical, a radical over `x` or a quotient of
   radicals and `s` in a short list: `∫√(tan x) dx`, `∫√(1+√x) dx`, `∫dx/√(2x²+3)`,
   `∫∛(x²(x+1)) dx`, `∫exp(√x) dx`, `∫x sin(x²) dx`.
   A caution learned on the way: the theorem is about the *data* handed to the check (the
   expression over atoms, the polynomial `w`, the radicand `c`). Building these from the parsed
   formula is still tool code; a first version read `∛(x + eˣ)` as a radical of a polynomial in
   `eˣ` alone and printed a wrong certificate, caught by the test file. The reading is now
   guarded, but it is not verified (item 4).
   Still to do: candidates on curves of positive genus with algebraic constants (the displays
   of the number-field front ends), exponentials with trigonometric functions, logarithms of
   algebraic functions, constant bases.

**Count.** `rtb` prints `[certified: decision and antiderivative …]` when the answer is that of
the total integrator `integrateTF` on the echoed integrand, and `[certified decision: <theorem>]`
when a decision theorem applies to the echoed integrand with no substitution by the tool
(`conicDecide_spec`, `genus0_elementary_gen`, `superFront_spec`, `hypMobFront_spec`,
`hypPtsFront_spec`, `supPtsFrontC_spec`, `integratePrim_decides`, `integrate3_decides`,
`integrateExpExp_decidesZ`, `integrateExp_decides`, `frontSqrtAuto_sound`, `frontRootAuto_sound`,
`frontRootAutoX_sound`, `frontSqrtSumP_sound`, `frontSqrtPAuto_sound`, `frontRootSumX_sound`).
Where the tool has a substitution of its own for the same integrand (Euler, `u = xᵏ`,
`u = tan(q x/2)`), the certified route is run first for the decision and the substitution only
supplies the displayed antiderivative. `scripts/bench.sh` counts the tags: on
`tests/integrals.txt` today **61 of 212** are certified with their antiderivative (11 of them
through the verified rewriting of dependent exponentials, `integrateS_none` / `integrateS_some`,
3 by the total integrator over a radical curve, `integrateKum`) and **133** for the decision; the remaining 18 are primitives over a conic (`asin x`), nested or
several radicals, radicands with factors of different multiplicities, a sixth root, and
trigonometric functions with a logarithm or under a radical.
**Counts** (`tests/integrals.txt`, 6588 vectors, all answered correctly in the four modes, none over 20 s;
on the Mac mini, two modes at a time: default mode 2153 s in total, `--total` 2380 s, `--ref` 1282 s,
`--nocert` 1240 s, the slowest 8.9 s (one vector, see the known defects above; the next 5.3 s); before the round-13 soundness fixes, at 6589 vectors, 2188 s, 2321 s, 1240 s, 1197 s, the slowest 5.3 s; `tests/proposal-only.txt` 18 of 18 in the default, `--total` and `--ref` modes; before the Euclid-level changes of a238 the default 2353 s, `--total` 2492 s, `--ref` 1385 s, `--nocert` 1340 s; at 6560 vectors the default 2604 s, `--total` 2761 s, `--ref` 1517 s, `--nocert` 1443 s; at 6531 vectors the default 2588 s, `--total` 2746 s, `--ref` 1502 s, `--nocert` 1427 s; at 6525 vectors the default 2576 s, `--total` 2736 s, `--ref` 1509 s, `--nocert` 1434 s; at 6430 vectors the default 2538 s, `--total` 2689 s, `--ref` 1480 s, `--nocert` 1407 s; at 6422 vectors the default 2568 s, `--total` 2723 s, `--ref` 1501 s, `--nocert` 1423 s; at 6401 vectors the default 2549 s, `--total` 2700 s, `--ref` 1494 s, `--nocert` 1417 s; at 6374 vectors the default 2520 s, `--total` 2669 s, `--ref` 1495 s, `--nocert` 1421 s; at 6302 vectors the default 2537 s, `--total` 2696 s, `--ref` 1496 s, `--nocert` 1423 s; at 6296 vectors the default 2507 s, `--total` 2657 s, `--ref` 1488 s, `--nocert` 1411 s; at 6266 vectors the default 2497 s, `--total` 2647 s, `--ref` 1479 s, `--nocert` 1402 s; at 6225 vectors the default 2461 s, `--total` 2609 s, `--ref` 1443 s, `--nocert` 1367 s; at 6208 vectors the default 2465 s, `--total` 2614 s, `--ref` 1449 s, `--nocert` 1373 s; at 6202 vectors the default 2443 s, `--total` 2591 s, `--ref` 1441 s, `--nocert` 1364 s; at 6152 vectors the default 2489 s, `--total` 2637 s, `--ref` 1487 s, `--nocert` 1411 s; at 6082 vectors, four modes at a time, the default 2513 s, `--total` 2655 s, `--ref` 1543 s, `--nocert` 1468 s; at 5989 vectors the default 2491 s, `--total` 2644 s, `--ref` 1532 s, `--nocert` 1468 s, the slowest 7.4 s; at 5864 vectors the default 2506 s, `--total` 2674 s, `--ref` 1567 s, `--nocert` 1503 s, the slowest 8.2 s; at 5795 vectors the default 2402 s, `--total` 2574 s, `--ref` 1438 s, `--nocert` 1374 s, the slowest 7.4 s; at 5718 vectors beside five agents starting up the default 2496 s, `--total` 2671 s, `--ref` 1464 s, `--nocert` 1402 s, the slowest 12 s — `⁶√(2x⁶+1)`; at 5587 vectors beside four agents the default 2811 s, `--total` 2973 s, `--ref` 1756 s, `--nocert` 1652 s; at 5514 vectors on a quiet Mac mini (four modes at a time) the default 2379 s, `--total` 2576 s, `--ref` 1444 s, `--nocert` 1382 s, the slowest about 8 s; at 5509 vectors the default 2343 s, `--total` 2535 s, `--ref` 1407 s, `--nocert` 1338 s (two modes at a time); at 5499 vectors the default 2458 s, `--total` 2630 s, `--ref` 1322 s, `--nocert` 1255 s; at 5469 vectors under load 9 to 13 the default 2882 s, `--total` 3050 s, `--ref` 1416 s, `--nocert` 1351 s; at 5462 vectors on a quiet Mac the default 2216 s, `--total` 2399 s, `--ref` 1252 s, `--nocert` 1185 s; at 5422 vectors under load 5 to 12 the default 2658 s, `--total` 2842 s, `--ref` 1253 s, `--nocert` 1184 s; at 5402 vectors under load 8 to 12 the default 2155 s, `--total` 2333 s, `--ref` 1233 s, `--nocert` 1166 s; at 5306 vectors the default 2386 s, `--total` 2556 s, `--ref` 1263 s, `--nocert` 1197 s; at 5274 vectors on a quiet Mac the default 2136 s, `--total` 2317 s, `--ref` 1198 s, `--nocert` 1131 s; at 5269 vectors the default 2172 s, `--total` 2347 s, `--ref` 1226 s, `--nocert` 1160 s; at 5244 vectors the default 2283 s, `--total` 2472 s, `--ref` 1246 s, `--nocert` 1183 s; at 5022 vectors under load from three agents' benchmarks the default 2767 s, `--total` 2983 s, `--ref` 1404 s, `--nocert` 1342 s; at 4985 vectors on a quiet Mac the default 2017 s, `--total` 2188 s, `--ref` 1129 s, `--nocert` 1065 s; at 4970 vectors the default 2022 s, `--total` 2191 s, `--ref` 1122 s, `--nocert` 1060 s; at 4901 vectors under heavy load from four agents the default 2489 s, `--total` 2662 s, `--ref` 1155 s, `--nocert` 1095 s; at 4890 vectors on a quiet Mac the default 1937 s, `--total` 2100 s, `--ref` 1095 s, `--nocert` 1032 s; at 4845 vectors under load 4 to 8 the default 1928 s, `--total` 2095 s, `--ref` 1085 s, `--nocert` 1023 s; at 4791 vectors under load 4 to 9 the default 1903 s, `--total` 2078 s, `--ref` 1141 s, `--nocert` 1080 s; at 4733 vectors under load 4 to 11 the default 1853 s, `--total` 2023 s, `--ref` 1045 s, `--nocert` 983 s; at 4027 vectors on a quiet Mac the default 1619 s, `--total` 1791 s, `--ref` 917 s, `--nocert` 865 s; at 3960 vectors the default 1686 s beside one agent's benchmark; at 3857 vectors the default 1717 s under heavy load; at 3819 vectors the default 1514 s; at 3542 vectors the default 1419 s, the slowest 7 to 8 s — `⁶√(2x⁶+1)` and `(−3x³+x²+5x+3)^(−2/3)` (two modes at a time, no other load; 10 more inputs answered only by checking a proposal of the tool's own search — 9 elementary arctangent integrals and `acos(x)·asin(x)` — are kept apart in `tests/proposal-only.txt`, correct in the default, `--total` and `--ref` modes; since a147 the arctangents are answered in `--nocert` too, `acos(x)·asin(x)` is outside its class; a139's 11 radicals read up to a sign moved to `tests/integrals.txt` with a147, which answers them in every mode); at 3432 vectors the default 1360 s; at 3348 vectors the default 1411 s; at 3123 vectors 2186 s under heavy load from three agents' surveys and builds; at 3003 vectors the default 1445 s, the slowest about 7 s in every mode — `⁶√(2x⁶+1)`; at 2906 vectors the default 1364 s; at 2611 vectors the default 1305 s; at 2543 vectors the default 1228 s; at 2478 vectors the default 1227 s beside one agent; at 2462 vectors the default 1202 s without other load; at 2404 vectors the default 1169 s; at 2386 vectors the default 1130 s without other load; at 2342 vectors the default 1147 s beside one agent; at 2326 vectors the default 1089 s without other load; at 2311 vectors the default 1096 s beside one agent; at 2294 vectors without other load the default took 1054 s and the slowest was under 7 s (session 23 took `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` from 8.8 s to 1.2 s); at 2278 vectors the default 1084 s; at 2260 vectors without other load the default 1030 s (session 22 took `∛(x²+1) eˣ` from 9.7 s to 0.2 s); at 2245 vectors the default 1052 s; at 2226 vectors the default 1092 s under load; at 2201 vectors the default 986 s; at 2174 vectors the default 974 s (session 20's memo tables, gates and route order took it from 1133 s); at 2148 vectors, under heavy load, the default 1181 s; at 2124 vectors the default 1099 s, at 2112 vectors the default 1137 s under load; at 2098 vectors, without other load, the default 1031 s, at 2085 vectors the default 1026 s, at 2056 vectors the default 954 s, at 2045 vectors the default 956 s, at 2018 vectors the default 911 s, at 1999 vectors
the default 987 s, at 1983 vectors the default 875 s (session 16's `csimp` normal forms,
certificate filter and shorter waits), at 1937 vectors the default 1190 s, at 1903 vectors the default 1088 s (session 15's gates and quick pole computation took the default mode from 1403 s to 1074 s on the same 1882 vectors), at 1882 vectors the default 1403 s, at 1854 vectors the default 1562 s, at 1762 vectors the default 1518 s, at 1732 vectors the default 1291 s, at 1667 vectors the default 1258 s, at 1636 vectors the default 1298 s, at 1619 vectors the default 1216 s, at 1568 vectors the default 1210 s, at 1545 vectors the default
mode took 1156 s, at 1498 vectors 1159 s, at 1467 vectors 1147 s, at 1443 vectors 1222 s, at 1421 vectors 1095 s, at 1414 vectors 1095 s, at 1410 vectors 1115 s, at 1396 vectors 999 s, at 1343 vectors 1102 s (load average 10 to 14), at 1320 vectors 944 s, at 1261 vectors 872 s, at 1249 vectors 868 s, at 1238 vectors 848 s, at 1218 vectors 838 s, at 1187 vectors 829 s, at 1088 vectors the default
mode took 722 s, at 928 vectors 563 s, at 773 vectors 398 s). `tests/slow.txt` is empty: its
last four integrands, `√(x³+1)/(x sin²x)`, the same with `cos²x` and `atan²x`, and
`√(4x³+4)/(x sin²x)`, are now decided not elementary in the four modes by a residue criterion at a
constant pole of `exp(c x)` or of a primitive `θ′ = r/s` over a radical curve `yⁿ = p` of any genus
(`Mixed/ResAlg.lean`, `not_elementary_exp_curve`; `Mixed/ResAlgPrim.lean`,
`not_elementary_prim_curve`; readings `resTrig_spec` through `exp(i x)`, `resAtanD_spec` for
`atan x`; not elementary only — `√(x³+1) sin x` is still undecided: the mixed-tower codes are over
`ℚ`, and `sin x`, `atan x` need `i`). Several wrong answers of the
default and strict modes were found by sweeps and removed; all came from translations made by the
tool before a certified step (a constant read as a generator, a radical sign, bases that are
powers of each other, `log(1)` read as `log 2`, a sine read as a radical): these modes now compare
the input and its translation numerically at real points before about 30 routes and refuse on a
mismatch (`CLI/NumEval.lean`); `--ref` and `--nocert`, whose theorems speak of the input tree,
never gave
one. Answers that rest on a named
hypothesis say so in their certificate line: `LogLin` (proved for the real logarithms), `LogQ`
(the logarithm of a positive rational other than 1 is transcendental: Hermite–Lindemann),
`LogRelGS` (Gelfond–Schneider) — the last two, `LogRel` and the algebraic independence of two
logarithms are proved for the real logarithms from Schanuel's theorem (`Mixed/SchanuelReal.lean`;
the certificate line says "by Schanuel's theorem: …, axiom RTB.Schanuel.schanuel, proved in
openai/math") —, `RealBranch` (a square root of `r²s` is `±r√s` with the sign of `r` on the real domain; proved true of the real principal roots by `realBranch_real` with a sign certificate), `ExpLogRel`, `LogHomRel`, `LogExpRel` (`exp(q log b) = bᵠ`, `log(aᵐ) = m log a`, `log(exp g) = g`, true of the real functions where the logarithms' arguments are positive), and, for trigonometric functions of arguments that differ by a
rational constant `h`, the transcendence of `cos h` (Lindemann–Weierstrass; Mathlib has only the
analytic part of its proof; proved from Schanuel's theorem for algebraic `h ≠ 0`,
`Uni.mu_transc_of_algebraic`).

The `W ≠ 0` hypothesis of `runRealK` concerns sums of exponentials of polynomials whose terms make
one class, for example `exp(x²) + exp(x² + 1)`. It is checked at run time by `Uni.LW.lwChk`. The
check reads `W` as a sum `∑ (a + b i) e^{h} u^v`, where the `u` are pivot exponential nodes, there
is one monomial `u^v`, and after merging the terms with equal `h` at least one coefficient is
nonzero. When the check passes, `W` is not zero by the Lindemann–Weierstrass theorem
(`RTB.Schanuel.lindemannWeierstrass_ne_zero`: `e^{β₁}, …, e^{βₙ}` are linearly independent over
`ℚ̄` for distinct algebraic `βⱼ`, derived from Schanuel's theorem). The line then reads "certified
decision: the constant W = … is not zero (Uni.LW.lwChk … Uni.LW.runRealK_real …)" with no
transcendence hypothesis left (the theorem keeps `Good z₀`, the conditions on the point). If the check fails (for example an exponent with a root), the old line stays.
The same holds with sines and cosines of polynomials, `cos(x²) + cos(x² + 1)`, for the deciders
`TOKN` (`tDecideXPCKM`, `tDecideXLCKM`: `runTrigNK`): `Uni.LW.lwChkT` reads the nodes
`exp(i b)` too, and the line cites `Uni.LW.tokn_real`. The `W ≠ 0` hypothesis of `trigDepK`
(dependent exponentials inside the sines, `cos(eˣ) + cos(eˣ + 1)`) was unchanged at this stage and
is now discharged when `Uni.LW.lwChkG` accepts `W` (`Uni.LW.trigDepK_realG`, see below); that of the `multiK` class rules
was unchanged at this stage.

`ExpConstRel c₀` (`daDecideH`) holds for the functions when `c₀ ≠ 0`
(`Uni.RM.expConstRel_R`, with `exp(c₀)` transcendental by Hermite–Lindemann), so those lines now
cite `Uni.RM.daDecideH_real`. The `MuIndep` line of `TrigMu2` cites `Uni.muIndep_of_algebraic` and
`Uni.RM.uoks2_real`. It still states the linear independence of `h₁` and `h₂` as a hypothesis,
which the gate ensures by construction (nonzero rational multiples of two distinct numbers among
`1` and `√m`, `m` squarefree). The `a136` `μ` line also cites `Uni.RM.uoks_real`.

**Deciders that decide the functions (complex-analytic, principal branches, germs at a good point)** (`Mixed/RealModel.lean`, `Transcendence/GermField.lean`).
Expressions are evaluated as complex functions (`Uni.RM.fv`: `exp`, the principal `log`, `arctan`
and roots `z^{1/n}`; a placeholder node such as `exp(i h)` can be given a constant value). The
conditions `Uni.RM.Good z₀`, at a point `z₀`, are:

* the arguments of the nodes are analytic at `z₀`;
* the arguments of logarithms and roots are in the slit plane, or are constants;
* for an arctangent, `(1 + f i)/(1 − f i)` is in the slit plane.

The model field is the differential field generated over `ℂ` by the germs at `z₀` of `z` and of
the functions of the nodes (`RTB.Germ.Mer.DF`: a subfield of the field of germs of meromorphic
functions on a punctured neighbourhood, with derivation `deriv` and constants `ℂ`). In this field
every clause of `Uni.Realizes` and `Uni.Gen` is proved (`Uni.RM.realizes_R`, `Uni.RM.gen_R`; the
fifth clause, `log q` transcendental for rational `q ≠ 1`, comes from Schanuel). Hence the
following deciders decide the functions:

* `Uni.RM.uDecideS_real`: `uDecideS`, the main certified decider (towers of exponentials,
  logarithms and roots over `ℚ(x)`).
* `Uni.RM.uok_real`: every decider proved `UOK`.
* `Uni.RM.uoks_real` and `Uni.RM.uoks2_real`: the `μ` deciders (`UOKS`, `UOKS2`), with the
  placeholders set to constants: `uoks_real` for any transcendental value of `μ` (a hypothesis,
  `hμt`; discharged for `exp(i h)`, `exp(h)` with `h ≠ 0` rational and for `exp(i(a + b√m))` in
  `Mixed/MuTransc.lean`: `uoks_real_rat`, `uoks_real_expRat`, `uoks_real_sqrt`), `uoks2_real` for
  `exp(α₁)`, `exp(α₂)` with `α₁`, `α₂` algebraic and `ℚ`-linearly independent.
* `Uni.RM.daDecideH_real`: `daDecideH`.
* `Uni.LW.runRealK_real`: `runRealK`, with `W` checked.
* `Uni.LW.tokn_real`: the `TOKN` deciders with sines and cosines. The model is the germ field of
  the shadow and the nodes `exp(i bⱼ)`, with `sin bⱼ`, `cos bⱼ` read as `(τ − 1/τ)/(2i)` and
  `(τ + 1/τ)/2`; all the hypotheses of `TOKN` are proved, including `W ≠ 0` checked by `lwChkT`.

Not covered: the other trigonometric routes (`tDecide*` with `TOK`/`UOKT`, `trigDep*`,
`RealizesF`), and roots or logarithms whose argument leaves the slit plane at every point.

`scripts/bench.sh` (or the portable `scripts/bench.py`): **5836 complete certified answers** by the old count, which also counts answers under a stated hypothesis or reading (1 more after a change of variable made by the tool) —
"not elementary" by a theorem, or "elementary" with a certified antiderivative — and 751
"elementary" by a theorem whose antiderivative is displayed in a new variable only, or not
displayed (at 928 vectors 741 and 139, at 773 vectors 675 and 86, at 634 vectors 524 and 48; among them five on a curve that is not a radical, where it is printed with `--witness`; `sin √x`, `e^{√x} sin √x`, `∛((x³+1)²)`, `x/∛((x³+1)²)`, `sin x/√(1+cos² x)`,
`∛(tan x)`, `√(x/(x³+1))`, `√x √(x³+1)`, four nested radicals such as `√(x + √x)`, four
expressions with two square roots such as `x/(√(x⁴+1) + √(x⁴+2))`, ten with an algebraic
constant such as `1/(x² + √2)`, and five with `sin(log x)`).
`scripts/bench-total.sh` (`rtb --total`: only theorems that speak of the input tree, see
item 3) answers **6588 of 6588** correctly, none outside the class (2380 s, the slowest 5.3 s; before the round-13 fixes 2321 s; at 6578 vectors 2476 s; at 6560 vectors 2761 s; at 6531 vectors 2746 s; at 6525 vectors 2736 s; at 6430 vectors 2689 s; at 6422 vectors 2723 s; at 6401 vectors 2700 s; at 6374 vectors 2669 s; at 6302 vectors 2696 s; at 6296 vectors 2657 s; at 6266 vectors 2647 s; at 6225 vectors 2609 s; at 6208 vectors 2614 s; at 6202 vectors 2591 s; at 6152 vectors 2637 s; at 6082 vectors 2655 s; at 5989 vectors 2644 s; at 5864 vectors 2674 s; at 773 vectors 435 s, at 634 vectors 303 s; earlier, at 573 vectors, on the workstation, on 8 cores at low priority, the three modes take 324 s, 349 s and 183 s, the slowest vector 16.3 s, measured while other programs loaded the machine (load average 7 to 15); idle, the 563 vectors before the last ten took 240 s, 242 s and 157 s). Of the 11 harder vectors of `tests/slow.txt`, four are now in
`tests/integrals.txt` (`1/((x−1)(x−2) √(x³+x+1))` in 1.4 s, it took 34 s); with `--no-limit`
the others take 4 s to 17 s (`√(e^{3x} − eˣ + x²)/(x(eˣ − 1))` 6 s, it took 44 s;
`∛(x²+1) eˣ` 8 s, it took 17 s before the total integrators evaluated each search bound once,
see below), `∛(x³+x+1)`, which did not finish in 100 s, takes 25 s, and `⁶√(2x⁶+1)`
still does not finish in 150 s: the irreducibility test of the field of the sixth roots of 2
over the sixth roots of unity no longer hangs (see *Irreducibility by a large prime*), the
time is now in the arithmetic of that field of degree 12 and in the modular tests. The gain comes from the test of a divisor that is not principal:
`Sup.nullSearch` looked for a relation among the columns by solving one linear system per
column; `rankFull` shows by one elimination that the columns are independent, then there is no
relation (`nullSearch_eq_none_of_rankFull`), and `nullSearch_eq_nullSearchF` (`@[csimp]`)
makes this test the first step of the compiled `nullSearch` — the function and its theorems
are unchanged.
`scripts/cheb.py` (200 random binomials `xᵐ (a + b xᵏ)^{j/n}` against Chebyshev's criterion,
three seeds): **198, 196 and 199 answered**, all correctly and all but one by a certificate;
2, 4 and 1 without an answer in 25 s (index 4 or 6, where the quotient below leads to a sextic
or to a pole whose ordinate needs a field of degree 6 or more).

**Binomial differentials: the three-point quotient** (tool code producing `quotT`
certificates; `kumCertsAux`, stage `fermat`). On `yⁿ = a + b xᵏ` put `t = xᵏ`, `g = a + b t`,
`w = x^{m+1−k} y^J`: then `c x^m y^J dx = (c/k) w dt` and `w^N = t^A g^B`. The curve of
`(t, w)` is branched only at `t = 0`, `t = −a/b`, `∞`, with exponents `A`, `B`, `−A−B`
modulo `N`. When two of them are equal and prime to `N`, the third point is sent to infinity
(`s = t`, `t/g` or `g/t`) and `v = w^c L₁^{−e₁} L₂^{−e₂}` satisfies `v^N = κ L₁(s) L₂(s)`: a
squarefree quadratic radicand with *rational* roots, whatever `a` and `b` — a curve of genus
at most `(N−1)/2`, in place of the curve `yⁿ = a + b xᵏ` whose branch points generate a field
of degree up to `n φ(n)`. `U`, `V`, `dx/ds` are monomials in `x`, `y`, and `quotCheckT`
verifies the whole change. On the quotient the residue-free decider `kumFast` or a front end
over `ℚ(ζ_N)` answers in milliseconds: `1/⁵√(2x⁵+1)²`, `x ⁵√(x⁵+3)`, `x² ⁷√(x⁷+3)` (50–90 ms;
no answer before), `∛(x³+7)` (14 ms; 1 s before).
*A radical of a rational function* (`Mixed/KumRatRad.lean`, `ratRad_spec`): `y` with
`yⁿ D(x) = N(x)` is not on a curve `yⁿ = p(x)`, but `v = y D` is (`vⁿ = N D^{n−1}`); when that
radicand is squarefree (a square root of `N/D` in lowest terms with `N`, `D` squarefree), a
certificate for `e(x, v/D)` decides `e(x, y)` in every differential field generated by `x`,
`y` over its constants. `√(x/(x³+1))`, `1/√((x²+1)/(x³+2))` in the strict mode.
*Two radicals, one of a linear polynomial; nested radicals* (`Mixed/KumLinRad.lean`,
`linRad_spec`): for an expression in `x`, `u = ᵏ√(αx + β)` and `y`, an `n`-th root of a
polynomial in `x` and `u` (a tree over three atoms; `ⁿ√p(x)`, or `√(x + √x)`), `u` is taken
as the variable: `x = (uᵏ − β)/α`, `dx = (k/α) u^{k−1} du`, `yⁿ = P(u)` (`mePoly`). A certificate for
`(k/α) u^{k−1} e` on that curve decides `e` for `d/dx` in every differential field generated
by `u`, `y` over its constants; no independence of the two radicals is assumed.
`√x + √(x³+1)`, `√(x+1)/√(x³+2)`, `∛x √(x²+1)`, `√(x + √x)`, `√(√x³ + 1)` in the strict
mode (they were "outside the class: several radicals"). `KumCert.sound_raw`: the statement of a certificate without the
structure `MTower`.
*Two square roots, neither radicand linear* (`Elementary/QuadSplit.lean`, `Mixed/Biquad4.lean`,
`Mixed/KumBiquad.lean`, `biquad_spec`). Over a quadratic radical extension `K = F(y)`, `y² ∈ F`,
`y ∉ F`, the conjugation `u + v y ↦ u − v y` commutes with the derivation, so
`∫ (u + v y)` is elementary over `K` iff `∫ u` is elementary over `F` and `∫ v y` over `K`
(`hasElementaryIntegral_quadratic_split`). An expression in `x`, `y₁ = √a`, `y₂ = √b` has the
verified normal form `(n₀ + n₁ y₁ + n₂ y₂ + n₃ y₁y₂)/d` (`Biquad.norm4`, `norm4_val`); with
`a b = g² c`, `c` squarefree, the split applied to `C(x, y₁, y₂)` over `C(x, y₂)` and over
`C(x, y₁)` gives: the integral is elementary iff those of `(n₀ + n₂ y₂)/d`, `n₁ y₁/d` and
`n₃ g w/d` (`w = y₁y₂/g`, `w² = c`) are, each in the differential subfield generated by `x`
and one square root (`biquad_split`). Each of the three is decided by a certificate
(`KumCert.sound_raw` in the subfield). The independence of the radicals is not a hypothesis:
`a`, `b`, `c` squarefree and not constant have no square root in `C(x)` (`no_sqrt`, a descent
on `A² = p B²`), hence `y₁ ∉ C(x, y₂)` and `y₂ ∉ C(x, y₁)` (`biquad_indep`). `biquadRun`
answers "not elementary" as soon as one part is not, and "elementary" with the three
certificates; `biquad_spec`: its answer is the decision for the value of the tree in every
differential field generated by `x`, `y₁`, `y₂` over its constants. `biquadTotal` is the same
with `kumDecideTotal` for each part (`RawSound`, `biquad_specG`: any sound decisions of the
parts), total on the decidable class `biquadClass` (`biquadTotal_isSome`). `rtb` searches the
certificates part by part, by increasing cost. `√(x²+1) √(x²−1)`, `1/(√(x²+1) + √(x³+1))`,
`(x + √(x²+1))/(x + √(x²+3))` (not elementary), `1/(√(x²+x+1) + √(x²+1))`,
`1/(x √(x⁴+1) √(x⁴+3))` (elementary), 14 vectors, in the strict mode too.
*Any number of square roots* (`Mixed/MultiQuadNF.lean`, `Mixed/MultiQuad.lean`, `multi_spec`;
the certificates `multi`, `multiT` of `uRun`). `E = C(x, y₀, …, y_{k-1})`, `y_i² = a_i(x)`. An
expression has the verified normal form `∑_S n_S y_S/d` over the sets `S` of roots (`MV k`, a
binary tree of depth `k`; the inverse by the product of the conjugates taken one root at a
time, `normCof`). For each `i`, `E` is quadratic over `F_i = C(x, y_j : j ≠ i)`, so
`∫ (u + v y_i)` is elementary over `E` iff `∫ u` and `∫ v y_i` are, for `u, v ∈ F_i`
(`split_E`); along the normal form, one root at a time, the integral is elementary iff that of
every component `n_S y_S/d` is (`split_MV`). The component of `S ≠ ∅` lies in `C(x, w)`,
`w² = c_S` the squarefree part of `∏_{i∈S} a_i`, over which `E` is finite, and is decided by a
certificate on that curve (`leaf_spec`); the component of `∅` is a rational function. The
independence `y_i ∉ F_i` is proved from the checks that no product `∏_{i∈S} a_i`, `S ≠ ∅`, is
a square (`notMem_LT`, by induction on the number of roots: if `y ∈ K(z)` then `y ∈ K` or
`y z ∈ K`; `indep_of_check`). `multi_spec`: the answer is the decision for the value of the
tree in every differential field generated by `x` and the `y_i` over its constants.
`√(x²+1) √(x²+2) √(x²+3)`, `√x √(x+1) √(x+2)`, `1/(√x + √(x+1) + √(x+2))` (not elementary),
`(√(x²+1) + √(x²+2))/(x √(x²+3))` (elementary); they were "outside the class: several
radicals". Without an answer within the limit: components with poles that need a number field
of degree 4 or more (`1/(√(x²+1) + √(x²+2) + √(x²+3))`).
*Arctangents* (the node `atan` of `UE`, `runAtan_spec`, the certificate `atanPrim` of `uRun0`).
`UE` has a node `atan a`, realized by a value `t` with `t′ = a′/(1 + a²)`, `1 + a² ≠ 0`. For a
rational expression in `x` and one `atan(u)`, `u = N/D` a rational function, `t` is a primitive
of `(N′D − N D′)/(N² + D²)` and `Tower.decidePrim` decides (`decidePrim_spec`, which is
stated for any differential field generated by `x`, `t` and constants). `uAuto0` reads the
certificate from the expression — no search: `atan(x)/x`, `atan(x)²`, `x atan(x)/(x+1)` (not
elementary), `x atan(x)`, `atan(x)/x²`, `atan(1/x)`, `atan(x²)` (elementary), on the input
expression. With a second generator (`runPrim2_spec`, `runExpPrim_spec`; the certificates
`prim2`, `expPrim`): two primitive nodes — arctangents or logarithms of rational functions —,
or one of them and the exponential of a polynomial, decided by `Tower.decide3` on the tree in
`x`, `t₁`, `t₂` (`decide3_prim2_spec`, `decide3_expPrim_spec`; `prim_deriv`: the derivative
of the node is the quotient of polynomials that the decision uses). `log x · atan x`,
`atan x · atan 2x`, `eˣ atan x` (not elementary), `atan(x)/(x²+1) + log(x)/x`,
`eˣ atan x + eˣ/(1+x²)` (elementary). With an algebraic constant (`runExpPrimK_spec`, the
certificate `expPrimK`): a primitive node and `exp(κ a)`, `κ = ⁿ√c`, over the number field of
each factor of `kⁿ − c` — the sines and cosines read through `exp(i a)` with a logarithm or an
arctangent: `log x · sin x`, `sin(x)/log(x)`, `atan x · sin x` (not elementary),
`log x · cos x + sin(x)/x` (elementary).
*Powers of a constant* (`runExpL_spec`, the certificate `expL` of `uRun0`). `cˣ` is
`exp(x log c)`: the node `log c` of a rational constant is a constant `λ`, and the decision
depends on its value (`2ˣ/x` is `1/x` for `λ = 0`). `Realizes` therefore says that the
logarithm of a rational constant other than `1` is transcendental over `ℚ` — the theorem of
Lindemann, a hypothesis on the field (proved for the real logarithm from Schanuel's theorem,
`Uni.realizes_log_real`); no other class uses it. Then `ℚ(λ)`
embeds in the constants (`RFC.evalHom`), and `Tower.decideExp` over the computable field
`ℚ(λ)` decides the expressions in `x`, `λ`, `exp(λ b(x))`: `2ˣ/x`, `x/(2ˣ+1)`, `2^(x²)` (not
elementary), `x 2ˣ`, `(2ˣ log 2 + 1)/(2ˣ + x)` (elementary). Two bases (`2ˣ 3ˣ`) would need the
algebraic independence of their logarithms (true by Schanuel's theorem, `Uni.lam2_embed_real`;
this certificate does not use it) and stay with the checked antiderivatives.
*`x^κ` and sines of `log x`* (`runLogExpK_spec`, the certificate `logExpK` of `uRun0`).
Expressions in `x`, `log x` and `exp(a(log x))` with an algebraic constant `κ`: with `u = log x`
as the variable and the derivation `x d/dx`, `x = exp u` and `exp(a(u))` are two exponentials
over `ℚ(κ)(u)` (`decideExpExp_spec_subst`, their exponents independent by `expIndZNF`).
`x^√2` (elementary), `x^√2/log x`, `x^√3/(x+1)` (not elementary); `sin(log x)`,
`x sin(log x)` (elementary), `sin(log x)/log x` (not elementary) with the sine read through
`exp(i log x)`. When the other routes of `rtb` have no answer for an input, `rtb` prints the
value of the one function on it (as `--ref` does), in every mode.
*Sines and cosines* (`Mixed/UnifiedTrig.lean`, `runTrig_spec`, `tDecide_spec`). `UT`:
expressions built from expressions of `UE` and from the sine and the cosine of one argument
`b`. In a differential field they are realized by two elements `S`, `C` with `S′ = b′C`,
`C′ = −b′S`, `S² + C² = 1`. `UT.read b e` is the expression of `UE` with
`sin b = (τ − 1/τ)/(2i)`, `cos b = (τ + 1/τ)/2`, `τ = exp(i b)`, `i = root(−1, 2)`, and
`runTrig_spec` says that an answer of `uRun0` on the reading is the decision for the value of
`e` in the given field: the proof realizes the reading in the finite extension `E(i)` (inside
an algebraic closure, with `τ = C + i S`), where the field is generated over its constants by
`x`, `i`, `τ` and the other nodes, and integrability is the same over a finite extension. So
the reading through `exp(i b)` is inside the theorem. `tDecide b e` reads the certificate from
the expression. The sines and cosines of the multiples `k b` are nodes too (`sinK k`,
`cosK k`), with the values that the addition formulas give from `S`, `C` (`UT.csK`), read as
`τᵏ`. Dependent exponentials have the same treatment without an extension (`UP`,
`UP.read_val`, `pRun_spec`): `exp(k a)` is a node whose value is the `k`-th power of the value
of `exp a`, and the reading by the product has the value of the expression. Of the 514
vectors, 69 are answered by `tDecide` or `runTrig` (`x sin x`, `1/(1 + cos x)`, `sin(x²)`,
`cos 2x · sin x`, `log x · sin x`, `eˣ sin x`, `sin(log x)`; `1/(eˣ + sin x)` with the
certificate in which `exp(i x)` comes first) and 13 through `pRun_spec`
(`e^{2x}/(eˣ + 1)`, `cosh x`, `e^{2x}/√(eˣ + 1)`); 3 are still read by the tool (several
multiples of an exponential together with a sine).
*Arcsines* (`Mixed/UnifiedConic.lean`, `runCon_spec`, `conDecide_spec`). `asin x` is
`atan(x/y)`, `acos x` is `atan(y/x)`, `y = √(1 − x²)`: a primitive node over the conic
`y² = 1 − x²`. With `u = y/(1 + x)` the field is generated by `u`, the primitive `t` and
constants (`x = (1 − u²)/(1 + u²)`, `y = 2u/(1 + u²)`, proved from `y² = 1 − x²`), `dx = c du`
with `c = −4u/(1 + u²)²`, and `c t′` is a rational function of `u` (checked on the argument
written in `u`); `Tower.decidePrim` for the derivation `c d/dx` decides
(`decidePrim_spec_subst`). `conDecide` reads everything from the expression: `asin x`,
`x asin x`, `asin²x`, `x² acos x` (elementary), `asin(x)/x`, `acos(x)/x`, `asin(x)/(1+x)`
(not elementary); also a logarithm, `log(x + √(1−x²))/x`.
*Algebraic functions that are not radicals* (`Mixed/CurveGeneral.lean`, `algDecide`,
`algDecide_spec`). `rtb "<integrand in x, y> where <F(x, y)> = <G(x, y)>"` integrates a
rational function of `x` and `y` on the curve `F = G`, a polynomial equation monic in `y` up to
a constant: `y where y^3 - 3*y = x` (elementary: the curve has genus 0),
`1/(2*y+1) where y^2 + y = x^3` (not elementary), `3*x^2/(2*y+1) where y^2 + y = x^3`
(elementary: it is `y′`). The theorem: when `curveChk` accepts the curve — the last coefficient
is `1`, and it is geometrically irreducible by Eisenstein's criterion at a rational point or by
the weights at infinity (`curveChk_spec`) —, an answer of `algDecide` is the decision for the
value of the tree at `(x, y)` in every differential field generated over its constants by `x`
with `x′ = 1` and a root `y` of the equation. The proof constructs what was missing for a
general curve: a realization of height 0 (`hasBase_of_geomIrr`: the function field
`ℚ(x)[y]/(F)` with its derivation, generated over its constants by `x` and `y`), so that the
total integrator `integrateTc` is defined on it, and the bridge from the natural data to a
tower (`exists_mtower_of_rawG`). The decision is the general-curve route (points, number
fields of branch points): 1 s to 9 s on the eight vectors of `tests/integrals.txt`, and it
does not finish in a minute when the branch points generate a field of large degree
(`y where y^2 + x*y = x^3 + 1`) or for some logarithmic parts (`1/y where y^3 - 3*y = x`).
*The change of variable `u = log x`* (`Mixed/UnifiedSubst.lean`, `logSub_core`,
`logSub_spec`, `uDecideL_spec`). An expression in `x`, `log x` and nodes over them is read in
the variable `u = log x`: `x` becomes the node `exp u`, `log x` the variable, and the integrand
is multiplied by `dx/du = x` (`logSubE e = exp(u) · σ e`). Nothing changes in the field: the
derivation is replaced by `x d/dx` (`Differential.rescale`), the values of the new nodes are
those of the old ones (`ρ′ n = val x ρ (τ n)`, `τ` the inverse reading, with `τ (σ e) = e`
checked), and `logSub_core` proves that they realize the new expression for the new derivation
and generate the same field over the same constants. A decision of `uRun` or `uDecideS` on
`logSubE e` is then the decision for `e` (`hasElementaryIntegral_rescale_iff`), whatever
certificate decides it: `∛(log x)/(log x − 1)` is `∛u eᵘ/(u − 1)` over `C(u, ∛u, eᵘ)` (not
elementary), `∛(log x)/(x (log x − 1))`, `1/(x (1 + ∛(log x)))`, `∛(log x + 1)/(x log x)`
(elementary). The tool tries it in `--ref` when the radicands have rational branch points and
one place at infinity (the tower route over a radical curve is slow otherwise:
`1/(x √(log² x − 1))` does not finish in 20 s and stays outside).
*A square root and an even root of one radicand* (`Mixed/UnifiedRepl.lean`, `repl_core`,
`uDecideSg_spec`). In `√x · ⁴√x`, `∛(1 + √x)/⁴√x`, `√(x²+1) · ⁴√(x²+1)` the field is generated
without the square root, which is `± (root(a, 2k))ᵏ` — the sign depends on the realization
(`√x + (⁴√x)²` is `2√x` or `0`). `repl_core` is the general statement for a node `r` of `e`
replaced by a term `t` of the same value: the nodes of `e′ = repl r t e`, with the values of the
nodes of `e` they are read from (the inverse replacement, `repl t r e′ = e` being checked),
realize `e′`, generate the same field, and `e′` has the value of `e`. `uDecideSg` decides the
two expressions `e[√a := ± (root(a, 2k))ᵏ]` with `uDecideS` and answers when the two decisions
agree; `uDecideSg_spec`: this is the decision for `e` in every realization, since
`(√a)² = ((root(a, 2k))ᵏ)²` leaves the two signs only. Four vectors that were outside, and
`√x + (⁴√x)²`, `1/(√x + ⁴√x)`.
*The exponential of a primitive* (`Mixed/UnifiedHexp.lean`, `runHexpPrim_spec`,
`hexpDecide_spec`). In `exp(atan x)`, `exp(x + atan x)`, `exp(2 atan x)/x`,
`atan x · exp(atan x)/(1 + x²)` the nodes are a primitive `t₁ = atan u` or `log u` and
`t₂ = exp(q t₁ + p(x))` (`linNode`), so `t₂′/t₂ = q t₁′ + p′ = Gn/Gd ∈ ℚ(x)`: a
hyperexponential whose logarithmic derivative has simple poles with residues that are not
rational, over the field of a primitive. This is the shape `hexpPrim` of `Tower.decide3`,
whose natural form (`Tower.decide3_hexpPrim_spec`) follows from `Tower.decide3_spec` (every
shape with its certificates, in any field generated by `x`, `t₁`, `t₂` and constants where
they satisfy their equations). `runHexpPrim` checks the reading (`primChk`, `hexpChk`: the
derivative of the exponent) and the certificates of the shape (`hyperexpMonomialCheck`, with
the annihilator `findMu` of the residues); `hexpDecide` is the decision as a function of the
expression alone. The five vectors `exp(atan x)`, `x exp(atan x)`, `exp(2 atan x)/x`,
`exp(x + atan x)`, `exp(atan x)(1 + x + x²)/(1 + x²)` that were outside, in milliseconds.
*A decision in the field of the expression* (`Mixed/UnifiedSub.lean`, `sub_spec`,
`uDecideL0_spec`). After `u = log x`, the integrand `g(log x)/x` is `g(u)`: an expression
without the node `eᵘ = x`, which is nevertheless a generator of the field. The decision in the
tower `C(u, √(u²+1), eᵘ)` goes through the general-curve route for its constant term and did
not finish for `1/(x √(log² x ± 1))`. `sub_spec` decides in the field `N` of the expression
instead: `N` is closed under the derivation (`node_deriv_mem`: the derivatives of the nodes,
by induction on the expression), the nodes realize the expression in `N`, and the whole field
is `N(θ)` with `θ` an exponential of an element of `N`, an elementary extension, so the
decision is the same (`hasElementaryIntegral_elementary_iff`). `uDecideL0` removes the factor
`1/x` (`divX`, `divX_val`), reads `g` in `u`, and calls `uDecideS` on it: the three vectors
`1/(x √(log² x + 1))`, `1/(x √(log² x − 1))`, `√(log² x + 1)/x` in 30 ms, and
`∛(log x − 1)/(x (log x + 1))`, which did not finish through the tower, in 1.7 s.
The mirror for `v = eˣ` (`Mixed/UnifiedSubE.lean`, `uDecideE0_spec`): an expression in `eˣ`
without `x` outside it is `g(v)`, the derivation `(1/v) d/dx`, and `x = log v` is a logarithmic
generator over the field of `g` (`sub_spec` takes an exponential or a logarithm). With the
reading of `e^{kx}` as a power (`pRun_spec`): `eˣ/√(e^{2x} + 1)`, `eˣ √(e^{2x} + 1)`,
`∛(eˣ + 1)` (they were outside, or behind certificates with a bound), `eˣ/∛(e^{3x} + 1)`,
`eˣ/√(e^{4x} + 1)` (not elementary), in milliseconds.
*Radicands with factors of several multiplicities* (`Mixed/UnifiedInv.lean`,
`uDecideInv_spec`). For `yⁿ = p(x)` with `deg p ≤ n` and a rational root `r` of `p`, put
`s = 1/(x − r)` and `z = y s`: `zⁿ = sⁿ p(r + 1/s) = h(s)`, the reversed polynomial of
`p(x + r)` (`P_shift`, `P_reverse`), from which the factor `(x − r)ᵏ` has disappeared.
`∛(x²(x+1))` is `z/s` with `z³ = 1 + s`; `∛((x−1)(x+2)²)/x` has `z³ = 1 − 3s` at `r = −2`.
The expression in `s` (the derivation `−(x − r)² d/dx`, one node `z` with the value `y s`) is
decided by `uDecideS`. The six vectors of this kind that were outside
(`∛(x²(x+1))`, `1/∛(x²(x+1))`, `⁴√(x(x−1)³)`, `∛(x(x+1)²)`, `1/⁴√(x³(x+1))`,
`∛((x−1)(x+2)²)/x`), five of them in milliseconds.
*Sines and cosines with a root of `x`* (`Mixed/UnifiedTrigRt.lean`, `tDecideRt_spec`).
`√x sin x`, `sin x/√x`, `sin √x`, `cos(√x)/x`: with `w = root(x, k)` as the variable
(`x = wᵏ`, the derivation `k w^{k−1} d/dx`) the expression has no node left, the field and
`S = sin b`, `C = cos b` are the same, and `tDecide` decides `k w^{k−1}` times it; the
hypotheses of `tDecide_spec` for the new derivation follow from those for the old one.
*Two radicals of one radicand with coprime orders* (`Mixed/UnifiedRoot2.lean`,
`uDecideR2_spec`). For `r₁ = root(a, j₁)`, `r₂ = root(a, j₂)`, `gcd(j₁, j₂) = 1`, `a` a
non-zero polynomial and `c j₁ + d j₂ = 1`, the element `w = r₁ᵈ r₂ᶜ` of the field satisfies
`w^{j₂} = r₁`, `w^{j₁} = r₂` and `w^{j₁j₂} = a`, whatever roots `r₁`, `r₂` are. The expression
with `r₁ ↦ w^{j₂}`, `r₂ ↦ w^{j₁}` has the one radical `root(a, j₁j₂)` with the value `w`, the
same field and the same value, and `uDecideS` decides it: `√x/(1 + ∛x)` (outside before),
`∛x + ⁴√x`, `1/(∛x + ⁴√x)`, `√(x³+1) ∛(x³+1)`, `∛(x²+1)/√(x²+1)`.
*Trigonometric functions under a radical, a logarithm, an exponential* (`Mixed/AtanExt.lean`,
`Mixed/UnifiedHalf.lean`, `Mixed/UnifiedRadNorm.lean`; `hei_iff_of_atan`, `hDecideG_spec`,
`hDecideX_spec`, `hDecide0_spec`, `uDecideRN_spec`). `TE` is the type of expressions in `x`,
`sin x`, `cos x` with nodes `root`, `exp`, `log`, `atan` over them. With `S′ = C`, `C′ = −S`,
`S² + C² = 1`, put `u = S/(1 + C)` (`1 + C ≠ 0`, since `C = −1` forces `S = 0` and then
`C = S′ = 0`): `S = 2u/(1+u²)`, `C = (1−u²)/(1+u²)`, and for the derivation `D = (1 + C) d/dx`
we have `D u = 1` and `D(x/2) = D u/(1 + u²)`. The expression read in `u` (`TE.sig`), times
`dx/du = 1 + C`, is a unified expression whose nodes have the values of the original nodes and
`atan u ↦ x/2`; it is decided in its own field `N`, and the whole field is `N(x/2)`. `x/2` is
not a logarithm over `N` (unless `√−1 ∈ N`), but `hei_iff_of_atan` shows that an arctangent
generator does not change the elementary integrals: in `E(i)`, inside the algebraic closure,
`2i·θ` is the logarithm of `(1 + ia)/(1 − ia)`, so `E(i)` is an elementary extension of `N`.
`subG_spec` (the decision in the field of the expression, for any decider with a correctness
theorem) now takes an exponential, a logarithm or an arctangent generator. A radical of a
rational function `N/D` is normalized first (`uDecideRN_spec`: with `N Dⁿ⁻¹ = r₀ rⁿ`, `w = y D/r`
is an `n`-th root of `r₀` in the field). Sixteen vectors that were outside: `log(sin x)`,
`x log(sin x)`, `log(2 + cos x)`, `cot x log(sin x)`, `exp(sin x)`, `exp(cos 2x)`, `exp(tan x)`,
`exp(sin x) cos x`, `cos x exp(1/sin x)`, `sin x exp(cos x)/(1 + cos x)`, `√(sin x)`,
`1/√(sin x)`, `1/√(1 + cos² x)`, `√(1 + sin² x)`, `sin x/√(1 + cos² x)`, `√(tan x)`.
*Euler's substitution* (`Mixed/UnifiedEuler.lean`, `uDecideEuler_spec`). For `y = √(x² + c)`,
`c ≠ 0`, the element `w = x + y` gives `x = (w² − c)/(2w)`, `y = (w² + c)/(2w)`, so
`ℚ(x, y) = ℚ(w)`, and `D = (y/w) d/dx` has `D w = 1`. The expression read in `w` (`y`
disappears, the other nodes are read structurally and keep their values), times `dx/dw`, is
decided by `uDecideX` (with the normalization of radicals of rational functions):
`√(x + √(x²+1))` (outside before), `∛(x + √(x²−1))`, `1/√(x + √(x²+4))`, `√(x + √(x²+1))/x`.
*`g(atan x)/(1 + x²)` in `u = atan x`* (`Mixed/TanExt.lean`, `Mixed/UnifiedSubA.lean`;
`hei_iff_of_tan`, `uDecideA0_spec`). The mirror of `uDecideL0`: `atan x ↦ u` (no bare `x`
may remain), the derivation `(1 + x²) d/dx`, and `x` is a tangent of `u` over the field of
`g(u)`. A tangent generator does not change the elementary integrals either: in `E(i)`,
`(1 + iθ)/(1 − iθ)` is the exponential of `2ia` (`hei_iff_of_tan`; `subG_spec` takes it as a
fourth kind of generator). `log(atan x)/(1 + x²)` (outside before), `√(atan x)/(1 + x²)`,
`exp(atan² x)/(1 + x²)` (not elementary), `atan x · exp(atan² x)/(1 + x²)`.
*Exponential polynomials with constant coefficients* (`Mixed/UnifiedExpPoly.lean`,
`hei_term`, `epDecide_spec`, `tDecideEP_spec`). A term `a xᵏ u` with `a′ = 0`, `c′ = 0`,
`u′ = c u` has an elementary integral whatever the constants are: for `c = 0` it is a
derivative, for `c ≠ 0` `a xᵏ u = (a xᵏ u/c)′ − (a k/c) xᵏ⁻¹ u` and induction on `k`. `termL`
recognizes the sums of such terms (constants: rationals, `ⁿ√c`, `log c`; exponentials of
arguments of degree `≤ 1` with constant coefficients, and inverses of products of them), so
*elementary* is certified without any relation between `log 2`, `log 3`, …: `2ˣ 3ˣ`,
`x 4ˣ/2ˣ`, `2ˣ + 3ˣ + 5ˣ`, `x 2ˣ + 3ˣ/9`, `2ˣ/3ˣ`, and through `exp(i x)` (`runTrigG_spec`:
`runTrig` for any decider with a correctness theorem) `2ˣ sin x`, `2ˣ cos 2x`, `x 2ˣ sin x`,
`eˣ sin² x`.
*Two radicals of different radicands through their product* (`Mixed/UnifiedProd.lean`,
`uDecideProd_spec`). When `root(a₁, n)` and `root(a₂, n)` occur only through their product,
`w = r₁ r₂` is an `n`-th root of `a₁ a₂` whatever roots `r₁`, `r₂` are; the expression in `w`
is decided in `ℚ(x, w)`, and the whole field `ℚ(x, w)(r₁)` (with `r₂ = w/r₁`) is a finite
extension of it. `subG_spec` now also takes a generator `θ` with `θᵏ ∈ N` (a finite extension:
`isElementaryExtension_of_finiteDimensional`). `∛(x³+1) ∛(x³+2)`, `⁴√x · ⁴√(x+1)` (not
elementary).
*One evaluation per search bound* (`Mixed/FirstSome.lean`). The total integrators
`integrateT`, `integrateTF`, `integrateTc` are `(f (Nat.find h)).get _`: the compiled code
evaluated `f` at each bound and once more at the bound found. `firstSome` makes a single pass
(`firstSome_eq`), and `integrateT_eq_one`, `integrateTF_eq_one`, `integrateTc_eq_one`
(`@[csimp]`) make it the compiled code: the answers that come at the first bound take half the
time (`∛(x²+1) eˣ`: 17 s → 8 s).
*A constant factor* (`runConstMul_spec`, the certificate `constMul` of `uRun0`). `e = k g`
with `k` a non-zero constant expression with roots of rationals (`√2 · √(x²+1)`,
`√(x³+1)/√3`): the values of the nodes of `k` are constants, so they lie in the field of
constants and the field is generated by `x` and the nodes of `g`; the integral of `k g` is
elementary iff that of `g` is, and a certificate of `uRun` decides `g`. `uDecide0` tries it
when the certificate of `uAuto0` gives no answer.
*A root of `c qᵏ`* (`Mixed/KumPowRad.lean`, `powRad_specG`; the reduction `powRad` of `uRun`).
`wⁿ = c q(x)ᵏ` with `q` squarefree and `k` prime to `n`: with `a k = b n + 1`, `v = wᵃ/qᵇ` has
`vⁿ = cᵃ q` and `w = vᵏ/cᵇ`, so the field of `x`, `w` is the field of `x`, `v`, and a sound
decision on the curve `vⁿ = cᵃ q` decides the expressions in `x` and `w`: `∛((x²+1)²)`,
`x/∛((x³+1)²)`, `⁴√((x²+1)³)`, on the input expression.
*A root over a tower of exponentials and logarithms* (`tower_core`, the certificates
`rootTower`, `sqrtTower` of `uRun`). The node `root n a` whose radicand and whose coefficients
are expressions in `x`, exponentials and logarithms without a root: `√(eˣ + 1)`, `x √(eˣ + 1)`,
`√(log x)`, `∛(log x)/x`. From the natural data of the expression — the derivative of each
exponential and logarithm, the power of the root, the generation of the field — `tower_core`
builds a realization of the tower of exponentials and logarithms inside the field of the
expression (`natTower_aux`, the independence certificate `certC`), over which the value of the
root generates the field; the verified decisions `frontRootAuto` (any exponent, over a
logarithm) and `frontSqrtAuto` (square roots) then answer for the value of the expression.
They were answered before by the same decisions on the tree in `x`, `t`, `θ`; under `uRun_spec`
the answer is for the input expression in every differential field that realizes it. The same
`tower_core` carries the decisions with poles of the coefficients (`sqrtTowerP`:
`frontSqrtAutoP`, `1/(1 + √(log x))`, `√(eˣ + x)/(eˣ − 1)`) and those over `ℚ(ζₙ)` for cube,
fourth and sixth roots (`rootTowerX`: `frontRootAutoX`, `frontRootAutoP`; `∛(x + eˣ)`,
`1/(1 + ∛(log x))`).
*One statement* (`Mixed/Unified.lean`, `uRun_spec`). `Uni.UE` is the
type of expressions (`x`, rational numbers, field operations, `root n a`, `exp a`, `log a`),
with the natural semantics: in a differential field `E`, `x′ = 1`, a function `ρ` gives each
node a value that is a root, an exponential or a logarithm of the value of its argument
(`UE.Realizes`), and `E` is generated over its constants by `x` and these values (`UE.Gen`).
The value `UE.val` is total: the inverse is that of the field, with `0⁻¹ = 0`, so the value of
`1/(x − x)` is `0` and the theorems speak of that value; the tool refuses an input with a
denominator that it finds identically zero (`Uni.Deg.invZero`, `Uni.Deg.invZero_spec`, then a
numerical cancellation test; `CLI/Deg260.lean`).
`uRun c e` runs a certificate `c` on the expression `e` itself — the translations to the trees
of the procedures above (`polyOf`, `ratOf`, `toEE`, `toME`) are parts of the function and are
proved — for the classes: towers of exponentials and logarithms over `ℚ(x)` (the total
integrator `integrateTF`, no certificate: `line_none`, `line_some`) and over one root of a
squarefree polynomial (the total integrator `integrateKum`; `Mixed/NatCurve.lean` builds the
realization of the natural data over a curve, `integrateKum_none_nat`, `integrateKum_some_nat`),
rational functions, one
root of a squarefree polynomial, one root of a rational function, a root of a linear polynomial
with a root of a polynomial in `x` and that root, two square roots, any number of square roots, a root over a tower of exponentials and
logarithms. `uRun_spec`: an answer of
`uRun c e` is the decision for `⟦e⟧` in every such field. `rtb` gives its answer for these
classes as the value of `uRun` on the parsed expression whenever `uRun` reads the same trees
(219 of the 474 vectors in the strict mode; tags `uRun_spec`, `uRun0_spec`): between the parser and the
theorem there is then only the reading of the input as a `UE`.
**Totality** (`uRun_total`). The radical classes other than two square roots are *reductions
to one tree on one curve* (`Prep`: `rad`, `ratRad`, `linRad`, `ratSplit`; `Mixed/KumGen.lean`: `RawSoundN`,
`ratRad_specG`, `linRad_specG`), correct for every sound decision on the curve
(`Prep.run_spec`); the decision is the run of a certificate (`Dec.cert`) or the total one
(`Dec.total`: the zero test, then `kumDecideTotal` — the certificates first, then the total
integrator `integrateKum`). The certificates `line`, `rat`, `radTower` (exponentials and
logarithms over a root), `single _ (.total _)` and `biquadT` (two square roots: `biquadTotal`,
each of the three parts by the total decision) need no search; on the decidable class `c.cls e` — the checks that `uRun` makes on the
expression — `uRun c e` gives an answer, and by `uRun_spec` that answer is the decision. For
these classes the Lean function is a terminating program that returns "elementary" or
"not elementary" and is proved correct; the lists of certificates of `radT`, `biquadT` change
its running time only. **`uDecide e`** is the decision as a function of the expression alone:
`uAuto` reads the total certificate from the nodes of `e` (no search; the fixed certificates
`baseCerts`: the residue-free class, conics), `uDecide_spec`, `uDecide_total` on the decidable
class `uClass`. Without a certificate the total integrator `integrateKum` is slow on curves of
genus ≥ 1: with `RTB_NOSEARCH=1 rtb --ref` (the function `uDecide` alone, no search),
`x/√(x⁴+1)`, `√(x⁴+x+2)`, `⁴√(x⁴+1)` do not finish in 120 s and `√(x²+1) √(x²+2)` takes
13 s, against 0.02 s to 0.3 s with the search. **`uDecideS search e`** is the
same decision with a search: `search` is any function that proposes certificates to a
continuation, of any result type; the first answer of a run of `uRun` is the answer, and
without one the answer is that of `uDecide e`. The run is at the type
`{b // ∃ c, uRun c e = some b}`, so that an answer carries the certificate that gave it:
`uDecideS_spec` (the answer is the decision) and `uDecideS_total` (there is an answer on
`uClass`) hold for every `search` — the search changes the running time only. `rtb --ref`
prints its value, the certificate search of the tool (`uSearch`: the routes for one radical,
two radicals, several square roots) being the search argument — under the search budget of
`--ref` (see *Command-line tool*) the value printed is that of `uSearchAns` on the budgeted search
(`uSearchAns_spec`), and a refusal replaces the fallback `uDecide` when the budget cut a
certificate; an expression outside the class
is first read, and the reading is printed: exponentials of the integer multiples of one
polynomial as powers of one, sines and cosines through `exp(i a)`, `i = root(−1, 2)`
(`uDecide0`, `uRun0`); an input `… where F = G` is answered by `algDecide`; an expression still
outside is tried after the change of variable `u = log x` (`uDecideL`, below), then with a
square root read as a power of an even root of the same radicand (`uDecideSg`, below); a
primitive with the exponential of a combination of it and a polynomial is decided by
`hexpDecide` (below), and `g(log x)/x` as `g(u)`, `g(eˣ)` as `g(v)/v`, in the field of `g`, by
`uDecideL0`, `uDecideE0` (below); a radical with a factor of another multiplicity after
`s = 1/(x − r)` by `uDecideInv`, sines and cosines with a root of `x` by `tDecideRt`, two
radicals of one radicand with coprime orders by `uDecideR2`, `sin x`, `cos x` under a radical,
a logarithm or an exponential in `u = tan(x/2)` by `hDecideX`, `hDecide0` (below).
Euler's substitution by `uDecideEuler`, `g(atan x)/(1 + x²)` in `u = atan x` by `uDecideA0`,
sums of `a xᵏ u` with `u′ = c u` by `epDecide`, `tDecideEP`, two radicals of different
radicands used through their product by `uDecideProd` (below).
On the 634 vectors (`scripts/bench.py 20 tests/integrals.txt --ref`,
`tests/baseline-ref.txt`): **634 answered, all correctly, none over 20 s** (153 s in total, the
slowest 8.4 s, on a curve), none outside. Three answers *not elementary* use a hypothesis on the
logarithms of the bases, named in the theorem and in the output: `2ˣ 3ˣ/x` (`LogRel`, true by
Hermite–Lindemann; `prodDecideL_spec`), `2ˣ/(3ˣ + 1)` and `(2ˣ + 3ˣ)/x` (`LogRelGS`, true by
Gelfond–Schneider; `ratioDecide_spec`) — both proved for the real logarithms from Schanuel's
theorem since (`Uni.logRel_real`, `Uni.logRelGS_real`); `1/(2ˣ + 3ˣ)` stays in `tests/slow.txt`: its answer, *not
elementary*, is unconditional — it needs only the algebraic independence of the functions `2ˣ`,
`3ˣ` over `ℂ(x)`, i.e. the ℚ-linear independence of `log 2`, `log 3` (unique factorization), the
residue at `3ˣ = −2ˣ` being `1/((log 2 − log 3) 2ˣ)`, not a constant — but the semantics
`Realizes` does not yet record that linear independence, and the deciders compute over a field
of constants containing `log 3/log 2`. **Without any certificate proposed
by tool code** (`rtb --nocert`: the searches that the reference function uses are library code —
`KS.kumCertsT`, `Uni.towerSearch`, `Uni.covCandsL`, `Uni.radCertL`, `tDecideO` — and the tool
contributes nothing but the parse; `tests/baseline-nocert.txt`, `scripts/bench.py 60 --nocert`):
**634 of 634**, none outside, none over 20 s (152 s, the slowest 8.9 s). The routes cover, among others (exponentials of arctangents, logarithms of sines,
`aˣ` with a sine or with a second base, radicals over a tower with poles, sines of logarithms, radicands with several different
multiplicities, the classes decided only by a checked antiderivative). Of the 345 answered
before the arctangent class, 241 are in `uClass` — the decidable class on
which `uDecideS` answers whatever the search (`uDecideS_total`; under the budget of `--ref` the tool may refuse there instead) —, 20 are answered by a
certificate outside it (a root over a tower: the decisions there have a bound), 71 by
`uDecide0`/`uRun0` over a number field, 13 after the reading of dependent exponentials. The other modes of `rtb` give the same decisions with the same
certificates, and the checked antiderivatives. Exponentials of the integer multiples of one polynomial (`e^{2x}/(eˣ + 1)`, `cosh x`) are
dependent nodes: their values are tied to one another only up to constants, so an expression
with them has no decision that holds for every choice of the values. `rtb` reads `exp(k b)`
as `exp(b)ᵏ` (`PE.toUEpow`; the reading is printed) and gives the value of `uRun .line` on
that expression, next to the answer of `integrateS`. Not yet under these statements: sines
and cosines with a logarithm or an arctangent, the towers with three generators, and the
classes decided by a checked antiderivative only (`Lev.spec`, `antiCheck`).
*Algebraic constants in the integrand* (`Mixed/UnifiedConst.lean`, `uRun0_spec`;
`ratKDecide`, `algConstDecide`). Two classes, decided on the input expression.
(1) A rational expression in `x` whose nodes are roots of constant expressions, several or
nested (`√2 √3 x`, `1/(x² + √2 + ∛5)`, `1/(x − √(√2+1))`): its value lies in `C(x)`, these
roots being constants of the field (`constE_deriv`, `ratKE_mem`), so its integral is elementary
(`runRatK`). (2) One root of a rational number, `κ = ⁿ√c`, and one exponential `exp(arg)`,
`arg` a polynomial in `x` over `ℚ(κ)`: `κ` is a root of an irreducible factor `f` of `kⁿ − c`
(`Kron.irredQ`), which gives an embedding of the number field `ℚ[k]/(f)` in the field
(`nfHom`), and the expression is decided in `ℚ(κ)(x)(exp)` by `Tower.decideExp` over that
number field (`decideExp_spec`); `runExpK` decides for each factor of a factorisation and
answers when the answers agree (`√4`, `∛8`). `exp(√2 x)`, `x exp(∛2 x²)` (elementary),
`exp(√2 x)/x`, `exp(∛2 x²)`, `exp(x)/(x + √2)` (not elementary). `uRun0_spec` is the one
statement with these classes, for fields in every universe (`decideExp_spec` and its relatives
take `{R : Type u} {L : Type v}`: the number field and the model are linked by a ring hom only;
`HasElementaryIntegral.over_ext` and `hasElementaryIntegral_map_iff` cross universes). The
antiderivative is not displayed. Not
covered: several exponentials with a constant (decided by the tool on the tree in `x`, `t`,
`k`, not on the input), a constant with a radical of a function of `x` (`√2 √(x²+1)`), with
a logarithm.
*Sines and cosines as an algebraic constant and one exponential.* With `i = root(−1, 2)` and
`t = exp(i a)`, `sin(k a) = (tᵏ − t⁻ᵏ)/(2i)` and `cos(k a) = (tᵏ + t⁻ᵏ)/2`: a rational
expression in `x` and the sines and cosines of the integer multiples of one polynomial `a` is
read that way (`PE.toUEtrig`; the reading is printed in the tag) and is then an expression of
class (2) above, decided by `Uni.uRun0` (`sin x/x`, `sin(x²)`, `sin(2x)/x`: not elementary).
With exponentials of the multiples of a polynomial `b` too, the expression has the two
exponentials `exp(b)`, `exp(i a)` and is decided by `Tower.decideExpExp` over `ℚ(i)` when
their exponents are independent (`Tower.expIndZNF`, `expIndZNF_sound`): the class `expExpK`
of `uRun0` (`runExpExpK_spec`; `eˣ sin x/x`, `sin x/(eˣ + 1)`, `eˣ/(e^{2x} + sin x)`: not
elementary).
*Sines and cosines of `log x`* (`logTrigDecide`). With `u = log x`, `x = exp u`,
`dx = exp(u) du`, the integrand times `exp u` is a tree in `u`, `exp u`, `exp(i u)`, `i`,
decided by `Tower.decideExpExp` over `ℚ(i)`; the change of variable is inside the theorem
(`decideExpExp_spec_subst` with `c = x`). `sin(log x)`, `x sin(log x)`, `1/(x(1 + sin(log x)))`
(elementary), `sin(log x)/log x` (not elementary).
*Radicals of one radicand with different exponents* (`PE.mergeRootsAll`). `√x` and `⁴√x` in
one integrand are read as powers of one root, `ⁿ√a = (ᴸ√a)^{L/n}` with `L` the least common
multiple of the exponents: a choice of the branch of `ⁿ√a`, which is a part of the reading of
the input and is printed with the answer (the theorems then speak of the expression read that
way). `(1 + x^{1/4})^{1/3}/√x`, `√x ⁴√x` (elementary), `∛(1+√x)/⁴√x`, `√(x²+1) ⁴√(x²+1)` (not
elementary); they were "outside the class: several radicals" in the strict mode.
*A root of a rational function `N/D`, any exponent, `N` or `D` linear*
(`Mixed/KumRatSplit.lean`, `ratSplit_spec`; the reduction `Prep.ratSplit` of `uRun`). Let
`E = C(x, y)` with `yⁿ = N/(αx + β)`. In the algebraic closure of `E`, a differential field
over `E` (`Elementary/AlgDeriv.lean`), take `u` with `uⁿ = αx + β`: `M = E(u)` is closed under
the derivation and finite over `E`, `Y = y u` has `Yⁿ = N(x)`, and `M` is generated over its
constants by `u` and `Y` — the field of `linRad_spec`. The expression with `y = Y/u` is decided
there with `u` as the variable, and integrability is the same over `E` and over its finite
extension `M`. With `N` linear, the same for `1/y`. So the decision is a theorem about the
input expression: `∛(x/(x³+1))`, `⁴√((x³+1)/x)`, `∛((x−1)/(x²+x+1))` (not elementary) — they
were "outside the class: a radicand with a denominator". Without an answer: the curves of
higher genus that this produces (`∛((x²+1)/(x+2))`, a cube root of a sextic in `u`), and `N`,
`D` both of degree at least 2.
*Genus one over `ℚ`* (stages `cubic`, `quartic`). `y³ = λ³x³ + p₂x² + p₁x + p₀` has a rational
point at infinity: with `s = y − λx` the equation is quadratic in `x`, and
`v = 2A(s) x + B(s)` satisfies `v² = B² − 4AC`, a quartic in `s`. A quartic `y² = Q(x)` with a
rational point (a square leading coefficient, or after `σ = 1/(x − x₀)`) has the cubic model
`W² = (2αT − γ)² − 8μT(T² + 2βT − δ)`, `T = y − (μx² + αx + β)`. Both are `quotT`
certificates with `kx = ky = 1`. They decide `x/∛(x³+3x+1)²` (3 s) and shorten
`√(x⁴+x+2)` (0.3 s); `∛(x³+x+1)` itself still gets no answer in two minutes — its three poles
at infinity have residues, and the torsion test of the front end over the field of the poles
is the long part.
The same with `t = x^{k'}` for a proper divisor `k'` of `k` (stage `fermat2`): `w^N = t^A g^B`
with `g = a + b t^{k/k'}`, and `v = w^c t^{−e₁} g^{−e₂}` has `v^N = t^ε (a + b t^{k/k'})`
when `cB ≡ 1`, `cA ≡ ε ∈ {0, 1}`; also with `1/t`. `1/∛(2x⁶+1)²` (0.2 s).
The search (`kumCertsAux`) is depth first and on demand: a change of variables is followed
only when the stages before it have failed.
*A quadratic radicand* (stage `swap`): on `yⁿ = c x² + b₁ x + c₀`, `u = y` and
`v = 2c x + b₁` give `v² = 4c uⁿ + (b₁² − 4c c₀)`, the square root of a binomial; this
decides the even `N` above (`x³ ⁶√(x⁶+2)`, `⁶√(x²+1)`) and `1/((x−1) ∛(x²+1))` (2 s; it was in
the slow list).

**Radicals of sines and cosines** (`√(sin x)`, `1/√(1 + cos² x)`, `√(1 + sin² x)`,
`∛(tan x)`). With `u = tan(x/2)` (or `u = tan x`), `dx = c du`, the integrand is an expression
`e` in `u` and a radical `y`, `yⁿ = p(u)`. `Mixed/KumRescale.lean`: a realization of the curve
for the derivation `c ∂` being given (`c ∂u = 1`), and `e' = ec · e` on the curve (zero test),
a decision of `e'` by `kumFast`, `kumSupPts`, `kumSupMob`, `kumHypPts`, `kumHypMob` is a
decision of `e` for `∂` (`kum_rescale`, and the five `…_rescale_spec`). The elliptic integrals
`∫√(sin x) dx`, `∫dx/√(1 + cos² x)` are "not elementary" by these theorems in 10–100 ms, in the
strict mode too.

**Radicands that are not squarefree** (`∛((x²+1)²)`, `∛(2(x²+1)²)`, `∛((x³+1)²)`). For a
radicand `c qᵏ` with `q` squarefree and `gcd(k, n) = 1`, take `a k + b n = 1` and
`v = y^a q^b`: then `vⁿ = c^a q` and `y = c^b v^k`, a birational change of the curve. It is
checked inside `kum_subst` (the realizations of `yⁿ = c qᵏ` exist: the polynomial is
irreducible), so `kumSupPtsSub_spec` / `kumSupMobSub_spec` decide on the input tree
(`powRadDecide`), in the default and strict modes. In the strict mode a sum whose terms are all
elementary by a theorem on their own trees is elementary (`HasElementaryIntegral.add`):
`2ˣ + 3ˣ + 5ˣ`.

**Fields found for the front ends** (tool code; the front ends re-check what they use).
After the Möbius change that sends a branch point to infinity, the points at infinity of
`yⁿ = p(x)`, `n ∣ deg p`, become poles at a finite place with ordinates `ζ lc(p)^{1/n}`: the
field must contain them. `frontStages` therefore has, after the stages of the dispatcher, five
more by increasing cost, tried at every depth of the certificate search before the next one:
`ℚ(√lc)` with a rational branch point; the cyclotomic field with `lc^{1/n}`; the field of a
root of `p` itself (`x⁸ + 1`: it contains `i`); for `n = 2` the field of a root `α` and `√lc`,
built directly (`sqrtRootField`: `θ = α + √lc` has the minimal polynomial
`p(x − √lc) p(x + √lc)`, and `α` is a gcd over `ℚ[θ]`); a root of `p` over the cyclotomic
field (`rootField`: the root is recovered by a gcd, not by factoring a norm). The verified
irreducibility test of the front ends (`Kron.irredQ`, Kronecker with degree certificates) is
the limit: on norms of composita with small Galois groups it can take minutes, which is why
these stages come last. `√(2x⁴+1)`, `x²/√(2x⁴+1)`, `√(2x⁶+1)`, `⁴√(x⁸+1)`, `∛(2x³−2)`,
`⁴√(x⁴+2)³/x²` are "not elementary" by theorems on the input tree (0.1–4 s; no answer
before). `Algebraic/SupFrontOracleFirst.lean`, `Mixed/KumPolesO.lean`: the cyclotomic front
ends with the torsion oracle before the search for a principal divisor (same
specifications, certificates `supPtsO`, `supMobO`). They were written for the cases where the
search is long over a field of degree 6 (`1/((x−1) ∛(x²+1))`, `∛(x³+x+1)`); there the order
search of the oracle is as long, so `rtb` does not use them.

**Radicals of index 5, and radicands without a rational root.** The number-field front ends
(`kumSupPts_spec`, `kumSupMob_spec`) take the field as a parameter; `rtb` now also offers
`ℚ(ζ₅)` (and `ζ₈`, `ζ₁₀`, `ζ₁₂`), and, when the radicand has no rational root and the index is
at least 3, a branch point in an extension of the field of degree at most 8 (`rootField`:
`NFC.extStep`, then the root by `NFC.rootsInZ`): `⁵√(x⁵+1)`, `∛(x³+2)`, `x³ ⁶√(x⁶+1)` are "not
elementary" by a theorem on the input tree in 0.3–1.6 s (no answer before). Still without an
answer in a minute: `⁴√(x⁸+1)`, `∛(x³+x+1)`, `∛(x⁶+x³+1)`.

**A radical of a polynomial in `log x`** (`1/(x √(log² x + 1))`). The generic check in the
model `ℚ(x)(log x)(y)` did not finish: the derivation polynomial of `log x` is `1/x`, and the
fractions of that model are not reduced. `GenAnti.rad1_elementary_rescale`
(`Mixed/MonoRescale.lean`) is `rad1_elementary` for the derivation `x d/dx`: the variable is
`u = log x`, `x = exp u` is the generator with `t′ = t`, and the candidate is checked against
`x · e`. 5–250 ms. `exp(k x)` is read `exp(x)^k` on this route (`eˣ/√(e^{2x} + 1)`).

**A hyperexponential of sines and cosines** (`exp(sin x)`, `cos x · exp(1/sin x)`,
`exp(tan x)`): `u = tan(x/2)`, `dx = 2/(1 + u²) du`, `t = exp(g(u))` hyperexponential over
`ℚ(u)`. `Tower.decideHexp_spec_subst` (`Computable/SubstTreeHexp.lean`) is `decideHexp_spec`
for the derivation rescaled by `dx/du`: the hypotheses are `c u′ = 1`, `c t′ = (Gn/Gd)(u) t`,
and the tree is in `u`, `t` — the change of variable is inside the theorem, as in
`decideExp_spec_subst`, `decidePrim_spec_subst`.

**Denominators mixing `sin`, `cos` with powers of the exponential**
(`eˣ/(e^{2x} + sin x)`): decided by `Tower.decideExpExp` with the exponential on top
(`decideExpExp_spec`), 4–16 s for the examples tried and more for larger ones; it is the last
resort, after the antiderivative searches (which answer `(2e^{2x}+eˣ+cos x)/(e^{2x}+eˣ+sin x)`
at once). `rtb` computes the full answer and the decision alone side by side, takes the full
one if it is ready within 8 s and otherwise the decision if it comes within 16 s.

**Two constant bases** (`2ˣ + 3ˣ`, `2ˣ/(3ˣ + 1)`, `2ˣ 3^{x²}`). The tower is
`ℚ(M)(L)(x)(exp(L b₁))(exp(M b₂))` over the constant field `ℚ(M)(L)` (two indeterminates,
`RFC.RatFuncC (RFC.RatFuncC ℚ)`); the exponents have no integer relation
(`Tower.expIndZ_lam`), and `Tower.decideExpExp` decides on the tree (`decideExpExp_spec`),
1–4 s. The theorem speaks of any differential field into which `ℚ(M)(L)` maps: for the
functions `2ˣ`, `3ˣ` themselves that is the algebraic independence of `log 2` and `log 3`,
which follows from Schanuel's theorem: `Uni.lam2_embed_real` (`Mixed/SchanuelReal.lean`) embeds
`ℚ(M)(L)` with `L ↦ log c₁`, `M ↦ log c₂` for multiplicatively independent positive rationals,
from the project's one axiom `RTB.Schanuel.schanuel` (the statement proved in `openai/math`) — the
answer line says so. This is a limit of the
method (the transfer from the generic constants), not of the answers: those that only rely on
the non-vanishing of integer linear forms in the logarithms, such as *not elementary* for
`1/(2ˣ + 3ˣ)` (a non-constant residue `1/((log 2 − log 3) 2ˣ)`), hold for the real functions
unconditionally, the ℚ-linear independence of logarithms of multiplicatively independent
rationals following from unique factorization. With one base the
corresponding fact is the transcendence of `log c` (Lindemann; `RTB.Schanuel.transcendental_real_log`,
printed in the certificate line of the `ℚ(L)` routes). Independently of this, a sum
whose terms all have certified antiderivatives is answered term by term
(`HasElementaryIntegral.add`): `2ˣ + 3ˣ + 5ˣ`.

**Verified changes of variables on a radical curve** (`Mixed/KumSubst.lean`). On `yⁿ = p(x)`
let `U`, `V`, `C` be expressions in `x`, `y` — the new variable `u`, the new radical `v`,
`c = dx/du`. The checks are made by the zero test of the curve, inside the theorems, so the
statements are about the input tree and hold on every realization of the given curve; the
derivation is rescaled by `c` (`hasElementaryIntegral_rescale_iff`).

* `kum_subst` (birational): `substCheck` verifies `c u′ = 1`, `v^{n'} = p'(u)`,
  `c · e = ∑ⱼ Aⱼ(u)/D(u) vʲ` and `x = RX(u, v)`, `y = RY(u, v)`. A decision correct for that sum
  on every realization of the new curve is correct for `e`: `(u, v)` is a realization of the new
  curve in the same field. `rtb` uses it for a composite index (`y⁴ = x² + 1`: `w = y²` on the
  conic `w² = x² + 1` parametrised by `u`, `v = y (1 − u²)`, `v² = 1 − u⁴`).
* `kum_quot` (a finite cover): `quotCheck` asks only that `c v′`, `x^{kx}`, `y^{ky}` be rational
  in `u`, `v`. Then `Cc(u, v)` is a differential subfield, a realization of the new curve, over
  which the whole field is finite; the decision is made there and transferred
  (`hasElementaryIntegral_elementary_iff`: a finite extension is elementary). `rtb` uses it for
  the binomial (Chebyshev) substitution `u = y/x` on `yⁿ = a + b xⁿ`, `v = a x^{−n/s}`,
  `v^s = a^{s−1}(uⁿ − b)`: `⁴√(x⁴+1)`, `⁶√(x⁶±1)`, `⁸√(x⁸+1)`, `⁴√(2x⁴+3)`, `x²/⁶√(x⁶+1)` are
  "not elementary" by a theorem on the input tree, 0.1–0.8 s, in strict mode too.
* `kum_ratSub`: when `c · e = A(u)/D(u)` is rational in `u` alone, `e` has an elementary
  integral (`hasElementaryIntegral_rational_in` for the rescaled derivation).
* Front ends after such a change: `kumSupPtsSub_spec`, `kumSupMobSub_spec`, `kumHypPtsSub_spec`,
  `kumHypMobSub_spec`, and `kumSupPtsQuot_spec`, `kumSupMobQuot_spec`, `kumHypPtsQuot_spec`,
  `kumHypMobQuot_spec`, `kumRatSub_spec`.

**One function, one theorem, for the expressions in `x` and one radical `ⁿ√p(x)`**
(`Mixed/KumCert.lean`). A `KumCert` names a verified route on the curve `yⁿ = p(x)` with the data
the route does not compute itself: `fast` (residue-free class), `genus0`, `conic`, `front f`
(a number-field front end `f`: the field, the branch point, the bound), `sub …` (a birational
change of the curve, then a front end), `quot …` (a change of variables onto a quotient curve,
then a front end), `ratSub …` (a change of variables to a rational integrand), `anti A`,
`antiR A` (a checked antiderivative). `KumCert.run c n p e` runs it on the expression tree.
**`KumCert.sound`**: if `c.run n p e = some ans`, then in every realization of the curve
generating its field, `ans = true ↔` the value of `e` has an elementary integral.
`kumDecide cs n p e` tries a list of certificates and **`kumDecide_spec`** is the same
statement, for any list; `KumCert.agree`: two certificates that apply give the same answer.
So for this class the program has the shape "find certificates (tool code, unverified), run
them (verified)": an answer is always right, and no answer means that no certificate of the
list applied. What is missing for the target of the section "The completeness theorem" is the
converse on this class: a proof that the list produced by the tool always contains a
certificate that applies.

*A total decision for this class* (`kumDecideTotal`, `kumDecideTotal_spec`). For `n ≥ 1`, `p`
squarefree of positive degree (`kumOK`) and an expression `e` in `x`, `y = ⁿ√p`, `exp`, `log`
whose tower is certified independent (`frontOKc`, a decidable check),
`kumDecideTotal cs n p hk e h : Bool` tries the certificates `cs` when `e` has no `exp`, `log`,
and otherwise — or when none applies — asks the total integrator `integrateKum`. The theorem:
in every realization of the tower of `e` over the curve generating its field,
`kumDecideTotal … = true ↔` the value of `e` has an elementary integral. No bound, no `none`,
for any list of certificates (`kumDecideTotal_indep`: the list changes the running time, not
the answer). This is the statement of the section "The completeness theorem" for this class;
what it does not cover is listed there (dependent nodes, radicands that are not squarefree
except through `quotT`, several radicals, radicals of non-polynomial functions) — and the time:
`integrateKum` is the slow path, so a query that no certificate answers can take minutes.

*The search inside the total decision* (`Mixed/KumSearch.lean`). The certificate search of the
tool (`kumCertsAux`: changes of variables onto quotient curves, the binomial and three-point
substitutions, cubic and quartic models, then the number-field front ends) is copied into the
library as a **total** function, `KS.kumCertsT` (structural recursion on its fuel, on a copy
`KS.PE` of the tool's expression type), and `kumDecideTotalS cs n p hk e h` runs the
certificates it proposes for `e` before `kumDecideTotal`. **`kumDecideTotalS_eq`**:
`kumDecideTotalS = kumDecideTotal` — on a curve passing `kumOK` a realization generating its
field exists (`MTower.exists_of_base`, `hasBase_of_kumOK`), and there both answers are the
decision (`KumCert.sound`, `kumDecideTotal_spec`). Through the `@[csimp]` lemmas
`totalRN_eq_totalRNS`, `totalR_eq_totalRS` (imported by `Mixed/Unified.lean`) the compiled code
of `Uni.uDecide` runs the search first: the functions, theorems and answers are unchanged, and
with no certificate from outside (`rtb --nocert`) `x/sqrt(x^4+1)`, `sqrt(x^4+x+2)`,
`root(x^4+1, 4)` are decided in milliseconds instead of more than five minutes.

*Changes of variables compose* (`Mixed/KumQuotTree.lean`). The certificate
`quotT U V C RX RY kx ky n' p' e' c'` is a change of variables onto the curve `v^{n'} = p'(u)`
followed by **any certificate `c'`** for the expression `e'` on the new curve. `quotCheckT`
verifies on the given curve that `c u′ = 1`, `v^{n'} = p'(u)`, `c · e = e'(u, v)`,
`c v′ = p'′(u) v/(n' p'(u))`, that `x^{kx}`, `y^{ky}` are rational in `u`, `v`, and that `p'` is
squarefree of positive degree. **`kum_quotT`**: a decision correct for `e'` on every
realization of the new curve is then correct for `e` on every realization of the given one.
The proof builds a realization of the new curve inside the given field:
`exists_mtower_of_raw` (a differential field generated over its constants by `x`, `y` with
`yⁿ = p(x)`, `p` squarefree, is a realization: `yⁿ − p` is irreducible) applied to the
subfield `C(u, v)` with the derivation `c ∂`, over which the field is finite.
`KumCert.sound` is proved by induction on the certificate, for all fields at once.

`rtb` (`kumCertsAux`, `kumAuto`) lists certificates by stages, recursively: the direct ones;
the reduction of the index when only powers `y^{g j}` occur (`v = y^g`); `u = xᵏ`; a radicand
`c qᵏ`; a composite index over a parametrised conic; the binomial substitution `u = y/x`;
`u = y` on `yⁿ = a + b xᵏ` when `k ∣ m + 1` (a rational integrand); each
followed by the certificates of the new integrand on the new curve; then the number-field
front ends. `⁴√((x²+1)³)` is "not elementary" by the composition of two changes of variables
and a front end. `KumCert.sound_rescale`: the same for a rescaled derivation (the radicals of
sines and cosines). A negative answer of
`kumDecide` is printed at once; a positive one lets the other routes look for the
antiderivative, and is the answer if they do not finish (`rtb` runs both side by side, in the
default and in the strict mode).

**One function, one theorem, for the towers of height two and three over `R(x)`**
(`Computable/TowerProblem.lean`). `Tower.Problem R` is a shape of height two (`Tower2Spec`: a
primitive, `exp a(x)`, a hyperexponential) or three (the 15 shapes of `Tower3Spec`);
`Problem.decide p cs e` decides an expression tree. `Problem.decide_spec`: if the certificates
pass and the generators satisfy the equations of the shape in a differential field `L` generated
by them and its constants (`p.Sat`), then `HasElementaryIntegral (e.ev …) ↔ p.decide cs e = true`.
This is the completeness statement in its final form for this class — every rational expression
in `x` and at most two generators of the decided shapes, in any field, with any constants. What
it does not cover is the list of the next section: height four and more, generators whose
certificates fail, algebraic generators, and the antiderivative.

**Changes of variable** (`Elementary/Rescale.lean`, already in the library:
`hasElementaryIntegral_rescale_iff`, *`f` has an elementary integral for `∂` iff `φ f` has one
for `φ∂`* — the substitution rule as a statement about one field with two derivations).
Three uses, 2026-11-27:

* `Computable/SubstTree.lean`: `decideExp_spec_subst`, `decideExpExp_spec_subst`,
  `decidePrim_spec_subst` — the tree decisions for a tower over `R(u)` when the derivation of
  the field is `d/dx` with `dx/du = c`: hypotheses `c u′ = 1`, `c t′ = a′(u) t` (resp.
  `c t′ = η(u)`), and the integrand is multiplied by the tree of `c`. `rtb` uses them for sines
  and cosines with a root of `x` (`x = uᵏ`: `√x sin x`, `sin √x`) and for an arcsine over a conic
  parametrised by `u` (`asin(x)/x`, `acos(x)/x`: `t = asin x` is a primitive of `−2/(1 + u²)`).
* For the other substitutions of the tool that are changes of the independent variable inside
  the field of the integrand (`u = tan(x/2)`, `u = exp(q x)`, the parametrisation of a conic, a
  Möbius map, `x = uᵏ`), when the substituted integrand is decided at once by a theorem, the tag
  of that theorem is repeated as `[after the change of variable
  (hasElementaryIntegral_rescale_iff): …]`. The chain is two theorems; the substituted tree is
  the tool's reading, so these answers are counted separately and are not accepted in strict
  mode.

**Time limit of the tool.** A second sweep (40 integrands) found four runs without end:
`log(1 + sin x)`, `log(tan x)` (the codes of `U` and `U′/U` were not reduced; they are now
reduced by their gcd before the certificates are checked: 1.4 s and 0.3 s), `√(x + √x)` (the
verified check `gCheck` of a candidate with logarithms explodes when a radical stands under a
radical: such candidates are no longer checked, and the answer is certified after the change of
variable `x = u²` instead, 0.1 s) and `⁴√(x⁴+1)` (the total integrator on a curve of genus 3;
now the binomial substitution `t = y/x` of Chebyshev, `binomSub`: on `yⁿ = a + b xⁿ` a monomial
`c x^m y^J dx` becomes a rational function of `t` times a root of index `s ∣ n` of a polynomial
in `t`, here `−t⁴ (t⁴−1)^{−3/2} dt` on a curve of genus one, decided in 0.07 s by
`kumSupPts_spec`, certified after the change of variable).
For what remains, `rtb` now has a time limit in its default mode (`Main.lean`): the full answer
for at most 8 s, then the decision routes alone (`integrateTextQuick`) for at most 8 s, then
`no answer within the time limit`; `--no-limit` removes it, and `--total`, `--witness` have
none. 

**Logarithm of a trigonometric expression** (`log(sin x)`, `log(2 + cos x)`): the shape
`primExp` over `ℚ(i)`, `t₁ = exp(i a)`, `t₂ = log U`, `U ∈ ℚ(i)(x)(t₁)` compiled by `ME.comp`,
`W = U′/U` by the verified operations of the level; `decide3_spec`.

Two candidate generators were added for elementary answers that had no certified
antiderivative (both untrusted, the candidate is checked by `antiCheck` / `antiCheckR`):
`torsCand` — on `y² = p(x)`, `deg p` odd, for `N dx/(D y)` with simple poles at rational points
`(a, ±b)`: a function `g = A + B y` with divisor `n (a, b) − n ∞` is found by linear algebra and
the candidate is `(r/n) log((A + B y)/(A − B y))`
(`(x+1)/((x−2)√(x³+1))`: `(1/6) log(…)`, 0.2 s instead of 18 s through the witness of
`integrateKum` over a number field) — and `twoParam`, the parametrisation
`u = y/(x + b₂)^m` of `yⁿ = c (x + b₁)(x + b₂)^j`, `n ∣ 1 + j` (`⁴√(x(x−1)³)`, `∛(x(x+1)²)`).

A sweep of 60 further integrands in these classes (2026-11-27) found one that did not finish:
`1/(eˣ + sin x)`. The two-exponential procedure `integrateExpExp` works with fractions that are
not reduced two levels deep, and a denominator that mixes `sin`/`cos` with `x` or an exponential
makes its Hermite and residue steps explode. Two changes: integrands with sines and cosines but
no exponential are now decided in the two-level tower `ℚ(i)(x)(exp(i a))` (`decideExp` over
`ℚ(i)`, 0.1 s for `1/(sin x + x)`), and with both an exponential and such a denominator the
tower is taken in the other order, `ℚ(i)(x)(exp(i a))(exp b)`: the denominator is then linear
in the top generator and `decideExpExp` answers in 0.5–2 s (`1/(eˣ + sin x)`,
`1/(eˣ sin x + 1)`: not elementary). When the exponential occurs to a higher power in such a
denominator `rtb` still answers "unsupported" at once (`PE.mixedDen`); deciding those in
reasonable time needs reduced arithmetic in the level `ℚ(i)(x)(t₁)` of the verified procedure. The same sweep led to: trigonometric arguments with a constant term
(`sin(x + 1)/x`), cubes of a primitive and sums over the roots of a polynomial in `x` in the
antiderivative search (`atan(x)²/(1 + x²)`, `atan(x²)`, `atan(1/x)`); one hyperexponential
`exp(g)`, `g′ ∈ ℚ(x)` (`exp(atan x)`: `decideHexp_spec`); a constant base with a polynomial
exponent (`2^(x²)`: `decideExp_spec` over `ℚ(λ)`). `2ˣ sin x`, `2ˣ cos 2x` have a checked
antiderivative from the search (basis around `1/(L² + k²)`), and the non-elementary
`2ˣ sin(x)/x` is decided by `decideExpExp` over the constants `ℚ(i)(λ)`
(`RFC.RatFuncC (NFC.NF M)`; `Computable/ExpIndLam.lean`, `expIndZ_lam`: `λ b₁′` and `i b₂′` have
no integer relation because `1, λ` are independent over `ℚ(i)`). Products of powers of
several bases are read with one base when they are powers of one (`2ˣ 3ˣ = 6ˣ`, `4ˣ/2ˣ = 2ˣ`:
`PE.mergeBases`, printed as `reading: log(2) + log(3) = log(6)` — an identity of the real
logarithms and a hypothesis on the constants of the field). Still unsupported:
`2ˣ + 3ˣ`, `2ˣ/(3ˣ + 1)` (two independent logarithms of constants: their algebraic
independence follows from Schanuel's theorem, `Uni.lam2_embed_real`; decided since, see *Two
constant bases*),
`sin(log x)`, and the denominators that mix `sin`/`cos` with a power `≥ 2` of an exponential. The answers that
had no theorem in it (`log(sin x)`, `exp(sin x)`, `acos(x)/x`, and `√x sin x`, `sin √x`,
`exp(atan x)`, `2^(x²)` which were unsupported) are now covered as described above.

What "certified antiderivative" means for the answers found by the searches: the printed
antiderivative is correct in every differential field in which the generators of the printed
tower satisfy their defining equations and are independent (each transcendental, or of the
stated degree, over the previous ones). Those independence statements are hypotheses of
`Lev.spec` and are not proved here (for the towers of exponentials and logarithms over the line
the total integrator `integrateTF` gives the antiderivative with the independence proved by its
certificate `certC`, and is used first).

**Constants: the descent theorem** (`Elementary/ConstDescent.lean`, 2026-11-27).
`hasElementaryIntegral_const_ext_iff`: *if `E` is generated over `K` by constants, then `f ∈ K`
has an elementary integral over `E` if and only if it has one over `K`* (standard axioms). The
proof: a Liouville form of `f` lives in `K(γ₁, …, γ_m)`, `γⱼ` constants
(`exists_const_gen_liouville`); `K` and the constants are linearly disjoint over the constants
`k` of `K` (`linearIndependent_constants`: differentiate a shortest relation; `pm_injective`), so
the form, cleared of its denominators (`liouville_clear`), is an identity in `K ⊗[k] k[γ]`; by
Zariski's lemma (`exists_algHom_ne_zero`) the finitely generated domain `k[γ]` has a point in the
algebraic closure at which the denominators and the logarithm arguments do not vanish
(`exists_pm_ne_zero`), and the specialized identity is a Liouville form in a finite extension of
`K` (`hasElementaryIntegral_of_liouville_algebraic`).

**From the canonical tower to any differential field** (2026-11-27). The deciders
`Tower.integrateExp_decides`, `integratePrim_decides`, `integrateExpExp_decidesZ`,
`integrate3_decides` are stated in the canonical tower `R(x)(t₁)(t₂)` (iterated `RatFunc`), whose
constants are exactly the computable field `R` (`ℚ`, `ℚ(i)`, `ℚ(λ)`). Three steps carry them to
the value of the expression tree in an arbitrary differential field `L`:

1. *Embedding* (`Elementary/RatFuncTower.lean`). `liftT φ t`: the extension `K(X) → L`,
   `X ↦ t`, of a morphism `φ`; it commutes with the derivations when `t′ = w(t)`
   (`liftT_deriv`). `TowerReal R w₂ w₃ L` (and `TowerReal2`): elements `x, t₁, t₂ ∈ L` with the
   derivatives of the tower, each transcendental over the previous level, generating `L` with
   its constants. `TowerReal.hasElementaryIntegral_iff`: integrability in the canonical tower
   and in `L` agree — the descent theorem. Hence `integrate3_decides_real`,
   `integrateExpExp_decidesZ_real`, `integrateExp_decides_real`, `integratePrim_decides_real`.
2. *Transcendence is proved, not assumed* (`Elementary/TranscReal.lean`). If `t′ = j η` and `t`
   is algebraic over `j K`, then `η` has a primitive in `K`
   (`exists_primitive_of_algebraic`); if `t′ = j η · t`, `t ≠ 0`, then `u′ = n η u` for some
   `n ≥ 1`, `u ≠ 0` in `K` (`exists_unit_of_algebraic_exp`): differentiate the minimal
   polynomial. `x` is transcendental over the constants because `x′ = 1` (`transc_x`). With the
   uniqueness theorems of the canonical tower this gives the realization from the equations
   alone: `exists_towerReal` (general), `exists_towerReal_expExp`,
   `integrateExp_decides_field`, `integrateExpExp_decidesZ_field`,
   `integratePrim_decides_field`.
3. *The reading of the tree is inside the theorem* (`Computable/ExpExpTree.lean`,
   `PrimTree.lean`, `Tree3.lean`, `Tree3Kinds.lean`). An expression tree `e : ME` (atoms `x`,
   the generators, constants of `R`; rational numbers, `+`, `·`, `−`, `⁻¹`) is compiled to codes
   by the verified `ME.comp` and decided:

   | function | class | theorem (any differential field `L` generated by the atoms and constants) |
   |---|---|---|
   | `decideExp a cs e` | `x`, `t = exp a(x)`, over any `R` | `decideExp_spec` |
   | `decidePrim En Ed Iη cs e` | `x`, a primitive `t` of `En/Ed` (`log x`, `atan x`) | `decidePrim_spec` |
   | `decideExpExp a₁ a cs e` | `x`, `exp a₁(x)`, `exp a(x)`, `a₁′, a′` without integer relation | `decideExpExp_spec` |
   | `decide3 (.prim2 …) cs e` | `x` and two primitives | `decide3_prim2_spec` |
   | `decide3 (.expPrim …) cs e` | `x`, a primitive, `exp a(x)` | `decide3_expPrim_spec` |
   | `decide3 (.expExp …) cs e` | `x`, two exponentials independent over the constants | `decide3_expExp_spec` |
   | `decide3 s cs e`, any shape `s` | **all 15 shapes of `Tower3Spec`** | `decide3_spec` (`Tree3All.lean`) |
   | `decide2 (.hyperexp …) cs e` | `x`, a hyperexponential `t′ = (Gn/Gd) t` (`exp(atan x)`) | `decideHexp_spec` (`Tree2All.lean`) |

   Each states `HasElementaryIntegral (e.ev env) ↔ decide… = true` for the value `e.ev env` of
   the tree in `L`; the hypotheses are the differential equations of the generators, `t ≠ 0` for
   exponentials, the executable certificates, and that `L` is generated by the atoms and its
   constants. Nothing is assumed about independence or about the constants of `L`.

`rtb` uses these functions for the answers "not elementary" with sines and cosines
(`decideExp` over `ℚ(i)` without an exponential, `decideExpExp` over `ℚ(i)` with one: tags
`decideExp_spec over Q(i), on the tree in x, t, i`, `decideExpExp_spec, on the tree in x, t1,
t2, i`), with a constant base (`decideExp` over `ℚ(λ)`), with `atan` (`decidePrim`), with two
generators (`decide3`), and with sines and cosines together with one logarithm or arctangent
(`decide3 (.expPrim …)` over `ℚ(i)`: `log x · sin x`; the number field `NFC.NF M` is a constant
field of the three-level deciders by `Algebraic/NFInstances.lean`, `HasNatTest`, `HasRatRoots`). What remains outside the theorems on these routes: the translation of the parsed
formula to the tree (`sin(k a) = (t₂ᵏ − t₂⁻ᵏ)/2i`, `cos(k a) = (t₂ᵏ + t₂⁻ᵏ)/2`, `c^x = exp(λ x)`
— the definitions of these functions in terms of the generators); for a constant base, the
embedding `ℚ(λ) → L`, `λ ↦ log c`, presupposes that `log c` is transcendental (true, not
formalised). For every shape of height two and three the two facts asked by `exists_towerReal`
(at each level, `η` is not a derivative, or `u′ = n η u` has no solution, in the previous level
of the canonical tower) are extracted from the models of the deciders (`tr_of_certs`,
`Tree3All.lean`), so `decide3_spec` needs no independence hypothesis for any of the 15 shapes.

Two limits of what the tag means: the reading of the text (parser,
canonical form `∑ Rⱼ(x) yʲ` of an expression in a radical, sines and cosines as
`(t ∓ t⁻¹)/2i`, `(t + t⁻¹)/2`) is unverified — the theorems speak of the echoed integrand — and
several of these theorems are soundness statements for procedures with a bound, so the tag
certifies the answer given, not that an answer is always given.

The order of work: sweeps of integrands through `rtb` show which class fails next; the class is
then decided *in the library with a theorem*, and the tool route that reaches it is replaced by a
verified one. An entry of `tests/integrals.txt` counts toward the target only when the whole path
from the parsed expression to the answer is covered by theorems.

**The last sweep** (2026-11-30, on the build of 707a43b): the three earlier sweeps re-run in the
four modes — 1607 random integrands (a33), 933 more (a40), and 741 derivatives of elementary
functions that sympy 1.13 does not integrate (a41, all elementary by construction). No wrong answer
in any mode, no two modes disagree, and no a41 input is answered "not elementary". The printed
antiderivatives were checked numerically (about 75 % automatically, the rest by hand). Six sweep
labels were wrong and the tool right: sympy's `risch_integrate` answers "not elementary" for
`exp(x + exp(x))` and three similar integrands (they are in `tests/integrals.txt` now). Decided in at
least one mode, before → after: a33 1403 → 1421 of 1607, a40 768 → 813 of 933, a41 641 of 741
(default mode 1393 → 1411, 760 → 807, 639). One regression was found and fixed: an integrand with a
square root of a quadratic, logarithms and `exp(x²)` went to the conic-on-a-line route first, which
took 53 s; with exponentials that route now comes after `uDecideS` (14 s). One input
(`x²/(x³ + x²(x³ + ½)^{2/3} + ½) + 2x/(x² + ∛(x³ + ½))`) takes 8 GB in `--nocert` before the time limit.
The undecided inputs, by cluster (inputs undecided in at least one mode): arcsines and arccosines
mixed with exponentials, logarithms or radicals (75); radicals of transcendental functions such as
`√(eˣ + 1)` or `√(1 − log²x)` (91); trigonometric functions of a linear argument times a radical (103);
arctangents with radicals (80); trigonometric functions of a transcendental argument not reached by
the nested route, such as `4ˣ log 2 cos(2ˣ)` and `x cos x cos(sin x) + sin(sin x)` (59); superelliptic
radicals of genus > 0, mostly not elementary, such as `(2 + x⁴)^{-1/6}` (42; the cases with `gcd(n, deg p) > 1` since decided, see below); `cˣ` with a logarithm, an
exponential or a radical, even `2ˣ log x` (56; since decided in part, see below); exponentials of algebraic functions such as
`√(x³ + 1) e^{∛x}` (38); trigonometric functions of a linear argument with an exponential or a
logarithm (31).

**`cˣ` over `ℚ(log c)`** (after that sweep): `cˣ = exp(λ b(x))` with `λ = log c` decided over the
constant field `ℚ(λ)` (`Mixed/RatFuncCRoots.lean` gives `RatFuncC` the instances that every height-3
shape of `Tower.decide3` needs; `Mixed/UnifiedCxL.lean`, `cxDecide_spec`: `log c` with the
exponential of a polynomial and a logarithm or an arctangent of a rational function, two exponentials
of independent polynomials, or the exponential of a rational function — `2ˣ log x`, `2ˣ eˣ/x`,
`2ˣ atan x` not elementary, `2ˣ e^{1/(x+2)}` either way). The transcendence of `log c` is the fifth
clause of `Realizes`; the certificate line names it (Hermite–Lindemann, `LogQ` for one constant)
and the theorem that proves it for the real logarithm from Schanuel's theorem
(`Uni.realizes_log_real`; `LogQ`: `Uni.logQ_real`).
Logarithms of rationals that are powers of one base are rewritten as multiples of one logarithm
(`Mixed/UnifiedCxN.lean`, `cnDecide_spec`, under `LogQ`: `(1/2)^{x²} log x`, `(3/2)^{x²} log x`), and
exponentials `c^{p(x)}` that differ by integer powers of the base are merged (`Mixed/UnifiedCxE.lean`,
`ceDecide_spec`, under `ExpHom` and `LogQ`: `2^{x+2} = 4·2ˣ`). Not decided: two independent constants
such as `5^{x/2} 3ˣ…` (that needs the algebraic independence of `log 5` and `log 3`, a consequence
of Schanuel's theorem, `Uni.lam2_embed_real`, not used by this route), and
`cˣ` inside an arctangent, an exponential or a radical with a further square root.

**Arcsines and arccosines with exponentials, logarithms and radicals** (after that sweep;
`Mixed/UnifiedAsinEx.lean`, elementary answers only): the parser reads `asin u` as
`atan(u/√(1 − u²))`; an untrusted search (coefficients modulo a prime, rational reconstruction)
proposes an antiderivative as `q F` plus `ldDecide` logarithms and arctangents of `B/√c`, and the
check `e − R − T ≡ q F′` in reduced normal forms proves the integral elementary (`axCheckF_hei`;
`hei_atanQ`: `B′/(B² + c)` has an elementary integral for every rational `c ≠ 0`). `axS_spec` is in
the shape of `uDecideS_spec`; when the answer depends on the branch of `√(9 − x²) = 3√(1 − x²/9)`
it is given under `RealBranch` (`axB_spec`). 35 of the 75 inputs of the sweep's arcsine cluster are
now decided in the four modes (`(√(9 − x²) + 1) e^{x/2} √(e^{asin(x/3)})/(2√(9 − x²))`,
`−1/(√(16 − x²)(acos²(x/4) + 1))`); the others need two branch plans, dependent exponentials, or
are probably not elementary (this route does not answer "not elementary").
**The "not elementary" side** (after that; `Mixed/UnifiedAsinN.lean`): over the line of the conic, a
primitive `t₁ = atan u` or `log u` with `exp v`, `v ∈ ℚ(x)[t₁]`, is decided by `Tower.decide3` of shape
`expArgPrim` over `ℚ` (`apQ_ok`); a logarithm of a function of `t₁` by the shape `nestedLog`, with the
code of `U′/U` proved correct in every embedding so no `t₂ ≠ 0` hypothesis is needed (`decide3_nestedLog_code`,
`nlQ_ok`); products of exponentials are merged (`mrgRun_ok`); radicals of rational radicands are normalized
first and `asin √x` read through a Möbius map (`asnDC_ok`, `asnDF_spec`, `asnDB_spec` under `RealBranch`).
So `exp(asin² x)`, `log(asin x)`, `x log(asin x)`, `1/(x acos(1/x))`, `eˣ acos √x` and
`exp(asin √x)/(x + 1)` are proved not elementary; 45 of the 75 inputs of the cluster are now decided in the
four modes. The rest need two different conics, genus ≥ 1, or three primitives.
**Arcsines over two different conics** (after that; `Mixed/UnifiedAsin2.lean`, in the shape of
`uDecideS_spec`): `asin(x/2)` beside `√(1 − x²)` lives on the compositum of two conics, a curve of
genus `0` when `a b/gcd(a, b)²` has at most two branch points and of genus `1` otherwise. Genus `0`:
the first conic read on a line, the second radical normalized and its conic read on a line of the
first (`asnD2_spec`, the readings composed), then the deciders over the line, both answers
(`asin(x)/√(x² + x)`, `asin(x) asin(2x + 1)`, `exp(asin x)/√(x + x²)` not elementary). Genus `1`:
over the line of the first conic the arcsine is `atan R(w)` with a rational derivative and the second
conic the square root of a quartic; a non-constant residue at a rational value of the arctangent
proves the integral not elementary (`resAtanUD_spec`: `atan u`, `u ∈ ℚ(x)`, over any radical curve,
the hypotheses of `not_elementary_prim_curve` checked; `asnRes_spec`): `1/(√(4 − x²) asin(x/4))`,
`1/(√(9 − x²) acos²(x/2))`, and in `x` itself `1/(√(x⁴ + 1) atan(x²))`. Elementary answers: two
square roots each on its real branch, the two hypotheses `RealBranch` about the original values
(`brRun2_spec`, `axB2_spec`), and `x` among the proposed antiderivatives (`axBX_spec`), which
decides the three-primitives input `1 + B′/(B² + 1)`, `B = log(2x² + 2x + 2) + asin(x/2)`.
48 of the 75 inputs of the cluster are now decided in the four modes (`1/(√(4 − x²) asin(x/4))`, the three-primitives input and `√x/(3√(1 − x²/9) acos²(x/3)) + 2x acos(x/4)/(x² + 1) − …` besides the 45). The others need Risch over
two primitives on an elliptic function field (`acos x acos 2x`: the polynomial part is an elliptic
integral plus multiples of the arcsines), the Risch equation `b′ + b/√(9 − x²) = 1/√(4 − x²)` on the
biquadratic field (`exp(asin(x/3))/√(4 − x²)`, which the automorphism `√(4 − x²) ↦ −√(4 − x²)`
reduces to a rational one over the line of the first conic), or primitives over `√(1 − x⁴)`.
**Two arcsines over a compositum of genus 1** (after that; `Mixed/AsinTPCore.lean`,
`Mixed/UnifiedAsinTP.lean`, in the shape of `uDecideS_spec`): `acos(x) acos(2x)` lives on the
compositum of two conics of genus `1`. Over the line `w` of the first conic (`asnDC`) the integrand is a
polynomial in two arctangents with coefficients in `F = ℚ(w, y)`, `y² = P(w)` a quartic, one
arctangent with a derivative in `ℚ(w)`, the other in `ℚ(w) y`. An untrusted reduction removes the
leading terms by limited integration in `F` (an ansatz for each part in `y`), and the identity
`e = (q H)′ + R` is checked in the normal forms of `UnifiedAsinEx` (`tpChk_val`). A remainder in `F` is
decided by `uDecideS` in its own field, the arctangents put back by `zsum_spec` (`tp1_ok`, both
answers): `acos(x) acos(2x)`, `x² asin(x) asin(2x)`, `asin(x) asin(x/2)` are not elementary (the remainder
`(8x² − 5)/(2√((1 − x²)(1 − 4x²)))` of the first has a nonzero class of the second kind). Otherwise
the leading coefficient of `R` is refuted (`tp_not_elem`): Liouville's theorem at the two primitives
(`lead_cond`, the coefficient equations of `coeffs_step_primitive`) forces it to be `d′ + k_b η_b + k_t η_t`,
`d ∈ F`, and that relation fails in its even part under `y ↦ −y` (a proper fraction with squarefree
denominator not proportional to `η_e`: `even_cert`) or in its odd part (`d₁′ P + d₁ P′/2` never has a
simple pole at a prime not dividing `P`: `no_simple_pole`, `odd_cert`); the same two certificates prove
the two arctangents transcendental. `x acos(x) acos(2x)` (the coefficient `(3/16) η` of the second
arcsine at the first), `asin(x) asin(x + 1)/(x + 1)`, `asin(x) asin(x + 1)/√(1 − x²)` are not elementary
(`tp2At_spec`, `asnTPS_spec`). 54 of the 75 inputs of the arcsine cluster are now decided in the four
modes; `eˣ acos(x) acos(x + 1)` (a Risch equation over the tower) and `exp(asin(x/3))/√(4 − x²)` (the
Risch equation `b′ + b/√(9 − x²) = 1/√(4 − x²)`, whose reduction by `y ↦ −y`, `QuadSplit.quadConj`, still
needs the exponential step over `F(θ)` and the transcendence of `e^θ`) remain.
**The exponential of an arcsine beside a second conic** (after that; `Mixed/AsinExCore.lean`,
`Mixed/UnifiedAsinXP.lean`): `exp(asin(x/3))/√(4 − x²)` lives on the same compositum of genus `1`. Over
the line `w` of the conic of the arcsine the integrand is a Laurent polynomial in `τ = exp(c θ)`,
`θ′ ∈ ℚ(w)`, with coefficients in `F = ℚ(w, y)`, checked in the normal forms of `UnifiedAsinEx`. Taking
the tower in the order `F ⊂ F(τ) ⊂ F(τ)(θ)`, Liouville's theorem at `θ` and then at `τ`
(`liouville_step_primitive`, `rde_step_exponential_laurent`) turns an elementary integral into a
solution `b ∈ F` of `b′ + k η b = c_k` for every power `k ≠ 0`; its even and odd parts in `y` are Risch
equations over `ℚ(w)`, `b₀′ + k η b₀ = c₀ₖ` and `b₁′ + (P′/(2P) + k η) b₁ = c₁ₖ`, refuted by the verified
rational solver `rdeRationalW` (`EXC.ex_not_elem`; `τ` is transcendental over `F` by the monomial
certificate of `η` applied to the even part and to the norm of the odd part, `θ` over `F(τ)` by the even
certificate of `θ′`). When every equation is solved, `e = (q H)′ + g` is checked and the remainder
`g ∈ F` is decided by `uDecideS` (`asnXPS_spec`, both answers): `exp(asin(x/3))/√(4 − x²)`,
`√(4 − x²) e^{asin x}`, `e^{asin(x/2)}/√(1 − x²)`, `e^{2 asin x}/√(4 − x²)` are not elementary. **Second-kind
leading coefficients** (`Mixed/UnifiedAsinTPD.lean`): where the reduction of two arcsines stops at a
leading coefficient `a`, Liouville's theorem makes `a = d′ + k_b θ_b′ + k_t θ_t′`, which has an
elementary integral; so when `uDecideS` finds that `∫ a` is not elementary (a residue-free class of the
second kind on the elliptic curve), neither is the whole integral (`TPC.tp_not_elem_D`,
`asnTP3S_spec`): `asin(x)² asin(2x)`, `x asin(x) asin(2x)/√(1 − x²)`, `acos(x)² acos(2x)`. 55 of the 75
inputs of the arcsine cluster are decided in the four modes; `eˣ acos(x) acos(x + 1)` (the same
argument over `F(eˣ)`, with a reduction whose coefficients are Laurent polynomials in `eˣ`) remains.
**Two arcsines and an exponential; one arcsine over `y² = 1 − x⁴`; constant nodes** (after that;
`Mixed/AsinTXCore.lean`, `Mixed/UnifiedAsinTX.lean`, `Mixed/UnifiedCstGen.lean`): `eˣ acos(x) acos(x + 1)`
is read over the line `w` of the first conic as a polynomial in two arctangents whose coefficients are
Laurent polynomials in `τ = exp(g)`, `g ∈ ℚ(w)`, over `F = ℚ(w, y)`. With `τ` first in the tower,
`F ⊂ F(τ) ⊂ F(τ)(θ_b) ⊂ F(τ)(θ_b)(θ_t)`, the arctangents stay transcendental (a derivative in `F(τ)` of an
element of `F` is one in `F`), `lead_cond` applies over `F(τ)`, and Liouville's theorem at `τ` turns the
leading coefficient into Risch equations `b′ + k g′ b = c_k` over `F`, whose even or odd parts are refuted
by `rdeRationalW` (`TXC.tx_not_elem`, `asnTXS_spec`; the reduction, untrusted, solves those equations and
the limited integrations, and `e = (q H)′ + R` is checked; a complete reduction leaves a remainder in `F`
decided by `uDecideS`): `eˣ acos x acos(x+1)`, `eˣ asin x asin 2x`, `e^{2x} acos x acos 2x` are not
elementary, their derivatives plus `1/√(1−x²)` are. `acos(x²)²/(x+1)` (`TXC.p1_not_elem`, `asnP1S_spec`):
`θ′ = −2x/√(1−x⁴)` has no finite pole, so `θ` is shown transcendental over `ℚ(x, y)` by the verified
solver on the odd part `b′ + (p′/(2p)) b = θ′/y` (the homogeneous equation by `(b²p)′ = 0` and
`no_sq_poly`), and the leading coefficient `1/(x+1)` is not `d′ + κ θ′`. A constant node such as
`exp(2/3 + √6/2)` is replaced by a fresh `exp(k)`, an arbitrary nonzero constant, over the field of
constants (`cgen_core`, `cgN_ok`): a41#158 becomes the exact derivative of `atan(x² + asin(x²) + c)`
found by `axS` (the search modulo its prime had no `√6`). 58 of the 75 inputs of the arcsine cluster are
decided in the four modes; `exp(asin(x²))` (an odd `θ′`: a coupled Risch system) and a41#157 (`exp(√6) =
exp(√6/2)²`, a relation of the function semantics) remain.
**The substitution `u = x²`; two forms of one radical; dependent constant exponentials; two square
roots merged** (after that; `Mixed/UnifiedEvenSub.lean`, `Mixed/UnifiedAsinB.lean`,
`Mixed/UnifiedAsinMG.lean`): over `y² = 1 − x⁴` the derivative of `asin(x²)` is odd in `y`, so the Risch
equation of `exp(asin(x²))` is a coupled system over `ℚ(x)`. With `u = x²` as the variable the field is
the same, `ℚ(x, y) = ℚ(u, √u, √(1 − u²))`: the reading `esig` writes `x` as the node `√u` (of value `x`),
every node-free subexpression that is an even rational function of `x` as a rational function of `u`,
carries the other nodes along, and rescales the derivation by `1/(2x)` (`evRun_ok`, for any correct
decision function, by `hasElementaryIntegral_rescale_iff`); the integrand becomes `exp(asin u)/(2√u)`, a90's
setting, decided by `asnXP` (`asnEvS_spec`): `exp(asin(x²))`, `exp(2 asin(x²))`, `x² exp(asin(x²))` are not
elementary, `x exp(acos(x²))`, `x³ exp(asin(x²))` are. When the integrand also writes `√(1 − x⁴)` in a
second syntactic form, one form is replaced by the other under `RealBranch` first (`asnEvBS_spec`; the
same in front of a93's `P1.p1D`, `asnP1BS_spec`). a41#157 is `B′/(B² + 1)` with the denominators expanded
and `exp(4/3) exp(√6)` in place of `(exp(2/3) exp(√6/2))²`: in the function semantics, `exp(c₂)` is replaced
by `exp(c₁)ᵏ` when `c₂ = k c₁` on linear forms in one atom (`xdRun_okF`, from `ExpRel`), and the integrand
is padded with `T − T`, `T = B′/(B² + c)` read off a denominator quadratic in the arctangent (untrusted,
the same value and nodes, `padRun_ok`), so that `axS` finds and checks the antiderivative
(`axBCF_spec`, elementary only, under `RealBranch`). `acos(√x) acos(x)/x` has three square roots
(genus 1): `acos(√x) = atan(√(1 − √x²)/√x)` is read as `atan(M/x)`, `M` a new node `√(x − x²)` of value
`√x √(1 − √x²)` (both identities checked in the normal forms of `AX`, `zeroT_val`, `mg_core`); the new
expression generates the field without `√x`, a square root of one of its elements, so the decision there
is the decision (`subG_spec`, `mgRun_ok`), by `asnD2` over two conics of genus 0 (`asnMG_spec`). 61 of the
75 inputs of the arcsine cluster are decided in the four modes; the three-primitive inputs (#1486, #829,
#822, #823) and a84's "rest" list remain.
**Quotient antiderivatives over several primitives; the arctangent of a sum of three primitives**
(after that; `Mixed/UnifiedAsinQ.lean`, `Mixed/AsinS3Core.lean`, `Mixed/UnifiedAsinS3.lean`): the
exact derivatives of the arcsine cluster whose antiderivative is a quotient over a sum of primitives
(`x/atan(√(x − 2)) + asin(x/3)³/(exp(2x + 1) + asin(x/2))`, `(exp(√x) + acos(x/2) + atan(x + 2)³)/(x +
log(atan √x))`) were outside the proposals of `AXS.cands`, whose columns `u t/u′` use the atoms `u` only.
`AXQ.candsQ` (untrusted) proposes `N/D` for the bases `D` of the squared factors of the denominators and
the numerators `N` read off the transcendental factors of the terms, these monomials themselves
(`exp(2 − 2x) asin(x/3)/exp(x)`), the nested radicals (`√(√(2x² + x − 1) + asin(x/2))`), and, beside the
arctangent terms, logarithmic terms `c u′/u` of the atoms (`log(log(…)) + log(asin(x/3)) + (4/3) log x`),
coefficients modulo a prime with rational reconstruction; the check `axCheckK` is `axCheckF` with two
levels of elimination in the nonzero test (`1/(exp(2x + 1) + asin(x/2))`: if `B = 0` then `B′ − 2B = θ′ −
2θ = 0`, whose derivative is a nonzero algebraic function) and the logarithmic terms (`lgUE_hei`)
(`axCheckK_hei`; `axQ0_spec`, `axQ1_spec`, `axQ2_spec` on zero, one or two `RealBranch` plans;
`axQD_spec` after `normDep` in the function semantics, `exp(4x² + 8x − 4) = exp(2x² + 4x − 2)²`); elementary
only, early in `refTextE`. #1486, `(B′ + 1/((x − 1)² + 1) − 1/((x − 3)² + 1))/(B² + 1)` with `B = log x +
asin(x/2) − atan(x − 1)`, is decided *not elementary* by the residue at `B² + c`: in the tower `C(w) ⊂
C(w)(t₁) ⊂ C(w)(t₁)(t₂) ⊂ C(w)(t₁)(t₂)(B)` of primitives (transcendental by limited integration: a nonzero
`3 × 3` minor of the numerators `Nᵢ` of `tᵢ′ = Nᵢ/L`, `L` squarefree, and `eq_zero_of_deriv_eq_proper_fraction`,
`lim_cert`) the residue polynomial of `g/(B² + c)` is `ρX`, `ρ = −g/(2c B′)`, and the library's residue
test (`residueTest_step_primitive`) gives `X² + c ∣ 2ρ′X²`, so `g/B′` would be a constant
(`top_residue`), refuted by two coefficients of `g_n L` and `g_d M` (`s3_not_elem`); the decider
computes and checks the data (`s3D_spec`), directly or after the conic of the arcsine is read on a line
(`asnS3_spec`). 67 of the 75 inputs of the arcsine cluster are decided in the four modes; the eight left
are not elementary and need Risch over towers with an exponential or with several radicals beside the
primitives (#823, #705, #544, #581, #794, #1233, #1316, #1507).
**A part split off and decided in a smaller field** (after that; `Mixed/UnifiedSplitN.lean`,
`Mixed/UnifiedSplitNP.lean`): three of the eight inputs left in the arcsine cluster are an exact derivative
plus a part that an existing decider handles once it is written in a smaller field. A plan (untrusted,
`SPX.plans`: the integrand expanded into terms, one sum factor at a time so that `(U² + 1)/(U² + 1)` cancels
first) proposes an expression `g`, fresh nodes with values in the field and a constant `κ`: two square roots
merged into one (`√(11 − x²)/√(9 − x²) = M/(27(1 − x²/9))` with `M = √(81(1 − x²/9)(11 − x²))`, of value
`9√(1 − x²/9)√(11 − x²)`), logarithms of roots rescaled (`log((−x² − 2x − 1)^{1/4}) = log(−x² − 2x − 1)/4`),
exponentials of one polynomial written as powers of one exponential (`exp(4x + 2) = κ T²`, `exp(2x + 2) = κT`,
`T = exp(2x)` of value `exp(4x + 2)/exp(2x + 2)`, `κ = exp(2x + 2)²/exp(4x + 2)`). The check (`Plan.ok`): each
fresh node is realized by its value (zero tests in the normal forms of `AX`), `κ′ = 0`, `κ ≠ 0`, the nodes of `e`
can be put back one at a time over the field of `g`; then `e − κ g[σ]` has an elementary integral (an exact
derivative of a monomial checked by `axCheckK`, `uDecideS` or `axDQ`, on a simplification of the same value,
`simpRun_ok`) and `g` is decided by `uDecideS` or `asnDF` in its own field, which `zsum_spec` turns into the
decision in the field of `e` (`spxRun_ok`, for every plan; `spxB_spec`: after the real branch of the radical of
the arcsine and the normalization of dependent exponentials, in the function semantics under `RealBranch`).
#705 (`… + 4(x + 1)√(11 − x²) U/(√(9 − x²)(U² + 1))`, `U = exp(2x² + 4x − 2)`: a non-constant residue at
`U = ± i`), #544 (`(2 e² T² − 2 e² T)/asin(x/2)` beside exact derivatives: a Risch equation with a pole at
`θ = 0`) and #794 (`(4/(3x)) M/L` for two logarithms of fourth roots: a non-constant residue at `L = 0`) are
*not elementary* in the four modes (0.8–2.2 s); 70 of the 75 inputs of the arcsine cluster are decided. The
route is last in the chain of `refTextE`. The five left need new theory: the residue at the non-constant point
`exp(2x + 1) = −asin(x/2)` over two arcsines (#823), a primitive over a base field of degree 32 (#581, by the
trace), and radicals or quadratic poles of primitives (#1233, #1316, #1507).
**A double pole at a non-constant point; `log θ` by parts and a pole at `θ = 0`** (after that;
`Mixed/AsinRSCore.lean`, `Mixed/UnifiedAsinRS.lean`, `Mixed/AsinLogCore.lean`, `Mixed/UnifiedAsinLog.lean`):
two more inputs of the arcsine cluster are decided. #823 is `(θ₃³/B)′ − 2θ₂′θ₃³/B²` beside the derivative of
`x/atan(√(x − 2))`, `B = exp(2x + 1) + asin(x/2)`, `θ₃ = asin(x/3)`. The residue at the non-constant point
`t = −β` of a primitive `t` (`lin_residue`, any base field): a Liouville form of `A(t) + a₂/(t + β)² + a₁/(t + β)`
forces `ρ = (a₁ + (a₂/δ)′)/δ`, `δ = (t + β)′`, to be a constant (the Hermite step, then
`residueTest_step_primitive` at `X + β`). Over a93's tower `C(w, y)(τ)(b)(t)` (`rs_not_elem`), `ρδ³ = a₁δ² +
a₂′δ − a₂δ′` would then be a polynomial in `b` of degree 0 over `F(τ)`; a coefficient of a power `k ≥ 1`, a
Laurent polynomial in `τ` with a nonzero coefficient, refutes it. The reading (`RS.decomp`: the integrand as
`N/Bᵐ` over `F[τ, τ⁻¹]`, the factors `B` stripped by synthetic division, `N` expanded at `t = −β`) is untrusted
and checked by zero tests in the normal forms with two levels of elimination (`rsCore_spec`); the route
(`rsB_spec`) takes the real branches of the two forms of the radicals, the split of `SPX` (its remainder checked
at two levels, `simpRunK`) or the whole integrand, and the conic on a line. #581 is `(G log θ)′ + g/θ + h`,
`θ = acos(x/4)`, `G = (2/3)(3x − 1)^{1/4}`: the integration by parts against `log θ` (`G` proposed for a
coefficient `c·root(n, p)ᵏ`, `e = (qGL)′ + e₁` checked, `tpRem_ok`), then over `C(w)` and the radicals
(`ac_not_elem`): `θ` is transcendental over `F₀ = C(w)(radicals)` because the trace down to `C(w)`
(`trace_deriv`) would make the proper fraction `θ′` a derivative in `C(w)`, and the residue `g/θ′` at `θ = 0` is not
constant (`nzTK`, a nonzero numerator in the normal form). Both *not elementary* in the four modes (#823 3.6–5.0
s, #581 6.9–10.4 s); 72 of the 75 inputs of the arcsine cluster are decided. Left: #1233 (Rothstein–Trager at
`xθ₃² + θ₂²` over two conics and a logarithm), #1316 and #1507 (square roots of primitives: Kummer components
over a tower of primitives).
**A quadratic pole in the top arcsine; the square root of a logarithm split off** (after that;
`Mixed/AsinQRCore.lean`, `Mixed/UnifiedAsinQR.lean`, `Mixed/AsinQKCore.lean`, `Mixed/UnifiedAsinQK.lean`): two
more inputs of the arcsine cluster are decided. #1233 is `(θ₂ − (x + 1) log(2x + 2)/√(4 − x²))/(θ₂² + xθ₃²)`,
`θ_k = asin(x/k)`. The residue at `t² + a` of a primitive `t` (`quad_residue`, any base field): a Liouville form
of `A(t) + (β₁t + β₀)/(t² + a)` with `Δ = 4η²a + a′² ≠ 0` forces `ρ₀ = (2ηaβ₁ + a′β₀)/Δ` to be a constant (the
residue polynomial `ρ₁X + ρ₀`; `X² + a` divides `T(r, X² + a) ≡ 2ρ₀′X − 2ρ₁′a − ρ₁a′`, a polynomial of degree at
most 1). Over the tower `C(w, y)(ℓ)(b)(t)` (`qr_not_elem`: `ℓ` a logarithm, its even derivative and that of the
even arcsine over one squarefree denominator with two coefficients not proportional, the odd arcsine by
`odd_cert`), `N = 2ηaβ₁ + a′β₀ = κΔ` would be an identity of polynomials in `b` over `F(ℓ)`; a power of `b`
present in `N` and absent from `Δ`, whose coefficient is a polynomial in `ℓ` with a nonzero coefficient,
refutes it. The reading (`QR.qrB`) is syntactic: `e = U + W·D⁻¹` (`linZ_val`), `D = c₂(t² + a)`, `W =
c₂(β₁t + β₀)`, `U = P(t)` checked by zero tests; the constant `log 2` beside `log(x + 1)` is absorbed into
`ℓ = log(x + 1) + log 2`. #1507 is `θL₁′/(2√L₂) + √L₁ θ′`, `θ = asin(x/2)`, `Lᵢ = log pᵢ`: with `y = √L₂`,
`e = U + W y` (`U`, `W` free of `y`, checked by a zero test), and `y` is not in the field `N` of the other nodes
(`y_not_mem`: `θ`, `L₁`, `L₂` primitives with a nonzero `3 × 3` minor of their derivatives, `L₂` transcendental
over `C(w)(θ)(L₁)` and over the roots of its elements, `Transcendental.extendScalars`, and a transcendental is
not a square in `N₁(L₂)`), so `∫ e` elementary would make `∫ U` elementary over `N`
(`hasElementaryIntegral_quadratic_split`, `quadG_spec`); `U = √L₁ θ′` is decided not elementary by `uDecideS`
in its own field. Both *not elementary* in the four modes (#1233 0.2–0.5 s, #1507 2.6–2.9 s); 74 of the 75
inputs of the arcsine cluster are decided. Left: #1316 (`√(atan θ₃)` beside a third arcsine on a curve of genus
1: a Kummer component over a nested primitive).
**The last input of the arcsine cluster; #581 as one monomial residue** (after that; `Mixed/UnifiedMonoLD.lean`,
`Mixed/UnifiedAsinLogM.lean`, `Mixed/AsinAKCore.lean`, `Mixed/UnifiedAsinAK.lean`): #1316 is
`θ₃′/(2√A (θ₅² + 1))`, `θ_k = asin(x/k)`, `A = atan θ₃`. With the top arcsine `t = θ₅` above `z = √A`, the tower is
`F = C(w, y) ⊂ F(b) ⊂ F(b)(A) ⊂ M = F(b)(A)(z) ⊂ M(t)` (`b = θ₃`, `F` the curve of the two conics, genus 1), and
the integrand is `U + β₀/(t² + a)` with `β₀ = G/z`, `G ∈ C(w, y)` nonzero. The residue test at `t² + a`
(`quad_res0`, the coefficient of `X⁰` of `QRC.quad_residue`'s computation) makes `β₀/t′` a constant, so `z` would
lie in `F`; but `A` is transcendental over `F(b)` (`no_quad_pole`: a derivative in `F₀(t)` has no part `β/(t² + a)`,
by `deriv_eq_poly_add_proper`; `A′ = θ₃′/(1 + θ₃²)` has one) and a transcendental is not a square
(`not_sq_adjoin`), while `t` stays transcendental over `M` (`liouville_step_primitive` for `A`, `no_quad_pole`
again, the even and odd certificates of `tp_not_elem` for `b` and `t`, `Transcendental.extendScalars_of_isIntegral`
over the quadratic step): `ak_not_elem`. No Kummer component or Risch equation is needed when the square root
sits below the pole. The decider (`AK.akB`, `akB_spec` under `RealBranch`) reads `e = U + W·D⁻¹` (`linZ_val`),
`D = c₂ z (t² + a)` and `W = G` checked by zero tests; `A = atan(s·b)` is allowed. #581 (`log θ` by parts, then
the residue `g/θ′` at `θ = 0`) took 7–10 s in the normal form of `(g/θ′)′`, a sum of 44 terms after the conic is
read on a line: the terms are now regrouped by their root factors into one monomial `R(w) ∏ yᵢ^{kᵢ}`
(untrusted, `LG.monoG`), the existing zero test `e ≡ g/θ + h` is made with it, and `(g/θ′)′ ≠ 0` follows from its
logarithmic derivative, a rational function with a nonzero numerator (`ML.monoLD_spec`, `acCoreM_spec`,
`lgBM_spec`). Both *not elementary* in the four modes (#1316 0.4–0.6 s, #581 0.4–0.6 s); 75 of the 75 inputs of
the arcsine cluster are decided.

**Trigonometric functions of transcendental or non-linear arguments** (after that sweep;
`Mixed/UnifiedNestEx.lean`, `nestXDecide_spec`, elementary answers only, same statement as
`nestDecide_spec`): an untrusted search proposes exact derivatives, substitutions `u = g` and
integrations by parts `F = (t/u′) u` with a remainder decided by the other routes; the check
`f − R = q F′` uses a normal form that knows more atoms to be nonzero (`sin a`, `log a`, `atan a` with
`a′ ≠ 0`; `p(cos a)` with `p(±1) ≠ 0`; products of nonzero factors). 27 inputs of the sweep's two
nested-trigonometric clusters are now decided in the four modes, among them
`x cos x cos(sin x) + sin(sin x)` and `∛2 (2x − 1) cos(∛(2x² − 2x))/(3 x^{2/3} (x − 1)^{2/3})`. The "not
elementary" direction for `exp(i g)` over a tower of height 2 is now given by `tDecideAE_spec` (below);
height 3 and more needs a tangent level `tan(g/2)` in the mixed towers, not yet built.

**Sines and cosines with radicals** (after that sweep; `Mixed/UnifiedRadNormG.lean`,
`Mixed/UnifiedTrigRadEx.lean`, elementary answers only): a radical of a rational expression in the
nodes is normalized to a polynomial radicand (`root(n, P/(M Q))` replaced by `root(n, P H)/G` with
`Gⁿ = M Q H` checked exactly; `rn_add`, `rnRun_ok` for any correct decider), then an antiderivative
proposed by the library (monomials in the atoms times the radicals, parts, arctangent terms) is checked
in normal forms over a compact context of the nodes (`ckC_hei`); the readings are `u = tan(x/2)`
(`trxH_spec`), `u = b` (`trxS_spec`) and `exp(i b)` (`trxU_spec`), each guarded numerically against the
input. 37 inputs of the sweep's cluster are now decided in the four modes
(`x cos x/(2√(sin x + 1)) + √(sin x + 1)`, `(3x(x + sin x) − x cos x − 2x − sin x) eˣ/(3(x(x + sin x))^{4/3})`).
This route and the previous one come last in the chain; on inputs that remain undecided their searches
can run to the time limit where the tool used to answer "outside" at once (on that cluster, 12 timeouts
instead of 2 in default mode).

**Sines and cosines over a tower of height 2, both answers** (after that sweep;
`Mixed/UnifiedTrigArg.lean`): with `i` adjoined, `exp(i b)` for `b ∈ ℚ(x)[t₁]` is an exponential
level over `ℚ(i)(x)(t₁)`, and `Tower.decide3` already decides both ways over any computable
constant field, `ℚ(i)` included (shapes `expArgExp`, `t₁ = exp a₁`, and `expArgPrim`, `t₁` a
logarithm or an arctangent). The new piece is the bridge from the expression to these shapes
(`argCode`, `arg_w₃`, `decide3_expArgExp_code`, `decide3_expArgPrim_code`) and the reading through
`exp(i b)` (`tDecideAE_spec`, in the shape of `tDecideKK_spec`). So `(4x + eˣ) cos(4x² + eˣ + 2)`,
`x eˣ cos(eˣ/(x + 2))/(x + 1)²`, `cos(x log x)`, `sin(log² x)` and `cos(x atan x)` are proved not
elementary, and the matching derivatives elementary. Height 3 (`e^{2x} cos x cos(x² + x)`: `x`, `e^{2x}`,
`e^{ix}`, `e^{ix²}`) and tangents over curves still need a tangent level in the mixed towers
(designed, not built: `tan(b/2)` with the coupled system for the special part `1 + t²`).

**Sines and cosines over height 3 when `x` occurs only in `eˣ`** (after that; `Mixed/UnifiedTrigHexp.lean`,
both answers): in `cos(eˣ) cos x` take `v = eˣ` and the derivation `v⁻¹ d/dx`; then `e^{ix} = vⁱ` is
hyperexponential over `ℚ(i)(v)` and `exp(i v)` exponential, the shape `expHexp` of `Tower.decide3`, and
the whole field is that one with the logarithm `x` of `v` on top, an elementary extension
(`decide3_expHexp_nat`, `decide3_expHexp_log`, `ehDecide_spec`, `tDecideEH_spec`). Integer multiples
`cos(k b)` of one argument and a factor `exp(−a)` beside `exp a` are read too (`negExpD_ok`, `aeDecide_ok`,
`tDecideNA_spec`). So `cos(eˣ) cos x`, `eˣ cos(eˣ) sin x`, `e⁻ˣ cos eˣ`, `cos(2eˣ) cos eˣ` and
`sin(3eˣ)/sin eˣ` are proved not elementary in the four modes. Gates refuse denominators that are sums of
sines and cosines of the top argument (beyond degree 1), on which `decide3` over `ℚ(i)` does not finish.
`e^{2x} cos x cos(x² + x)` (three independent exponentials), `x cos(eˣ) cos x` and `cos(e^{2x} + eˣ) sin 3x`
are still refused; the design notes (`notes/tangent-level-design.md`, §5) give the next steps.

**Sums of exponentials of polynomials over `ℚ(i)`, and the variable `e^{αx}`** (after that;
`Mixed/ExpPolySum.lean`, `ExpPolyDep.lean`, `UnifiedExpPolySum.lean`, `UnifiedTrigHexpA.lean`, both answers):
`e^{2x} cos x cos(x² + x)` read through `exp(i b)` is a sum of terms `a(x) exp(q(x))` over `ℚ(i)`. If such a sum
has an elementary integral, so has every term that is alone with its character `q′ ≠ 0`
(`hasElementaryIntegral_term_of_sum'`: a basis of the group of the characters, the strong Liouville theorem,
then the tower of exponentials level by level, down to a Risch equation in `C(x)`); each term is decided by
`Tower.decideExp` in the field of `x` and `exp q`, of which the whole field is an elementary extension
(`decideExp_exps`, `xpDecide_spec`, `tDecideXP_spec`). The nodes may be dependent (`cos x cos x² cos(x² + x)`,
`cos x² cos(x² + 1)`, now unconditional). And `cos(e^{−x}) cos x`, `cos(e^{2x}) sin 3x` are the shape `expHexp`
in the variable `v = e^{αx}` (`tDecideEHA_spec`). Still refused: `cos(e^{2x} + eˣ) sin 3x` (dependent
exponentials inside one argument), several terms of one character when one of them is not elementary, and
`x cos(eˣ) cos x`.

**Sines and cosines beside dependent exponentials, and classes of one character** (after that;
`Mixed/UnifiedTrigDep.lean`, `UnifiedExpPolyClass.lean`, both answers): `cos(e^{2x} + eˣ) sin 3x`,
`e^{2x} cos(eˣ) sin x`, `cos(eˣ + e^{x/2}) cos x` and the elementary `e⁻ˣ sin(eˣ) − cos(eˣ)` are decided in the
function semantics: the plan of `normDep` for the shadow, checked by `DepPlan.ok`, is applied to the arguments
of the sines and cosines and to the parts without them *before* the reading through `exp(i b)`, then
`tDecideEH`, `tDecideNA`, `tDecideEHA` or `tDecideXPC` decides the normal form (`trigDep_spec`: for any
decider correct in the statement of `runTrigN_spec`, under `RealizesF` for the exponentials and roots of the
input; nothing is assumed between the sines, the cosines and the exponentials). In a sum of exponentials of
polynomials, two terms of one character differ by a nonzero constant factor, so a class with exactly one
term that is not elementary is not elementary whatever the constants are (`xpDecideC_spec`,
`tDecideXPC_spec`): `cos x² + x cos(x² + 1)` is not elementary without the transcendence of `cos 1`, and
`tDecideXPC` is now asked before the route with that hypothesis (`cos(x + 1) cos x`). Still refused:
`cos x² + cos(x² + 1)` without the hypothesis (two terms of one character, both not elementary),
`cos(e^{2x}) cos(eˣ) sin x` and `x cos(eˣ) cos x`; the design notes (§7d) show that the last two need the
splitting theorem over the base `C(x)(eˣ)`, not a tangent level (done since, next paragraph).

**Sines and cosines with `x` outside the exponentials: sums of exponentials over the base `ℚ(i)(x)(eˣ)`** (after
that; `Mixed/ExpSumBase.lean`, `ExpSumBaseExp.lean`, `UnifiedExpSumBase.lean`, both answers):
`x cos(eˣ) cos x`, `cos(eˣ) cos(x)/x`, `x cos(eˣ) cos(x)/(1 + eˣ)`, `x cos(eˣ)² cos x` and, after `normDep`,
`cos(e^{2x}) cos(eˣ) sin x` are not elementary; `sin²(eˣ) x sin x + cos²(eˣ) x sin x` and the expanded
derivatives of `x² cos(eˣ − x)`, `x sin(eˣ + x)/(1 + eˣ)`, `x cos(e^{2x} + eˣ)` are elementary. Read through
`exp(i b)`, the integrand is a Laurent polynomial in the exponentials `exp(i r)`, `r ∈ ℚ[x, v]`, with
coefficients in the *base field* `ℚ(i)(x)(v)`, `v = exp(a₁(x))`: three levels above `ℚ(i)(x)`, outside
`Tower.decide3`, but the integral splits term by term. `ExpSumBase.lean` is the splitting of `ExpPolySum`
and `ExpPolyDep` over an abstract base `B = C(x)(b₁)…(b_r)` with a group `A ⊆ B` of admissible logarithmic
derivatives (`BaseOK`: `B` closed under the derivation, `e′ = μ e` without non-zero solution in `B` for
`μ ∈ A`, `μ ≠ 0`): `hom_zero_b`, `rde_split_b`, `liou_split_b`, and `liou_split_dep` for dependent
generators with pairwise distinct characters (a basis of the group of the characters, inside the elementary
extension). `ExpSumBaseExp.lean` is the base `C(x)(v)`: `hom_expBase` (`e′ = μ e`, `μ ∈ C[x][v]` not an
integer multiple of `v′/v`, forces `e = 0`: the derivation does not raise the degree in `v`, so a `μ` of
degree `≥ 1` is impossible, and a `μ` free of `v` is `hom_zero'`), and
`hasElementaryIntegral_term_of_sum_expBase`: if the sum has an elementary integral, so has every term that
is alone with its non-zero character. The decider `xbDecide` (`xbFor_spec`, `xbDecide_ok : UOK xbDecide`;
`tDecideXB_spec` = `runTrigN xbDecide`, `tDecideXB_tok` for `trigDep`) checks the hypothesis on the
characters by `kappa_span` (`i s = n a₁′` with `s`, `a₁′` polynomials in `x`, `v` with rational coefficients
forces `n = 0`: leading coefficients, a sum of two squares in `ℚ`), tests the characters on their codes
(`Tower.chZero_spec`), and decides one term `a(x, v) exp(q)` in the field of `x`, `v`, `exp q`, of which
the whole field is an elementary extension: `Tower.decide3` of the shape `expArgExp` when `q` has degree
`≥ 1` in `v` (`decide3_expArgExp_exps`), of the shape `expExp` (`decide3_expExp_exps`), or
`Tower.decideExp` when the term is free of `v` (`decideExp_chain`: `x e^{ix}` beside `eˣ`). No hypothesis
on constants. Still refused: a class of several terms of one character with one of them not elementary, a
term `a(x, v) e^{q(x)}` whose coefficient contains `v` while `q′` is a `ℚ(i)`-multiple, not an integer
multiple, of `a₁′` (`x eˣ cos²(eˣ) cos x`: the field `C(x)(v)(vⁱ)` over a logarithm), an exponent free of
`v` that only arises by cancellation between two nodes (`x sin(x + eˣ) sin(eˣ)`), real exponentials beside
the base, sines and cosines in a denominator, and the base `ℚ(i)(x)(log x)`
(`∑ aₖ(x, log x) exp(pₖ)`), for which `BaseOK` was the only missing piece (design notes §8; done since, next paragraph).

**Sums of exponentials over a logarithm, classes of one character over any base, and the parametric
equation for two terms of one character** (after that; `Mixed/ExpSumBaseLog.lean`, `ExpSumClass.lean`,
`UnifiedExpSumLog.lean`, `UnifiedExpSumBaseClass.lean`, `UnifiedSumReal.lean`, `ExpSumParam.lean`,
`UnifiedExpPolyParam.lean`, both answers): `log x cos x cos x²`, `log x cos x exp(x²)`,
`x log x cos x cos x²`, `cos x² log x + sin(x)/x`, `log(2x + 3) cos x sin x²`, `cos x sin(x²)/log x` are not
elementary; the expanded derivatives of `log x cos x sin x²`, `exp(x²) log x cos x`, `x log x cos x cos x²`
are elementary. Read through `exp(i b)`, the integrand is a Laurent polynomial in exponentials of
polynomials `exp(pⱼ)`, `pⱼ ∈ ℚ(i)[x]`, with coefficients in the base field `ℚ(i)(x)(v)`, `v = log(αx + β)`.
`ExpSumBaseLog.lean` gives `BaseOK` for `C(x)(v)`, `v′ (x − a) = 1`, over an arbitrary field of constants:
`no_prim_inv` (`1/(x − a)` is not a derivative in `C(x)`: in `(x − a)(P′ D − P D′) = D²` the coefficient of
degree `deg P + deg D` is `(deg P − deg D) lc P lc D`), so `v` is transcendental over `C(x)`
(`transcendental_logBase`), `hom_logBase` (`e′ = μ e` with a polynomial `μ ≠ 0` has no non-zero solution in
`C(x)(v)`: for `e = P(v)/D(v)` the derivation does not raise the degree in `v` and the leading coefficients
give `(p/d)′ = μ (p/d)` in `C(x)`, `hom_base'`), and `hasElementaryIntegral_term_of_sum_logBase`
(`liou_split_dep` over that base). The decider `xlDecide` (`xlFor_spec`, `xlDecide_ok : UOK xlDecide`;
`tDecideXL_spec` = `runTrigN xlDecide`, `tDecideXL_tok`) decides one term `a(x, v) exp(q(x))` by
`Tower.decide3` of the shape `expPrim` over `ℚ(i)` in the field of `x`, `v`, `exp q`, of which the whole
field is an elementary extension (`decide3_expPrim_exps`); the coefficients are read by `toMEn`, `xparN`
(`xparN_spec`: a base node that is an exponential or a logarithm). **Classes of one character**
(`ExpSumClass.lean`): `hei_term_of_class` is the argument of `xpDecideC` for an arbitrary splitting
theorem — in a list of terms with pairwise distinct exponent vectors, a term whose character is shared only
by elementary terms is elementary when the sum is — and it is used by `xlDecide` and by `xbDecideC`
(`xbForC_spec`, `tDecideXBC_spec`), which replaces `xbDecide` over the base `ℚ(i)(x)(eˣ)`:
`cos x² log x + sin(x² + 1)/x + 2x log x cos(x² + 1)` and
`x cos(eˣ + 1) cos x + eˣ sin(eˣ) cos x + cos(eˣ) sin x` are not elementary without any hypothesis on the
constants. **Two terms of one character that are both not elementary** (`ExpSumParam.lean`,
`UnifiedExpPolyParam.lean`): the class is `(a₁ + K a₂) m₁` with an unknown constant `K ≠ 0`, elementary
exactly when `y′ + χ y = a₁ + K a₂` has a solution in `C(x)` (`exists_rde_of_sum_poly`: the splitting
theorem in its Risch form; `rde_of_class2`). Whether *some* constant works is the parametric Risch equation
`y′ + χ y = a₁ − c a₂`, solved by the verified `CPoly.prdeRationalG`, whose completeness holds over every
extension of the constants (`no_rde_of_prde`): without a solution `(c, y)`, `xpPar` (`xpPar_spec`) answers
*not elementary*, with no hypothesis — `cos x² + cos(x² + 1)/x`, `cos x³ + x cos(x³ + 1)`,
`sin(x²)/x + cos(x² + 1)/x²`, which were answered only under the transcendence of `cos 1`. When the
equation has a solution the answer depends on the value of the constant (`cos x² + cos(x² + 1)`:
`e^{i} = −1`?) and is left to `tDecideSN` (Lindemann–Weierstrass as a hypothesis). `xpDecideP` =
`xpDecideC`, then `xpPar` (`xpDecideP_ok`; `tDecideXPP_spec` replaces `tDecideXPC` in the tool). **Inputs
without sine and cosine** (`UnifiedSumReal.lean`): the deciders have their constants in `ℚ(i)`;
`runReal D e = runTrigN D [0] (e + 0 · cos 0)` adjoins `i` inside the theorem (`runReal_spec`: the argument
`0` has the sine `0` and the cosine `1` in every field), so `exp(x²) + x exp(x² + 1)`,
`exp(x²) + exp(x² + 1)/x`, `log x exp(x²) + 2x log x exp(x² + 1) + exp(x² + 1)/x` are decided
(`xpDecideRP_spec`, `xlDecideR_spec`; at the end of the chain of the reference function).

**Two terms of one character that are both not elementary: the parametric rule over the bases, answers
where the value of a constant decides, and the value of the code of a tree over a base** (after that;
`Mixed/ExpSumPair.lean`, `ExpSumRde.lean`, `ExpSumPrde.lean`, `UnifiedTrigNK.lean`, `UnifiedPairCore.lean`,
`UnifiedPairV.lean`, `UnifiedPairPoly.lean`, `UnifiedPairLog.lean`, `UnifiedPairExp.lean`,
`UnifiedExpSumBase2.lean`): `log x cos x² + cos(x² + 1)/x`, `log x cos x² + x² log x cos(x² + 1)`,
`x cos(eˣ) cos x + cos(eˣ + 1) cos x`, `log x exp(x²) + exp(x² + 1)/x` are not elementary **without any
hypothesis on the constants**; `cos x² + cos(x² + 1)`, `cos x² + x² cos(x² + 1)`,
`log x cos x² + log x cos(x² + 1)`, `x cos(eˣ) cos x + x cos(eˣ + 1) cos x`, `exp(x²) + exp(x² + 1)` are not
elementary **under a hypothesis named in the answer** (`e^{i(x²+1)}/e^{ix²} + 1 ≠ 0`, …); `x sin(x + eˣ) sin(eˣ)`,
`x cos(eˣ) cos x cos(eˣ + x)` are not elementary and `x (cos(x + eˣ) cos(eˣ) + sin(x + eˣ) sin(eˣ))`, the
derivative of `x sin(2eˣ + x)` written with `sin²(eˣ)` are elementary. Two terms `a_s m_s`, `a_t m_t` whose
monomials have one character differ by a constant `K = m_t/m_s` that the equations of the nodes do not
determine; `class2_merge` (`ExpSumPair.lean`: the proof of `rde_of_class2`, for any base and any conclusion
of the splitting theorem) reduces the sum to the merged class `(a_s + K a_t) m_s`. `pairFind`
(`pairFind_spec`, for any base: a splitting theorem over a subfield of coefficients, the decisions of the
terms, sound tests of the characters) then answers in two ways. (1) *No constant works*: a test `unc s t`
given by the base excludes `(a_s + K a_t) m_s` elementary for every constant `K` of every extension. Over
`C(x)(v)`, `v = log(x − a)`: the coefficients are polynomials in `v` of degree `≤ n` over `ℚ(i)(x)`, and a
solution `y ∈ C(x)(v)` of `y′ + χ y = a_s + K a_t` gives a solution in `C(x)` of the equation of the
coefficients of `vⁿ` (`rde_top_logBase`: the leading coefficients of `y = P(v)/D(v)`, the derivation does
not raise the degree, `hom_base'`) — a parametric Risch equation over `C(x)`, decided by
`CPoly.prdeRationalG`: no solution (`no_rde_of_prde`), or a solution `(c, z)` while the top coefficient of
`a_t` alone has none, so that `K = −c` is the only candidate (`rde_of_prde`, `prde_const_unique`), and the
term `(a_s − c a_t) m_s` is decided *not elementary*. Over `C(x)(v)`, `v = exp a₁(x)`: when the character
`χ = ∑ χₖ vᵏ` has degree `d ≥ 1` in `v`, `χ₀ ∉ ℤ a₁′` and the monomials of `a_s`, `a_t` lie in a window of
width `< d`, a solution is a Laurent polynomial `Y/vᴺ` (`rde_regularAt_of_normal` at the normal primes)
and the highest and the lowest terms of `Y′ − N a₁′ Y + χ Y` are `d` apart or more, so `a_s + K a_t = 0`
(`rde_window_exp`, `rde_window_expBase`), excluded when `a_s`, `a_t` are not proportional over the constants
(`nonProp`: a nonzero minor of the coefficients, `coef_lin_zero`). The splitting theorems over the two bases
are restated with the Risch equation of the term kept (`exists_rde_of_sum_expBase`,
`exists_rde_of_sum_logBase`). (2) *One constant works*: `(a_s − c a_t) m_s` is elementary for a `c ∈ ℚ(i)`
(proposed by the parametric equation or by the quotient `a_s/a_t` at a rational point, and checked by the
decision of that term) and `a_t m_t` is not; the class is `(a_s − c a_t) m_s + (K + c) a_t m_s`, elementary
exactly when `K = −c` (`not_hei_pair_const`). The answer is *not elementary* under the hypothesis
`W = m_t/m_s + c ≠ 0`, an explicit expression in the nodes printed in the certificate line; the deciders
give it only when the exponents of the two monomials differ by a nonzero constant `h ∈ ℚ(i)`, so that
`m_t/m_s = e^h` for the functions and the hypothesis holds by the Lindemann–Weierstrass theorem (it is an
argument of the theorem, `hw`, never an axiom). `runTrigNK_spec` (`UnifiedTrigNK.lean`) is `runTrigN_spec`
for a decider correct under such a hypothesis (`UOKN`): the hypothesis is asked for the realization of the
reading built in the proof (`i` a square root of `−1` in an extension `M`, `exp(i bⱼ) ↦ Cⱼ + i Sⱼ`).
`xpPair`, `xlPair`, `xbPair` (`xpPair_spec`, `xlPair_spec`, `xbPair_spec`; `tDecideXPK_spec`,
`tDecideXLK_spec`, `tDecideXBK_spec`; `xlDecideU_ok`, `xbDecideU_ok : UOK`, the answers without hypothesis)
are the three instances, `runRealK` (`runRealK_spec`) their use on an input without sine and cosine;
nothing is computed when no two terms have the same non-zero character. The
conditional answers stand in the chain where `tDecideSN` (Lindemann) stands, just before it, and like it
they are given in the three modes. `UnifiedPairV.lean` reads a tree over `x`, `i` and a base node as a
polynomial in the base with coefficients in `ℚ(i)[x]`, or as a quotient by a polynomial in `x`, with the
value of the code (`rdP_val`, `rdV_val`, `qcV_lin`, `evV_dVx`): the statement that `arg_w₃` proves
internally for the codes of `Tower.decide3`, proved here independently for lists of `CPoly`. With it `xbDecideC2` (`UnifiedExpSumBase2.lean`, `xbDecideC2_spec`, `tDecideXBC2_spec`, replacing
`xbDecideC` in the tool) decides a term whose exponent is free of `v` only after cancellation between the
nodes (`qDec`: the polynomial of the combination of the arguments, then the shape `expExp` or
`Tower.decideExp`) and a term whose coefficient vanishes identically (`zeroC`). Still refused: classes with
three or more terms that are not elementary (the `m`-parameter solver), coefficients outside the window over
`eˣ` (`x cos(eˣ) cos x + x eˣ cos(eˣ + 1) cos x`: the full parametric Laurent recursion), the levels below
the top over the logarithm, the conditional answers under `trigDep`,
the term `a(x, v) e^{cx}`, `c ∉ ℚ` (`x eˣ cos²(eˣ) cos x`: the field `C(x)(v)(vⁱ)`), and two nodes whose
arguments add up to a third (`exp(i(x + eˣ)) exp(i eˣ)` beside `exp(i(x + 2eˣ))`: a relation between three
nodes, outside `normDep`) (design notes §10).

**Classes of several terms of one character, the edge of the window over `eˣ`, the level below the top
over a logarithm, and the pair rules after `normDep`** (after that; `Mixed/ExpSumClassK.lean`,
`ExpSumRdeEdge.lean`, `UnifiedClassCore.lean`, `UnifiedClassDec.lean`, `UnifiedExpSumBaseV.lean`, and
`UnifiedPairPoly.lean`, `UnifiedPairLog.lean`, `UnifiedPairExp.lean` with the finder as a parameter):
`log x cos x² + log x cos(x² + 1) + cos(x² + 2)/x`, `cos x² + cos(x² + 1)/x + cos(x² + 2)/x²`,
`x cos(eˣ) cos x + cos(eˣ + 1) cos x + cos(eˣ + 2) cos x`, `x cos(eˣ) cos x + x eˣ cos(eˣ + 1) cos x`,
`x cos(eˣ) + cos(eˣ + 1)`, `log²x · x cos x² + log x cos(x² + 1)`,
`x cos(e²ˣ + eˣ) cos x + cos(e²ˣ + eˣ + 1) cos x` are not elementary **without any hypothesis on the
constants**; `cos x² + cos(x² + 1) + sin(x² + 2)`, `exp(x²) + exp(x² + 1) + exp(x² + 2)`,
`cos x² + cos(x² + 1) + cos(x² + 2) + cos(x² + 3)`, `x eˣ cos(eˣ) + cos(eˣ + 1)`,
`x cos(e²ˣ + eˣ) cos x + x cos(e²ˣ + eˣ + 1) cos x` are not elementary **under a hypothesis named in the
answer** (`W ≠ 0`, true by Lindemann–Weierstrass). `hei_class_sum` (`ExpSumClassK.lean`: `class2_merge`
for a list) makes the class of a term of non-zero character elementary when the sum is, and
`not_hei_class` reduces a class on one pivot `s` decided not elementary, or on two pivots `s`, `t` for
which no constant `K` makes `(a_s + K a_t) m_s` elementary: if every class-mate `u` is elementary, or
`(a_u − c a_t) m_u` is, or `(a_u − c a_s) m_u` is (`c ∈ ℚ(i)` proposed and checked by the decision of
that term), the class is `(W a_s + W′ a_t) m_s` up to an elementary term, with `W = 1 + ∑ c_u m_u/m_s`,
and it is not elementary when `W ≠ 0`. `classFind` (`classFind_ok`, `UnifiedClassCore.lean`) is
`pairFind` followed by this reduction; `FindOK` is the statement of `pairFind_spec` for any finder, and
the deciders over `C(x)`, `C(x)(log)`, `C(x)(eˣ)` are proved once for every correct finder
(`xpPairG_spec`, `xlPairG_spec`, `xbPairG_spec`; `tDecideXPCK_spec`, `tDecideXLCK_spec`,
`tDecideXBCK_spec` replace the pair routes in the tool). The answer needs no hypothesis when no
class-mate is reduced on `s` (`W = 1`); otherwise `W` is printed in the certificate line and asked in the
theorem (`hw`, never an axiom), and it is given only when the exponents of its monomials differ pairwise
by nonzero constants of `ℚ(i)`, so that `W = 1 + ∑ c_u e^{h_u}` with distinct nonzero algebraic `h_u` is
not zero by the Lindemann–Weierstrass theorem. Over `C(x)(v)`, `v = exp a₁(x)`, **the edge of the
window** (`rde_edge_exp`, `rde_edge_expBase`, `ExpSumRdeEdge.lean`): when the monomials of the
right-hand side lie in degrees `lo ≤ k ≤ hi ≤ lo + d`, `d` the degree of the character in `v`, a
solution of `y′ + χ y = a_s + K a_t` is `z v^lo` with `χ_d z` the coefficient of `v^{lo+d}` and
`z′ + (χ₀ + lo a₁′) z` the coefficient of `v^lo`, provided only that `χ₀ + r a₁′ ≠ 0` for the integers
`r ≤ hi − d` — which covers the coefficients outside the window and `χ₀ ∈ ℤ a₁′` (`χ = ±i v`); the two
conditions are one identity `U + K W = 0` between polynomials (`edge_alg`), excluded by a coefficient or
a nonzero minor (`noK`), and its constant is proposed as `c` (`candEd`). Over `C(x)(v)`,
`v = log(x − a)`, **the level below the top** (`rde_top2_logBase`): when the equations of the two top
coefficients are solvable (`Y_s/D_s`, `Y_t/D_t`, checked by `solOK`), the parametric equation of the
coefficients of `v^{n−1}`, with the right-hand sides `c_{n−1} − n (Y/D)/(x − a)`, decides (`uncLn`).
**After `normDep`**: `trigDepK_spec` (`UnifiedClassDec.lean`) is `trigDep` for a function correct under a
hypothesis (`TOKN`), in the function semantics, with the hypothesis asked for the reading of the normal
form (`trigDPU` without hypothesis, `trigDPK` under `W ≠ 0`). `vDec` (`UnifiedExpSumBaseV.lean`,
`vDec_spec`: a term `a(x, v) e^{q(x)}` decided level by level, `rde_deg0_expBase`) is proved but not yet
used. Still refused: classes whose coefficients are not pairwise related by a constant (the `m`-parameter
Risch equation), the full parametric Laurent recursion over `eˣ` (`x eˣ cos(eˣ) + x cos(eˣ + 1)`), the term
`a(x, v) e^{cx}`, `c ∉ ℚ` (`x eˣ cos²(eˣ) cos x`), and two nodes whose arguments add up to a third
(design notes §11).

**A coefficient with the base, the full Laurent recursion over `eˣ`, and classes with unrelated
coefficients** (after that; `Mixed/ExpSumRdePoly.lean`, `UnifiedPairLau.lean`, `PrdeMulti.lean`,
`UnifiedClassMulti.lean`, and `UnifiedExpSumBase2.lean`, `UnifiedPairExp.lean` extended):
`x eˣ cos²(eˣ) cos x`, `x eˣ cos(eˣ) + x cos(eˣ + 1)`, `x e²ˣ cos(e²ˣ) + x eˣ cos(e²ˣ + 1)`,
`exp(x²) + exp(x² + 1)/x + exp(x² + 2)/(x + 1)`, `cos x² + cos(x² + 1)/x + cos(x² + 2)/(x + 1)` are not
elementary **without any hypothesis on the constants**, `x eˣ cos x (sin²(eˣ) + cos²(eˣ))` is elementary,
and `x e²ˣ cos(eˣ) + cos(eˣ + 1)` is not elementary **under the hypothesis named in the answer**
(`e^{i} ≠ 1`). (1) `vDec` (`vDec_spec`, §11 of the design notes) is now the last step of the decision of a
term over `C(x)(eˣ)` (`decTB2`): a term `a(x, v) e^{q(x)}` with `v` in its coefficient (`x eˣ e^{ix}`,
refused by the shape `expExp` because `e^{ix} = vⁱ`) is decided level by level in `v`,
`z′ + (q′ + j a₁′) z = a_j` over `C(x)` (`CPoly.prdeRationalG`), the Risch equation of the term coming from
the splitting theorem with a one-term list (`vDec_tvx`, `exists_rde_of_sum_expBase`). (2) When the
character `χ = ∑ χₖ vᵏ` has degree `d ≥ 1` and `χ₀ + r a₁′ ≠ 0` for the negative integers `r` only, a
solution of `y′ + χ y = a_s + K a_t` in `C(x)(v)` is a polynomial in `v` whose coefficients satisfy
`z_k′ + k a₁′ z_k + ∑ χ_j z_{k−j} = B_k` (`rde_poly_exp`, `rde_poly_expBase`: the trailing term of `y vᴺ`
excludes the negative degrees, the leading term bounds the degree). The equations of the degrees `k ≥ d`
give the coefficients from the top by division by `χ_d`, affine in `K` (`lauL`, rational functions over
`ℚ(i)` as pairs of polynomials); the equations of the degrees `k < d` are identities `U + K W = 0` between
polynomials (`lauCons_spec`), which no constant may satisfy (`noK`: then *not elementary*, `lauOK` in
`uncB`), or whose constant is proposed for the conditional rule (`candLau`). This covers `χ₀ = 0`
(`χ = ±i v`), where the edge rule of §11 needed `χ₀ ≠ 0`. (3) Over `C(x)`, a class of three or more terms
of one character whose coefficients are independent modulo the image of `y ↦ y′ + χ y` (`1`, `1/x`,
`1/(x + 1)` for `χ = 2x`: no pair is excluded by `unc` and no member reduces on a pivot) is merged on a
pivot with all its members that are not decided elementary (`hei_class_red`), and the Risch equation
`y′ + χ y = a_s + ∑ K_u a_u` is excluded for all constants at once by the parametric solver with several
parameters: `CPoly.prdeConsL` runs the elimination loop once per right-hand side, the loop being linear
in the right-hand side (`odeLoopGen_prel` used for the identity and for the extension of the constants,
`loop_lcomb`), and solves the final linear system with `linSolve`, complete over every extension
(`prdeConsL_complete_map`, `prdeRationalM_complete`, `no_rde_of_prdeM`). `multiRule` (`multiRule_spec`, for
any base given such a test), `xpMulti` (`xpMulti_spec : UOK`), `tDecideXPM` and `xpMultiR` in the tool
(`trigXPM` after the unconditional pair rule, `sumXM` before the conditional one). Still refused: the rule
with several parameters over `C(x)(log)` and `C(x)(eˣ)`, classes whose coefficients are dependent (the
answer would be conditional on several numbers `e^h`), more than three levels of the Laurent recursion,
and two nodes whose arguments add up to a third (`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ) = cos x`: a
`ℚ`-linear relation between the arguments, outside `normDep`) (design notes §12).

**Several constants over the logarithm and over `eˣ`, and classes with dependent coefficients**
(after that; `Mixed/ClassMultiK.lean`, `UnifiedMultiPoly.lean`, `UnifiedMultiLog.lean`,
`UnifiedPairLauM.lean`, `UnifiedMultiExp.lean`): `log x cos x² + cos(x² + 1)/x + log x cos(x² + 2)/(x + 1)`,
`log x exp(x²) + exp(x² + 1)/x + log x exp(x² + 2)/(x + 1)`, `x eˣ cos(eˣ) + x cos(eˣ + 1) + cos(eˣ + 2)/x`,
`(x e²ˣ + eˣ) cos(e²ˣ) + (eˣ + 1) cos(e²ˣ + 1)` are not elementary **without any hypothesis on the
constants**, and `exp(x²) + exp(x² + 1)/x + exp(x² + 2)(1 + 1/x)`, `cos x² + cos(x² + 1)/x + cos(x² + 2)(1 + 1/x)`,
`log x (exp(x²) + exp(x² + 1)/x + exp(x² + 2)(1 + 1/x))` are not elementary **under the hypothesis named in
the answer** (`W = 1 + e^{−1} ≠ 0`, `W = 1 + e^{i} ≠ 0`). The class of a pivot `s` is merged with its
members that are not decided elementary, `(a_s + ∑ K_u a_u) m_s` with the constants `K_u = m_u/m_s`
(`merged_hei`), and the base gives a linear relation `c₀ + ∑ c_u K_u = 0` (`c ∈ ℚ(i)`) that every choice
of constants making the class elementary satisfies; `multiRuleK` (`multiRuleK_spec`, for any base)
answers *not elementary* without hypothesis when the relation is `c₀ = 0` with `c₀ ≠ 0`, or `c K_u = 0`
with `c ∈ ℚ^×` (the quotient of two monomials is not zero), and otherwise under the hypothesis
`W = c₀ + ∑ c_u m_u/m_s ≠ 0` — a combination of the numbers `e^{h_u}`, `h_u ∈ ℚ(i)` distinct and nonzero
(gate `lw`), with coefficients in `ℚ(i)`, not zero by the Lindemann–Weierstrass theorem; the
hypothesis is an argument of the theorems and is printed in the certificate line, never an axiom. The
relations: over `C(x)`, the solutions `(K₀, …, K_m)` of `y′ + χ y = ∑ K_j A_j/D` form a vector space, so
a relation holds on it as soon as the parametric equation with several parameters has no solution on
the hyperplane `∑ c_j K_j = 1` (solved for the first `K_j` with `c_j ≠ 0`; `relQ`, `rel_of_relQ`); the
candidate rows are the reduced residuals of the elimination loop (untrusted, checked). Over
`C(x)(log(αx + β))` the same for the coefficients of the highest power of the logarithm, or, when every
top equation has a checked solution `Y_j/D_j`, for those of the next power with the right-hand sides
`c_{j,n−1} − n (Y_j/D_j) v′` (`rde_top_logBase`, `rde_top2_logBase`, `relND_spec`). Over `C(x)(eˣ)` the
Laurent recursion carries linear forms in all the constants (`lauRowsM`, `lauRowsM_spec`), and the
equations of the low degrees become a linear system, one row per degree and power of `x` (`U + K W = 0`
tested as a system, not one condition at a time); a combination of the rows found by Gauss–Jordan
elimination is recomputed and checked (`relRows_spec`), giving either the contradiction `c₀ = 0` or a
relation. In the tool: `tDecideXPMK`, `tDecideXLMK`, `tDecideXBMK` (`runTrigNK`; `trigMU` without
hypothesis after `trigDPU`, `trigMK` under `W ≠ 0` after `trigDPK`), the same after `normDep`
(`trigDepK`, `tDecide*MK_tok`), and `runRealK xpMultiK`, `runRealK xlMultiK` without sine and cosine
(`sumXMU`, `sumXMK`). Still refused: more than three coefficients of the Laurent recursion (no gcd in
the fractions), more than two levels over the logarithm, and two nodes whose arguments add up to a third
(design notes §13).

  **Relations between the arguments of the sines and the cosines, real exponentials beside the
  base** (a87). (1) *The function semantics of `exp(i b)`* (`UnifiedTrigLin.TL.trigLin_spec`): an
  expression polynomial in the sines and the cosines is written as a sum of terms
  `A cos(β·b) + B sin(β·b)`, `β` an integer vector (product to sum, `TL.lin`, `TL.lin_val`, the
  pairs `(Cⱼ, Sⱼ)` multiplied in `E[i] = QuadraticAlgebra E (−1) 0`); the arguments `β·b` are put in
  the Laurent normal form over `x` and the nodes, equal forms become one argument (an old one, or a
  new one such as `x` for `(x + eˣ) − eˣ`, with the value `∏ (Cⱼ + i Sⱼ)^{γⱼ}`), the zero form the
  constant 1; the plan is untrusted and every relation is checked by the zero normal form
  (`TL.zt`, `Plan.ok`). The rewriting is correct under `TrigRel` (`∏ (Cⱼ + i Sⱼ)^{βⱼ} = 1` whenever
  `∑ βⱼ bⱼ = 0`, true of `sin`, `cos` of functions; a hypothesis of the theorem, not an axiom) and,
  after `normDep`, `RealizesF` (`TL.linRun_tokr`, `TL.trigDepR_spec`); the deciders of the towers
  then decide the new expression. `2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ)` (= `cos x`),
  `2 cos(x + e^{2x}) cos((eˣ)²) − cos(x + 2e^{2x})`, `x sin(x + e^{2x}) cos((eˣ)²) − x sin(x + 2e^{2x})/2`
  are *elementary*, `x sin(x + eˣ) cos(eˣ) − x sin(x + 2eˣ)` *not elementary* (they were outside; 0.5 to
  1.9 s). (2) *Real exponentials beside the base* (`UnifiedExpSumBaseR.tDecideXBR_spec`): the
  splitting theorem over `ℚ(i)(x)(eˣ)` with generators `exp(r)`, `r ∈ ℚ[x]`, beside the `exp(i r)`;
  the condition that no integer combination of the characters is a nonzero multiple of `a₁′` is
  proved with a linear functional on the coefficients of positive degree that vanishes on the real
  exponents and not on `a₁` (Gram–Schmidt, checked: `phiOK`, `lin_kappaR`, `kappa_span`), the rest of
  the proof being that of `xbForC2_spec`: `e^{x²} x cos(eˣ) cos x`, `e^{x²} cos(eˣ)`,
  `e^{x² + x} cos(eˣ) cos x`, `e^{−x²} cos(eˣ) sin x` are *not elementary* (0.06 to 0.25 s; refused
  before). Both routes are last in the chain of `refText`. Not yet: two arguments in a denominator
  (`x/(2 + cos(eˣ) cos x)`: the tangent kind), the classes with `W ≠ 0` after the linearization.

  **The class rules after the linearization, real exponents in `ℚ[x, eˣ]`** (a91). (1) *`W ≠ 0`
  after the product-to-sum rewriting* (`UnifiedTrigLinK.TL.trigLinK_spec`): the deciders that answer
  *not elementary* under the hypothesis `W ≠ 0` (`tDecideXBMK`, `tDecideXBCK`, `tDecideXPMK`,
  `tDecideXPCK`, `tDecideXLMK`, `tDecideXLCK`, all `TOKN`) now run after `TL.lin` and the merging of the
  arguments (`TL.linRunK_toknr : TOKN T → TOKNR (linRunK T)`, `TL.trigDepKR_spec` after `normDep`). The
  hypothesis is stated in the function semantics (`TL.LinHyp`: `exp(i u)` evaluated as
  `∏ (Cⱼ + i Sⱼ)^{βⱼ}` for `u = ∑ βⱼ bⱼ`, mapped to a field with `i² = −1` by `a + b i ↦ φ a + i φ b`), so
  that the printed `W` is the constant the expression denotes; it is kept only when its nodes `exp(i u)`
  have arguments in the new list. `2 sin(x + eˣ) sin(eˣ) + 2 cos(x + 2eˣ) + cos(x + 2eˣ + 1)` (`= cos x +
  cos(x + 2eˣ) + cos(x + 2eˣ + 1)`), the same times `x` or `eˣ`, `sin(x + eˣ) cos(eˣ) + sin(x + 2eˣ) +
  sin(x + 2eˣ + 1)` and `x(2 sin(x² + x) sin x + 2 cos(x² + 2x) + cos(x² + 2x + 1))` are *not elementary*
  under `W = 1 + e^{−i} ≠ 0` (or `1 + (2/3)e^{i}`; Lindemann–Weierstrass, a hypothesis of the theorem,
  not an axiom; they were outside; 0.6 to 6.2 s, of which about 4 s are the routes before). The new
  arguments are always integer combinations of the old ones, and the deciders take `2x` as they take `x`:
  `x` from `cos(eˣ + x) cos(eˣ − x)` is never needed (`2eˣ cos(eˣ + x) cos(eˣ − x) − eˣ cos 2x + (2 cos(eˣ + x)
  cos(eˣ − x) − cos 2x − cos(2eˣ))/x = eˣ cos(2eˣ)` is decided *elementary* by `trigL`). (2) *Real
  exponents in `ℚ[x, v]`* (`UnifiedExpSumBaseR2.tDecideXBR2_spec`): beside the base `v = exp(a₁)`, real
  exponentials `exp(r)`, `r ∈ ℚ[x, v]` (`exp(x eˣ)`); the condition of the splitting theorem is proved with
  a checked linear functional on the coefficients of the non-constant monomials `xᵃ vʲ` (`phiOK2`,
  `lin_kappaR2`) and `ker2` (a polynomial in `x` and `v` with a constant value has no non-constant
  monomial: `Qⱼ′ + j a₁′ Qⱼ = 0`, the degrees, `x` and `v` algebraically independent):
  `exp(x eˣ) cos(eˣ)`, `exp(x eˣ) cos x`, `exp(x² + eˣ) cos(eˣ)`, `exp(x eˣ) cos(eˣ) cos x` are *not
  elementary* (0.07 to 0.11 s; outside before). Still outside: two arguments in a denominator
  (`x/(2 + cos(eˣ) cos x)`, the tangent kind; design notes §15d for the cost).

  **Two arguments in a denominator: a residue at the top of a tower of height 4** (a110;
  `Mixed/Tan4Tower.lean`, `Tan4Codes.lean`, `Tan4Residue.lean`, `Tan4Core.lean`, `Tan4Route.lean`).
  After the reading through `exp(i b)`, `x/(2 + cos(eˣ) cos x)` is a rational function of
  `τ₁ = exp(i eˣ)`, `τ₂ = exp(i x)` over `ℚ(i)(x)(eˣ)`. The tower `C(x)(v)(τ₁)(τ₂)` is proved
  transcendental from data (`T4.tower_cert`: `a₁ ∈ ℚ[x]`, `rⱼ ∈ ℚ[x, v]`, a nonzero `2 × 2` minor of
  the coefficients of `r₁′`, `r₂′`). *Not elementary*: a residue at the factor `sd` of the denominator in
  `τ₂` that is not constant, certified fraction-free over a computable model of `C(x)(v)(τ₁)` (Bézout
  identities modulo `sd` multiplied by powers of the leading coefficient, and a nonzero remainder of
  `q² · residueTest`: `nChk`; `res_core` through `residueTest_step_exponential`; `nCore`, `t4_not` with
  the strong Liouville theorem; `restrictT` reads the identities in the intermediate field).
  *Elementary*: `c log D` checked by `gCheck` over the model of the four levels (`t4_el`), `c` a small
  rational or the constant residue found by the search. `Uni.tDecideT4_spec` (`runTrigN` with
  `t4Decide_ok : UOK t4Decide`), last in the chain of `refText`: `x/(2 + cos(eˣ) cos x)`,
  `1/(2 + cos(eˣ) cos x)`, `eˣ/(2 + cos(eˣ) cos x)`, `x/(2 + sin(x + eˣ) sin(eˣ))`,
  `x/(3 + cos(eˣ) + cos x)`, `x²/(2 + cos(x² + eˣ) cos x)` are *not elementary* (0.8 to 1.7 s; outside
  before), `(eˣ sin(eˣ) cos x + cos(eˣ) sin x)/(2 + cos(eˣ) cos x)` and four other `c D′/D` are
  *elementary* (0.1 to 0.7 s), in the four modes. Not yet: repeated factors (Hermite), `deg sd > 2`,
  constant residues with a remainder that is not `0` (`D′/D + 1`: the Laurent part over a field of
  height 3), three arguments (design notes §16).

  **Two arguments in a denominator: any constant, both orders, sums of parts** (a112;
  `Mixed/Tan4RouteX.lean`, `Mixed/Tan4Sum.lean`). The constant `c` of a candidate `c log D` is read
  at one point of `ℚ(i)` (`c = f D/D′`, values and derivatives in forward mode with
  `τⱼ′ = i rⱼ′ τⱼ`; untrusted, checked by `gCheck`), before the search, whose Cramer solutions cost
  about `4.5` s when the residue is constant: `c D′/D` for any `c ∈ ℚ(i)` in `0.1` s (`5 D′/D` took
  `6` s); the second order of the two exponentials when the first has no denominator with its top
  exponential (`x/(2 + cos(eˣ)) + cos x` *not elementary*); `t4PairX_spec`, `t4DecideX_spec`. Sums:
  the summands grouped by their denominators in `τ₁`, `τ₂`, each group padded with `0 · n` for the
  four nodes (so that it generates the same field) and decided on its own, by `t4DecideX` or by the
  deciders of sums of exponentials over `ℚ(i)(x)(v)` (`xbDecideC2`, `xbDecide`, `xbDecideU`); the sum
  is elementary when every group is and not elementary when exactly one is not
  (`combL_spec`: `HasElementaryIntegral.add/.sub`), the whole by `t4DecideX` when two are not
  (`t4Sum_ok`, `Uni.tDecideT4S_spec`; the route `trigT4` calls `tDecideT4S`). `D′/D + 1`,
  `D′/D + cos x`, `D′/D + x`, `D₁′/D₁ + D₂′/D₂`, `D′/D + eˣ cos(eˣ)` are *elementary*,
  `D′/D + cos x/x`, `D′/D + x eˣ cos(eˣ)`, `D′/D + 1/(2 + cos(eˣ))`, `D₁′/D₁ + x/D₂`,
  `x/(2 + cos(eˣ)) + cos x` *not elementary* (`D = D₁ = 2 + cos(eˣ) cos x`, `D₂ = 3 + sin(eˣ) sin x`,
  0.04 to 1.3 s, outside before), in the four modes; the a110 `c D′/D` from 0.1–0.7 s to 0.1 s, `7/2 D′/D`
  from 6 s to 0.1 s, `x/D + cos x` from 3.5 s to 1.1 s. Not yet: repeated factors (Hermite), a remainder over the same denominator
  (`(D′ + x D)/D`), remainders outside the sums of exponentials over `ℚ(i)(x)(v)` (design notes §17).

*Algebraic constants inside radicands (a113).* Until now an algebraic constant inside a radicand
(`√(x² + √2)`, `∛(x + √2)`, `1/√(x³ + √2)`) was refused at once ("several different radicals").
Two routes, last in the reference chain (`akcText` in `CLI/Parse.lean`):
**genus 0 is always elementary** (`Mixed/ConicKElem.lean`, `Mixed/UnifiedConK.lean`):
`Uni.ConK.conic_elem` — in any differential field with `x′ = 1`, if `y² = a t² + b t + c` or
`yⁿ = b t + c` with constants `a, b, c` of any kind and `t′ ∈ C(t, y)`, every `f ∈ C(t, y)` has an
elementary integral (rescaling the derivation by `1/t′`; `√a` adjoined as a constant in an
elementary extension by `exists_sqrt_ext` when it is missing, Euler's substitution `w = y + √a t`
makes the field `C(w)`, `hasElementaryIntegral_rational_in`, `HasElementaryIntegral.of_extension`;
degenerate coefficients need no zero test). `Uni.akcDecide` reads the expression (constants
without `x` of any nesting, `t = x` or `t = exp u` with `u′` constant and the other exponentials
`C tᵏ`, the radicand's degree in `t`), `akcDecide_spec`, `akcDecideA_ok : UOK akcDecideA` (with
`x g(x²)` read as `g(w)/2` first): `√(x² + √2)`, `1/((x − √2)√(x² + 1))`, `√(x² + √−1)`,
`√(x² + (1 + √5)/2)`, `√(e²ˣ + √2 eˣ + 1)`, `x/√(x⁴ + √3)` elementary.
**Binomial radicands by rescaling** (`Mixed/UnifiedConKScale.lean`): `yᵏ = c xⁿ + b` with `c, b`
products of roots of nonzero rationals; with `λⁿ = b/c`, `μᵏ = b` adjoined (a splitting field,
algebraic: `hasElementaryIntegral_isAlgebraic_iff`), `x = λu`, `y = μy'` give `y'ᵏ = uⁿ + 1`; a
weighted homogeneous expression (`akzT`) is `c₀ · e'(u, y')` with `e'` over `ℚ`, decided by any
`UOK` decider for the derivation `λ d/dx` (`akzDecide_ok`; `akzDecideX` with `uDecideX`):
`√(x³ + √2)`, `1/√(x⁴ + √2)`, `1/√(x³ + √−1)`, `(x² + √2)^{1/3}` not elementary,
`x²/√(x³ + √2)`, `1/(x³ + √2)^{1/3}`, `1/(x⁴ + √2)^{1/4}` elementary. Of a survey of 64 inputs
with algebraic constants, 7 were answered before and 54 now (all modes, under 1.4 s, 49 new
vectors). Still unanswered: genus ≥ 1 with a non-binomial radicand over `ℚ(α)`
(`1/√(x³ + √2 x + 1)`), rational radicands with algebraic coefficients in a sum or a pole
(`(x + √3)/√(x³ + 1)`), radicals over `log x` with an algebraic constant (`√(log x + √2)`), and a
radical beside another exponential (`√(x² + √2) eˣ`).

  **Two arguments in a denominator: repeated factors** (a114; `Mixed/Tan4HermCodes.lean`,
  `Mixed/Tan4HermCore.lean`, `Mixed/Tan4HermRoute.lean`). A denominator `τ₂ᵏ sdᵐ`, `2 ≤ m ≤ 4`, at the
  top of `C(x)(v)(τ₁)(τ₂)` is reduced by Hermite reduction in the fraction-free codes of a110: one
  step solves `ũ (j − 1) τ₂ᵏ ∂sd ≡ −q Bⱼ (mod sd)` (Cramer, untrusted) and is checked by the single
  congruence `ℓᵉ (q Bⱼ + ũ Mⱼ) = Q sd`, the next remainder `p Q − ℓᵉ τ₂ᵏ (p ∂ũ − p′ ũ)` being computed
  and its value proved (`hRun_spec`); a sum is reduced summand by summand, the last remainders added
  over a common denominator, exact derivatives dropped (`hPreG_spec`). The integral is *elementary*
  when the sum of the last remainders is `c₀ D′/D` (`c₀` read at a point, one checked identity:
  `hElCore`, `t4_elH`), *not elementary* when its residue at `sd` is not constant (`nChkS`,
  `res_coreS`, `hCore`, `t4_notH`); the summands are grouped by the factors of their denominators
  (`D` and `D²` together; `t4SumH_ok`, `Uni.tDecideT4H_spec`; the route `trigT4` calls
  `tDecideT4H`). `d/dx[x/D]`, `d/dx[x/D + log D]`, `d/dx[eˣ/D]`, `D′/D² + cos x`, `D′/D² + D₂′/D₂`,
  `D₂′/D₂²` are *elementary*, `D′/D² + 1/D`, `D′/D² + x/D`, `D₂′/D₂² + x/D₂` *not elementary*
  (`D = 2 + cos(eˣ) cos x`, `D₂ = 3 + sin(eˣ) sin x`, 1.9 to 4.8 s, outside before), in the four
  modes. Not yet: `x/D²` and `1/D²` (the residue certificate after a genuine Hermite step holds
  but costs 47 s, the scalar `c₁ = p² ℓᵉ` multiplying codes of thousands of leaves; gated off,
  refused in 1.5 s), a remainder over the same denominator (`(D′ + x D)/D`), and a factor of degree
  above 2 in both orders (`cos 2x` alone is decided in the other order; design notes §18).

*Algebraic constants outside the radicals (a115).* `Uni.acsDecide` (`Mixed/UnifiedConstOut.lean`,
`acsDecide_ok`), last in the reference chain (`acsText` after `akcText`), parts decided by
`uDecideX`. **The split by conjugation** (`Mixed/UnifiedConstSplit.lean`): an expression in `x`,
`y = √a(x)` and one constant `κ = √d` (`d ∈ ℚ` not a square) is `f₀ + κ f₁` with
`f₀, f₁ ∈ ℚ(x, y)`; `CS.split_main`: `∫ (f₀ + κ f₁)` is elementary iff `∫ f₀` and `∫ f₁` are —
the subfields `ℚ(x, y) ⊆ ℚ(x, y, κ)` (over `ℚ`, not over the constants) carry the integrals
(`hasElementaryIntegral_map_iff`), `κ ∉ ℚ(x, y)` (`kappa_notin`: `d`, `a`, `d a` are not squares
in `ℚ(x)`), and the conjugation `κ ↦ −κ` splits (`split_sub`): `(x + √3)/√(x³ + 1)`,
`1/((x − √2)√(x³ + 1))`, `√(x³ + 1)/(x − √2)` not elementary (`csDecide_ok`). **A logarithm
shifted by a constant** (`Mixed/UnifiedLogShift.lean`, `lsDecide_ok`): when `log a` occurs only
in `log a + K`, `K` a constant expression, `log a + K` is itself a logarithm of `a` and the
expression is decided with it as the node (`lsCore`): `√(log x + √2)`, `(log x + √2)^{1/3}`
not elementary. **Constant summands** are dropped (`cdDecide_ok`), and **the power rule**
`Q (ⁿ√R)^{±1}`, `Q = c R′` checked on normal forms with quadratic constants
(`Mixed/UnifiedConstPow.lean`, `prDecide_ok`): `(3x² + √2)/√(x³ + √2 x + 1)` elementary. Of
a113's 10 open survey inputs 6 are answered (26 new vectors, all four modes, under 1.2 s).
Still open: a non-binomial radicand over `ℚ(√2)` (`1/√(x³ + √2 x + 1)`), radicals beside an
exponential (`√(x² + √2) eˣ`, `e^{√2 x}√(x² + 1)`), `√(eˣ + √2 x)`.

  **Two arguments in a denominator: the residue read at a point, several logarithms, one fraction**
  (a119; `Mixed/Tan4PtEval.lean`, `Tan4Pt.lean`, `Tan4LogRoute.lean`, `Tan4PtRoute.lean`,
  `Tan4Split.lean`). The certificate of a non-constant residue no longer checks identities of
  large codes: the codes of `C(x)(v)(τ₁)` are evaluated with their first derivatives (jets) at a
  point of `ℚ(i)³` by Horner's rule, and the evaluation is a ring morphism on the local ring of the
  point (`PtEv.regS`, `πS`, `isReg_inv`; `x`, `v`, `τ₁` algebraically independent, `phi3_inj`), so a
  non-zero value proves a non-zero element. The residue test is reduced modulo `sd` without the
  residue polynomial (`res_coreQ`: `sd ∣ W₃`, `W₃` from the first derivatives of `B`, two of `sd`,
  one of `η`), `sd ∤ W₃` is read at the point (`dvd_transfer`, a non-zero remainder computed in
  `ℚ(i)`), and `sd` squarefree too (`coprime_transfer`: the resultant over the local ring is a unit);
  only the Hermite chains of a114 stay exact (`hCoreP`, `t4_notP`). Constants of several logarithms
  are read at points and checked by `gCheck` (`t4PairL_spec`); a numerator with a summand that has
  the factor of the denominator is split over it (`splitT_val`, the cancelled denominators not zero
  on their codes, `t4_ne0`; `t4PairS_spec`). `Uni.tDecideT4R_spec` (the route `trigT4`).
  `x/(2 + cos(eˣ) cos x)²`, `1/(…)²`, `eˣ/(…)²` *not elementary* in 0.9–1.25 s (refused before; the
  old certificate took 47 s), `D′/D² + x/D` from 4.4–4.8 s to 2.0–2.3 s, the a110 vectors from
  0.8–1.35 s to 0.11–0.17 s, `deg sd = 4` (`x/(2 + cos(2eˣ) cos 2x)`, `x/((2 + cos x)(3 + cos eˣ)(2 +
  sin(eˣ) sin x))`) *not elementary* in 0.14–0.38 s, `(D′ + x D)/D`, `(D′ − D)/D`, `(D′ + D²)/D²`
  *elementary* (0.16–1.9 s; no answer before), `(x + D²)/D²` *not elementary*, `(D₁′D₂ + D₂′D₁)/(D₁D₂)`
  *elementary*, `(D₁′D₂ + x D₁)/(D₁D₂)` *not elementary* (0.85–1.3 s), in the four modes. Not yet:
  multiplicities `m ≥ 3` (refused in 0.2 s: the exact Hermite chains cost a minute), a rational part
  beside several logarithms, numerators expanded into monomials (design notes §19).

*Algebraic constants: the split made fast, constant factors, odd roots, sums (a117).* The parts
`(n₀ + n₁ y)/d` of a115's split by conjugation are read as `n₀/d + N/(Q y)` (`n₁ a Q = N d`
checked, the rational `n₀/d` dropped: `Uni.onNorm_ok`) and decided by `uDecideX` when their simple
poles are rational, else by the inner deciders of the constant-curve routes run on the algebraic
expression (`Uni.cChain_ok`, `Mixed/UnifiedConstSplitN.lean`): `1/((x − √3)√(x⁴ + x + 1))`,
`√(x⁴ − 1)/(x² − √2)` not elementary in about 1 s, where a115 ran over 60 s (40 inputs measured:
no timeout, the slowest 3.4 s). Nonzero constant factors are taken out (`Uni.cpDecide_ok`:
`√2 (x + √3)/√(x³ + 1)`). Beside a root `y = ᵖ√a` of odd prime order (`Mixed/UnifiedConstSplitP.lean`):
`√d ∉ ℚ(x, y)` by the degrees `2` and `p` (`CSP.kappa_notinP`: `Xᵖ − a` irreducible over `ℚ(x)`,
`CSP.no_root`), the expression read as `e₀ + √d e₁` without a normal form (`Uni.kspl_spec`), and
`∫` elementary iff `∫ e₀` and `∫ e₁` are (`CSP.split_mainP`, `Uni.csDecideP_ok`):
`(x + √2)/∛(x³ + 1)` not elementary, `x²(√2 + ∛(x³ + 1))` elementary. The rescaling of binomial
radicands accepts sums `c₀ + c₁ √q` as coefficients, nonzero by the norm `c₀² − q c₁² ≠ 0`
(`Uni.akzSum`, `Uni.akzC_ne`): `1/√(x³ + (1 + √5)/2)` not elementary. All in `Uni.acsDecideP`
(`acsDecideP_ok`), the value of `acsText`; 39 new vectors.

**Algebraic constants beside towers and radicals (a121).** A root of a rational number beside
logarithms and arctangents is decided over the number field it generates, like the exponential
towers of `uDecide0`: `frKq` reads the arguments as rational functions over `ℚ(κ)`, the
derivative of each primitive is checked by cross-multiplication (`etaK_deriv`), and
`Tower.decidePrim` / `Tower.decide3` (`prim2`, `expPrim`) decide in `ℚ(κ)(x)(t)` for every
irreducible factor of the minimal equation of `κ` (`Uni.pkDecide_ok`): `log(x)(x + √2)/(x² + 1)`,
`log x/(x − √2)`, `atan x/(x + √3)`, `eˣ log(x + √2)` not elementary, `log(x + √2)`,
`(x + √2) log² x`, `log x/(x + √2)²` elementary. The split by conjugation is proved once over any
differential subfield (`Uni.CS2.split_gen`, `IntermediateField.restrict`), which gives two
constants beside a square root (`√d ∉ ℚ(x, √a, √d₂)`, `kappa_notin3`, `Uni.cs2Decide_ok`:
`(x + √2 + √3)/√(x³ + 1)` not elementary) and a constant beside a fourth root
(`√d ∉ ℚ(x, ∜a)`, `kappa_notin4`, `Uni.cs4Decide_ok`: `(x + √2)/∜(x⁴ + 1)` not elementary,
`(x³ + √2)/∜(x⁴ + 1)` elementary); sines and cosines of `√2 x` and `x` are read through
`exp(i√2 x)`, `exp(i x)` and decided over `ℚ(i, √2)` (`runTrigN kkDecide`, `Uni.kkDecide_ok`):
`sin(√2 x) cos x` elementary. All in `Uni.acsDecide2_ok` and `trigKKNText`, at the end of the
reference chain; every new answer under 1.5 s.
  The rescaling `x = κu` chosen by an exponential (`rsDecide_ok`) also answers `e^{√2x}√(x²+1)` (*not elementary*).

*Input conveniences (a120).* The parser (`CLI/Parse.lean`, tokenizer and `pAtom`; unverified glue,
the integrand is echoed as understood) also accepts the ways users usually type integrands:
functions without parentheses (`sin x`, `log x / x`, `exp x^2` = `exp(x²)`, `sin 2x` = `sin(2x)`,
`sin x cos x`), powers and inverses written on the name (`sin^2(x)`, `sin^2 x`, `sin^-1(x)` =
`asin x`), `sqrt[3](x)` / `sqrt[3]{x}` for `∛x`, square brackets and braces as parentheses
(`[x+1]^2`, `x^{2}`, Mathematica's `Sin[x]`, `Log[x]`, `ArcTan[x]`, `Sqrt[3] x` = `√3·x`,
`E^x`), capitalised names (`Log`, `Exp`, `Sqrt`), the aliases `tg`, `ctg`, `cotg`, `cosec`,
`arctg`, `arcctg`, `sh`, `ch`, `th`, `cth`, `arcsinh`/`argsinh`/`arsh` (and `cosh`, `tanh`
likewise), logarithms to a constant base (`log10`, `lg`, `log2`, `lb`, `log(a, b)` read as
`log a / log b`), scientific notation (`1e3`, `2.5e-2`), the typographic signs `²`, `³`, `√`, `∛`,
`·`, `×`, `⋅`, `−`, `÷`, a leading `∫` and a final `dx`, and identifiers glued to a function name
(`xexp(x)` = `x·exp(x)`). `π` and `abs` are refused with a message (π is a transcendental
constant outside the input language). On the a120 survey's 56 typed variants of easy integrals,
52 now parse (28 before); the survey (`survey120.md`) found no wrong answer in 1446 random
integrands and ranks what remains undecided.

**Towers of `exp`/`log` over `ℚ(x)`: reduced codes at every level (a123).** The compiler `comp`
builds the code of an integrand with the operations `MO`, which do not reduce fractions
(`a/b + c/d = (ad + cb)/(bd)`), so a derivative-shaped integrand of height 2 such as
`d/dx[1/((3x+1)(log(eˣ+1)+3))]` reached the Hermite reduction with every denominator factor
repeated, and the extended Euclid in `ℚ(x)(t₀)[t₁]` then let the coefficients explode (no answer
in 40 s in any mode). `frontIntegrateF` (hence `integrateTF`, `lineTotal`, `Uni.runLine` and every
mode) now runs `elMWFR` (`Mixed/MTFastR.lean`): `elMWF` with the integrand of each level replaced
by `redFast` (`Mixed/MTRedFast.lean`) before the level's step. `redFast` reads the code as one
fraction of dense multivariate polynomials in `x, t₀, …` (untrusted code: gcd by primitive
pseudo-remainder sequences), writes the reduced fraction back in the canonical form of `redL`
(denominator monic in the last generator, coefficients such codes recursively), and keeps it only
when the exact zero test of `MO` checks `A′B = AB′`, `B, B′ ≠ 0` (`ev_redFast`: same value). The
statements are unchanged: `elMWFR_elM` (an answer of `elMWFR` is the answer of `elM` on the same
code at some bound — the answer of `elM` depends only on the value, `elM_value`), `elMWFR_valid`
(`stepMW_levelOK`; `LevelOK`/`ValidW` see the integrand only through its value), `elMWFR_none`,
`elMWFR_elementary`, `elMWFR_isSome_line`; `frontIntegrateF_valid`, `frontIntegrateF_none`,
`frontF_terminates`, `integrateTF_some/none`, `line_none/line_some` as before (axioms: propext,
Classical.choice, Quot.sound). Effect, on a120's 41 exp/log-tower inputs without radicals or trigonometric functions that timed
out or took more than 2 s (36 survey vectors and the 5 minimal reproducers): timeouts of the
default mode 12 → 4, of `--ref` (≥ 16 s) 21 → 6, total time 241 s → 86 s and 540 s → 163 s; e.g.
the reproducer above 98 ms (default) / 54 ms (`--ref`), 0127 0.19 s, 0151 0.9 s, 0156 1.4 s,
0897 0.7 s, 1002 8.3 → 0.7 s. On 60 fresh random derivatives over towers of height 2 and 3:
default 54 → 58 answered (93 s → 32 s in all), `--ref` 9 timeouts → 1 (249 s → 51 s). The
README's `exp`/`log` examples are unchanged (40–110 ms). Still slow: codes passed *inside* the Risch equation solvers
(`rdeSolM → prdeC → paramLimC`, `mchainW → expLimStepC`) and the unreduced logarithmic derivatives
`ηₘ = g′/g` of the kinds `ksOf` (reducing them would need moving a realization between kinds).

*Reduced kinds through a transfer of realizations (a125).* `Mixed/MTKindRed.lean` reduces every
kind's code (`ηₘ` of a logarithmic level, `aₘ` of an exponential level) by `redFastL` (`redKinds`)
and transfers any realization `T` of `ks` to `T.reKind ks' h : MTower Fc ks' Cc L` for value-equal
kinds (`MTower.KindsEqv`, `kindsEqv_redKinds`): the fields `F m` and evaluations `ev` coincide
definitionally (`reKind_F`, `reKind_ev`), and `reKind_validW` transports antiderivative witnesses
back to `T`, while `memoTbl`/`memoFn` tabulates `ksOf` and `lvOf` once per `frontIntegrateF` call
(`FrontFastW.lean`, `frontIntegrateF_elementary`).

*Checked common denominators for the base Risch equation.* `Mixed/CurveRdeFast.lean` provides
`curveRdeFastG`, `curveRdeFastL` and `curveRdeFast`: the curve's linear system clears denominators
with a checked common multiple computed by polynomial gcds, avoiding the repeated factors in
the existing product. Failed checks fall back to the product. The soundness and completeness
theorems (`curveRdeFastL_sound`, `curveRdeFastL_complete`, and their generic and non-logarithmic
variants) hold over arbitrary constant-field extensions. These are library entry points; the
CLI continues to use the existing tower solver. The broader `MTRdeFast` draft still has
unfinished proofs and is not imported by the main library.

*One radical of a polynomial with random coefficients (a124).* `R(x) ⁿ√P(x)` with `n = 2, 3`,
`3 ≤ deg P ≤ 6` and rational coefficients is now decided by the constant-curve deciders in the
variable `x` itself (`Mixed/OneRad.lean`, `Uni.uDecideOR`, **`uDecideOR_spec`**): the curve
`yⁿ = P(x)` is a curve over `ℚ`, and a83 … a118's deciders, built for `∫ g(eˣ) dx = ∫ g(v)/v dv`,
are stated for every expression in `x` (`UOK`). Before, `uDecideS` sent a quartic without a
rational point, a sextic without a rational root and every cube root of a cubic to a branch point
moved to infinity over the field of a root of `P`, whose torsion search did not end
(`√(−2x⁴ + 2x + 3)`, `∛(2x³ + x + 1)`: more than 300 s; now 0.04 s and 2.6 s). New pieces:
a88's twist `ⁿ√a = ⁿ√κ ⁿ√(a/κ)` for every index (`OneRadKap.lean`, **`kapNRun_ok`**), so the
points at infinity of `P/lc` are rational; a cube root of a cubic projected from a rational point
onto `W² = Δ(s)` and then onto a83's cubic model, each step checked by `biratRun`'s zero tests
(`OneRadCube.lean`, **`cubeRunW_ok`**); `u = 1/(x − x₀)`, which turns the two points at infinity
of a sextic into a pole orbit that a118's model at an irrational root certifies non-torsion
(**`revRun_ok`**: `√(sextic)` in 0.1 s); `uDecideRN`'s check with any decider for a radicand
`q² s` (**`rnRunD_ok`**). The route runs just before `uDecideS` in `refText`, so every earlier
route keeps its answer. On a124's grid of 264 integrands plus a120's 22 slow ones, the inputs
without an answer within 5 s went from 99 to 27 (`--ref`); none changed its answer. Still slow:
cube roots of sextics (genus 4), poles over quadratic fields, and a square factor in a sextic with
poles (`one-radical-speed-notes.md`).

*One radical: the residues at infinity computed (a128).* `uDecideSG` decides the residue-free
class `A/D + ∑ B yʲ/Pᵏ` on `yⁿ = P(x)` only when `n ∤ j deg P`, where the residues at the places
at infinity vanish by degree; for cube roots of cubics and sextics and square roots of quartics
and sextics they are numbers, and the tool sent such integrands to the branch-point route
(`(sextic)^{−1/3}`: no answer in 20 s). The residue of `R yʲ/P` along each twisted expansion
`x = s⁻ⁿ`, `y = c s⁻ᵈ W(sⁿ)` is `−n cʲ λʲ` times one coefficient of `rev R · (rev P)⁻¹ · Vʲ`
(`Vⁿ = rev P / lc P`); it is read on truncations proposed by an untrusted function and checked by
multiplication modulo `Xᴹ` (`ps_pow_congr`: two `n`-th roots with the same unit constant term
agree modulo `Xᴹ`) (`Mixed/SupInfRes.lean`, **`res_inf_cert`**). When it is zero, the decision of
`super_decides_gen` goes through unchanged (**`super_decides_genR`**, **`super_decides_pow_genR`**);
`Mixed/SupInfFront.lean` (**`infCheckQ_sound`**, **`kumFastGR_spec`**, **`uDecideSGR_spec`**)
decides holomorphic integrands (`(sextic)^{−1/3}`, `x (sextic)^{−2/3}`, `(cubic)^{−2/3}`,
`1/√(sextic)`: not elementary) and exact derivatives in about 0.1 s, in every mode (the cube
roots of cubics that took 2–10 s in `--ref` and `--nocert` now take 0.1 s). `Mixed/OneRadX.lean`
(**`uDecideORX_spec`**) runs it before a124's chains and adds, for a square root of odd degree, the
deciders that certify one pole at a time over the field of that point (`uDecideSHP`, then
`uDecideSHNFast`): `3/((x² + 3x + 3)√(quintic))`, whose field of poles and ordinates has degree 8,
is not elementary in 2 s. On a128's grid of 226 random integrands the inputs without an answer
within 5 s went from 87 to 79 (`--ref`) and from 89 to 80 (default); none changed its answer.
Cube roots with a non-zero residue at infinity or with finite poles (genus 3 and 4) remain out of
reach of the torsion oracles (`one-radical-speed-notes.md`, a128).

**Exponentials of polynomials with constant offsets** (a129; `Mixed/UnifiedDepAff.lean`, on top of
`Mixed/UnifiedDepExpF.lean`, now imported). `exp(2x − 1)` beside `exp(1 − 2x)`, `exp(x + 1)`
beside `eˣ`, `exp(2x + 3)` beside `exp(3x)` and `exp(2x/3 + 1/3)`: under `Realizes` every such
node is any solution of its equation, so `exp(aᵢ) = κᵢ ∏ₗ exp(b_l)^{K_il}` with unknown nonzero
constants `κᵢ`. `daDecide` reads the expression so (`b_l` a `ℤ`-basis of the lattice of the
non-constant parts of the arguments, found by an integer echelon form, `U K = I` checked:
`affSplitRun_ok`), adjoins roots of the constants when needed (`cstRootLiftList_ok`), takes the
constants out as a factor and rescales the base exponentials by them (`cfRun_ok`, with a planner
that also solves the scalings of coefficient `k ≠ ±1`), then runs `uDecideKFME`, the square-root
deciders without poles, `twrRead`, `cfChain`, `chainC` (**`daDecide_ok`**: `UOK`, no hypothesis
beyond `Realizes`): `exp(x + 1)/(eˣ + 1)`, `e^{2x−1}/∛(e^{1−2x} + 3)`, `√(e^{2−2x} − 3) eˣ`,
`log(log(x + 2))/(eˣ e^{3/2−9x/2} + 1)`, `eˣ e^{x²−3x+1} exp(−e^{x²−2x})`. When the answer
depends on the constants (`log(eˣ + 1)/(e^{−x−1} + 2)` is elementary for `κ = 2`), they are read as
integer powers of `exp(c₀)` (`c₀` the rational gcd of the offsets), transcendental by
Hermite–Lindemann (**`daDecideH_spec`**, under `ExpConstRel`, printed in the certificate line).
Route `a129Text`, last in the reference chain, gated (`daGate`). Survey cluster 9: 7 of 11 decided
(0721, 0756, 0771, 0958, 1238, 1271, 1287); 41 generated inputs: 41/41 in the four modes (before:
23 in `--ref`). Several radicals (survey cluster 8): the normalisations to one radical (products,
one radicand with several indices, coprime indices, conjugates, independent square roots by
conjugation) were already in the library (43/43 textbook shapes decided); the 99 survey inputs
need a faster one-radical decider (A, B, D), Trager on a compositum or on a plane curve (C, E, F),
or antiderivative proposals (G) — see `notes/depexp-radicals-notes.md`.

**`acos` read exactly (a131).** `acos(z)` is now read as `2·atan(√(1 − z²)/(1 + z))`, equal to
`acos z` on all of `(−1, 1]` (the half-angle formula; the field `ℚ(x, y, t)`, `y² = 1 − z²`, is the
same as before). The former reading `atan(√(1 − z²)/z)` has the right derivative but equals
`acos z − π` for `z < 0`, so every printed antiderivative with `acos` was wrong where its argument
is negative (`rtb 'acos(x)'`, `acos(x)^2`, `(x^2+1)*acos(1-2*x)`); they now differentiate back to
the input on both sides of 0 (sympy/mpmath at real points: all 48 `acos` E vectors of
`tests/integrals.txt`). The readings of the other inverse functions are
exact on their real domains and documented in `applyFn`: `asin` on `(−1, 1)`, `acot z = atan(1/z)`
(`z ≠ 0`, sympy's convention), `asinh` everywhere, `acosh` on `[1, ∞)`, `atanh` on `(−1, 1)`; new:
`acoth` (`|z| > 1`), `asech` (`(0, 1]`), `acsch` (`z ≠ 0`), with the spellings `arcoth`, `arccoth`,
`ArcCoth[…]`, `coth^-1(…)` etc. Deciders tuned to the former shape (`asnTP3`, `asnMG`, `LG.lgBM`,
`QR.qrB`, and the exact-derivative searches `exDecide`, `rexDecide`, `rexDecideN`) take the input
in the former reading through a proved change of reading (`Mixed/UnifiedAcos.lean`: `AC.acF`
writes every `2 atan(√(1 − z²)/(1 + z))` as `atan(√(1 − z²)/z)`; `acRead_core`: the new node,
valued `2·ρ(atan(√(1 − z²)/(1 + z)))`, realizes the new expression with the same field and the
same value, because the two arctangents have the same derivative when `y² = 1 − z²`, `ac_deriv`;
`acRd_ok`, `acBr_spec` under `RealBranch`), so no decision is lost. Messages: symbolic parameters
(`a*x`, `x^n`) are reported as unsupported symbolic constants; `abs`, `|x|`, `sign`, `floor`, … as
unsupported piecewise functions, `ln|u|` with the hint `log(u)`; "trigonometric functions of
these arguments: …" names the arguments.

**`log` of a conic without a rational point (a132; `Mixed/UnifiedEulerK.lean`, one of the 20
unverified files of 2026-12-10, now built, checked and imported).** `log(x + √(3x² + 3x + 2))`,
`log(√(−3x² − 2))`, `x log(√(3x² + 2x + 2))`, `log(√(2x² + 3))/(x² − 3x)`: the conic
`y² = a x² + b x + c` has no rational point, so `conPDecide` (a line through a rational point)
cannot read it, and every route after it ran out of time (survey130 cluster 10: 0/16). Euler's
substitution with the constant `s = √a` adjoined (`exists_sqrt_ext`), `w = s x + y`,
`x = (w² − c)/(2sw + b)`, `y = (s w² + b w + s c)/(2sw + b)`, makes the field `C(w)`; the integrand
times `dx/dw` is decided over `ℚ(s)(w)` by the towers with one algebraic constant
(`pk1NFDecide`: `Tower.decidePrim`/`decide3` over `NFC.NF f`; `hexpNFDecide`), then `runRatK`,
`prDecide`, `uDecide0`, `csDecide`, `akcDecideA`, `chainC`, `uDecideX` (**`eulerKCore_spec`**,
**`eulerKRun_ok`**, **`uDecideEulerK_ok`**: `UOK`, for every search and certificate function).
Hooked right after `conPDecide`, with the same gate (one square root of a quadratic, a logarithm,
no exponential, no arctangent). Survey: 16/16 of cluster 10 (a120 and a130 reproducers) decided in
0.05 s in `--ref` (before: no answer in 20 s); 30 generated pointless conics (15 elementary,
15 not elementary: `log(√q)·R(x)` with a pole of `R` where `q ≠ 0`) 30/30 in the four modes
(default ≈ 4 s each, the time of the abandoned antiderivative search; `--ref`/`--nocert` ≤ 0.2 s).
The other file aimed at the top clusters, `UnifiedAtanLogI.lean` (`atan u = (1/2i) log((1 + iu)/(1 − iu))`
over `ℚ(i)`), is proved (`uDecideAtanLogI_ok`) but was left out: `Tower.decide3` on its `primExp`
and `nestedLog` towers over `ℚ(i)` does not finish (`atan(eˣ)/√x`: > 400 s) and the common
cluster-5 shapes have one generator too many for it. Triage of all 20 files:
`notes/triage-20261210.md` (CurveNFDecide, UnifiedConstPrimKK, UnifiedTrigHexpMore and FrontSemLog
build, are proved, and decide inputs the tool refuses today: next candidates).

**(a133) Sines and cosines of sines, cosines and exponentials; one radical over a tower with the
radicand on top.** `Mixed/TrigNest.lean`: read with `sin a = (t − 1/t)/(2i)`, `cos a = (t + 1/t)/2`,
`t = exp(i a)` at every depth (`sin(x/3) sin(sin x)`, `exp(sin(eˣ))`, `cos(cos(log x))`,
`cos(sin(2x − 1)) tanh(3x)`, `tan(cosh(x + 1))`, `eˣ cos(x/(x + 1))`), the expression has the nodes `i`, an exponential
`v = exp(α x + β)` of a linear argument (`α = c` or `c i`) and one or two exponentials
`exp(p x + R(v))`, `R` rational over `ℚ(i)`. With `D = (α v)⁻¹ d/dx` they are hyperexponential over
`ℚ(i)(v)` (`η = p/(α v) + R′(v)`, proposed reduced and checked by cross multiplication) and
`θ = α x` is a logarithm of `v`: `Tower.decide3` of the shape `hexpPrim` over `ℚ(i)(v)(θ)`
(**`Uni.tqFor1_spec`**), or `hexpHexp` under the logarithm `θ` (**`Tower.decide3_hexpHexp_log`**,
**`Uni.tqFor2_spec`**); two exponentials of rational functions of `x` (`eˣ cos(x/(x+1))` in the
variable `x`): **`Uni.tqFor0_spec`**; `Uni.tqChain` also after `u = log x`, `v = exp x`,
`w = root(x, k)` (**`Uni.tqChain_ok`**). The non-vanishing of the denominators at `v` is
`nf_eval_ne_zero` (a non-constant element is transcendental over the constants). CLI:
`a133TrigText` (last; first for a sine or cosine of a sine or cosine, where the routes before it
time out: `x cos(sin x)` 16 s → 0.05 s), gated (no quotient in the nested arguments, at most three
exponentials, at most one quotient by a sum in the exponentials); refusals now name the arguments
("unsupported: trigonometric functions of these arguments: x, sin(x), sin(sin(x))").
`Mixed/RootPad.lean`: `runRootNP` needs the radicand to be a polynomial in the **top** generator
of the tower read from the expression, whose order puts the radicand's nodes first
(`∛(x + eˣ) log x`: tower `ℚ(x)(eˣ)(log x)`, outside); `rpRun` replaces the node `ⁿ√a` by
`ⁿ√(0·p₁ + … + a)` (**`Uni.rpRun_ok`**: correct for every correct decider), so the other nodes come
first; **`Uni.rpNP_total`** (the eventual answer of `runRootNP_total` carried over: on the class
`rpCls` some residues and bound answer), `Uni.rpDecideT` by `Nat.find` (**`Uni.rpDecideT_spec`**),
`Uni.rpChain` also after `w = root(x, k)`, `v = exp x`, `u = log x` and the constant offsets of the
exponentials (**`Uni.rpChain_ok`**). CLI `a133RootText` (last): decides `∛(x + e^{−2x−3}) log x`,
`√(log(−3x−2) + 2) e^{2√x} eˣ`, `∛(x² + eˣ) log x`; on the class without an answer at bound 0
(`(3x − 3)∛(eˣ + 3) e^{√x}`) it says so and names the theorem of the eventual answer, instead of
"no answer at this bound". All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**Four of the 2026-12-10 files wired in (a134; `Mixed/CurveNFDecide.lean`,
`Mixed/UnifiedConstPrimKK.lean`, `Mixed/UnifiedTrigHexpMore.lean`, `Mixed/FrontSemLog.lean`).**
Hooked last in `refTextE` (`a134Text`, after `a129Text`), each with its own certificate line:
(1) **curves over a number field of constants** (`uDecideCurveNF_ok : UOK`): one constant
`κ = ᵐ√c` and one radical `y = ⁿ√p`, `p ∈ ℚ(κ)[x]` squarefree of genus at least 1; the integrand
normalized in `ℚ(κ)(x)[y]/(yⁿ − p)` (inverses proposed and checked by multiplication) and decided
over `NFC.NF f` for every irreducible factor `f` of `kᵐ − c`, by the residue-free route
(`super_decides_pow_gen`), the torsion and pseudo-elliptic route over an extension splitting the
poles, or the branch-point route. `1/√(x³ + √2 x + 1)` — the input left open by every constants
agent since a113 — is now *not elementary* (0.04 s), `(√2 x + 3)/(x √(x³ + 2x² + 2√2 x + 1))`
*elementary* (`log((1 + √2 x − y)/(1 + √2 x + y))`), `1/∛(x⁴ + √2 x + 1)`, `√(x³ + √2 x + 1)` not
elementary; the extensions are now built from fields of degree ≤ 4 and used up to degree 8 (as
written, a degree-16 field took 11–33 s to build and the torsion search there did not finish).
(2) **two constants beside a tower, Euler conics with an algebraic constant**
(`uDecideEulerPKK_ok : UOK`, `tDecidePKKN_spec`): `log(x + √(3x² + √2))` elementary,
`√(x² + √2) eˣ`, `sin(x) log(x + √2)`, `cos(x) e^{1/(x+√2)}`, `e^{√3 x} log(x + √2)` not elementary.
(3) **height-three hyperexponential towers** (`uDecideHexpMore_ok : UOK`,
`tDecideHexpMoreN_tok : TOK`): `cos(x) e^{atan x}`, `e^{e^{atan x}}`, `log(x) cos(1/x)`,
`atan(x) sin(1/x)`, `e^{atan(log x)}`, `eˣ cos(x/(x+1))` not elementary. (4) **dependent
logarithms up to a constant** (`frontSemLogDecideC_okF : UOKF`): `log(2x) − log(x)` is a constant
`κ` in every model (a checked `LogTree`), absorbed by shifting `x` or another logarithm:
`eˣ/(log(2x) − log(x) + x)`, `1/(log(x eˣ) − x − log x + log(log x))` not elementary for every `κ`
(and `x eˣ/(log(2x) − log(x) + x)²`, whose answer depends on `κ`, is still refused). 67 new
vectors; of 58 survey and notes inputs, 31 newly answered, refusals unchanged in cost (≤ 0.2 s,
`√(x⁴+1)/(x² − √2)` 1.7 → 3.3 s).

**(a136) Trigonometric leftovers: nested sines and cosines with constant offsets, a quotient by
an expression in one argument beside a numerator in another, `eᶜˣ` beside a sine or cosine of
`log x`.** `Mixed/TrigNestMu.lean`: `exp(sin(x + 1)) cos x`, `cos(sin(x + 1)) sin x`,
`sin(cos x) cos(x + 2)`, `x cos(sin(x + 1)) cos x`: the linear arguments are `k β x + n η` (`η` the
rational gcd of the offsets), read with `exp(i(k β x + n η)) = μⁿ τᵏ`, `μ = exp(i η)` a constant node,
also inside the nested arguments. The answer depends on `μ` (`exp(sin(x + 1)) cos x` is elementary
iff `sin 1 = 0`), so the deciders of `TrigNest` are rerun over the computable field
`ℚ(i)(μ) = RFC.RatFuncC (NFC.NF (k² + 1))`, embedded in the constants when `μ` is transcendental
(Lindemann–Weierstrass for the real functions; a hypothesis of the theorem, printed in the
certificate line, with its proof from Schanuel's theorem, `Uni.mu_transc_of_algebraic`): `Uni.tmFor1_spec`, `Uni.tmFor2_spec`, **`Uni.tmDecide_ok : UOKS η (tmDecide η)`**,
`Uni.tmDecide_spec` (the readings `ratKvG`, `linXRG`, `toMEθG`, `toMEvG` take the constant nodes
from a table, for any field of constants; `rf_eval_ne_zero`). `Mixed/TrigQuot.lean`:
`cos x/(2 + sin x²)`, `x cos x²/(2 + sin x)`, `sin x²/(1 + cos² x)`, `cos x/(3 + sin √x)` timed out
(16 s / > 20 s): `tqFor0` decides them in 0.1–0.2 s when the exponential under the quotient is the
lower one of the tower (**`Uni.tqChainQ_ok`**, also in `w = root(x, k)`). `Mixed/TrigExpLog.lean`:
`eˣ tan(log x)`, `x eˣ tan(log x)`, `e^{−x} tan(log x)`, `eˣ/(2 + sin(log x))`: after `u = log x`,
in the variable `v = exp(i u)`, `W = x = eᵘ` is hyperexponential over `ℚ(i)(v)` and `e^{cx} = exp(c W)`
the shape `expArgHexp`; **`Tower.decide3_expArgHexp_log`** takes the decision in the subfield without
the logarithm `θ = i u` of `v`; `Uni.teFor_spec`, **`Uni.teChain_ok`**. CLI: `a136MuFirst` and
`a136QuotText` first in `direct` (gated as `a133TrigText`), `a136MuText`, `a136ExpLogText` last.
Still open: three nested levels (`sin(sin(sin x))`: an exponential of a Laurent polynomial in an
exponential), `√x tan(log x)`, algebraic offsets (`sin(x + √2) cos x`), offsets of `log`/`exp`
arguments (`sin(log 2x) cos(log x)`, `sin(e^{x+1}) cos(eˣ)`), `x cos(e^{eˣ})`, and the arcsine
products (`cos(2x − 1) asin(x/2)`, 16 s). All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**(a135) Towers of logarithms and arctangents: `log(x) atan(eˣ)`, `eˣ atan(log x)`,
`x^{1/4} atan(log x)`.** Over `ℚ` an arctangent `t = atan a` is not a logarithm, but it is a
primitive (`t′ = a′/(1 + a²)`), and towers of primitives with arbitrary nested derivatives are decided by
Risch's primitive case (`Tower.NestP.nestN_decides`, never wired before). `Mixed/UnifiedNestPrim.lean`:
`npDecideN nodes e` compiles the nodes of `e`, all `log a` (`t′ = a′/a`) or `atan a`, level by level
(`npComp`; the derivative codes `npEta` computed once and stored as data, `npLook_fix`), checks the tower
certificate `nestCert` and answers `elemN` (**`Uni.npDecideN_spec`**: correct in every differential field
generated over its constants by `x` and values realizing the nodes; the tower is built level by level from
the realization, `npTower_ht`, through the towers truncated above each level and the congruence of
`nestCert`). The codes of `Tower.NestP` are never reduced, and they grow without bound (19 s on
`log log x · atan x / x`, over 60 s on other orders of the nodes): `Mixed/NestRDefs.lean` …
`Mixed/NestRDecide.lean` are the copy `Tower.NestR` of `Computable/NestP*.lean` over the operations
`opsQ` in which every operation is followed by `redF` (a constant denominator divided out, else
`GPoly.redFrac`; `NestRTower.redF_sem`: the value is kept), the proofs unchanged
(**`Tower.NestR.NestTower.nestN_decides`**): 0.06 s. `Uni.npChain` (**`Uni.npChain_ok`**) runs it as it
is, after `v = exp x` (`eˣ atan(log x) = ∫ atan(log log v) dv`), `u = log x`, the affine changes, and
`w = root(x, k)`; at most four nodes (`npMax`; height 4: 0.5–0.8 s; refusals ≤ 10 ms). CLI `a135Text`
(last in `refTextE`, gated by `Uni.npGate`: an arctangent, only logarithms, arctangents, exponentials and
roots of `x`; with `exp(k b)` read as `(exp b)ᵏ` first, `twpRun_spec`): decides `log(x) atan(eˣ)`,
`eˣ atan(log x)`, `x^{1/4} atan(log x)`, `cosh(x) atan(x)`, `atan(log x)/(eˣ + 2)`, `atan(x) log(log x)`,
`atan(log(log x))`, `log(x)² atan(eˣ)` (all not elementary, 0.2–0.4 s, in all four modes). Not covered:
an exponential *under* the arctangent's level with a non-constant derivative of its argument
(`atan(eˣ)/√x = 2 atan(exp(w²))`, `x^{1/4} atan(eˣ)`, `e^{−√x} atan(eˣ)`): the arctangent of a
function of `exp(p)` has the constant residues `±1/(2i)`, so neither `liExp` (non-constant residues)
nor `primExp` (a logarithm over the constants) of `Tower3Spec` applies over `ℚ`, and the tower theory
with exponential levels (`MT`, `NestX`) asks the primitives to be logarithms. All theorems: `propext`,
`Classical.choice`, `Quot.sound`.

**Several square roots: a root over a conic read in its value, two square roots split with the
parts decided by the one-radical deciders** (a137; `Mixed/UnifiedNestQ.lean`,
`Mixed/UnifiedBiquadU.lean`). *Nested roots over a conic*: for `y = √q`, `q = a₂x² + a₁x + a₀`,
and `w = ⁿ√(ℓ₀ + ℓ₁x + c y)` the curve `(wⁿ − ℓ₀ − ℓ₁x)² = c²q(x)` is of degree two in `x`:
`A x² − B(w) x + C(w) = 0` with `A = ℓ₁² − c²a₂`. For `A ≠ 0` the element `s = 2Ax − B(w)`
satisfies `s² = Δ(w) = B² − 4AC`, so `ℚ(x, y, w) = ℚ(w, s)` is one square root over `ℚ(w)`
(genus `n − 1` at most); any rational expression in `x`, `y`, `w` is read in `w` (`nqSig`), times
`dx/dw = 2n wⁿ⁻¹ y/(2ℓ₁y + c q′(x))`, the derivation rescaled, and decided by any `UOK` decider
(**`nqRun_ok`**; the non-vanishing of `y`, `w`, `dx/dw` from `x′ = 1`, `quad_ne`). For `A = 0` the
field is `ℚ(w)`, `x = C(w)/B(w)` (**`nqRun0_ok`**, `B(w) ≠ 0` from `disc q ≠ 0`); **`nqDecide_ok`**.
`√(x + √(2x² − 3x − 3))`, `√(√(−x² − 2) + 3)`, `x√(x + √(2x² − x − 1))` are not elementary (an
elliptic integral in `w`), `∛(x + √(x² + 3x + 3))/x`, `x²√(2x + √(4x² + x + 5))` elementary. *Two
square roots*: `biquad_specG` (the split of `(n₀ + n₁y₁ + n₂y₂ + n₃y₁y₂)/d` over the three
quadratic subfields) took its parts from Kummer certificates only, which do not exist for a part
of genus ≥ 1 with poles; now any `UOK` decider decides the parts (`rawU`, **`rawU_sound`**:
`RawSound`; **`runBiquadU_ok`**), the tool's being `bqPartD` (an antiderivative checked on the
curve, `uDecideKA`, then `uDecideORX`; a syntactically zero part is elementary):
`1/(√(x² − 3x − 3) + √(−x³ + 3x² + 2x + 3))`, `1/(√(−x³ + 3x² + x − 1) + √(2x³ − 3x² + 2x − 1))`,
`√(−3x² + x + 2) √(−x² + 3x + 2)` (no answer in 20 s before; not elementary in 0.1–0.7 s). Route
`a137Text`, early in the reference chain, gated (nodes: the two roots; for two square roots of
polynomials, a denominator with roots after the rationalisation or the product alone). Survey
cluster 8: 10 more of 99 decided, 12 → 22 (0804, 1218; 1151, 1154, 1163, 1185, 1223; 1168, 1188, 1195);
119 generated inputs (69 nested, 50 two square roots), all decided in the four modes.

**Printed antiderivatives with the radicals of the input; long sums term by term (a139;
`CLI/RadSign.lean`, `CLI/LongSum.lean`, hooks in `Main.lean`).** (1) The reading of the radicals
(`PE.simpRad`) writes `ⁿ√(s² q)` as `s ⁿ√q` and `√(q/s²)` as `√q/s` (n even): the decision is
unaffected (`y ↦ −y` is an automorphism of the field), but an antiderivative printed with `y` the
principal root `√q` was an antiderivative of the input only where `s > 0` (a138's survey:
`√(x²) e^{x²}`, `√(−x⁴ − 2x³ + 3x²) + log(x + 3)`, sympy's derivatives of `acsch`). `rtb` now prints
`y` through the radical of the input — `where y = root(x*x*(3*x*x + x + 3), 2)/(x), y^2 = 3 + x +
3*x^2`, `substitution: y = root((x*x + 1)*1/(x*x), 2)*(x)/(1), y^2 = 1 + x^2, u = (y - 1)/(x - 0)`
— so that the printed `F(x, y)` is an antiderivative on the whole real domain; when the radical
disappears in the reading (`√(x²) = x`) or shares its radicand with a radical of the other sign,
it prints the domain of the answer and the answer for the other sign (`branch where x < 0, …`).
Display only: no decision, theorem or reader changes. On 47 new inputs of this kind, 20 printed
antiderivatives were wrong for `s < 0`; now all 47 are right on the real line (a139's
`gen/adcheck3.py`, a138's checker with these displays); the 1078 radical E vectors of the tests
are unchanged in their decisions. (Remark: `(√(x²) − x) e^{x²}/x`, zero for `x > 0`, is answered
*elementary* by the reading `√(x²) = x`; the branch line now says that for `x < 0` there is no
elementary antiderivative.) (2) A sum of at least 6 top-level terms is first decided term by
term, in all four modes: elementary when every term is (certified antiderivatives or decisions,
`HasElementaryIntegral.add`), not elementary when exactly one term is — certified by the reference
function in the field of its own nodes — and every other term is elementary (`termwise_not`,
`hei_iff_steps`, as a127's `termwiseRef`); otherwise the chain runs on the whole as before. a138's
40 long sums: default 30 → 40 answered (median 3.6 → 0.3 s), `--total` 32 → 39, `--ref` and
`--nocert` 30 → 40; `sin²x + tan x + sec²x + cos³x + x² sin x + 1/(1 + cos x) + eˣ sin x + x cosh x
+ tanh x + x`, unanswered in every mode at 40 s, is elementary in 0.2 s. 50 new vectors in
`tests/integrals.txt`, 11 in `tests/proposal-only.txt` at the time (moved to `tests/integrals.txt` by a147, which answers them in `--nocert`).

**(a140) An arcsine or arccosine of a linear argument beside sines, cosines and exponentials:
`cos(2x − 1) asin(x/2)`, `sin x asin x`, `x cos x asin x`, `cos x acos x`, `eˣ asin(x)²`.**
`Mixed/AsinTrigSub.lean`: the change of variable `x = (sin u − q)/p` for the arc node of a linear
`L = q + p x` (`linOf`), proved in the house shape. With `S = L`, `C = √(1 − L²)` and the derivation
`D = (C/p) d/dx`, `D S = C`, `D C = −S` and `D u = 1` for `u = asin L` (`asinN`), or for
`u = −2 atan(C/(1 + L))` (`acosN`; `acos L = −u + π` up to the constant); the expression is read in
`u` (`sgA`: `x ↦ (sin u − q)/p`, the arc node ↦ `u`, every other node keeping its value, checked by
the reading back `tauA`), multiplied by `dx/du = C/p` and decided by a decider for sines and cosines
of the variable (`TDOK`): `Uni.AT.aCoreA_spec`, **`Uni.AT.aDecA_ok : TDOK DT → UOK (aDecA DT)`**
(`hasElementaryIntegral_rescale_iff`). The decider used: `sin u`, `cos u` read through `T = exp(i u)`
over `E(i)` (`teRd`, **`Uni.AT.teExp_tdok : UOK D → TDOK (teExp D)`**) and a133's `tqChain`; after the
change of variable `cos(2x − 1)` becomes `cos(4 sin u − 1)`, an exponential `exp(i(4 sin u − 1))` of a
Laurent polynomial in `T`, a133's class: **`Uni.AT.asTq_ok`**. Another square root of a multiple of
`1 − L²` (`√(1 − x²/9)` beside `asin(x/3)` written by sympy) is written `± c √(1 − L²)`, the decision
taken for both signs and kept when they agree (`sqRatio`, `rootSgnK_ok`, **`Uni.AT.asTqS_ok : UOK
asTqS`**); otherwise (`√(9 − x²)`) on its real branch, `asBr_spec` under the printed hypothesis
`RealBranch` (a theorem about the real principal roots, `realBranch_real`). CLI `a140AsinFirst`, first
in `direct`, gated (an arc node of a linear argument, a sine, cosine or exponential, no quotient in
their arguments, at most one exponential node in the reading, no quotient by an expression with an
exponential node other than a monomial): the five arcsine products that took 16 s (default) or more
than 20 s (`--ref`) are decided (N) in 0.03–0.2 s; 9 of the 48 survey inputs with an arcsine or
arccosine that were undecided are now decided. Still open: two exponential nodes after the reading
(`eˣ sin x asin x`, `eˣ cosh(3x + 3) asin(x/3)`), quotients by sines and cosines (`asin x/sin x`,
`tan x asin x`: decided by the route in 0.1–9 s, gated off for time), nested arcsines
(`cos(x asin x)`), `e^{−√x} asin x` (`√(sin u)` after the change of variable). All theorems:
`propext`, `Classical.choice`, `Quot.sound`.

**(a142) Three leftovers of a136 and a137: sums of two radicals term by term without
certificates, a root of `x` beside a trigonometric function of `log x`, arguments that differ by
algebraic constants.** *`--nocert` and `f(√p) + g(√q)`*: `x√(x³ − 2x − 1) + √(3x − 2)/2` had no
answer in 60 s with `--nocert` (the whole expression has no fast total decider; each term takes
0.04 s). `refTextP` now tries the parts first (`termwiseRef`: `termwise_not`, `termwise_el`,
`hei_iff_steps`) when the certificate data are off and every part has only radicals: 6 of 10
generated such sums timed out before, all 20 are decided in at most 11 ms, and the two vectors
dropped by a137 are restored. *`√x tan(log x)`* (`Mixed/TrigRootLog.lean`): after `u = log x` the
node `R = root(k, exp u)` is an exponential (`Rᵏ = X`, `X′ = X` give `R′ = R/k`), so the field is
generated by `W = exp(u/k)` with `x = Wᵏ` (`rxSub`, **`Uni.rx_core`**: the values realize the
reading, generate the same field, give the same value; **`Uni.rxRun_ok : UOK D → UOK (rxRun D k)`**);
then `i`, `exp(i u)`, `W` are two independent exponentials over `ℚ(i)(u)` (`uDecide0` or `expExpK`,
`Uni.rxDec_ok`), **`Uni.rlDecide_ok : UOK rlDecide`**. `√x tan(log x)`, `∛x tan(2 log x)`,
`x^{3/2}/(2 + sin(2 log x))`, `x^{1/4} cos(½ log x)/(2 + sin(½ log x))` are not elementary (refused
before; 0.15–0.8 s). *Algebraic offsets* (`Mixed/TrigShiftAlg.lean`): the constant `h` of the
arguments `k β + n h` enters a136's decision over `ℚ(i)(μ)` only through `P = cos h`, `Q = sin h`,
so the reading `shiftReadA` of arguments `q(x) + a + b√m` (pairs `(a, b)`, integer multiples of
one pair) and `tDecideS` decide `sin(x + √2) cos x`, `tan(x + √2) tan x`, `sin(x + √2)/(2 + cos x)`
(elementary), `sin(x + √2) cos x/x`, `exp(x²) cos x cos(x + √3)` (not elementary) under the hypothesis
that `cos h` is transcendental (Lindemann–Weierstrass for algebraic `h ≠ 0`, printed in the
certificate line; `Uni.mu_transc_of_algebraic` proves it from Schanuel's theorem): **`Uni.tDecideSA_spec_val`**. The nested shapes `exp(sin(x + √2)) cos x`,
`cos(sin(x + √3)) sin x` use a136's `tmDecide 1` on a reading whose constant node `μ` stands for
`exp(i h)` (`Realizes` asks of it only `μ′ = 0`, `UOKS` its transcendence). Routes `a142ShiftText`,
`a142MuText`, `a142RootLogText`, last in the reference chain (gated: the square root of one
rational non-square constant in the arguments; a root of `x` and `log x` among the nodes).
73 new vectors. All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**(a141) Three nesting levels: an exponential of a Laurent polynomial in an exponential.**
`sin(sin(sin x))`, `exp(sin(sin x))`, `cos(sin(cos x))`, `sin(sin(sin x)) cos x` (not elementary),
`sin(sin(sin x)) cos(sin x) cos x`, `exp(cos(sin x)) sin(sin x) cos x` (elementary). In the reading of
`a133TrigText` (`v = exp(i x)` the variable, `D = (i v)⁻¹ d/dx`), `t₁ = exp(i sin x) = exp((v − 1/v)/2)`
is hyperexponential over `ℚ(i)(v)` and `t₂ = exp(i sin(sin x)) = exp((t₁ − 1/t₁)/2)` has
`D t₂ = (G/t₁ᵏ) t₂` with `G/t₁ᵏ` a Laurent polynomial in `t₁` (`k ≥ 1`, `t₁ ∤ G`, `deg G > k`), a
shape no `Tower3Spec` covers (`expArgExp`/`expArgHexp` take polynomial arguments). New
`Tower3Spec`-like decision, `Mixed/ExpLaurentRDE.lean` + `Mixed/LaurentArgDecide.lean`: for an
integrand `A/(c t₂ˢ)` the Risch equations `y′ + (j − s)(G/t₁ᵏ) y = Aⱼ/c` over `K₂ = R(x)(t₁)` are
solved by `Tower.rdeEL` (the denominator `t₁^σ D₁` of a solution bounded by
`Differential.rde_denominator_laurent`, then the top-down loop `GPoly.rdeNCLoop`, complete by
**`Tower.rdeEL_complete`**); one equation without solution gives non-elementarity by Liouville
(**`CPoly.not_elementary_EL`**, with `Differential.transcendental_exp_laurent` and
`exp_laurent_no_new_constants`), all solvable with a zero `t₂ˢ` coefficient gives the antiderivative
`Σ (yⱼ t₂ʲ/t₂ˢ)` (**`Tower.integrateEL_decides`**, `_val`, `_concrete`, `tr3_EL`); the tree decision
**`Tower.decideEL_nat`** (any differential field generated by `x`, `t₁`, `t₂` and constants,
`t₂ = exp(tA)` with `(tA)′ = G/t₁ᵏ` checked on codes, `elArgChk`, `arg_w₃EL`). `Mixed/TrigNest3.lean`:
**`Tower.decideEL_log`** (the decision in the subfield without the logarithm `θ = α x` of `v`),
`Uni.tlFor_spec`, **`Uni.tlDecide_ok : UOK tlDecide`**, **`Uni.tlChain_ok : UOK tlChain`** (also after
`u = log x`, `v = exp x`). CLI `a141NestText` in `direct` after `a133TrigFirst` (gated: nested sines or
cosines, three exponentials in the reading, no quotient in the arguments); 0.05–0.15 s in all four modes
on 46 new vectors (19 E checked by sympy differentiation, 27 N by sympy `risch_integrate` on the real
analog `i → 1`). Integrands whose denominator is not a monomial in `t₂`, or with a non-zero `t₂ˢ`
coefficient when all equations are solvable, are left to the later routes (no answer). Still open:
`x cos(e^{eˣ})` (four levels: `x` itself is the logarithm `θ`, not in the subfield), real Laurent
towers outside the trigonometric reading, offsets of `log`/`exp` arguments (`sin(log 2x) cos(log x)`:
the constant `2ⁱ`; `sin(e^{x+1}) cos eˣ`: the constant `e`), four exponentials in the reading
(`exp(sin(sin x)) + sin(sin(sin x))`). All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**Antiderivatives on a compositum of radicals, proposed by an ansatz and checked; a quartic part
with a rational point decided one pole at a time** (a143; `Mixed/UnifiedAntiProp.lean`,
`Mixed/OneRadPt.lean`). *Several radicals*: derivatives of expressions with nested radicals,
radicals of constants beside radicals of `x`, radicals of different indices
(`(√(√q + 2) + ∛2 x^{1/3})′`, `(√(3^{1/5} q^{1/5} + 3))′`, `(q₅^{1/5} √q₄ − (3/4) g/(2x + 3))′`)
were *outside the class*: no decider takes them, and the tool's tower search (`towerProp`, a basis
of all products of the generators, truncated) loses the term needed. `apDecide` proposes
`F = ∑ cₖ m xʲ/(Dₙ Dₖ)` (`m` a monomial in the nodes, `Dₙ`, `Dₖ` from the denominators of the
integrand) and `∑ cⱼ log Dⱼ` over the denominators, the coefficients by linear algebra modulo a
prime at random points of the curve (a prime chosen per input: `K ∣ p − 1` for the indices of the
constant radicals, Tonelli–Shanks for the square roots; untrusted), in stages of growing size, and
hands each proposal to the proved checker `rtDecidePR` (`e − L = F′` in normal forms reduced by
the relations of the radicals): **`apDecide_ok : UOK apDecide`** (*elementary* only; library
code, so also in `--nocert`). `√(x + √2 √(−x²))/x` (`√(−x²)` = `x √(−1)` read through its
polynomial radicand) is elementary. Route `a143Text`, last in the reference chain (gate: a root
among at most eight nodes). *A quartic part with a rational point*: in the split of
`1/(√p + √q)` (a137's `runBiquadU`) the part `√q/(p − q)`, `q` a squarefree quartic, has its
poles over a field of degree 4 where the full decision and the torsion search do not end;
`quartPtD` takes the cubic model from a rational point of `y² = q` (`quartAtRun`, a83) and decides
it by `uDecideSHP` (one pole at a time, a105): **`quartPtD_ok`**; `bqPartP` = `uDecideKA` (fast on elementary parts, where `quartPtD` can take
seconds), then `quartPtD`, then `uDecideORX` (**`bqPartP_ok`**) in `biquadUText` and `nestQText`.
`1/(√(−3x² + 3x) + √(−3x⁴ − 2x³ − 3x² + x))` *not elementary* in 0.1 s (timeout before). Survey
cluster 8: 22 → 35 of 99 (0208, 0232, 0245, 0258, 0271, 0292, 0323, 0514, 0823, 1225; 1153, 1214,
1228); 73 generated inputs: 21 of 35 derivatives with several radicals newly decided (the others
were already decided, or time out in earlier routes: 2), 5 of 8 nested roots with the inner
radicand a constant times a square, 28 of 30 `1/(√p + √q)` with a rational root of `q` (the
*not elementary* answers backed by a numerical check: no integer relation between a loop period
and the residues). All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**Radicands with a square factor without certificates; real towers of three exponentials (a147).**
A radical `ⁿ√(N/D)` whose radicand has a factor to move out (`N Dⁿ⁻¹ = r₀ snⁿ`) is read as
`ⁿ√r₀ · sn/D` by the library (`Mixed/UnifiedRadSq.lean`: the new radical added, the old one
replaced, `sqRun_ok`: any correct decider on the read expression decides the input), so that
`--nocert` and `--ref` decide `√(x²(x² + 2))`, `√((x² + 4)/(x − 1)²)`, `√(1 + 4/x²)`,
`√(x²(x² + 1)) e^{x²}` (before: outside the class in `--nocert`). Real inputs
`exp(exp(eˣ) + exp(−eˣ))`, `eˣ exp(exp(eˣ) − exp(−eˣ))` and their derivatives are decided by
a141's chain `tlChain` with the node `i = √−1` added (`Mixed/UnifiedPadK.lean`: `padKRun_ok`,
the field extended by a root of `X² + 1`, an elementary extension; `tlChainR_ok`), in `--ref` and
`--nocert` too (before: outside the class there). Both readings are tried only when the
reference chain gives no decision. a138's 109 slow refusals were profiled (`notes/speed-gates-notes.md`):
31 are now answered fast; for the other 78 the burning routes are located (curve deciders over
number fields, `exDecide`/`rexDecide` reductions, `AX.dnf`), no gate merged.

**(a144) Several transcendental constants in trigonometric towers.** *Constants the decision
never sees* (`Mixed/TrigShiftFree.lean`): the deciders of several trigonometric arguments correct
in the sense of `TOK` use an argument only through its derivative, so a constant summand of any
kind can be replaced by a rational, `log(k h)` read as `log h`, and a nonzero constant factor split
off, with no hypothesis on the constants (**`Uni.sfDecide_spec`**, via `Uni.tok_spec_args` and
`Uni.hasElementaryIntegral_const_mul_iff`): `sin(x + 1) cos(x + √2)`, `sin(x + 1) sin(x + π/3)`,
`√2 sin(x + √2) cos x`, `sin(log 2x) cos(log x)`, `cos(log 3x) sin(log x)/x`,
`eˣ sin(eˣ + √3) cos eˣ` are elementary, their quotients by `x` (or `log x`) are not (refused or a
parse error before; 20–230 ms). `π` is parsed (as `4 atan 1`). *An offset inside an exponential*
(`Mixed/TrigExpMu.lean`): `sin(e^{x+1}) cos eˣ` is read with `e^{x+1} = μ eˣ`, the constant node `μ`
standing for `e`, and decided with `v = eˣ` as the variable over `ℚ(i)(μ)`
(**`Uni.uDecideE0M_spec`**, **`Uni.emDecide_ok : UOKS η (emDecide η)`**), under the hypothesis that
`μ` is transcendental (Hermite–Lindemann, printed in the certificate line; a hypothesis of the
theorem, not an axiom, proved for `μ = e` from Schanuel's theorem, `Uni.mu_transc_of_algebraic`): `sin(e^{x+1}) cos eˣ` is not elementary, `eˣ sin(e^{x+1}) cos eˣ` is
(0.7–1.4 s). *Two independent constants* (`Mixed/TrigMu2.lean`): a136's deciders over
`ℚ(i)(μ₁)(μ₂)` under the named hypothesis `MuIndep μ₁ μ₂` (algebraic independence,
Lindemann–Weierstrass; for `μⱼ = exp(αⱼ)`, `αⱼ` algebraic and linearly independent over `ℚ`, proved
from Schanuel's theorem: `Uni.muIndep_of_algebraic`): **`Uni.sh2D_ok`**, **`Uni.tm2Decide_ok : UOKS2 η₁ η₂ (tm2Decide η₁ η₂)`**;
proved, but not in the chain (16–27 s a decision in the nested rational function field). Routes
`a144SfText` (first in the direct chain), `a144ExpMuText` (last in the reference chain). 38 new
vectors. All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**The printed antiderivative of a checked ansatz; dependent exponentials beside `asinh(eˣ)`;
genus-2 parts of `1/(√p + √q)` one pole at a time** (a146; `Mixed/UnifiedAntiPrint.lean`).
a143's `apDecide` answered *elementary* without the antiderivative, although its checker
(`rtCheckE`) verifies `e − L = q F′` for the ratio `q ∈ ℚ` of a cross multiplication. With that
ratio made explicit (`propQ`, `axQG`, `rtQG`, for any sound nonzero test and list of nonzero atoms)
the check proves **`rtQG_eq`: `e = (q F)′ + ∑ c D′/D`**, so `apRun` (the same stages, proposals,
order and decisions as `apDecide`) returns the proposal with `q` and **`apRun_anti`** states that
`q F + ∑ c log D` is an antiderivative in every differential field realizing the nodes (any
choice of the roots); route `a143Text` prints it (`elementary; antiderivative:`). Of a143's 33
elementary vectors, 31 now carry a certified antiderivative from this route (the other two pass
only after the normalization of a radical of a rational radicand, `rtDecidePN`; decision only).
*Dependent exponentials*: `asinh(eˣ)`, `asin(eˣ)` are read with `eˣ·eˣ`, beside `√(exp(2x) + 1)` of
the input, and `normDep` refused the two forms of one radical; read with `exp(a)·exp(a) = exp(2a)`
(`PE.sqExp`), `apDepRun = normDepRun apRun` (**`apDepRun_okF`**, function semantics) decides
`(exp(x eˣ asinh eˣ))′` (survey 0402) in 1.2 s. *Genus 2*: in the split of `1/(√p + √q)`, `q`
quintic, the part `√q/(q − p)` has its points over a field of degree 10, beyond the bound 8 of
a104's `uDecideSHP`; `uDecideSHP10` (radicand of degree 3 or 5, the field of the point up to
degree 10, the certificate prime below 50000; **`SHP10_ok`**) after `bqPartP` (**`bqPartQ_ok`**)
decides survey 1141, 1203, 1208 *not elementary* in 0.3–1.6 s (20 s timeouts before) and 22 of
24 generated `1/(√p + √q)` with `q` a squarefree quintic (0.4–2.4 s; all 24 without a relation
between a loop period and the residues, PSLQ). Survey cluster 8: 35 → 39 of 99. A norm
certificate for the nonzero test (`normNZ`, `nzN`, proved, not wired) reduces survey 0378's
`(eˣ + 3)^{1/3} √(log x + 2) + 2 ≠ 0` to `64 − (log x + 2)³ (eˣ + 3)² ≠ 0`, which the derivative
tests do not prove. All theorems: `propext`, `Classical.choice`, `Quot.sound`.

**Arcsine products with two exponentials, quotients by a trigonometric expression; a rationality
test for proportional characters** (a145; `Mixed/AsinMore.lean`, one change in
`Computable/HexpHexpIndep2.lean`). After a140's change of variable `x = (sin u − q)/p` and
`T = exp(i u)`, `eˣ sin x asin x` becomes `u·A + B` with `A` in the field of two exponentials
`exp(S)`, `exp(i S)` (`S = (T − 1/T)/(2i)`) whose characters are proportional over `ℚ(i)` with the
non-rational ratio `i`. The independence certificate `hexpHexpComb` only tested a non-rational
residue of the combined fraction and refused such pairs, so every route refused (`exp(sin x) sin(sin x)`
as well); it now also accepts a ratio `k` that is no rational number (`HasRatRoots.ratRoots` of
`X − k`, all candidates differ from `k`), which is all its consequence `hexpHexpComb_hom` uses.
`ibpX` integrates by parts in `u` (`u^k A + R = (G u^k)′ + (R − k G u^{k−1})`, `G` proposed by
linear algebra on Laurent normal forms, `G′ = A` checked formally) and hands the rest to `tqChain`:
**`Uni.IB.ibpX_ok`**. A quotient by an expression in one exponential (`cos x asin x/(2 + sin x)`,
`tan x asin x`, `asin x/(1 + eˣ)`) is decided with the exponential at the bottom and the logarithm
`θ = log T` on top (shape `primHexp` over `ℚ(i)(T)` with the derivation `d/dT`, `θ′ = 1/T`:
**`Tower.decide3_primHexpX_spec`**, **`Uni.TQP.tqDecideP_ok`**), where a133's order (`θ` in the
middle, `hexpPrim`) took minutes. **`Uni.AT.asMore_ok : UOK asMore`**; route `a145AsinText` after
a140's (gate: an arc node, at most two exponentials; one only with a quotient by an expression with
an exponential; no quotient by a radical of `x` times such an expression, nor by its square beside
a quotient by a radical of `x`; fewer than eight such quotients: the derivatives of `G asin L` stay
with `trxH`/`trxU`). `eˣ sin x asin x`, `cos x asin x/(2 + sin x)`, `tan x asin x + tan x/√(1 − x²)`,
`(tan²x + 1) asin x`: *not elementary* in 0.1–1.5 s (no answer, or over 20 s, before); 45 new
vectors. Not done:
`eˣ cosh(3x + 3) asin(x/3)` (the constant `e³` relates the two exponentials: needs a constant node
in the field), `e^{−√x} asin x` (genus 1 after the substitution), a fourth level
(`x cos(e^{eˣ})`), `sin(log x) asin(x/3)`, `cos(x asin x)` (notes §27).

**Nonzero tests from the algebraic independence of `x`, `log`, `exp`** (a152;
`Mixed/UnifiedIndepNZ.lean`). a143's ansatz proposed the right antiderivative for survey 0378,
0442 and 0464, but the check failed on a denominator it could not prove nonzero:
`64 − (log x + 2)³ (eˣ + 3)² ≠ 0` (0378, after a146's norm certificate), `atan(eˣ/√(1 − e²ˣ)) + 3 ≠ 0`
(0442), `atan(log(eˣ + √(e²ˣ + 1))) + 2 ≠ 0` (0464). **`IND.algIndXLT`**: `x`, `log(x − a)` and
`exp p(x)` are algebraically independent over `ℚ` (from `transcendental_logBase`,
`transcendental_expBase`, and `transcendental_exponential` over `C(x)(log)`, through
`AlgebraicIndependent.option_iff_transcendental`); an element with a nonzero derivative is
transcendental (`IND.algInd1`). **`IND.nz_glue`**: a polynomial in such atoms that is nonzero at a
rational point (computed) is nonzero. The new tests (`IND.nzT2`: one atom with a nonzero
derivative, or `x`/`log(c₀ + c₁x)`/`exp p(x)`, after `nzB`, `nzRootW` and the norm certificate),
a table of the atoms whose derivative is known nonzero (`IND.dTab`, each atom tested with the
earlier ones), and the atoms known nonzero computed once per distinct node (`IND.fListC`; the old
list tested survey 0464's 56 repeated node entries, 10 s) give the check `IND.rtQC`
(**`IND.rtQC_eq`**: `e = (q F)′ + ∑ c D′/D`). `apRunC` (a143's proposals checked by `rtQC`;
**`apRunCD_ok`**, **`apRunC_anti`**: the printed antiderivative) and `apDepRunC`
(**`apDepRunC_okF`**) run in `a143Text` after `apRun`/`apDepRun`, and early in `refTextE`
for inputs of more than eight nodes that have at most eight after `exp(a)·exp(a) = exp(2a)`.
Survey 0378 is now *elementary* with its antiderivative (`--ref` 3.7 s), 0442 *elementary*
(`--ref` 6.6 s, almost all spent before the route), 0464 *elementary* (`--ref` 0.9 s; before: no
answer in 40 s). Survey cluster 8: 40 → 43 of 99. 11 new vectors (E by construction, ≤ 4.4 s in every mode); no status change in the four-mode benchmark (4901 vectors). All theorems: `propext`, `Classical.choice`,
`Quot.sound`.

**Arcsine products with dependent exponentials, logarithms and the arcsine in an argument; printed
antiderivatives after the substitution** (a149; `Mixed/AsinDep.lean`, `Mixed/AsinArgPrim.lean`,
`Mixed/AsinLogHexp.lean`, `Mixed/AsinMore2.lean`). After a140's change of variable
`x = (sin u − q)/p`, `T = exp(i u)`: `cos(x asin x)` has the node `exp(S θ)` with `θ = i u` the
logarithm of `T` and `S = (T − 1/T)/(2i)`, a133's shape `expArgPrim` over `ℚ(i)(T)` instead of
`ℚ(i)(x)` (**`Uni.AVP.apvDecide_ok`**); `sin(log x) asin(x/3)` has `exp(i log(3S))`,
hyperexponential over `ℚ(i)(T)`, decided in a145's shape `primHexp` while the logarithm
`log(3S)` itself lies outside the field of the decision, an elementary extension
(**`Tower.decide3_primHexpX_ext`**, **`Uni.ALH.lhDecide_ok`**); `eˣ cosh(3x + 3) asin(x/3)` has
`exp(3x + 3) = e³ (eˣ)³`, and a146's constant-factor rescaling now solves its scalings with
integer coefficients (`6 m = r`, not only `±m = r`: **`Uni.ADK.affK_ok`**, **`Uni.AT.asDep_ok`**);
quotients by `cos u` are cancelled before a145's integration by parts (**`Uni.ADK.ibpC_ok`**). For
the derivatives of `G asin L` (`eˣ sin x asin x + eˣ cos x asin x + eˣ sin x/√(1 − x²)`) the tool
now prints an antiderivative: the integration by parts in `u` proposes `Σ G uᵏ`, read back in `x`
(`u = asin L`, `T = √(1 − L²) + i L`) and checked in `x` by a146's normal forms
(**`Uni.AA.asAnti_eq`**: the integrand is `(q F)′` in every differential field realizing its
nodes). Before, the three integrands above gave no answer in 30 s; now N in 0.03–0.2 s; the
derivatives, decided before without an antiderivative in up to 1.7 s, now come with one in
4–90 ms. `e^{−√x} asin x` (N by a Liouville argument, notes §28f) is still outside the class:
it needs an exponential over the genus-1 composite of `√x` and `√(1 − x²)`.

**Dependent exponentials, four exponential levels, arctangents over shifted radicals (a151).**
Exponentials of transcendental arguments that are rational multiples of one another
(`exp(exp(eˣ + e⁻ˣ) + exp(−eˣ − e⁻ˣ))`, `exp(x)·exp(exp(2eˣ) − exp(−eˣ))`) are now decided. Each
node `exp(b)` with `b − q·a` normalizing to 0 over the nodes (`q ∈ {±1, ±2, ±3}`) is replaced by
`exp(a)^q`, with the replacement checked, and the result goes to the mixed-tower decider, which
works at any height. Laurent nests with four exponential levels are therefore decided, for
example `exp(C)` with `C = exp(B) + exp(−B)`, `B = exp(A) + exp(−A)`, `A = eˣ + e⁻ˣ` (not
elementary, about 0.6 s). The result is `Mixed/ExpDepNest.lean`, `edDecideU_spec`.
Arctangents over radicals of linear polynomials (`atan(exp(√(x+1)))`,
`atan(exp(√(2x+1)))`, `atan(exp(∛(x+2)))`) are read with `x = (w − β)/α` and then handled by
a135's `npChain` (`Mixed/NestPrimShift.lean`, `npChainS_ok`). The untrusted candidate searches
of `exDecide`, `rexDecide` and `rexDecideN` now refuse normal-form operations and linear systems
above fixed size bounds (`EX.nfBound`, `EX.rowBound`); the checks themselves did not change.
Eight inputs that ran into the 25 s limit in `--ref` now finish in 0.3–7 s, and one of them,
`f1184`, is now decided (not elementary).

**Constant offsets of logarithms, constant bases with rational exponents, `sinh(log x)` beside
sines, imaginary arguments (a154).** `log(3x)/(log x + 1)`, `log(4x²)/(x(log x + 2))`,
`(log(2x) − log x)e^{x²}`, `5^(2 + 3/x)/x⁷` and `2^(3 + 5/(11x + 7))/(11x + 7)⁶` used to be refused
("outside the class"). The logarithms of products are now split (`log(u v) = log u + log v`,
`log(1/u) = −log u`), and every constant logarithm is written over one base
(`log(b^k) = k log b`, so `log 4 = 2 log 2`). The reading keeps the real values wherever the
arguments of the logarithms are nonzero, which is proved (**`Uni.RM.lcRead_rv`**,
**`Uni.RM.cbRw_rv`**), and it is also checked at sample points. A new decider then takes the one
constant `λ = log c` as a constant of the field (**`Uni.lamDecide`**, **`lamDecide_ok : UOK`**,
`Mixed/LamTower.lean`). It handles towers of height one or two over `ℚ(λ)(x)`: one primitive, a
hyperexponential `exp(λ r(x))` with `r` rational (Rubi's `a^(r(x))`), two primitives, or a
primitive or a polynomial exponential beside a hyperexponential. They are decided by
`Tower.decidePrim`, `Tower.decideHexpNF` and `Tower.decide3` over `RFC.RatFuncC ℚ`, with `λ`
embedded by `RFC.evalHom`; this is possible because `Realizes` makes `log c` transcendental.
**`Uni.RM.lamRead_real`** states that the answer on the reading is the truth about its function
(Schanuel's theorem through `realizes_R`). Two more readings run only when the chain gives no
decision, then go back through the chain:

* `exp(k log u) = uᵏ` beside sines and cosines, which the chain applied only without them
  (`Uni.RM.expLog_rv`): `cos(√x) sinh(log x)` and `sin(x) cosh(log x)` are not elementary;
* imaginary arguments, with `√(−b) = i√b` for `b > 0`, `exp(i b) = cos b + i sin b`,
  `sin(i b) = i sinh b`, `cos(i b) = cosh b` and a constant factor `i` dropped:
  `sinh(√(−x))/√x` and `cosh(√(−x))√x` are elementary, `cosh(√(−x))/x` is not. These identities
  are checked in complex arithmetic at sample points `x > 0`; there is no Lean proof of them.

The parser now reads `I` as `√−1`, so `x cos(I x)` is elementary and `sin(I x)/x` is not. Of 37
new vectors, 34 got no answer from `--ref` before. All 37 are now decided in the four modes, each
in under 0.8 s. Still refused:

* two independent constants, as in `log(2x) log(3x)` and Rubi's `(3 log(5x¹⁹) + 2)/(11 log(13x¹⁷) + 7)`;
* `exp(a x + c)` under a radical, as in `√(eˣ + e^{x/2+1})`;
* exponents with logarithms, as in `2^(5 log(11x¹³ + 7) + 3)/x`.

**Trigonometric routes decide the functions themselves; `W ≠ 0` by checked integer relations (a157).**
The trigonometric deciders (`TOK`, `TOKR`, `trigDep`, `trigDepR`, `TL.trigLin`, `TL.trigLinK`, `trigDepK` with no hypothesis, every `TOKN` decider) and the function-semantics routes of `UOKF` now have theorems for the real functions (`Mixed/RealModelTrig.lean`: `Uni.LW.tok_real`, `trigDep_real`, `tokr_real`, `trigDepR_real`, `trigLin_real`, `trigLinK_none_real`, `trigDepK_none_real`, `tokn_none_real`, `Uni.RM.uokf_real`). In the field of germs at a point where the arguments are analytic, `exp(i b)` is the complex exponential, and sin and cos are `(τ − 1/τ)/2i` and `(τ + 1/τ)/2`. `RealizesF` (`exp(m a) = exp(a)^m`, roots as powers of one branch) and `TrigRel` (`∏ (Cⱼ + i Sⱼ)^{mⱼ} = 1` whenever `∑ mⱼ bⱼ = 0`) are proved there, not assumed.
The constant `W` of 16 of the 18 lines that were still certified "under the hypothesis W ≠ 0" (`cos(eˣ) + cos(eˣ+1)`, `exp(2x) cos(x²) + exp(x)² cos(x²+1) + …`, `2 sin(x+eˣ) sin(eˣ) + 2 cos(x+2eˣ) + cos(x+2eˣ+1)`, …) is now proved nonzero. The check is `Uni.LW.lwChkG`, with a table proposed by `gdProp` and checked by `gdOK`. The table writes every node `exp(a)` or `exp(i u)` of `W` as `e^h ∏ uₖ^{vₖ}` over pivots, and each relation `a − (h + ∑ vₖ aₖ)` is verified by the zero Laurent normal form `TL.zt`. Then Lindemann–Weierstrass applies (`lwG_ne`, `tokn_realG`, `trigLinK_realG`).
For two arguments with constant offsets such as `exp(sin(x+1)) cos(x+√2)`, the `MuIndep` line of TrigMu2 is now proved. The tool checks that `m₁ m₂` is not a square with the integer square root (`Uni.not_isSquare_of_sqrt`). `Uni.muLinIndep` and `Uni.RM.uoks2_real_sqrt` then give the decision for the functions.
222 new vectors come from the Rubi integration test suite (MIT licence, copyright 2018 Rule-based Integration). They are a stratified sample over the four Rubi chapters, chosen for shapes rare in `tests/integrals.txt`. Each is correct in all four modes within 4 s, with Rubi's antiderivative as the reference.

**Products of square roots on their real branch, `exp(−b)` as `1/exp(b)`, radicals equal up to a
constant (a155).** sympy writes `acosh(u)′` as `u′/(√(u − 1) √(u + 1))`, while the parser reads
`acosh u` as `log(u + √(u² − 1))`. Under `Realizes` the product is only *a* square root of
`u² − 1`, possibly the opposite of the node, and the answer depends on that sign
(`eˣ acosh(2x + 3) ± 2eˣ/(√(2x + 2) √(2x + 4))` is E for one sign and N for the other). The
hypothesis `ProdBranch` (`Mixed/ProdBranch.lean`, a named `Prop`) states
`√a · √b = σ r √c` with `a b = r² c` as rational functions of one subterm. The sign `σ` of `r`
where `c > 0` comes from the sign certificate of `RealBranch`. `prodBranch_real` proves the
hypothesis for the real principal roots wherever `a, b, c ≥ 0`. `pbRun_spec` then gives, for
every correct decider `D` (`UOK`), the decision for the input: the products are replaced by the
term, the two roots are put back as `0 · √a + 0 · √b` (`repl_core`), and the field is extended
by the two roots (`zsum_spec`). The plan comes from `pbFind` and is checked by `PBPlan.ok`,
which also requires a point of the real domain where `a, b, c > 0`. `--ref` and `--nocert`
run this reading after the reference chain finds no decision (`a155Late`). The default mode also
uses it where the reading of the radicals by `simpRad` fails its numeric guard (`a155ProdPE`).
`2 √a √b` is first made adjacent (`PE.a155Assoc`). A size gate (`a155ProdSmall`) keeps the reading to radicands whose degrees add up to at most 3. Two smaller readings run in the same late
position:
* `exp(−b)` read as `1/exp(b)` when `exp b` is a node and `b` is not a polynomial
  (`expInvRun_spec` under `ExpInv`, which `expInv_real` proves for the real exponential). This
  makes `tanh(atan x)` a hyperexponential over `ℚ(x)` with one node, decided by `hexpDecide`
  (N).
* radicals whose radicands are equal up to a constant `cⁿ` read as one, also beside sines and
  cosines. For example, `√(x²/9 + 1)` is read as the `√((x/3)² + 1)` of `asinh(x/3)`
  (`RealBranch` with the constant `r = c`).

The parser now reads `1/z` in `asech z` and `acsch z` as `exp(−a)` when `z = exp a`, so that
`acsch(eˣ) = asinh(e⁻ˣ)` has one exponential node. Of 68 inputs from a152's lists (fresh and progress) that involve these functions, 19 are newly
decided in `--ref`: 3 were decided on main, and 22 are decided now (12 E, 10 N). These are the
fresh `f017`, `f032`, `f248`, `f254`, `f255`, `f352`, `f372`, `f515`, `f520`, `f531` and the
progress `A0454`, `A0487`, `A0507`, `A1198`, `Aa034`, `Ap12`, `Ff0432`, `Ff0474`, `Ff1150`.
25 new vectors are added.

**Faster refusals of high-degree logarithms; divisor lists from prime factors (a156).** Rubi
integrands such as `(19x + 17)³ (3 log(c (13x + 11)⁶⁶⁷) + 2)` used to run into the time limit,
because the routes expand the logarithm's argument to degree 667. A size gate now refuses them
at once ("outside the class", with the reason): a logarithm of a polynomial of degree over 250
once expanded, or a constant of over 120 bits. In `--ref` the gate applies to degree over 400,
to more than one such logarithm, or to the large constants. Below 400, `uDecideS` still decides
`(3 log(5x¹⁹) + 2)² log(7 (13x¹⁷ + 11)²³)/x` (N) and `(11x + 7)¹³ log(2 (5x¹⁷ + 3)¹⁹)` (E). In
the default mode only the checked tower antiderivative runs, and it still answers
`3 log(c (13x + 11)³²³) + 2`. On the 123 slow Rubi integrands, the refusals at the limit fell
from 105 to 71 (`--ref`) and from 119 to 83 (default); 29 inputs now take about 0.05 s instead
of 25 s. The divisor lists behind the rational-root and Kronecker searches (`CPoly.divsN`,
`CPoly.Kron.divsZ`) used to test every number up to the coefficient. They are now built from
the smallest prime factors (`Computable/DivsFast.lean`, `divsS_eq`, switched in by `@[csimp]`).
As a result, `(3x + 2)(9x² + 12x + 4)^(5/2)/(7x + 5)¹³`, `1/((3 − 2x)^(21/2)(2x² + x + 1)¹⁰)`
and three more Rubi integrands are now decided (elementary) in 0.2–5 s, where they used to time
out.

**Two constant logarithms, `exp(a x + c)` under radicals, roots of constants beside radicals
(a158).** `log(2x) log(3x)`, `log(2x)/log(3x)`, `1/(x log(2x) log(3x))` and Rubi's
`(3 log(5x¹⁹) + 2)/(11 log(13x¹⁷) + 7)` and `(3 log(5x¹⁷) + 2)¹⁹ (11 log(13x²³) + 7)` were
refused before ("outside the class" in `--ref`, "no answer" in the default mode).

* **Logarithms over one of them.** Logarithms of `c Bᵏ` for one polynomial `B` are now written
  over the first one: `log(c Bᵏ) = (k/k₁) log(c₁ B^k₁) + (1/k₁) log(c^k₁/c₁ᵏ)`, so
  `log(3x) = log(2x) + log(3/2)`. The identity is proved for the real logarithm
  (**`Uni.RM.logMono_rv`**, `Mixed/ConstReadRw.lean`) and the reading is checked at sample
  points. This leaves one constant logarithm, and a154's `lamDecide` decides with no hypothesis.
* **Two constants proper.** When two constants remain (`log(2x)/(log x + log 3)`,
  `log(2x) log(3x) log(5x)`), a new decider works over `ℚ(log c₂)(log c₁)(x)`:
  **`Uni.lam2Decide`**, `Mixed/LamTower2.lean`, with the tower shapes of `lamDecide` over
  `RFC.RatFuncC (RFC.RatFuncC ℚ)`. Its theorem **`lam2Decide_ok : UOKL2 lam2Decide`** uses no
  axiom and takes the named hypothesis `Lam2Hyp`: `log c₁` and `log c₂` are algebraically
  independent for multiplicatively independent `c₁`, `c₂` (`baseOK`). For the real logarithms
  that hypothesis is proved from Schanuel's theorem (**`Uni.RM.lam2Hyp_real`**,
  `uokl2_real`, `lam2Read_real`, through `Uni.lam2_transc_real`).
* **`exp(a x + c)`.** `√(eˣ + e^{x/2+1})` is read, at `x = y + 2`, as `e √(e^y + e^{y/2})`, and
  `√(eˣ + e^{2−x})` at `x = y + 1` as `√e √(e^y + e^{−y})`. The translation `σ` makes every sum
  carry one constant factor `e^D`, and the rest goes back through the chain. The identities are
  proved (`Uni.RM.shiftX_rv`, `expAdd_rv`, `rootExp_rv`) and the reading is checked at sample
  points. No constant node or hypothesis is needed.
* **Roots of constants.** `root(n, k a) = root(n, k) root(n, a)` (`Uni.RM.rootMul_rv`) reads
  `(35x² + 21x + 14)^{3/2}` beside `√(5x² + 3x + 2)` as `7√7 (5x² + 3x + 2)^{3/2}`, with `√7` an
  algebraic constant of the chain (Rubi alg 396 and 489).

The readings run only when the reference chain gives no decision (`a147Late`, `a155Late`), so no
earlier answer changes. 32 new vectors were added. On main, `--ref` decided none of them and
the default mode 5. All 32 are now decided in the four modes, each in under 3 s.
Still refused: `√(eˣ + e^{x/2+1} + 1)`, whose constants cannot be factored out (it would need the
Kummer routes over `ℚ(e^c)(x)`), and three or more independent constant logarithms.

**`asinh L` as the variable, integration by parts against an arcsine (a160).** For a linear
`L = q + p x`, the parser's `asinh L = log(L + √(1 + L²))` becomes the variable `t`:
`x = (sinh t − q)/p`, `√(1 + L²) = cosh t`, `exp t = L + √(1 + L²)`, `dx = (cosh t/p) dt`
(`Mixed/SinhSub.lean`). It is the same field with the derivation `(√(1 + L²)/p) d/dx`, so a
correct decider of unified expressions decides the input after the substitution
(`SH.shD_ok : UOK D → UOK (shD D)`, `SH.shDecide_spec`). The sines and cosines of `asinh L`,
read through `exp(i asinh L)`, become exponentials `exp(i t)`, so `tan(asinh x)` becomes
`tan(t) cosh(t)` over `ℚ(i)(t)`, decided by `tqChainQ` (not elementary). An elementary answer
is printed with its antiderivative in `t`, transported back by `t = asinh L`, when the
antiderivative search finds one. `Mixed/IbpAtan.lean` integrates by parts against an
arctangent (the parser's arcsine): `e = r θ + s`, `R′ = r` checked, and
`e₂ = s − R a′/(1 + a²)` is decided in the field without `θ` (`ibpATry_spec`). This also works
after `x = w^k` (`ibpADecide_spec`). So `e^{−√x} asin x` becomes `2w e^{−w} asin(w²)` and then the
exponential over the curve `y² = 1 − w⁴`, `4w(w + 1)e^{−w}/√(1 − w⁴)` (not elementary).
Both run in `--ref` and `--nocert` after the chain and a155's readings, only when nothing was
decided (`a160Late`). The reading of a155 that treats radicals equal up to a constant as one is
now gated (`a160RadGate`). Beside sines and cosines it needs one radical, and it needs no
radical of a logarithm. Without the gate it sent two inputs into routes that took 10 s and more
than 60 s. 9 new vectors.

<!-- a161: insert in "## Command-line tool", after the paragraph that introduces `--ref` (the one ending
"(`uDecideS_spec`, `uDecideS_total`; see *One statement* below).") -->

Under `--ref` the certificate search of `uDecideS` runs within a **search budget** counted in the
certificates, not on a clock (a161, `CLI/Parse.lean`: `A161Bud`, `uSearchB`, `a161Decide`): a front
end over a number field of degree above 10 is not run, and the order search of a torsion front end
stops after 60 steps (80 in the certificates of several radicals, `biquad`/`multi`). An answer
found under the budget is the value of `Uni.uSearchAns` on the budgeted search
(`Mixed/UnifiedBudget.lean`, `uSearchAns_spec`: correct for every search); when the budgeted
search finds nothing and cut a certificate, `--ref` says `no answer: search budget exhausted at
step N` (N = the cap of the first cut front end, 0 for the degree gate) and names that front end,
instead of running the fallback `uDecide`. On the 5274 benchmark vectors the budget changes no
answer (the answers that need the search need at most 44 steps on one radical and 62 for several,
and fields of degree at most 8). `RTB_BCAP`, `RTB_MCAP`, `RTB_DCAP` change the caps;
`RTB_NOBUDGET=1` gives the full search (the earlier `--ref`). The default, `--total` and
`--nocert` modes have no budget.

**`W ≠ 0` after `normDep`, a checked good point for the real-model theorems, TrigMu2 ten to sixty times faster (a159).**
The last two `trigDepK` lines that were certified "under the hypothesis W ≠ 0"
(`x cos(e²ˣ+eˣ) cos x + x cos(e²ˣ+eˣ+1) cos x` and `x e²ˣ cos(eˣ) + cos(eˣ+1)`) are now certified
decisions for the functions. `Mixed/LWCheckDep.lean` proves that the nodes of the `normDep` normal
form, realized by the plan (`DepPlan.rho`: Bézout words in the members `exp(kᵢ pb)` of each
family), are the germs of their functions (`Uni.LW.rho_germ`, `fv_sub`), so a157's checked table
`lwChkG` applies to the normal form (`lwG_ne_dep`); `trigDepK_realG` discharges the hypothesis of
`trigDepK_spec`, and `trigLinK_realG'` covers `TL.trigLinK` with `depOK = true` (plans without
root families). `Mixed/GoodPoint.lean` adds `Uni.RM.gk`, a checker of `Good z₀ ov e` at a
rational point with outward-rounded interval enclosures (`exp` by its Taylor polynomial with
`Real.exp_bound`, checked bisection for the roots), proved sound (`gk_good`, `goodPt_spec`); the
trigonometric, `runRealK` and `daDecideH` real-model lines now print the point found
("good point z0 = 2" for `cos(x²)/(x−1) + cos(x²+1)/(x−1)`). `Mixed/RatFuncCFast.lean` gives
`RatFuncC` a field structure whose normalization handles monomial denominators without an egcd,
proved equal to the original and installed by `@[csimp]`: `exp(sin(x+1)) cos(x+√2)` takes 1.6 s
instead of 19 s in `--ref`, `exp(sin(x+√2)) cos(x+1)` 0.3 s instead of 18 s,
`sin(x+1) cos(x+√2)/(2+cos x)` 0.4 s instead of 25 s, and the default mode, which gave up on them
after 16 s, decides them. 9 new vectors.

**`L = tan u`, compositions with inverse functions, a cancelled by-parts candidate (a163).** For
a linear `L = q + p x`, `atan L` beside `√(1 + L²)` becomes the variable `u`
(`Mixed/TanSub.lean`): `x = (tan u − q)/p`, `√(1 + L²) = 1/cos u`, `dx = du/(p cos² u)`. With
`C = √(1 + L²)` and `D = (C²/p) d/dx`, the elements `S = L/C`, `K = 1/C` of the same field satisfy
`D S = K`, `D K = −S`, `S² + K² = 1`, and `D atan L = 1`, so the field is generated by `u`, `S`,
`K` and the other nodes, and the input times `dx/du` is an expression in `u`, `sin u`, `cos u`
that `tDecideRt` (variable `w = root(u, k)`) or `tDecide` decides. No `i` and no hypothesis on
`exp(2i atan x)` is needed (`TN.tnD_ok`, `TN.tnDecide_spec`, axiom-free). A radicand `c(1 + L²)`
is split first (`rootMul_rv`) and the constant factors are dropped. This decides r500, r502, r506,
r508 and r509 of survey161 (not elementary, 0.7–1.7 s), and r701 through a160's `L = sinh t` after
the split. `Mixed/InvCompRead.lean` proves identities of the real functions:
`atanh(tanh u) = u`, `asinh(sinh u) = u`, `acoth(coth u) = u`,
`cos(k atan L) = C_k(L)/√(1 + L²)^k`, `sin(k atan L) = S_k(L)/√(1 + L²)^k` and
`tan(atan(L)/2) = (√(1 + L²) − 1)/L`. `a163Pre` reads the input with them before every mode, so
`atanh(tanh(3x + 2))` is `3x + 2` and r702–r709 become Chebyshev binomials, decided in 10–50 ms (more
than 30 s before). `cos(atan x)` and `tan(atan(x)/2)` become radicals, and
`exp(atan x) cos(atan x)` becomes `e^{atan x}/√(1 + x²)` (not elementary). `Mixed/IbpAtan2.lean` is
a160's integration by parts against an arctangent with the candidate's factors `f`, `1/f` cancelled.
So `e^{−√x} asin(x)/√x` is now decided (not elementary). 20 new vectors.

**Two square roots as one, and roots of linear polynomials under sines (a165).** When
`root(2, a b)` is not a node of the input, the products `√a · √b` are read as that one square root
with no hypothesis at all (`Mixed/ProdFresh.lean`, `Uni.pfRun_spec`): its value is chosen to be
the product, a square root of `a b`, and the field of the input is an algebraic extension of the
field of the reading (`realizes_congr`, `gen_congr`: the semantics depends only on the values of
the nodes). `--ref` (and through it the other modes) now decides `log(x) √(x² + 1) √(x² + 2)`,
`eˣ √(x + 1) √(x + 2)`, `x e⁻ˣ √(x + 3) √(x + 5)` (gate: polynomial radicands of total degree
≤ 4, ≤ 2 beside an exponential). `Mixed/UnifiedTrigRtLN.lean` (`Uni.tDecideRtLN_spec`) is
`tDecideRtN` for the radicand `α x + β`: the variable `w = root(α x + β, k)`, `x = (wᵏ − β)/α`, the
other nodes carried along, the derivation `(k/α) w^{k−1} d/dx` — `cos(√(2x + 3)) log x`,
`sin(√(3x + 2)) eˣ`, `tan(√(x + 1)) log x`. The single constant `μ = exp(i h)` (or `exp h`) of the
a136/a142/a144 readings is now proved transcendental by Hermite–Lindemann for the offsets the tool
reads (`Mixed/MuTransc.lean`: `RM.uoks_real_rat`, `RM.uoks_real_expRat`, `RM.uoks_real_sqrt`), so
`exp(sin(x + 1)) cos(x + 2)`, `exp(sin(x + √2)) cos x`, `sin(e^{x+1}) cos eˣ` print a "certified
decision" line instead of one "under the hypothesis that mu is transcendental"; these lines and the
TrigMu2, `lamRead_real` and `lam2Read_real` lines now print a checked good point
(`RM.goodPt_spec`), whose checker also accepts the inverse of an expression that cannot vanish
(`RM.nzE`: exponentials, nonzero constants, their products and roots) and encloses logarithms
through 64-th roots (`RM.logLo_le`, `RM.le_logHi`: `1/log(log x)` finds the point 2).

**Two radicals of one order through their product; roots of one linear polynomial; quotients
split into parts (a164).** `(x+1)^(-1/3) (x²−x+1)^(-1/3)` is `(x³+1)^(-1/3)`: two radicals of the
same order `n` are read as one radical of the product of their radicands
(`Mixed/UnifiedProdD.lean`: `prodD` is a161's `uDecideProd` for any correct decider, `prodD_ok`),
and that product is decided by Chebyshev's criterion when it is a binomial, by `uDecideX` when it
is a one-node root of a two-term polynomial (`chebX_ok`, `prodCheb_ok`): r101 answers in 40 ms
in `--ref` (11 s before), `x²/((x−1)^(1/4)(x³+x²+x+1)^(1/4))` is not elementary in 0.3 s. Two
roots of one polynomial of degree one with coprime orders (`√x` and `∛x`) are powers of one
root `t` (`r2D_ok`, a161's `uDecideR2` for any decider), `x` is rational in `t`, and every
element of `ℚ(t)` has an elementary integral (`Mixed/UnifiedLinRoot.lean`: `linRoot_elem`,
`linRootD_ok`, `linR2_ok`): `1/(√x − x^(−1/3))` is elementary in 1 ms (it timed out in all
modes). A quotient whose numerator is a sum is also tried as the sum of its terms over the
denominator, common factors cancelled, when the parts have no node in common (`a164SplitText`,
an unverified reading checked at sample points and stated on the answer line, then a127's
`termwiseRef`): A0517 of the Rubi set, `asinh(x/2)/(3x+1) − 2 log(√(x log(−x−2)+1) + 3)` after
differentiation, is elementary in 3–4 s in every mode (it timed out by default). After an
"unsupported: trigonometric" answer with two radicals beside a sine the pseudo-antiderivative
search is skipped (`a164NoAnti`): 3.4 s → 0.08 s.

**Affine changes of the variable; branch readings; constant offsets over exponentials (a162).**
`Mixed/AffineVar.lean` proves that an affine change of the variable keeps elementary
integrability in the function semantics: `g ↦ g ∘ (y ↦ k y + σ)` is a ring isomorphism of the
fields of meromorphic germs that maps the differential field of the functions of `e` onto that
of `e` with `x` replaced by `k x + σ`, with `(g ∘ A)′ = k (g′ ∘ A)`, so `∫ f(x) dx` is elementary
at `k z₁ + σ` iff `∫ f(k y + σ) dy` is at `z₁` (`Uni.RM.hei_substX`, `hei_shiftX`, `hei_scaleX`,
`hei_affR`: standard axioms only; with a decider, `uok_shiftX_real` and `uok_affR_real`, which go
through `uok_real` and so also use `RTB.Schanuel.schanuel`). a158's reading of `exp(a x + c)` by a
translation now cites `hei_shiftX`. `Mixed/BranchRead.lean` proves the branch identities of the
real functions behind three new readings of the reference function: radicands that are perfect
powers (`root(n, aⁿ) = a` where `a ≥ 0`, `= |a|` for even `n`; both signs decided for even `n`):
Rubi's `1/(3·5^{3/7}(x⁷)^{3/7} + 2)`, `√5/(25 x^{3/2} √(9x⁴ + 12x² + 4))` (more than 150 s
before, now 2 ms), `√2 √(x⁻⁴)/√(x³ + 1)`; `exp(asinh L) = L + √(1 + L²)` before a160's
`L = sinh t` (`exp(asinh x) tan(asinh x)`, N); and `exp(k x + c) = e^c exp(x/m)^{k m}` with the
`e^c` constant nodes of any value, decided by a113's genus-0 route `akcDecideA` without any
hypothesis on `e^c` (`√(eˣ + e^{x/2+1} + 1)`, E).

**Sample-point readings turned into theorems; denominators out of radicals (a168).**
Three readings that the tool checked only at sample points now cite theorems.
`Mixed/ShiftRead.lean` proves a158's reading of `exp(a x + c)` after a translation: on `UE`,
`readS σ e` (the CLI's `PE.a158ShiftRead`) and its constant `degS σ e = D` satisfy
`f(y + σ) = e^D g(y)` at every complex point (`fv_shiftRead`; `(e^d w)^{1/n} = e^{d/n} w^{1/n}` on
the principal branch for any `w`). Every node of the translated input is a constant times a
node of the reading as a germ, so the two differential fields of the functions are the same, and
`hei_a158` gives "`∫ f` is elementary at `z₀` iff `∫ g` is at `z₀ − σ`", with no `Good` condition.
The CLI now checks `g = readS σ e` on the expressions instead of comparing values.
`Mixed/SplitRead.lean` proves a164's split reading: `split_val` gives
`val p = Σ val tᵢ` in every field wherever no denominator of `p` vanishes, which is wherever
the input is defined. The cancelled factors are denominators of the input, so no extra
hypothesis is needed. Inputs without sines and cosines are checked against `splitU`; inputs
with them keep the old sample check. `Mixed/RootRead.lean` gives the real odd root its own
semantics, `oddRt`/`rvO`. Under it, `root(n, aⁿ) = a` holds at every real point
(`rootPowOdd_rvO`, `rvO_replR`), and `rvO` agrees with `rv` where the radicands are positive
(`rvO_eq_rv`). a162's odd-power reading drops its sample check. The same file also proves
`root(n, P/K^{n m}) = root(n, P)/|K|^m` for even `n` (`rootDen_rv`). The new reading
`a168DenText` uses that identity to take monomial denominators of one atom `K` out of radicals,
reading both signs of `K` for odd `m`. With it the parser's
`asech u = log(1/u + √(1/u² − 1))` and `acsch u = log(1/u + √(1/u² + 1))` reach the existing
routes. survey161's f025, f044, f063 and f082 (asech, acsch beside radicals) and three more are
now decided in all four modes, in 0.1–4 s. All new theorems use only `propext`,
`Classical.choice` and `Quot.sound`, except `uok_a158_real`, which goes through `uok_real` and
also uses `RTB.Schanuel.schanuel`.

**Three constant logarithms; `tanh` of a sine; an exponential factor of a radicand (a169).**
`Mixed/LamTowerN.lean` is a158's two-constant tower for three: `lamLFor_spec` is `lam2For` over any
constant field `R` (a list of constant nodes and their values), and `lam3Decide` decides an
expression whose constant logarithms are `log c₁, log c₂, log c₃` (multiplicatively independent
positive rationals, `baseOK`) over `ℚ(λ₃)(λ₂)(λ₁)` (`QL3`, nested `RatFuncC`), correct under
`Lam3Hyp` (each `log cᵢ` transcendental over the field of the ones after it: `lam3Decide_ok`, no
axiom). In the real model `Lam3Hyp` holds (`RM.lam3Hyp_real`: `log c₁, log c₂, log c₃` algebraically
independent, `lam3_transc_real`, from Schanuel as a158's `lam2_transc_real`), so `--ref` (and the other
modes through it) prints a certified decision for `log(2x) log(3x) log(5x) log(7x)/x` (E),
`log(2x) log(3x) log(5x) log(7x)/(x + 1)` (N), `(log x + log 2)(log x + log 3)(log x + log 5) eˣ` (N),
in 0.5–1.7 s (gate: denominators squarefree polynomials of degree ≤ 4; a logarithm in a denominator
takes more than 30 s in the Hermite reduction over `QL3`). The parser writes `tanh u` with `exp(u)` and
`exp(−u)`; read with `exp(−u) = 1/exp(u)` (`Mixed/ExpNegRead.lean`, `RM.expNeg_rv`) beside sines, the
sine deciders take Rubi's f018 `−(1 − tanh(sin √(−2x − 3))²) cos(√(−2x − 3))/√(−2x − 3)` (E, 0.9 s),
`cos x tanh(sin x)³` (E), `cos x tanh(sin x)²/sin x` (N). A radicand that is a sum of exponentials
`cᵢ exp(kᵢ x + dᵢ)` loses its exponential factor of least `k` (`root(n, e^b a) = e^{b/n} root(n, a)`,
`RM.expAddG_rv`, `rootExpG_rv`), after which a158's translation and `uDecideSQ` decide
`x √(eˣ + e^{x/2+1})` (N, from a162's list), `x √(e^{2x} + eˣ)` (N), `x √(e^{3x+2} + e^{2x+1})` (E).
Euler's substitution is skipped when another radicand holds an exponential or a logarithm: a164's s3
(`(x asinh x + log(√(eˣ + x) + 2))′`) took more than 200 s there, and the ansatz `apRun` now finds its
antiderivative in 0.1 s. The two readings are checked at sample points, their identities proved;
the field step (the reading's field is the input's, or a root of one of its exponentials adjoined) is
stated on the answer line as assumed.

**Products of radicals as one fresh radical, readings decided by the chain, checked radical
antiderivatives (a167).** A product of radicals of polynomials `∏ root(nᵢ, aᵢ)^{kᵢ}` (orders and
radicands arbitrary) is read with no hypothesis as one fresh radical of order `N = lcm nᵢ` and
radicand `∏ aᵢ^{kᵢ N/nᵢ mod N}` times a rational function (`Mixed/MonoFresh.lean`,
`Uni.MF.mfRun_spec`: the new node's value is chosen to be the product, as in a165's
`ProdFresh`): `√(2 − 3x) √(2x − 5) √(4x + 1)/(5x + 7)^{3/2}` (r124, was a 25 s timeout) is
decided N in 40 ms, and `(11 − 55x)^{3/2} (3 asin 5x + 2)²/(35x + 7)^{3/2}` (r501) N in 4 s.
`Mixed/EulerG.lean` (`Uni.eulerG_ok`) is Euler's substitution `w = x + √(x² + c)` with any
correct decider after it, so `--ref` now decides `√(x + √(x² + 1)) eˣ` (N, 0.14 s; it was decided
only in default mode) with the chain, and a160's `L = sinh t` reading (`Uni.SH.shD_ok`) is now
also followed by the whole chain: `√(x² + 1) asinh(x − 3)` (f007) and `√(x² + 4) asinh x` are N.
A sum of square roots beside a shared sine whose groups of terms have no root in common is
decided part by part (`a167TrigSplitText`, `termwise_el`; elementary only): `(asin(x/2) +
asin x)′ sin(3x + 2) + …` (trig1/trig2). Sums of radical monomials of polynomials of several
orders get an untrusted antiderivative proposal — the terms gathered by the class of their
radical monomial `y` (`yᴺ = A`), `z′ + (A′/(N A)) z = r` solved for a rational `z` by linear
algebra — checked by `rtDecidePR`, when nothing else answered: g044 (a fifth and a square root)
is elementary with its antiderivative printed. One input of a167's (`g044`, a 2/5-power radicand beside a square root) is elementary only through the checked radical-sum proposal (`a167KumText`, verified by `rtDecidePR`), so `--nocert` answers "outside the class"; it is kept in `tests/proposal-only.txt` (12 inputs with a173's `((x³+2)^{1/3} + x)/√(x²+3)` differentiated, baseline `tests/baseline-proposal-only.txt`), not in `tests/integrals.txt`.

**Faster pieces of the torsion test over number fields; `eˣ √p √q` with a quartic product
(a166).** Over fields of degree 6–8 the principality test spent its time in three places, and
each now has a faster path that is proved to give the same value. The squarefree test of norm
polynomials (`rootsInZ`) first tries two primes near 10⁶ (`Computable/SqfFast.lean`, `sqfQ_eq`;
Gauss's lemma lifts coprimality modulo `p` to `ℚ`). The branch jets and the powers `Vⁱ` come from
Miller's recurrence for `g^{i/n}`, each checked by the linear equation `n g U′ = i g′ U` (one
pass, `pow_jet`, `branchCNF_eq`, `colsNH_eq`, switched in by `@[csimp]`). In the torsion search,
a dependency found modulo a prime is followed by a relation proposed by multimodular
elimination over `𝔽_q[θ]/(M)` and checked over the field (`Algebraic/SupKerNF.lean`,
`SupTorsRed.lean`, `SupTorsRedO.lean`, `torsOracleK_eq`, `torsSearchK_eq`). The exact search
runs only when neither the modular test nor the proposal answers. The curve
`1/(x y)`, `y³ = −x³ + 2x² − 2x + 2` (f021), is now decided not elementary in 11.8 s (it timed
out at 25–40 s). a165's reading of `√p √q` as one root beside an exponential now allows degrees
adding up to 4, where it allowed 2: `eˣ √(x² + 1) √(x² + 2)` and `e²ˣ √(x² + 3) √(x² − x + 1)` are
not elementary in 2 s in every mode (before: "outside the class" in `--ref`, 16 s or the time
limit by default). Most of the 44 inputs that timed out in `--ref` still do, now on other
costs: the exact elimination that builds the logarithm's function (`witW`), factoring the
norms (`ZF.factorSqfree`, `rootsFromNZ`), and systems of 380 columns.

**Multimodular logarithmic witnesses; Möbius and linear-radical changes of variable; exact
quotients over two logarithms (a170).** Once `torsSearchK` or `torsOracleK` found a principal
order `N` over a number field `NF M` of degree 6–8, `logJ` still called `witW` → `supPrincipalC`,
running exact Gaussian elimination over `NF M` on 108–380 columns to build the `BPoly` function
`W`, while `superFrontPts` and `superFrontMobF` evaluated the torsion oracle three times per
residue component and `ptsShowCore` re-evaluated `logJ` twelve times when displaying an
antiderivative. `Mixed/SupWitFast.lean` reconstructs `W` directly from a relation proposed by
`Sup.KerNF.kerNF M` and checked by `relOK` (`relOK_sound_W`, `witWK_spec`, `witWK_isSome`, falling
back to `witW`), evaluates `tors` and `witWK` once per nonzero component in an adapted
`ℚ`-coordinate basis (`superLogDecideK_spec`, `superFrontPtsK_spec`, `superFrontMobFK_spec`), and
wires `Sup.KerNF.kerNF M` and `redTbl` into `TorsFast.supPtsFrontHF` (`torsOracleFK_eq`,
`supPtsFrontHF_eq`) and the `SupMobFront*` front ends: ten cubic-radical integrals over sextic
fields (`1/((1 − x³)^{1/3}(x + 1))`, `x/((1 − x³)^{1/3}(x + 1))`, `(1 − x³)^{1/3}/(x + 1)`,
`(2 − 3x)/((x(1 − 2x)(1 − x))^{1/3}(1 − 3x))`, `(x + 1)/((1 − x³)^{1/3}(x² − x + 1))`,
`(7x + 5)/((3x + 2)(27x³ − 8)^{1/3})`, `(1 − x³)^{1/3}/(x² − x + 1)`, `1/((x³ − 1)(x³ + 2)^{1/3})`)
that timed out at 25–40 s are now decided elementary in 1.4–9.9 s in all four modes. For two
radicals of linear or polynomial radicands (`Mixed/LinRadMob.lean`, `linRadMobDecide_ok`),
`uDecideMobLin` follows `uDecideMobG` (`w = root((αx + β)/(γx + δ), k)`) with polynomial
normalization of rational radicands (`radPolyNorm_ok`), rational monomial Chebyshev extraction
(`uDecideCGRat_ok`), residue-at-infinity superelliptic checks (`uDecideSGR`), and `uDecide`, while
`MFLin.mfLinRun` (`mfLinRun_spec`) reduces signed or coprime-power linear radicals to one fresh
radical before `uDecideMobLin`: `(3x + 2)^{3/2}/(7x + 5)^{7/6}`, `1/((3x + 2)^{5/2}(7x + 5)^{7/6})`,
`(7x + 5)^{11/6}/(3x + 2)^{7/6}`, `(3 − x)^{1/4} √(−2x³ + x² − 3x − 2)` and
`(2x + 3)^{1/5} √(3x² − 3x − 3)` are all decided not elementary in 40–50 ms in all four modes.
Finally, `Mixed/UnifiedExactNZ.lean` (`exDecideN_spec`, `exAntiFindN_deriv`) splits inverses of
products (`val_sInv`), certifies polynomial denominators in two logarithms or exponentials nonzero
through bounded elimination (`nzRec_of_nzRecB`, `nf3_of_nf3B`), and proposes quotient
antiderivatives by rational point evaluation: `g025` (an exponential quotient over
`(log(−2x − 2) log(x − 3) + 3)²`, previously > 400 s in `GPoly.hermiteLoop`) is decided elementary
with its certified antiderivative in 0.15 s in all four modes.

**Trigonometric-radical parity substitutions, `L = tan u` beside `n`-th roots of `c (1 + L²)`, and `acos L` / `asin L` beside linear square roots** (a171; `Mixed/TrigSinSub.lean`, `Mixed/TanSubRad.lean`, `Mixed/AcosRadSub.lean`, standard axioms).
* **`s = sin(a x + b)` / `c = cos(a x + b)` / `t = tan(a x + b)` and parity splitting** (`Mixed/TrigSinSub.lean`, `Uni.trigSinCosTan_spec`): in any differential field with `S′ = a C`, `C′ = −a S`, `S² + C² = 1` (`a ∈ ℚ \ {0}`), a two-state parity reading in `C` (resp. `S`) reads any `x`-free trigonometric expression odd in `C` (resp. `S`) directly in `u = S` (resp. `u = C`) under the rescaled derivation `(±1/(a C)) d/dx` (`Uni.sinCosSubG_spec`), while a two-state `C`-parity reading reads even-parity trigonometric expressions in `t = S/C` (`C² = (1 + t²)⁻¹`, `dt = a (1 + t²) dx`; `Uni.tanSubG_spec`), followed by `chebDecide`, `bqPartD`, `uDecideKX` and denominator clearing inside radicals (`RSQ.sqRun`, `Uni.trigSubUD_ok`), and multi-term parity distribution (`splitTermsTE`, `HasElementaryIntegral.add`) when each parity piece is decided elementary (`Uni.hei_of_uok`: any `UOK` decider returning `some true` yields `HasElementaryIntegral` over the `DerivClosed` subfield it generates without `UE.Gen`). Decides `(sin² x + 5 cos² x)^{5/2} cos x`, `(−5 sin² x − cos² x)^{3/2} cos x`, `cos x cos(2x)/(2 − 5 sin² x)^{3/2}`, `(−2(sin x − 1) cos³ x + sin x cos(2x))/(√(sin² x − 5) sin² x)` and `cos² x/√(cos⁴ x + cos² x + 1)` in under 0.9 s across all modes.
* **`L = tan u` (`u = atan L`) beside `root(n, c (1 + L²))`, and `n`-th roots over an exponential with a branch point at `0`** (`Mixed/TanSubRad.lean`, `Differential.SuperData.four_dl_branch`, `Curves.MT.MTower.krDecideBr_correct`, `Uni.uDecideKRBr_spec`, `Uni.TNR.tnRadDecide_spec`): when `θⁿ = A(t)` over an exponential level `t` has `A(0) = 0`, `A` squarefree of degree prime to `n`, and no finite poles off `t = 0` and `A(t) = 0`, there is a single totally ramified place above `t = 0` (`ordAt t = n`) and one above `∞`, so for any `w` supported over `t = 0`, `wⁿ t⁻ʳ` has order `0` at every finite place and lies in the base constants (`const_of_ordAt_zero`), making all nonzero Fourier projections `four j (dl w)` (`0 < j < n`) vanish without any cyclotomic extension or torsion oracle (`krDecideBr_correct`, `rootCompBr_spec`). Adjoining `i` (`i² = −1`, `i′ = 0`) in a finite constant extension (`Uni.ext_const_sq`) and setting `z = 2 i atan L`, `W = (1 + i L)/(1 − i L) = exp z`, `Y = (W + 1) root(n, c (1 + L²))` (`Yⁿ = 4 c W (W + 1)^{n − 2}`) decides `(3x + 2)² atan(3x + 2)/(9x² + 12x + 5)^{1/3}` (not elementary) and elementary counterparts in all modes.
* **`acos L` / `asin L` beside `√(d₀ + cₓ x)`** (`Mixed/AcosRadSub.lean`, `Uni.ACR.acosRadDecide_spec`): top-level constant roots `root(k, r)` (`r ∈ ℚ \ {0}`) satisfy `(ρ nd)′ = 0` (`deriv_eq_zero_of_pow_rat`) and factor out (`stripConstRoots_val`); adjoining `i` (`i² = −1`) and `γ` (`γ² = 2 p / cₓ`) via `ext_const_sq`, setting `z = i (u₀ + β / α)` (`u₀ = val (AT.arcU ac L)`) and `T = L − i √(1 − L²) = exp z` under `(−i √(1 − L²)/p) d/dx` gives `θ = γ T √(d₀ + cₓ x)` with `θ² = T (T² + b_mid T + 1)`, deciding `√7 √x / (3 acos(5x) + 2)` (not elementary) in all modes.

**Germ-field equivalences for the exponential readings, `cos h` transcendental in `tDecideSN`/`tDecideSA`, root families in `normDep`, `L = cosh t`, and constant-ratio radicals over `ℂ` (a172).**
Four readings that still checked agreement at sample points or stated the field step on the answer line — `exp(−u) = 1/exp(u)` beside sines and cosines (`a169ExpNegText`), an exponential factor `exp(k x + d)` taken out of a radicand (`a169RootExpText`), `exp(k asinh L) = (L + √(1 + L²))ᵏ` (`a162ExpAsinhText`), and `exp(k x + c) = e^c exp(x/m)^{k m}` (`a162ExpConstText`) — are now proved `HasElementaryIntegral` equivalences in the differential field of meromorphic germs at `z₀` (`Mixed/GermSteps.lean`, `Uni.RM.hei_DS_of_expPolySteps`; `Mixed/ExpNegField.lean`, `Uni.RM.hei_expNegU`, `Uni.RM.hei_expNeg_uet`, `Uni.RM.hei_rootExpU`, `Uni.RM.hei_expAsinhU`, `Uni.RM.hei_expAffU`; standard axioms). All four now check syntactic equality on `Uni.UE` (or `Uni.RM.UET`, which mirrors `.sin`/`.cos` and embeds via Euler's formulas `UET.toUE`) with no sample points. The same germ-field step with exponential denominators taken out of even roots (`Uni.RM.denExpOK`, `Uni.RM.hei_rootDenExp`) unlocks `acsch(eˣ) eˣ`, `asech(eˣ) eˣ`, `x acsch(eˣ) eˣ` (N), and `x asech(eˣ) eˣ` (N) in `--ref` and `--nocert` (0.8–3.4 s). For `tDecideSN` (`trigS`) and `tDecideSA` (`a142ShiftText`), `Mixed/TrigShiftReal.lean` (`Uni.LW.tDecideShift_real`, `tDecideSN_real`, `tDecideSA_real`) builds the germ realization at `z₀` by adjoining `exp(i b)` over the germ field and discharges the hypothesis that `cos h` (`h ≠ 0` rational or `a + b √m`) is transcendental over `ℚ` by Hermite–Lindemann (`Uni.mu_transc_of_algebraic`). `Mixed/LWCheckDep.lean` extends `fv_sub`, `good_sub`, `rho_germ`, `rho_coe`, `dep_nodes`, `lwG_ne_dep`, `trigDepK_realG`, and `trigLinK_realG'` to root families `D.rt ≠ []` via `Complex.cpow_nat_mul`. Finally, `Mixed/RadRatioCosh.lean` proves `Uni.RR.rrRun_ok` (rewriting `root(n, a₁) = ζ root(n, a₂)` when `a₁ = c a₂` with `c ≠ 0` of any sign, since `ζⁿ = c` implies `ζ ≠ 0` and `ζ′ = 0` in every differential field of characteristic zero, standard axioms) and `Uni.CH.chDecide_ok` / `Uni.CH.chD_ok` (`L = cosh t` for `acosh L = log(L + √(L² − 1))`, `D = (√(L² − 1)/p) d/dx`): survey161's three empty-real-domain targets `r111` `1/(√(2 − 2x²) √(x² − 1))` (E, 0.08 s), `r700` `√(3 − 12x²)/acosh(2x)^{3/2}` (N, 1.0 s), and `r706` `1/((3 − 12x²)^{5/2} acosh(2x)^{3/2})` (N, 1.3 s) — together with their real-domain `x > 1/2` counterparts with `12x² − 3` — are now certified in all four modes, with an explicit note on the answer line when `c < 0` and `n` is even that the real open domain is empty and the certified decision holds over `ℂ`.

**Mixed `{log R(w), atan R(w), exp(P(w)), sin/cos(Q(w))}` over rational and linear-radical bases, constant-point residue obstructions on `exp(Laurent(T))` over `ℚ(i)(x, log u, T)`, trig/exponential sums over height-2 exponential towers `ℚ(i)(x, e^{a₁(x)}, e^{a₂(x, e^{a₁})})`, and linear-exponential radical towers** (a173; `Mixed/UnifiedTrigEPLog.lean`, `Mixed/LaurentLogDecide.lean`, `Mixed/TrigExp2Sum.lean`, `Mixed/PrimTopAlg.lean`):
  1. `Uni.xlPDecide` (`xlPDecide_ok`) lifts character splitting and `Tower.decide3` (`expPrim`) over `ℚ(i)` from affine logarithms to any non-exact primitive `v = log u(w)` or `atan u(w)` (`u ∈ ℚ(w)`, `!isZero (integrateRational En Ed).r`: `no_prim_ratCheck`, `hom_primBase`, `hasElementaryIntegral_term_of_sum_primBase`), and composes with `w = root(k, α x + β)` (`tDecideRtEPLog_spec`, `tDecideRtXLN_tok`), deciding `exp(√(x + 2)) cos(√(x + 2)) log x`, `exp((x + 1)^{1/3}) cos((x + 1)^{1/3}) log x`, and E/N counterparts.
  2. `Uni.lauLogDecide` (`lauLogDecide_ok`) proves `θ = exp(A₂(T))` (`A₂′(T) = G(T)/Tᵏ`, `deg G > k ≥ 1`) transcendental over `F = ℚ(i)(x, T)` or `ℚ(i)(x, v, T)` (`T = e^{c₁ x}`, `v = log u` or `atan u`: `transcendental_exp_laurent`), and refutes elementary integrability whenever Hermite reduction (`hermite_exp_point_gen`, `m ≤ 2`) at a constant pole `θ = α ∈ ℚ(i)*` leaves a normalized residue `w_F / (A₂′(T) α) ∈ F` with non-zero derivative (`residue_exp_point`, `no_liouville_exp_point`), deciding `log(x) tanh(sin x)` (`f036`), `log(x) tan(sin x)`, `log(x² + 1) coth(cos 2x)`, `atan(x) sech(sin x)`, and `log(x) (1 − tanh²(sin x))`.
  3. `Uni.xe2Decide` (`xe2Decide_ok`) splits Laurent sums of exponentials and sines/cosines of `ℚ[x, v₁, v₂]` over `L = ℚ(i)(x, v₁, v₂)` (`v₁ = e^{a₁(x)}`, `v₂ = e^{a₂(x, v₁)}`: `transcendental_exp2Base`, `hom_exp2Base`, `liou_split_dep`) and reduces each positive-`v₂`-degree character RDE `y′ + χ y = A` to a polynomial equation in `ℚ(i)(x, v₁)[v₂]` solved completely by `GPoly.rdeNC`, deciding `sin(exp(exp x)) cos x` (`c005`) and E/N counterparts.
  4. `Uni.expLinRadDecide` (`expLinRadDecide_ok`: `twrRead` composed with `uDecideMob`) decides `x (e^{−2x − 1} − 2)^{1/3}` (`s1086`) in `< 0.1` s (down from `33.4` s in `krDecideC`), while `Uni.primTopAlgN` (`primTopAlgN_ok`, `twrPrimTopAlgN_ok`, `twrPrimTopAlgP_spec`: `poly_of_lift_prim` with `d = 1` over an algebraic radical extension `F₁ = C(v, y₁, …, yₘ)`) decides `x (eˣ + e^{x/2 + 1})^{1/3}` and `x (e^{2x} + 3 e^{x + 1})^{1/3}`. High-genus / multi-pole quartic biquadratics (`a173BiquadHeavy`: `s0974`, `s1011`, `s1023` refused in `< 0.1` s in `--ref`; `ri083` unlocked and certified elementary in `8.3` s) and multi-class polynomial-radical sums (`a173KumEarly`: `(((x³ + 2)^{1/3} + x)/√(x² + 3))′` in `< 0.1` s in `--ref`) are gated before the slow paths without altering any baseline answer or certificate.

**Arctangents beside exponentials and sines, sums of both parities in a sine and a cosine, primitives with a coefficient that is not elementary, and sums with an elementary part in a subfield (a177)** (`Mixed/UnifiedTrigEPAtan.lean`, `Mixed/TrigSinMix.lean`, `Mixed/PrimTopMix.lean`; routes `a177TrigEPAtanText`, `a177TrigMixText`, `a177PrimTopText`, `a177SumSubText` at the end of the reference chain, tried only when nothing before has decided).
  1. `Uni.xlADecide` (`xlADecide_ok : UOK xlADecide`, `xlAFor_spec`) is a173's `xlPDecide` with a reader that accepts the primitive `v = atan u(w)` as well as `log u(w)` (a173's reader `toMEn` returned `none` on every `atan` node, so its statement about arctangents was never reached; the certificate `Tower3Spec.expPrim` was not the obstacle). With the trigonometric layers (`tDecideEALog1_spec`, `tDecideXLA_tok`, `tDecideRtEALog_spec`, `tDecideRtXAN_tok`) it decides `exp(2x) sin(3x) atan(x)`, `exp(x) cos(x) atan(x)`, `x exp(-x) cos(2x) atan(x)`, `exp(x²) cos(x) atan(x)` and, over `w = √(x+1)` or `x^(1/3)`, `exp(√(x+1)) sin(√(x+1)) atan(x)` (all N, 80–400 ms; before: outside the class).
  2. `Uni.trigMix` (`trigMix_spec`, `trigMixUD_ok`, `mixRead_spec`): a sum `V g₁(U) + g₂(U)` of terms of both parities in `V` (`{U, V} = {sin θ, cos θ}`) is read at once as `±(1/a)(g₁(u) + g₂(u) √(1 − u²)/(1 − u²)) du`, in the field of `u`, the nodes and one more square root `√(1 − u²)`; the statement is an equivalence with `HasElementaryIntegral` in every field with `S′ = aC`, `C′ = −aS`, `S² + C² = 1`. a171's `TrigSinSub` could only say E termwise; now `cos(x)/√(1 + sin(x)³) + 1/√(4 − sin(x)²)`, its cosine and `2x+1` variants, `cos(3x)/√(1 + sin(x)³) + 1/√(4 − sin(x)²)` and an exact part beside `sin(x)²/√(4 − sin(x)²)` are N (0.3–2.4 s; before: outside).
  3. `Uni.primTopMix` (`primTopMix_ok`, `primTopAtN_ok`): a173's `primTopAlgN` with `linThN` in place of `linTh`, so that the top primitive may be an arctangent (or any node) and not only a logarithm: `(r₁ θ + r₀)` with `r₁` not elementary over `C(x, radicals)` is not elementary. `(atan(x) + 1)/(2 + 2x²)^(1/3)`, `(atan(x) + x²)/(2 + 2x²)^(1/3)`, `(x+1) atan(x)/(1 + x²)^(1/3)`, `(atan(x) + 1)/√(x³ + 1)`, `(atan(x) + 1)/(x² + 1)^(1/4)` are N (0.3–0.5 s; before: outside; a171's `tnRadDecide` needs all terms of one parity under `i ↦ −i`).
  4. `a177SumSubText` (CLI level, the argument of `termwiseRef`: `termwise_el`, `HasElementaryIntegral.add`/`.sub`): a sum whose terms split into a part `A` containing every node of the sum and a part `B` in a subfield, with `B` elementary, is elementary iff `A` is. This closes the sums beside a171's `acos L`/`asin L` readings: `√x acos(5x) + √x`, `√x/(3 acos(5x) + 2) + √x`, `(acos(x) + 1)/√x + x` are N (1.6–4.7 s; before: outside).
  Not covered: `exp(exp(exp(x))) cos(x)` (an exponent that is not `κ·r` over a height-2 exponential tower), sums of both parities under `i ↦ −i` whose arctangent coefficient is elementary, cube roots or logarithms in `trigMix`'s odd part.

**Order hints from point counts on genus-1 curves; the exact part and the residue denominators of
`superLogDecideK` (a175).** On `yⁿ = f(x)` over a number field `NF M`, `torsOracleK` looked for
the order of the reduced divisor at the first two good primes below the bound by up to `B` exact
principality tests each; when the poles generate a field whose first split primes are large (for
`(1 − x³)^{1/3}/(x + 2)`: degree 6, primes 61, 67, 73) the order (21, 21, 3) lies beyond the
budget of `rtb --ref` and takes more than the time limit in the other modes.
`Mixed/SupOrdHint.lean` adds `torsOracleKH`: on a curve of genus 1 (`(n, deg f) = (2, 3)` or
`(3, 2)`) the untrusted `OrdHint.ordHint` counts the points of the reduced curve, divides
`#C(𝔽_p)` by its prime factors as long as the checked array test `kerPrin` accepts, and proposes
the pair of primes with the smallest multiple `t`; `torsOracleHK` (equal to a166's `torsOracleH`,
`torsOracleHK_eq`, with the two modular tests through `prinTestRH_eq`) then decides, and
`torsOracleKH` falls back to `torsOracleK` (`torsOracleKH_spec : TorsSpecN fK n (…)`, the
statement of `torsOracleK_spec`; in higher genus there is no proposal and the function is
`torsOracleK`). The `SupMobFront*` front ends and `SupFrontOracleFirst` use it: six integrals
`g(x) (1 − x³)^{±j/3}/(x − c)` and `1/((x + 2)(x³ + 2)^{1/3})`, undecided before (budget refusal
after 8–18 s in `--ref`, no answer within the limit otherwise), are decided not elementary in
0.9–2.4 s in all four modes. `Mixed/SupExactFast.lean` replaces the exact elimination of
`exactTest` in `superLogDecideK` by a solution proposed by `Sup.KerNF.kerNF M` and checked exactly
(`exactTestK_eq : exactTestK … = (exactTest …).isSome`, through `linSolve_isSome_of_solOK`), and
`superLogDecideK` now computes the common denominator of the residue coordinates once per
component (`torsJL_eq`, `logJTKL_eq`) instead of once per point and root of unity:
`1/((x³ − 1)(x³ + 2)^{1/3})` and `1/((x³ + 3x² + 3x)(x³ + 3x² + 3x + 3)^{1/3})` go from 9–10 s to
6–7 s in `--ref` and `--nocert` (8–9 s with the antiderivative displayed). `rtb --ref` applies its search budget to `… where yⁿ = p(x)` inputs too
(`radCurveText`), answering with the budget refusal instead of running the unbudgeted search.

**Three square roots of linear polynomials under exponentials through two verified changes of variable, and antiderivatives over a product of two denominators (a176).**
`Mixed/MobConRead.lean` exposes as expressions the readings that `uDecideMobG` (a square root of a linear polynomial as the variable) and `uDecideConPG` (the conic of a second square root on a line through a rational point) hand to a decider: `Uni.mobRead`, `Uni.conReads`, `Uni.mobConReads`, with `uDecideMobG_eq`, `mobRead_ok`, `conReads_ok`, `mobCon_ok` and `mobConReads_ok` (a decision of the reading by any correct decider, `UOK D`, is the decision for the input). The CLI route `a176MobConText` (last in the reference chain, when nothing was decided) forms the reading for two or three square roots of linear polynomials beside an exponential or a logarithm, with the conic read at its point at infinity (rational poles), and hands it to the whole chain. Survey161 `g082`, `√(2x + 4) e^{√x} e^{√(2x + 3)}` (the field `ℚ(√x, √(2x+3), √(2x+4))` has genus 1), becomes one square root of a quartic in the parameter, `Y² = 2s⁴ − 28s² + 2`, under a tower of exponentials, which the total integrator `integrateKum` decides: **not elementary** in all four modes, in 13–15 s (it was "no answer within the time limit" / "outside the class"); it is kept in `tests/slow.txt`. With two square roots the same reading gives `√(2x + 4) e^{√(2x + 3)}` and `e^{√(x+1) + √(x+2)}` not elementary in 0.1–0.3 s in the modes `--total`, `--ref`, `--nocert`, which answered "outside the class".
`Mixed/AntiProdDen.lean` (`Uni.APD.apRunP`, `apRunPD_ok : UOK apRunPD`, `apRunP_anti`) runs the ansatz of `a143Text` with the single non-polynomial denominator `∏ Dₖ^{mₖ−1}` over the two or three repeated non-polynomial denominators of the integrand (the derivative of `N/(D₁D₂)` has `D₁²D₂²`; the ansatz had one `Dₖ` per term), splits the inverses of products in the proposal, and checks it by `RTX.rtQG` with the norm certificate (`RTX.nzN`, `RTX.fListN`, proved sound by a151 but not wired until now). Survey161 `g003`, the derivative of `√(3x + 4)/(((1 − x) log x + 1)((eˣ + log(√x + 1) + 2)^{1/3} + 2))`, is **elementary with its antiderivative printed and certified** in `--ref` and `--nocert` (20 s, the cost of the exact check on normal forms of 700–1000 terms; "outside the class" before); `--total` reaches its 16 s limit on it (`--total --no-limit`: 21.5 s) and the default mode does not decide it. The route is gated (a radical whose radicand has an exponential or a logarithm, and two repeated non-polynomial denominators): no vector of `tests/integrals.txt` passes the gate. The three pole-factor inputs `1/(e^{2x} − x − log x)`, `eˣ/(e^{2x} − x − log x)` (not elementary) and `(2e^{2x} − 1 − 1/x)/(e^{2x} − x − log x)` (elementary) were already decided in all four modes in 0.1–0.2 s and are now test vectors. Not done: `g017` (a cube root over `e^{√x} eˣ` with logarithms of `√x` in the numerator), pole factors algebraic over a transcendental level below a radical.

**Sines and cosines of logarithms, arctangents and rational functions beside another node** (a178; `Mixed/TrigGenArg.lean`, `Mixed/TrigGenArgRead.lean`): survey174's cause 2. With `b = Σ cⱼ Pⱼ + R(x)`, `cⱼ ∈ ℚ(i)`, `Pⱼ` logarithms and arctangents of rational functions, `τ = exp(i b)` is a hyperexponential over `ℚ(i)(x)` (`τ′ = η τ`, `η = Σ cⱼ Pⱼ′ + R′`, computed by `Uni.UE.tgDer`, `Uni.tgDer_val`; `exp(i log x) = xⁱ`), so `sin b`, `cos b` beside one further logarithm or arctangent `v`, or beside the sine and cosine of a second such argument, live in a tower of height two over `ℚ(i)(x)` decided by `Tower.decide3` (shapes `hexpPrim`: `Uni.tgForP_spec`; `hexpHexp`: `Uni.tgFor2_spec`). The primitives that occur only inside the exponents are not generators of that tower: the field of the expression is an elementary extension of it by logarithms and arctangents, over which the elementary integrals are the same (`Uni.tg_sub`, from `Differential.hei_iff_steps`). `Uni.tgChain_ok : UOK tgChain` (directly, after `u = log x`, `v = exp x` or an affine shift, and with a root of a linear polynomial as the variable), and with the reading inside the theorem `Uni.tDecideTG_spec` (`runTrigG`), `Uni.tDecideTGN_spec`, `Uni.tDecideTGN_tok : TOK` (`runTrigN`: in every differential field with `Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`). The route `a178TrigGenText` is the last of the reference chain: `√x sin(x/(x + 1))` (survey174 c014), `cos(log x) atan x`, `sin(log x) log(x + 1)`, `sin(log x) cos(1/x)`, `tan(log x) atan x`, `sin(2 log x) cos(log(x + 1))`, `exp(1/x) sin(log x)` are not elementary, each in 0.1–0.4 s in the four modes (before: "outside the class" / "unsupported"). Two late readings of the real functions beside sines and cosines, printed and checked at sample points (`a178ReadText`; `Uni.RM.logRoot_rv`: `log(a^(1/k)) = log(a)/k` for `a > 0`; `Uni.RM.expMul_rv`, `expNegMul_rv`: `exp(k b) = exp(b)^k`), give survey174's g048 (`exp(2x)` beside `atan(eˣ)` and `cos(log x)`) and n215 (`log(x^(1/3))` beside `log x`), elementary in 0.3–0.5 s; and an undecided sum with a sine or cosine is tried part by part with the whole chain on each part (`a178Late`, `termwiseRef`): n241, n243 (an exact derivative plus `exp(x²)` or `sin(x²)`) are not elementary in 11 s. 14 new vectors (12 N with a Risch-differential-equation or residue argument each, 2 E checked by sympy differentiation; `tests/integrals.txt`), 5601 in all.

**Gates, normalizations and cheap readings that stop inputs inside the proved classes (a179; survey174 causes 4 and 7, part of 1 and 5; `Mixed/CheapRead179.lean`, standard axioms).**
Five additions, none of which changes an answer of the chain (they run before a refusal, or only when no decision was reached).
(1) *Exact derivatives before the gate `Uni.xlRefuse`* (`PE.a179XlExact?`): a root over `x`, `log x`, `exp(k x)` that the gate refuses at once is first given to the proved decider `Uni.RTX.rtDecideE` (`rtDecideE_spec`; candidates of the library, so also in `rtb --nocert`); the default mode adds the checked antiderivative of `towerText` (`Lev.spec`). `(x ∛(log x + eˣ))′`, `(x √(log²x + eˣ))′`, `((eˣ + log x)^{2/3})′` are E in 0.01–0.2 s in the four modes (before: refused in all four).
(2) *Cheap readings when the chain gives no decision* (`a179ReadText` in `a179Late`, the outermost late route of `refText`): `log(root(a, n)) = log(a)/n`; `log(a b) = log a + log b` for a logarithm whose polynomial argument is a product of the arguments of the other logarithms; `root(a b, n) = root(a, n) root(b, n)` for a radicand that is a product of the other radicands of the input, and the product of two radicals merged into a radical of the input; `root(N/D, n) = root(N, n)/root(D, n)`; `root(a, n)ʲ/root(b, n)^{j + k n} = root(a/b, n)ʲ/bᵏ`. Each is an identity of the real functions where the arguments named are positive (`Uni.CR179.logRoot_rv`, `logMul_rv`, `rootMul_rv`, `rootDiv_rv`, `rootPow_rv`, `rootCst_rv`; `replU_rv`: a reading of a subterm is a reading of the expression), the read expression is checked against the input at sample points, and the chain decides it. `x^{7/3}/(1 + 3/x)^{1/6}` (N), `(√(x²+1) − √(x²−1))/√(x⁴−1)` (E), `log(x²+x)/(log x + log(x+1))²` (N), `sinh^{2/3}x/cosh^{8/3}x` (E), `acosh(x+2)/(2√(x²/4+1)) + asinh(x/2)/(√(x+1)√(x+3))` (E) are decided in the four modes. The logarithm of a root beside another radical is read before every mode (`a179Pre` in `Main.answer`; also for the principal complex branches, `logRoot_cpx`): `√x log(√(−3x − 2))` is E in 0.02 s (before: 16 s limit, 25 s in `--ref`).
(3) *Sums with a part whose nodes are among those of the rest, or with deep disjoint parts* (`a179SplitText`): the terms whose nodes do not generate the field of the sum are decided in their own fields, the others together (`hei_iff_steps`, `termwise_el`, `termwise_not`, as `termwiseRef`). `F′ + sin x/x` with `tan x` in `F` (n232) and n234 are N (10–14 s; before: no answer).
(4) *`where` curves with exponentials or logarithms* (`a179WherePre` in `Main.answer`, before every mode, only when the polynomial curve reading `whereParts` fails): a radical curve `c yⁿ + c₀ = 0` or a quadratic `c y² + c₁ y + c₀ = 0` with coefficients in `x`, `log`, `exp` is read as `y = root(−c₀/c, n)`, resp. `y = root(b²/4 − c₀/c, 2) − b/2` (`Uni.CR179.radCurve_root`, `sqCurve_root`: every root of the equation is a value of that expression, a root node being any element whose power is the radicand), and the integrand with that `y` is printed and answered as an ordinary input, under the mode's time limit and with its antiderivative in the default mode: `eˣ/(2y + 1) where y² + y = eˣ`, `y where y² + y = eˣ`, `(3x² log x/(2y) + y/x) where y² = x³ + 1` are E, `y log x where y² = x³ + 1` and `y where y² = log x` are N.
(5) *The 4 s wait of the default mode*: it is the wait for an antiderivative of the full computation. `RTB_EARLYE=1` takes a certified "elementary" of the decision routes as soon as the certified antiderivative alone (`towerText`) has ended without one; it is not the default, because on the test suite 59 answers would lose the antiderivative that the full computation prints between that moment and 4 s (90 of the 113 waits of the suite would end earlier, at a median of 0.4 s).
Not done: the fractional powers of sines and cosines (`cos^{2/3}`: `parV` of `TrigSinSub` reads integer powers only), the non-Kummer curve `y³ − 3y = log x`, `f006`, `r2002`, `n020`, and the wait in `--total`.

**The eigenfunction decision on `yⁿ = G(x)`, `G` with multiplicities (a181).** For `y` with
`yⁿ = G(x)`, `G` a polynomial with any multiplicities (`P` its squarefree part, `Θ = P G′/(n G)`,
so `y′/y = Θ/P`), an integrand `B(x) y / Pᵏ` (poles only over the zeros of `G`) is decided by one
triangular linear reduction over `ℚ`, with no torsion question, when (i) every multiplicity of `G`
lies strictly between `0` and `n`, (ii) the character of `y` is faithful (`gcd` of `n` and the
multiplicities is `1`; no Capelli hypothesis: the independence of `1, y, …, yⁿ⁻¹` over `C(x)` is
proved from a differentiated minimal relation, `EigCurve.li`) and (iii) `n ∤ deg G`. Then every
residue of `B y/Pᵏ dx` vanishes — at a zero of `G` of multiplicity `a` the rotation `T ↦ ωT` of
the branch multiplies the form by a root of unity `≠ 1` and fixes its residue
(`EigCurve.res_finite`, `res_twist_zero`), the same at infinity (`res_infinite`) — so a Liouville
form is exact (`EigCurve.eig_second_kind`, from `curve_second_kind`), its `y`-coordinate gives a
rational `Q` with `Q′ + (Θ/P) Q = B/Pᵏ` (`exists_Q`), the denominator of `Q` divides `Pᵏ⁻¹`
because `Θ(a)/P′(a) = a/n ∉ ℤ` at every root (`EigPoly.den_dvd`, `exists_poly_sol`), and
**`EigCurve.eig_decides`**: the integral is elementary iff the remainder of *any* reduction
`B = P S′ + (Θ − (k−1)P′) S + Rem`, `deg Rem < deg P − 1`, is `0` (then it is `S y/Pᵏ⁻¹`).
Nothing computed is trusted: `EigU.hypOK`, `EigU.decOK` check the radical, `Θ`, the factors by
multiplicity and the reduction (`EigU.eigDec_spec`); `Uni.uDecideEig_spec` reads
`R(x) · root(n, G)`, and `Uni.uDecideEigM` composes with a167's reading of a product of radicals
as one fresh radical (`Uni.uDecideEigM_ok : UOK`). So `(2x² + 3x − 1)^{1/5} (x³ + x² + x + 1)^{1/4}`
(survey174 `g080`, the radical `root(20, A⁴B⁵)`), `√x (x+1)^{1/3} (x+2)^{1/5}` (order `30`; the
chain ran past 20 s), `((x²+1)² (x³+x+1))^{1/3}` are decided "not elementary" in 0.05–0.2 s in
every mode, and their siblings `(S y)′` "elementary" (the antiderivative `S y/Pᵏ⁻¹` is named in
the certificate line; in the default mode two of them wait 4 s for the full computation). The
route (`a181EigText`) runs before the chain only for a product of at least two radicals of fresh
order above `2`, otherwise only when no decision was reached. Not covered: `n ∣ deg G` (the
residues at the `n` places at infinity are `ζᵏ r`, in general not `0`: `g018` has
`r = (36845/82944)·3^{1/4}` up to sign, a torsion question for `∞₀ − ∞₂` in genus 3), poles
outside the zeros of `G` (`g040`, `c002`: torsion in genus ≥ 2), sums of several eigen-terms.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

* **Fractional powers of sines, cosines and hyperbolic functions (a184)** (`Mixed/TrigFracPow.lean`, `Mixed/CstFactorRead.lean`; routes `a184FracPowText`, `a184AffText`, `a184CstText` in `a184Late`, at the end of the reference chain, tried only when nothing before has decided).
  1. `Uni.trigFracPow` (`trigFracPow_spec`, `fracPowG_spec`, `fracPowUD_ok`): a171's parity reading `parV` in `u = sin(a x + b)` or `u = cos(a x + b)` becomes a grading by the powers of a root `r` of the complementary function `V` (`r^q = V`, `r^(2q) = 1 − u²`; `q = 1`, or the order of a node `root(V, q)` of the input): the expression is `r^j g(u)` (`gradV`), `dx = du/(±a r^q)`, and the integrand in `u` is `±g(u) r^(j−q)/a`, written with one root of `1 − u²` of order `2q/gcd(j−q, 2q)` (`fracE0`). a171 answered only for `j = q = 1` (odd in `V`). The statement is an equivalence with `HasElementaryIntegral` in every differential field with `S′ = aC`, `C′ = −aS`, `S² + C² = 1` generated over its constants by `x`, `S`, `C` and the nodes: the field of the reading, then `r` (a root of `1 − u²`), then `a x` (an arctangent of `±u/V`), two steps of `subG_spec` under the derivation rescaled by `1/(±aV)`. The integrand in `u` is decided by `fracPowUD` (`linRadMobDecide`, `trigSubUD`, and both behind `cfRun` for constant factors such as `7^(1/3)`). `cos(x)^(1/3)`, `(3cos(11x+7) + 2) cos(11x+7)^(2/3)` (r4003), `cos(5x+3)^(7/3)/√(2 sin(5x+3) + 2)` (r4002: `u = sin`, `q = 3`), `(5c² + 3c + 2) c^(53/3)` with `c = cos(17x+13)` (r4000), `cos(x)^(1/3) cos(2x)`, `1/cos(x)^(1/3)`, `cos(x)^(4/3)/sin(x)^(1/3)` are N (13–60 ms after the chain; r4000 2.6 s, with its constant `11^(2/3)/121` 7–12 s, most of it in the chain before the route); before: outside. The elementary siblings (`(8cos²x − 5) cos(x)^(2/3) = (3 cos(x)^(5/3) sin x)′`) were already found by the antiderivative routes; the decider itself answers `some true` on them.
  2. `a184AffText` (CLI level; `Uni.RM.hei_affR` of a162, not used by the tool before): when every exponential argument is an integer multiple of `c + κx` and an exponential stands under a radical, the input is read at `x = (y − c)/κ` (`Uni.RM.substX (affR (1/κ) (−c/κ))`) and decided by the chain: `1/sinh(5x+3)^(2/3)`, `1/cosh(3x)^(1/3)` are N (0.4 s; before: outside, only the translation `x = y + σ` was read).
  3. `Uni.RM.hei_splitC` (`splitC_spec`, `isCT_spec`): in the function semantics, the constant factors of the products of an expression (non-zero rationals, principal roots of non-zero rationals, their products and inverses) can be taken out: the input is a non-zero constant times `splitC e`, its other nodes are constants, the two differential fields of the functions are the same, and `∫` is elementary for one iff for the other. Route `a184CstText`: `2^(1/3)/(2 sinh(5x+3)^(2/3))` (r6000) is N in 1.8 s, `2^(1/3)/sinh(x)^(2/3)` in 0.5 s (before: outside; `cfDecide` takes constants out only before deciders stated for every realization, not before `depDecide`).
  Not covered: `exp(exp(exp(x))) cos(x)` and `cos(x) tan(exp(exp(x)))` (top exponents in `ℚ(i)[x, v₁, v₂]` with a real part, and three stacked exponentials over `ℚ(i)(x, e^{ix})`: no transcendence statement for these bases in the library); sums of terms of different degrees in `r`; two different roots of the same complementary function; `(13 sin²x − 8) sin(x)^(3/5)` (elementary; the chain before the route does not return in 100 s in `--ref`, before and after a184).

**Theorems under the sample-point readings, sums whose parts share a node, non-Kummer curves from the command line (a183; `Mixed/GermEq183.lean`, `ExactSplit183.lean`, `WhereCurve183.lean`, `FrontNK183.lean`; standard axioms, no Schanuel).**
(1) *The readings of a178/a179 are theorems about the functions.* `Uni.GE.hei_germ_eq`: two expressions good at `z₀` (`Uni.RM.Good`) whose complex functions agree near `z₀` have an elementary integral together, each over the differential field generated by the germs of its own node functions (`gR`). There is no condition on the nodes: both are decided in the field of the nodes of `e₁ + e₂`, which is generated over either field by elementary steps (`steps_nodes`, `hei_gR_nodes`, `Differential.hei_iff_steps`). The identities behind the readings are proved for the complex functions: `logRoot_fv` (`log(a^{1/n}) = log(a)/n`, every point, principal branches), `expInt_fv` (`exp(k b) = exp(b)^k`), `rootPow_fv`, and near a real point where the arguments named are positive (`RPos`, checked by `rposChk` on the rational enclosures of `Uni.RM.gk`, `rposChk_spec`) `logProd_fv` (`log ∏ aᵢ^{kᵢ} = ∑ kᵢ log aᵢ`) and `rootProd_fv` (`root(c ∏ aᵢ^{kᵢ}, n) = root(c, n) ∏ root(aᵢ, n)^{kᵢ}`, integer exponents: products, quotients, splits, merges); `fv_replU`, `hei_replU` for a reading of a subterm, `hei_uet` for expressions with sines and cosines (Euler's formulas). The routes `a178ReadText`, `a179Pre`, `a179ReadText` cite these theorems with the good point found by `Uni.RM.goodChk` on both expressions; the sample-point wording remains only when no rational good point is found. The four node equations in the germ field are reproved without the transcendence clause of `UE.Realizes` (`Real4`, `real4_R`, `gen4_R`), which is where `RTB.Schanuel.schanuel` entered `realizes_R`.
For a curve given by `where`: `Uni.WC.whereRad_spec` — for a decider proved `UOK` and an expression whose nodes are those of a tower `w` and one radical `root(a, n)` over it, the answer is the truth for **every** root `y` of `yⁿ = a` in every differential field generated over its constants by `x`, the nodes of `w` and `y` (the statement of `radDecideD_spec`, over a tower); `whereSq_spec`, `whereSq_y` for `y² + b y + c = 0` (`y = root(b²/4 − c, 2) − b/2`). `a179WherePre` cites them.
(2) *Sums whose parts share a node.* `Uni.ES.exactSplit_ok : UOK D₁ → UOK D → UOK (exactSplit D₁ D m)`: the top-level summands are split by a mask in two parts; when `D₁` proves the first part elementary in the field of its own nodes, the answer of `D` on the second part is the answer for the sum (`part_spec`: a decision in the field of a part's nodes holds in the field of the sum, by `Uni.zsum_spec`; the parts may share nodes). Route `a183SplitText`, late in `refText` (only when the chain gives no decision): one summand that shares a node with the rest and lacks one of its nodes is tried alone. `cos(log x)/x + log(log x)`, `cos(log x)/x + √(log x)`, `sin(log x) + cos(log x) + log(log x)` and survey174's n235 are N in 0.3–2.5 s in the four modes (before: rejected / outside the class).
(3) *Non-Kummer curves from the command line.* `… where yⁿ + ∑ aᵢ yⁱ = 0` with coefficients in `ℚ[x, log x]` (a rational leading coefficient, any arrangement of the equation), the integrand a polynomial in `y`: `a183NKText` hands the coefficients as typed to the verified front end `Curves.MT.Front.frontNKLogW` (`Mixed/FrontNK.lean`, `FrontNKW.lean`: tower compiled and certified, a single place at infinity over the top logarithm `nkShape`, power sums computed and checked, exact part and trace part), over the line (`frontNKLine_sound`, `frontNKLineW_dec`: for every root `y` of the curve in every realization). `y where y^3 + y = x*log(x)` is N in 4.4–5.2 s, `y where y^3 + y = log(x)` N in 2 s, `y/x where y^3 + y = log(x)` E with the antiderivative `(3/4) log(x) y − y²/4` in 2 s, in the four modes (nothing is proposed by unverified code). A refusal names the first check that fails (`frontNKWhy`): a denominator in `y` (survey174's n035, `1/(x (y² − 1))` on `y³ − 3y = log x`: `nk_iffTVR` has no front end), an exponential top level, several places at infinity, a coefficient not polynomial in the top logarithm.

**A root of any order over a tower of exponentials and logarithms, in a denominator: the negative side without solving the top Risch equation (a182; survey174 cause 1; `Mixed/KumTowerDeg.lean`, `Mixed/KumTower.lean`, standard axioms).**
Setting: a certified tower `ℚ(x) ⊂ … ⊂ Fₘ ⊂ Fₘ(t)` of any height (`MTower`), `θⁿ = A(t)`, `A ∈ Fₘ[t]` squarefree of positive degree, and an integrand `∑_{j<n} eⱼ θʲ`. The components decouple (`kl_componentsW`), so one non-elementary component makes the integral non-elementary.
(1) *The degree lemma for `n`-th roots* (`Differential.kumRde_no_sol`; the square-root case was `halfRde_no_sol` of a92): `t′ = η t` an exponential monomial, `0 < j < n`, `A(0) ≠ 0`, `B ≠ 0`, `deg B < deg A`, or `deg B = deg A` and `t ∣ B`, and no `e ≠ 0` with `n A(0) e′ + j A(0)′ e = 0` (that is, `A(0)ʲ` is not a constant times an `n`-th power): the Risch equation `y′ + (j/n)(A′/A) y = B/A` has no solution in `Fₘ(t)`. A solution has no pole at a normal prime (`j/n` is not an integer), so it lies in `Fₘ[t, 1/t]`, and neither its lowest nor its top coefficient can cancel. No hypothesis on `gcd(n, deg A)` is needed here.
(2) *The decision of one component* (`MTower.krNeg_correct`, through `krDecideC_correct` of a157): with moreover `gcd(n, deg A) = 1`, `gcd(j, n) = 1` and `A(0)` not a constant times an `n`-th power (two empty kernels, `krZ` and `jnFr`), `∫ (B/A) θʲ` is not elementary. `Curves.MT.Front.frontRootAutoNeg_sound` is the front end on an expression rational in `θ` (`SE.splitN`, the numerators reduced against `A` by `stripG`); the component without the root is decided over the tower by `elM` (`frontRoot0Neg_sound`: `hasElementaryIntegral_isAlgebraic_iff`, `elM_sound`), for a top level of either kind.
(3) *The decider* `Uni.uDecideKumX` (`uDecideKumX_spec`, the shape of `uDecideS_spec`: correct in every differential field generated over its constants by `x` and the nodes): the tower in the parsed order, then with the exponentials of the radicand last (`swapE`); `Uni.uDecideKumR` (`uDecideKumR_spec`) is the same after the reading `w = x^(1/k)` (`uDecideRtG_spec`). It only ever answers "not elementary".
In `rtb` (`PE.a182Kum?`, the four modes; in `Main.answer` and in `xlS` just before the refusal `xlRefuseText`): the inputs that the gate `Uni.xlRefuse` refuses, and those of `Uni.kumGate` (one root in a denominator over at least two exponentials or logarithms, any tower), also with `exp(k b)` read as the `k`-th power of `exp(b)`. `1/∛(eˣ + log x)`, `x/∛(eˣ + log x)`, `1/(eˣ + log x)^{2/3}`, `1/(eˣ + x log x)^{1/4}`, `eˣ/∛(eˣ + log x)`, `1/(e^{3x} + x eˣ + log x)^{1/4}`, `1/∛(e^{eˣ} + log x)`, `1/∛(eˣ + log log x)`, `1/(e^{x²} + log(x + 1))^{1/5}`, `1/(∛(eˣ + log x) + 1)`, `x/(√(eˣ + log x) + 2)` are N in 0.1–0.8 s in the four modes (before: refused at once, or no answer in 16–20 s; with the gate lifted the Risch-equation solver takes 40 s on the first two and does not end in 60 s on the others).
The statement sketched for this task ("`∫ B θʲ` is elementary iff the Risch equation has a solution") is false without hypotheses (`∫ dx/√(x² + 1)` is a logarithm with no solution of the equation); the correct statements are `krDecideC_correct` (exponential on top) and `kp_decides_pow` (logarithm on top), under `gcd(n, deg A) = 1` and the kernel conditions, and they were already in the tree; what was missing was a way to answer without the solver.
Not done: `A(0)` a constant times an `n`-th power (`1/√(eˣ + log²x)`, `√(eˣ + log²x)`: the logarithms then have `θʲ`-parts, the kernel branch of `krDecideC`); `gcd(n, deg A) ≠ 1` (`1/√(e^{2x} + eˣ + log x)`); `deg B > deg A` (`e^{2x}/(eˣ + log x)^{2/3}`, `1/(eˣ + log x)^{4/3}`); a logarithm on top of the tower above the radical (survey161 `g017`: the logarithms are transcendental over the field of the root, `A` has degree 0 in the top level); positive answers.

<!-- a180: insert after the a175 paragraph ("Order hints from point counts on genus-1 curves; the exact part and the residue denominators of `superLogDecideK` (a175).") -->
**Small divisors for the superelliptic front ends over number fields: a lattice basis of the
residues, the torsion question on a reduced divisor in genus 1, Hermite systems by checked
proposals (a180).** The front ends on `yⁿ = f(x)` over a number field `NF M` write the residues
in a basis of the field and ask, for each basis vector, whether the divisor of the coordinates
is torsion. The basis began with a maximal independent subfamily of the residues, so the other
residues had *rational* coordinates and every divisor was multiplied by their common
denominator: for `(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))` (nine points over a field of
degree 6) the denominator is 49 and the divisors have degree 312, beyond every exact test.
`adaptBasis` now completes a reduced `ℤ`-basis of the lattice generated by the residues
(`adaptLat`, untrusted as before: `coordsOf` checks the basis); here the divisors have degree
51. `Mixed/TorsReduce.lean` then moves the torsion question to a divisor of degree at most
`n − 1` on curves of genus 1: if, on one family of points, the divisors of `m₁ + m₂` and of
`m₂ + m₃` are principal, `N m₁` is principal iff `N m₃` is (`principalMulN_transfer_iff`); the
untrusted `redPropose` finds a function of `L((deg Γ + 1)∞)` vanishing on `Γ`, its residual
zero `P′` and the vertical divisor through it, `redOK` checks the two principal divisors by two
exact relations, and `torsRed prop f n tors₀` asks the oracle about the small divisor
(`torsRed_spec : TorsSpecN f n tors₀ → TorsSpecN f n (torsRed prop f n tors₀)`, for every
proposal). The witness of `N Γ` that the logarithmic part needs is proposed as a product of
the functions already found and checked as before. `Mixed/SupFrontK2.lean`: `compDataK` solves
the Hermite system of each component by a proposal of the multimodular kernel checked exactly
(`compDataK_spec`, the conclusion of `compData_spec`; `solProposeD` handles the dependent
columns that made a175's proposal fail), `superFrontPtsK2`/`superFrontMobFK2`
(`superFrontPtsK2_spec`, `superFrontMobFK2_spec`: the statements of a170's) use both, and
`superFrontPtsK3`/`superFrontMobFK3` choose the coordinates *inside*, from the residues of the
Hermite data they compute anyway (`superFrontPtsK3_eq`, `superFrontMobFK3_eq`: they are the
`K2` front ends in those coordinates), so that `hypPtsFront`, `hypMobFront`, `supPtsFrontC`,
`supMobFrontA` no longer compute the roots, the ordinates and the Hermite systems a first time
only to choose the basis; their `_spec`/`_specI` statements are unchanged. Effect: the integral
above, undecided before in every mode, is found elementary in 15–17 s (still at the 16 s limit
of the default mode); `1/((x³ − 1)(x³ + 2)^{1/3})` and
`1/((x³ + 3x² + 3x)(x³ + 3x² + 3x + 3)^{1/3})` go from 6–9 s to 4.4–4.9 s in the four modes,
`1/(x y)` on `y³ = −x³ + 2x² − 2x + 2` from 10–14 s to 6.0–6.3 s;
`g(x)/((x³ − 2)^{1/3}(x² − 2x + 4))` for `g = x + 1`, `2x − 1`, `x² + 1`, without answer within
the limit before, are decided not elementary in 2.5–3.5 s in the four modes (three new
vectors, checked independently by the orders of a residue divisor modulo two primes), and 91
inputs of the same families decided before take 139 s in total instead of 227 s.

* **Three stacked exponentials beside sines and cosines; a fifth root of a sine (a188)** (`Mixed/TrigExp2SumC.lean`, `Mixed/LaurentExp2Decide.lean`; routes `a188TrigXE2CText`, `a188LauExp2Text` at the end of `a173RefLateText`, `a188FracPowEarly` before the reference chain).
  1. `Uni.xe2DecideC` (`xe2DecideC_ok : UOK`, `xe2DecideC_spec`, `xe2TryBasesC_spec`): a173's `xe2Decide` over the base `ℚ(i)(x, v₁, v₂)` (`v₁ = exp(a₁(x))`, `v₂ = exp(a₂(x, v₁))`) with top nodes `exp(re + i·im)`, `re, im ∈ ℚ[x, v₁, v₂]` (`reImUE`, `topNodeInfoC`), instead of `exp(i·im)` alone. `Differential.XB.hom_exp2Base_gen`: `e′ = (q + κ s) e` has no non-zero solution in `C(x, v₁, v₂)` unless `q + κ s = m·v₂′/v₂ + k·v₁′/v₁` for integers `m, k`. The group of characters is `ℤ·q⋆ + i·ℚ[x, v₁, v₂]` for one real part `q⋆` of positive degree in `v₂` (gate `xe2ReGate`); the group `ℚ[x, v₁, v₂] + i·ℚ[x, v₁, v₂]` named in the task is not admissible (`v₂′/v₂` lies in it). Each term's equation `y′ + χ y = A` is solved in `C(x, v₁)[v₂]` (`xe2_no_rde_gen`) only when the coefficient `q₀ + i s₀` of `v₂⁰` in `χ` has `s₀ ≠ 0` or `q₀ = 0`: without this gate the polynomial reduction is false (`eˣ·exp(eˣ + exp eˣ) = (exp(exp eˣ))′`, the solution is `1/v₂`), and the decider returns `none` there. `exp(exp(exp x)) cos x`, `exp(eˣ + exp eˣ) sin 2x` are N in 0.1–0.4 s in every mode (before: no answer in any mode).
  2. `Uni.lx2Decide` (`lx2Decide_ok : UOK`, `lx2Try_spec`): the constant-point residue criterion of a173 (`no_liouville_exp_point`) for a rational function of `θ = exp(i s_θ)` over `F = ℚ(i)(x, v₁, v₂, T)`, `T = exp(i s_T)`, with height-three codes for `F` (`CField.monomialIn` twice above `XE2BaseModel`), `T` transcendental over `C(x, v₁, v₂)` by `hom_exp2Base`, `θ` over `C(x, v₁, v₂, T)` by `hom_zero_b` when `deg_{v₂} s_θ ≠ deg_{v₂} s_T`. The generic part (`lauCompL`, `lauCheckWithη`, `lauStepη_sound`) takes a list of base nodes and the code of `θ′/θ`. It answers only "not elementary": `cos(x) tan(exp(exp x))`, `cos(x)/cos(exp(exp x))`, `cos(exp(exp x)) tan x` are N in 2.5–3.7 s in every mode (before: no answer in any mode).
  3. `a188FracPowEarly`: a184's `a184FracPowText` is tried before the chain when a radical of order at least 3 has a sine or a cosine in its radicand. The chain's reading `u = tan(x/2)` (`hDecideX` → `uDecideX` → `linRadDecideG` → `Sup.supMobFrontA` → `Sup.nfZeta`, factoring over a large number field) did not return in 100 s in `--ref` and `--nocert` on `(13 sin²x − 8) sin(x)^(3/5)` (E), its sibling with `sin(x)^(1/5)` (N) and `sin(x)^(2/3)(8 sin²x − 5)` (E), and the first two had no answer in the default mode; all three now answer in 5–12 ms in `--ref` and within 4 s in the default mode.
  Not covered: a real part of the top exponents with a non-zero coefficient of `v₂⁰` and no imaginary part there (`eˣ·exp(eˣ + exp eˣ)·R`, where a solution may have a pole at `v₂ = 0`); two different real parts `q⋆`; `s_θ` and `s_T` of the same degree in `v₂` (`cos(exp(exp x)) tan(exp(exp x) + x)`); poles of `r(θ)` outside `ℚ(i)` or of order above 2 (`cos(2x)/(2 + sin(exp(exp x)))`).

<!-- a185: insert after the a180 paragraph ("Small divisors for the superelliptic front ends over number fields ... (a180).") -->
**Order certificates in genus ≥ 2: chains of small principal divisors (a185).** On
`yⁿ = f(x)` with `gcd(n, deg f) = 1` the torsion oracle of the front ends needs, at two primes
of good reduction, a multiple `N_p` of the order of the reduced class of `Γ − (deg Γ)∞`; then
`t = gcd(N_p p^e, N_q q^e)` is the only multiple to test over the field, and "`tΓ` not
principal" is "not torsion". In genus 1 the multiple comes from the point count (a175); in
genus ≥ 2 the old test (`prinTestR`: does a function of `L((N deg Γ)∞)` vanish on `NΓ̄`?) has
`N deg Γ` columns and is useless for the orders that occur (`10³`–`10⁶`), so the oracle fell
back to the unbounded search and `(−2x² + x + 3)(−x⁴ − 2x² − 3x)^{1/3}/(3x + 1)` (genus 3)
had no answer in any mode. `Mixed/TorsChain.lean` replaces the test by a **chain certificate**:
a family `V` of `𝔽_p`-rational points with `y ≠ 0` containing the points of `Γ̄`, effective
divisors `R_k` on `V`, each principal by one checked relation of degree at most `4g` (`relOK`
on `colsNH`, the kernel vector is part of the certificate), and integers `z_k` with
`∑ z_k R_k = N Γ̄` at every point. `PrincipalMulN.zcomb` (integer combinations of principal
divisors on one family of points are principal, by the divisor calculus of `SupPrincipalMul`)
gives `chainOK_sound`, hence `prinTestR_of_chain`: an accepted chain implies the old exact
test, and `torsDecideCh_spec`, `torsOracleCh_spec`, `torsOracleKC_spec`, `torsOracleKP_spec`
have the statements of `torsDecideH_spec` and `torsOracleKH_spec` for every proposal. The
proposal (`Mixed/TorsChainProp.lean`, untrusted, no theorem) is an index-calculus walk: the
function of least pole order of `L((deg A + g)∞)` vanishing on a divisor `A` on `V` has `g`
other zeros, and when they are all in `V` ("smooth") it gives a relation `A + D′ ∼ 0`; starting
from `A = jΓ̄ + D_c` and adding two or three classes already found, labels `c` with
`D_c ∼ cΓ̄` are kept, a divisor met with two labels (or an empty `D′`) gives a multiple of the
order, and up to five multiples are combined by Bézout. The cost is capped (`p^g ≤ 2·10⁶`, at
most three good primes, `500 + 16√(p^g)` residual divisors per prime, genus 2 to 5); when the
proposal fails the oracle continues as before. The test vector above is now "not elementary"
in all four modes in about a second (orders 4826 at 43 and 6843 at 61, `t = 1`), with eleven
siblings in genus 3 and one in genus 4 (`1/(x (x⁵ + x + 1)^{1/3})`: orders 42 at 19 and 147889
at 31, `t = 7`), each checked independently in plain Python (two reductions and a rank test,
`tests/a185-checks.tsv`).

**Non-Kummer `where` curves with denominators in `y`, a complete trace part and no recomputation; sums of eigen-terms on `yⁿ = G(x)` (a189; `Mixed/NKFast189.lean`, `FrontNKR189.lean`, `EigSum189.lean`, `EigSumDecide189.lean`, `EigSumUni189.lean`, `CLI/NK189.lean`; standard axioms, no Schanuel).**
(1) *`… where yⁿ + ∑ aᵢ yⁱ = 0` over a logarithm* now goes to `Curves.MT.Front.frontNKLogR` (`a189NKText` in place of `a183NKText`). The integrand may be any rational function of `y`: it is reduced modulo the curve to `∑_{j<n} (bⱼ(t)/D(t)) yʲ` by unverified code and the reduction is checked exactly (`nkRChk`: `den · V ≡ 1`, `den · ∑ (bⱼ/D) Yʲ ≡ num` modulo the curve, `D` squarefree, and the residue-free certificate `Bᵏ ≡ U D` of `nk_iffTVR`); `frontNKLogR_sound` is the decision for every root `y` in every differential field generated over its constants by `x`, the logarithms and `y`, `frontNKLogR_valid` the antiderivative (`integrand = τ + (∑ Yₖ yᵏ)′`). `1/(x (y² − 1)) where y³ − 3y = log x` (survey174 n035) is **elementary**, `∫ = 3y` (its poles `y = ±1` are the two ramification points over `t = ∓2`, the reduced denominator `t² − 4` is squarefree and the certificate exists); `1/(y² − 1)` on the same curve is not elementary. A denominator whose poles carry residues, or whose reduced denominator is not squarefree in `t`, is refused with that reason: `1/(x (y − 1))` on `y³ + y = log x` (which is elementary, `∫ = 3y²/2 + 3y + 4 log(y − 1)`: the logarithm is outside the class of `nk_iffTVR`).
The missing answer for `y^2/x where y^3 + y = log(x)` (`∫ = 3y⁵/5 + y³/3`) had one cause: the trace part `τ = −(2/3)/x` was handed to `elM`, whose base case `decideTotal` with the bound 3 does not answer for `(−2/3)/x`. `frontNKLogR` decides the trace part with `elMWFR`, which over a line always answers (`elMWFR_isSome_line`, `nkRCore_isSome_line`): over the line of the CLI an answer is refused only by the shape, the reduction or the certificate, never by the trace part.
Speed: `exactTLSW` and `traceC` recomputed the row `(θⁱ)′ mod P` for every entry of the derivation matrix (`N⁴` times) — 3.8 s of the 4.2 s of the README example `y where y^3 + y = x*log(x)`. `exactTLSWF`, `traceCF` compute the rows and the matrix `T′ + T M` once, and `exactTLSWF_eq : exactTLSWF = exactTLSW`, `traceCF_eq : traceCF = traceC` carry the theorems over unchanged: 4.1–4.2 s → 1.3 s in the four modes, `y where y^4 + y = log(x)` 7.8–8.4 s → 1.9 s, the degree-3 examples 1.6–1.9 s → 0.8–0.9 s.
(2) *Sums of eigen-terms.* On `yⁿ = G(x)` with a181's data `EigCurve.Hyp`, a character `j` with `0 < j < n`, `n ∤ j aᵢ` for every multiplicity `aᵢ` of `G` and `n ∤ j deg G` (`EigCurve.HJ`) has no residue anywhere (`res_finite_pow`, `res_infinite_pow`), so a Liouville form of `∑_{j∈J} Bⱼ yʲ/P^{kⱼ}` is exact (`eig_second_kind_sum`); the coordinates of an antiderivative on `1, y, …, yⁿ⁻¹` then solve one Risch equation for each `j` (`exists_Q_sum`, by `EigCurve.li`), and **`EigCurve.eig_sum_decides`**: `A/D + ∑_{j∈J} Bⱼ yʲ/P^{kⱼ}` has an elementary integral iff every remainder of `Bⱼ = P Sⱼ′ + (jΘ − (kⱼ − 1)P′) Sⱼ + Remⱼ` is zero — iff each term has one (`eig_sum_iff_terms`), with the antiderivative `Sⱼ yʲ/P^{kⱼ−1}` (`eig_term_anti`). The verified function `Uni.uDecideEigSum` (`uDecideEigSum_ok : UOK`) reads a sum of terms `R(x) · root(n, G)^e` (any integer `e`, reduced by `y^e = G^q yʲ`) and rational functions; `rtb` tries it before the chain when `G` is not squarefree and after it otherwise. With `G = x²(x + 1)³(x + 2)`: `G^(2/5)`, `x G^(4/5)`, `G^(1/5) + G^(2/5)`, `G^(1/5) + 1/x` had no answer (16 s in the default mode) and are now "not elementary" in 0.04–0.17 s; `(xy + y³)′` written out is "elementary" with its antiderivative in 0.04–0.18 s (before: 2 s, 4 s in the default mode).
(3) The "elementary" answers of the eigenfunction decisions print an antiderivative line (`antiderivative = S·y/Pᵏ⁻¹`, from `Uni.eigInfo` / `Uni.eigSumInfo`, not trusted; the theorems `uDecideEigM`/`uDecideEigSum_ok` are decisions, `eig_term_anti` is not instantiated on the printed data) and are taken as complete: the default and `--total` modes take them at once instead of waiting 4 s for the full computation (`(121x² + 251x + 90)/30 · √x (x + 1)^{1/3} (x + 2)^{1/5}`: 4.06 s → 0.19 s).
Not covered: a top-level exponential (`y where y^3 + y = exp(x)`: three places above `t = 0`, outside `nkShape0` of every `nk_*` theorem over an exponential, and those theorems have no front end); poles with residues; characters `j` failing `HJ`; products of different radicals inside a sum.

**A root of any order over a tower of exponentials and logarithms: numerators of any degree and poles of order 2, decided from a checked certificate (a187; continues a182; `Mixed/KumPeel.lean`, `Mixed/KumTowerK.lean`, `Mixed/KumRdeRed.lean`, standard axioms).**
Setting of a182: a certified tower `ℚ(x) ⊂ … ⊂ Fₘ ⊂ Fₘ(t)` of any height, `t = exp g` on top, `θⁿ = A(t)`, `A ∈ Fₘ[t]` squarefree of positive degree prime to `n`, `A(0) ≠ 0` not a constant times an `n`-th power in `Fₘ`; a component `B θʲ/(tᵏ Aˡ)` with `gcd(j, n) = 1` is elementary iff `y′ + (j/n)(A′/A) y = B/(tᵏ Aˡ)` has a solution in `Fₘ(t)` (`krDecideC_correct`, a157). a182 answered when `deg B < deg A`, `l = 1` (the degree lemma); the solver of the tower was thought too slow for the rest.
(1) *Profile* (a correction): the solver's degree bounds and number of equations are small. Its coefficient loop passes unreduced fractions to the solver one level down — for `e^{2x}/(eˣ + log x)^{2/3}` an equation whose reduced right-hand side is `−(3/4) log x − 1/(4x)` arrives with degrees 77/38 in `log x` (57 s; reduced: ms). `Mixed/KumRdeRed.lean` proves that the solver between reductions decides the same equation (`RdeSpecK.red`, `MTower.rdeOKFr_eq_rdeOKN`, `krPlain_correct`); it is 0.5 s on that input but still 21 s to more than 40 s on others (the final residual check), so it is not wired in. In the kernel branch (`1/√(eˣ + log²x)`, 40 s, answer N) the Risch loop takes 0.1 s; the time is the torsion oracle (12 s), the witness (10 s) and the column (13.5 s).
(2) *The top coefficient* (`Differential.kumRde_top`, `MTower.kumRde_topT`): if `y′ + (j/n)(A′/A) y = B/A` has a solution over `t′ = η t` (`B ≠ 0`, `A(0) ≠ 0`, `0 < j < n`), then the solution is a polynomial in `t` of degree `deg B − deg A ≥ 0` and its leading coefficient `u` solves `n a (u′ + (deg B − d) η u) + j (a′ + d η a) u = n b` one level down (`a`, `b` the leading coefficients, `d = deg A`). No kernel condition.
(3) *The certificate* (`krCert`, `MTower.krCert_correct`): for any polynomial `Y`, with `y₀ = Y/(tᵏ Aˡ⁻¹)`, the equation has a solution iff the equation with right-hand side `w − (y₀′ + f y₀)` has one; that residual is read on a polynomial numerator (`krNum`, `Differential.kum_cert_resid`; straight-line arithmetic, no reduction). The checker answers "elementary" when the numerator is `0`, "not elementary" when the residual is `B₁/A` with `B₁ ≠ 0` and either a182's degree lemma applies to `B₁` or the equation of the top coefficient of (2) has no solution one level down (`rdeOKFr` at level `m`, reduced right-hand side). Every answer for every `Y`, `B₁` is the decision of `∫ B θʲ/(tᵏ Aˡ)`. `Y` and `B₁` are proposed by untrusted code (`krPropose`: one Hermite step for `l = 2`, `deg A = 1`; then the polynomial part from the top coefficient down by Risch equations one level down on reduced codes).
(4) *The decider* `Uni.uDecideKumK` (`uDecideKumK_spec`, the shape of `uDecideS_spec`; `frontRootAutoK_sound`): every component decided — a zero component, `e₀` by `elM`, the others by `krAuto` — and the answer is the conjunction, so it answers either way; `Uni.uDecideKumKR` after `w = x^(1/k)`.
In `rtb` (`PE.a187Kum?`, the four modes, right after `PE.a182Kum?` and under the same gate; "elementary" only where `Uni.xlRefuse` would refuse, so that the other elementary inputs keep the routes that print an antiderivative): `e^{2x}/(eˣ + log x)^{2/3}`, `1/(eˣ + log x)^{4/3}`, `x e^{4x}/(eˣ + log x)^{5/3}`, `(e^{2x} + x)/∛(eˣ + log x)`, `e^{5x}/(eˣ + x log x)^{3/5}`, `e^{3x}/(e^{2x} + eˣ + log x)^{1/3}`, `e^{2x}/(eˣ + log x + x)^{3/4}`, `1/(eˣ + log x)^{3/2}`, `e^{2x}/√(eˣ + log x)` are N in 0.3–0.8 s in the four modes (before: refused at once, or no answer after 16 s and a time-out at 20 s in the two reference modes for the last two).
Not done: the kernel branch (`√(eˣ + log²x)`, `1/√(eˣ + log²x)`, `1/(eˣ + log³x)^{1/3}`: profiled only); `gcd(n, deg A) ≠ 1` (`1/√(e^{2x} + eˣ + log x)`); a logarithm on top; `g017`, `n025`; poles of order `≥ 3`, of order 2 at an `A` of degree `≥ 2` or over three levels, and `k > 0` (no proposal: the old answer); no new elementary vector (the exact derivatives were already answered by a179) and no printer for the certificate.

<!-- a186: insert after the a180 paragraph ("Small divisors for the superelliptic front ends over number fields: a lattice basis of the residues, the torsion question on a reduced divisor in genus 1, Hermite systems by checked proposals (a180).") -->
**The logarithmic part of the superelliptic front ends as a sum of logarithms of small
functions: checked relations among the points, the exactness test in division form (a186).**
On `yⁿ = f(x)` over a number field the residue divisors `Γⱼ` of an integrand can have large
multiplicities while the points themselves carry principal divisors of very small degree (three
collinear points, `2P + 2Q`, `3P`, the fibres of `x`). `Mixed/SupPrinCongr.lean` proves that the
torsion question does not see them: if the divisors `λₖ` are principal on a family of points
and `m₃ = m₁ + Σ eₖ λₖ` with integers `eₖ`, then `N m₁` is principal iff `N m₃` is
(`PrincipalMulN.congrSum`, `principalMulN_congrSum_iff`; a180's `transfer` is the case of two
relations). `Mixed/SupLogProd.lean`: `superLogDecideP ker prop` asks an untrusted proposer for
relations `(λₖ, csₖ)` — each kept only if `relOK` holds on a166's exact columns, which gives a
function `Wₖ` with divisor `λₖ` (`relWit_spec`) — and for a decomposition
`Γⱼ = Γ′ⱼ + Σ eⱼₖ λₖ`, checked coefficient by coefficient (`cmpChk_spec`, the trivial
decomposition otherwise); the torsion oracle is asked about the small `Γ′ⱼ` only, and the
logarithmic part is `Σⱼ cⱼ log(Wⱼ/…) + Σₖ dₖ log Wₖ` with constants
`dₖ = Σⱼ cⱼ Nⱼ eⱼₖ`: the witness of `N Γⱼ`, of degree `N deg Γⱼ`, is never formed.
`superLogDecideP_spec` is the statement of `superLogDecideK_spec`, for every proposal. The
exactness test no longer multiplies the logarithm arguments together either
(`Mixed/SupLogProdMT.lean`): with `P = ∏(x − aᵢ)`, each `Dₜ = P f Wₜ′/Wₜ` is a polynomial in
`x, y`, proposed by `dlogB` (the conjugates `Wₜ(x, ζᵏy)` and one exact division by the norm)
and checked by `divOK` (`Wₜ Dₜ = P f Wₜ′` after reduction), and the test asks for `v` with
`P f v′ = f h_P + P B₁ − Σ cₜ Dₜ + …` (`logMTD`, `logMTD_eval`); soundness `superLog_soundD`,
completeness `exact_completeG` (`Mixed/SupLogProdComplete.lean`: for every family of functions
with the given orders at the points and residues accounted for, the test succeeds when the
integrand is a Liouville form — the port of `exact_complete` to a family). A product form with
shared partial products (`logMTG`, `superLog_soundG`) is proved too but not used: it was slower
(13.6 s against 6 s on the example below, before the division form). `superLogDecideR`
(`Mixed/SupFrontK2.lean`, statement of `superLogDecideR_spec` unchanged) is now
`superLogDecideP` with the proposer of the field (class `RelProposer`, default: no proposal;
over `NF M`, `Mixed/SupRelPropose.lean`: candidates of degree at most 4 filtered modulo two
primes, then multiples of what is left; the relations are used only when they make every
divisor small, a180's reduction to one point otherwise), and gives no answer when a divisor
that it would have to hand to the oracle has degree above 1200. Two more untrusted proposals: the Hermite system
of a component is proposed a second time on all 98 primes of the multimodular kernel when 32 do
not suffice (`Mixed/KerNFWide.lean`; the callers check as before) instead of falling back on
the exact elimination, and `Sup.nfRoots` reads the root of each factor of the norm from one
kernel instead of a gcd over the field (`Mixed/NFRootsKer.lean`, the gcd when the kernel gives
no root). Effect (Mac mini, seconds, before → after, measured back to back):
`(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))` — nine points over a field of degree 6,
components of degree 64, 2, 64, reduced by 18 relations to `0`, one point, `0` — goes from
15.8–17.9 s (no answer within the 16 s of the default mode on a loaded machine) to
3.2–4.1 s in the four modes, and its antiderivative (twelve logarithms over `ℚ(g)`,
`g⁶ + 3g⁵ + 6g⁴ + 3g³ + 9g + 9 = 0`) is printed by `--no-limit` (it takes about 5 s more, past
the 4 s the default mode allows; checked numerically at 40 digits for the six conjugates);
`1/((x³ − 1)(x³ + 2)^{1/3})` and `1/((x³ + 3x² + 3x)(x³ + 3x² + 3x + 3)^{1/3})` go from
4.6–6.2 s to 3.3–4.5 s; `1/(x y)` on `y³ = −x³ + 2x² − 2x + 2` is unchanged (6.3–7.8 s: the
time is in the certificates of the quotient curves, not in these front ends);
`x y/(y + x)` on `y³ = −x³ + 2x² + 3x + 1` is still undecided — its residue divisor reduces
only to `1130 P + 1024 Q` on a curve of genus 1, a question that needs arithmetic modulo
primes with a proof, not a smaller relation — but `--ref` now ends with its budget refusal
(26 s; over 40 s before). Five new vectors (elementary, each checked independently: the
antiderivative above numerically, the four others by the substitution
`t = x/(x³ + b)^{1/3}`, which makes the differential rational).

* **Stacked exponentials beside sines and cosines: Laurent solutions, several real parts; the residue route without the assignment cost, and at equal degrees (a195)** (`Mixed/TrigExp2SumL.lean`, `Mixed/CFracFast.lean`, `Mixed/LaurentExp2Decide.lean`; route `a195TrigXE2LText` in `a173RefLateText`, between `a188TrigXE2CText` and `a188LauExp2Text`).
  1. `Uni.xe2DecideL` (`xe2DecideL_ok : UOK`, `xe2DecideL_spec`, `xe2TryBasesL_spec`) lifts both gates of a188's `xe2DecideC`. **Laurent solutions**: `y′ + χ y = A` has a solution in `C(x, v₁)[v₂, 1/v₂]` iff `Y′ + (χ − K lv₂) Y = v₂ᴷ A` has one (`Y = v₂ᴷ y`, `lv₂ = v₂′/v₂`), for every `K`; the shift is proposed by `xe2PickK` (`q₀ = K lv₂`), the proofs hold for every `K` (`xe2_no_rde_lau`, `xe2_elem_sumL`: the antiderivative `∑ Y_j v₂^(−K_j) θ_j`). **The `v₂⁰` gate in general**: the reduction to polynomials needs `r lv₂ − q₀ ∉ ℤ lv₁` for `r ≥ 1` (`xe2_no_rde_genW`), which holds when `q₀ = K lv₂` after the shift or when the Wronskian of `q₀, lv₂, lv₁` is not `0` (`wr3_indep`, `xe2WrGate_spec`). **Several real parts**: the admissible group may be `ℤ c + {P(v₂) | P(0) = 0}` (`xe2ReGateM_spec`: the coefficients of `v₂⁰` are `0` or one `c` with a non-zero Wronskian), not only `ℤ q⋆`. Newly decided, in every mode, 0.2–0.8 s: `eˣ exp(2eˣ + exp eˣ) cos(exp eˣ)` (E, `(u eᵘ cos u)` in `u = exp eˣ`), `e²ˣ exp(2eˣ + exp eˣ) cos(exp eˣ)`, `exp(x eˣ) cos(exp eˣ)`, `exp(x eˣ) sin(exp eˣ)`, `exp(x eˣ) exp(exp eˣ) cos x`, `exp(x eˣ) exp(exp eˣ) cos(exp eˣ)`, `exp(x eˣ) eˣ (1 + x − exp eˣ) cos(exp eˣ)`, `exp(x eˣ) eˣ exp(eˣ)((1 + x) cos(exp eˣ) − exp(eˣ) sin(exp eˣ))`, `exp(exp eˣ) cos x + exp(eˣ exp eˣ) sin x` (N).
  2. `Uni.lx2Decide` (a188) **in 0.4 s instead of 3.6–5 s**: the tower `ℚ(i)(x)(v₁)(v₂)(T)` is coded by `COps.monomialF`, the operations of `COps.monomial` with a fast path when the denominators are `[1]` (`CField.monomialInF`, the same semantics, `CField.ofSemEq`), and the residue test is fraction-free (`lauResCodeChkF_sound`: `r′ ≠ 0` iff `V′ R η − V (2 R′ η + R η′) ≠ 0`, with an untrusted numerator/denominator proposal `ueND` checked by `g Q = P`). The four exponentials are still tried in every order; the cost was the arithmetic, not the search. `cos(x) tan(exp(eˣ))`, `sin(x) tan(exp(eˣ))`, `cos(x)/cos(exp(eˣ))` 0.4 s (before 3.7–4.7 s). **Equal degrees**: `θ` is transcendental over `C(x, v₁, v₂, T)` also when `s_θ`, `s_T` have the same degree in `v₂`, if `s_θ c_T − s_T c_θ ≠ 0` (`c` the coefficients at the top index of `s_T`; `lxCross_ne`): `cos(exp eˣ + x) tan(exp eˣ)`, `cos(x + exp eˣ)/cos(exp eˣ)`, `sin(exp eˣ + eˣ) tan(exp eˣ)`, `cos(2 exp eˣ) tan(exp eˣ + x)`, `eˣ exp(eˣ) cos(x + exp eˣ) tan(exp eˣ)` are N in 0.4–0.8 s (before: no answer).
  3. a184's two N answers without an independent argument now have one and are vectors: `cos(x)^(1/3)(sin²x + 8 sin x + 4)/(sin x + 2)²` (after a Hermite step, the residue divisor on `w³ = 1 − u²` is `(1 − [ζ])P`, `P = (3^(1/3), −2)` on `y² = x³ + 1`, of infinite order: reductions of orders 6 and 12 at 5 and 11) and `cos(x)^(1/3)/(2 + cos x)` (one eigencomponent is elementary — its residue points are flexes — the other, `r du/(3 + u²)` on `r⁶ = 1 − u²`, has its residue divisor `2([ζ²] − 1)P`, `P = (4^(−1/3), √−3/2)` on `B² = s³ − 1`, of infinite order: reductions of orders 7 and 13 at 31 and 43). r4000 with its constant (`11^(2/3)(5c² + 3c + 2)c^(53/3)/121`) is decided in 50–200 ms by a188's `a188FracPowEarly` already (main and this branch).

**Non-torsion by the group law modulo primes, with a proof, for residue divisors of any degree
in genus 1 (a192).** When a residue divisor `Γ` on `yⁿ = f` (genus 1, over a number field) has
degree in the thousands, the existing torsion oracles end with an exact principality test of
`t Γ` over the field — a linear system with `t · deg Γ` unknowns that cannot even be written
down. `Mixed/TorsNeg.lean` makes that last test modulo a prime too: `chainNegOK_sound` (if the
small relations `R_k` are principal, `Σ z_k R_k + D = N m` pointwise and the small divisor `D`
is not principal, then `N m` is not principal), `NegRed.principal_reduce` (a principal divisor
with integral points reduces, at a checked prime of good reduction, to a principal divisor; over
`ℤ_p[X][X]`), `not_principal_of_chainNeg`, and `torsDecideNT_spec`: two chain certificates (a185)
at primes `p ≠ q` bound a torsion order by `t = gcd(N_p p^e, N_q q^e)`, and a negative chain at a
third prime `ℓ` shows `t Γ̄ ≠ 0`, so no multiple of `Γ` is principal. `torsOracleNT_spec`: a
`TorsSpecN` oracle whatever the proposal. The certificates are proposed by
`Mixed/TorsNegProp.lean` (untrusted: on the reduced curve, `(n, deg f) = (2, 3)` or `(3, 2)`,
every class is a point, and the group law gives one relation of degree ≤ 3 per step of
double-and-add; `#E(𝔽_p)` divided down gives the order): no linear system of size above 4 is
solved anywhere. `Mixed/TorsBig.lean`: the class `TorsBig F` (an oracle with its proof; default
none, `torsBigNF` over `NF M`), `bigTblUntil`, `tblOnly_spec`, `torsSel_spec'`. In
`Mixed/SupFrontK2.lean` `superLogDecideR` asks `TorsBig.tors` first about the (reduced) residue
divisors and decides as soon as one is not torsion (`superLogDecideC` now looks for a
non-torsion component before giving up on a component without answer); the multiplicities of
all the components come from one table of coordinates of the residues (`mqsM`, `mqsM_eq`,
`superLogDecidePM_eq`). `Mixed/ConstPieceE.lean`: `supPtsE` (the cubic model `y² = f`, `deg f`
odd, over the field of the poles) tries `torsNegNF` before `torsSearch`. Decided now:
`∫ x y/(y + x) dx`, `y³ = −x³ + 2x² + 3x + 1` (degree-2314 divisor; not elementary),
`∫ dx/((x + 1)(y + x))`, `y³ = −3x³ − 2x² − 1` (field of degree 12; not elementary),
`∫ dx/((x + 2)(y + 1))`, `y² = 3x⁴ + 2x² − x + 3` (not elementary); statements
`superLogDecideR_spec`, `supPtsE_spec` unchanged.

**Non-Kummer `where` curves over a logarithm with poles carrying residues; eigen-terms whose character fails `HJ` (a193; `Mixed/NKProp193.lean`, `Mixed/FrontNKP193.lean`, `Mixed/EigRed193.lean`, `CLI/NK193.lean`, `CLI/Eig193.lean`; standard axioms, no Schanuel).**
(1) *`… where yⁿ + ∑ aᵢ yⁱ = 0` over a logarithm, poles with residues.* `a193NKText` replaces `a189NKText` and hands the same reading to `Curves.MT.Front.frontNKLogP`. Unverified code (`P193.nkProp`) expands the integrand at each place `(t₀, a)` above a rational root `a` of the denominator (`P(t, a)` of degree one in `t`) in the local parameter `t − t₀` and proposes the logarithmic part `c log(y − a)` (`c ∈ ℚ`) and the polar part `∑ eⱼ/(y − a)ʲ` (Hermite reduction at the place); the verified function subtracts whatever is proposed, `f − ∑ c U′/U − ∑ (Wn/Wd)′`, with `y′` from the Bezout identity (`MTower.nkSubC_spec`), and decides what is left by a189's checked route (`nkRChk`, `nk_iffTVR`, `elMWFR`). Since the subtracted part is elementary whatever was proposed, the answer is certified in both directions (`nkTry_sound`, `nkTry_valid`). When no proposal passes, the trace test (`nkTrace`, `nk_trace_nec`: the integrand reduced modulo the curve, checked; its trace not elementary one level down) answers "not elementary". **`frontNKLogP_sound`, `frontNKLogP_valid`**, over the line of the CLI `frontNKLineP_sound`, `frontNKLineP_valid`. `1/(x (y − 1)) where y³ + y = log x` is now **elementary**, `∫ = 3y²/2 + 3y + 4 log(y − 1)` (before: refused), likewise `1/(x (y − 1)(y − 2))`, `(y + 1)/(x y)`, `1/(x (y − 1)²)` (polar part `−4/(y − 1)`); `1/(y − 1)`, `1/(x² (y − 1))`, `x/(y − 1)`, `1/(y − 1)²` on the same curve are **not elementary** (before: refused). Not covered: poles at irrational roots of the denominator (`1/(x (y² − 2))`, refused), poles that are not simple in `t` (`1/(x log x (y − 1))`, refused), a top-level exponential.
(2) *Eigen-terms on `yⁿ = G(x)` whose character fails `HJ`.* With `d = gcd(n, j₁, …)` over the exponents present, `n′ = n/d` and `G = ρ^{n′} G₁` (proposed, checked as a polynomial identity), `v = y^d/ρ` satisfies `v^{n′} = G₁` and the sum lies in `Kc(x, v)`, over which `Kc(x, y)` is algebraic; `hasElementaryIntegral_isAlgebraic_iff` reduces the decision to a189's `eigSumDec_spec` on the reduced curve (**`EigU.eigRedDec_spec`**, **`Uni.uDecideEigRed_ok : UOK`**). Sums over several classes `gcd(j, n)`: a class decided elementary is split off (a183's `ES.exactSplit_ok`) and the rest decided the same way (**`Uni.uDecideEigMix_ok`**). `root(x²(x + 1)³, 6)²`, `… ^2 + …^4`, `…^3 + …^2`, `root(x²(x³ + 1)³, 6)²`, `root(x (x² + 1)², 4)²` are elementary — the theorem (`uDecideEigRed_ok`) is the decision; the line `antiderivative = …` printed with it is assembled by unverified code from `Uni.eigRedInfo` (not trusted) and no theorem covers it — and `root(x²(x + 1)³, 6) + …^3`, `root(x²(x³ + 1)³, 6)³` not elementary, in 0.05–0.15 s in every mode (before: no answer within 16 s in the default and `--total` modes, outside the class in `--ref`/`--nocert`). The route (`a193EigRedText`) runs before the chain only on a radicand that is not squarefree and only when `Uni.uDecideEigSum` declines, so sums over a squarefree radicand (`x^(1/4) + x^(1/3)`) keep the chain's answer and antiderivative. Not covered: `n′ ∣ deg G₁` after the reduction (`root(x²(x + 1)³(x + 2), 6)³`), poles outside the zeros of `G`, the antiderivative of a mixed-class sum, sums with two non-elementary classes.

**The n007 regression, a clock on the tower routes of `rtb`, and two cheap normalizations in the germ fields (a196; `Mixed/Read196.lean`, `CLI/Read196.lean`, standard axioms).**
(1) *n007* (survey174; the derivative of `eˣ/(√(eˣ + log x) + 1)`): a182's `PE.a182Kum?` sent every root over an exp/log tower in a denominator to `Uni.uDecideKumX`, whose first component check is `elM` on the part without the root; with two factors of the denominators containing the root (`(θ + 1)² θ`) that `elM` (Hermite reduction and residue check over the tower, sampled with `sample`) does not end, and `rtb`'s default mode called it synchronously in `Main.answer`, before the computations that have a clock — so the default mode, which answered E in 1.2 s at eb9fae4 (`towerText`), ran past its own 16 s by minutes. The fix: an untrusted gate `a196KumOK` (at most one distinct denominator factor contains a root) on `PE.a182Kum?` and `PE.a187Kum?` (every suite answer of the two routes kept); a182, a187 and the new route below run in `Main.answer` in their own thread for at most `RTB_MSK` = 3 s (the refusal after them is skipped and the time is taken from the 16 s when they overrun); and the inputs the gate turns away get the candidate of the tool's search in the tower (`towerProp`, untrusted) checked by `rtDecidePR` (`a196TwText`, elementary only, not with `--nocert`). n007: default E 0.9–2.5 s with its antiderivative, `--total` E 0.5–0.7 s, `--ref` E 0.5–1.7 s (at eb9fae4: E, no answer at 16 s, timeout, timeout).
(2) *`root(exp u, n) = exp(u/n)`* (`Uni.GE.rootExp_fv`: near a point where `u` is continuous with a real value; `realChk`, checked by the interval checker of a159) and (3) *two radicals of one order merged*, `root(A, n)^p root(B, n)^q = root(A/B, n)^p B^((p+q)/n)` for `n | p + q` (`Uni.GE.mrg_fv`, through the factors of a product with integer exponents, `fl`, `fv_fl`), with *the root of a product of `n`-th powers*, `root(∏ aᵢ^{n jᵢ}, n) = ∏ aᵢ^{jᵢ}` (`Uni.GE.rootProdRad_fv`), near a point where the factors named are positive reals: identities of the complex functions, so the input and its reading have an elementary integral together, each over the differential field of its own node functions (`Uni.GE.hei_rootExp`, `hei_mrg`, `hei_rootProdRad`, through a183's `hei_germ_eq'`, `hei_replU`). `a196Pre` reads the input so in every mode, at one rational point where all the checks pass (`goodChk` on the input and on each reading). Decided now in all four modes: w470 `√(exp(x(x²+2)))…` (E), w496 (N), w289 `sinh(x/2)^{-3/4} cosh(x/2)^{-5/4}` (E), r6002 `(tanh(15x+10)²)^{3/2} e^{15x+10}` (E); r6000 `sinh(3x+2)^{5/3}/cosh(3x+2)^{5/3}` E in the default and strict modes (`--ref` still outside the class). New vectors: 11 in `tests/integrals.txt`, 5 in `tests/proposal-only.txt` (n007 and four siblings).

**Orders of Jacobians from character sums: directed chain certificates in genus 4; radical curves
twisted by their leading coefficient (a191).** The chain certificate of a185 needs a multiple
`N_p` of the order of a class in `Jac(𝔽_p)`; its proposal, an index-calculus walk, finds one by a
collision after about `√(p^g)` smooth divisors and is capped at `p^g ≤ 2·10⁶`. In genus 4 the
primes at which the points of the divisor are rational are larger (`139`, `163` for the field of
`∛36` and `ζ₃`), so `-1/((x − 2)(2x⁵ − x⁴ − x³ + x² − 3x − 2)^{1/3})` and
`(−x² − 2x − 3)(−x⁶ − x⁵ + 3x⁴ + x³ + 3x² + 3x − 2)^{1/3}/(3x − 1)` (survey174 `g062`, `c020`) had no
answer in any mode. `Mixed/TorsChainZeta.lean` (untrusted, no theorem needed) computes the order
first: on `yⁿ = f`, `n ∈ {2, 3, 4}`, `gcd(n, deg f) = 1`, `deg f ≤ 6`, `p ≡ 1 (mod n)`, the
`L`-polynomial of each character is fixed by its first two coefficients (the character sums over
`𝔽_p` and `𝔽_{p²}`) and the functional equation, which gives one candidate for `#Jac(𝔽_p)` (a few
when a coefficient vanishes); then a *directed* chain, `O(log N)` steps each looking for a smooth
residual of `2D_i + E` with `E` a small divisor on the fibres of the points of `Γ`, writes `NΓ̄` as
an integer combination of small checked relations, and the candidate `N` is divided by its prime
factors as long as the test holds. The certificate goes to the same checker (`chainTestR`,
`torsOracleCh_spec`); `Mixed/TorsChainFast.lean` proves that the multiple
`t = gcd(N_p p^e, N_q q^e)` can be computed with `e = ⌊log₂ max(N_p, N_q)⌋ + 1` instead of
`N_p + N_q` (`gcd_mul_pow_trunc`, `tFast_eq`; with `N_p ≈ 10⁷` the old power had `10⁸` bits), and
`torsOracleKP_spec` (now in `TorsChainZeta`) keeps its statement. `g062` and `c020` are "not
elementary" in all four modes in 1.2–1.6 s and 4–5 s. Second, `Mixed/KumTwist191.lean`: on
`yⁿ = p(x)` with `n ∣ deg p` the places at infinity have ordinates `lc^{1/n} ζᵏ`, irrational when
the leading coefficient is not an `n`-th power, and the Möbius front end needed a number field
of degree 32 for `(2x² + 2x − 1)(3x⁴ − x³ − x² − 3x + 1)^{1/4}` (survey174 `g018`: four places at
infinity with residues `±c 3^{1/4} iᵏ`, a genuine torsion question in genus 3). An integrand
homogeneous in `y` is a constant multiple of the same expression in `y₁ = κy`, `κⁿ = lcⁿ⁻¹`, and
on `y₁ⁿ = lcⁿ⁻¹ p(x)` the places at infinity are rational over `ℚ(ζₙ)`: the field of `i` and a
root of `p` (degree 8) is enough. `rawSoundN_twist` proves the reading sound for any decider
(the realization is pushed into a finite extension whose constants contain `κ`, `MTower.exists_nf`;
`evRaw_wt`: `t(x, κy) = κ^w t(x, y)`), `Uni.uDecideTw191_ok` the decider (`rtb`: `a191TwText`, for
`n ∈ {3, 4}`, before the chain when the radicand has at least three terms, after it otherwise). `g018` is "not
elementary" in all four modes in 1.5–3 s (before: no answer in 16 s, refused by the budget in
`--ref`, > 25 s in `--nocert`), and so are `(x² + 1)(2x⁴ + x + 1)^{1/4}` and
`(x − 1)(3x⁴ + x² + 1)^{1/4}` (no answer before). All N vectors are checked independently in plain
Python (two reductions and a rank test; for the places at infinity after the change
`x = c + 1/u` at a root `c` of `p` modulo each prime, `tests/a191-checks.tsv`). Not done: `g040`
(`y⁴ = sextic`, two places at infinity: moving a root to infinity gives `v⁴ = u² f̃(u)`, a
radicand with a double factor, outside the squarefree framework of `PrincipalMulN`).

**A root of any order over a tower of exponentials and logarithms: the coefficient criterion along a rational branch (a190; continues a182 and a187; `Mixed/KumSeries.lean`, `Mixed/KumSeriesInf.lean`, `Mixed/KumTowerS.lean`, standard axioms).**
Setting of a182: a certified tower `ℚ(x) ⊂ … ⊂ Fₘ ⊂ Fₘ(t)`, `t = exp g` on top, `θⁿ = A(t)`, `A ∈ Fₘ[t]` squarefree of positive degree, a component `B θʲ/(tᵏ Aˡ)`, `j ≥ 1`. When `θ` has a branch rational over `Fₘ` — over `t = 0` when `A(0)` is a nonzero rational times an `n`-th power in `Fₘ` (the "kernel branch" of `krDecideC`), over `t = ∞` when `n ∣ deg A` and the leading coefficient is (after `τ = 1/t`, `θ₁ = θ τ^{deg A/n}`: the case `gcd(n, deg A) ≠ 1`) — the field `Fₘ(t, θ)` embeds in `Fₘ((t))` (resp. `Fₘ((τ))`), where the derivation is **diagonal** on the coefficients: `(∑ a_q t^q)′ = ∑ (a_q′ + q g′ a_q) t^q`. A logarithmic derivative `u′/u`, `u = t^r w (1 + E)`, has coefficients of index `q ≠ 0` of the same form (`LaurentSeries.coeff_logDeriv_tw`, a truncated logarithm of `1 + E`), so by Liouville an elementary integral forces, for every `q ≠ 0`, a solution `V ∈ Fₘ` of `V′ + q g′ V = f_q`, `f_q` the coefficient of `t^q` in the expansion (`SuperData.coeff_liouville_zero`, `coeff_criterion`; the Liouville data lifted to a realization of the tower over all the constants of the elementary extension, `kr_lift`, where the solver's answer holds as well). The checker `krSer` (`MTower.krSer_correct`, at `t = ∞` `krSerInf`, `krSerInf_correct`) takes an untrusted truncated branch `P` with `A ≡ κ Pⁿ`, an expansion `R` with `R Aˡ ≡ B Pʲ` modulo `t^{K+1}`, and an index whose equation has no solution one level down (the tower's Risch solver `rdeOKFr`, reduced right-hand side); every `true` proves "not elementary", for every certificate. No torsion oracle, no condition on `gcd(n, deg A)`, `gcd(j, n)` or the kernels; the criterion is necessary, not sufficient, so the route only answers N. The decider `Uni.uDecideKumSX` (`uDecideKumSX_spec`, the shape of `uDecideS_spec`; after `w = x^(1/k)`: `uDecideKumSR_spec`) refutes one component `j ≥ 1` (the components decouple, `kl_componentsW`). In `rtb` (`PE.a190Kum?`, the four modes, after `PE.a187Kum?` under the same gate, for inputs with a logarithm or an exponential of an exponential; late, for a root in a numerator): `√(eˣ + log²x)`, `1/√(eˣ + log²x)`, `1/∛(eˣ + log³x)`, `1/√(e^{2x} + eˣ + log x)`, `1/√(eˣ + (log log x)²)` and ten more (15 new vectors) are N in 0.35–2.5 s (before: no answer). Also a reading: two radicals of the same order with different radicands merged into one (`PE.a190RootMerge`, `root(a, n) root(b, n) = root(a b, n)`, a179's `rootMul_rv`), which decides survey174's `n025` `√(eˣ + 1) √(log x + 1)` and two neighbours (N, 0.2–0.5 s; 3 new vectors).
Not done: `g017` (the criterion is vacuous there: `A(0) = 1`, all coefficient equations solvable; it needs Bronstein's exponential case over a curve whose base is a tower); `1/(eˣ + log x)^{7/3}`, `1/(eˣ + log log x)^{4/3}`, `(e^{3x} + x)/(e^{2x} + eˣ + log x)^{5/3}` (no rational branch: these need a187's `krCert` proposer for poles of order ≥ 3, `deg A ≥ 2` or three levels); positive answers in the kernel branch (the criterion cannot prove E).

**`where` curves `P(y) = c eˣ` over `ℚ`, read in the variable `u = y` (a197; `Mixed/ExpCurve197.lean`, `CLI/EC197.lean`; standard axioms, no Schanuel).**
`a197ExpCurvePre` (in `Main.answer`, before every mode, after `a179WherePre` and only when that reading declines) reads `f(x, eˣ, y) where P(y) = c eˣ` — the equation a polynomial of degree at least 2 in `y` with rational coefficients except the constant one `q₀ + k eˣ`, `k ≠ 0`, so that `pc(y) = eˣ` with `pc ∈ ℚ[y]`; the integrand rational in `x`, `exp(j x)` (`j` a small nonzero integer) and `y` — as the integral in `u = y`: on the curve `eˣ = pc(y)`, `x = log(pc(y)) + constant` and `dx = pc′(u)/pc(u) du`, so the integrand becomes `g(u) · pc′(u)/pc(u)` with `g` the integrand under `x ↦ log(m pc(u))`, `exp(j x) ↦ pc(u)ʲ`, `y ↦ u` (`m` clears the denominators; `u` is written `x`), printed, parsed back (a sanity guard) and answered by the mode as an ordinary input, with its antiderivative in `u`. **`Uni.EC197.ecSpec`**: for every decider proved `UOK`, its answer on `g · (d/p)` (`d`, `p` polynomial expressions of `m pc′`, `m pc`, the only node `log(a)`, `a` of value `m pc(u)`; the tree checked by `ecOK`, the node put back by `zsum_spec` when `g` has none) is the decision for `g` at `u = y`, `log(a) = x`, i.e. for the input, for every root `y` of `pc(y) = t`, `t′ = t ≠ 0`, in every differential field generated over its constants by `x`, `t` and `y`: the derivation `φ d/dx` with `φ = pc′(y)/pc(y) = 1/y′` (`Differential.rescale`) gives `y` the derivative 1 and makes `x` a logarithm of `m pc(y)`, the field is the same, and `hasElementaryIntegral_rescale_iff` transfers the decision. `exp(x)/(x (5y⁴ + 1)) − y/x² where y⁵ + y = eˣ` is **elementary** (`∫ = y/x`, printed `u/log(u + u⁵)`), likewise `y`, `y²`, `1/(y² − 1)`, `eˣ/(3(y² − 1))` on `y³ − 3y = eˣ`, `y where y⁴ + y = eˣ`, `y eˣ where y³ + y + 1 = 2eˣ`; `x/y²`, `x/(y − 1)`, `eˣ/(x (3y² − 3))` on `y³ − 3y = eˣ` and `x y where y³ + y = eˣ` are **not elementary** — 0.04–0.14 s in the four modes (before: refused at once). These curves are not in the class of `nk_decidesTEV`/`nk_decidesTRE`: `nkShape0` asks for a single place above `t = 0`, which for coefficients constant in `t` holds only for `P = yⁿ`. Not covered: a coefficient `c` not constant (`y³ + y² = x² eˣ`), `eˣ` in a coefficient of a positive power of `y` (`y³ − y eˣ = x`), other functions of `x` in the integrand (`log x`), an exponential over a curve in `x` and `y` (`x y + y³ = x² + 1` with `eˣ` in the integrand; `integrateExpCurve` has no front end).

* **Fractional powers of hyperbolic functions and of `α sin θ + β cos θ` (a199)** (`Mixed/FracPowGen.lean`, standard axioms; routes `a199FracPowText` in `a199Late`, after `a183Late` at the end of the reference chain, and `a199FracPowEarly` before the chain).
  1. `Uni.fracPowGen_spec` (`fracPowGG_spec`): a184's graded reading (`TrigFracPow`) for any pair `S′ = a C`, `C′ = −μ a S`, `μ S² + C² = c` (`μ = ±1`, `c ≠ 0` rational): `sinh(a x + b)`, `cosh(a x + b)` (`μ = −1`, `c = 1`) and `α sin θ + β cos θ`, `α cos θ − β sin θ` (`μ = 1`, `c = α² + β²`). In `u = S` (or `C`), with `r` a root of order `q` of the complementary function `V` (`r^(2q) = c_b − μ u²`, the radicand of a184 made a parameter of `gradG`), the integrand is `σ⁻¹ g(u) r^(j − q)` and is decided by a184's `fracPowUD` (Chebyshev's binomials included); the field of the expression is that of the reading with `r` and `σ x` adjoined, `σ x` an arctangent of `U/V` when `μ = 1` and a logarithm of `U + V` when `μ = −1` (`δ(U + V) = (U + V)/V` for `δ = (σ V)⁻¹ d/dx`), two steps of `subG_spec` under the rescaled derivation, as in a184.
  2. CLI (untrusted readings, checked at sample points): the parser's `sinh`, `cosh`, `tanh`, … (written with `exp`) read in the atoms `S = sinh θ`, `C = cosh θ` (`PE.a199HypTE`, `exp(kθ) ± exp(−kθ)` by the addition formulas); a radicand `α sin θ + β cos θ` (`α β ≠ 0`) read as `S` of a scaled pair, else `sin θ`, `cos θ` themselves (`PE.a199ScTE`); a root of a monomial `c S^i C^j` written `root(c) root(S)^i root(C)^j` (`root(tanh, n) = root(sinh, n)/root(cosh, n)`) and the roots of one atom brought to one order; the reading written back and compared with the input at the sample points where `S`, `C` are positive (`a199Guard`). `a199FracPowEarly`: before the chain for a hyperbolic reading with a radical of order ≥ 3 (w281 `sinh(x/2)² cosh(x/2)^(3/5)`: no answer at 16 s / 25 s before).
  Decided now in all four modes (0.1–4.3 s): r6001 `tanh(3x+2)^(5/2)` and `sinh^(5/2)/cosh^(5/2)` (E; before: no answer / outside), r6000 in `--ref`/`--nocert` (E), `tanh(x)^(1/3)`, `coth(x)^(1/3)`, `tanh^(1/3) cosh²`, `sinh^(3/4) cosh^(5/4)` in `--ref`/`--nocert` (E); w279, w280, w281, w282, w284 and siblings (N, Chebyshev); w312 `(sin x + cos x)^(1/3)`, `(sin x − cos x)^(1/3)`, `(2 sin x − cos x)^(2/5)` (N); r4001 `3√2 ∛3 √(sin(7x+5)) tan(7x+5)^(4/3)` and r4002 `3 ∛2 √3 sin(7x+5)^(1/3) tan(7x+5)^(3/2)` — **N** (`sin^(11/6) cos^(−4/3)`, `sin^(11/6) cos^(−3/2)`: Chebyshev; survey194's label E, from Rubi, is wrong). 25 vectors (`# a199`).
  Not covered: r4000 `1/(√(3 tan(7x+5) + 2) tan(7x+5)^(1/3))` (a radicand `3 tan + 2` that is not a monomial in `S`, `C`: two radicals of different radicands in `u = tan`, genus ≥ 1); exponentials of different linear arguments beside the hyperbolic functions; multiples `kθ` of the argument in the scaled trigonometric reading.

**`where` curves `log x = Q(y)` read in `y`; a radical `where` curve on the eigenfunction deciders; clocks on the curve front end and budgets on the reference function (a202; `Mixed/Where202.lean`, `CLI/Where202.lean`, standard axioms).**
(1) *A curve `c log x = F(y)`* (`y³ + y = log x`, `y³ − 3y = log x`, `y⁴ + y = log x`, `y³ + 2y = 2 log x`): the field `Kc(x, log x, y)` is `Kc(y, x)` with `x = exp(Q(y))`, `Q = F/c`. With `φ = x Q′(y)` (`φ y′ = 1`), `f` has an elementary integral for `d/dx` iff `φ f` has one for `φ d/dx` (`hasElementaryIntegral_rescale_iff`), for which `y` is the variable and `x` the exponential of `Q(y)`: the integrand is read as the expression `f(exp(Q(u)), u, Q(u)) · exp(Q(u)) Q′(u)` (`Uni.LS202.lsRead`; `x ↦ exp(Q(u))`, `y ↦ u`, `log x ↦ Q(u)`), and any decider correct for every realization of the expressions (`UCorrect`) decides the input on the curve, in every differential field generated over its constants by `x`, a logarithm `t` of `x` and `y` with `Q(y) = t` (**`Uni.LS202.lsDecideD_spec`**). The reading covers every place of the curve at once — the poles over a number field (`1/(x(y² − 2))`, E) and at places where `P(t, a)` is not linear in `t` (`1/(x log x (y − 1))`, E) are those of an exponential tower over `ℚ(u)`, decided by the reference function (`refTextE`). `a202NKText` runs a193's `a193NKText` first and reads the curve so when a193 refuses. Newly decided in all four modes: survey194's w035 (E), w018 (E, 9–10 s: a193's refusal takes 8 s first), `1/(x(y² − 2))`, `1/(x log x (y − 1))` (both refused by a193); w026, w029, w030, w083 (N), w034, w091 (N) were already decided by the routes merged since survey194.
(2) *`y³ where y⁶ = x²(x + 1)³`* (a193's report, item 7: over 60 s in every mode, the 16 s limit not firing): `Main.answer` called the curve front end (`algTextR` → `algText` → `algDecide` → `autoIntBasis`, an integral basis over number fields, sampled with `sample`) synchronously, before every clocked computation. Now (i) `a202RadEigText` reads a radical `where` curve `yⁿ = G` with `G` not squarefree as `y = root(G, n)` and decides it by a193's eigenfunction deciders (`Uni.radDecideD_spec` with `Uni.uDecideEigRed_correct`, `Uni.uDecideEigMix_correct`), before `algTextR`: the input is E with its antiderivative in 0.1 s in all four modes, and so are `y²`, `y⁴`, `y³ + y²` on that curve and `x y³ where y⁶ = x²(x³ + 1)³` (E), `y³` there (N); (ii) the `where` routes (a193, a202, `algTextR`) run in their own thread for at most 16 s in the default and strict modes, and for at most `RTB_MSR` (15 s) with `--ref`/`--nocert` on a radical curve whose radicand is not squarefree (`a202RadWhereGate`): `y`, `y³/(x + 2)` on the same curve and `y³ where y⁶ = x²(x + 1)³(x + 2)` now refuse at 16 s / 15 s instead of running on.
(3) *n007's siblings with `--ref`/`--nocert`* (`x/(θ + 1)`, `1/(θ + 2)`, `log x/(θ − 1)`, `eˣ/(θ + 1)²`, `1/((θ + 1)θ)`, `θ = √(eˣ + log x)`, and n007 itself with `--nocert`): the time goes to the library's `towerSearch`, whose proposal `sqrtTower` runs `frontSqrtSum → elM` (Hermite reduction over the tower, coefficients growing without end). `elM` and `towerSearch` are untouched: `rtb --ref`/`--nocert` run the reference function on one root over a tower of at least two exponentials and logarithms (`a202TowerGate`) in its own thread for at most `RTB_MSR` = 15 s, then refuse (`no answer within the budget …`); on the 211 suite vectors of that shape the reference function takes at most 6.7 s. Not decided.

**A curve over ℚ with one logarithm or exponential on top: the curve Risch solver clears denominators by a checked lcm (a201; `Mixed/CurveRdeCs.lean`, standard axioms).** survey194's cause 6 — w379 `log(x + √(x²+1))/√(x³+1)`, w395 `log x · ∛(x³+1)`, w397 `log(x³+1)/∛(x³+1)`, w398 `e^{∛(x³+1)}` — is the class of `elM_decides_any`, and every mode already sent these inputs to it (`Uni.runRadTower` → `frontOKcF` / `frontIntegrate` → `certC`, `elMW`). Sampled with `sample`, all the time went into the parametric Risch solver on the curve (`curveRde`, `curveRdeL`, `curveRdeG`): it clears the denominators of its columns by their *product* (`scaledWs`), whose degree on `y³ = x³ + 1` runs into the hundreds — the tower certificate of `log x` alone (`z′ = β/x` on the curve) took 34 s interpreted. `Mixed/CurveRdeFast.lean` already had the lcm version (`scaledWsLcm`, unused). New: `CPoly.nullBasis_congr` (the elimination of `nullBasis` depends only on the linear relations of its vectors: the same independent prefix set and, by independence, the same unique coefficients), `Curves.flat_rel` (the Kronecker flattening keeps the relations of the bivariate numerators), `Curves.sameRel_cols` (product- and lcm-scaled columns differ by the non-zero factor `P/L`), hence **`Curves.curveRdeG_eq_fastG`: the two solvers are equal functions**, and the `@[csimp]` lemmas `curveRdeG_eq_curveRdeFastG`, `curveRdeL_eq_curveRdeFastL`, `curveRde_eq_curveRdeF` make the lcm solver the compiled code of the three, imported by `Mixed/MTAlg.lean` (one import line; `rtb` rebuild 58 min on the Mac). No theorem and no answer changes, only the time: the four inputs are now **not elementary in all four modes** (2–8 s at load 15; before: no answer at 16 s, `--ref`/`--nocert` past 25 s), with `log x/∛(x³+1)`, `log x · (x³+1)^{2/3}`, `e^{∛(x³+1)}/x` (same), and `log x √(x³+1)`, `e^{√(x³+1)}` 1.1 → 0.3 s. What remains of the time is `nullBasis` itself (dense elimination, `linSolve` re-run from scratch for each column; an incremental echelon form measured 10× faster on the same system, interpreted, not done) and, for the elementary `x² e^{∛(x³+1)}/(x³+1)^{2/3}` (`--total`, `--ref`, `--nocert`: still no answer), the algebraic integration over the curve (`decideTotal`, factoring in `irredQF`). Not done: w375, r5000, r5002 (an arctangent or arcsine as a logarithm over `ℚ(i)`, or a primitive level that is not a logarithmic derivative, on a curve that is not a conic: see the notes). Elsewhere the change is only faster: run interleaved, old and new binary on the 1690 suite vectors with a radical and an exponential or logarithm, none slower by more than 0.35 s, 14 (default) and 23 (`--total`) faster by more than 1 s (`log x · log(x² + √(x⁴+4))` 5.2 → 0.5 s); in `--total` five elementary inputs now get their certified antiderivative within its clock, and in the default mode three not-elementary inputs (`eˣ √(x+1) √(x+2)`) are now first answered by the certified route after a change of variable. New vectors: 9 in `tests/integrals.txt` (7 N, 2 E).

**Non-torsion by Cantor chains modulo primes in genus ≥ 2, before the order search (a200;
`Mixed/TorsCantor.lean`).** On `y² = f`, `deg f` odd and at least 5, a residue divisor whose
reductions have orders in the hundreds of thousands made the front end's order search (bound 80)
run out: `1/((x − 1)√f)`, `(x + 2)/((x − 2)√f)` with `deg f` = 9, 11 (survey194, cause 5) gave
no answer in 16 s. a192's certificate shape (`torsDecideH_spec`: multiples `N_p`, `N_q` of the
orders modulo two primes bound a torsion order by `t = gcd(N_p p^e, N_q q^e)`, and `t Γ̄ ≠ 0`
modulo a third prime excludes it) is now filled by a111's Cantor-chain checker
(`MC.chain_pos`, `MC.chain_neg`) instead of point relations: `prinTestR_of_cantor` (a chain
ending in a constant: `N Γ̄` principal), `not_principal_of_cantor` (a chain for `t` ending in a
pair of degree in `[1, deg f)`: `t Γ` not principal over `K`, through
`NegRed.principal_reduce`), `decideMC_spec`, and the oracle `torsOracleMC` with
`torsOracleMC_spec : TorsSpecN` (whatever the proposal; the points of multiplicity 0 that the
front end passes are dropped). `O(log N)` checked steps per chain, so the cost does not grow
with the order. The proposal (untrusted) computes the orders by baby-step giant-step over the
Hasse–Weil interval (width at most `1.1 · 10⁹`, primes below 400, at most 8 candidates, primes
modulo which `f` has no root first) and runs each certificate through the checker before
returning it. `supPtsFrontMC` (the cyclotomic front end over `ℚ[θ]/(M)` with this oracle only),
`kumSupPtsCC_spec`, `rawSoundN_certMC`, `Uni.uDecideMC_spec`, `Uni.uDecideMC_ok` (the field of
the poles and their ordinates by `KS.cycField`, only when the poles outside the branch points
are rational). In `CLI/Parse.lean`, `a200MuText` comes first in the early chain of `refText`
(every mode): a109/a111's `Uni.uDecideSHMu` (residues on one line over `ℚ`, already proved but
not reachable for `x`-inputs before), then `Uni.uDecideMC`; only *not elementary* is reported.
Decided now in all four modes in 0.5–3 s: w235, w236, w239, w245, w249 and
`1/(x(x − 1)√(x⁹ + 2x + 5))` (field of degree 4).

**Sines and cosines of polynomials in a logarithm; tangents beside stacked exponentials** (a198).
When every argument of a sine, cosine or tangent is a polynomial in the one logarithm
`L = log(c xᵏ)` of the expression and the integrand is `x⁻¹` times an expression in `L` and those
functions (`tan(3 log(5x⁷) + 2)⁵/x`, `log x tan(log x)²/x`), `rtb` reads it with the variable
`u = L/k` (`u′ = 1/x`) and decides it with the single-argument trigonometric decider `tDecide`
over `Kc(u, S, C)`: `Uni.tDecideLX` (`Mixed/TrigLogVar.lean`) proves the reading in function
semantics: the derivation `x d/dx` (`hasElementaryIntegral_rescale_iff`), `x` an exponential step
over the field of `u` (`hei_iff_steps`), the values `e = ẽ(u)·xⁿ` (`lxTr_val`, `lxTrT_val`)
(`tDecideLX_spec`, `tDecideLXt_spec`). Before, the readings over `ℚ(i)(x)(x^i)` that the chain
tried first took more than 40 s from `tan(log x)³/x` on. a188's residue criterion at a constant
pole of `θ = exp(i s)` now also accepts a fourth exponential `T` with a real part
(`exp(exp(exp x)) tan x`, `exp(exp(exp x))/(1 + sin x)`): `Uni.lx2DecideR`
(`Mixed/LaurentExp2R.lean`; `T` transcendental by `hom_exp2Base_gen` with the group
`ℤ q_T′ + iℚ[x, v₁, v₂]`, `θ` over it by `kappa_zero_SQ3`; `lx2DecideR_ok`), "not elementary"
only, tried on an input that the other routes leave undecided. CLI: `CLI/Trig198.lean`
(`a198LogTrigText` before the other routes in every mode, at most 4 s; `a198LauExp2RText` last).

**The curve Risch solvers by an incremental `nullBasis` and a low lcm `@[csimp]` (a204; `Mixed/NullBasisInc.lean`, `Mixed/CurveRdeLow.lean`, standard axioms).**

After a201's lcm scaling, the remaining time of the curve Risch solver was in `CPoly.nullBasis`. Its `nsStep` re-runs `linSolve` on all the independent columns found so far for every new column.

`CPoly.nullBasisInc` keeps the state of `nsStep` together with an echelon form of the independent columns: rows with pivot positions, plus the combination of the columns that gives each row. Each new column is reduced once. A zero rest gives the solution, and the step records exactly the relation `nsStep` records. A non-zero rest becomes a new row.

The proof (`CPoly.Inc.incStep_spec`) rests on one invariant: a combination of the independent columns that vanishes at every pivot position is zero. With it:

* a zero rest gives a solution, and it is `linSolve`'s, unique by independence as in `nullBasis_congr`;
* a non-zero rest means there is no solution.

Hence **`CPoly.nullBasis_eq_inc : nullBasis vs = nullBasisInc vs`** and `@[csimp] nullBasis_eq_nullBasisInc`.

`Mixed/CurveRdeLow.lean` repeats a201's lcm argument directly on `curveRde`, using only `CurveRdeSound`, under the namespaces `CPoly.Low`/`Curves.Low`. It gives **`Curves.Low.curveRde_eq_lcm : curveRde = curveRdeLcm`** and `@[csimp] curveRde_eq_curveRdeLcm`.

Both are imported by `Mixed/CurveRdeComplete.lean`, with one import line. That is the lowest common ancestor of `CurveRdeG`, `CurveRdeFast`, `LogCurveDecide`, `LTExact`, `ExpCurveDecide` and the curve lifts. So all of them now run the incremental elimination, and the `curveRde` callers among them run the lcm columns (`rtb` rebuild 52 min on the Mac). No theorem and no answer changes, only the time.

Times, before → after, at Mac load 12–16:

| input | before | after |
|---|---|---|
| w397 `log(x³+1)/∛(x³+1)` | 6.4–6.6 s | 1.1–1.5 s |
| w395 `log x · ∛(x³+1)` | 3.6–3.8 s | 0.6–1.0 s |
| `log x/∛(x³+1)` | 4.5–4.9 s | 0.8–1.2 s |
| `log x · (x³+1)^{2/3}` | 4.6–4.9 s | 0.7–0.8 s |
| w398 `e^{∛(x³+1)}` | 1.9–2.0 s | 0.3–0.4 s |
| `e^{∛(x³+1)}/x` | 2.0–2.2 s | 0.3 s |
| `log(x² + 1)·∛(x³+1)` | 6.7–7.1 s | 1.6–1.8 s |

The elementary `x² e^{∛(x³+1)}/(x³+1)^{2/3}` still has no answer in `--total`, `--ref` and `--nocert`. Its time is not in a Risch solver but in the algebraic integration on the curve (`elMW → decideTotal → … → certAtAuto → puiseuxAt`, Puiseux expansions over a number field); see the notes.

New vectors: 8 in `tests/integrals.txt` (5 N, 3 E).

**An arctangent as the primitive level on top of a radical curve (a205; `Mixed/MTAtan.lean`, `Mixed/AtanKum.lean`, standard axioms).** In `elM` a primitive level `.prim η` had to be a logarithm (`MixHyp.log`: `η = v′/v`), and an arctangent over a curve over ℚ never is one (its residues are conjugate imaginary). New: the arctangent as the **top** level of a tower over the curve. `certAtan` = `certC` plus `atanLevel` (checked on codes: `η (1 + b²) = b′` for the code `b` of the argument, `1 + b² ≠ 0`, and `η` not a derivative on the curve by `paramLimC`); `MTower.atan_tr_nd`: the level is transcendental and `η` has no antiderivative below; `MTower.isElementary_atan`: the field is elementary over the curve over any constants containing `ι² = −1`, through `(2ι t)′ = logDeriv((1 + ιb)/(1 − ιb))`; **`MTower.elM_step_atan`** (the step of `elM_step_prim` at an arctangent level over an algebraically closed field of constants) and **`Curves.MT.elMA_decides_any`**, **`elMA_sound`** (any constants, lifted to the algebraic closure as `MTFinal`): `elM` decides the tower `C(x, y)(atan u)`, both answers. Front end: `Uni.atanKumRun` reads an expression with one root `ⁿ√p(x)` (Kummer curve, `kumC`) and one arctangent `atan u` (`toEEa`, with its value lemma `toEEa_val`), `Uni.atanKumRun_ok : UOK`; `atanKumA` also after `w = root(x, k)` (`uDecideRtG_spec`), **`Uni.atanKumA_ok`**. CLI (`a205AtanText`, `Main.lean`): on an input refused in any mode ("unsupported" / "outside the class"), under a size gate (`a205Gate`: `n ≤ 3`, `deg p ≤ 4`; with roots of `x` only `√p`, `deg p ≤ 3`), in its own thread for at most 12 s (`RTB_MSA`). Newly decided in all four modes: `atan(√x)·√(x³+1)`, `atan(√x)/√(x³+1)`, `atan(√x)/√(x³+2)`, `atan(√x)(x²+1)/√(x³+x+1)` (N, 1–4 s; new vectors), `atan(x)/∛(x³+1)`, `atan(x+1)/∛(x³+1)`, `atan(x)·(x³+1)^{2/3}`, `atan(x)/∛(x³+3)`, `atan(x)²/∛(x³−x+1)`, `atan(3x)/∛(x³−2)` (N, 6–8 s at load 12: three calls of the curve Risch solver, `nullBasis`; not vectors). Not done: w375 (three roots of `1 − x` of orders 2, 3, 6 to be merged on one curve, besides `√x`), r5000 and `e^{atan x}/√(x³+1)` (an exponential *over* the arctangent level: the Risch equation over that level, `prdePrimC`'s logarithmic potential with a non-rational constant), r5002 (a root of the arcsine level itself, over `√3`).

**A root of `x` as the variable (a206; `Mixed/PowVar206.lean`, `CLI/Read206.lean`, standard axioms).**
An algebraic input whose nodes are all roots, with roots `x^{1/n}` of `x` alone beside other roots whose radicands contain `x` (survey194 o015 `x^{1/3}/(1 − 3x^{3/2})^{1/6}`: a tower of two radicals over `ℚ(x)`), is read in `t = x^{1/L}`, `L` the least common multiple of the orders (`L ≤ 24`): `x = t^L`, `dx = L t^{L−1} dt`, each `x^{1/n}` becomes `t^{L/n}`, and the reading has one radical fewer (o015: `6 t⁷ (1 − 3t⁹)^{−1/6}`, one radical over `ℚ(t)`). The theorem `Uni.PW.hei_powRead`: near a positive real `t₀` where `goodChk` passes on the input with `x` replaced by `t^L` and on the reading, `∫ f(x) dx` has an elementary integral at `t₀^L` iff `∫ g(t) dt` has one at `t₀`, each over the differential field of the germs of its own node functions. It is proved through the germ map of `y ↦ y^L` (`pwM`, a ring map of meromorphic germs with `(pwM a)′ = L y^{L−1} pwM a′`), one root step `ρ₀ = z (u/w)^{1/L}` with `ρ₀^L = x` adjoined to the germ field (`hei_rootStep`, after `hei_DS_of_expPolySteps`), and the rescaled derivation (`hei_map_rescaled`). `a206Pre` applies the reading in `Main.answer` after a196's, in every mode; the read expression is printed, parsed back, checked against the tree (`peGuard`) and against `L t^{L−1} f(t^L)` at positive sample points. o015: N in 0.2 s (default, `--total`) and 0.07 s (`--ref`, `--nocert`), where it was no answer at 16 s and a timeout at 25 s. Chebyshev binomials `x^a (c + d x^b)^p` with `a`, `b` fractional of different denominators: the three N vectors that timed out are decided, and the E vectors are often faster (`x^{1/2}(1 + x^{3/4})^{1/3}`: 2.6 s to 0.09 s in the default mode). New vectors: 7 in `tests/integrals.txt` (3 N, 4 E). Not done: the constant radicals of r1300–r1302 (see notes).

**Non-torsion by relations among rational points modulo primes on `yⁿ = f`: cube roots,
Weierstrass chains, quadratic poles (a207; `Mixed/TorsIndex.lean`).** a200's Cantor chains are
for square roots with rational poles. On `∛f` (`1/((x − 1)∛(x⁷ + x + 3))`, genus 6;
`x/((x + 2)∛(x⁸ + 2x + 1))`, genus 7), on square roots whose chains meet the Weierstrass points
(`x/((x + 1)(x − 2)√(x¹¹ + 3))`, `1/((x + 1)(x − 3)√(x¹¹ + x² + 2))`) and on square roots with a
pair of conjugate quadratic poles (`1/((x² − 3)√(x⁹ + x + 1))`, field of degree 8) the front end
ran out of budget. a192's non-torsion decision (`torsDecideNT`: chain certificates — relations
`R_k` among rational points of the reduced curve, each checked principal, with `∑ z_k R_k = N Γ̄`
— for multiples of the orders modulo two primes, and `t Γ̄` not principal modulo a third prime)
now gets its certificates from **index calculus** (untrusted): functions `a(x) + b(x) y` through
random rational points whose other zeros are all rational, and the fibres `x − a`, give about as
many relations as points; fraction-free elimination over `ℤ` gives `N` and the `z_k`. The
Weierstrass points are simply left out of the point set. `torsDecideNTF_spec` (`t` by `tFast`),
`torsOracleNTF_spec : TorsSpecN` (whatever the proposal), `torsIdxNF_spec` (over a number field,
the reductions by `nfRedAt`), `supPtsFrontI_specI` (the cyclotomic front end with this oracle
only), `kumSupPtsCI_spec`, `rawSoundN_certI`, `Uni.uDecideIdx_spec`, `Uni.uDecideIdx_ok`: one
radical `ⁿ√f`, `n ∈ {2, 3, 4}`, `gcd(n, deg f) = 1`, genus ≥ 2; the field of the poles and their
ordinates by `KS.cycField`, for `n = 2` and `deg f ≥ 9` also one pair of irrational poles when
that field has degree at most 8. With rational poles only, the route is tried while a bound for the
degree of that field, computed before the field is built (`φ(n)` times `n` for each ordinate that is not
an `n`-th power), is at most 12: on `ℚ(ζ₃, ∛2, ∛(17/32))` (degree 18, an old vector of the suite with
a cube root and a rational term) the irreducibility proofs did not end, and `--ref`/`--nocert` hung.
In `CLI/Parse.lean`, `a207IdxText` comes right after `a200MuText` in the early
chain of `refText` (every mode); only *not elementary* is reported. Decided now in every mode in
1–4 s (s. `notes/torsion-plan.md`, a207); `1/(x ∜(x⁷ + 2x + 5))` (genus 9) only in `--ref` and
`--nocert` (23–27 s).

**`where` curves read in `u = y` beyond `P(y) = c eˣ`; quadratics with a leading `q xʲ`; the reading of `log x = Q(y)` first (a215; `Mixed/ExpCurve215.lean`, `CLI/EC215.lean`, `Main.lean`; standard axioms, no Schanuel).**
(1) *A curve linear in `eˣ` with coefficients in `ℚ[y]`*, `A(y) + eˣ B(y) = 0` (`y³ + eˣ y = 1`, `y³ + eˣ y² = 2`, `y³ + (y² + 1) eˣ = 1`; survey208 cause 1): on the curve `eˣ = N(y)/M(y)` (`N = −A`, `M = B`, coprime: a Bézout certificate `αN + βM = 1` is checked, so `M(y) ≠ 0`), `x = log(N(y)/M(y))` up to a constant and `W(y) y′ = N(y) M(y)` with `W = N′M − N M′`. `a215ExpCurvePre` (in `Main.answer`, before every mode, after `a179WherePre` and `a197ExpCurvePre` and only when both decline) prints `g(u) · W(u)/(N(u) M(u))`, `g` the integrand with `x ↦ log(N/M)`, `exp(j x) ↦ (N/M)ʲ`, `y ↦ u`, parses it back and checks the tree by `Uni.EC215.ecrOK`; **`Uni.EC215.ecrSpec`**: the answer of a decider proved `UOK` on it is the decision for the input, for every root `y` of the curve in every differential field generated over its constants by `x`, `eˣ`, `y`.
(2) *An integrand with further nodes* (`log x`, `1/log x`, `e^{x²}`, `e^{eˣ}`, `√(y² + 1)` on these curves and on a197's `P(y) = c eˣ + d`; survey208 cause 4): the other logarithms, exponentials, roots and arctangents keep their place with their arguments read in `u` (`log x ↦ log(log(N/M))`). The clauses of `UE.Realizes` are homogeneous in the derivation (`Uni.EC215.realizes_rescale`), so a realization of the nodes for `d/dx` is one for `(1/y′) d/dx`; **`Uni.EC215.ecrSpecN`** (checker `ecrOKN`): the answer of a `UOK` decider is the decision for the value of `g`, for every realization of the nodes of the read integrand (the node `log(N/M)` is then `x` up to a constant) in every field generated by `y` and their values.
(3) *A curve `A(y) + x B(y) = 0` (`x` a rational function of `y`) with an integrand that has logarithms, exponentials or arctangents* (`exp(x)*y where y^3 + x*y = 1`; without such a node the curve integrator already decides, `linDecide_spec`): `x = N(u)/M(u)`, `dx = W/M² du`; `a215XCurvePre`, checker `xrOKN`, **`Uni.EC215.xrSpecN`**.
(4) *A quadratic curve `c y² + c₁ y + c₀ = 0` with `c = q xʲ`, `j ≥ 1`* (`x y² + y = eˣ`; a179's reading asks for a rational leading coefficient): `(c y + c₁/2)² = c₁²/4 − c c₀` (`Uni.EC215.sqNM_root`), `c ≠ 0` since `x′ = 1` (`monoX_val_ne_zero`); `a215SqPre` substitutes `y = (root(c₁²/4 − c c₀, 2) − c₁/2)/c`; **`Uni.EC215.whereSqNM_spec`** (from a183's `WC.whereRad_spec`): the decision holds for every root `y` of the curve.
(5) *`c log x = F(y)` curves whose integrand has `x` beside `y` in the denominators* (survey208 cause 2: `(y+1)^(-2) − 2/((y+1)^3(3y^2+1)) where y^3 + y = log x`, 16 s and no answer, 25 s in `--ref`): the time went to a193's front end (`a193NKText`), which `whereF` tries before a202's reading in `y`, and which does not end on these inputs; a202's reading decides each of them in under 0.2 s. `Main.answer` now tries `a202LogSwapText` first, in its own thread for at most 3 s (`--no-limit`: the former order).
On survey208's 28 inputs of these classes: 20 go from no answer to a decision in all four modes, each in under 2.5 s (table in the notes; x028 was and stays decided at the edge of the 16 s limit); 42 new vectors (`# a215`), each checked by differentiating a stated antiderivative along every root of the curve and/or by sympy's own change of variable and `risch_integrate`. Not decided: `y³ + y = x + eˣ` (neither `x` nor `eˣ` is a rational function of `y`), the quadratics `y² + y eˣ = x`, `x y + y² = eˣ` and some integrands on `x y² + y = eˣ` (read as square roots over `ℚ(x, eˣ)` by a179/a215, the radical deciders take 15–50 s or do not end within 60 s), `x y² + y³ = log x`; `y³ − y eˣ = x` and `y³ + y² = x² eˣ` were left to a210.

**The `--nocert` regression of survey208 and the half-angle variable after `x = uᵏ` (a214; `Main.lean`, `CLI/Parse.lean`, no new module, no new theorem).**
(1) *n231, n234* (survey174 inputs, lost in `--nocert` at survey208): a196's reading `root(exp u, n) = exp(u/n)` is applied in every mode before the decision, and turns `√(exp(atan(log(x² + 1))))` into `exp(atan(log(x² + 1))/2)`; with `--nocert` no route decides the read form (the route of the other modes, `rtDecidePR`, takes its proposal from the tool's search, which `--nocert` excludes), while `rtDecideE` decides the input as typed from the candidates of the library. With `--ref` and `--nocert`, when the input after the readings of a196 and a206 is answered "outside the class", `answer` now gives the input before these two readings to the same reference function (`refText`, `longSumRef`; its own thread, at most `RTB_MSR` = 15 s, `--no-limit`: no limit) and prints that decision when there is one, with the reading notes up to that point and a note saying that the later readings were not used; otherwise the answer is unchanged. Nothing changes in the default and strict modes, and nothing on an input that the read form decides. `sqrt(exp(atan(log(x))))/(x*(log(x)**2 + 1))` and n231 are E again with `--nocert` (0.1 s), n234 N (9.0 s, as before a196).
(2) *t098 `sec(sqrt(x))**2`* (also `1/cos(√x)²`, `1/sin(√x)²`): after the change of variable `x = u²` of `rootTrigDecide`, the checked antiderivative of `trigAnti` was printed with the root variable and the half-angle variable both named `u` and without the line defining the latter. The printer (`a214InU`) now renames the half-angle variable `w` and keeps its definition: `antiderivative in u = x^(1/2): (in u, with w = tan(u/2))`, then `(1)*(2*u)*((-2*w)/(-1 + w^2)) + sum over the roots a of -1 + a^4 of (8*a)/(4*a^3) * log(w - a)`, which read literally differentiates to `sec(√x)²` (sympy, numerically). The decision and its certificate are unchanged; only the text of the antiderivative.
(3) *n020, n233*: profiled, not changed. n020 (the derivative of `(x + √(x + log x))/(eˣ + 1)`, default mode) is answered by `towerText` alone, in 14.3–15.9 s on an idle machine (the 16 s limit under load); the time is the exact check `GenAnti.gCheck` of the candidate (nested `GPoly` products over ℚ in four generators), not a route. n233 (`--ref`/`--nocert`) is N in 21.7–22.6 s on an idle machine, as before; its time is one proposal search (`Uni.AP`, `Mixed/UnifiedAntiProp.lean`) repeated in about ten readings of the chain of `refText`.

**Products of radicals of different radicands read as one radical, and a radical that is a power of a Möbius radical (a216; `Mixed/MonoRad.lean`, `Mixed/RadMobPow216.lean`, `Mixed/LinRoot216.lean`, `CLI/Mono216.lean`; standard axioms only).**
(1) *One radical for a product.* An integrand `c · ∏ⱼ ⁿʲ√aⱼ^{kⱼ}` (`c` and the radicands `aⱼ` free of radicals) is read as `c' · ᴸ√A` (`Uni.monoRead`): inverses of radicals are given nonnegative exponents (`y⁻¹ = yⁿ⁻¹ a⁻¹`), equal radicals merged, exponents reduced modulo the orders; `Y = ∏ yⱼ^{rⱼ}`, `L = lcm(nⱼ/gcd(nⱼ, rⱼ))`, `A = ∏ aⱼ^{rⱼ L/nⱼ}`. The field of the input is in general larger than `C(x, Y)` (`√x` and `⁴√(3x²+2)` generate a field of degree 8, the reading `x^{1/2}(3x²+2)^{-7/4}` one of degree 4), but it is a finite extension of it. **`Uni.subRoots_spec`**: a decision taken in the field of an expression is the decision in any field generated by it and finitely many elements with a power in it (`hasElementaryIntegral_elementary_iff`). **`Uni.readOne_spec`**, **`Uni.monoRead_spec`**, `Uni.monoDecide_ok : UOK D → UOK (monoDecide D)`: every correct decision of the reading, in every field it generates, is the decision for the input. (`Uni.cycRead`, `cycRead_spec`: radicals of pairwise coprime orders in any expression, sums included, as rational expressions of one radical; proved, not used by `rtb`.) In `rtb` (`a216MonoPre`, `Main.answer`, every mode): products with at least two radicals of non-constant, pairwise coprime radicands; the reading is printed, parsed back and compared with the tree; it is used only when neither `twoRadDecide` nor the total deciders of the reference function (`refText s false false`) decide the input within 1 s (two threads, `eitherLimitA`): those decide the Chebyshev monomials and `1/((x−1)^{1/4}(x³+x²+x+1)^{1/4})` (`prodCheb`, 5 ms) at once, and the reading made the latter slow.
(2) *A power of a Möbius radical.* a97's `RQ.mobNorm` reads `root(c ∏ (x − αᵢ)^{eᵢ}, n)` as `root(r₀/r₁, n) · sn/sd` when the exponents modulo `n` are `±1`. New: residues `j` at one root and `n − j` at another (or `j` at one root only), `j ≥ 2` prime to `n` — `⁵√(x³(x − 1)²) = (x − 1) ⁵√(x/(x − 1))³`, a curve of genus 0 that no route read. With `N r₁ʲ sdⁿ = D r₀ʲ snⁿ` and `j u = 1 + v n` (both checked), `w = (y sd/sn)ᵘ/(r₀/r₁)ᵛ` satisfies `wⁿ = r₀/r₁`, `wʲ sn/sd = y` and lies in the field of the input: **`Uni.uDecideRQJ_spec`** (any decider of the shape of `uDecideS_spec`), **`Uni.uDecideRQJM_spec`** (with `uDecideMob`: `w` as the variable, a rational integrand). Data by `RQ.mobNormJ` (untrusted, checked). In `refText` right after `uDecideRQM` (every mode).
(3) *A root of a linear polynomial as the variable* (proved, not wired): **`Uni.LR216.hei_linRead`** generalizes a206's `hei_powRead` from `x^{1/n}` to `(αx + β)^{1/n}`: with `x = k t^L + σ`, `∫ f dx` is elementary at `k t₀^L + σ` iff `∫ L t^{L−1} · linSub L k σ e dt` is at `t₀ > 0` (germ fields; `hei_affR`, `hei_powX`, `hei_germ_eq'`). Measured as a pre-reading it decided r1101 only in `--ref` (8 s) where reading (1) decides it in all four modes, so it is left out of `Main.answer`.
Results (VM, before → after, default / `--total` / `--ref` / `--nocert`): survey194 w191 `(x³(x−1)²)^{1/5}/(x+1)`: no answer 16 s / 16 s / timeout / timeout → E 4.1 / 4.1 / 0.1 / 0.1 s; survey208 r1101 `121√11 x^{5/2}(7x²+5)/(3x²+2)^{7/4}`: unsupported, outside, timeout, timeout → E 5.2 / 5.2 / 4.6 / 4.5 s, and its neighbours without the constant E in 1.7–5.2 s; `((x−1)³/(x+1)³)^{1/7}`: E in all four (before: default only); `x^{3/2}(x²+3)^{1/4}/(x²+1)`: N 3.0 / 2.6 / 8.2 / 8.1 s (not a vector: no independent check). 6 new vectors (all E). `x^{3/5}(x−1)^{2/5}/(x+1)` (the two-radical spelling of w191) is unchanged: E in `--nocert` only (0.5 s, `linRadMobDecide`); the probe keeps it on its old route, although the reading would decide it in every mode.
**Not decided:** survey194 w190 `√(x+1)∛(x−1)/(x²+1)` (genus 1: it is `3t³√(t³+2)/((t³+1)²+1)` in `t = ∛(x−1)`, six conjugate poles, torsion over a field of degree 12 — the budget gate of `supPts` stops at degree 10 and 170 s without limit do not decide it), w192, w197 (two or three radicals on curves of positive genus with poles), f028 (not a radical extension), r1100 with the constant `121√11`, r1300.

**The Rothstein–Trager residue criterion at a finite place of a curve over a logarithm (a209; `Mixed/NKResFin209.lean`, `Mixed/NKResFinBr209.lean`, `Mixed/NKResFinTower209.lean`, `Mixed/NKResProp209.lean`, `Mixed/FrontNKRes209.lean`, standard axioms).**
On a plane curve `S : CurveData C L` (`F(x, y) = 0` over a differential field `C`, `x′ = ω(x)`), along a branch `x = a + Tᴺ`, `y = Y(T)` at a finite good place (`a′ ≠ ω(a)`), a Liouville form `f = v′ + ∑ cᵢ uᵢ′/uᵢ` with no coefficient below `T^{−N}` has `N f₋ₙ = ρ (ω(a) − a′)` with `ρ = ∑ cᵢ ord(uᵢ)` a constant (**`Curves.CurveData.residue_fin`**): the residue of a simple pole is a constant. For a quotient `A/B` the coefficient is read without dividing series (`LaurentSeries.quot_coeff`, `residue_quot_log`), and at an unramified place on a truncated branch that code can compute (`residue_trunc_log`, `residue_trunc_logD`; Hensel). A place over a number field is given without any irreducibility: `μ` with constant coefficients and squarefree by a Bezout identity, `t₀ = pa(α)`, `θ₀ = pb(α)` for any root `α` of `μ` (so `α′ = 0`, `Differential.deriv_root_eq_zero`), and the residue `A(α)/(η D′(t₀))` is not a constant as soon as `G = A^δ η D₁ − A (η′ D₁ + η D₁^δ)` is prime to `μ`, again a Bezout identity (`Differential.not_const_of_bezout`). Over a tower whose top generator is a logarithm, for the integrand in a193's reduced form `∑ⱼ (fpⱼ(t)/D(t)) θʲ` on `θⁿ + ∑ aᵢ(t) θⁱ = 0` with a single place at infinity, the Boolean check `FR.finResChk` of such a place (the point on the curve over a root of `D`, unramified, the root simple, the residue not constant; exact arithmetic on codes) proves that the integrand has no elementary integral (**`MTower.nk_not_elem_finRes`**; `Front.frontNKLogF_sound`, `frontNKLineF_sound` on the typed line). The place is proposed by unverified code (`P209.finResFind`: resultant `Res_t(μ_D(t), F(t, γ − c t))` by interpolation, factors by the bounded Zassenhaus `ZFB.factorZB`, gcd over `ℚ[X]/ν`). `a193NKText` tries it where it refused before (the trace test silent and no logarithmic part proposed), so a202's reading runs after it as before. New N answers in the four modes (2.4–6 s; all were refusals "unsupported"): `1/y − 1/(3 log x (log x + 1)) where y³ + y = log²x + log x` (rational place `t = 0, y = 0`; a curve not linear in `log x`, out of a202's reading), `1/(y − 1) − 4/(3(log²x − 2)) where y³ + y = log²x` (place over `ℚ(√2)`), `1/(y + 1) − 4/(3(log²x + 2))` there (`ℚ(i√2)`), `1/y − 2/(3(log²x + 1)) where y³ + 2y = log²x + 1` (`ℚ(i)`), `x/y − …` and `1/(x²y) − …` on the first curve, a quartic `y⁴ + y = log³x + log x`, and `1/(y² − 2) − 7/(log⁴x − 18) where y³ + y = log²x` (a place over a field of degree 4). Limits: the pole must be simple with a non-constant residue, over a constant root `t₀` of `D`, at a place unramified over `t`, the curve and `D` with rational coefficients; a constant residue (`1/(x(y − 1)) where y³ + y = log²x`) is still refused. Also (a193's report, item 3): `nkTry` now cancels the proposed factors in `Nu/De` after the subtraction of the logarithmic and polar parts (`nkCanc`, checked modulo the curve, `MTower.nkCanc_spec`): `1/(x(y − 1)²)` on `y³ + y = log x` 14.4 s → 8.5 s, `1/(x(y − 1)(y − 2))` 10.0 s → 7.5 s, same output.

**Exact derivatives of a product of factors of the integrand (a211; `Mixed/ExactProp211.lean`, `CLI/Exact211.lean`, standard axioms).**
The inputs that a198 left in cause 2 of survey194 with the answer *elementary* are derivatives
`F′` of a product `F = c ∏ aᵢ^{±1}` of factors that occur in the integrand — its nodes and the
sums that are factors of its terms: `cos x · atan(e^{eˣ})` (w262),
`(x² + 2) √(cos(log((x² + 1)² + 1)))/(eˣ + 3)` (o040),
`√(x² + 3) sin(log(x^{2/3} + 1)/(3 − x³ − 2x))/(2√(x² + 3) + 1)` (o036). The checkers of exact
derivatives (`RTX.rtDecidePR`, `RTX.rtCheckE`) accept such an `F` once it is proposed; no search
proposed it (the candidates were monomials in the nodes). `Uni.EP211.cands` (untrusted) finds
it: the atoms get values and derivatives modulo a prime at three points of the variety of the
nodes (dual numbers, `AXS.evD`); every product of at most four atoms with exponents `±1` is
compared, through a hash table of ratios, with the sums of at most three terms of the integrand
and their complements; a proportional derivative gives the candidate, its constant by rational
reconstruction (a rational, or a rational times `i`); logarithms of atoms are found the same way
for the logarithmic terms. `Uni.EP211.epDecideL cs e` answers *elementary* when one of the
first eight proposals passes the check, **`epDecideL_ok : ∀ cs, UOK (epDecideL cs)`** (the
search is no part of the proof), `epDecide := epDecideL (cands e)`, `epDecide_ok`,
`epDecide_spec`. Sines and cosines are read through `t = exp(i a)` (`PE.trigNestUE`), with no
condition on the argument `a`: a logarithm of a non-monomial, a quotient by a polynomial, inside
a radical. CLI (`a211Text`, in `Main.lean` after the other routes, in every mode, only on an
input left undecided, in a thread for at most 10 s, `RTB_MSX`): the input read as the chain
reads it, and `exp(k b)` as `exp(b)^k` when `exp(b)` occurs (`exp(2eˣ) = (e^{eˣ})²`, the germ
theorem `Uni.GE.hei_germ_eq` printed with the reading); then `epDecideL`; else the sum part by
part — the parts without common nodes (`termwiseRef`) or the sum with one term removed
(`a183SplitText`), each part decided by this route or by the reference function — which gives
*not elementary* for an exact derivative plus one term without an elementary integral (o046:
o040 plus `eˣ log x`). Decided now in the four modes: o036, o040, o046, w262. Not decided:
w466, w474, o031 (the search finds the antiderivative; the check cannot establish that a
denominator is nonzero, see notes/survey194.md), w497, w502. Only *elementary* is printed for
the exact derivative, without the antiderivative as a certified output (the proposal `F` is
named in the certificate line).

**Eigen-terms on `yⁿ = G` read on the radical of lower order and decided by any decider; the `where` hangs of a202 (a212; `Mixed/KRed212.lean`, `CLI/KRed212.lean`, standard axioms).**
(1) *The reading.* On `yⁿ = G(x)` a sum `∑ Rⱼ(x) yʲ` lies in `Kc(x, v)`, `v = y^d/ρ(x)`, `v^{n′} = G₁(x)` (`d = gcd(n, j, …)`, `n′ = n/d`, `G = ρ^{n′} G₁` checked). a193 decided it there only by a189's eigenfunction theorem, which needs `EigCurve.HJ` on the reduced curve. `Uni.KR212.kredRead` writes the reading as an expression of `Uni.UE` with the one node `root(n′, G₁)`, and **`Uni.KR212.kredD_ok : UOK D → UOK (kredD D)`** hands it to any correct decider: `ρ′ := (· ↦ v)` realizes the reading in every model of the input, with the same value, and the field of the input is generated over the field of the reading by `y`, a root of `y^d = ρ v` (`subG_spec`, the finite case). `uDecideKR` normalizes a rational radicand first (`radPolyNorm_ok`); `uDecideKMix` splits a sum over several classes of exponents class by class, as a193's `uDecideEigMix` (`ES.exactSplitL_ok`); the tool's decider `uDecideKRT` uses a189/a193's eigen deciders, then the Möbius/Chebyshev/Kummer front end `mobInnerD`, then `uDecideRQM` (**`Uni.KR212.uDecideKRT_ok`**), without certificate search, so it is the same in the four modes. Newly decided, each in under 0.2 s in every mode: zero-residue and other poles outside the zeros of `G` (`root(x²(x + 1)³, 6)³/(x + 2)`, `…/(x² + 1)`, `1/root(x²(x + 1)³, 6)³`: E; `root(x²(x³ + 2)³, 6)³/(x + 1)`: N, the pole is a point of infinite order of `y² = x³ + 2`), `n′ ∣ deg G₁` after the reduction (`root(x²(x + 1)³(x + 2), 6)³`, E), rational radicands (`root((x + 1)³/x², 6)³`, `root((x + 1)³/x⁴, 6)³/(x + 2)`, E), sums mixing radicals of lower order, with or without a rational part (`root(x²(x + 1)³, 6)³/(x + 2) + root(x²(x + 1)³, 6)²/(x + 3) + 1/(x + 4)`, E; `… + root(x²(x + 1)³, 6)`, N); before: no answer within 16 s in the default and strict modes, outside the class with `--ref`/`--nocert`. The route is taken only when some summand is a power `root(n, G)^j` with `gcd(j, n) > 1` on a radicand that is not a squarefree polynomial and a189/a193 refuse (`a212RootGate`: no vector of the suite before a212 reaches it), in its own thread for at most 4 s (`RTB_MS212`), the other routes after it.
(2) *`where` curves `yⁿ = G` with `G` not squarefree* (a202's report, item 3): `y where y⁶ = x²(x + 1)³` (N: `y = c x^{1/3}(x + 1)^{1/2}`, Chebyshev) was refused after 16 s / 15 s because a202's route stepped aside whenever a189's `uDecideEigSum` answers, and the general curve integrator does not end; `a212AlgTextR` runs the quick routes of the curve front end, unchanged, then `a212WhereText` (a189's decision on the reading `y = root(G, n)`: `Uni.radDecideD_spec`, `Uni.KR212.uDecideEigSum_correct`; else `uDecideKRT`: `Uni.KR212.uDecideKRT_correct`), then the general integrator: `y`, `1/y` (N, 0.6 s), `y³/(x + 2)` (E, 0.7 s), `y³ where y⁶ = x²(x + 1)³(x + 2)` (E, 1.6 s), `y³/(x + 2) + y²/(x + 3)` (E), `y³/(x + 2) + y` (N).
(3) *Antiderivatives with a rational part*: an elementary sum of eigen-terms with a rational part (a189's and a193's routes printed "the integral is the integral of the rational function R plus A") now prints `antiderivative = ∫R + A`, `∫R` by the library's rational integrator (`CPoly.integrateRational`, `integrateRational_correct`; `a212RatAnti`): `root(x²(x + 1)³, 6)³ + 1/(x + 1)² + x`. The line is assembled by unverified CLI code (`R` and `A` are cut out of the printed answer, `R` parsed again, `∫R` printed in lowest terms; `A` is the eigen text, printed from data that is not trusted): no theorem covers it.

**A root of any order over a tower of exponentials and logarithms: the coefficient criterion along a branch over an algebraic extension, and the residue criterion at a pole (a213; continues a190; `Mixed/KumSeriesAlg.lean`, `Mixed/KumSeriesPole.lean`, `Mixed/KumTowerS.lean`, standard axioms).**
Setting of a190: a certified tower `ℚ(x) ⊂ … ⊂ Fₘ ⊂ Fₘ(t)`, `t = exp g` on top, `θⁿ = A(t)`, `A ∈ Fₘ[t]` squarefree of positive degree, one component `B θʲ/D` of the integrand, `j ≥ 1`. Two necessary conditions for an elementary integral are added to a190's, each checked on untrusted data; the route still answers N only.
(1) *No rational branch over `t = 0`*: `A(0) = a₀ ≠ 0` any element of `Fₘ`. Over `K = Fₘ(β)`, `βⁿ = a₀`, the branch is `θ = β P(t)`, `P = (A/a₀)^{1/n} ∈ Fₘ[[t]]`, and the derivation of `K((t))` is still diagonal on the coefficients, so Liouville's theorem gives for each index `q ≠ 0` a `V ∈ K` with `V′ + q g′ V = βʲ R_q`, `R` the expansion of `B Pʲ/(tᵏ Aˡ)` over `Fₘ` (`SuperData.coeff_liouville_zeroK`, `coeff_criterionAlg`). `W = V/βʲ` solves `W′ + (q g′ + (j/n) a₀′/a₀) W = R_q` (`Differential.untwist`: `β′/β = a₀′/(n a₀)`), and a Risch equation with coefficients in `Fₘ` and a solution in a finite extension has the solution `Tr(W)/[K : Fₘ]` in `Fₘ` (`Differential.rde_descent`, from `trace_deriv`). So one untwisted coefficient equation without solution one level down (the tower's Risch solver `rdeOKFr`, the term `(j/n) a₀′/a₀` in its potential) proves N: `MTower.krSerB_correct`, for every proposed truncation; no `n`-th root of `a₀` is computed, no condition on `gcd(n, deg A)` or `gcd(j, n)`, no torsion test. `krSerAuto3` tries a190's rational branches first (its certificates are unchanged), then this one.
(2) *A simple pole at `t = τ`*, `τ ∈ Fₘ` with `g′ τ ≠ τ′` (a normal place: the pole moves; `τ` need not be a constant), `A(τ) = βⁿ`, `β ≠ 0` in `Fₘ` (a place rational over `Fₘ` and unramified). With `X = t − τ` the derivation of `Fₘ((X))` is `δ + (a + g′ X) d/dX`, `a = g′ τ − τ′`, triangular on the coefficients; if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` and `f` has at most a simple pole at the place, then `v` is regular there and the coefficient of `X⁻¹` of `f` is `a ∑ cᵢ ord(uᵢ)` (`Curves.coeff_liouville_series_pole`, `SuperData.coeff_liouville_pole`). For `f = B θʲ/D`, `D = (t − τ) D₁`: `B(τ) βʲ/(D₁(τ)(g′ τ − τ′))` is a constant (`SuperData.pole_criterion`); a value with non-zero derivative proves N (`MTower.krPole_correct`: zero tests only, no Risch equation). The proposer takes `τ = −d₀/d₁` for a denominator of degree 1 in `t`, otherwise the rational roots of a denominator with rational coefficients, and a rational `β`.
The decider is a190's `Uni.uDecideKumSX` (`uDecideKumSX_spec`; after `w = x^(1/k)`: `uDecideKumSR_spec`), with a third order of the tower: the exponentials and logarithms outside the radicand first, so that the exponential of the radicand is on top when the numerator has a logarithm (`Uni.swapOut`, `swapRunV_ok`; the rewriting of the radicand has the same value by construction, `expLast_val`, `outFirst_val`, so the zero test of `swapRun` in normal forms, most of the time over three levels, is not run). In `rtb` the route is a190's `PE.a190Kum?` in the four modes. On an input with at least three exponentials and logarithms (`PE.a213Deep`) it runs under the time limits in its own thread beside the routes that precede it in the chain, and the first decision is taken (`withLimitRace` in `Main.lean`, `RTB_MSD`, 6 s): these routes take 7–8 s to give up there, and the criterion can take seconds where they answer at once.
Decided N, without an answer before: `1/(eˣ + log x)^{7/3}` (1.4 s), `(e^{3x} + x)/(e^{2x} + eˣ + log x)^{5/3}` (1.0–1.5 s), `1/(eˣ + log log x)^{4/3}` (2.9 s; before: the time limit), survey161's `g017` `(−3x + log(√x + 2) + log(√x + 3) − 3)/(∛(e^{√x} eˣ + 1) + 3)` (4.2–4.5 s; the pole `eˣ = −28 e^{−√x}`), `log x/(∛(e^{x²} + 1) − 2)`, `(x + log x)/(⁴√(eˣ + 1) + 2)` (0.5–0.7 s); 18 new vectors.
Not done: positive answers (both criteria are one-sided: a190's E side with `gcd(n, deg A) ≠ 1` is open); a branch over an extension at `t = ∞`; poles where `τ` or `β` is algebraic over `Fₘ`, or `τ` is the root of a factor of degree ≥ 2 with non-rational coefficients; poles of order ≥ 2 at `t = τ`; a logarithm on top of the tower.

**Exponentials over an algebraic curve given by a `where` clause (a210).** Three routes are tried
when the non-Kummer front ends over a logarithm give no decision (`CLI/EC210.lean`; the same in
every mode; in `--ref`/`--nocert` under the budget `RTB_MSR`, 15 s).
(1) *A non-Kummer curve over an exponential*, `… where y^3 + exp(x)*y = exp(x) + exp(x)^2`: the
curve `yⁿ + ∑ aᵢ(t) yⁱ`, `t = eᵃ` the top exponential, with a single place above `t = ∞` and above
`t = 0` (`nkShape`, `nkShape0`), the integrand a polynomial in `y` with coefficients polynomial in
`t`. `Curves.MT.Front.frontNKExp` decides it (`frontNKExp_sound`, an equivalence): the exact part
by `exactTEV` on parameters that are now *proposed* (`candsE`: the gauge at `t = 0`, the limit of
the rescaled derivation matrix at `t = ∞`, read as `p a′ + q c′/c`; unverified, each candidate
checked by the proved test, `searchTEVQ_sound`), the trace part by `elM`. `∫ y dx` on that curve is
not elementary; `−eˣy²/2 + (eˣ + 2e²ˣ) y` is. 2.5 s on a cubic with constant coefficients; 14 s
with `x` in a coefficient; degree 4 and more exceed the budget.
(2) *The derivative reading*: an integrand `Nu(y)/De(y)` equal to `R(y) y′` with `R ∈ ℚ(u)` on a
curve over any tower (`R` proposed, the identity checked modulo the curve): elementary
(`frontDrv_sound`, for every root with `y′ ≠ 0`); it never answers "not elementary". This decides
`−(x² + 2x) eˣ/((y+1)²(3y² + 2y)) where y³ + y² = x² eˣ` (`∫ = 1/(y+1)`) and
`(y eˣ + 1)/(3y² − eˣ) where y³ − y eˣ = x` (`∫ = y`), curves outside every decider's class.
(3) *Exponentials and logarithms over a curve `F(x, y) = 0` with rational coefficients*
(`y*exp(x) + exp(x)/(3*y^2+1) where y^3 + y = x`): the integrator of a tower over the curve
(`frontIntegrate`, the class of `integrateExpCurve_decides`) in the form `frontIntegrateZ`, which
leaves out the base integral of a zero remainder (`frontIntegrateZ_eq`: same answers; the total
decider of the curve took 27 s on the integrand `0`, and printing its antiderivative 55 s more):
decision and antiderivative, nothing proposed. On the rational cubics `y³ ± y = x` answers take
0.5–2 s; on the genus-1 cubic `x y + y³ = x² + 1` an integrand polynomial in `y` takes 5 s, and
survey194 w004 (`∫ = y eˣ`) is decided only with `--no-limit` (104 s).

**Response time of readings and late routes (a217).** A reading of the input (a215: a quadratic
`where` curve as a square root over the tower, a curve linear in `x` read in `u = y`; a216: a
product of radicals as one radical) no longer replaces the input: the read input and the input as
typed are answered side by side (`raceRead` in `Main.lean`), the first decision is printed, and
when the input as typed has ended without a decision the reading is awaited for a bounded time
only (`RTB_MS215`: 5 s with `--ref`/`--nocert`, 8 s otherwise; `RTB_MS216`: 6 s), after which the
refusal that the input had before the reading existed is printed. The routes that were tried
*before* or *after* the others under a clock now run *beside* them: a212's lower-order radical
route (`RTB_MS212`) and a211's exact-derivative route (`a211Text`, `RTB_MSX` 5 s; its certified
"elementary" is taken from `RTB_MSE` on while the other routes still run, from 1 s with
`--ref`/`--nocert`). The three routes of a210 behind the non-Kummer front end have their own
clock (`RTB_MS210`, 7 s) instead of the 15–16 s of the `where` routes. `--no-limit` keeps the
sequential order everywhere. Two recomputations are removed: the proposals of the ansatz
`AP.propOf` are computed once for `apRun`/`apRunC` and once for `apDepRun`/`apDepRunC`
(`Mixed/AntiPropShare217.lean`: `Uni.apRunS_eq`, `apRunCS_eq`, `apDepRunS_eq`, `apDepRunCS_eq`
state that the shared searches are the four functions), and the candidate generators of the
pseudo-elliptic and logarithmic routes read the rational poles and the repeated poles on the
squarefree part of a denominator instead of evaluating or factoring its expanded power
(`Mixed/PoleGate217.lean`: `PS.pseudoCandF`, `HL.hypLogCandF`, untrusted generators checked as
the certificate `antiR`; `Uni.uDecideHLF_spec`, `Uni.uDecideNegF_spec`). Examples (Mac mini,
seconds, default / `--ref`): `(y^2 - exp(x))/((y + 1)^2*(2*x*y + 1)) where x*y^2 + y = exp(x)`
19 / 44 → 4.0 / 1.0 (elementary, by the exact-derivative route on the read input);
`sqrt(x)*(x + 1)^(1/3)*(x + 2)^(1/6)/(x*(x + 1))` 16.7 (no answer) / 1.8 → 6.0 (refused) / 1.0;
`1/((x^2 - 2*x + 3)^(21/2)*(2*x^2 + x + 1)^10)` 7.9 / 4.8 → 4.3 / 0.9.

**Finishing a210: the derivative reading without its condition, the curve solver by the Leibniz
rule, the indicial bound on data, the antiderivative over an exponential (a218).** Four changes,
none of which alters a decision.
(1) *The derivative reading is unconditional.* `f = R(y) y′` on a `where`-curve was certified for
every root with `y′ ≠ 0`, the condition printed on the certificate line. `drvNZ`
(`Mixed/DrvRead218.lean`) now checks it: a root `θ` with `θ′ = 0` is a root of the curve with its
coefficients differentiated, `P^δ = ∑ aᵢ′ Yⁱ` (`0 = (P(θ))′ = P^δ(θ) + P_Y(θ) θ′`), so it is enough
that `P^δ` is a non-zero constant, or leaves a non-zero constant remainder in `P`, or is
invertible modulo `P` (the inverse proposed, the identity checked). `frontDrvBLine_sound` holds
for every root; the answer also prints `∫ R(u) du`, to be read at `u = y` (a display: the text is cut out of the printed answer of `integrateText` on `R`, with `x` written `u`; no theorem covers the printed line)
(`−(x² + 2x) eˣ/((y+1)²(3y² + 2y)) where y³ + y² = x² eˣ`: `2/(2 + 2u)`). When the check fails (a
factor of the curve with constant coefficients, as in `(y − 2)(y² − eˣ) = 0`) the theorem is conditional (`frontDrvBLine_cond`: for every root with `y′ ≠ 0`) and the certificate line says so; the verdict line is still the bare word `elementary`.
(2) *Exponentials and logarithms over a curve `F(x, y) = 0`.* The Risch equation on the curve is
a linear system whose columns are the images of `xᵉ yⁱ/den` under `z ↦ z′ + f z`; each was
computed with the generic operations of the function field (27 s of the 30 s of survey194 w004).
By the Leibniz rule only the `n` images of `yⁱ` need them; the others are
`c′ yⁱ + c ((yⁱ)′ + f yⁱ)` with `c ∈ ℚ(x)` (`Mixed/CurveRde218.lean`). The new columns are equal
to the old ones as fractions, so the systems have the same relations and the solver is the same
function (`curveRdeFastG_eq_218`, `@[csimp]`): w004,
`y*exp(x) + (2*x - y)*exp(x)/(x + 3*y^2) where x*y + y^3 = x^2 + 1`, is now answered in every
mode in 3.6–4.0 s (`∫ = y eˣ`; it had no answer within the 16 s clock, 34 s with `--no-limit`),
and the other answers of that route are 2–6 times faster.
(3) *The indicial bound of the exact tests* (`indBound2`, used by every non-Kummer decider)
evaluated a check that is proved to hold for every size (`vandCheck_true`), recomputed the
Lagrange basis for every coefficient, and expanded two determinants on matrices whose entries
were recomputed at every access. `Computable/VandFast218.lean` replaces the three by equal
functions (`@[csimp]`). A non-Kummer curve over an exponential of degree 5
(`y where y^5 + exp(x)*y = exp(x) + exp(x)^2`) is decided in 7.3 s (30 s before, so no answer
within the clock), of degree 4 (`… y^4 + exp(x)*y = exp(x) + exp(x)^3`) in 10 s (more than 240 s),
and `… y^3 + exp(x)^2*y = exp(x) + exp(x)^4` in 3.8 s (more than 100 s).
(4) *The antiderivative over an exponential.* `frontNKExpW` (`Mixed/FrontNKEW218.lean`) is
`frontNKExp` with the solution of its exact test and the antiderivative of the trace part: the
same decision (`frontNKExpW_dec`) and `f = τ + (∑ Yₖ yᵏ)′` with a valid antiderivative of `τ`
(`frontNKExpW_valid`). `-exp(x)*y^2/2 + (exp(x) + 2*exp(x)^2)*y where y^3 + exp(x)*y = exp(x) +
exp(x)^2` now prints `t0²/6` and the exact part `−t0²/6 + (3/4)(t0 + t0²) y − (1/4) t0 y²`, in
the time of the decision (0.9 s).
Not done: a proposer for `exactTRE` (constant curves over an exponential with residues: no
front end reads that class); the remaining time of the cubic with `x` in a coefficient (4.6 s,
spread over the arithmetic of unreduced fractions).

**Eigen-terms on `yⁿ = G`: antiderivatives on the radical of lower order, sums with several non-elementary classes; the antiderivative of the exact derivatives `f = q F′` (a221; `Mixed/KRed221.lean`, `Mixed/KProj221.lean`, `Mixed/KMix221.lean`, `Mixed/NestAnti221.lean`, `CLI/KRed221.lean`, standard axioms).**
(1) *Antiderivatives for a212's route.* An elementary answer of `uDecideKRT` printed the decision alone. **`Uni.KR221.kredRead_real`**: when `kredRead e = some e′`, in every model of the input there is `v` (`v = y^d/ρ(x)`, the radical of lower order) realizing `e′` with `val e′ = val e`. The tool recomputes the readings the decision uses (`Uni.KR221.kmixLeaves`, not trusted: each reading is answered as an input of its own), answers each by the existing certified integrators (`a221LeafAnti`: a189's eigen text, `paramAnti`, the squarefree-radicand reduction `powRadDecide`, `integrateText`; rational summands by `integrateRational`), and prints them under "elementary; antiderivative, on the radical of lower order:" with the stated relation between the radical of the reading and the radical of the input (`a221Anti`, in its own thread, `RTB_MS221` = 3 s; the decision is printed unchanged when a reading has no certified antiderivative or the clock ends; the sum is assembled by CLI code — `kmixLeaves` is not trusted, each reading is printed and parsed again, rational summands are regrouped — and no theorem states that it is an antiderivative of the input: `kredRead_real` covers the value of one reading, each reading's antiderivative has its own tag): `root(x²(x+1)³, 6)³/(x+2)`, `y³ where y⁶ = x²(x+1)³(x+2)`, `root(x²(x+1)³, 6)³/(x+2) + root(x²(x+1)³, 6)²/(x+3)`.
(2) *Several non-elementary classes.* a212's `uDecideKMix` splits off the classes decided elementary; a sum with two non-elementary classes was left without an answer. **`Uni.KR221.proj_elem`**: under `EigCurve.Hyp n G P Θ fs` and `d ∣ n`, if `∑ Rⱼ yʲ` has an elementary integral over `C(x, y)` then so has its part `∑_{d ∣ j} Rⱼ yʲ` (the trace from `C(x, y)` to `C(x, y^d)` of a Liouville form is a Liouville form: `Differential.trace_deriv`, `trace_logDeriv`; `1, y, …, y^{d−1}` are independent over `C(x, y^d)` by `Hyp`, for every field of constants). **`projN_ok : UOK D → UOK (projN D d)`** answers "not elementary" from a part, `uDecideKN` tries the divisors of `n`, and **`uDecideKRN_correct : UCorrect (uDecideKRN search cert)`** is the decider of the route (gate `a212RootGate`/`a202RadWhereGate`, unchanged; needs `hypOK`): `root(G, 6) + root(G, 6)³`, `y + y³ where y⁶ = G`, `G = x²(x+1)³(x²+x+1)` (N, 1 s / 2.2 s; were "no answer" after 16 s).
(3) *The clock of a212.* The inner decider `krInner2` runs the one-radical deciders over `ℚ` (`uDecideORX`) on the reading before the Möbius/Kummer front end: `root(x²(x+1)³(x⁵+x+1)³, 6)³/(x²+3)` (N) in 0.8 s (was "no answer" after 20 s); `RTB_MS212` is 8 s (was 4 s).
(4) *Exact derivatives of the nested trigonometric route.* The route `nestQ` (`nestXDecideN 1`: `f = q F′` checked in a normal form) printed `F` "up to a rational factor". **`Uni.NE.idCheckA_valQ`** states the ratio `q` of the identity check (the proofs of `EX.prop3_val`, `propRA_val` with their `q` explicit), and **`Uni.NE.nestQ_spec`**: `nestQCert f = some (F, q)` ⟹ `val f` has an elementary integral and `val f = (q · val F)′` in every differential field with `x′ = 1` realizing the nodes. `nestQCert` is the search of depth 1 returning `q` from the one evaluation of the check; the route prints `antiderivative = q*(F)` at no cost in time (172 vectors of `tests/integrals.txt` that were "elementary certified without its antiderivative"): `(cos(x) + 2x) cos(sin(x) + x²)`, `(tan(log(x²+1))² + 1) x/(x²+1)`.

**`where` curves of degree one in `eˣ` or `log x` — `y³ + y = x + eˣ` and its relatives: a proposed antiderivative checked in `K(y)`, exact derivative plus a term without `y`, the trace test over an exponential (a223; `Mixed/ExactLin223.lean`, `Mixed/ExactRead223.lean`, `Mixed/ExProp223.lean`, `CLI/EC223.lean`, `Main.lean`; standard axioms).**
The curves a215 left (`y³ + y = x + eˣ`, `y³ − y eˣ = x`, `x y² + y³ = log x`, `y² log x + y = x`: neither `x` nor the node is a rational function of `y`, several places at infinity or above `t = 0`) have one thing in common: the equation is `A₀(y) + t A₁(y) = 0`, of degree one in the top generator `t` of the tower, with `A₀, A₁ ∈ K[Y]` (`K` the tower below `t`).
(1) *The observation* (`Curves.MT.L223.hyp_of_chk`): if `A₀`, `A₁` are coprime (a Bezout identity, checked) then every root `θ` is transcendental over `K` — otherwise `t = −A₀(θ)/A₁(θ)` would be algebraic over `K` — so a polynomial of `K[Y]` that is not zero does not vanish at `θ`; `t` and `θ′ = Gn(θ)/Gd(θ)` (`Gd = A₀_Y A₁ − A₁_Y A₀`, `Gn = −(A₀^δ A₁ − A₁^δ A₀ + w₀ A₁² − w₁ A₀ A₁)`, `t′ = w₀ + w₁ t`) are quotients of polynomials in `θ`, and so is every element of the field. The identity `f = h + ∑ c U′/U + ∑ (Wn/Wd)′` is therefore checked by arithmetic in `K[Y]` alone (`linChk`, `exLin`; **`Curves.MT.L223.lin_eq`**, **`MTower.lin_eq`**): the difference is a quotient whose numerator is the zero polynomial and whose denominator is not. No inverse modulo the curve, no arithmetic in `K(t)`, no condition on the places, any kind of top level, and the curve need not be monic (the leading coefficient may contain `t`). a193's check of the same identity (`nkSubC`, `zeroModR`, `invModU`) took 35 s on `−(eˣ + 1)/((y + 1)²(3y² + 1)) where y³ + y = x + eˣ`; this one takes 55 ms (VM).
(2) *"elementary" with the antiderivative* (`a223ExactText`, first in `Main.answer`, every mode, own thread, at most 3 s): unverified code (`Curves.MT.P223.propose`: the field is `ℚ(x, y)`, the ansatz `A/B + ∑ c log U` with `B` from the multiple factors of the denominator, `U` from the factors as typed, a linear system over `ℚ`) proposes, **`Curves.MT.Front.frontEx`** checks in the tower of the input (**`frontExLine_valid`**: the integrand is the derivative of the printed antiderivative for every root `y` of the curve in every realization of the tower; `frontExLine_sound`).
(3) *"not elementary", an exact derivative plus terms without `y`* (`… + exp(x)/x where y^3 + y = x + exp(x)`; `a223SplitText`, first in `whereF`): **`Curves.MT.Front.frontExTr`**, `frontExTrLine_sound` — the same identity with the remainder `h` (the terms without `y`), on a monic curve with a single place at infinity (`nkShape`), and a193's trace test on `h` (`nkTrace_sound`).
(4) *The trace test over an exponential* (`exp(x)/(y + 2) where y^3 + y = exp(x) + x`; `a223TraceText`, after a210's routes when they give no decision, denominator of degree at most 3 in `y`): **`Curves.MT.Front.frontTr`**, `frontTrLine_sound` (a193's front end asks for a logarithm on top; `nkTrace_sound` does not). For (3) and (4) a leading coefficient that is a rational function of `x` alone is divided out, and the answer line says so (that step is outside the verified statement).
(5) *A quadratic curve read as a radical over one exponential and left undecided* (`1/(y + 1) where y^2 + y*exp(x) = x`): the verified function `Uni.uDecideKumX` of a182 decides the read expression, but a182's route calls it behind a gate that asks for two exponentials or logarithms; `a223KumText` calls it for `where` inputs read as a radical (own thread, at most 3 s).

**The total decision, extended by readings: `ProblemX.decideClass_spec`; a census of the classes (a227; `Mixed/CompleteXR.lean`, `Mixed/CompleteXP.lean`, `Mixed/CompleteX.lean`, `ClassEval.lean`, `scripts/census/`, `notes/totality-census.md`, standard axioms; library only — the tool computes nothing new).**
(1) *Census.* `clseval` (`lake build clseval`, `ClassEval.lean`; it replaces the `ClassEval.lean` this README mentioned, which is in no commit) evaluates every class function on an input as parsed; no decider runs. On the 6296 vectors of faf1f18: **2765 are in a class proved before** (`Problem.cls` 1548, `clsR/RP/RG` 107, `clsD` 836, `Problem0.cls` 255, `clsK` 19), 6 unknown (class check over 180 s), the others are answered by partial deciders; per route in `notes/totality-census.md`. The class is measured on the input as typed: an input the tool rewrites into a class counts as outside.
(2) *Readings as classes.* A class `C` is a decision function `CX.ofCls C`; the class of a reading `R` over `C` is `CX.clsOf R C e := (R (ofCls C) e).isSome` (the checks of the reading and `C` on the expression read); **`CX.clsOf_total`**: if `R` answers wherever its decider does (`CX.Mono R`) and `D` is total on `C`, then `R D` is total on `clsOf R C`. `Mono` is proved by unfolding for `twrRead` (`v = exp x`, `u = log x`, affine changes), `daPost` (a constant factor out), `mrgRun` (exponentials merged), `asRead` (a line of a conic as the variable) and the trigonometric readings `runTrigN`, `runTrigG`, `hDecideG`, `tDecTanG`. Not monotone, and left out: `cfLin`, `sgnQDecide` (they compare the values of the answers).
(3) *The class.* `clsU0` = the classes of unified expressions proved apart (`uClassC`, `clsRT`, `clsRTP`, `clsRTG`, `uClass0`, `klClass`, `kkClass`) and the new **`clsXP`** (`xpDecide_total`: sums of exponentials of polynomials over `ℚ(i)`, every non-elementary term alone with a non-zero character; the terms of character zero are required elementary, which the class computes with `Tower.decideExp`); `clsU1`, `clsU2`: one, two readings before; `clsUX`: `normDep` before. `ProblemX` adds to `uni | trig | curve` the sines and cosines of one argument (`trigB`) and of several (`trigN`, in no class before), each over `decU2`. **`ProblemX.decideClass_spec`**: on `ProblemX.cls` the total decision is `true` exactly when the value has an elementary integral, in every model in `Type` (function semantics `Problem.ModelF` for a unified expression; `decideClass_uni_spec`: every model of `Problem.Model` when the expression is in `clsU2`). `cls_ofP_RG`, `cls_ofP_D`, `cls_ofP0_K`: the class contains `Problem.clsRG`, `Problem.clsD`, `Problem0.clsK`.
(4) *Measure.* `ProblemX.cls` holds for **3373 of the 6296 vectors (608 more)**: readings before `clsU0` 307 (`twrRead` 115, `asRead` 106, `daPost` 53, `mrgRun` 20, two readings 13), `normDep` then readings 182, sines and cosines 119 (several arguments 70, of which 33 through `clsXP`; one argument 45; `tan(x/2)` 4). *Check.* Run on 1301 of the 3373 vectors of the class (`clseval --run`, 30 s per vector for class check and decision together, on a VM at load 50–65; stopped there for time): **1077 give the expected answer, 0 another answer, 0 no answer, 224 exceed the 30 s** (curves `where`, radicals of degree ≥ 3, `√` over `exp`: the total decision is the function of the theorem, not the fast route of the tool). The other 2072 vectors of the class were not run.
(5) *Not in a class, and why* (2908 vectors): the largest routes are searches for a certificate (`uDecideS` 183, `nestXDecideN` 161, `uDecideSQ` 94, `nqDecide` 77: a class needs a theorem of existence) and checkers of an antiderivative (`rtDecideE`, `apRun_anti`: *elementary* only); `Main.lean` is not changed, so the tool does not yet say "in the total class" for the 608.

**A root of any order over a tower of exponentials and logarithms: the Hermite shift of a component — both answers, any denominator (a220; continues a182, a187, a190, a213; `Mixed/KumHerm.lean`, `Mixed/KumTowerH.lean`, standard axioms).**
Setting of a182: a certified tower `ℚ(x) ⊂ … ⊂ Fₘ ⊂ Fₘ(t)`, `t = exp g` on top, `θⁿ = A(t)`, `A ∈ Fₘ[t]` squarefree of positive degree; the integrand is `∑ⱼ eⱼ θʲ` and its components decouple (`kl_componentsW`). For a component `(B/D) θʲ`, `D` **any** polynomial in `t`, and `y = N/E ∈ Fₘ(t)`: `(y θʲ)′ = (y′ + (j/n)(A′/A) y) θʲ`. So when
`B/D − B₂/D₂ = y′ + (j/n)(A′/A) y`
— an identity of polynomials in `t`, checked exactly (`krShift`, straight-line arithmetic and one zero test) — `∫ (B/D) θʲ` is elementary iff `∫ (B₂/D₂) θʲ` is (`MTower.krShift_hei`). There is no condition on `gcd(n, deg A)`, `gcd(j, n)`, `A(0)`, the shape of `D`, or `j ≠ 0`. `N, E, B₂, D₂` come from untrusted code (`krHPropose`): the component in lower terms, Hermite steps at a moving pole `t = τ` (`τ ∈ Fₘ`, any order), Hermite steps at the zeros of `A` (any multiplicity, any `deg A`: a modular inverse of `(j/n − s) A′` modulo `A`), then the polynomial part from the top coefficient down by Risch equations one level down. Three conclusions (`MTower.krHAuto_correct`, an iff for whatever the proposer returns):
(1) `B₂ = 0`: **elementary**, `y θʲ` is an antiderivative (`krShift_elem`) — a190's E side without `gcd(n, deg A) = 1` (`((e^{2x} + log x)^{−5/2} log x)′`), poles of order ≥ 3 at the zeros of `A` (`(x⁻²(eˣ + log x)^{−4/3})′`, w034 of survey208), three levels (`(x (eˣ + log log x)^{−1/3})′`), poles at `t = τ` (`(1/(∛(x + eˣ) − x))′`, w190 of survey208);
(2) `D₂ = (t − τ) D₁`: a213's residue criterion on the shifted component (`krPole_correct`) — **not elementary** at a moving pole of any order (`log x/(∛(e^{x²} + 1) − 2)²`, `log x/(∛(e^{x²} + 1) + 3)³`);
(3) `D = c tᵏ Aˡ`, `gcd(n, deg A) = 1`, residual `B₁/A ≠ 0`: the proposal goes to a187's checker `krCert` (`krCert_correct`, either answer) when `l ≤ 2` — the proposer a187 lacked on three levels (`1/(eˣ + log log x)^{4/3}`: N in 1.7 s by this checker, measured on the decider).
The front end `Uni.uDecideKumH` (`uDecideKumH_spec`, the shape of `uDecideS_spec`; `uDecideKumHR_spec` after `w = x^{1/k}`) treats `j = 0` the same way first (`krHAuto_correct` does not need `j ≥ 1`), then by a187's `elM`; it answers "not elementary" as soon as one component `j ≥ 1` is refuted, without deciding the component `j = 0`.
In `rtb` the route (`PE.a220Kum?`, `a220RaceText`) is **not in the chain**: it runs in its own thread beside the routes of a182/a187/a190 and beside the full answer (`Main.lean`: `t220`, `withLimitRace`, the argument `tx` of `withTwo`/`withThree`, `a202Bud` for `--ref`/`--nocert` with `RTB_MSH` = 3 s), under the gates of a190's routes or `Uni.kumGateH` (one exponential, the radicand with `x` outside it). It never delays them: a "not elementary" is taken at once; an "elementary" is taken at once where the tool would refuse (`xlRefuse`), and elsewhere it is the decision beside the full answer, which is still awaited for its antiderivative until `RTB_MSE` (so no answer of the suite loses its antiderivative). Before a refusal the thread is awaited for at most `RTB_MSK` (3 s) more.
Decided in the four modes, without an answer before: the 27 new vectors (E: 1–5.5 s; N: 0.2–1.7 s on the VM). Not done: the antiderivative is not printed (the certificate `y θʲ` is known to the checker; `rtb` prints the decision and the theorem); several moving poles or a pole `τ` algebraic over `Fₘ` (a factor of degree ≥ 2 of `D`); `β = ⁿ√A(τ)` not rational for the N side (a213's proposer); a logarithm on top of the tower (w042); a sum of two different radicals (w038); a187's checker on poles of order ≥ 3 at the zeros of `A` (9 s and more: left to a190's criterion, which answers these in 0.4 s).

**The residue criterion on a curve over a logarithm or an exponential, after a Hermite reduction on the curve; one reduction modulo the curve, checked without fractions (a219; `Mixed/NKResGen219.lean`, `Mixed/NKResTower219.lean`, `Mixed/NKRedChk219.lean`, `Mixed/NKResProp219.lean`, `Mixed/FrontNKRes219.lean`, `CLI/NK219.lean`, standard axioms).**
a209's criterion is restated for any derivation `t′ = ω(t)` of the top generator (`Curves.CurveData.residue_quot_gen`, `residue_trunc_genD`, `Differential.not_const_of_bezoutE`): at an unramified finite place `(t₀, θ₀)` with `ω(t₀) ≠ 0`, a simple pole of `f = ∑ⱼ (fpⱼ/D) θʲ` has the residue `A(t₀, θ₀)/(ω(t₀) D′(t₀))`, and `f` has no elementary integral when it is not a constant (**`MTower.nk_not_elem_finResW`**, checker `FR.finResChkW`: over `t = exp u` the places are those with `t₀ ≠ 0` and `ω(t₀) = u′ t₀`; over a logarithm it is a209's statement). The reduction of the integrand modulo the curve is proposed once (`P219.redQ`: the inverse of the denominator by a remainder sequence with cofactors in `Fₘ[t][Y]`, one gcd) and checked once with polynomial certificates and the operations without normalization (`nkTrChkP`: `De · Ṽ ≡ R`, `De · ∑ fpⱼ Yʲ ≡ D · Nu`; **`MTower.nkTrP_eq`**); the routes of a189, a193 and a209 then run on the reduced pair `(∑ fpⱼ Yʲ, D)`, on which their own checks cost nothing. When `D` has a multiple root that is a finite place, unverified code proposes a Hermite reduction in the basis `1, θ, …, θⁿ⁻¹` (`P219.hermProp`: `D = U Vᵏ`, `Bⱼ ≡ −fpⱼ/((k − 1) U V′) mod V`, `W = ∑ⱼ (Bⱼ/V^{k−1}) θʲ`, repeated); the verified function forms `f − W′` (`nkSubW`, **`MTower.nkSubW_spec`**: `∫ f` is elementary iff `∫ (f − W′)` is, whatever `W`), checks the proposed coordinates (`nkTrChkP`) and runs the routes on them; when `f − W′ = 0` the answer is `W`. **`Curves.MT.Front.frontNK219_sound`**, **`frontNK219_valid`** (and `frontNK219Line_*` over the line of the CLI): every decision is correct and every antiderivative printed is valid, for every root `y` of the curve in every differential field generated by the tower and `y`. On the CLI (`a219NKText`, in the place of `a193NKText` in the where-chain): `1/(y − 1) − 4/(3(log(x)² − 2)) − 2 log(x)/(x(3y² + 1)(y − 1)²) where y³ + y = log(x)²` is not elementary (1.8 s; no answer in 120 s before), `−2 log(x)/(x(3y² + 1)(y − 1)²)` on the same curve is elementary with the polar part `(y² + y + 2)/(log(x)² − 2) = 1/(y − 1)` (0.8 s; refused before), `x/y − x/(3(exp(x)² + exp(x))) where y³ + y = exp(x)² + exp(x)` is not elementary (0.1 s; refused before), the level-2 input `1/(y − 1) − 4/(3(log(log x)² − 2)) where y³ + y = log(log x)²` takes 7 s (21 s before) and a209's vectors 0.3–0.5 s (1.9–2.8 s before). Not done: the poles at the ramified places (the Hermite reduction in the basis `θʲ` leaves there the factors of the discriminant in `D`, which no route treats), the places at infinity, the exponential forms the reading does not certify (`exp(2x)` beside `exp(x)`), curves with several places at infinity.

**Several radicals read on one curve by a checked primitive element; exp/log nodes over a curve without the generation side condition; a constant factor made of radicals (a229; `Mixed/MultiCurve229.lean`, `Mixed/MultiProp229.lean`, `Mixed/MultiCurve229Examples.lean`, `Mixed/CurveNodes229.lean`, `Mixed/ConstFactor229.lean`, `CLI/Multi229.lean`; standard axioms only).**
(1) *The reading (the "missing lemma 4" of the list above, in the form that needs no irreducibility).* An expression `e` whose nodes are radicals `R₁, …, R_k` (`R_j^{n_j} = a_j`, each radicand a polynomial in `x` and the earlier radicals, so nested radicals are included) is read on a curve `F(x, y) = 0` by a certificate `Uni.MC.Cert`: the radicals in the order of their dependencies, a primitive element `Y` (a polynomial in `x, R₁, …, R_k`), the curve `F`, and for each radical a pair `(G_j, d_j)` with `d_j(x) R_j = G_j(x, Y)`. The checker `Uni.MC.mChk` works with sparse polynomials in `x, R₁, …, R_k` rewritten modulo the relations `R_j^{n_j} = a_j` (`Uni.MC.red`, sound in every field where the relations hold: `ev_red`): it tests `F(x, Y) = 0` and `d_j R_j = G_j(x, Y)` by a zero test of the reduced polynomial (`isZ_ev`), and `d_j ≠ 0`. No irreducibility of anything is used: when the rewriting does not reach `0` the certificate is refused, and when it does the identity holds in every realization, whatever the degree of the field. **`Uni.MC.mRead_real`**: if `mRead c e = some e'` then in every differential field with `x' = 1` realizing `e` and generated by its nodes there is `y` with `F(x, y) = 0`, every element is in `C(x)(y)`, and the curve expression `e'` (an `EE`: the input with each radical replaced by `G_j(x, y)/d_j(x)`) has the value of `e`. **`Uni.MC.mDecideD_spec`**, `mDecideD_correct`: any decider correct on the models of a curve (`CurveCorrect`) gives a decider correct for the input (`UCorrect`). **`Uni.MC.mDecide_spec`**, **`mDecide_total`**: with the chain of curve deciders already proved (`linDecide`, the total `decideCurve`, `algDecideE` with the Eisenstein-separable certificate), the decision is total on the class `Uni.MC.mClass` (checked certificate, and the curve of degree one in `x` or in `clsCurve`). `#guard` examples: `√(x + √(x²+1))` on `y⁴ − 2xy² − 1 = 0` (`y` the outer radical, `√(x²+1) = y² − x`; the curve is of degree one in `x`, so every integrand on it is decided, but it has two places at infinity and no `curveCertC` certificate: it is in `mClass` by the degree-one branch, not by `clsCurve`), and `√(x³+1) ∛(x²+1)` on `y⁶ = (x³+1)³ (x²+1)²` (`y` the product; `curveCertC` certifies it, so the reading is in `clsCurve`; the interpreted total decision on that degree-6 curve did not end in 15 minutes, and `rtb` does not try it).
(2) *The proposer (not verified, its output goes through `mChk`).* `Uni.MC.propose`: for the candidates `Y` = the last radical, the product, the sum, a weighted sum, the minimal polynomial of `Y` over `ℚ(x)` and the expressions of the radicals are found by linear algebra over `ℚ(x)` on the powers of `Y` reduced modulo the relations (dimension `D = ∏ n_j ≤ 12`); a curve read by a quick route is preferred (`rtb` uses `Uni.MC.proposeQuick`: two radicals, the first checked candidate whose curve a quick route reads). Its completeness is not proved (a certificate exists whenever the tower of radicals is a field and `Y` generates it; the search is bounded).
(3) *exp/log nodes over a curve.* `Curves.MT.Front.exists_base_of_rawG`: a differential field with `x' = 1` and a root `y` of a geometrically irreducible curve carries the height-0 tower of `HasBase` (no hypothesis that the field is generated by `x, y`). **`algTotalN_spec`**, `algTotalN_some`: `algTotal` for expressions with exp/log nodes over the curve, in any field with the nodes realized and generated by `x`, `y` and the node values (`evNy`), with its antiderivative witness; `algDecideN_spec`, `algDecideNE_spec` (the certificates `curveChk`, `eisSepChk` discharge `GeomIrr`); `decideCurveN_total`, `decideCurveN_spec` (the total decision on `clsCurveN`). Library statements, not wired: the routes of `rtb` for `exp`/`log` over a `where`-curve (a210) are unchanged; what was missing for the raw data (the README's "raw-to-`MTower` realization theorem over a `HasBase` curve") is `natTowerG`/`algTotalN_spec`.
(4) *A constant factor made of radicals.* `Uni.CF.splitC` splits a product tree into the factors that are nonzero rational numbers and radicals of such (`121·√11`) and the rest; **`Uni.CF.constFactor_real`**: in every realization the first part is a nonzero constant (`constE_deriv`), the field is generated by `x` and the nodes of the rest, and the input has an elementary integral iff the rest has; `constFactor_correct : UCorrect D → UCorrect (constDecideD D)`.
(5) *In `rtb`.* `a229ConstPre` (every mode, before a216's product reading): a constant part with a radical beside at least two different radicals is set aside; the note states that a printed antiderivative is to be multiplied by `c`. This decides r1100 `121√11 x^{5/2}(7x²+5)/(3x²+2)^{9/4}` (not elementary, 30–60 ms in the four modes; no answer at 16 s before). `a229Text` (after an answer `unsupported`/`outside the class`/`no answer`, under a 3 s clock, `RTB_MS229`): the proposer, the checker, and, only when the curve is one that a quick route reads (`Uni.MC.quickCurve`: degree one in `x`, a radical in `y`, a radical in `x`), the reading printed in the `where` syntax, parsed back and compared with the checked `EE`, then decided by the curve routes of a202/a212 (`swapCurveText`, …). New decisions (each checked independently, `newvectors-checks.tsv`): `√(1+√(x³+1))`, `x/√(1+√(1+x³))`, `√(1−√(1−x³))`, `√(1+∛(x²+1))` not elementary; `√(1+√(x³+1))/x`, `1/(x√(1+√(x³+1)))`, `x⁵√(2+√(x³+1))` elementary; 0.1–1.0 s. Not decided: the curves that no quick route reads (`√(x+√(x³+1))`, `√(x²+√(x⁴+1))`, w190, w192: the general curve integrator has no clock and did not end on any of them, so the route refuses at once there), three radicals or more (`√(√(x²+1)+√(x²−1))`: not tried); r1300 (constant radicals inside the rational part: it needs the rescaling `x = αu`, not written).

**a234 — the Mordell–Weil leftovers (library only).** **New modules** (no existing file changed): `Mixed/UnifiedSqrtSumG.lean`,
`Mixed/Ell3CMSub.lean`, `Mixed/Ell3Twist.lean`, `Mixed/Ell3Abel.lean`.

* **`Front.sumWith_sound`**: on a tower with a square root `θ` on top, for any solver that is
  correct on `e₁θ`, `e₀ + e₁θ` has an elementary integral iff the answer is `true`
  (`kl_componentsW` one way, the sum the other). **`Front.keAllSolve_sound`**: the chain
  `keDecidePell` (odd degree) → `keDecideEvenG` → `keDecideEvW` → `keDecideEvWK` →
  `keDecideBr` meets the contract `SqrtPoleExpSoundE` (no parity hypothesis), so one front end
  serves the three cases. **`Uni.uDecideKSW_spec`** / `uDecideKSW_ok` (shape `UOK`) for every
  prefix function; `uDecideKS` (no prefix), `uDecideKSP` (prefix `preOf`). In the tool since a242: `Uni.uDecideKSg` (`Mixed/SqrtSumGate242.lean`, `uDecideKSg_spec`), `uDecideKS 3` behind the gate `e₀ ≠ 0`, the route `powKS` of `refTextE`.
  Measured: `x + 1/√(e⁵ˣ − e³ˣ + x²)` not elementary (`uDecideKP` alone: no answer),
  `eˣ/x + 1/√(…)` not elementary, `x + (√(…))′` elementary, and the same in even degree
  (`e²ˣ − eˣ + x²`) and with `A(0) = 0` (`e³ˣ + x eˣ`); 12 s each, of which 11 s of imports.
* **`Ell3.twist_indep`**, `galois_step`, `exists_sigma`, **`Ell3.abel3_points`**,
  **`Ell3.cm_key_sub`**: see above.

**Exact derivatives proposed and checked, after a211: nonzero tests, logarithms of sums, an opaque inverse (a222; `Mixed/ExactNZ222.lean`, `Mixed/ExactProp222.lean`, `CLI/Exact222.lean`, standard axioms).**
a211's search found the antiderivative of w474 and o031 and its check refused them, each on one
polynomial that no test knew nonzero; w497 had no proposal (an `asinh`). The tests of `RTX.nzE`
are eliminations, and an elimination cannot succeed on a polynomial with a repeated factor (every
eliminant keeps the factor): for `τ² + 1`, `τ = exp(i a)` with
`a = √(x² + 2)/((x + 3)(log(x² + 2) + 2))` (w474), the eliminant is the unreduced numerator of
`a′`, which has the factors `(log(x² + 2) + 2)²` and `(x + 3)²`; and they fail slowly (8.7 s, 29 s
on the VM; that is where a211's 10 s went). `Uni.NZ222.nzG` (`nzG_ne`) is a test in levels with
three new steps: **`nzAlg`** — `P` is proportional to the numerator of `c(B)` for a polynomial `c`
with rational coefficients and an expression `B` whose derivative has a numerator known nonzero
(if `P = 0`, `B` is algebraic over `ℚ`, so `B′ = 0`, `Differential.deriv_eq_zero_of_isAlgebraic`):
`τ² + 1` with `B = τ`, `asinh(x)² + 1`, the radicand of `√(1 + G²)`; **`nzFacC`** — `P` is a
product of polynomials known nonzero, the factors found by an untrusted exact division by the
sums inverted in the integrand and checked by multiplication; **`nzInv`** — the numerator of
`P · U` is known nonzero (`U = Y − G` for the argument `Y + G` of the logarithm of an `asinh`).
`RTX.nzRootW` (the norm over a square root) is kept, with the leveled test; the deep
eliminations (`nzT 2`, `nzD`) are not run.
The check `rtCheckG` (`rtCheckG_hei`) is `e − L − R − T = q F′` for some `q ∈ ℚ` (`propG`, a cross multiplication) in normal forms with this test, the
answers of the test on the numerators inverted computed once (the same numerator is inverted at
every occurrence), each distinct atom tested once (`fListU`: the nodes are listed with their
repetitions, 226 positions for o031), and the factors common to a numerator and a denominator
cancelled before the two sides are compared (`cancD`, `cancD_ok`: 354 and 765 terms become 4 and
45 on w474). **`rtCheckH`** (`rtCheckH_hei`) is the same identity when the argument `S` of a
proposed logarithm is not known nonzero (`log(1 + w²)`): the integrand and `S′/S` both have the
factor `1/S`, both sides are polynomials of degree at most `d` in `1/S` outside the nodes, and the
identity is checked with the constants `1, …, d + 1` in its place — no fact about `S` is used.
The search (`Uni.EP222.cands`, untrusted) is a211's with the logarithms of `Y + c G` (`Y` a square
root among the nodes, `G` a product of at most three factors, `c ∈ {±1, ±2, ±1/2}`: the shape of
`asinh`, `acosh`) and of `(1 + G)/(1 − G)` (`atanh`), and it gives the hints of the tests.
**`epDecideG_ok : ∀ cs, UOK (epDecideG cs)`**, `epDecideG_spec`, `EP222.epDecide_ok`. CLI
(`a222Text`, in a211's late hook of `Main.lean` in the place of `a211Text`, every mode, at most
10 s, `RTB_MSX`): the exact route; else the sum part by part as a211 reads it, **the reference
function called on a part only when the exact route has decided another part**, and no part
tried when a proposal for the whole input was checked and refused. An input without a proposal
leaves the hook after the search (milliseconds). Decided now in the four modes: w474 (E, 12 s on
the VM against 18 s undecided), w497 (N: the `asinh` part by this route, `x tan x` by `tDecide`),
`(asinh(x log x))′`, `(asinh(log x/(x + 1)))′`, `(asinh(eˣ/√(x² + 1)))′`, the tangent of w474 alone,
`(tan(√(x² + 1)/(log x + 2)) + log(log²x + x))′`, these plus `eˣ log x`, `x tan x` or `exp(x²)` (N),
and w146, w173, w190 of survey208; o040 and o046 take half the time (2.9 s and 4.6 s on the VM
against 6.3 s and 8.2 s; only the hook changed). On the 684 inputs of survey208 nothing is lost and the 51
undecided ones cost 567 s against 637 s. Not decided: o031 and w466/w502 (the check now has what
it lacked — `rtCheckH` for `1 + w²` — but a radical of a non-polynomial radicand, `∛(sin x)` or
`√(2 + cos(…)/(…))`, enters the normal forms only after `RNG`'s normalization, whose expression
has 654 and 184 node positions; behind a size gate, o031 in 6 s against 16 s; see
notes/survey194.md), `asinh(√x/(log x + 1))`. Only *elementary* is printed for the exact
derivative; the proposal is named in the certificate line.

**Recomputation in the reference chain (a225).** Four chains of the reference function rebuilt
the same data at every use in the compiled code, each time because a definition *returns a
function* (a table of flags as `fun j ↦ (… ).getD j false`, a memo): the table is then built
again at each look-up. They are replaced by versions that build the data once, proved equal to
the originals and installed with `@[csimp]`, so every theorem about the originals applies to the
values printed and no answer changes. (1) `Uni.TRX.rxDecide` (trigonometric functions of
radicals): the closure, the radicands and the flags of a context were recomputed for every root
of every plan and for every nonzero test, and `rnTr`/`rnIter` redid the same plans —
`Mixed/RadNormShare225.lean`, `Uni.TRX.rxDecideF_eq : rxDecideF = rxDecide`. (2)
`Uni.RTX.rtDecidePR`/`rtDecideE` and the exact-derivative route `Uni.EP211.epDecideL`: the flags
of a context were recomputed for every proposal and once per *occurrence* of a node —
`Mixed/RadTransShare225.lean`, `rtDecidePR_eq_rtDecidePRF`, `rtDecideE_eq_rtDecideEF`,
`EP211.epDecideL_eq_epDecideLF`, `EP211.epFirst_eq_epFirstF`. (3) `Uni.nestCert`: the three
tables of flags of the identity check `NE.idCheck` were rebuilt at every look-up of the normal
forms — `Mixed/NestFlagsShare225.lean`, `NE.findSCF_eq`, `nestCert_eq_nestCertF`. (4) the
ansatz `AP.propOf`: every term of a stage inverted its denominators at every point (a modular
power each) — `Mixed/AntiPropInv225.lean`, `AP.propOfF_eq`, `apProps_eq_apPropsF`. Times
(Hyperstack VM, 2.5–3 times slower than the Mac mini and loaded; seconds, `--ref`): the survey
inputs w466 `> 150 → 5.1` (the same refusal; 3.8 s of computation, then the wait `RTB_MSX` for
the exact-derivative route), w502 `> 150 → 10`, n233 `55 → 49` (`not elementary`; 82 before a217). The inputs of
the survey tables that still need more than 10 s in some mode, with the route where the time
goes, are listed in `notes/survey208.md` (section a225).

### Antiderivatives of the relation routes (a232)

The relation deciders (`uDecideRelTX`, `uDecideRelXEWK`, `uDecideRelX`, `uDecideRelMX`,
`uDecideRelMNX`, `uDecideRelB`, `uDecideRelK`) answer *elementary* after checking, in normal
forms, an identity `e = ∑ c D′/D + e′` (`REL.relCheck`, `RLT.relCheckT`) and then `e′ = 0`, or
`e′ = q F′` for a proposal `F` (`REL.exactK`), or a second relation on `e′`, or the value of
another decider on `e′`. In the first three cases the checks prove more than the decision, and
the tool now prints what they prove: `q F + ∑ c log D`.

`Mixed/RelAnti232.lean` has the same deciders returning that antiderivative:

* `REL.exactKQ` is `REL.exactK` returning the ratio `q` of its cross multiplication
  (`exactKQ_isSome`), with `REL.exactKQ_eq : e = (q F)′`; `REL.relCheck_eq :
  e = ∑ c D′ D⁻¹ + e′`; `RLT.relCheckT_eq : e = c U′ U⁻¹ − c Ū′ Ū⁻¹ + e′`.
* `RA232.uRelPA` (any list of proposals; `uRelEA`, `uRelMA`, `uRelMNA` are its instances for
  `relPropE`, `relPropM`, `relPropMN`), `uRelTA`, `uRelGA`, and the tool's instances `uRelXA`,
  `uRelXEWKA`, `uRelTXA`, `uRelMXA`, `uRelMNXA`, `uRelBA`, `uRelKA`.
* For each, `…_fst`: the first component **is** the old decider (`(uRelTXA e).map (·.1) =
  uDecideRelTX e`, …), so the decisions and every theorem about them are unchanged; and
  `…_anti`: when the second component is `some (G, Ls)`,
  `val e = (val G)′ + ∑_{(c, D) ∈ Ls} c · (val D)′ · (val D)⁻¹` in every differential field of
  characteristic zero with `x′ = 1` realizing the nodes of `e`, for any choice of the roots (the
  statement of `apRun_anti`).

Nothing is computed twice and nothing is differentiated or compared again: the antiderivative
is read off the certificate the decision checked. `CLI/Anti10.lean` prints it
(`elementary; antiderivative:`, the tag `[certified antiderivative: Uni.RA232.…_anti …]`). When
the remainder is decided by another decider (a Risch equation on the curve: `uDecideKEK`,
`uDecideKEW`, `uDecideKEWK`, `uDecideKP`, `uDecideKB`; `rtDecideE`, `uDecideS`, `uDecideTw`) or
after a twist by a constant (`uDecideKapRel`, `uDecideRelTK`), the answer is the decision alone,
as before. Of the 166 vectors answered *elementary* without antiderivative by these routes, 161
now print one (all checked independently by differentiation in sympy, as a test).

Under the reading `x = y + s` of a158 (`exp(x/2 + 1)`: the integrand is `e^D g(y)`) the printed
antiderivative is that of `g`; its line now says so (`elementary; antiderivative of g, in y
written x (by the reading, that of the input is exp(D) times it at y = x - s):`).

A curve `c log x = F(y)` read in the variable `y` (a202: `1/(x*(y - 1)) where y^3 + y = log(x)`)
gives an integrand in `y` and `exp(Q(y))`; when the reference function answers *elementary*
without antiderivative and the total integrator `integrateTF` answers on that reading, its
answer is printed in place of the bare decision (`a232TowerAnti` in `CLI/Where202.lean`:
`elementary; antiderivative of the reading, in the variable written x; tower: …`, certified by
`integrateTF_some` as on any exp/log input). 25 where-vectors gain their antiderivative.

`scripts/bench.py` counted an elementary answer complete when an antiderivative tag appeared
anywhere in it; in a sum of parts decided apart (`part k: …: elementary`) a tag inside a part
now covers that part alone (`has_anti`).

**`where` curves of degree one in one exponential, `exp(a) = P(y)`: the decision in the variable `y` (a233; `Mixed/ThetaStruct233.lean`, `Mixed/ThetaIrr233.lean`, `Mixed/ThetaDec233.lean`, `Mixed/ThetaTower233.lean`, `Mixed/ThetaRead233.lean`, `CLI/Th233.lean`, one hunk of `Main.lean`; on top of a223's four modules).**
On a curve `A₀(y) + c₁ t = 0` with `t = exp(a)` the top generator of the tower and `c₁` free of `y` (`y³ + y = x + eˣ`), a root `θ` is transcendental over the field `K` below `t`, `t = P(θ)` with `P = −A₀/c₁`, and the field of the integrand is `K(θ)` with the derivation `θ′ = Gn(θ)/Gd(θ)` of a223. The integrand, a polynomial in `y` once `t = P(y)` is substituted (no `y` in its denominator), is decided there, without the curve machinery over `t`:
(1) *The Liouville theorem in `θ`* (**`Differential.theta_liouville`**, `Mixed/ThetaStruct233.lean`): for `Δ = Gd·D` on `K[θ]`, `ΔP = η Gd P` (`η = a′`), `Gd`, `Gn` coprime, `y′ = jηy` without solution in `K` for `j ≥ 1`, and `P = p q₀^μ` with `q₀` irreducible (a single place above `t = 0`): an elementary integral of `Fp(θ)` over `K(θ)` forces `Gd·Fp = ΔW + Gd·(∑ cᵢ eᵢ′/eᵢ + γ (η − p′/p)/μ)` with `W ∈ K[θ]`, `eᵢ ∈ K` — the only special prime is `q₀` (`dvd_of_darboux`), the normal primes carry no pole and no residue. The coefficients of `W` then solve Risch equations over `K` from the top down (`Th233.rde_of_form`: `b′ + (i/n)(η − pₙ′/pₙ) b = g`, the homogeneous equation without solution, so `b` is forced).
(2) *The decision* (`Curves.MT.T233.thRun`, **`th_E`**, **`th_form`**; over the tower **`Curves.MT.thT`**, `MTower.thT_E`, `thT_nec`, **`thT_decides`**): the loop solves these equations with `prdeC` (its refusals are trusted, its solutions are not: the final identity `Gd·Fp − ΔW = Gd·r`, `r` without `y`, is checked exactly), and `∫ r` goes to `elMWFR` one level down. "Elementary" needs no gate (`thT_pos`: `f = (W(y))′ + r`). "Not elementary" needs the single place above `t = 0`, proved for `P = κ(α(y) + c + d x)` at level 0 over the line — `κ`, `d` nonzero constants, `α` monic with constant coefficients — in every realization, over every field of constants (**`Th233.irr_const_add_x`**: a polynomial of degree one in `x` with coprime coefficients is irreducible over `C(x)`, by exchanging the variables and Gauss's lemma; `MTower.thIrr_spec`).
(3) *The command line* (`a233ThetaText`, `Curves.MT.Front.frontThG`, **`frontThGLine_sound`**: for every root `y` of the curve in every differential field generated by the tower and `y`, the integral is elementary iff the answer is `true`): after the other routes, in every mode, when the answer so far is a refusal on a `where` input; one node `exp(a)`; own thread, at most `RTB_MS233` = 5000 ms; `none` at once otherwise. `y`, `y²`, `x y`, `y/x where y³ + y = x + eˣ` and 21 more: "not elementary" in 0.05–0.7 s on the VM (refused before); `y(1 − eˣ) + x² eˣ where y³ + y = x − eˣ` and 8 more: "elementary" with `W(y) + ∫ r` printed (the theorem, `frontThGLine_sound`, is the decision; `MTower.thT_E` is the identity `f = (W(y))′ + r` for the `W`, `r` that `thT` returns, but no theorem is stated about what `frontThG` hands to the printer, and the printed line is assembled by unverified code). 34 new vectors (25 N, 9 E), each with an independent check (sympy: the derivative of the printed antiderivative along the curve, exactly; for N a bounded linear search for `W`, `r` that finds none, and finds one on each E vector).
Not decided: `y³ − y eˣ = x` (the coefficient of `eˣ` has `y`: `t` is a rational function of `y`, two places at infinity), `y³ + y² = x² eˣ` (two places above `t = 0`: the Liouville form has more special primes), integrands with `y` in the denominator (Hermite reduction and residues in `θ` at the normal primes), "not elementary" above level 0 or for other `P` (the irreducibility of `P` over `K` is the missing certificate), the two-node case.

**Sines and cosines of an argument in several generators of a tower (a231).**
`sin(exp(x) + exp(x^2))`, `sin(x*log(x) + exp(x))`, `cos(x*exp(x) + log(x))/x`,
`sin(exp(x) + log(x))^2`, `sin(log(log(x)) + exp(x))` — formerly "unsupported: trigonometric
functions of these arguments" — are now decided, both answers by theorem. The expression is a
polynomial in `sin u`, `cos u` (one argument `u`) with coefficients in a tower of exponentials
and logarithms over `ℚ(x)` of any height; it is read through `t = exp(i u)` (the reading is
inside the theorem, `Uni.runTrigG_spec`) as a Laurent polynomial `c₀ + Σ cₙ tⁿ` with
`cₙ = aₙ + i bₙ`, `aₙ, bₙ` in the real tower. Requirements, all checked by the decider: `u` is a
polynomial in the last generator `θ` of the tower and `u′` has positive degree in `θ`; `u′` is
not a rational combination of the derivatives of the generators (`indepOK`, by the relation
finder `mrel`: the certificate that `t` is transcendental with no new constant over the tower
with `i` adjoined). Then the integrand is elementary iff each Risch equation
`y′ + i n u′ y = cₙ` (`n ≠ 0`) has a solution in the tower with `i` adjoined — decided by
division from the top in `θ` (`MTower.rdeTop_iff`: the non-cancellation regime, for `θ` a
logarithm or an exponential) — and `c₀` is elementary (`elM`). The complex coefficients are
pairs of real codes in the same field (`CField.cplx`, sound because no real code has the value
`i`: `MTower.pair_inj`), so no new tower type is needed. Theorems: `MTower.trigTop_sound`
(tower level), `Uni.TT231.trigTopU_ok : UOK (trigTopU b pre N)` (expressions),
`Uni.TT231.tDecideTop_spec` (in every differential field with `S′ = u′C`, `C′ = −u′S`,
`S² + C² = 1`). Route `a231TrigTopText` (`CLI/Trig231.lean`), tried in every mode on an input the
other routes leave undecided, behind a syntactic gate (one trigonometric argument, at most four
nodes, all exponentials or logarithms) and for at most 2.5 s (`RTB_MS231T`). Not covered: several
trigonometric arguments, `tan` and denominators in `sin u`, `cos u`, an argument that is not a
polynomial in the last generator (`sin(log(x + log(x)))`), `u′` of degree 0 in every generator
order, radicals of trigonometric functions.

**Two cheap readings (a231).** `exp`, `tanh`, `cosh`, … of `k log x + c` (`k` an integer, `c`
without `x`) are rational functions of `x`: `Uni.llDecide_spec` (`tanh(log(x) + 1)*tanh(2*log(x)
+ 2)/x`, survey208 t018). Sines and cosines of integer multiples of one polynomial argument
(`cos(3*x + 2)^3/sin(6*x + 4)^(11/2)`, r4004) are written in `S = sin u`, `C = cos u` by the
addition formulas and decided by `Uni.subTXG` (`subTXG_spec`); the identification of `sin(k u)`
with the addition formula is the reading `PE.toTE` already makes for `k x`, and is stated on the
answer line. Route `a231Text` (`CLI/Read231.lean`), at most 3 s (`RTB_MS231`).

**Hypotheses turned into theorems about the functions (a228).** The answers that used to be
printed "under the hypothesis RealBranch / ProdBranch / ExpInv", "under ExpHom and LogQ", "under
LogLin only", and the readings that were only compared at sample points (`ueGuard`), now carry a
proof for the complex functions near a checked rational point `z0`. For each hypothesis there is
a theorem in the differential field generated over ℂ by the germs at `z0` of `x` and of the node
functions (`Mixed/HypReal228.lean`: `realBranch_R`, `prodBranch_R`, `expInv_R`;
`Mixed/HypRealModel228.lean`: `expHom_R`, `logQ_R`, `logLin_R`), and for each decider that used the
hypothesis a theorem `D e = some ans → Good z0 e → (checks) → (ans = true ↔ the function of e has
an elementary integral near z0)` (`brDecide_real`, `axQ1_real`, …, `cbDecideT_real`,
`ceDecide_real`, `cnDecide_real`, `logLinDecide_real`, `lpDecide_real`, `poleDecide_real`,
`prodLLDecide_real`). The point is found and checked by the tool as `Uni.RM.goodChk` does
(interval enclosures; `Uni.HR.brOK`, `pbChk` for the signs of a branch plan); when no candidate
point passes, the old "under the hypothesis" text is printed unchanged. The readings of the powers
(`x^(x+2)` as `x^x·x·x`, `exp(log(x)/k)` as `root(k, x)`), of radicals of proportional radicands
and of folded negated constants are proved by a checker of two expressions (`Uni.HR.feq`,
`Mixed/PowRead228.lean`). On the 212 vectors of the test file that carried one of these tags, 204
now state the theorem (RealBranch 110 of 118, ProdBranch 11/11, ExpInv 5/5, ExpHom and LogQ 34/34,
LogLin 26/26, sampled readings 18/18); the 8 left are roots of radicands that are negative on the
whole real line (5) and readings beside sines and cosines (3). No answer changes. Schanuel's
conjecture enters only through `Uni.RM.realizes_R` and `Uni.logQ_real`, in
`Mixed/HypRealModel228.lean` (listed in `schanuelModules`); no decider uses it.

**Certificate search on radical curves without recompiling the integrand (a224).** The two
slowest vectors of every mode, `root(2x^6+1, 6)` and
`x*y/(y + x) where y**3 = -x**3 + 2*x**2 + 3*x + 1`, spent their time compiling the same
expression trees again and again while candidate certificates were run. Three changes, none of
which changes an answer: (1) `comp0`, the compiler of an expression tree into the function field
of a curve, runs as `comp0S`, which keeps a table of the subtrees already compiled (hash, then
equality of trees; at most 1024 entries) — `comp0_eq_comp0S : @comp0 = @comp0S` is a `@[csimp]`
equality, so every theorem about `comp0` is about the code that runs
(`Mixed/FrontExpr.lean`); (2) a certificate `quotT` (a change of variables followed by an inner
certificate) runs its inner certificate first and the six identities of the change of variables
only when the inner certificate has ended — `KumCert.run_eq_runL : @KumCert.run = @KumCert.runL`,
also `@[csimp]` (`Mixed/KumCert.lean`); (3) the untrusted search `KS.kumCertsT`/`searchKS`
(`Mixed/KumSearch.lean`) is split into a plan that does not depend on the pass (`KS.kumPlanC`:
the list of certificate generators and of changes of variables for one curve and one integrand)
and an interpreter with a state (`KS.kumCertsM`, `KS.kumCertsAll`): the plan of a curve is made
once for all passes, a curve reached again through another chain of changes of variables is not
searched again once all its certificates have failed (the chain is still checked, lazily), and
the certificates of a new curve run on the canonical form `Σ Rⱼ(x) yʲ` of the integrand behind an
identity change of variables instead of on the substituted tree. The search stays untrusted:
`KumCert.run` decides, as before (`kumDecideTotalS_eq`). Times on the build VM under load
(default / `--total` / `--ref` / `--nocert`, seconds): `root(2x^6+1, 6)` 16 (no answer) / 16 (no
answer) / 18.5 / 18.6 → 4.1 / 3.7 / 3.6 / 3.5 (not elementary);
`x*y/(y + x) where y**3 = -x**3 + 2*x**2 + 3*x + 1` 16 (no answer) / 16 (no answer) / 18.3 /
18.4 → 7.6 / 7.3 / 7.5 / 7.4 (not elementary). The Mac mini is about 2.8 times faster than the
loaded VM on these.

**Non-Kummer curves over an exponential: fast rows, candidates beyond the box, and the constant
curves with their completeness theorem (a230).** Three changes to the front end `frontNKExp` of
a210/a218 (`y where yⁿ + … = …` over `eˣ`, a single place above `t = ∞` and above `t = 0`); the
statements are those of a218, proved again for the new function. Times are on the shared VM
(about twice the Mac mini), before = faf1f18 + a218.
(1) *The derivation matrix on fractions reduced by the checked fast reduction.* `exactTG`
computed the powers of `θ`, their derivatives and the change of basis with the operations `MOr`,
which run the executable Euclidean algorithm after every operation (15 ms for one product of
entries of a cubic, seconds with `x` in a coefficient). `exactTGQ` (`Mixed/NKExactTGQ230.lean`)
is the same computation over `MOq`: every fraction is reduced by `redFZ`, a proposed gcd with
the identity `A′ B = A B′` checked (`redFast`, a zero numerator read as the code of zero).
`exactTGQ_correct` is the statement of `exactTG_correct`; `nk_iffTEVQ`, `exactTLEVSWQ_valid`
and the front end `frontNKExp230W` (`frontNKExp230WLine_sound`, `frontNKExp230WLine_valid`)
follow. (2) *Candidates.* `candsE230` (`Mixed/NKCand230.lean`, unverified, every candidate
checked by the exact test): a third basis `θⁱ/t^{⌊i d₀/n⌋}` normal at `t = 0`; the shifts
`⌊i d/n⌋`, `⌈i d/n⌉` read on the degrees before the box of a210; the degree test of the exact
test made in the proposer (0.1 s instead of 3 s for a shift that the exact test refuses); the
indicial bound guessed `0` and left to the exact test (it was computed twice). The box of a210
is not complete, even on cubics with constant coefficients: on
`y where y^3 + exp(x)^3*y = exp(x)^4 + exp(x)^7` both of its bases have a pole at `t = 0`, and on
`y where y^3 + exp(x)*y^2 + exp(x)^3*y = exp(x)^2 + exp(x)^5` the powers of `y` need the shifts
`(0, 2, 3)`; `frontNKExp` of a210 returns no answer on either (3 s and 84 s), the new front end
answers "not elementary" in 4.5 s and 8.5 s. Before/after: `y where y^3 + x*exp(x)*y = exp(x) +
exp(x)^2` 12.4 → 3.1 s; `-exp(x)^2*y^2 + (exp(x) + 4*exp(x)^4)*y where y^3 + exp(x)^2*y = exp(x) +
exp(x)^4` 10.9 → 5.2 s; `y where y^3 + exp(x)*y = exp(x) + exp(x)^4` 12.4 → 4.5 s;
`y where y^3 + (exp(x)+exp(x)^2)*y = exp(x) + exp(x)^4` and `y where y^5 + exp(x)*y = exp(x) +
exp(x)^2`: no answer at the 16 s clock → 3.9 s and 12 s. (3) *Constant curves, with
completeness* (library, not called by the command line). `preTRE` proposes the parameters of
`exactTRE` (basis normal at `0`, `N₀ = n`, shifts `⌈i d/n⌉ − ⌊i d₀/n⌋`, the permutation that
orders the basis at infinity), and `frontNKExpC` (`Mixed/FrontNKC230.lean`) compiles a typed
curve to `searchTREP`. `frontNKExpC_sound`: every answer is correct. `frontNKExpC_decides`:
when the gate `frontNKExpCGate` holds (the tower is certified, the two shapes hold, the
coefficients of the curve are polynomials in `t` with rational coefficients — `constCurveC`),
then for every realization there is a bound from which the front end answers, correctly
(`nk_decidesTREP`). `frontNKExpC` answers on the seven cubics tried (by the first candidate of `preTRE` on the three inspected;
6–31 s: `exactTRE` still runs on the slow rows), and its answers agree with (1)–(2).
Not done: the indicial bound `indBound2` is now the cost of this route (2.5 s when the
denominator of the matrix has degree 6, 70 s at degree 8: `y where y^3 + exp(x)*y = exp(x) +
exp(x)^5` still has no answer in time); a completeness proof for the new candidates.

**The total decision, extended to the inputs of `uDecideS` and `uDecideSQ`: `ProblemW.decideClass_spec` (a235; `Mixed/CompleteXW.lean`, `Mixed/CompleteXS.lean`, `Mixed/CompleteXY.lean`, `ClassEval.lean`, `scripts/census/`, `notes/totality-census.md`, standard axioms; library only — the tool computes nothing new).**
(1) *Why these routes had no class.* In `--nocert` the route `uDecideS` is `uDecide` without its search, which is total on `uClass`; the vectors it answers outside every class are outside because the tool **reads the input first** (a curve `where` in the variable `y`, a product of two square roots as one), so a class for them is a class for the reading. `uDecideSQ` (`e₁ √a` over one exponential) mostly answers by a Manin certificate found by a search; two of its routes need none.
(2) *Classes with an existence theorem.* **`CW.decLog_total`**: an integrand in `x`, `y`, `log x` on the curve `log x = Q(y)` (a202's reading), class `CW.clsLog` = the reading exists and the tree read is in `clsU2`. **`CW.decExp_total`**: an integrand in `x`, `y`, `exp(j x)` on `N(y) = eˣ M(y)` (a197/a215's reading), class `CW.clsExp` = the reading `CW.rdE` exists, the checks `EC215.ecrOK` pass with the Bézout pair the class computes, the tree read is in `clsU2`; `CW.rdE_val` makes the theorem one about the integrand as given. **`mono_pfRd`**: a product of two square roots read as one fresh square root (a165's `pfRun`), then `clsU2`. **`uDecideSQ_total`** on `clsSQ = clsSQC || clsSQR`: `a` of degree 2 in the exponential and no pole (the conic `keConic`; `keConic_isSome`), or poles one of which has a non-constant squared residue (`kxDecidePellE` without certificate); the class is the front end run with a *dry solver* (`conicDry`, `resDry`) that only tests the conditions under which the real solver answers (`frontSqrtPEvenWith_dom`, `runSqrtG_dom`): no Risch equation, no search.
(3) *The theorem.* `ProblemW` adds to `ProblemX` the kinds `uni` (decided by `decW`: `decU2`, then the fresh product, then `uDecideSQ`; class `clsW`), `logCurve`, `expCurve`. **`ProblemW.decideClass_spec`**: on `ProblemW.cls` the total decision is `true` exactly when the value has an elementary integral, in every model in `Type`; `ProblemW.cls_X`: the class contains `ProblemX.cls`.
(4) *Measure.* On the 6522 distinct formulas of `tests/integrals.txt` at 05ba615 (6531 lines): `ProblemX.cls` 3411, **`ProblemW.cls` 3564 (153 more)**: `clsLog` 49, `clsExp` 49, `clsSQC` 27, fresh products 15, `clsSQR` 13; 7 unknown (class check over the limit), 2951 outside. Of the vectors answered by `uDecideS` in `--nocert`, 80 of the 184 outside are now in the class; of those answered by `uDecideSQ`, 26 of 94. (The "3373 of 6296" of a227 is 3373 of the 6287 distinct formulas of faf1f18.) *Check.* `clseval --run` on the 153 new vectors, 300 s each: **147 give the expected answer, 0 another answer, 0 no answer, 6 exceed 300 s** (fresh products).
(5) *Not done, and why.* The 68 other vectors of `uDecideSQ` need a Manin certificate: its existence is the theorem of the kernel of Manin's map, not in the library. The 104 other vectors of `uDecideS`: readings that compare the answers of two branches (`sqrt(x^2)`), sums decided part by part across routes, curves read through `ecrSpecN` / `xrSpecN` (no theorem about the integrand as given), readings with a numerical guard. `Main.lean` is not changed.

**The route `nestXDecideN` and totality; the tool says when the input is in the class decided totally (a236; `Mixed/CompleteNX.lean`, `CLI/Class236.lean`, three hunks of `Main.lean`, `clseval --nx`; `notes/totality-census.md`, last section; standard axioms; no verdict of the tool changes).**
(1) *No theorem of existence is possible for `nestXDecideN` as it is.* At depth 1 (the route `nestQ` of the tool, `nestQCert`) the certificates are the exact derivatives `f = q F′`, and the candidates `F` are proposed by a least squares fit in floating point (`exCands`: `solveQ`, `lsq`, `ratioQ`). The operations of `Float` are opaque to the kernel, so no statement "`exCands f` contains …" can be proved for any `f`. Proved instead: **`nestXDecideN_one_iff`** — `nestXDecideN 1` answers *exactly* when `exCands (push f)` lists a candidate without remainder that passes the exact check `exROK`; `nestQCert_isSome_iff`, **`nestQCert_iff_nestXDecideN_one`** (the tool's route answers on the same inputs; `idCheckQ_of`, `exROKQ_of`: the checks returning their ratio answer wherever the Boolean checks hold); `nestXDecideN_of_cand` (such a candidate suffices at every depth). The floats are the only unproved link.
(2) *A proposer without floats, and its class.* `exCandsX` / `exFindX` / `nestQX`: the candidates `(t/u′)·u` with the factors of `u′` cancelled against equal factors of `t` or against proportional ones by the exact identity check (`ratioX`, in place of the numerical `ratioQ`), and, in place of the least squares, the one combination "every term of the sum is an exact derivative" (`exSumX`); everything is checked by the same `exROKQ`. **`NE.clsNX f := (nestQX f).isSome`**, the decider `nxDecide` (`nestQX`, else `nestQCert`): **`nxDecide_total`**, `nxDecide_spec`, `nxCert_spec` (with the antiderivative `q F`), `nxDecideClass_spec`, `nxDecide_of_nestXDecideN` (it answers wherever `nestXDecideN 1` does). `clsNX` is computed in exact arithmetic, but it is the run of a search with a check, not a syntactic family: a syntactic class needs the completeness of the normal form `EX.nf3` (equal values ⟹ the check passes), which the library does not have. *Measure* (`clseval --nx`, the input as parsed): of the 195 vectors the census gives to `nestXDecideN 1`, **151 are in `clsNX`** (`nestQCert` answers 182 of them; of the 12 of the depth-5 search, none). The exact search is slower than the float route when its first candidates fail (median 0.16 s, worst 35 s on a loaded VM), so it is not a route of the tool and `clsNX` is not printed by it.
(3) *The class line.* On an answer with a verdict `rtb` appends `[total class: the input as parsed is in Uni.ProblemX.cls …]` when `RTB.CLI.a236Find` finds the problem in the class; **`a236Find_cls`** proves `q.cls = true ∧ q.run.isSome = true` for the problem found (the readings of `ClassEval.lean`; `a236QuickU`: the checks of `clsUX` cheapest first, `a236QuickU_cls`). **The class functions are not cheap** (a rational function 0.1 ms, one square root up to 19 ms, one cube root up to 0.35 s, `√` over exponentials often more than a second; 445 of 1283 measured class members under 5 ms): a syntactic test under 5 ms would cover little. So the test runs *beside* the answer in its own thread (`a236Start`), is consulted when the answer is ready, given at most 5 ms more, then abandoned (`a236Finish`); a syntactic gate (no `where`, ≤ 300 characters, ≤ 6 distinct nodes, no root of order above 4, ≤ 4 trigonometric arguments) bounds the abandoned work. The answer waits at most 5 ms for the test (measured against the binary of 05ba615 on 297 vectors, best of three runs each, loaded VM: +0 ms median and +9 ms at the 90th percentile on the answers under 50 ms, +0.9 % on the sum); the test reads the input alone, so no verdict changes. **No line does not mean outside the class** (outside the gate, or the test slower than the answer), and the line is not deterministic when the two take about the same time. *Count* (VM, 6531 vectors): the line is printed for **2975 vectors in the default mode**, 2977 with `--total`, 2833 with `--ref`, 2819 with `--nocert` (2772 formulas in all four, 3002 in at least one); about 87 % of the vectors that the census of a227 puts in the class, and none that it puts outside. Four modes: wrong 0, timeout 0; the vectors without answer (10, 11, 3, 4) sit at the clocks of the VM (15–16 s; one `where` vector refused after 7 s) and behave the same with the binary of 05ba615 (rechecked side by side, twice each). `clseval --nx "<formula>"` prints `clsNX` and whether `nestQCert` answers.

**`where` curves `exp(a) = p ∏ (y − a_j)^{μ_j}`: the decision in the variable `y` with several places above the exponential; a219's front end with its exact part last (a241; `Mixed/ThetaStruct241.lean`, `Mixed/ThetaDec241.lean`, `Mixed/ThetaTower241.lean`, `Mixed/ThetaRead241.lean`, `CLI/Th241.lean`, `Mixed/FrontNK241.lean`; hunks of `CLI/NK219.lean`, `CLI/Where202.lean`, `Main.lean`; on top of a233).**
(1) *Several special primes* (**`Differential.theta_liouville_multi`**, `Mixed/ThetaStruct241.lean`). In a233's setting — a curve `A₀(y) + c₁ t = 0`, `t = exp(a)` the top generator, a root `θ` transcendental over the field `K` below `t`, `Δ = Gd·D` on `K[θ]` — a233 asked for a single place above `t = 0` (`P = −A₀/c₁ = p q₀^μ`). Now the special primes are a finite family `q_j` with `Δq_j = q_j Λ_j`: an elementary integral of `Fp(θ)` forces `Gd·Fp = ΔW + Gd·∑ cᵢ eᵢ′/eᵢ + ∑_j γ_j Λ_j`, `W ∈ K[θ]`, `eᵢ ∈ K`, the `γ_j` constants. With `P = p ∏ (Y − a_j)^{μ_j}`, the `a_j ∈ K` distinct, the relation `∑ μ_j Λ_j = Gd (η − p′/p)` (`η = a′`) removes the last prime.
(2) *The decision* (`Curves.MT.T241.thRunM`, **`th_EM`**, **`th_formM`**; over the tower **`Curves.MT.thTM`**, `MTower.thTM_E`, `thTM_nec`, **`thTM_iff`**, **`thTM_decides`**; any level, any base curve). The gate divides `Gd = ∂_Y A₀` and `Gn` by a common factor, proposed and checked (`thGateR`, `gateR_spec`: a233's gate failed on every `P` with a multiple root). The roots and the linear forms `ℓ_r` with `ℓ_r(Gd) = 0`, `ℓ_r(Λ_j) = δ_rj` are proposed and checked (`mGate`, `mGate_spec`). After a233's loop for `W`, the remainder `R = Gd·Fp − ΔW` has `γ_r = ℓ_r(R)`; the checks are `γ_r′ = 0` and `R − ∑ γ_j Λ_j = Gd·ρ`, `ρ ∈ K` (`finOK`). Then `∫ f` is elementary iff `∫ ρ` is, which `elMWFR` decides one level down; a refused Risch equation or a failed check is "not elementary" (the solver's refusals are trusted through `slvT_none`, its solutions are not).
(3) *The command line* (`a241ThetaText`, `Curves.MT.Front.frontThM`, **`frontThMLine_sound`**: for every root `y` of the curve in every differential field generated by the tower and `y`, the integral is elementary iff the answer is `true`): in a233's hook, after `a233ThetaText`, same thread and clock (`RTB_MS233`); one node `exp(a)`, the integrand a polynomial in `y`, and `P` split over `ℚ(x)` with at least two roots — the roots found by unverified code (`Curves.MT.P241.roots`: a rational root at a point lifted as a power series), `none` at once otherwise. `y`, `y² + y where y³ + y² = x² eˣ`, `y where y³ − x² y = eˣ`, `x y where y³ − x y² = exp(x²)`, `y where y⁴ − x² y² = eˣ`: "not elementary" in 0.8–1.2 s on the VM (refused before); `(y+1)(x+2)/(2x) where y³ + y² = x² eˣ`: "elementary", `(3/2) y + log(y)`. The answer line of an elementary answer says "decision": the printed constants and logarithms are those of the function, but `thTM_E` states their existence only. 9 new vectors (4 E, 5 N), each with an independent check (sympy: the derivative of the printed antiderivative along the curve, exactly; for N a bounded linear search that finds nothing and finds the answer on two E vectors).
(4) *a219's front end, the exact part last* (`Curves.MT.Front.frontNK241`, **`frontNK241Line_sound`**, **`frontNK241Line_valid`**, `Mixed/FrontNK241.lean`). After a checked Hermite reduction with a remainder, a189's exact part (`exactTLSWF`, no clock) is not run by `frontNK241`; the command line uses it under the time limit, so the routes of a210 are tried before it, and when nothing answers and the gate of that route holds on the remainder (the refusal says so) the whole `frontNK219` runs last, in its own thread, for at most `RTB_MS241` = 10000 ms. `2 log(x)/(x(3y²+1)) − 2 log(x)/(x(3y²+1)(y−1)²) where y³ + y = log(x)²`: "elementary" in 4.3 s by the derivative reading (7.1 s before, by the exact part; no answer at the clock when a219 measured it); an input that only the exact part decides: 7.3 s before, 9.7 s now; the refusals of this class are unchanged (3.4–3.9 s) and stay refusals when the last run does not end. `RTB_NK241=0` and `--no-limit` give the order of a219.
Not decided: `y³ − y eˣ = x` (the coefficient of `eˣ` has `y`), roots of `P` outside `K` (special primes of higher degree need an irreducibility certificate), integrands with `y` in the denominator, two nodes, and the ramified and infinite places of a219's list.

**Products of sines and cosines of different arguments over a tower (a240).**
`sin(exp(x))*cos(exp(x^2))`, `sin(x*log(x) + exp(x))*cos(exp(x))`,
`log(x)*sin(exp(x))*cos(x*exp(x))`, `sin(x*exp(x))*cos(log(x)*exp(x))*sin(exp(x))`,
`sin(exp(exp(x)) + log(x))*cos(x*exp(exp(x)))` — formerly "unsupported" — are now decided, both
answers by theorem. The expression is a polynomial in the `sin(k u_s)`, `cos(k u_s)` of one, two
or three arguments `u_1, …, u_r`, with coefficients in a tower of exponentials and logarithms
over `ℚ(x)` of any height. It is read through `τ_s = exp(i u_s)` (the reading is inside the
theorem, `Uni.runTrigN_spec`) as a Laurent polynomial `c₀ + Σ_m c_m τ^m` in several variables,
`c_m = a_m + i b_m` with `a_m`, `b_m` in the real tower. Requirements, all checked by the
decider: the `u_s` are polynomials in the last generator `θ` of the tower; no rational relation
among `u_1′, …, u_r′` and the derivatives of the generators involves a `u_s′` (`indepM`, by the
relation finder `mrel`: the certificate that the `τ_s` are independent exponentials with no new
constant); for every monomial `τ^m` that occurs, `(m·u)′` has positive degree in `θ`. Then the
integrand is elementary iff each Risch equation `y′ + i (m·u)′ y = c_m` has a solution in the
tower with `i` adjoined and `c₀` is elementary (`elM`). The criterion is one abstract theorem
on a chain of independent exponentials over a differential field, `RTB240.liouP`
(`Mixed/MultiExp240.lean`: from a Liouville form over `F(τ_1, …, τ_r)` to a solution of every
equation in `F`, by induction on `r` with the Laurent structure of the solutions of
`y′ + g y = A(τ)/τⁿ`), and `MTower.trigMulti_sound` (`Mixed/TrigMultiDecide240.lean`) for towers;
`Uni.TM240.trigMultiU_ok : UOK (trigMultiU bs pre fast N)` for expressions and
`Uni.TM240.tDecideMulti_spec` in every differential field with `S_j′ = u_j′ C_j`,
`C_j′ = −u_j′ S_j`, `S_j² + C_j² = 1`. The equations are solved by a231's division from the top
(`rdeTop`) or by the same loop on reduced fractions (`rdeTopN`, `Mixed/NormOps240.lean`:
`MTower.rdeTopN_isSome` — the two succeed on the same equations — and `rdeTopN_iff'`); `rtb`
runs the two side by side (`a240Race`) and takes the first answer, each being a theorem
(`rdeTopB_iff'`). The reduced loop removes the "performance hole" of a231 (two exact
derivatives that took 37 s and more than 100 s: now decided, 3.2 s and 5.7 s in all on the VM); the
unreduced one stays faster on small data. Route `a240TrigMultiText` (`CLI/TrigMulti240.lean`),
tried in every mode on an input the other routes leave undecided, behind a syntactic gate (no
nested sine, at most three arguments up to rational multiples, at most four nodes, all
exponentials or logarithms) and for at most 2.5 s (`RTB_MS240`; `0` switches it off); it
contains a231's one-argument route, which is not tried after it when it runs out of time. Not
covered: a monomial `τ^m` whose `(m·u)′` has degree 0 in the last generator for every order of
the generators (`sin(exp(x) + log(x))*cos(exp(x))`: the term `exp(i log x)`); arguments with an
integer relation that are not multiples of one another (`sin(a)*cos(b)*sin(a − b)`); `tan` and
denominators in the sines and cosines; nested sines; radicals of trigonometric functions.

**The indicial bound of the exact test over an exponential, faster; `exactTRE` on the fast rows
(a237).** The exact test over an exponential bounds the natural roots of the indicial norm
`ρ(k) = det multMat(q, det(A₀ − k dq I))`, interpolated at `d n + 1` points (`d = deg q`, `n`
the degree of the curve), each value a determinant of size `d`. That determinant was a Laplace
expansion recomputing every minor (`≈ e d!` products): 2.8 s at `d = 6` and 77 s at `d = 8` on
the shared VM, more than the route's clock. Two changes, no statement changed.
(1) *The minors once.* `detF237` (`Computable/DetFast237.lean`) is the same expansion with the
minors of the last rows kept in a table indexed by the set of columns (`d 2ᵈ⁻¹` products). It is
proved **equal** to `detF` for arbitrary operations (`detF_eq_237`, no ring law) and handed to
the compiler (`detF_eq_detF237`, `@[csimp]`; one import line in `Computable/SysIndC.lean`), so
every determinant of the library compiled above that file runs it: 77 s → 3.4 s for the bound
at `d = 8`.
(2) *Elimination.* `indBound237` (`Mixed/SysIndG237.lean`, on `Computable/IndFast237.lean`)
computes the same values by Gaussian elimination with the exact zero test (`detG237_spec`: the
value is the determinant of the values), the columns `P Xʲ mod q` one from the other
(`toPoly_shiftCols237`). It is another function (other codes, the same values) with the
specification of `indBound2`: `indBound237_spec` (it bounds every natural indicial root),
`indBound237_isSome` (it answers when no irreducible factor of `q` divides `dq`). The exact
tests over an exponential (`exactWRE`, `exactWREV` and their witness and existence files, ten
files, the name of the bound and of its two lemmas replaced) use it: 3.4 s → 0.9 s at `d = 8`.
Of the 14 curves `y³ + a₂ y² + a₁ y = eˣ + e⁵ˣ` of a230's scan without an answer, 11 or 12
(two are within a second of the 7 s clock on the loaded VM) now answer *not elementary* in
2–6.5 s; the family of 38 goes from 20 to 35 answers. `y³ = e²ˣ + e⁵ˣ` is not a matter of this
bound (it stays without an answer).
(3) `RFP.reduce.oneLike` (`Mixed/MTRedFast.lean`, untrusted arithmetic under the checked
reduction `redFast`) read the constant coefficients to build the denominator `1` of `0/B` and
got a zero denominator when `B(0) = 0`; it reads the leading coefficients now. No proof
mentions it (the check is what is trusted).
(4) *Library only.* `exactTREQ` (`Mixed/NKExactTREQ237.lean`): `exactTRE` on the rows of a230
(`exactTREQ_correct`, `nk_iffTREQ`), and `nk_decidesTREPQ`, the statement of `nk_decidesTREP`
(constant curves over an exponential, single places above `0` and `∞`: decided from some bound
on) for the search `searchTREPQ` that tries the precomputed candidates on the fast rows.
`frontNKExpCQ` (`Mixed/FrontNKCQ237.lean`): the front end `frontNKExpC` of a230 with it
(`frontNKExpCQ_sound`, `frontNKExpCQ_decides`), 4.7 s where `frontNKExpC` takes 14.9 s. The
tool does not call it.

**Rational arithmetic in the radical normal forms (a243).** Profiles of the 200 slowest survey
inputs, grouped by the function where the time goes and not by route, show one cost under most
radical and nested-radical routes: the arithmetic of `ℚ` in the normal forms of
`Mixed/UnifiedLogDeriv.lean` (`LD.pmul`, `LD.redP`, `LD.mred`, `LD.insH`) — a gcd of big
integers at every product and sum, a power `c⁰` and a product by `1` at every reduced monomial,
although almost all coefficients are integers. They are replaced in the compiled code by
versions with integer and unit fast paths, proved equal to the originals and installed with
`@[csimp]` (`LD.qmul_eq`, `LD.qadd_eq`, `pmul_eq_pmulF`, `pscale_eq_pscaleF`, `mred_eq_mredF`,
`redP_eq_redPF`, `insH_eq_insHF`), so every theorem about the originals applies to the values
printed and no answer changes. In the same way `AX.AXS.ratM` no longer inverts the denominator
`1` modulo the prime (`ratM_eq_ratMF`), and the search of exact derivatives with remainder
(`NE.findSX`, `nestXCert`, and a221's `nestQCert`) builds the flag tables of its context once
(`Mixed/NestXShare243.lean`: `NE.findSXF_eq`, `nestXCert_eq_nestXCertF`,
`NE.nestQCert_eq_nestQCertF`; a225 had done this for `findSC`). In the untrusted proposers of
`CLI/Parse.lean` the modular linear solver `gaussM` eliminates below the pivot and substitutes
back (the same solution; tested against the old one on 340 random systems, not proved — its
output is checked as before). Times (Hyperstack VM, 2.5–3 times slower than the Mac mini and
loaded; interleaved runs; default / `--ref`, seconds): r5002 `E 10.2 / 8.2 → 5.2 / 4.0`, t091
`N 7.5 / 8.3 → 4.1 / 4.0`, w168 `N 11.4 / 4.1 → 7.8 / 1.4`, o044 `--ref` `N 30.7 → 13.9`, w142
`--ref` `E 23.5 → 13.3`, the refusals w502 `9.4 / 9.1 → 5.1 / 4.8` and w466 `5.1 → 3.1`; over
the 200 inputs the number at 8 s or more goes from 47 to 35 (default) and 42 to 36 (`--ref`). No
decision is gained or lost. The largest cause left is the same arithmetic in the curve routes
(`CPoly.Kron.basisL`, `PrimPolyExample.Iη`, generic `CPoly` operations), under 1100–1600
modules; the list by cause is in `notes/survey208.md` (section a243).

**Housekeeping.**

* **Two duplicate declarations removed** (a226's report). `Differential.SuperData.rel_of_toShort`
  was declared in `Mixed/KXRepS.lean` and in `Mixed/KXCertBridgeTRev.lean`;
  `Curves.MT.MTower.nPlacesR_pos` in `Mixed/NKInf0ExpMR.lean` and in `Mixed/NKInf0ExpMRD.lean`.
  One copy of each is kept (`KXRepS`, `NKInf0ExpMR`); the other module imports it
  (`KXCertBridgeTRev` imports `KXRepS`, `NKInf0ExpMRD` imports `NKInf0ExpMR`). No statement
  changes. A module that imports both members of a pair now compiles.
* **Four modules added to the root file** (a226.diff): `Mixed.UnifiedTrigEPLog`,
  `Mixed.LaurentLogDecide`, `Mixed.PrimTopAlg`, `Mixed.TrigExp2Sum`. They were built by the tool
  (`CLI/Parse.lean` imports them) and missing from `RischTragerBronstein.lean`, so the audit of
  the whole library did not see them.

**The hook for `uDecideKS` (`Mixed/SqrtSumGate242.lean`; route `powKS` of `refTextE`).**
`Uni.uDecideKS N` (a234) decides `e₀ + e₁√a` over one exponential, `e₁` without pole, `e₀` any
element of the tower: elementary iff both parts are (`sumWith_sound`). `Uni.uDecideKSg N` is
`uDecideKS N` behind the gate `Uni.ksGate` (one square root beside exponentials and logarithms,
and the part `e₀` of `SE.split` is not the expression `0`), **`Uni.uDecideKSg_spec`**
(`uDecideKSW_spec`). In the tool it is the last route of `refTextE` (after `a178TrigGenText`),
with the reading of `powP` (the exponentials of the multiples of one polynomial as powers of
one node) and the gate `Uni.sqrtHeavy`. New answers: the sums whose two parts are both not
elementary, which the decision term by term refuses (`termwiseRef` answers with at most one
such part): `eˣ/x + √(e³ˣ + x eˣ)`, `1/(eˣ + x) + √(e³ˣ + x eˣ)`,
`x eˣ/(x + 2) + √(e³ˣ + x e²ˣ + eˣ)` — not elementary, 0.4 to 3 s in the four modes on the VM,
no answer at 05ba615. A sum with one such part, which `termwiseRef` answered after the chain
had failed on the whole expression, is now answered by `powKS` on the whole expression
(`x eˣ + √(e³ˣ + x eˣ)`: same verdict, 0.8 s instead of 1.5 s). Not reached: `e₀` with a second
exponential (`exp(x²) + √(…)`), `e₁` with a pole (`eˣ/x + √(…)/(eˣ + 1)`), `e⁻ˣ/x + √(…)`.

**The glue for `Ell3.twist_indep` (`Mixed/Ell3TwistGlue.lean`, `Mixed/KYIndep3T.lean`; library
only).** For `θ³ = A(t) = a₂t² + a₁t + a₀` over an exponential, a rational pole `t = c` with
`d = A(c)` not a rational cube, and `a₀ = r₀³ ≠ 0`:

* **`Ell3.twist_glue`**: over any field `F ∋ ζ, δ` (`ζ² + ζ + 1 = 0`, `δ³ = d`), a principal
  divisor supported on the points `(c, ζᵏδ)` and `(0, r₀ζᵏ)` of the cubic has, when the rational
  point `P′ = (a₂d, d(a₂²c + a₂a₁/2))` of the twist `Y² = X³ + B d²` is not torsion, the
  multiplicities above `c` with `∑ mᵢ u(kᵢ) = ∑ mᵢ v(kᵢ) = 0` (`ζᵏ = u + vζ`). Proof:
  `abel3_points` in an algebraic closure of `F`, the points transported from the field
  `K = ℚ(ζ, δ)` of `exists_sigma` by an embedding (`exists_sigma_lift`, `mapP`), then
  `twist_indep`.
* **`Ell3.twistRel_sound`**: the shape of `rel3_sound`. With the certificate `certT` (the weighted
  sums not both zero, `recQ1` on `P′`), no multiple `N·md` of the multiplicities above the pole
  is completed to a principal divisor by any multiplicities above `t = 0`.
* **`Curves.MT.kyIndep3T`**, **`kyIndep3T_sound`**: the certificate on the data of `kyDecide`
  (`ky3TOK`: one rational pole, `d` not a cube by `notCubeQ`, the roots `γ/ρ = ζᵏδ` in `N`, the
  fibre over `0` rational times `ζᵏ`, the points distinct). **`kyDecideRC3T`**,
  **`MTower.kyDecideRC3T_correct`**: `kyDecideRC3`, then the twist branch (`ky_rel_neg`); the
  statement of `kyDecideRC3_correct`.

Measured by `#eval`, not by the tool: `∛(e²ˣ + 8eˣ − 1)/(eˣ − 2)` (`A(2) = 19`, `B = 17`,
`N = ℚ[X]/(X⁶ + 3X⁵ + 6X⁴ − 31X³ − 51X² + 60X + 400)`, primitive element `∛19 + ζ`):
`kyIndepBranch` gives `none`, `kyIndepBranchT` gives `some false` (38 s, of which 8 s of imports).
The certificate is sound; no completeness is claimed (`P′` torsion, several poles, `a₀` not a
cube, a pole outside `ℚ`: no answer).

**Three tagged answers now cite a theorem (`Mixed/PowReadT242.lean`).** The reading of radicals
of radicands equal up to a constant factor (`a155RadText`, tag "RealBranch with r = c") was
proved by a228 (`Uni.HR.feq`, `hei_feq`) only for inputs that translate to `Uni.UE`; the three
left with sines and cosines (`(tan(asinh(x/3))² + 1)/(3√(x²/9 + 1))`, the same without the `3`,
`cos x · asinh(x/2) + sin x/√(x² + 4)`) are read through Euler's formulas (`UET.toUE`, the same
complex function: `UET.fv_toUE`): `Uni.HR.feqT`, **`feqT_spec`**, **`hei_feqT`**. The reciprocal
of a cosine in that form is refused by `Uni.RM.goodChk`, which also proves analyticity of the
whole expression, while the theorem needs the conditions `Good` only, and `Good` asks nothing
of a reciprocal: `Uni.HR.goodW` (the check at the nodes), **`goodW_spec`**, **`hei_feqTW`**. Of
the 212 tagged vectors of a228, 207 now cite a theorem. The five left state `RealBranch` for
`(−x² + x − 2)^(2/3)` and `(−x² − 2x − 1)^(1/4)`, whose radicands are negative on the real
line: no rational point is good, and the proof needs good points off the real axis
(enclosures of complex values), which the checker does not have.

Standard axioms on every new theorem (`axioms.txt`); `RTB.Schanuel.schanuel` on none.

### Antiderivatives read off the checks of the exact route and of the radical curve (a239)

(Goes after "Antiderivatives of the relation routes (a232)".)

Several routes answer *elementary* after a check that proves more than the decision. The tool
now prints what the check proves, for four of them; nothing is differentiated and compared
afterwards, the identity is the conclusion of a theorem about the check that ran.

* **The exact route `Uni.NZ222.epDecideG` (a222).** Its check `chk1` verifies, in normal forms,
  `e − ∑ c D′/D = q F′` for a proposal `(F, Ls)`, the ratio `q` hidden in a cross
  multiplication. `Mixed/ExactAnti239.lean` has the same checks returning the ratio
  (`axQ222`, `rtQ222`, `chk1A`), the theorem that they succeed exactly on the proposals the
  decision accepts (`chk1A_dec`, `epCert_dec : epCert p e = some _ → epDecideG [p] e = some
  true`), and the identity `epCert_anti : val e = (q · val F)′ + ∑ c · (val D)′ · (val D)⁻¹` in
  every differential field of characteristic zero with `x′ = 1` realizing the nodes of `e`.
  The tool prints `q F + ∑ c log D` under the tag `Uni.NZ222.epCert_anti`. Proposals with a
  remainder term `R ≠ 0`, with sums `S`, or accepted only after a normalization step
  (`RNG.step`) are not covered and stay decisions.
* **A candidate on the radical curve (`uDecideKA`, `uDecideHLF`).** The decision runs a
  candidate `(v; c, u; U, r/s)` through `antiCheckR` on the tower of the reading.
  `Mixed/KAAnti239.lean` states what the check proves (`antiCheckR_spec`) and returns the
  candidate with the decision (`radCert`, `kaCert_dec`, `hlCert_dec`); `radCert_anti` is the
  identity in terms of the parsed expression and the radical. Also for a curve given by
  `where` when the tool reads it as a radical (`y² + 3y = x⁵`): there the expression is the
  reading of `Uni.radRead_real`, and the `y` of the printed antiderivative is the radical `y + s`
  (`y + 3/2`), not the `y` of the input. The theorem is about the candidate as a tree; the printed
  text is its canonical form (`canonStr`), computed by unverified code.
* **The binomial substitution `u = y/x`** (`ratSubCheck`): `kum_ratSub_anti` in
  `Mixed/RatSubAnti239.lean` gives `e = (g(u))′ + (r/s)(u) · u′` with `s` squarefree, from the
  checked change of variables and `integrateRational` on the rational function of `u`.
* **A conic shown through its rational parametrization**, when the candidate passes the
  existing check on the input tree (`checkCand`; not when the radical was rewritten by the
  reader: the answer then stays a display).

When an answer of *another* route has no antiderivative, the tool also tries the proposals of
the exact route and of the nested-radical search (`Uni.NE.nestQCert`) on the parsed expression.
A success is printed as "a certificate of its own": the identity is proved by
`epCert_anti` / `nestQ_spec`, but it is not read off the check of the route that gave the
decision. In a sum answered part by part, each part gets its antiderivative the same way.

`CLI/Anti239.lean` is the printing (unverified: the candidates are printed in a canonical form, `canonStr`, the rational integrals in lowest terms, `ratInt`; the theorems are about the terms, not the printed text); `Main.lean` calls it at the end of `answerCore0` (after
a221's hook) and on the answer of the raced exact route in `answerCore`, in a thread of its own:
at most `RTB_MS239` ms (2000) when the answer is one of the four routes above, `RTB_MS239G` ms
(600) otherwise; not with `--ref` or `--nocert`. A stage that does not end leaves the answer as it was.

Not covered, with the reason in `notes/survey194.md` (a239): the routes over `ℚ(α)`
(`akcDecideA`, `uRun0` with constants, `uDecideEulerK`: existence theorems only),
`tDecideT4` and the trigonometric substitution routes, the twisted curve (`uDecideNeg`), and
the exact route after a normalization of radicals.

**Euclid without the cofactors nobody reads, and three recomputations (a238).** The slowest
vectors after a224 were profiled again. Most of their time was generic arithmetic doing work
whose result was thrown away: the normal forms of fractions (`GPoly.redFrac` at every level of a
tower, `CPoly.normCoeff`, `Tower.normCoeff`, `RFC.normPair`) and the squarefree test called the
*extended* Euclidean algorithm and read only the gcd; the inverses of algebraic extensions and
of number fields (`GPoly.algInv`, `EllAlgo.modInv`, `NFK.modInvK`) read one cofactor of the two;
and the division loops (`CPoly.divMod`, `GPoly.divMod`) inverted the leading coefficient of the
divisor at every step — over `ℚ(i)` an inverse is itself a Euclidean algorithm, at a level of a
tower it is a fraction put in normal form by a gcd. `Computable/Euclid.lean` and
`Computable/GEuclid.lean` now have the loop on the remainders alone (`gcdAux`, with
`egcd_fst : (egcd p q).1 = gcdG p q`), the loop with one cofactor (`egcdAux1`, `egcdAux1_eq`) and
the division with the inverse computed once (`divModI`); each caller named above is replaced, for
the compiled code only, by a `@[csimp]` equality (`redFrac_eq_G`, `normCoeff_eq_G`,
`normPair_eq_G`, `squarefreeCheck_eq_G`, `algInv_eq_G`, `modInv_eq_G`, `modInvK_eq_G`,
`divMod_eq_I`). For `GPoly` these are equalities of lists of codes for arbitrary operations; no
theorem changes and no answer can. Three recomputations were removed the same way: the common
denominator of the residue divisor per point in `superLogDecideG` (`superLogDecideG_eq_GL`), the
check of the adapted coordinates at every reading of a coordinate in `supPtsE` (`supPtsE_eq_F`),
and `sqrtRedQ` with its gate in each of the five front ends of `uDecideSPAQ`
(`uDecideSPAQ_eq_F`); the untrusted Hermite proposal divides by `T − c` with Horner's rule.
Finally the reference function gets a clock on one more class of inputs: one radical over `ℚ(x)`
whose changes of variable `x = (α + β vᵏ)/(γ + δ vᵏ)` are many and of high degree
(`a238CovGate`, `CLI/Gate238.lean`; `rtb --nocert` on
`root(x^4*(x+1)^6*(x+2)^3*(x+3),12)^4 + root(…,12)^6` ran 427 s before saying "outside the
class", and now stops at the budget `RTB_MSR`). Times on the build VM (≈ 2.7 times slower than
the Mac), `--ref`, before → after: the quartic `1/((x+2)(y+1))`, `y² = 3x⁴+2x²−x+3` 15.7 → 9.9 s; `√(e⁷ˣ − x e³ˣ + (x−1)eˣ + x²)/(x(eˣ−1))` 14.9 → 4.4; `√(e³ˣ − eˣ + x²)/((eˣ−2)⁵(eˣ+1))` 12.9 → 6.9; `√(e⁵ˣ − e³ˣ + log²x)/(log x (eˣ−1))` no answer at the 15 s clock → 10.7; `eˣ/(e³ˣ + sin x)` 15.6 → 12.4; the cubic `x y/(y+x)` 7.3 → 5.6; the 90 slowest vectors together 551 → 470 s, none slower beyond the noise of the machine. Not reached: the target of 3 s on the Mac scale for
the quartic `where` vector, the trigonometric family `eˣ/(e³ˣ + sin x)` and the cube-root vector
(notes/one-radical-speed-notes.md, section a238, says what is left in each).

**The sign of a square factor taken out of an even root (a255; round 13, review c01 M1–M3, c02 #3, #4, c05 01, 02, c22 F1, F2; `Computable/RealSign.lean`, section `Rad255` of `CLI/Parse.lean`, `CLI/RadSign.lean`, `Main.lean`).**
The reading layer (`PE.simpRad`) writes `ⁿ√(s rⁿ)` as `r ⁿ√s`, which for even `n` is the input only where
`r ≥ 0`; the support was three floating-point samples in (0.41, 1.33), so
`(sqrt((x+41)^2) - (x+41))*exp(x^2)` was answered "elementary" with the tag "certified … on the input
expression", although the integrand is `-2(x+41) exp(x^2)` for `x < -41`. Every even radical with a
rational radicand that the reading rewrites is now classified without floating point (`rd255`): (1) `r ≥ 0`
wherever the integrand is real (the even radicands and the rational arguments of the logarithms positive),
by a checked certificate — `RealSign.posCert_spec : posCert gs A cands B fuel = true → ∀ t : ℝ,
(∀ g ∈ gs, 0 < ev g t) → 0 ≤ ev A t` (interval enclosures on a bisection of `[-B, B]`, a bound on the two
rays, or `A m = ± h²`; the search is untrusted, the check is the theorem): the reading is exact and the
line says so; (2) `r ≤ 0` there, by the same certificate: the radical is read as `-r ⁿ√s` before the
routes run (`radFlip255`; `(sqrt((x-5)^2*(1-x)) + (x-5)*sqrt(4-4*x)/2)*exp(x^2)`, answered "not
elementary" before, is "elementary": the integrand is 0 on its real domain `x < 1`); (3) no other radical
of the expression can fix the root (`Rd255.faithful`): the line says "up to the sign of `r`"; (4)
otherwise the first answer line is the answer on the branch `r > 0`, which the line states ("(reading of
the radicals: … where 41 + x > 0 (the answer is for that branch))"), and the tool decides the input with
the other value of the radical and prints that answer under "branch where 41 + x < 0", for positive and
negative verdicts alike (before: only below a printed antiderivative, with a sampled sign test). When the
samples refuse a reading with one such radical, the two branches are answered as two inputs without the
radical (`radSignBoth`). The tag of `lineTotal` names "the integrand printed above (after the reading of
the radicals by simpRad)", no longer "the input expression". The reading that moves a square factor out
before the reference chain (`a147SqText`, all four modes) is made only where the sign is certified or the
reading is faithful; otherwise the two branches are answered. Not proved: that `rd255` computes the factor
that `simpRad` takes out (the same formulas on the same factorisation, written twice); "faithful" is an
argument in words; the link between the reading and the input is the statement on the answer line, not a
theorem about `PE`. With two or more radicals of case (4) only the branch where every condition is
positive is answered, and the line says so. The sampled `signGuard` remains, as a test that can only
refuse. Radicals whose radicand is not rational in `x` are not touched. 73 inputs in `tests/soundness.txt`
(section a255). The four-mode benchmark of a255's last build did not complete.

**`where` curves read as radicals: both roots of a quadratic, tests stated for `yⁿ = a` (a256; round 13, review c01 A1, A2, c04 C04-03, C04-13, c05 13; `CLI/Where256.lean`, `Mixed/WhereRead256.lean`).**
An input `g(x, y) where F = G` with exponentials or logarithms was read by substituting one radical
expression for `y`, with the note "the decision below … is the decision for every root y of the curve"
(`Uni.WC.whereRad_spec`); the node hypotheses of that theorem were never tested and the read string was
answered by whatever route came first: `exp(x)/(y+x+1) where y^2 = x^2` and
`exp(x)/(y + sqrt(x) + 1) where y^2 = x` were "not elementary" (for `y = −x`, `y = −sqrt(x)` the integrand
is `eˣ`). Now: *degree 2* (`y² = a`, `y² + b y + c₀ = 0`, `q xʲ y² + c₁ y + c₀ = 0`) — the integrand is
read with each of the two expressions of `y` and both read inputs are answered, side by side
(`a256Other`, `a256Combine`). Proved: where the radical node has a value, every root of the curve is the
value of one of the two expressions (`Uni.WR256.rad2_two`, `sq_two`, `sqNM_two`). The answer of the input
is the common verdict; when the two differ, or one is missing, the tool prints
`unsupported as one question: …` with the answer for each root and no verdict for the input. *Degree
`n > 2`* (`yⁿ = a`, `n ≤ 12`) — one read input, `y = root(a, n)`, only when the integrand and `a` have no
other radical and no `e^(x/m)` (`PE.a256Simple`), `a` is not found to be a `p`-th power for a prime
`p | n` nor `−4b⁴` for `4 | n` (`a256Reducible`), and the node test `Uni.WR256.radChk` passes on the read
tree. Proved: `Uni.WR256.whereRad_chk` — `whereRad_spec` with its node hypotheses discharged from
`radChk n a e = true`, for a decider proved `UOK`. Not proved, and said on the note line: that `yⁿ − a`
is irreducible over the field of the integrand's nodes (which is what makes the answer of a route that is
not a `UOK` decider the answer for every root); it is tested by unverified exact code. The readings in
`u = y` of a215 are applied only to an integrand whose nodes without `y` are simple (`a256UGuard`). Also
not proved: that the coefficients printed in the note are those of the typed equation (`PE.a179YC`,
`PE.a179Simp`), and the print/parse round trip of the read input (a guard at sample points). Lost:
reducible `yⁿ = a`, `n > 2`, whose components agree (`exp(x^2)*(y - x) where y^3 = x^3`: elementary for
the three roots, now `unsupported`). 17 inputs with one verdict and 36 whose roots differ (label `M`: any
verdict is wrong) in `tests/soundness.txt`. In a256's runs (default and `--nocert` on the whole file, the
415 `where` vectors in the four modes) no vector of `tests/integrals.txt` changed its verdict; the full
`--ref` and `--total` runs were not made.

**Readings of constants made exact: `c^(k x)` exponents, the placeholder constant `mu`, the tree in `x, y` (a257; round 13, review c02 #1, #2, #5, c03 F1; `Mixed/LamLin257.lean`, `Mixed/MuFresh257.lean`, `Mixed/MuFresh2_257.lean`, `Mixed/MuFreshReal257.lean`).**
(1) The tool accepted an exponent as `k·log(c)·x` when its values at `log c = 1` and `log c = 2` were
`k x` and `2 k x`; every `(k λ + m (λ − 1)(λ − 2)) x` passed, so `exp((log(2) + ε)x)·2^(−x)/x` with
`ε = (log 2 − 1)(log 2 − 2)/10⁹` was answered "elementary" with `[certified antiderivative: Lev.spec]`.
The seven places with this test (`towerOf.expK`, `PE.toLam`, `PE.lamPoly?`, `PE.lam2Poly?`, the
substitutions `lam` and `lamPoly`, `PE.mergeBases`) also ask `PE.lamExact`: the exponent equals
`∑ⱼ log(cⱼ)·qⱼ(x)` as a polynomial in atoms (`Uni.LL257.linChk`); `linChk_spec` proves that the two are
then the same function on `ℂ`. The two-point comparison only proposes `k`. (2) The readings with a
constant offset (`a144ExpMuText`, `a142MuText`, `a144Mu2Text`) use the node `US.mu 1 = exp(i·1)` as a
placeholder for `exp(h)` or `exp(i h)`; a `cos(1)` or `sin(1)` of the input is read with the same node,
and `sin(exp(x+1))·(cos(1) − (e + 1/e)/2)` was answered "elementary" (certified). Each of the three
routes now reads the input twice, with two different placeholders, and refuses unless the readings differ
exactly at the placeholder (`a257Fresh`: a test of tool code, not a theorem). For `a144ExpMuText` and
`a142MuText` the reading is then proved when `Uni.MF257.muChkG` passes at a rational point `z0`:
`input_of_muChkG` (standard axioms) — the input and the reading have an elementary integral together;
`uoks_expRat_input`, `uoks_sqrt_input` (`Mixed/MuFreshReal257.lean`, in `schanuelModules`) give the
decision for the input as a function near `z0`. The answer line cites them only when the check passed;
otherwise it keeps the former wording (the decision for the read expression). `a144Mu2Text` has the
freshness test only: the transfer with two placeholders is proved (`input_of_muChk2`,
`uoks2_sqrt_input`) and not called by the tool. (3) `PE.toEEy` writes `y` for every root, sine, cosine
and arctangent; `torsAnti` and `paramAnti` relied on three sample points, and
`1/(x√(x³+1)) + sin(x)/(10⁹x) − √(x³+1)/(10⁹x)` was answered "elementary" with `antiCheck_spec`. Both
require `PE.yTreeOK`: the tree equals the library's reading `Uni.UE.toEE` of the expression with `y` the
one radical. 25 inputs in `tests/soundness.txt`: 16 were wrong at e70de53, 3 had a right verdict with a
wrong displayed antiderivative; on a257's build 13 are answered correctly with a certificate, 9 that were
wrong are `unsupported` (correct verdict: not elementary), 3 are unchanged (one of them a refusal). Lost: an exponent that is `k log(c) x` only
after a cancellation (`exp(log(2)*x^2/x)`) is treated as a new exponential. Not done: `Lev.spec` remains
quantified over a realization of the tower that the tool does not construct (c02 #12). a257's default and
`--total` runs had no wrong verdict; `--ref` and `--nocert` were not run.

**Constant factors are set aside only when proved nonzero; the `sinh` substitution (a258; round 13, review c04 C04-01, C04-02, c06 F01; `Mixed/ConstFactor258.lean`).**
The reading `L = tan u` (`a163TanText`, and `L = sinh t` after its radicand split) dropped every factor
without `x` "as a nonzero constant" with no test, so
`(log(6)-log(2)-log(3))*sqrt(atan(2*x))*(12*x^2+3)^(5/2)`, whose integrand is `0`, was answered "not
elementary" under a certified tag. The factor is now taken out by `Uni.CF.splitN`: products, quotients
and opposites of nonzero rational numbers, sums of rational numbers with a nonzero value, radicals of
such, `exp` of an `x`-free expression and `log c` for a rational `c ≠ 1` (`Uni.CF.isNZC`).
`Uni.CF.constFactorN_real` proves that in every realization the factor is a nonzero constant, the rest
realizes and generates the same field, and the integral of the product is elementary iff that of the rest
is; `constFactorN_correct` lifts a decider correct in every realization. Every other `x`-free factor stays
in the expression handed to the decider; the class proves `k ≠ 0` and never `k = 0`, so the inputs whose
factor is zero are `unsupported` in this route (correct answer: elementary), and three correct "not
elementary" are lost with them (`atan(1)*…`, `(log(3)-log(2))*…`, `…/log(1/2)`: nonzero, outside the
class). The radicand split `√(c(1 + L²)) = √c √(1 + L²)` is, as before, a stated identity of the real
functions (`Uni.RM.rootMul_rv`), not part of the theorem. In the `L = sinh t` route the printed
antiderivative in `t` was computed from a wrong substitution when `exp(k asinh L)` had been read as
`(L + √(1 + L²))^k` with `L ≠ x` (`L + √(1 + L²)` mapped to `x(t) + cosh t`, not `eᵗ`); the substitution
is now the library's, the integrand in `t` is compared with `Uni.SH.newE` of the decided expression, and
the tag says "certified antiderivative of the integrand in t" only when they are equal as expressions —
no input was found on which they are; every antiderivative found so far through this route carries the
wording "the tool's own reading … not compared with the library's reading". The verdict of that route
never depended on it (`Uni.SH.shDecide_spec`). 21 inputs in `tests/soundness.txt`. a258's default and
`--total` runs had no wrong verdict; its `--ref` and `--nocert` runs were cut by the pause.

**No verdict without a theorem or a stated reading (a259; round 13, review c01 H3-1, c02 #6–#9, #20, c04 C04-09, c06 F02, F03, c15 L1, c20 F01–F03; `CLI/Verdict259.lean`).**
The tool printed verdicts that no theorem covered: "not elementary" with no tag line from its substitution
chain (`log(x)*sin(x)/(x+cos(x))`; 63 answers of the test file in the baseline run, 45 in a259's scan on
the VM), verdicts after substitutions tagged with a theorem about the substituted integrand as if it were
about the input, and verdicts through a sampled guard that passed when it could not evaluate
(`(sqrt(x^2) + x)*exp(x^2)*sqrt(-x-9)`: "not elementary" with a certified tag; the integrand is zero on
its real domain `x ≤ −9`). Now: (1) *the gate* — an answer whose verdict line has no tag line
(`[certified …]`, `[after the change of variable …]`, `[unverified reading: …]`) is printed as
`unsupported: no theorem covers this input (…)`, in every mode (`a259Gate` at the two printing loops of
`Main.answer` and on the answer of a second branch). `a259Gate_spec` proves this property of the printed
lines: a verdict line in the output implies a tag line in the output. It proves nothing about the
mathematics, and not that the tag is right. `isNotElem` (by which `Main` takes a "not elementary" as
final) requires a tag line. (2) *Theorem first* — a full answer whose verdict has no `[certified …]` line
waits for the decision routes for at most 3 s (5 s with no tag at all; `RTB_MS259`, `RTB_MS259U`), and
their certified answer is printed in its place (`a259Prefer`). Where a proved decider on the input tree
and the display of the substitution chain disagreed, the display's verdict was printed (seven sites in
`CLI/Parse.lean`); the theorem's decision is now the answer. No input is known on which they disagree.
(3) *Stated readings* — the decision of a substituted integrand is printed as
`[after the change of variable (hasElementaryIntegral_rescale_iff): …] (the substituted integrand is the
tool's unverified reading of the input: the theorem named speaks of it)` or
`[unverified reading: after the substitution above; …]`; the same for a front end run on the tool's
canonical form and for exponentials rewritten as powers of one generator; the notes of the root merge and
of the merge of logarithms of constants say that the reading is the tool's. None of these readings is
proved: the lines say what is assumed. (4) *Guards fail closed* — `RTB.NumEval.agree` returns `false`
when no sample point evaluates (it returned `true`). An input whose real domain contains none of the 24
sample points (roughly outside `[−3.6, 7.4]`, or empty) is refused, or answered by a route that needs no
guard. `scripts/bench.py` counts the verdicts without a tag line (it fails unless the count is 0) and the
verdicts under a stated unverified reading alone. a259's own display of sign readings is not in the tree:
a255's block replaces it. 32 inputs in `tests/soundness.txt`; on a259's build, default mode: 14 correct,
18 refused, none wrong (e70de53: 16 correct, 16 wrong). Cost on the test file, measured on a259's build
on the VM under load: 32 elementary answers keep a certified decision and lose their certified
antiderivative (27 in `--total`), `sqrt(x)*log(sqrt(-3*x - 2))` loses its answer; of the 45 untagged
answers 42 became "not elementary" certified by `uDecideSQ`/`uSPPDq`, 2 "elementary" certified, 1 under a
stated change of variable; the 115 vectors with a weak or no tag took 102.7 s in place of 75.5 s. Not
done: no reading is proved; the class of `log(x)*sin(x)/(x+cos(x))` is refused, not decided; a259's
`--ref` and `--nocert` runs were cut by the pause. On the merged tree: untagged verdicts 0 in the four modes.

**Inputs without a value are refused; hypotheses stated on answer lines (a260; round 13, review c09 F01, F02, c10 F1–F4, c05 05–09, 17, c22 F4, F11; `Mixed/Degenerate260.lean`, `CLI/Deg260.lean`, `Mixed/BudgetBridge260.lean`, `Algebraic/EllRedCount260.lean`).**
`Uni.Realizes x ρ e` asks `val a ≠ 0` for every node `log a`. For `log(0)`, `log(x − x)`, `0^x` (parsed
as `exp(x log 0)`) no assignment of the nodes satisfies it, the decision theorems are vacuous there, and
the tool printed "certified" verdicts; `UE.val` reads a division with `0⁻¹ = 0`, so `exp(x²)/(x − x)` was
"elementary, antiderivative 0" by a true theorem about a value nobody means. Such inputs are refused
before every route, in every mode (`a260DegText`). The proved test `Uni.Deg.zero` — zero as a polynomial
in `x` and the subterms, or a rational function with numerator zero (`pol_zero_val`, `zero_val`) — is
sufficient, not necessary: `logZero_no_model` (no realization), `atanBad_no_model` (`1 + a² = 0` under an
arctangent), `invZero_spec` (a denominator of value `0`, read as `0`). A second, numerical cancellation
test refuses what the first does not see (`log(sin²x + cos²x − 1)`, `1/(I² + 1)`, `1/log(1)`); it is not
a theorem, and the refusal names the test that fired. Conventions that remain: `0^0` is `1`, `0^(p/q)` is
`root(0, q)^p = 0`, a negative base `c^x` is `exp(x log c)` with the principal logarithm. *Answer lines.*
A certified answer on an input with `log(c)`, `c ≠ 1` rational, that does not name it gets one line
stating the transcendence of `log(c)` (the fifth clause of `Realizes`) as a hypothesis of the theorems
cited (`a260LogNote`); the tags that say "no transcendence assumed" were not reworded and now stand above
that line. The five "under the hypothesis W ≠ 0" fallbacks no longer assert the Lindemann–Weierstrass
shape that the checker did not establish (`a260NoLW`); the verdict line above them is still the bare
word. The tags of a193, a221, a212, a233, a218 no longer call "certified" an antiderivative line that no
theorem covers, and a222's says `e − L − R = q F′`. *Library.* `Uni.uDecideS_of_uSearchAns`: an answer
of the budgeted search of `--ref` is a value of `uDecideS` on that search.
`EllQuad.ellDecide{K,ADK,NF}_spec_redCount`: the hypothesis `N ≥ #E(𝔽_p) + 1` replaced by the computed
bound `redCount p a b c + 1` (the prime and the embedding `K → ℚ_p` remain hypotheses). 56 inputs in
`tests/soundness.txt` (33 refusals, label `REJECT`; 23 controls that keep their answers). In a260's four
runs no vector of `tests/integrals.txt` was refused by the gate and none had a wrong verdict. Not done:
the proved test does not use root relations (`I² + 1`, `sqrt(x)² − x` are caught numerically only);
`exp(x)/y where y^2 = x - x` still answers "elementary" (the curve reading makes `y = 0`); the same
"decision and antiderivative" wording in `a181EigText`, `a189EigSumText` (`CLI/Parse.lean`) and
`CLI/EC223.lean`; the a239 tags (c05 10, 11).

**Radicals of transcendental functions** (after that sweep; `Mixed/UnifiedRadTrans.lean`,
elementary answers only, except through the reading of `xᴬ`): the proposals of the arcsine check now
include logarithms `c D′/D` with `D = s g + √a`, arctangents of `g/√a` for `a = α g² + h`, and products of
an atom with such logarithms; nonzero tests through the derivative (`nzD`); the check after `normDep` for
dependent exponentials (`rtDecideD_spec`, under `RealizesF`); and `x^{x+2}`, `x^{2x}` read as powers of `xˣ`
(guarded numerically), on which `uDecideS` answers both ways (`x^{x+1}/(xˣ + 1)` not elementary). Of the 91
inputs of the sweep's cluster, 45 are now decided in the four modes (`e^{x/2}/√(eˣ + 1)`,
`2x/(√(1 − log²(x² + 2))(x² + 2))`, `x^{x−3/2}(x log x + x − 1)/(2√(xˣ − x))`). The Kummer deciders do not
apply to most of the rest (`√(t² + 1)` over `t = eˣ` has `gcd(n, deg A) ≠ 1`).

**Radicals of polynomials with `gcd(n, deg p) > 1`** (after that sweep; `Algebraic/SuperGcdInf.lean`,
`SuperGcdKind.lean`, `SuperGcdDecide.lean`; both answers): the superelliptic decision `super_decides` needed
`gcd(n, deg p) = 1`, a single place at infinity. With several places there are units (on `y⁶ = x⁴ + 2`,
`x² + y³` has no finite zero or pole), so the residues at infinity must be read: the expansion `x = s⁻ⁿ`,
`y = s⁻ᵈ W(sⁿ)`, twisted by `y ↦ ζᵐ y`, gives every place at infinity, and the residue of `R yʲ/p` there is
the coefficient of `s⁻¹` in `s^{−dj−n−1}` times a series in `sⁿ`, zero when `n ∤ j·deg p` (`res_inf_zero`); a
Fourier sum over the twists shows that no poles anywhere means constant (`const_of_ord_gen`). Hence
`super_second_kind_gen` and `super_decides_pow_gen`: for `p` squarefree, `0 < j < n` and `n ∤ j·deg p`,
`B yʲ/pᵏ` has an elementary integral iff the reduction leaves zero. In the tool: `uDecideSG_spec`,
`uDecideCG_spec` (a pole at 0 of `c xᴹ yᴿ` moved by Chebyshev's step), `cfDecideG_spec`. `(2 + x⁴)^{-1/6}`,
`x⁻⁴(2x⁴ − 2)^{11/6}`, `x⁻²(2x⁶ − 2)^{-3/4}`, `(x² + 1)^{1/4}` are not elementary; `x³(x⁴ + 2)^{-1/6}`,
`x(x² + 1)^{1/4}` are. When `n ∣ j·deg p` (`(x⁴ + 1)^{1/4}`, even-degree square roots) the residues at
infinity can be non-zero: torsion questions, not decided by this route.

**Arctangents with radicals** (after that sweep; `Mixed/UnifiedRadTransE.lean`, `Mixed/UnifiedRtW.lean`):
a denominator `A y + B` with `y` a square root is known nonzero when `B² − A² p` is (`nzE`, through the
derivative); the check of a proposed antiderivative after the normalization of a radical of a rational
radicand and after `normDep` (`rtDecidePR_spec`, `rtDecidePRD_spec`); the reading `x = wᵏ` decided by a
chain of complete deciders (`uDecideRtW_spec`, both answers). In default, `--total` and `--ref` the
proposal may come from the tool's tower search (`eˣ atan √g`, `x atan(x + eˣ)`), always checked by
`rtCheckE_hei`; `--nocert`, which uses no proposal of unverified code, does not run that route. On the
sweep's two arctangent clusters (158 inputs) `--ref` now decides 110 instead of 76.

**Radicals and arctangents over a transcendental level, in a new variable** (a126;
`Mixed/UnifiedTwRead.lean`, both answers): `√(eˣ + 2) log(x + 2)`, `x ∛(eˣ + 3) log x`,
`√(log(2 − x) + 2) eˣ`, `√(log x − 3x − 2) eˣ`, `atan(eˣ)`, `x atan(e²ˣ)`, `eˣ atan²(eˣ)`,
`atan(log x)`, `x² atan(log(2x − 1))` have a radical or an arctangent over an exponential or a
logarithm beside another transcendental, and none of the tower deciders took the tower as it
stands ("no answer at this bound", "this tower of two generators is not one of the decided
shapes"). The same field is a tower that they do take in a new variable: `v = eˣ` (`x = log v` a
logarithm over `ℚ(v, √(v + 2))`, `uDecideE0G`, `uDecideXE`), `u = log x` (`uDecideLGw`, the
reading `logSubE` for any decider), each possibly after an affine change `x = s w + r`
(`twShiftG`) that makes the argument of a logarithm `α w`, read as `log w` (in the semantics of
`UE` a logarithm is any solution of `L′ = a′/a`, the same for `a` and `c a`), or that of an
exponential `w`, and after reading integer-multiple exponentials `exp(k b)` as powers `(exp b)ᵏ`
(`TWP`, `twpRun_spec`, `twrReadP_spec`). The polynomial arguments of the nodes are written in a canonical form, the
values of the new nodes are those of the old ones (a table through the reading, injective on the
nodes by a check), the derivation is `s d/dx` (`hasElementaryIntegral_rescale_iff`). Each reading
takes a decider correct in the shape of `uDecideS_spec` (`UOK`) to a correct one
(`uDecideLGw_ok`, `uDecideE0G_ok`, `uDecideXE_ok`, `twShiftG_ok`, `twrRead_ok`); in the tool
`twrReadP` / `twrRead (chainC …)` is the last route of the reference chain (`a126Text`), gated by `twrGate`
(an arctangent of an argument with an exponential or a logarithm, or a square or cube root of one
beside another exponential or logarithm). Of the a120 survey's clusters "radicals over a
transcendental tower" (19) and "arctangents beside other transcendentals" (17), 5 and 4 are now
decided in the four modes (all *not elementary*; most of the rest are not radical or arctangent
problems: dependent exponentials with constants `e^k`, coefficient growth, genus-1 arcsines, towers
of height three), and 71 new inputs of the same shapes; refusals stay under 1.5 s.

*Arguments of different kinds; sums part by part (a127).* Sines and cosines of `x` beside
those of `√x`, `log x` or `exp(eˣ)` (`cos x tan √x`, `sin x sin ∛x`, `sin(log x) cos x`,
`cos(exp(eˣ))`) are read after a change of variable that makes every argument a polynomial or an
exponential of the new variable — `w = root(x, k)`, `u = log x` or `v = eˣ` — and then decided by
the deciders of several arguments (`Mixed/UnifiedTrigSubN.lean`: `rtSubK_tok`, `lgSubT_tok`,
`exSubT_tok`: for any decision function correct for sines and cosines (`TOK`), the same function
after the change of variable is correct, the field and the sines and cosines being the same and
the derivation rescaled; `tDecideSubR_tok`, `tDecideSubL_tok`, `tDecideSubE_tok`). A sum whose
terms fall into groups without common nodes is decided part by part (`refTextP`): each group by the
reference function in the field of its own nodes, elementary when every group is, not elementary
when exactly one is; the field of the sum is generated over the field of a group by exponentials,
logarithms, arctangents, tangents, roots and sine–cosine pairs, which change no elementary
integral (`Mixed/StepExt.lean`: `Differential.hei_iff_steps`, over `E(i)` every step is an
exponential, a logarithm or algebraic; `termwise_not`, `termwise_el`). All eight sums of a120's
cluster 7 (`x/log(x + 2) + cos(log x)/x`, `eˣ cos(eˣ) + 1/√(sextic)`, two that timed out) and
`cos x + sin(log x)`, `sin √x + cos x` are now decided, in 0.05–3.4 s.

## Not done

The full Risch–Trager–Bronstein algorithm is **not** complete. The main remaining gaps, and what
each needs:

* **Algebraic extensions over transcendental levels, in general.** Decided: an arbitrary curve
  over `ℚ` at the base with any tower of logarithms and exponentials on top (`elM_decides_any`,
  any constants), algebraic functions of a single logarithm or exponential by a change of the
  base variable (`elM_decides_rescaled`), and Kummer radicals `B(t) a(t)^{j/n}` over a logarithmic
  level (`kp_decides`, `kp_decides_pow`: `∫ B(t) a(t)^{j/n − k}`, e.g. `√(x + log x)`,
  `1/√(x + log x)`), and sums `g₀ + ∑ⱼ Bⱼ a^{j/n − kⱼ}` of these (`kl_decides`). Integrands with poles at ordinary places are decided for square roots
  over a logarithmic level with linear pole factors `t − c_q` and residues in any number of
  classes `ℚ√s` (`kqmDecide_correct`; with local torsion certificates it always answers for
  suitable residues and large bounds, `kqm_decided`; in the library only — the front end
  `frontSqrtPE` of the tool calls `kqDecide`, one class).
  The same holds over an exponential level (`kxDecide_correct`, poles at `c_q ≠ 0` and a power
  of `t` in the denominator; `kx_decided`), except when a class and `P₊ − ∞` are both
  non-torsion (a Mordell–Weil relation question, answered `none`).
  Radicals of any order `n` over an exponential level are decided for integrands
  `B(t) θʲ/(tᵏ Aˡ)` (`krDecide_correct`; `kr_decided`: it always answers for suitable residues).
  With ordinary poles `t = c_q ≠ 0` they are decided as well (`kyDecide_correct`, with a number
  field containing the residues supplied and checked), except for the Mordell–Weil case below.
  Radicals of any order `n` over a **logarithmic** level with ordinary poles `t = c_q`
  (`B(t) θʲ/(∏(t − c_q) Aˡ)`, `θⁿ = A(t)`) are decided by `kvDecide` (`Mixed/KV*`,
  **`kvDecide_correct`**, number field supplied and checked as for `kyDecide`); over a logarithm
  there is a single place at infinity and no special fibre, so there is no Mordell–Weil exception
  (a non-torsion component means not elementary, `kv_forward_neg`; units without finite zeros or
  poles are constants, `kv_liouville`). With the antiderivative: `kvDecideCW`,
  `kvDecideCW_isSome`, `kvDecideCW_valid`. Example (`Mixed/KVExamples`): `∫ ∛(log x)/(x(log x − 1))`
  elementary (about 3 min), `∫ ∛(log x)/(log x − 1)` not.
  Pole factors of degree `> 1` whose roots lie in `Fₘ ⊗ N` for a number field `N` are decided too
  (`kzDecide_correct`, e.g. `e²ˣ + 1`, whose roots `±i` are constants).
  Pole factors, at any level, whose roots are algebraic over the base field `F₀` (e.g. `t² − x`)
  are decided after a change of base curve certified by an Eisenstein criterion or by a single
  place at infinity (`kzDecide_bc_correct`, `geomIrr_of_wt`).
  Not treated:
  * pole factors whose roots are algebraic over a transcendental level but not over `F₀` (e.g.
    `t₁² − x − t₀`), which needs the non-Kummer machinery;
  * (resolved) new base curves that are neither Eisenstein nor have a single place above some rational point
    or infinity (a single place at infinity is certified by the weights: `geomIrr_of_wt`,
    `Mixed/KBWeights`, example base `w² + x w = x³ + 1`; a single place above a rational point
    `x = a` by the weights of the inverted curve `x′ = 1/(x − a)`: `geomIrr_of_wt_mob`,
    `Mixed/GeomIrrMob`, from `irreducible_of_mob` — irreducibility transfers back through the
    inversion — example `Y³ = x²(x − 1)²(x − 2)²` in `Mixed/GeomIrrMobExamples`). In general,
    **`geomIrr_of_subsets`** (`Mixed/GeomIrrMob`) certifies geometric irreducibility of any
    geometrically irreducible curve: the subset certificate `irrSubsetCheck` at a split point, with
    branches over a number field, proves irreducibility over every extension of that field, hence
    over the algebraic closure of any `K ⊇ ℚ`, hence over `K` (example `Y⁴ − (x² + 3)Y² + x²` at
    `x = 1` over `ℚ(√2, √3)`, `Mixed/GeomIrrSubExamples`, kernel-checked); any such certificate
    feeds the base-change decision (`fKc_irr_geom`, `qK_irr_linear_geom` give the irreducibility
    facts `kzDecide_bc_correct` needs). So new base curves are no longer restricted;
  * non-Kummer `θ` (`θⁿ + ∑ aᵢ(t) θⁱ = 0`, integrands polynomial in `t` and `θ`) is decided —
  with an explicit antiderivative (`nk_integrate*`) — over a logarithm with one place at infinity
  (`nk_decidesTV`; constant coefficients `nk_decidesTR`), several rational places at infinity,
  split (`nk_decidesInfVGPW`) or of one slope `s/e` (`nk_decidesInfVRPW`); over an exponential
  with single places above `0` and `∞` (`nk_decidesTEV`, `nk_decidesTRE`), several places at
  infinity (`nk_decidesETInfVGPW`, `nk_decidesETInfVRPW`) and also several places above `0`
  (`nk_decidesETInf0PW`, `nk_decidesETInf0RPW`). Every decision with several places is for curves
  with an Eisenstein certificate (`eisCk`: a squarefree non-constant `q(t)` dividing every `aᵢ`,
  `i < n`, and prime to `a₀/q`; `θ² − tθ + 1` has none). With several places these decisions assume that
  enough S-units exist (`r − 1` for `r` places, multiplicatively independent: `nk_decides…PM`); they
  exist exactly when the divisor classes of the places at infinity (and above `0`) are torsion,
  and when they do not the search does not answer — the Mordell–Weil question below, over the
  function field `Fₘ`. **Several slopes at infinity** are decided at a logarithmic level when the
  places at infinity are unramified and rational (`nk_decidesInfVM`, `nk_decidesInfVMP`,
  `Mixed/NKDecidesInfVM`): the code check `multiShapeC` gives the Newton segments with their residual
  polynomials; the initial forms of `∏(X − r)` over Laurent series (`NKInitForm`, `NKMultiRoots`,
  `NKMultiData`: no Newton-polygon theory needed) give the orders and leading coefficients of the
  roots above infinity; Galois descent on Laurent series (`NKGalRoots`: automorphisms of `K/Fₘ` act
  coefficientwise and permute the roots; a root with unique data is fixed) makes the values of the
  rescaled basis along the roots rational, and the rotation `T ↦ ζT` plus the transfer between branch
  systems (`infOrd_of_sys`) make them invertible (`multi_gauge`), hence `exactTLVG_exists_multi`.
  Example (`Mixed/NKMultiExamples`): `θ² − (log x) θ + x log x = 0`, slopes `1` and `0`: `∫ θ dx` is
  not elementary (40 s). **Ramified segments** too (`nk_decidesInfVMR`, `Mixed/NKDecidesInfVMR`):
  `multiShapeRC` checks segments of rational slopes `sₖ/eₖ` with residual polynomials
  `c Z^{lo} ∏ (Z^{eₖ} − γ)`; `multi_hdataR` gives orders `−(N/eₖ) sₖ` and `lcᵉ = γ`; the roots of a
  place are rotations of a representative (`orbit_data`, `rot_of_pow_eq`), the window jets twisted
  by a power of the leading coefficient are rational by a Galois eigenvector argument
  (`jet_eigen`), and the gauge is invertible with diagonal `(t/e) γ′/γ` (`multi_gauge_ram`); the
  limit system is then non-degenerate because the gauged system is diagonal
  (`exactTLVG_exists_multiR`), and `∑ₖ |Γₖ| − 1` independent units span the units
  (`unitsSpan_multiR`). Example (`Mixed/NKMultiRExamples`): `θ³ − (log x) θ + x log x = 0`, slopes
  `1/2` (ramified) and `0`: `∫ θ dx` is not elementary (~3 min). **At an exponential level**
  (`nk_decidesETInfVMR`, `Mixed/NKDecidesETInfVMR`, a single place above `t = 0`): the window jets
  pick up `−(h/e) a′` (`multi_gauge_ramE`), so the gauged limit is diagonal with data
  `(−h/e, t/e, γ)` (`exactTLEVG_exists_multiR`); example (`Mixed/NKMultiRExpExamples`):
  `θ³ − eˣ θ + x eˣ = 0`: `∫ θ dx` is not elementary (~1 min). With several places above `t = 0`
  too (split fibre, `split0C`): `nk_decidesETInf0MR` (`Mixed/NKDecidesETInf0MR`; gauge at `0` of
  `exists_gauge0_split`, `exactTLEVG_exists_multiR0`; `∑ₖ |Γₖ| + n − 2` S-units with `x` span the
  S-units, `unitsSpan0_multiR`; variants `…P`, `…PW`, `…PM` and the antiderivative
  `nk_integrateETInf0MRPW` in `Mixed/NKMultiR0Wit`). Variants: `…PW` (no independence
  certificate), `…PM` (multiplicatively independent units), and the antiderivative
  `nk_integrateInfVMRPW`, `nk_integrateETInfVMRPW` (`Mixed/NKMultiRWit`). **Residue-free finite
  poles** with several slopes (`nk_decidesInfVMRR`, `nk_decidesETInfVMRR`, `Mixed/NKDecidesInfVMRR`,
  `NKDecidesETInfVMRR`): integrands `∑ bⱼ(t)/D(t) θʲ`, `D` squarefree, with the certificate
  `resCert` (`Bᵏ ≡ U D mod P`, so `f dx` has no pole above the roots of `D`); the logarithms of a
  Liouville form are still units (`nk_liouville_units_spanR`, via `logs_zero_branchR`). Example
  (`Mixed/NKMultiRRExamples`): on `θ³ − (log x) θ + x log x = 0`, `∫ θ/log x dx` is not elementary
  (`θ³ = t(θ − x)`), and `∫ (θ/t)′` is found; with the antiderivative and without certificates:
  `nk_integrateInfVMRRPW`, `nk_integrateETInfVMRRPW`, `…RRPW`, `…RRPM` (`Mixed/NKMultiRRWit`).
  **Non-zero residues** with a logarithm certificate (`nk_decidesInfVMRC`, `nk_decidesETInfVMRC`,
  `Mixed/NKMultiRC`): for any `f = ∑ fⱼ θʲ` and `(uⱼ, cⱼ)` (`logCert`, `cⱼ ∈ ℚ`) with
  `f − ∑ cⱼ uⱼ′/uⱼ` residue-free, the decision of the residue-free part decides `f` (example:
  `∫ (θ′/θ + θ/log x) dx` not elementary); the certificate exists exactly when the residue
  divisors are torsion (with rational residues), the same question as for the units.
  Places at infinity whose residue fields are generated by elements algebraic over `F₀` are
  handled by changing the base curve (`nk_decidesInfVMR_bc`, `nk_decidesETInfVMR_bc`,
  `Mixed/NKBCMR`, via `bc_decides`). Not covered: places at
  infinity or above `0`
  whose residue field is not generated over `Fₘ` by elements algebraic over `F₀` (Risch equations
  over algebraic extensions of a transcendental level), finite poles with non-zero residues for
  non-constant curves (for constant curves:
  residue-free poles `nk_iffR`, certified residue divisors `nk_iffC`, `nk_not_elementary`, and
  units over `ℚ(α)` supplied, `nk_decidesRNTR`, `nk_decidesETRNTRE`). Towers
  whose data are algebraically dependent (`exp(x/2)` over `exp x`) fail the certificate `certC`
  and must be rewritten with independent generators (`exp(x/2)` alone).

* **General algebraic integrands, practical side** (arbitrary curves `F(x, y) = 0`, `Curves/`,
  `Torsion/`). Decidability is proved (`decideTotal_decides`, see *General algebraic curves*):
  for every large bound the exhaustive enumeration answers and the answer is correct. What is
  not done is a *practical* complete procedure: the fast pipeline (`decideCurveQ`, `decideLogTP`)
  is sound, but its completeness (`≠ none`) is not proved, the splitting field for non-split
  residue points must be supplied to it, and its witness search is heuristic (`decideAuto`).
  **Practical routes added (2026-11-27)** for radicals `yⁿ = p(x)` of rational functions, used by
  `rtb` before the general pipeline (see *Command-line tool*): `CPoly.superFront` (residue-free
  class, over `ℚ`), `Sup.hypMobFront` / `Sup.supMobFrontA` (`n ∣ deg p`, over the field of one
  branch point) and `Sup.hypPtsFront` / `Sup.supPtsFrontC` (poles at rational points, over
  `ℚ(ζₙ)` with the `n`-th roots of `p(a)` adjoined, residues split along an adapted `ℚ`-basis
  `coordsOf`). Each has a soundness theorem (`…_spec`); none has a completeness theorem, and
  what the general pipeline needs — a number field holding every branch point and the Puiseux
  coefficients there — is unchanged: `y² = x³+x+1` still asks it for a field of degree 24.
  Still missing for a practical complete procedure: a place-based (rather than point-based)
  treatment of branch points and poles, an irreducibility test over `ℚ` that does not fall back
  on Kronecker's search for polynomials with no full-order Frobenius, and a torsion oracle whose
  cost does not grow with the multiplicities of the divisor.
* **Mordell–Weil relations.** `kxDecide` answers `none` when a residue class and `P₊ − ∞` are
  both non-torsion, or when its torsion oracle gives no answer, at every degree. **Odd degree, one
  pole: decided** by the Pell-equation Manin certificate (`notes/torsion-plan.md`, sessions 2–8): a
  relation is a function `p + qθ` with `p² − A q² = κ ∏(t − c_j)^{2n_j}`; comparing its logarithmic
  derivatives for `d/dt` and the coefficient derivation gives a linear identity in two polynomials of
  bounded degree (`Mixed/PellLinear.lean`, `PellDegree.lean`), and a weight list over the code field
  that passes three families of linear checks forces the multiplicity of the pole to vanish
  (`PellCert.alg_cert_sound`, `PellGlueC.no_principal_two_code`, `PellLink.no_div_two`; the second point
  is never read, so the certificate also proves the class non-torsion and no torsion oracle is needed).
  `KXForwardPell.kx_not_elementary_pell` (no `hdeg3`), the executable check `PellCheck.pellChk_sound`
  with an untrusted null-vector search, and `kxDecidePell_correct`, `uDecideSPP_spec` in the tool.
  `√(e⁵ˣ − eˣ + x²)/(x(eˣ − 1))` (genus 2) and `√(e⁷ˣ − eˣ + x²)/(x(eˣ − 1))` (genus 3) are not elementary
  in the four modes (`KXPellExample.not_elementary_pell5`, kernel-checked). **Derivative steps and
  several poles** (session 9): a certificate is now a derivation of rows from the identity (L) alone
  (`PellDiff.Der`, `Der.sound`: rows of the form `aₖ′ + φ_w(Xᵏ δA)`), at any number of points
  (`PellMulti.pell_multi`, `PellMultiLink.no_div_multi`, `PellMultiAdapter.hnorel_multi`,
  `KXForwardPellD.kx_not_elementary_pellD`), with a bounded untrusted search (`PellDCheck.pellDSearch`:
  caps on code size, rounds and width; the checker `pellDChk_sound` does not depend on it); in the tool
  `kxDecidePellD_correct`, `uDecideSPPD_spec`. `√(e⁵ˣ − e³ˣ + x²)/(x(eˣ − 1))` (four derivative steps) and
  `√(e⁵ˣ − eˣ + x²)/(x(e²ˣ − 1))` (two poles in one class) are not elementary in the four modes
  (`KXPellDExample.not_elementary_pellD53`, `not_elementary_pellD5two`, kernel-checked). **Faster search and
  constant curves** (session 10): the search no longer re-solves a system on its own previous rows (degrees
  multiplied per round); it solves once on the curve data and differentiates rows directly, over reduced
  pairs of integer polynomials (`PellDConn.pellDSearchC`, `PellFast`; untrusted, the checker unchanged), and
  ends by itself after at most `g + r` rows. So `√(e⁵ˣ − x e³ˣ + (x − 1)eˣ + x²)/(x(eˣ − 1))` is not elementary
  in 1.5 to 3.4 s (it was undecided at the time limit). On a constant curve (`√(e⁵ˣ − eˣ + 1)/(eˣ − 1)`)
  the torsion oracle's order search is replaced by orders proposed by Cantor's algorithm modulo `p` and
  checked (`TorsHint.torsDecideH_spec`, `torsOracleH_spec`, `SupFrontHint.supPtsFrontH_specI`,
  `UnifiedConstCurve.uDecideCH_spec`): not elementary in 1 to 8 s, where `--ref` timed out. Not yet:
  constant curves of genus ≥ 3, the hinted oracle for algebraic inputs (`√(x⁵ − x + 1)/(x(x − 1))` still
  times out), the fast search above level 0, the relation cases (a true relation among the points, e.g.
  `√(e⁵ˣ − e³ˣ + x²)/(x(e²ˣ − 1))`: the elementary side for genus ≥ 2), constant curves of genus ≥ 3.
  **Even degree** (session 11, the non-Kummer gap G2): a Liouville form may have any order at the two
  places at infinity, so the condition is a three-class independence `NΔ + μ(P₊ − P₋) + λ(∞₊ − ∞₋) ≁ 0`;
  this is already `kxe_norel`, whose proof never used `deg A` odd. The Pell data `p, q` of a function with
  finite divisor `∑ 2nⱼ Pⱼ` have unbounded degree, but `S` and `Q` of identity (L) are still bounded
  (`deg S < g + r`, `deg Q ≤ g`, `g = ⌊deg A/2⌋`), so the same certificate and checker serve
  (`PellEven.pell_multi_gen`, `PellEvenLink.pell_of_div`, `no_div_multi_gen`, `PellEvenAdapter.hnorel_multi_gen`,
  `KXForwardPellE.kx_not_elementary_pellE`, `kxDecidePellE_correct`, `uDecideSPPE_spec`; the branch for a
  non-constant residue, `kx_forward_const_gen`, too). `√(e⁴ˣ − eˣ + x²)/(x(eˣ − 1))` and
  `√(e⁶ˣ − eˣ + x²)/(x(eˣ − 1))` are not elementary in the four modes (`KXPellEExample.not_elementary_pellE4`,
  `not_elementary_pellE6`, kernel-checked; checked independently by reduction modulo primes). In even degree
  the tool answers only "not elementary" (the elementary and torsion-oracle branches still assume one place
  at infinity), and relations among several poles block the certificate. **Relation cases** (session 11b): when the
  class of the poles is of finite order, an untrusted proposal gives `U = (θ − h)/(θ + h)` (`h` interpolating
  the ordinates at the poles) and a constant `c`, and the check proves `e − c U′/U` equal to a remainder without
  poles (`UnifiedRel.relCheck_iff`, `relRun_ok`, `UnifiedRelProp.uDecideRel_spec`, generic in the decider of the
  remainder). So `√(e³ˣ − eˣ + x²)/(x(e²ˣ − 1))` is not elementary in the four modes, and the derivatives of
  `log((θ − x)/(θ + x))` on `t³ − t + x²`, `t⁵ − t³ + x²`, `t⁷ − t⁵ + x²` elementary. The quintic case
  `√(e⁵ˣ − e³ˣ + x²)/(x(e²ˣ − 1))` is reduced but its remainder, a pole-free integrand in genus 2 over an
  exponential, was not decided (not even `1/√(e⁵ˣ − e³ˣ + x²)`). **Pole-free integrands** (session 12): the
  pole-free branch `ke_core_nontors` needed only that `P₊ − ∞` (the point above `t = 0`) is not torsion; the
  Manin certificate at the single abscissa 0 proves it (`KEPell.nontors_of_certD`, `ke_forward_pell`,
  `keDecidePell_correct`; the remaining equation is solved by the verified Risch solver `rdeOKFr`, so both
  answers). In the tool `UnifiedSqrtPell.uDecideKP_spec`, and `uDecideRelK_spec` (the relation case with this
  decider for the remainder). So `1/√(e⁵ˣ − e³ˣ + x²)`, `1/√(e⁷ˣ − e³ˣ + x²)` and the quintic relation case
  `√(e⁵ˣ − e³ˣ + x²)/(x(e²ˣ − 1))` are not elementary in the four modes (non-torsion checked independently by
  reduction modulo two primes). *Done since*: `A(0) = 0` (`Mixed/KEBranch.lean`, `keDecideBr_correct`, `Uni.uDecideKB_spec`), even degree without poles (`Mixed/KEEvenG.lean`, `KEEvenW.lean`, `KEEvenWK.lean`: `keDecideEvenG_correct`, `keDecideEvW_correct`, `keDecideEvWK_correct`, `Uni.uDecideKEK_spec`), and a part `e₀` beside `e₁θ` (`Mixed/UnifiedSqrtSumG.lean`, `Uni.uDecideKSW_spec`; in the tool since a242, route `powKS`: `e₀ + e₁θ` is elementary iff both parts are; `e₀` by `elM`, `e₁θ` by the chain of these deciders). Left: a node of `e₀` above the exponential of the radicand (`log(eˣ + 1) + 1/√(…)`), and `e₀` with a logarithm or a second exponential below it, which the library answers (`uDecideKSP`) when `A(0) = 0` (`log x + √(e³ˣ + x eˣ)`, 13 s) but not in practical time otherwise (odd degree with `A(0) ≠ 0` and even degree: no answer in 100 s, the certificate searches above level 0).
  **Elementary answers in even degree** (session 12): a logarithm `c log((p + qθ)/(p − qθ))` with
  `p² − A q² = κ tᵐ ∏(t − cⱼ)^{nⱼ}`, the orders at infinity free (Pell units included), is proposed by linear
  algebra over `ℚ(x)` (untrusted) and checked by `relCheck_iff`; the remainder is `0`, an exact derivative
  `(Bθ)′` checked by `UnifiedRelExact.exactK_hei`, or decided (`UnifiedRelPropE.uDecideRelX_spec`). So the
  derivatives of `½ log(U/Ū)` on `(e²ˣ + 1)² − x(eˣ − 1)²` (and in degree 6 and 8, with two poles, with `N = 3`)
  and of `log(e²ˣ + eˣ + 1 + θ)` on `(e²ˣ + eˣ + 1)² + x` are elementary in the four modes (they were undecided).
  In genus 0 the function always exists; the pole-free remainder is decided since session 13 (below)
  (`√(e²ˣ − eˣ + x²)/(x(eˣ − 1))`).
  **Relations among several poles** (session 13): with two poles or more the points may be related
  among themselves (`Δ₁ + Δ₋₁ + 2δ₀ ~ 0` on `t⁴ − t² + x²`), and then no row `(1, c, c², …)` is derivable
  from identity (L) although the residue divisor (`Δ₁ − Δ₋₁` for `eˣ√(e⁴ˣ − e²ˣ + x²)/(x(e²ˣ − 1))`) has no
  principal multiple. What is derivable is a combination `∑ⱼ νⱼ(1, cⱼ, cⱼ², …)`, and since
  `S(cⱼ) = 2nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)` holds at every point, of multiplicity zero or not, it gives a linear relation
  `∑ⱼ νⱼnⱼβⱼ∏_{i≠j}(cⱼ − cᵢ) = 0` on the multiplicities of every principal divisor supported at the points, the
  orders at infinity free (`PellLin.pell_multi_all`, `pell_multi_lin`, `PellLinLink.no_div_multi_lin`,
  `PellLinAdapter.hnorel_multi_lin`, `KXForwardPellL.kx_not_elementary_pellL`). The weights `ν` are found
  together with the combination of the rows by one null space after the closure of the rows under `∇`
  (`PellLCheck.pellLSearchC`, untrusted), the check is `pellLChk_sound` with the final row `∑ⱼ νⱼcⱼᵏ` and the
  test that the weighted sum on the residue divisor of one square class is not zero (`kxLW`), and the
  decider needs no parity and no torsion oracle (`kxDecidePellL_correct`, `frontSqrtPellL_sound`,
  `uDecideSPPL_spec`). So `eˣ√(e⁴ˣ − e²ˣ + x²)/(x(e²ˣ − 1))`, the quintic
  `eˣ√(e⁵ˣ − e³ˣ + x²)/(x(e²ˣ − 1))`, `eˣ√((e²ˣ + 1)² − x(e²ˣ − 1))/(e²ˣ − 1)` (a relation through the places at
  infinity) and a curve of degree 7 with four poles are not elementary in the four modes, in 0.1 to 6 s (they
  were undecided; the linear algebra confirmed in sympy). Not yet: levels above `ℚ(x)`, and a residue divisor
  that is itself a multiple of the relation in even degree (`√(e⁴ˣ − e²ˣ + x²)/(x(e²ˣ − 1))`: the pole-free
  remainder in even degree).
  **Pole-free integrands in even degree** (session 13): for `θ² = A(t)` of even degree the logarithms of a
  Liouville form of a pole-free `G/θ` are supported above `t = 0` and at the two places at infinity, and
  `KEEvenCore.ke_liouville_logs` (any degree, no place at infinity in the proof) reduces the question to a
  parametric Risch equation `a′ + ½(A′/A)a = G/A − ∑ eⱼBⱼ` once the group `Γ` of those functions is known up
  to finite index (`LogsIn`). Two cases are proved. *No logarithm* (`KEEvenLogs.logsIn_of_certs`): the Manin
  certificate at the abscissa 0 for `A` excludes the divisors `μ(P₊ − P₋)` with the orders at infinity free,
  and the same certificate for the reversed polynomial `X^{deg A}A(1/X)` excludes the Pell units
  (`no_unit_of_certR`: a unit `p² − Aq² = κ` reversed is Pell data with multiplicity `deg p` at 0), so `Γ` is
  the constants times the powers of `t`. *Genus 0* (`PellConic.good_of_pell_gen`, `good_of_unit`,
  `unit_trivial`, `KEEvenLogs.logsIn_conic_gen`): on `θ² = at² + bt + c` the Pell data `p² − Aq² = κt^{2n}`
  are `γ tⁱ V₀ʲ V∞ᵏ` with `V₀ = θ − β − (b/(2β))t` (when `c = β²` in the tower) and `V∞ = θ + st + b/(2s)`
  (when `a = s²`), by a descent on polynomials; a missing square root is proved missing in every realization
  (`KEEven.conSide_spec`). The decision `KEEven.keDecideEven_correct` (both answers, no parity hypothesis; the
  Risch equations by the verified solver) is `UnifiedSqrtEven.uDecideKE_spec` in the tool, and
  `uDecideRelXE_spec` runs it on the remainders of the relation cases. So `1/√(e²ˣ − eˣ + x²)`, the genus 0
  relation case `√(e²ˣ − eˣ + x²)/(x(eˣ − 1))`, `1/√(e²ˣ + eˣ + x)`, `1/√(e⁴ˣ − eˣ + x²)` (also `e⁶ˣ`, `e⁸ˣ`)
  and `D(½ log(U/Ū)) + 1/θ` on `(e²ˣ + 1)² − x(eˣ − 1)²` are not elementary in the four modes (0.1 to 2.3 s;
  they were undecided), checked independently by linear algebra over `ℚ` and by a sympy prolongation of both
  certificates. Not yet: a leading or constant coefficient that is a rational non-square times a square of
  the tower (`1/√(2e²ˣ − 2eˣ + x²)`), degree `≥ 4` with a relation between `P₊ − P₋` and `∞₊ − ∞₋` (a Pell
  unit: only the elementary side answers), `A(0) = 0` (read since session 14, below), a rational part beside `e₁θ`.
  **The reading in front of the square-root routes** (session 14): three normalisations, none of which
  changes a decider. (1) An unexpanded radicand written with one exponential
  (`√(T(T − 1)(T − 4) + x²)/(x(T − 1)(T − 4))`, `T = e²ˣ`) was read directly, and `uDecideS` with the
  tool's certificate `sqrtTowerP` ran the torsion oracle of the curve without a limit (no answer within
  100 s in `--ref` and `--nocert`); the three Manin certificates alone (`UnifiedSqrtPoleFast.uDecideSPPF_spec`:
  a combination of the poles, one pole in odd degree, even degree; no oracle, no bound) now come before it:
  0.2 s. (2) Negative multiples of the argument and radicands divisible by the exponential: the radicand
  is read structurally as a Laurent polynomial `a = ∑ cᵢ Tᵏⁱ` in `T = exp b` (`UnifiedSqrtLaurent.lauT_val`),
  and for an even least exponent `m` the root `√a` is replaced by `√a′ · T^(m/2)`, `a = Tᵐ a′`; the new root
  generates the same field (`lau_core`, `uDecideLauF_spec`). The tool tries the generators `exp b` and
  `exp(−b)`, so the change `t ↦ 1/t` is the same reading: `√(e²ˣ + e⁻²ˣ + x)/(eˣ − 2)`,
  `√(e²ˣ + e⁻ˣ + x)/(eˣ − 2)` (in `e⁻ˣ`: `√(1 + s³ + x s²)/(1 − 2s)`) and `√(e⁴ˣ + x eˣ)/(eˣ − 2)`
  (`A(0) = 0`; in `e⁻ˣ` the cubic `1 + x s³`) are not elementary in the four modes. A radicand with a branch
  point both at `t = 0` and at infinity (`√(eˣ + e⁻ˣ + x)`) is not read. (3) The exponential above other
  exponentials and logarithms (`UnifiedSqrtLevels.uDecideLauM_spec`): the front ends with poles take the
  nodes in the order of their first occurrence and solve at the last one, so the radicand is rewritten
  `0 · z + ∑ cᵢ T^(kᵢ − m)` with `z` the sum of the other nodes (the same `lau_core`), the constant poles
  are proposed with the other nodes replaced by polynomials (`sqrtPMCands`, untrusted, checked by each
  decider), and the search of the certificate of a combination runs on the codes of any level (`pellLFind`,
  untrusted). `√(e³ˣ − eˣ + log² x)/(log x (eˣ − 2))` and
  `eˣ √(e⁴ˣ − e²ˣ + log² x)/(log x (e²ˣ − 1))` are not elementary in the four modes (0.5 s and 5 s; the
  linear algebra confirmed in sympy with the derivation of `ℚ(x, log x)`). Over the other nodes the searches
  are slow: a failed search with two poles takes 12 s, and algebraic constants in the radicand are not
  read by these routes. `uDecideSPA` ends with `uDecideKE` (session 13), so the pole-free curves of even
  degree are reached after the reading too (`1/√(e⁴ˣ − e³ˣ + x²e²ˣ)`, `1/√(e²ˣ − e³ˣ + x²e⁴ˣ)`).
  **Constants on the conic, two branch points, Pell units** (session 15): the gaps of the pole-free
  square-root routes over an exponential. (1) On a conic `θ² = at² + bt + c` a leading or constant
  coefficient may be a rational constant, not a square, times a square of the tower (`a = 2`): the logarithm
  of that side, `V∞ = θ + √κ(st + b/(2κs))`, exists only over constants containing `√κ`, and its column is
  `√κ/κ` times a column over the tower (`KEConicK.col_scale`). The forward direction is proved in the lifted
  realization by cases on whether `κ` is a square there (`ke_forward_conicK`, on `logsIn_conic_gen` as it is:
  no second square root in `ke_lift`), the backward direction by `hcolIn` over `L(√κ)`; the decision is the
  same parametric Risch equation (`keConicK_correct`). `1/√(2e²ˣ − 2eˣ + x²)` and
  `√(2e²ˣ − 2eˣ + x²)/(x(eˣ − 1))` are not elementary, `((4x² − 4x − 2)eˣ + 2x)/((2x² − 1)√(2e²ˣ − 2eˣ + x²))`
  is (`(√2/2) log(V∞/V̄∞)`). (2) A radicand `tᵐN(t)` with `m` and `m + deg N` odd has a branch point above
  `t = 0` and at infinity. Without pole there is **no logarithm and no certificate**: with one point `P₀`
  above `0`, where `t` has order 2, the square of a function supported there times a power of `t` is a Pell
  unit, trivial in odd degree (`KEBranch.logsIn_branch`), so the integral is elementary iff a Risch equation
  has a solution (`keDecideBr_correct`; the reading `UnifiedSqrtBranch.lau_coreO`, `uDecideBr_spec`):
  `√(eˣ + e⁻ˣ + x)` and `√(e³ˣ + xeˣ)` are not elementary (0.1 s), and in degree 1 the route gives the
  classical answers (`√(xeˣ)`, `√(eˣ)/x`). With simple poles at constants the solver of the input's own
  model is `KXBranch.kxDecideBrD_correct`: the core `kxm_core` of the pole routes asks nothing of `A(0)`,
  and for a logarithm `w` of a Liouville form `w² t^(−ord w)` has its divisor supported above the poles, so
  a relation is `NΔ ~ 0` with no term above `t = 0` (`kxe_norel_br`), which the Manin certificate for the
  poles alone excludes (`hnorel_br`); a squared residue that is not constant gives the answer at once
  (`kx_forward_constQ`). `√(e³ˣ + xe²ˣ − 2xeˣ)/(eˣ − 2)` is not elementary (0.2 to 0.9 s), and the relation
  cases are decided in both directions with the pole-free decider on the remainders
  (`UnifiedSqrtBranchP.uDecideRelB_spec`). The reading with the half base (`S = exp(b/2)`, an even radicand
  `N(S²)` with a non-zero constant term, the existing deciders) remains as a fallback. (3) In even degree `≥ 4` the decision is split in two independent steps
  (`KEEvenG.keDecideEvG_correct`). *Equal orders at the two points above `t = 0`*: by the certificate at 0,
  or with no certificate when `A(0)` is not a square in the tower (`eqOrd_of_nonsquare`: Pell data with a
  positive multiplicity give `√A(0) = −p(0)/q(0)`); the certificate is a statement over the algebraic
  closure and cannot exist for a radicand even in `t` (`(t² + 1)² + x`: the quotient conic gives
  `4(P₊ − P₋) + … ~ 0` over `ℚ(x)(√(1 + x))`), where the second proof applies. *The Pell units*: none, by
  the certificate of the reversed polynomial or because the leading coefficient is not a square
  (`nounit_of_lc`), or of rank one over a given unit `U`: `Vⁿ = cUᵏ` (`PellRank1.unit_rank_one`, on
  polynomials only: the signed degree `± deg p`, by `lc p = ± s₀ lc q`, is additive, `same_sign`,
  `opp_sign`), and then `z′/z ∈ Fₘ + ℚ·U′/U` (`logsIn_unit_core`) and the decision is the parametric equation
  with the column of `U` (any proposed unit, checked; the proposal by three steps of the continued fraction
  of `√A`). `1/√((e²ˣ + eˣ + 1)² + x)` (1 s) and `eˣ/√((e²ˣ + 1)² + x)` (0.3 s) are not elementary, and
  `1/√(xe⁴ˣ + eˣ + x + 1)` needs no certificate. (4) Algebraic constants in the radicand
  (`√(e³ˣ − √2eˣ + x²)`) were assessed and are **not** reachable by a front end: a realization of the tower
  over the curve `y² = 2` does not exist, because `√2` is a constant of the realization and the base curve
  must be irreducible over its constants; it needs the codes of `Curves.MT` over a number field. All in the
  four modes (`uDecideKEK_spec`, `uDecideRelXEK_spec`, `uDecideSPAK_spec`, `uDecideBr_spec`,
  `uDecideBrPA_spec`, `uDecideRelB_spec`; 93 vectors, 69 N and 24 E, at most 3.9 s), checked independently by linear algebra over `ℚ` and by a sympy
  prolongation of the certificates. Not yet: several poles related among themselves or a double pole at a
  branch point, a relation `μ(P₊ − P₋) ~ λ(∞₊ − ∞₋)` defined over the tower (`A(0)` a square and no
  certificate at 0), units beyond three steps of the continued fraction.
  **Speed and failing fast** (session 15): no new decider, the same theorems reached sooner. (1) The
  deciders for one square root over an exponential take the coefficient `e₁` of the root in lowest terms
  in the exponential; the library computed it by Euclid's algorithm in `ℚ(x)[T]`, 45 s on the single
  fraction `(x²θ + θ/t)′`, `θ² = t⁴ − t + x²`, and three deciders ran it (143 s in `--ref`).
  `UnifiedSqrtQuick.TW.reduceFast` finds the constant roots of the denominator by evaluation, solves a
  remaining factor of degree at most 2 and divides the common factors out exactly, without a gcd of
  numerator and denominator (untrusted; the same poles as before on the 454 vectors with a square root
  over `exp`/`log`, wherever the old function ends). (2) The reduced coefficient is now what the verified
  front ends receive: `runSqrtG_spec` checks it against the split of the expression by a zero test in
  the tower (`compsAgree`), for every front end with the theorems of `frontSqrtPellD`. Before, the
  unified deciders handed over the split as it is, which the front ends refuse when a square root stands
  in a denominator beside a pole (`G/((T − 1)√a)` is split as `G(T − 1)√a/((T − 1)² a)`):
  `(2x eˣ − x − 2eˣ + 2)/((eˣ − 1)√(x² + 4e²ˣ − 2eˣ))` was outside the reference function and is now
  *not elementary* in the four modes (0.1 s). (3) `uDecideSQ_spec`: the three Manin certificates and the
  pole-free deciders of odd and even degree as one function, with no torsion oracle, run first on one
  square root over the powers of one exponential when the radicand is light (`sqrtLight`, a gate): the
  exact derivatives `(x²θ + θ/t)′` and `(xθ)′`, `θ² = x t² + t + x + 1`, take 0.4 s and 0.1 s (143 s and
  12.7 s). (4) Gates, none part of a theorem: no certificate search with the torsion oracle over the
  tower on a constant curve of genus 1 with poles (`√(T(T − 1)(T − 4) + 1)/((T − 1)(T − 4))`, `T = eˣ`:
  2 s by `uDecideE0`, from 18.9 s, and the default mode now answers; also in the expanded form, 25 s
  before); the proposals `rexDecideN` are not run on dependent exponentials taken as independent atoms
  (10 s to more than 5 minutes); no front end on a radicand whose remainder sequence with its derivative
  is beyond a size bound (`sqrtHeavy`: the squarefree test of the front ends, verified code, does not end
  in minutes on `1/√(e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1)`, which is now outside after 23 s), and only the
  pole-free decider of the parity of the degree. (5) Cube, fourth and sixth roots over a logarithm with poles: the
  components in lowest terms, checked (`UnifiedRootPoleP.uDecideRPL_spec`, the analogue of `uDecideRPF`):
  `∛(log²x − log x + x)/(x(log x − 2))` is *not elementary* in `--ref` (outside before). (6) The search of
  the certificate of a combination of poles over other nodes scales its vectors (`sclLC`): a failed search
  with two poles over `ℚ(x, log x)` takes 6 s, from 12 s. (7) `rtb`: a *not elementary* of the decision
  routes is printed as soon as it is ready (8 s before, the wait for an antiderivative), and `--total`
  no longer runs the reference decision a second time without a limit; the benchmark of the default mode
  goes from 1492 s to 1233 s on the vectors of main (same machine, same load), `--ref` from 608 s to 566 s.
  A sweep of 400 inputs derived from
  the test vectors (four modes, 30 s) lists what remains slow: the squarefree test of the front ends on
  radicands of degree 7 with several coefficients in `x`, Euclid's algorithm in the certificate searches
  of `uDecideS`, constant curves of degree 4 with poles, pole-free roots over two transcendentals.
  **Different orders above `t = 0`, related poles at a branch point, multiple poles** (session 16): three
  gaps of the square-root routes over an exponential. (1) In even degree `≥ 4`, when `A(0)` is a square of
  the tower and the certificate at 0 fails, a function `W₀ = p₁ + q₁θ` with `p₁² − Aq₁² = κtʲ`, `j > 0`,
  `q₁(0) ≠ 0` may exist over the tower (an even radicand `B(t²)` whose quotient conic has `B(0)` a square):
  its orders at the two points above `t = 0` differ (`KEEvenW.w0_ord`), and for any function `z` supported
  above `0` and at infinity, `z^(a−b) W₀^(s−r)` has equal orders there, so it is a power of `t` times a Pell
  unit (`unit_of_eq`). With a Pell unit `U` of rank one (`PellRank.unit_rank_one`) `LogsIn` holds with the
  two witnesses `W₀`, `U` and no certificate (`logsIn_w0_unit`), with none the witness `W₀` alone
  (`logsIn_w0_none`), and the decision is the parametric Risch equation with their columns
  (`keDecideEvW_correct`; `W₀` proposed from the Pell unit of the reversed polynomial and checked):
  `eˣ/√(e⁴ˣ + (2 + x)e²ˣ + 1)` and `e⁻ˣ/√(e⁴ˣ + xe²ˣ + 1)` are not elementary (0.4 to 0.9 s), the integrand
  of `½ log(W₀/W̄₀) + tθ` is elementary (`UnifiedSqrtEvenW.uDecideKEW_spec`, `uDecideRelXEW_spec`,
  `uDecideLauFW_spec`). (2) At a branch point above `t = 0` the poles may be related among themselves
  (`θ² = t³ + (x² − 5)t² + 6t`: `Δ₂ + Δ₃ ~ 0`); the certificate of a combination of the poles (a72's
  `PellLin`) with the poles alone as points excludes every relation `NΔ ~ 0` whose weighted sum
  `∑ν_q m_q β_q ∏(c_q − c_i)` is not zero (`KXBranchL.hnorel_br_lin`, `kxDecideBrDL_correct`):
  `√(e³ˣ + (x² − 5)e²ˣ + 6eˣ)/(x(eˣ − 2)(eˣ − 3))` is not elementary (0.5 s), where the reading with the
  half base needs `√2`, `√3`. (3) A pole of order `m ≥ 2` at a constant is removed by Hermite steps
  `F = β√a/(t − c)^(m−1)`, `β = −L/((m − 1)ηc)`, proposed over `ℚ(x)[t]` and checked as `e = F′ + e'` in
  the normal forms of the nodes (`UnifiedHermite.hermCheck_iff`, with the symbolic derivative `dUE`), the
  remainder decided by the routes with simple poles (`uDecideH_spec`):
  `√(e³ˣ + xe²ˣ − 2xeˣ)/(eˣ − 2)²` is not elementary (0.25 s, a squared residue that is not constant), the
  derivative of `xθ/(t − 2) + θ` on the same curve is elementary.
  **Constant quartics, `W₀` over `ℚ(√κ)`, triple poles** (session 17, a83). (1) *A birational
  change of model checked by zero tests* (`UnifiedBirat.biratRun_spec`): an expression in `v` with
  one node `r` is read in a new variable `X` with a new root `W = √P(X)`, the data (`X`, `W` as
  expressions in `v, r`; `v`, `r` as expressions in `X, W`) proposed by untrusted code and only the
  identities `W² = P(X)`, `v = V(X, W)`, `r = Y(X, W)` checked by `REL.zeroNF`; `X′ ≠ 0` follows
  (otherwise `W` and `v` would be constants), the field is generated by `X, W`, and the decision
  of any decider on `e(V, Y) · V′` with the derivation rescaled by `1/X′` is the decision of `e`.
  With it a square root of a quartic with rational coefficients over `exp x` (`g(v)/v`, two places
  at infinity) is read on a cubic model (`EllQuarticSq`'s `X = y − g(v)`, `W = h(v)X − c′`, after
  `v = x₀ + 1/T` at a rational root or a rational point) and decided by the front end of one place
  at infinity over the field of the poles with the torsion oracle by proposal
  (`uDecideSHF_spec`, `uDecideCQ4_spec`): `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 4)` and nine more are *not
  elementary* in the four modes (1 to 3.5 s; checked independently by the reduced orders of
  `P − P̄` modulo three primes). (2) *`W₀` over `ℚ(√κ)`* (`KEEvenWK.keDecideEvWK_correct`): when
  `A(0) = κ β²`, `κ` a rational non-square, the function with different orders above `t = 0` is
  `√κ p + q θ` with `p + q √(A/κ)` over the tower; in the lifted realization either `√κ` is there
  and its column is `√κ/κ` times a column over the tower (`col_scaleQ`), or `A(0)` is not a square
  and the orders above `0` are equal (`eqOrd_of_nonsquare`); `exp(x)/sqrt(exp(4*x)+x*exp(2*x)+2)`
  is *not elementary*, `(√2/4)(log((√2 p + θ)/(√2 p − θ)))′` elementary (`uDecideKEWK_spec`).
  (3) *Triple poles*: the remainder of the Hermite step decided by the deciders on the data of
  `sqrtRedQ` first (`UnifiedHermiteQ.uDecideHQ_spec`): `√(e³ˣ − eˣ + x²)/(eˣ − 2)³` is *not
  elementary* (0.8 s; no answer before). Not yet: the relation case with `√κ` at a pole, a Pell
  unit over `ℚ(√κ)`, quadruple poles, constant quartics with poles at irrational points.
**Square roots rescaled by a rational constant, Hermite steps one at a time, constant curves with irrational poles (session 18, a88).**
When the points of `θ² = a` above a pole need `√κ` (`sqrt(exp(2*x)-exp(x)+2*x^2)/(x*(exp(x)-1))`, `a(1) = 2x²`), or a Pell unit exists only over `ℚ(√κ)` (`exp(x)/sqrt(2*exp(4*x)+x*exp(2*x)+3)`, leading coefficient `2`), the integrand is read on `θ̂² = a/κ`: `kapRun D κ` (`Mixed/UnifiedKappa.lean`) checks `e[√a ↦ √κ √(a/κ)] = √κ · e[√a ↦ √(a/κ)]` in normal forms and runs any correct decider `D` on `ê = e[√a ↦ √(a/κ)]`. **`kapRun_ok`**: the realization is extended by a root `γ` of `X² − κ` (`AdjoinRoot`, a finite, hence elementary, extension; `γ′ = 0`), where `e = γ ê` and the field is generated by the nodes of `ê` over its constants; so `e` and `ê` are elementary together, with no case distinction on whether `√κ` lies in the field. `κ` is proposed (untrusted) from the values of `a` at the poles (`uDecideKapRel`: the relation case `uDecideRelXEWK` on `ê`, hooked in `relPE`) or from its leading coefficient (`uDecideKapKE`: `uDecideKEW`, `uDecideKEWK` on `ê`, in `powP`). The Hermite steps of a multiple pole are checked one at a time (`Mixed/UnifiedHermiteS.lean`, `hermChain_ok`, `uDecideHS_spec`), each remainder with one inverse of a polynomial in `x`: the single check of all the steps exceeded the size bound of the normal forms for a quadruple pole (`√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴`, now *not elementary* in 4 to 6 s). Constant curves of genus at least 1 over `exp x` whose poles lie over a number field of degree more than 4 (`√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)`, `…/(e³ˣ − 1)`, `√(e⁵ˣ + eˣ + 1)/(e²ˣ − 2)`), where every route ran without end, get *no answer* at once in the four modes (`Mixed/UnifiedQ4Gate.lean`, `Uni.constRefuse`, an untrusted gate that cuts no benchmark vector).
**The exponential on top of the tower, `√κ` after the Laurent reading, Hermite steps as polynomial identities (session 19, a89).**
A root over `x`, `log x` and `exp(k x)` is decided by the front ends on the tower of its nodes in the parsed order; for `1/√(eˣ + 2 log x + x)` that order puts `log x` on top, the radicand is of degree 1 over `ℚ(x)(eˣ)` and the Risch equation over the logarithmic level never ends. `swapRun D n a a' e` (`Mixed/UnifiedSwapXL.lean`) replaces the root node `root n a` by `root n a'` after checking `a = a'` in the normal forms of `e`, and runs any correct decider `D` on the result (**`swapRun_ok`**: the same field, the new node realized by the old value); with `a'` the radicand written with its exponentials last (`expLast`, untrusted), `eˣ` is on top, `A = eˣ + a₀` is pole-free of odd degree with `a₀` not a square, and `uDecideTw` answers through `keDecide` (**`uDecideXLS_spec`**): `1/√(eˣ + 2 log x + x)` and `1/√(e³ˣ + 2 log x + x)` are *not elementary* (7 to 9 s), `1/√(eˣ + x log x)` in 0.3 s. Because the cost of that Risch equation still grows fast with `a₀` (`log x/x`, two powers of `eˣ`, cube roots: no end), the family is gated: the light radicands `c xⁱ e^{dx} + α log x + β` (`d` odd, `deg β ≤ deg α + 1`) are decided (`uDecideXLG_spec`), the others get *no answer* at once in the four modes (`Uni.xlRefuse`, an untrusted gate that cuts no benchmark vector). The Laurent reading in `exp(−x)` now hands its normalized form to `uDecideKapKE` (`Mixed/UnifiedKapLau.lean`, **`uDecideLauFKap_spec`**): `exp(-x)/sqrt(2*exp(4*x)+x*exp(2*x)+3)` (`W₀` over `ℚ(√6)`, the unit over `ℚ(√3)`) is *not elementary*. The Hermite steps of a multiple pole are checked as identities of polynomials in `T` over `ℚ[x]` (`Mixed/UnifiedHermiteP.lean`): `2 a V² D' N = D D' (2a (U′V − UV′) + UVa′) + 2 a V² D N'` with the derivatives computed on the polynomials (**`bev_der`**: `T′ = η T`), the denominators nonzero by their factors (`T − c`, polynomials in `x`, or a zero test), and the bridge **`step_val`**: `(N/D)√a = ((U/V)√a)′ + (N'/D')√a`; **`hermP_ok`**, **`uDecideHP_spec`**. The nonzero tests of the squared denominators in the normal forms are gone: quintuple poles `√(e³ˣ − eˣ + x²)/(eˣ − 2)⁵` from 10.9 s to 3.2 s, `√(e⁴ˣ − eˣ + x²)/(eˣ − 2)⁴` from 10.6 s to 2.9 s.
**Session 20 (a92): the degree lemma, and the Hermite link read exactly.** A square root over a
tower whose top level is an exponential `t`, `θ² = A(t)` of odd degree with `A(0)` not a
constant times a square: for `B ≠ 0` with `deg_t B < deg_t A` (or `deg_t B = deg_t A` and
`B(0) = 0`) the Risch equation `y′ + ½(A′/A) y = B/A` of `∫ Bθ/A` has no solution
(`Differential.halfRde_no_sol`, `Mixed/KEDeg.lean`: no pole at a normal prime since the residue is
`0` or `½`; then `y = N/tᵏ`, and the top coefficient `w = lc(A) lc(N)²` with
`w′ = −(2(deg N − k) + deg A) η w`, the bottom one `w = A(0) N_j²` with `w′ = 2(k − j) η w`, and
`2A(0)N_k′ + A(0)′N_k = 2B(0)` leave no room). `keNeg` answers *not elementary* there without
solving the equation (`keNeg_correct`), through the front ends `frontSqrtENeg`/`frontSqrtAutoNeg`
and `Uni.uDecideXLD` (`Mixed/UnifiedXLDeg.lean`, the family of `xlFamily`, also after the
radicand is rewritten with the exponential on top). `1/√(eˣ + 2 log x + x)` goes from 7.4 s to
47 ms, and inputs the tool refused at once are now decided in 40–80 ms
(`1/√(eˣ + log x + x²)`, `1/√(eˣ + log² x + x)`, `eˣ/√(eˣ + 2 log x + x)`, `1/√(log x + eˣ + e³ˣ)`,
`1/√(eˣ + log(x+1))`, which ran without end). Hermite steps (`Mixed/UnifiedHermiteP2.lean`): the
coefficient is read exactly as `N/(Aʲ ∏ Dᵢ)·θᵇ` (`rdE_val`, `θ⁻¹ = θ/A`), the link
`e = (N₀/D₀)√a` becomes a polynomial identity, and the factor `A` of the denominators is nonzero
unless `θ = 0`, when every term vanishes (`chainP3_spec`, `hermP3_ok`, `uDecideHP2_spec`); with
the size gate of the proposal moved after the cancellation, the quintuple E vector
`(√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴)′` is *elementary* in 0.45 s (`--ref`; no answer within 40 s before).
Constant curves whose poles are irrational are still refused at once.
  **Constant curves with irrational poles** (session 22, a96). `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)`,
  `…/(e³ˣ − 1)`, `√(e⁴ˣ − eˣ + 1)/(e²ˣ − 2)`, the quintic `√(e⁵ˣ + eˣ + 1)/(e²ˣ − 2)` and 15 more
  were refused at once (`constRefuse`: the field of the poles has degree 8, where the library's
  field construction, root finder and torsion oracle do not end); they are now *not elementary*
  in the four modes (0.45 to 3 s). Two changes, both proved (`ConstPiece.lean`, standard axioms).
  (1) *One residue component suffices for a negative answer* (`superLogN_sound`,
  `superFrontPtsN_sound`): `superLogDecide` waits for the oracle's verdict on every component;
  Abel's direction (`abel_component`) needs only one of infinite order, so the components are
  tried in turn. (2) *A torsion oracle over a subfield* (`torsSubN_spec`): the points of one
  component are read over the subfield they generate (`ℚ(√2, √(6 + √2))`, degree 4, inside the
  field of degree 8 of all the poles), the subfield and the coordinates proposed by untrusted
  code and checked through the embedding `emb`; non-torsion there (two primes, `torsOracleH`)
  is non-torsion over the big field by descent (`principalMulN_descend`). The field of all the
  poles, its roots and ordinates are built by a fast untrusted Trager tower (`PF.buildField`:
  0.5 s instead of 28 s for the library's `poleField` and `nfRoots`) and checked by the proved
  front end (`supPtsN_sound`, `uDecideCN_spec`, through a83's cubic model for the quartics).
  Only *not elementary* is answered; checked independently by the reduced orders of `P − P̄`
  modulo two primes on the original curves (`check96.py`, all 19 vectors). Not yet: fields of
  degree 16 (`…/(e²ˣ + 1)`, `…/(e²ˣ − 3)`: correct but 12 s, left refused), `…/(e⁴ˣ − 2)`.
  **Constant curves: faster torsion checks, and poles over two fields** (session 23, a99). The
  slowest vector of the suite, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` (8.7 s in the four modes), is answered
  in about 1.2 s, and the other constant curves of genus 1 and 2 over `eˣ` gain 0.3 to 6 s, with no
  answer changed. The certificate was already the cheap one (the reduced class of orders 13 modulo
  7 and 96 modulo 17, incompatible); its check was slow: the test "`96 Γ̄` is principal modulo 17"
  searched a kernel of 383 columns by two list eliminations, and the oracle of a component was asked
  twice. Now an untrusted array elimination proposes the kernel vector and one linear combination
  checks it (`kerTest`), the oracle is asked once per component, and both are proved equal to the
  originals (`prinTestRF_eq`, `torsOracleF_eq`, `superLogDecideF_eq`, `TorsFast.lean`), so the
  three routes that use the oracle keep their specifications (`uDecideCHFast_spec`,
  `uDecideCQ4Fast_spec`, `uDecideCNFast_spec`). Second, the constant curves whose poles need a
  field of degree 16 (`√(e⁴ˣ + eˣ + 2)/(e²ˣ + 1)`, `…/(e²ˣ − 3)`, `…/(e²ˣ + 2)`, `…/(e²ˣ − 5)`, refused
  before) are *not elementary* in 1.4 to 2.1 s, and 11 more of the family: no field of degree 16
  is built. The poles split into orbits with coordinates in `ℚ(√d)` and the others, whose field
  `ℚ[θ]/(M₂)` has degree at most 8; the computation runs in the tower `(ℚ[θ]/(M₂))(√d)` (Mathlib's
  `QuadraticAlgebra`), a field because `d` is not a square in `ℚ[θ]/(M₂)` — certified at one prime
  where `ℚ[θ]/(M₂)` embeds in `ℚ_p` and `d` is not a square modulo `p` (`nsqCert_sound`) — and the
  component of the residues along `√d`, which lives on the points over `ℚ(√d)`, is certified of
  infinite order there by descent (`torsSubG_spec`, `supPtsQ_sound`, `kum_transfer2`,
  `uDecideCNQ_spec`, `TowerField.lean`). Checked independently (plain Python: an independence prime
  and the reduced orders of `P₀ − P̄₀` at two primes on the original curves). Not yet: poles whose
  second field contains `√d` and is not decided component by component, fields of degree ≥ 32.
  **Constant curves: a hang removed, a component moved, and the elementary side** (session 24,
  a101). `√(e⁴ˣ + e³ˣ + 1)/(e²ˣ − 2)` never ended: the untrusted builder of the field of the poles
  factors norms by Zassenhaus's method, whose equal-degree splitting tried only the elements
  `a + bx + cx²`, and two quartic factors modulo 3 of one norm are not separated by any of them.
  The builder now uses a bounded copy (`ZFBounded.lean`: trial elements of every degree below the
  degree, fuel, a budget on the recombination; `none` instead of no end), and the input is *not
  elementary* in 1.5 s; a sweep of 69 perturbed quartics and quintics in `eˣ` with irrational or
  complex poles ends in all four modes (51 *not elementary*, at most 3.6 s; 18 refused at once,
  fields of degree > 8). `√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)` had its one residue component on points over
  `ℚ(i, √2)`, where the reduced orders of a genus-2 class are too large to test; the function
  `y + √2`, which vanishes at the five points of ordinate `−√2`, moves it to
  `6(0, √2) + 2(1, √2) + 2(−1, √2)` over `ℚ(√2)`. The move is proposed by untrusted code and
  checked: the two principal divisors by the linear-algebra test, the combination pointwise, and
  `PrincipalMulN.combine` (integer combinations of principal divisors on one list of points) gives
  `torsMove_spec` (`ConstMove.lean`, `uDecideCM_spec`): *not elementary* in 2.0 s. The tests modulo
  `p` got faster on the way, for every route on the torsion oracle: each column of the
  Riemann–Roch system in linear time and the square-root branch jets in quadratic time, checked
  and equal by uniqueness of branch jets (`colsNG_eq`, `agreeL_fastBranch`, `ColsFast.lean`), and
  the primes proposed before their certificates of good reduction are searched. Last, these
  curves had only the negative answer: `uDecideCE` (`ConstPieceE.lean`, `uDecideCE_spec`) runs the
  library's full decision over the field of the poles — every component torsion with a checked
  principal multiple, the logarithms built and the exactness test run — so derivatives of
  `log(p + √(p² − D)) − ½ log D` in `eˣ` with irrational roots of `D` are *elementary* in 0.5 to
  0.85 s (7 E vectors and 8 N vectors added, checked independently in plain Python and sympy).
  Not yet: denominators like `e⁴ˣ − 2` (one field of degree ≥ 32; a per-orbit statement is the
  next step), and an E case over a field of degree 6 still takes 7 s.
  **Constant curves: one pole at a time** (session 25, a104). The negative side of the
  constant-curve routes needed one field containing every pole and its ordinate, and was refused
  when that field has degree above 8: `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)` needs a field of degree about 64.
  Abel's theorem only needs one rational functional on the residues. Take the functional that is 1
  on the residue `ρ₀` at one pole `P₀ = (α, β)` and 0 on all the others: its divisor is `P₀ − P̄₀`,
  defined over `ℚ(α, β)`. This functional exists as soon as `ρ₀` is outside the span of the other
  residues, and one prime `p` certifies that: modulo `p` the poles split into distinct roots, and
  `f` is a nonzero square at all of them except one root conjugate to `α`. Then the field of the
  other poles and ordinates embeds into `ℚ_p` with `α` sent to the Hensel lift `z₀` of that root
  (Mathlib's extension of embeddings along split polynomials), and `β` would become a square root
  of `f(z₀)`, which does not exist (`pCert_sound`, `indep_of_padic`, `ConstPointCert.lean`).

  `abel_componentL` is `abel_component` for any functional with integer values. The front end
  runs over a field that is never built (`supPtsPC_soundF`, `ConstPoint.lean`). The Hermite
  reduction is computed over `ℚ` and mapped. The partial fractions come from Lagrange's
  interpolation, not from a computation. `NFC.exists_nf` supplies the number field only inside the
  proof (`kum_transferP`). The torsion oracle runs over `ℚ(α, β)` (degree at most 8), and the class
  descends there.

  Result: 44 quintics in `eˣ` over `e³ˣ ± 2`, `e³ˣ + 3`, `e³ˣ − 5` and `e⁴ˣ ± 2` are *not elementary*
  in 0.25 to 1.6 s in all four modes (`uDecideCP_spec`, `ConstPointRoute.lean`). This includes the
  named one and 7 of the 8 quintics among the 18 refusals of session 24, and every vector was
  checked independently in plain Python. The quartics stay refused: their cubic model has no
  rational branch point, so it pairs the residues `±ρ` at two different abscissas.
  **Constant quartic curves: one pole at a time** (session 26, a105). Session 25 decided constant
  curves of odd degree one pole at a time, but refused the quartics. A quartic is read on a83's
  cubic model, whose origin is a point at infinity, and that model does not commute with
  `y ↦ −y`. So the residues `±ρ` of a pole `(α, ±β)` of the quartic sit at two different abscissas
  of the model, `X₁ = X(α, β)` and `X₂ = X(α, −β)`, and the residue at `X₁` is never outside the
  span of the other residues of the model. Here the functional is `1` on the residues at
  `(X₁, W₁)` and `(X₂, −W₂)` together and `0` on all the others. Its divisor is
  `2 (X₁, W₁) + 2 (X₂, −W₂)`, the class of `2 (P − P̄)` on the quartic, defined over `ℚ(α, β)`.

  The functional exists when `β` is outside the field of the other poles and ordinates of the
  quartic. One prime certifies that, as in session 25, but on the quartic (`field_of_padic`,
  `QuartPoint.lean`). The quartic only certifies; the decision is still made on the model. The
  bridge is a set of identities over `ℚ` (`revOK`, `rev_point`, `QuartPointDef.lean`), checked
  with the two maps given as data. The backward map sends a point of the model to the quartic, and
  the forward map sends that point back. Every pole of the model with a nonzero residue goes back,
  for one of its two ordinates, to a pole of the quartic. Then every residue of the model outside
  the pair lies in that field, and the residue of the pair does not (`pair_mem`). The front end
  is session 25's over a field that is never built (`supPtsQC_soundF`). The oracle certifies the
  two-point class non-torsion over `ℚ(α, β)` (degree at most 8).

  Result: 58 quartics in `eˣ` over `e³ˣ ± 2`, `e³ˣ + 3`, `e³ˣ − 5`, `e³ˣ + eˣ + 1` and `e⁴ˣ ± 2`,
  `e⁴ˣ + 3` are *not elementary* in 0.4 to 2.6 s in all four modes (`uDecideCQP_spec`,
  `QuartPointRoute.lean`). This includes 8 of the 10 quartics that session 24's sweep refused, and
  every vector was checked independently in plain Python on the quartic itself. The other 18 of
  the 76 candidates are still refused, and none of them has a certificate prime on the quartic.
  **A rational pole separated by a trace; the elementary side by a Mumford pair** (session 27,
  a108). Sessions 25 and 26 certified one residue `c₀ β₀` outside the span of the others by
  showing `β₀` outside the field of the other poles and ordinates. That fails when the norm of the
  ordinates of an orbit is in the square class of another ordinate (including the case of a
  rational point), and 30 constant curves of genus 1 and 2 were refused for that reason. Here the
  target is a **rational** pole `(a₀, β₀)`, `β₀² = q(a₀)`, and the functional is the trace
  `x ↦ Tr(x/β₀)` over a finite subfield containing everything (`TraceCert.lean`: `trace_odd`,
  `indep_of_trace`). Every other residue is `c(α) β` with `c ∈ ℚ(α)` and `β² = q(α)`. When
  `q(α)/q(a₀)` is not a square in `ℚ(α)`, the trace of `β/β₀` over `ℚ(α)` is zero, so the
  functional vanishes there whatever the relations between the ordinates. One small prime per
  factor of the other poles certifies the non-square (`nsCert_sound`: Hensel, Euler's criterion).
  The divisor of the functional is `(a₀, β₀) − (a₀, −β₀)`, over `ℚ(β₀)`, and the oracle
  certifies it non-torsion there. On a quartic, read on a83's cubic model, the residues of the
  model are first shown odd in `y` by an identity of the forward map checked modulo each factor
  (`oddOK_eval`), so a model residue above `(α, β)` is `± V(α) β`. Result: 28 of the 30 (17
  quartics, 11 quintics, over `e³ˣ ± 2`, `e³ˣ − 5`, `e³ˣ + eˣ + 1`, `e⁴ˣ ± 2`, `e⁴ˣ + 3`) are *not
  elementary* in 0.2 to 1.6 s in all four modes (`uDecideCT_spec`, `uDecideCQT_spec`), each
  checked independently in plain Python on the curve itself.

  The elementary side: when the poles form an orbit `S_T = 0` whose ordinates are `Y₀(t)` with
  `Y₀ ∈ ℚ[t]` (the divisor is the Mumford pair `(S_T, Y₀)`, defined over `ℚ`), a function
  `U = p + q √A` vanishing on it is found by linear algebra over `ℚ` modulo `S_T`, and the
  library's relation check verifies `e = c (U′/U − Ū′/Ū)/2` in normal forms (`RelMum.lean`,
  `uDecideRelMX_spec`). The field of the poles is never built. 37 integrands
  `d/dx [log(p + √A) − ½ log D]` with `D` of splitting field of degree 8 or 24 (for example
  `e⁴ˣ + eˣ + 1`), which the tool refused or did not finish within 16 s, are *elementary* in
  about 0.1 s.

  **Divisors given by Mumford pairs over ℚ; the trace functional on whole orbits** (session 28,
  a109). The poles of a constant curve `y² = f` often form orbits `U(α) = 0` whose ordinates are
  `γ w(α)`, with `γ² = q₀ ∈ ℚ` and `f ≡ q₀ w²` modulo `U`. Then every residue is `γ g(α)` with
  `g ∈ ℚ[x]`, and the functional `z ↦ Tr(z/γ)` over a finite subfield containing everything is

  **Cantor chains for the Mumford oracle; sextics on their quintic model** (session 29, a111).
  a109's oracle proved `m Γ̄` principal modulo `p` with one function of degree `m deg Γ`, so it
  stopped at orders of a few hundred. The class of `c Γ` is now followed along a **Cantor chain**
  (`MumChain.lean`): each step adds two classes `D₁`, `D₂` and names the reduced sum `D₃`. A step
  is certified by one function `A + B y` of small degree that vanishes on `D₁ + D₂ + ι D₃`, the
  points cancelling between `D₁` and `D₂` or between the sum and `D₃` removed by polynomials in `x`
  (`rep_step`). The divisors come from the valuations of the superelliptic function field
  (`ordAt_mum`). A chain ending in a constant pair gives `m Γ` principal (`rep_final_pos`). A chain
  ending in a pair of degree between 1 and `deg f − 1` shows that `t Γ` is not principal: the
  quotient would be a polynomial in `x` whose divisor is not symmetric (`rep_final_neg`). The
  checker (`MumChainCheck.lean`, `MumChainSound.lean`: `mumCheckC_sound`, `mumAny_sound`) costs
  `O(log m)` small divisibility tests. The untrusted proposer computes exact orders in
  `Jac(𝔽_p)` by baby-step giant-step, up to `3·10⁵` here. Of a109's 216 grid quintics
  `√f(eˣ)/S(eˣ)`, 215 are now *not elementary*; a109 decided 41. The last one has order 8 at
  every prime. The 162 that are new and take at most 4 s are test vectors; each is checked by
  independent Python code. Sextics with a rational root `x₀` are read on the quintic model
  `X = 1/(v − x₀)`, `W = y X³` (`MumSextic.lean`, `uDecideCMu6_spec`). 67 sample sextics are *not
  elementary* in 0.2 to 1.5 s.

  **Genus 1 first; sextics with a rational root on every odd route; quartics twisted by their
  leading coefficient** (session 30, a116). A survey of 320 constant curves `√f(eˣ)·P(eˣ)/S(eˣ)`
  (`deg f` 3 to 6, 20 denominators) found 111 refusals and 56 inputs without an answer in 40 s.
  All 35 genus-1 inputs (a cubic radicand) were among the latter: the gate of the constant-curve
  routes skipped degree 3, and the routes reached instead ran torsion oracles without end.
  `PE.constCubic?` now runs the routes of `PE.constPiece?` on them first; all 35 are *not
  elementary* in at most 1.8 s. Sextics with a rational root were read on their quintic model
  only by a109's Mumford-pair route. `ConstSextic.lean` (`sexRun_spec`, `uDecideC6X_spec`) runs
  a108's rational pole by a trace and a101's full decision there as well; all 16 such grid
  sextics are decided. A quartic without a rational point has no cubic model over `ℚ`. But
  `√q = √κ √(q/κ)`, with `κ` the non-square part of the leading coefficient, gives a twist whose
  points at infinity are rational. a88's rescaling (`kapRun_ok`: the realization extended by `√κ`)
  carries the decision on the twist back to the original. `ConstQuartKap.lean`
  (`uDecideCK4_spec`) runs a108's trace and a109/a111's Mumford pairs on the twist's cubic model:
  31 of 37 such quartics are decided, 6 of them inputs with rational poles that ran without end
  before. On the grid the totals went from 153 to 235 decided. Of the 85 still undecided, 73 are
  genus-2 curves without a rational Weierstrass point. These have no odd model over `ℚ`, and
  deciding them needs Abel's theorem with two places at infinity. 53 new vectors; each is checked
  by independent Python code (a rational pole separated by a non-residue, orders at two primes:
  Cantor for odd models, Riemann–Roch linear algebra modulo `p` for quartics).

  **Sextics without a rational root: the quintic model at a root, inside the proofs only**
  (session 31, a118). A genus-2 curve `y² = f(v)` (`deg f = 6`) has a model of odd degree over
  `ℚ` only when `f` has a rational root. That was 73 of the 85 inputs still undecided on a116's
  grid. Nothing is computed over `ℚ(θ)`, `θ` a root of `f`. In the proofs, `θ` and `√lc(f)` join
  a104's number field (`kum_transferMob`). There `t = 1/(v − θ)` and `w = y t³` give
  `w² = P(t)` of degree 5, and the derivation is divided by `t′` (`mobLog_sound`). The images
  `(0, ±√lc)` of the two points at infinity are ordinary points of this model. Their residues
  lie in `√lc · ℚ(θ)` (`res_struct0`, from the expansion alone), so the trace functional kills
  them when `lc/q₀` is not a square in `ℚ(θ)`; one prime certifies this. Abel's theorem
  (`abel_componentR`, `superLogR_sound`) then runs on the odd model. The functional is a109's
  `±eₖ` on the orbits where `f/q₀` is a square, and 0 on the others (a108's certificate prime per
  factor; `exists_trace_functional2`). Its divisor is certified non-torsion on the model
  (`mobCheckC_sound`). `ℚ(θ)(α)` embeds in `ℚ_p` with `θ` sent to the lift of a simple root `r`
  of `g` modulo `p` (`embed_theta`). The model reduces to `mobC f̄ r` with points
  `1/(x − r)`, so a111's Cantor chains run there unchanged, at a different root for each of the
  two primes. On the 73 inputs, 64 are now *not elementary* (0.1 to 1.6 s) and 9 are refused in
  at most 0.15 s. 60 new vectors. Each is checked by independent Python code: square classes,
  trace values, certificate primes, and orders of the root-independent class `∑ eₖ (P − ιP)` at
  two primes, cross-checked on the models at two roots.

  **Constant curves without runaways; the elementary side read off the residues** (session 32,
  a122). Every curve route of the chain was timed alone on 720 inputs `√f(eˣ)·P(eˣ)/S(eˣ)`
  (a116's grid and a new grid of 400 with reducible radicands, repeated poles `S²` and
  numerators of degree up to 4) and on the 564 constant-curve vectors of the benchmark. The
  runaways had three causes. Routes ran in an order that tried the expensive ones first.
  Proposers turned residue ratios into multiplicities of 64 to 291. And the quartics that a
  cheap route answers in 0.4 s reached it only after `uDecideCQ4` (13 s) and the whole tower
  chain. `PE.constPiece?` now tries the routes by cost: the twist, Mumford pairs, the trace at a
  rational pole, the sextic models, one pole at a time, then a101's route and a99's two fields.
  a101's route now uses candidate primes below 100, and its torsion oracle is capped at divisors
  of degree 48 (`uDecideCMC`, `torsCap_spec`, `supPtsMC_sound`); the runaways came from divisors
  of degree 181. It runs before `uDecideCQ4` for degree ≥ 4 (`PE.constEarly?`). The Mumford
  proposers skip multiplicities above 16 (a109) and 64 (a118). For a constant curve with a pole
  off `eˣ = 0`, nothing after these routes ever answered on the surveys, so the rest of the chain
  is skipped (`Uni.constTail`, an untrusted gate). On the 720 inputs, before: 658 *not
  elementary*, 1 *elementary*, 38 refused, 23 without an answer in 40 s, 132 over 3 s, 2148 s in
  all. Now: 675, 1, 44, **0**; 12 over 3 s, 2 over 5 s (at most 7.7 s), 347 s in all. No answer
  changed (17 timeouts became *not elementary*, 6 became refusals). On the elementary side,
  `uDecideRelTX` reads the multiplicities of `U = p + q√A` off the residues. Every pole orbit, and the points above
  `eˣ = 0`, carries a rational residue on the sheet `θ = Yₖ(t)` over `ℚ`. The order of the
  class comes from two primes by Cantor's algorithm, and `U` from linear algebra on the
  Mumford pair (up to 48 zeros). The check never inverts `U`: `(e − e′)UŪ = c(U′Ū − Ū′U)` and
  `UŪ = c₀∏Sₖ(t)^{eₖ}` hold in normal forms, with each `Sₖ` nonzero (`relCheckT_iff`). The
  remainder `e′` goes to the tool's deciders. With a twist by a constant (`uDecideRelTK`), a111's
  order-8 quintic `√(e⁵ˣ + 2e²ˣ − 1)/(e³ˣ + 2)` is decided *not elementary*: the logarithm has
  order 8 on the twist and the remainder is a nonzero holomorphic differential. 144 elementary
  test integrals were built from torsion points of orders 3 to 8: Tate normal forms, conjugate
  pairs and cubic orbits through the lines and conics of a torsion point, genus-2 curves
  `p² − c(v − r)⁵` with quartic orbits, and sextics without a rational root. Before, 122 of them
  were answered (16 took over 5 s), 20 were refused and 2 timed out. Now all 144 are answered in
  at most 0.8 s. 40 new vectors, each checked independently.
  **constant on each orbit**. Its value there, `Tr(g(α))/deg U`, is computed in the power basis
  of `ℚ[x]/(U)` (`MumTrace.lean`: `trace_aeval_pb`, `trC_eq`, `exists_trace_functional`). So the
  divisor of the functional is the twist by `γ` of a sum of Mumford pairs `(U, w)` over `ℚ` with
  multiplicities, and its points are never computed. A new oracle certifies such a divisor of
  infinite order (`MumTors.lean`, `MumSound.lean`: `mumCheck_sound`). At two primes where every
  `U` splits, the points embed in `ℚ_p` by Hensel's lemma. The reduced order `m` comes from
  Cantor's algorithm and is checked by a Mumford certificate `U ∣ V² − f`, `U ∣ A + B V`, the
  divisibilities given by their quotients. A multiple `t` incompatible with both orders is shown
  non-principal by a rank test. A principal multiple over `ℚ_p` would reduce to a principal one
  (`principal_reduce`).

  With this, a108's two last refusals `√(e⁵ˣ − eˣ + 2)/(e³ˣ + 2)` (residues spanning a space of
  dimension 3) and `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ − 2)` (on the cubic model) are *not elementary*, and so
  are 28 more quintics over `e³ˣ ± 2`, `e³ˣ + 3`, `e³ˣ + eˣ + 1`. All 30 are decided in 0.7 to 3.4 s in
  all four modes (`uDecideCMu_spec`), each checked independently in plain Python. On the
  elementary side, `U = p + q√A` is found vanishing on a sum of orbits with multiplicities,
  rational poles included: Hensel lifts and the Chinese remainder theorem give the Mumford pair
  over `ℚ`, and `relCheck` checks the result (`RelMumN.lean`, `uDecideRelMNX_spec`). 21
  integrands `d/dx [log(p + √A) − ½ log((eˣ − r) D)]` with `D` of splitting field of degree 24,
  refused before, are *elementary* in 0.2 to 1.4 s.
  **Speed, repeated work** (session 16): no new decider; the compiled code of three verified
  functions replaced by equal ones (`csimp` lemmas), a filter of the certificate search, and the
  time limits of `rtb`. (1) The normal forms of the unified expressions (`Uni.AX`, `Uni.LD`,
  behind the deciders of roots over towers with exponential or trigonometric atoms) repeated
  three computations: the radicals of the expression and the relations of its atoms were
  recomputed at every product of a normal form (`clE e`, `smE e f` are passed as functions, and
  the compiler gives a definition the arity of its type), each look-up of an atom recomputed the
  normal form of its radicand (`relA`), and `LD.clean` gathered like terms by a search of the
  list for every term. `clean_eq_cleanH` (a hash map from the monomials to their positions, the
  same list), `relA_eq_relAT` (a table of suspended relations, `macro_inline` where the
  relations are passed), `radsOf_eq_radsOfF`, `clE_eq_clEM`, `smE_eq_smEM`:
  `x cos x/(3(x + sin x)^{2/3}) + …` from 7.1 s to 0.3 s in `--ref`, five other vectors from 4 to
  6 s to 0.1 to 1.1 s. (2) The certificate search on a radical curve proposed every certificate
  of the new curve under the same change of variables, and `KumCert.run` checked the change
  (`quotCheckT`, six zero tests) every time: a change whose inner certificate is `fast`,
  `genus0` or `conic` is now proposed only when the inner certificates answer on their own curves
  (`KumCert.propose`; `innerOK_of_run`: no certificate that answers is filtered out, so the
  library's search `kumSearchAns` returns the same certificate): `root(2x⁶+1, 6)` from 10.5 s to
  6.7 s, `∛(x³+x+1)` from 7.6 s to 6.1 s, in every mode. (3) `rtb`: a certified "elementary" of
  the decision routes is taken after 4 s (8 s before; the full computation was waiting for an
  antiderivative it did not find: 24 vectors went from 8 s to 4 s), the certified antiderivative
  alone after 1 s (2 s), the decision routes start at 0.1 s (0.3 s); `RTB_MSE`, `RTB_MSH`,
  `RTB_MSG` change these times. Benchmark of the default mode, beside main under the same load: 886.5 s against 1147.6 s, 1903 of 1903. Left: the null spaces of `CPoly.nullBasis` (solved
  again for every new column), the torsion oracle over `ZMod p`, `NFK.modInvK` and
  `EllAlgo.modInv`, low in the import graph (`∛(x²+1) eˣ`, the two `∛(5e²ˣ+2eˣ+1)` vectors and
  `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`, 7 to 9 s).
  **Speed, the class deciders and the tower proposal** (session 20): no new decider; the same
  decisions, reached sooner, with no answer changed on the 2138 vectors. (1) The class deciders of
  the sines and the cosines (`classFind`, `multiRuleK`) asked `Tower.chZero` again and again for
  the same pairs of characters, each time on a code compiled from its tree: the tests are now read
  from tables of suspended values built for the characters of the terms (`memoF`, **`memoF_ok`**:
  `FindOK F → FindOK (memoF F)`; `tDecideXPCKM`, `tDecideXLCKM`, `tDecideXBCKM` and their `TOKN`
  theorems), `x cos(eˣ) cos x + x cos(eˣ + 1) cos x + x cos(eˣ + 2) cos x` from 7.4 s to 3.6 s.
  (2) `TL.trigLinK` keeps the unused old arguments as terms `0 · cos bⱼ`, two terms of
  coefficient zero each in the reading, which `xbMultiForK` decided and paired with every other:
  `xbMultiForKZ` drops the groups whose coefficient is syntactically zero before the class rule
  (**`xbMultiForKZ_spec`**: the dropped terms have the value `0`, `sum_filter_nzT`; the field is
  still that of the whole expression), and arguments with an integer relation go to
  `trigL`/`trigLK` before the class deciders on the expression as given (`TL.linMerges`, a gate):
  `2 sin(x + eˣ) sin(eˣ) + 2 cos(x + 2eˣ) + cos(x + 2eˣ + 1)` from 6.0 s to 1.2 s in every mode.
  (3) The tool's tower proposal (`towerProp`, the arcsines and arctangents with radicals) evaluated
  each of its 600 products, and the modular inverse of each denominator, again for every product
  and at every point, and was computed twice: the products are now folded from the values of
  their factors (`basisDM`, the same rows) and the proposal is shared (`twP`):
  `3 exp(asin 3x)/√(1 − 9x²)` from 1.9 s to 0.7 s in `--ref`. (4) `exp(x eˣ)((1 + x) eˣ cos x − sin x)`
  ran for minutes in `--ref` and `--nocert`: `subTX` gave `exDecide` a linear system over the
  product of nine denominators of `u = tan(x/2)`; `exDecideG` gives no proposal above a size bound
  (**`subTXG_spec`**, the statement of `subTX_spec`) and the input is *elementary* in 0.08 s in
  the four modes (`trxH`).
  **Pseudo-elliptic integrands** (session 21): on `yⁿ = B` (`n ≤ 6`, over `x` or over `t = eˣ`)
  a polynomial `p` with `B − pⁿ` vanishing only at the poles (and at `t = 0`) makes the conjugates
  `y − a p` (`aⁿ = 1`) units, and an integrand whose components `Rⱼ yʲ` (`j ≥ 1`) are constant
  multiples `m_{n−j}` of the components of their logarithmic derivatives,
  `p^{n−1−j}(p N′ − n N p′)/(n B N)` (`N = B − pⁿ`), has the antiderivative
  `∫ R₀ + ∑_{aⁿ=1} R(a)/(n a^{n−1}) log(y/p − a)`, `R(a) = ∑_k m_k a^{n−1−k}`. `PS.pseudoCand`
  (`UnifiedPseudoEll.lean`, untrusted) finds `p` by Hermite interpolation of the branches of
  `B^{1/n}` at the rational poles (the orders of `N` enumerated) and tests the ratios; the candidate
  is checked by `antiCheckR` (over `x`), by `gCheck` in `ℚ(x)(eˣ)(y)` (`rad1_elementary`), and in
  `--ref`/`--nocert` as the certificate `antiR` (**`uDecidePC_spec`**, **`uDecidePCE_spec`**:
  `g(eˣ)` read as `g(v)/v`; **`rawSoundN_antiCN`** for any candidate generator). The tool prints the
  checked sum over the roots and its real form (`log` and `√3 atan` for `n = 3, 6`, `atan` for
  `n = 4`). `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1))`, the slowest elementary vector
  (8.1 s, no antiderivative), is now answered with
  `½ log(y − (1+u)) − ¼ log(y² + y(1+u) + (1+u)²) + (√3/2) atan(√3(1+u)/(2y + 1 + u))`
  (`u = eˣ`, `y³ = 5u² + 2u + 1`) in 0.02 s, 0.03 s in `--ref` and `--nocert`; 20 new E vectors
  (cube, square, fourth and sixth roots over `x` and `eˣ`; 13 of them had no answer within 16 s)
  and 7 N controls.
  **Roots over `eˣ` on their curve, `eˣ` as the variable, Möbius normal forms** (session 22):
  one root of index at least 3 over the powers of `eˣ` with constant coefficients is read as
  `g(v)/v` on the curve `yⁿ = B(v)` over `ℚ` (`uDecideE0G`) before the tower routes, whose torsion
  oracle over `x, eˣ, θ` did not end on `∛(5e²ˣ + 2eˣ + 1)` in `--ref`; there a pseudo-elliptic
  part `∑ mⱼ Gⱼ yʲ` (a95's `y − p`) is split off (`KF.splitCand`, untrusted, its antiderivative
  checked as the certificate `antiR` on that part: **`rawSoundN_splitRN`**, for any proposal and
  any sound decision of the rest) and the rest, with no pole but `v = 0`, is decided by the
  certificates of the library's search on the curve (`kumSearchAns`: **`rawSoundN_searchRN`**);
  a radical of a Möbius transformation of `v` goes to `uDecideMob` first (**`uDecideKFME_spec`**,
  `UnifiedConstRoot.lean`). When `x` also occurs outside `eˣ`, the reading in `v = eˣ` has the node
  `log v = x`, its field is the whole field and only the derivation changes (`(1/v) d/dx`):
  **`uDecideXE_spec`** for any decider (`UnifiedExpVar.lean`); `∛(x² + 1) eˣ` is `∛(log² v + 1)`,
  a root over a logarithm, instead of a Risch equation on the curve `y³ = x² + 1`. A radical of
  `c ∏ (x − αᵢ)^{eᵢ}` is normalized to `root(r₀/r₁, n)·sn/sd` with the identity
  `N r₁ sdⁿ = D r₀ snⁿ` checked (**`uDecideRQ_spec`**, any decider), and when `r₀/r₁` is a Möbius
  transformation `uDecideMob` reads it with `w = root(r₀/r₁, n)` as the variable
  (**`uDecideRQM_spec`**, `UnifiedRadMobQ.lean`): `∛(x (x−1)²) = (x − 1) ∛(x/(x − 1))`.
  The twin `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1)) + ∛(5e²ˣ+2eˣ+1)` (N): 8.5 to 9.8 s →
  0.6 to 0.8 s in the four modes; `∛(x² + 1) eˣ` (N): 8.5 to 9.7 s → 0.06 s (`--ref`, `--nocert`),
  0.19 s (default, `--total`); `∛(5e²ˣ + 2eˣ + 1)` (N): more than 60 s → 0.6 s in `--ref`;
  `∛(x (x−1)²)/(x+1)`, `∛((x−1)(x+2)²)/x` (E, `--ref`/`--nocert`): 5 to 8.6 s → 0.05 to 0.09 s,
  with the checked antiderivative; 15 new vectors (8 N, 7 E; five of them had no answer within
  the limit in some mode with main's binary: `eˣ/∛(x²+1)`, `∛(e²ˣ+1)`, `∛(e⁴ˣ+2)`,
  `∛(5e²ˣ+2eˣ+1)`, `∛((x+1)²(x−2))/(x²+1)`). Benchmarks at 2216 vectors (session 22): default
  1025 s, `--total` 1086 s, `--ref` 600 s, `--nocert` 617 s (main's binary in the same runs, on
  the 2201 old vectors: 1026, 1089, 628, 641 s; the final binary: 1012, 1074, 598, 614 s).
  The non-elementary direction is now stated with the exact condition
  (`Mixed/KXNoRel`, **`kxe_norel`**): if for a class `k₀` with a non-zero residue no function has
  divisor `N Δ_{k₀} + μ δ₀` (`N > 0`, `μ ∈ ℤ`, `δ₀ = P₊ − P₋`), there is no Liouville form — a
  two-point independence statement. The bridge from these `ordAt`-divisors to Mathlib's points is
  proved for `y² = x³ + ax + b` over an algebraically closed field (Abel's theorem, the needed
  direction: `Mixed/AbelSum.abel_sum` — a function with affine divisor `∑ nᵢ (Pᵢ)` forces
  `∑ nᵢ Pᵢ = 0`; from `Algebraic/AbelLine` (orders of lines, branch and non-branch),
  `Mixed/AbelLine2` (the line's divisor `(P) + (Q) + (−(P+Q))` via Mathlib's `addPolynomial_slope`),
  `Algebraic/AbelPole` (no function with divisor `(R) − ∞`)), and for any cubic
  `y² = c₃x³ + c₂x² + c₁x + c₀` through Mathlib's model `Y² = X³ + c₂X² + c₁c₃X + c₀c₃²`
  (`Mixed/AbelGen.abel_sumG`). With it, **`Mixed/KXAbel.kxe_norel_group`**: on `θ² = c₃t³ + …`, if
  `2N ∑ m_q P_q + 2μ P₊ ≠ 0` in Mathlib's group for all `N > 0, μ` (points of the model
  `Y² = X³ + c₂X² + c₁c₃X + c₀c₃²`), then there is no Liouville form (`hnorel_of_group` reads the
  divisor `N Δ_{k₀} + μ δ₀` as a point sum on the base change). The group condition reduces to a
  height certificate: the exception's points lie over the coefficient field `C` (`hgrp_of_C`), and
  for `C ≃ k(X)` (the base `ℚ(x)`, or `Kₘ = Kₘ₋₁(tₘ₋₁)`) Mathlib's model embeds injectively into a
  polynomial short curve over `k(X)` (`Mixed/KXHeight`: `toShort`), so an `ell_indep` certificate
  gives the hypothesis (`hgrp_of_height`). The certificate is executable and proved
  (`Mixed/EllCompute`, `EllCompute2`: heights of reduced pairs via the executable gcd, the group law
  on executable fractions `addC_spec`, `certQ`, `indep_of_certQ`); **kernel-checked example**
  (`Mixed/EllCertExample.indep_example`): on `y² = x³ − x + t²` over `ℚ(t)`, `(0, t)` and `(1, t)`
  are independent (heights of `8P, 8Q, 8(P+Q)` all `42`, certificate at level `3`, `decide
  +kernel` in about 2 min). **The forward direction at the level of the decider's data**
  (`Mixed/KXForwardMW.kx_forward_mw`): in the exception (`√A(0) ∈ Fₘ`, a class and `P₊ − ∞` both
  non-torsion) with `deg A = 3`, the group condition for one reference choice of the square roots
  (in the algebraic closure of `Fₘ`) excludes every Liouville form — the proof's roots differ by one
  sign per class (`KXRootSign.prodRoots_sign`) and the condition is sign-invariant (`grp_signs`);
  points of the model are nonsingular (`AbelGen.ns_of_eq`). At the level of `kxDecide`'s statement
  (`Mixed/KXNotElemMW.kx_not_elementary_mw`): in the exception with `deg A = 3`, if in every
  realization of the tower the group condition holds for some choice of the square roots, the integral
  is **not elementary**; `kx_not_elementary_mwC` states the hypothesis over `Fₘ` itself (any roots in
  `Fₘ`, transferred to the closure by `hgrp_of_C`). The code-level certificate: level-0 codes as
  executable fractions (`Mixed/CodeFr`), `T.F 0 ≃ Cc(X)` on a linear base (`Mixed/KXField.phi0_sem`),
  extension of constants (`Mixed/EllBaseChange.indep_mapE_of_certQ`), and **one Boolean check**
  (`Mixed/KXCertBridge.kxChk`: denominators, `B(c_q) ≠ 0`, the short model `Ac, Bc` and its
  discriminant, `z²A(0) = r²`, and `certQ` on the executable points `∑ m_q P_q` and `P₊ = (0, r/z)`)
  that proves the hypothesis in every realization and for every choice of `√A(0)`
  (**`grp_of_chk`**; level `0`, linear base, all squared residues rational squares,
  `kxGens = []`). **End-to-end example** (`Mixed/KXMWExample.not_elementary_mw`):
  `∫ √(e³ˣ − eˣ + x²) / (x (eˣ − 1)) dx` is **not elementary** — `kxDecide` answers `none` there
  (`P = (1, x)` and `P₊ = (0, x)` both non-torsion), and the kernel-checked certificate decides the
  Mordell–Weil question (all checks `decide +kernel`, about 2 min, 15 GB). **Automatic search**
  (`Mixed/KXMWDecide.kxDecideMW0`, correct by **`kxDecideMW0_correct`**): `kxDecide` at level `0`,
  and when it does not answer, the bridge data is computed (`z` from `kxZ`, `r = Rat.sqrt κ`, `u` the
  product of the coefficient denominators, `Ac`, `Bc` from the normalized fractions, every class and
  level `≤ kmax`) and a passing `kxChk` answers `some false`. The certificate uses
  `D/gcd(m_q)` (the group condition for `D′` implies it for `g D′`), which keeps heights small:
  `√(e³ˣ − eˣ + 4x²)/(x (eˣ − 1))` (residue `2`) is decided in seconds. **Irrational square roots**
  (`Mixed/KXCertBridgeK`): the certificate over a field `k₀ ⊇ ℚ` containing roots `ρᵢ` of the class
  generators and `σ` of `κ` (`kxChkK`, points `(x_q, y_q · c_q∏ρᵢ)`, `P₊ = (x₀, (u³c₃/z) σ)`);
  the realization's roots are constants (`const_of_sq`: a square root of a non-zero rational has
  zero derivative), so an embedding `j : k₀ → Cc` (`hlift`; for `ℚ(√d)` = Mathlib's computable
  `QuadraticAlgebra ℚ d 0`: `Mixed/KXQuadLift.qa_lift` via `qaEmbed`) transports the certificate
  (**`grp_of_chkK`**). Decider: `Mixed/KXMWDecideQ.kxDecideMWQ0` (rational search, then `ℚ(√d)` for
  `kxGens = [d]` or `κ` not a square; correct by **`kxDecideMWQ0_correct`**). Example theorem
  (`Mixed/KXMWExample2.not_elementary_mw2`): **`∫ √(e³ˣ − eˣ + 2x²)/(x (eˣ − 1)) dx` is not
  elementary** (residue class `ℚ√2`, `κ = 2`). **Twist** (`Mixed/KXCertBridgeT`, cheaper and for any
  number of generators): `D` only involves the poles of one class `T`, whose ordinates are rational
  multiples of `r = ∏_T rᵢ` (`r² = s = ∏_T gᵢ`); when `κ = s c²`, scaling the model by `u = u₀ r`
  makes all coordinates rational, so the certificate `kxChkT` is over `ℚ` (**`grp_of_chkT`**;
  decider `Mixed/KXMWDecideT.kxDecideMWT0`, correct by **`kxDecideMWT0_correct`**). The `√2` example
  is proved this way (kernel check about 95 s, 16 GB; the direct certificate over `ℚ(√2)` needs
  about 34 GB). **Conjugation** (`Mixed/KXConj`, `Mixed/KXCertBridgeC`): when `D` and `P₊` are in
  different classes (`δ = s κ` not a square), over `ℚ(√δ)(x)` the conjugation fixes `D` (rational on
  the twist) and negates `P₊`, so `2N D + 2μ P₊ = 0` forces `4N D = 0` (**`FFHeight.conj_nontors`**);
  a one-point certificate `ĥ(D) > 0` over `ℚ` (`certQ1`, **`nontors_of_certQ1`**) suffices
  (**`grp_of_chkC`**). Decider `kxDecideMWC0` (rational, twist, conjugation, `ℚ(√d)`; correct by
  **`kxDecideMWC0_correct`**): at level `0` over a linear base every square-class configuration of
  the exception is now handled by a certificate over `ℚ` — same class by the twist, different
  classes by conjugation. Example (`Mixed/KXMWExample3.not_elementary_mw3`):
  **`∫ √(e³ˣ − (x²+1)eˣ + 2x²)/(x (eˣ − 1)) dx` is not elementary** (`P = (1, x)`, `P₊ = (0, √2 x)`;
  kernel check 19 s). **Constant curves** (`Mixed/QHeight`, `Mixed/KXCertBridgeCK`): heights over
  `k(x)` vanish on constant points, so the logarithmic height over `ℚ` on `y² = x³ + ax + b`
  (`a, b ∈ ℤ`) is formalized: the duplication bound **`QHeight.hP_double`**
  (`|h(2P) − 4h(P)| ≤ log C(a,b)`, via the resultant identities over `ℤ` and an evaluator for
  coefficient bounds), torsion points have canonical height `0` (`canon_torsion`, bounded orbit), and
  the executable certificate `certH` (`H(x(2ᵏP))³ > C`, integer comparison only) proves infinite
  order (**`nontors_of_certH`**); the embedding `E(ℚ) → E(ℚ(x))` (`ιQ`) carries it into the
  conjugation argument (`grp_of_chkC0`, now parametrized by the non-torsion input):
  **`grp_of_chkCK`**, decider `Mixed/KXMWDecideK.kxDecideMWK0` (correct by
  **`kxDecideMWK0_correct`**). Example (`Mixed/KXMWExample4.not_elementary_mw4`):
  **`∫ √(1 + eˣ + e³ˣ)/(eˣ − 1) dx` is not elementary** — the `none` case of `KXExamples`
  (`D′ = (3, 9)` on `y² = x³ + 9x + 27`; kernel check 12 s). **Same class, constant curves**
  (`Mixed/QPar`): the parallelogram bound over `ℚ` (**`QHeight.hP_par`**: Gauss's lemma over `ℤ`
  `dvd_of_primZ`, `max(|q₃q₄|,|q₃p₄+p₃q₄|,|p₃p₄|) ≥ H₃H₄/2`, the quadratic of `x(P±Q)`, the lower
  bound from the upper one and duplication), the canonical pairing over `ℚ`, and the two-point
  certificate `certG` (bit lengths of `H(x(2ᵏP))`, `H(x(2ᵏQ))`, `H(x(2ᵏ(P+Q)))`; the Gram inequality
  is homogeneous, so it is checked over `ℚ` in units of `log 2`) proving independence
  (**`indepQ_of_certG`**). The twisted bridge is parametrized by the independence input
  (`grp_of_chkT0`); **`grp_of_chkTK`**; `kxDecideMWK0` now also searches this branch. Example
  (`Mixed/KXMWExample5.not_elementary_mw5`): **`∫ √(e³ˣ − eˣ + 4)/(eˣ − 1) dx` is not elementary**
  (`(1, 2)`, `(0, 2)` independent on `y² = x³ − x + 4`; kernel check 30 s). At level `0` over a
  linear base the exception is now certified whenever the points are independent. **Dependent
  classes** (`Mixed/KXDep`, `Mixed/KXDepCodes`, `Mixed/KXForwardDep`, `Mixed/KXDepMain`): when a
  non-torsion class satisfies a relation `N Δ_k ± M δ₀ ∼ 0` (only possible when `s_T κ = r²`, and
  then `P₊ = (0, ±r/z)` on the twist `ỹ² = s_T A` over `Kₘ`), a witness `W` of `N Γ_k + M P_±`
  gives the generator `W² ∏(t − c_q)^{−N m_q} t^{−M}` of divisor `N Δ_k ± M δ₀` (`ordAt_zD`); since
  no multiple of `δ₀` is principal, the divisor of every logarithm lies in the span of the
  generators, so a Liouville form forces the parametric equation with one column per class
  (**`kxe_dep`**; the class witnesses read on `y² = A` by `class_witness` on the augmented point
  set, `gammaQ_aug`, **`kx_class_witsD`**, **`kx_forward_dep`**). `kxDecideD` runs `kxDecide`, then
  searches `1 ≤ N, M ≤ nmax` and both signs for a witness (`kxDepSearch`, the point checked on the
  twist) and solves the parametric equation; backward by `kx_backward` (any witness gives an
  elementary column). Correct by **`kxDecideD_correct`** (any level `m`, any base curve). Examples
  (`Mixed/KXDepExamples`, `#guard`): `∫ √(e³ˣ − eˣ + 1)/(eˣ − 1)` is **not elementary**, and
  `∫ (e²ˣ + 3eˣ − 1) √(e³ˣ − eˣ + 1) / (2 (eˣ − 1)(e³ˣ − eˣ + 1))` is **elementary** — both `none`
  for `kxDecide` and outside the independence certificates. **The search is complete** (linear base;
  `Mixed/KXDepConj`, `Mixed/KXDepFind`, `Mixed/KXDepDecides`): a relation with `δ₀` forces `P₊` to be
  defined over the code field on the twist — otherwise `F(√δ)` has two embeddings `√δ ↦ ±μσ`, the
  relation descends (`principalMulN_descend`) and its conjugate gives the relation at `(0, −σ)`,
  whose quotient is a principal multiple of `δ₀` (**`rel_point_defined`**); with
  `ordAt_unzD` (the converse of `ordAt_zD`) and `kxe_norel`, a Liouville form makes every
  non-torsion class pass the search (**`kx_rel_found`**). Hence **`kxDecideDL_decided`**: for
  accepted data over a linear base, at suitable residues and every large bound there is `N₀` with,
  for every `nmax ≥ N₀`, either a correct answer of `kxDecideDL` or **the integral is not
  elementary**. The remaining `none` answers are exactly non-elementary integrals with a class
  independent of `P₊ − ∞`; turning those into answers needs the existence of the independence
  certificates. **Over `ℚ` they exist** (`Mixed/QHeightExists`, `Mixed/MWPairPos`,
  `Mixed/QIndepExists`): Northcott over `ℚ` (`finite_Hq_le`, `finite_hP_le`), so a point of infinite
  order passes `certH` at some level (**`certH_exists`**); the canonical height is `≥ 0`, vanishes only
  on torsion (`torsion_of_canonQ_zero`), and the Gram determinant of independent points is positive
  (**`MWPair.gram_pos_of_finite`**: a semidefinite binary form would have lattice vectors of
  arbitrarily small positive value by Dirichlet's approximation theorem, infinitely many of them of
  bounded height; **`gramQ_pos`**), so independent points pass `certG` at some level
  (**`certG_exists`**). Towards a decision theorem for constant curves: the constant-curve search
  now also tries the common denominator of the model (`mwScales`), so an integral model is always
  among the candidates; a realization with the square roots exists without an antiderivative
  (`Mixed/KQRoots.kq_roots`); the converses of the bridge checks (`Mixed/KXCertBridgeTRev`:
  **`indep_of_grpT0`**, **`indep_of_grpC0`** — independence on the curve makes the certificate points
  independent/non-torsion); the constructive direction of Abel's theorem
  (`Mixed/KXAbelRev.pm_of_group`: a group relation `2N D + 2μ P₊ = 0` gives `PrincipalMulN` over
  `Fₘ`, via `exists_hG` on the base change and `principalMulN_descend`); and the relation search from
  `PrincipalMulN` (`kx_rel_found_of_pm`, `rel_point_defined_pm`, `principalMulN_restrict`). The
  structural parts pass on valid data (`Mixed/KXConstComplete`: **`kxChkC0_true`**,
  **`kxChkT0_true`** — well-formed codes, constant coefficients, nonzero discriminant; constant
  elliptic curves have no non-constant points, `Mixed/EllConstPts.weierstrass_const`), so the checks
  pass at some height level (`Mixed/KXConstCK`: **`kxChkCK_exists`**, **`kxChkTK_exists`**) and the
  searches succeed at the integral scaling (`Mixed/KXConstSearch`: **`kxMWSearchCK_of`**,
  **`kxMWSearchTK_of`**). **Assembly** (`Mixed/KXDepOrIndep`, `Mixed/KXConstAssembly`): in a
  realization with the constant square roots (`lift_sqrts`, no antiderivative needed), a class
  certified non-torsion is either dependent on `P₊` — then the relation search finds the relation
  (**`kx_dep_or_indep`**, via `pm_of_groupC`) — or independent, with `P₊` and the class point of
  infinite order (the oracles' certificates, `isPrincipalS_class_of_pm`, `isPrincipalS_P0_of_pm`).
  Decider `kxDecideDK0` (`kxDecideDL`, then the constant-curve searches; correct by
  **`kxDecideDK0_correct`**) and **`kxDecideDK0_decides`**: for a cubic with rational coefficients
  over a linear base (well-formed codes), at suitable residues, for every large bound, relation bound
  and height level, `kxDecideDK0` **answers** (correctly) — the Mordell–Weil exception is decided for
  constant curves. For non-constant curves over `K(X)` the analogous positivity is now proved
  (`ExH.hint_htor`, `Mixed/ExH*.lean`, see below).
  **Levels `m + 1`** (`Mixed/MTField`, `Mixed/KXCertBridgeS`, `Mixed/KXMWDecideS`): for any base
  curve, `F(m+1) = Fₘ(tₘ) ≃ Fₘ(X)` (`phiS`), codes of level `m + 1` translate to executable
  fractions over the computable field `Kₘ` (`trFr`, **`phiS_val`**), and the twisted bridge
  transfers (**`grp_of_chkT0S`**, **`grp_of_chkTS`**, certificate over `Kₘ`); decider
  `kxDecideMWS` (correct by **`kxDecideMWS_correct`**). Example (`Mixed/KXMWExamplesL1`, `#guard`):
  `∫ √(e^{3eˣ} − e^{eˣ} + e^{2x})/(e^{eˣ} − 1) dx` (tower `x, eˣ, e^{eˣ}`) — `kxDecide` answers
  `none`, `kxDecideMWS` answers **not elementary** (evaluation about 2 min). **Conjugation at levels
  `m + 1`** (`Mixed/KFSquare`, `Mixed/KXCertBridgeCS`): for a linear base a rational non-square stays
  a non-square in every `Kₘ` (**`not_isSquare_KF`**: square roots of constants in `K(X)` lie in `K`,
  and `K₀ ↪ ℚ(x)`), so `Kₘ(√δ)` is a field (Mathlib's `QuadraticAlgebra`), and the conjugation
  argument transfers (**`grp_of_chkC0S`**, **`grp_of_chkCS`**; `cert_ptψG`/`cert_sumψG` over any base
  field); `kxDecideMWS` searches this branch too. Example (`#guard`):
  `∫ √(e^{3eˣ} − (e^{2x}+1)e^{eˣ} + 2e^{2x})/(e^{eˣ} − 1) dx` is not elementary (4 min evaluation).
  **Rational-coefficient curves at levels `m + 1`** (`Mixed/EllConstK`, `Mixed/KXCertBridgeCKS`,
  `Mixed/KXMWDecideSK`): `E(ℚ) ↪ E(K(X))` for any `K` of characteristic `0` (`ιQK`,
  `nontors_constK`, `indep_constK`); the coordinates of `D′`, `P₊′` are verified rational in `Kₘ`
  (`ratOfK`, `ptRat`) and certified by heights over `ℚ` (`kxChkCKS`, `kxChkTKS`, soundness
  **`grp_of_chkCKS`**, **`grp_of_chkTKS`**); decider `kxDecideMWSK` (correct by
  **`kxDecideMWSK_correct`**). Examples (`Mixed/KXMWExamplesL1K`, `#guard`, ~4 min):
  `∫ eˣ √(e^{3eˣ} + e^{eˣ} + 1)/(e^{eˣ} − 1) dx` and `∫ eˣ √(e^{3eˣ} − e^{eˣ} + 4)/(e^{eˣ} − 1) dx`
  — `kxDecide` and `kxDecideMWS` answer `none`, `kxDecideMWSK` answers **not elementary**.
  **Kernel-checked at level `1`** (`Mixed/KXMWExampleL1KK`, ~30 s): all side checks, the tower
  certificate `certC 2` and the height certificate (`kxChkCKS`, `D′ = (3, 9)` on
  `y² = x³ + 9x + 27`) by `decide +kernel`, giving the theorem **`not_elementary_L1K`**:
  `∫ eˣ √(1 + e^{eˣ} + e^{3eˣ}) / (e^{eˣ} − 1) dx` is not elementary (standard axioms only).
  **Completeness at levels `m + 1`** (`Mixed/KXCertBridgeSRev`, `Mixed/KFConstPts`,
  `Mixed/KFRatGuess`, `Mixed/KFConstTail`, `Mixed/CodeWFS`, `Mixed/KXConstCompleteS`,
  `Mixed/KXConstSearchS`, `Mixed/KXConstAssemblyS`): the converse bridges (`indep_of_grpT0S`,
  `indep_of_grpC0S`); points of `y² = x³ + ax + b` (`a, b ∈ ℚ`) over every `Kₘ(X)` have rational
  coordinates (`KF_point_rat`, `rat_point_KF`: constant points over `Kₘ₊₁ = Kₘ(t)`, down to
  `K₀ ↪ ℚ(x)`, with rational squares descending); `ratGuess` is exact on rational constants;
  well-formedness of level-`m + 1` codes (`pres_monomial`, `okS_kxD`, `okS_normC`); the structural
  checks pass (`kxChkC0S_true`, `kxChkT0S_true`), the checks pass at some height level
  (`kxChkCKS_exists`, `kxChkTKS_exists`), the searches succeed (`kxMWSearchCKS_of`,
  `kxMWSearchTKS_of`; the searches now use rational scalings, since `mwUS` can be irrational in
  `Kₘ`). Decider `kxDecideDKS` (`kxDecideDL` at level `m + 1`, then these searches; correct by
  **`kxDecideDKS_correct`**) and **`kxDecideDKS_decides`**: for a cubic with rational coefficients
  over a linear base (well-formed codes), at every level `m + 1`, `kxDecideDKS` answers for all large
  bounds — the Mordell–Weil exception is decided for rational-coefficient curves at every level.
  **Antiderivatives** (`Mixed/KXDepWit`): the dependent case is constructive — `kxSolveDepCW`,
  `kxDecideDLW`, `kxDecideDK0W`, `kxDecideDKSW` return the antiderivative data (the same
  square-root columns as `kxDecideCW`), agree with the deciders (`…_isSome`) and are valid
  (`kxDecideDLW_valid`, `kxDecideDK0W_valid`, `kxDecideDKSW_valid`). **Non-linear bases**
  (`Mixed/KFSquareOdd`): a rational non-square stays a non-square in every `Kₘ` when the base curve
  has odd degree in `y` (`not_isSquare_odd`, `not_isSquare_KF_odd`: `K(√δ)` would be a degree-`2`
  subextension of an odd-degree extension) and when it is `y² + c₁y + c₀` with discriminant
  `c₁² − 4c₀` squarefree and non-constant (`Mixed/KFSquareQuad`, `not_isSquare_KF_quad`: a root
  `a + by` of `X² − q` forces `q = a²` or `4q = b²D`, and `sqfree_not_sq`); the level-`m + 1`
  conjugation searches accept every base with `sqOK` (linear, odd degree, `quadOK`, or a smooth
  integral point found by `ptSearch`: `Mixed/KFSquarePoint`, **`not_isSquare_KF_point`** — around a
  smooth rational point `(x₀, y₀)` of a base monic in `y`, Hensel's lemma in the `X`-adically complete
  `ℚ⟦t⟧` embeds `K₀` into `ℚ((t))`, where a square root of a rational has a rational leading
  coefficient, `laurent_sq`). Not yet:
  curves constant in `tₘ` with non-rational coefficients in `Kₘ` (non-constant curves are
  settled by `ExH.hint_htor`, below), conjugation at levels `m + 1` over even-degree bases without a smooth rational point found by the
  search (e.g. pointless curves), completeness of the constant-curve searches over non-linear
  bases, kernel-checked theorems at levels `m + 1` with function-field height certificates (the
  constant-curve one is kernel-checked, `not_elementary_L1K`).
* **Manin map (started 2026-11-11).** For non-constant curves the route is Manin's theorem of
  the kernel. `Mixed/ManinGM` gives the Gauss–Manin vector `b(R) = ((u' + h(u))/v, (u u' + g(u))/v)`
  of `y² = x³ + A x + B` over any differential field. The coefficients `β = (9A'B − 6AB')/(2Δ)`,
  `α = −δ`, `γ` and the quadratics `h, g` reduce `∂ω, ∂η` modulo exact forms. Six polynomial
  certificates (`gm1/2` chord, `tm1/2` chord through a `2`-torsion point, `dm1/2` tangent) show
  that `b` is additive up to the coboundary `(−βc, c' − δc)`, with `c = −2λ` and `λ` the slope.
  `Mixed/ManinMap` defines the **Manin map** `mu R = D b₁ − κ b₁ + β b₂` with `κ = (Dβ + βδ)/β`
  on Mathlib's `W.Point`, for any `Derivation ℤ K K`, `char K = 0`, `4A³ + 27B² ≠ 0`. It proves
  **`mu_add`** (all cases of the group law; the `2`-torsion cases are reduced to `tm`), `muHom`,
  `mu_torsion`, and **`indep_of_wronskian`**: if `mu P · D(mu Q) − mu Q · D(mu P) ≠ 0`, then no
  relation `m P = n Q + T` holds with `T` torsion and `(m, n) ≠ 0`. This independence
  certificate is sound for non-constant curves. `Mixed/ManinCompute` makes it executable over
  `K(X)` with `D = d/dX` (`dX`). It provides the quotient rule on codes (`dFr`, `val_dFr`), the
  executable Manin map `muC` with **`val_muC`** (`val (muC …) = mu dX A B (u, v)`, side conditions
  checked by `muOK`), and the Boolean certificate `manCert` with **`indep_of_manCert`**.
  `Mixed/ManinExample` treats `y² = x³ − x + X²` with `P = (0, X)`, `Q = (1, X)`. It computes
  `mu P = −8/(X(27X⁴ − 4))` and `mu Q = 4(1 − 3X²)/(X(27X⁴ − 4))`, and proves **`indep_e`**:
  independence modulo torsion, kernel-checked in about 10 s, against about 2 min for the height
  certificate of `EllCertExample`. `Mixed/KXManin`, **`hgrp_of_manCert`**, wires the certificate
  into the `kx` exception: certificate points over `k₀(X)`, mapped along `j : k₀ → k` onto the
  `toShort`-images of `D, Z`, give the group condition `2N D + 2μ Z ≠ 0` of `kxe_norel_group`
  (no Liouville form). The decider uses it. `Mixed/KXCertBridgeM` defines `kxChkM` (= `kxChk`
  with `manCertP` in place of `certQ`) and `grp_of_chkM`. `Mixed/KXMWDecideM` defines
  **`kxDecideMW0M`**, which tries the Manin certificate first and then the height search, and
  proves it correct (`kxDecideMW0M_correct`). In `Mixed/KXMWExampleM`, the Manin branch alone
  decides `∫ √(e³ˣ − eˣ + x²)/(x(eˣ − 1)) dx` (`#guard`, `kmax = 0`). **`not_elementary_mwM`**
  proves it not elementary, kernel-checked in about 20 s. Completeness of the Manin
  certificate itself is **Manin's kernel theorem** (`mu R = 0` with `j` non-constant ⇒ `R`
  torsion), not proved here; it is no longer needed, since the height certificate is complete
  (`ExH.certQ_exists_nc`, below). **Levels `m + 1`**: `Mixed/KXMWDecideSM` defines `kxChkTSM` and `grp_of_chkTSM`,
  using `grp_of_chkT0S` with `indep_of_manCertP` over `Kₘ(t)`. It also gives `kxDecideMWSM`
  (Manin first, then `kxDecideMWS`) with `kxDecideMWSM_correct` and `not_elementary_of_MWOKSM`.
  `Mixed/KXMWExampleL1M` proves `∫ √(e^{3eˣ} − e^{eˣ} + e^{2x}) / (e^{eˣ} − 1) dx` not elementary
  (**`not_elementary_L1M`**): a non-constant curve at level `1`, with the whole Manin search
  kernel-checked in about 3 min. The function-field height certificates at this level were too
  slow even to evaluate.
  **Constant-ratio certificate and conditional completeness.** `indep_of_ratio`,
  `manCertR`/`indep_of_manCertR` and `manCertRP` cover `mu Q = c · mu P` with `c` a non-rational
  constant. `kxChkTSM` accepts either certificate; rationality is tested by `ratOfK`.
  `Mixed/ManinComplete` states **Manin's kernel theorem** as a hypothesis `MKT K` (not an axiom).
  It proves `const_of_dX` (the constants of `(K(X), d/dX)` are `K`) and `extract_const`, and
  then **`cert_complete`**: under `MKT K`, any two points independent modulo torsion are accepted
  by `manCert` or `manCertR`. Relation search plus Manin certificates therefore decide the
  Mordell–Weil exception for non-constant curves up to `MKT`,
  **when `j` is non-constant** (`β ≠ 0`) — a conditional statement superseded by the unconditional
  height completeness `ExH.certQ_exists_nc` (below); the Manin certificates remain as a fast path. **Isotrivial non-constant curves** (constant `j`, non-constant coefficients, e.g. `y² = x³ + t`) were the open case at that date and are closed for square roots of cubics, for every `j` (quadratic twists `hgap_exists`, `j = 0` `hgap_exists_0`, `j = 1728` `hgap_exists_1728`, then `ExH.certQ_exists_nc` on every curve that is not constant up to scaling and the descent `stepI_complete` on those that are; `kxDecideNC_decides`, every exponential level over a linear base, no hypothesis on `j`). What is left of isotrivial type is elsewhere: the Jacobian `Y² = X³ + B` (`j = 0`) of a cube root of a quadratic, decided only for rational data (`ky3OK`), and genus ≥ 2. There `β = 0`, so `mu ≡ 0` and the Manin
  certificate never applies. The constant-curve branch needs rational coefficients and does not
  apply either. **Quadratic twists solved (2026-11-11):** `Mixed/RatComp` proves **`ht_comp`** /
  `ht_comp'`, multiplicativity of degree under composition, `ht (p(s)/q(s)) = max (deg p)
  (deg q) · ht s` for constant-coefficient coprime `p, q`. The proof uses homogenized Bézout
  identities and coprimality of reflections. `Mixed/EllIso` covers `A = a D²`, `B = b D³`. On
  `s = x/D` duplication is the degree-`4` map `dupP/dupQ`. Hence
  **`canonH_eq_gTw`**: the canonical height is the natural number `ht (x/D)`, and
  **`two_tors_of_canonH`**: positivity when `D³` is not a constant times a square.
  `Mixed/EllIsoGram` proves the quadratic-form expansion (`canonH_quad`), `disc_pos`
  (`4ac − b² ≥ 1` for independent points) and **`hgap_exists`**: the level-`k` certificate of
  `ell_indep` exists. The height search is therefore complete on quadratic twists without
  Lang–Néron or `MKT`. **All twists:** `Mixed/EllIsoGen` (`hgap_exists_gen`) shows that
  integrality of `k · canonH` plus positivity give a complete certificate.
  `Mixed/EllIso0` treats `y² = x³ + B` with `s = x³/B` and duplication
  `s (s − 8)³/(64 (s + 1)³)`: `canonH = ht (x³/B)/3`, height `0` only on `2`- and `3`-torsion
  when `B` is not a constant times a cube, and `hgap_exists_0`. `Mixed/EllIso1728` treats
  `y² = x³ + A x` with `s = x²/A` and duplication `(s − 1)⁴/(16 s (s + 1)²)`:
  `canonH = ht (x²/A)/2`, positivity when `A` is not a constant times a square, and
  `hgap_exists_1728`. The excluded cases are quadratic twists (`EllIso`). So on every isotrivial
  non-constant curve the height certificate is complete, unconditionally. `Mixed/EllIsoCert`
  proves **`certQ_of_hgap`**: the executable check `certQ` is exactly the real inequality, so
  `certQ` passes at some level for independent represented points (`certQ_exists_quad`,
  `certQ_exists_0`, `certQ_exists_1728`). The reduction for constant `j` is done:
  `Mixed/EllIsoNormal`, **`iso_normal_form`**: `A³ = r B²` with `A, B ≠ 0` gives `A = r D²`,
  `B = r D³` with polynomial `D`, using integral closedness of `K[X]`.

  **The decider-level theorem without shape conditions (2026-11-11).**
  `Mixed/KXNonConstDecide4`, **`kxDecideNCS3_decides`**: the non-constant decider at levels
  `m + 1` answers for all large bounds, and correctly, given
  any sound and complete recursive checks over `Kₘ` (unconditionally since 2026-11-25). This removes the per-class hypothesis
  (non-trivial twist or non-constant `j`) of `kxDecideNCS2_decides`.
  **`kxDecideNCS3_decides_lin`** is the instance with the tower check `recKF` over a linear base.
  It has no hypotheses beyond the decider's data. The pieces:

  - **Classification.** `Mixed/EllIsoClassify` proves `const_j_classify`: constant `j` gives a
    non-trivial twist or a curve constant up to scaling (`A = u⁴a`, `B = u⁶b`). For the second
    case, `Mixed/ConstScaleDescent` proves that every point descends (`ΦCS`, bijective), so the
    Mordell–Weil question drops one level.
  - **Executable tests.** `Mixed/JTest` (`jConstB`: a failing test gives `β ≠ 0`),
    `Mixed/PolyRoot` (`rootP`, n-th roots in `K[X]`, sound and complete) and `Mixed/ClassifyCS`
    (`csData`: the scaling `u`, sound and complete, `csData_complete`).
  - **One step.** `Mixed/IndepDesc` and `IndepStep`/`IndepStep2` define `stepI`/`stepI1`: Manin
    certificates, then `certQ` heights, then descent and a recursive call.
    **`stepI_complete`** proves completeness **unconditionally**: a curve constant up to scaling
    descends (`csData_complete`), and on every other curve the height certificate exists
    (`ExH.certQ_exists_nc`).
  - **Exact canonical heights (2026-11-25, `Mixed/ExH*.lean`, standard axioms).** For
    `y² = x³ + A x + B` over `K(X)` (`K` any field of characteristic `0`), not constant up to
    scaling, **`ExH.hint_htor`**: some `k > 0` makes `k · ĥ` natural-valued and `ĥ(P) = 0` only
    for torsion `P` — the positivity usually obtained from the Lang–Néron theorem, proved here
    elementarily. *Local part*: for a valuation `v` of residue characteristic `0` and an
    integral model, a point is singular at `v` if `x` is integral and `f(x), f′(x) ∈ 𝔭`; without
    `y`-coordinates or residue fields, `x(P ± Q)` are the roots of `T² − sT + p` with
    `s·(x₁−x₂)² = 2(x₁x₂+A)(x₁+x₂)+4B`, `p·(x₁−x₂)² = (x₁x₂−A)²−4B(x₁+x₂)` (`ExH.xpm`); hence the
    non-singular points form a subgroup `E0` (`ExH.sing_pm`), and for a *minimal* model every
    point has a multiple `m ≤ 2v(Δ)+14` in `E0` (**`ExH.local_index`**: pigeonhole on multiples,
    `exists_nsmul_mem`, with a case distinction by reduction type — II, II* have no singular
    points by parity of `v(y²)`; III, IV, IV*, III* have one class; I₀*/Iₙ* by Lagrange
    interpolation and the centre `e = −3B/(2A)`; multiplicative by the classes `v(x − e)`).
    *Global part*: the places of `K(X)` are the irreducible polynomials and `∞`
    (`ExH.Vp`, `ExH.Vinf`; no algebraic closure), a uniform exponent `N` puts `N • P` into
    `E0` at all places (`exists_exponent`), and there the weighted height
    `max (deg num x) (deg den x + 2n)` quadruples **exactly** under doubling (`sH_double`:
    `x(2P) = Φ/(4eF)` is in lowest terms and the leading forms do not both drop), so
    `ĥ = ` weighted height `≥ 2n > 0` (`canonH_eq_sP`); non-minimal models reduce by scaling
    (`min_model`, `canonH_scale`). **`ExH.certQ_exists_nc`**, **`certQ1_exists_nc`**: the
    executable height certificates exist.
  - **Lift and recursion.** `Mixed/IndepLift` lifts a curve over `K ↪ K'(X)` to a polynomial model
    (`lvlI`). `Mixed/IndepQ` handles the bottom over `ℚ` (`recQ`: integral scaling plus
    `certG`/`certH`, complete by Northcott). `Mixed/IndepTower` builds **`recKF`**/`recKF1`: lift
    `Kₖ₊₁ → Kₖ(X)` by `RFC.canon`, and `K₀ → ℚ(x)` by `psiLin`. Soundness and completeness are unconditional.

  **Level 0** (`ks 0` exponential, curve over `ℚ(x)`), in `Mixed/KX0NonConstSide{,2,3}`,
  `KX0NonConstRec` and `KX0NonConstDecide`. The short model is over `ℚ[X]`, so the recursion
  bottoms out at once in `recQ`. **`kxDecideNC0_decides`** covers any cubic: constant
  coefficients or not, any `j`, any number of class generators. It has no extra hypothesis.

  **One entry point and one search bound (2026-11-15).** `Mixed/KXAllLevels` defines
  **`kxDecideNC`** at every exponential level over a linear base: level `0` uses `kxDecideNC0`,
  and level `m + 1` uses `kxDecideNCS3` with `recKF`/`recKF1`. **`kxDecideNC_correct`** proves
  correctness of every answer; **`kxDecideNC_decides`** combines the completeness
  theorems, with no Manin kernel hypothesis.
  `Mixed/KXSearch` turns the three nested search bounds into a single bound: **`kxSearch`**
  enumerates triples `(Bd, nmax, kmax)` using natural-number pairing and keeps the first answer.
  Simply setting the three bounds equal is not justified by the nested completeness theorem.
  **`kxSearch_correct`** proves correctness at every bound; **`kxSearch_mono`** proves that an
  answer persists unchanged; **`kxSearch_decides`** proves eventual success under the same
  hypotheses and for suitable residue-specialization data `rs` (still existential, not computed
  by this wrapper). `Computable/PrefixSearch` supplies the generic finite-prefix search proofs.
  `Mixed/KXSearchExamples` checks both answers for dependent classes at level `0`, the Manin
  branch at level `1`, and a search whose only successful triple is off the diagonal.

  **Automatic residue data and expression dispatch (2026-11-16).** `Mixed/KXResidues` proves
  **`kxDecideNC_congr_prefix`**: a level-`m` attempt reads only entries `0, …, m` of `rs`.
  `Computable/NatSeq` enumerates every finite prefix (`natSeq_complete`), so **`kxAuto`**
  (`Mixed/KXAuto`) searches both the residue choices and the three numeric bounds. Its caller
  supplies only the input and one search bound. **`kxAuto_correct`** proves every returned
  answer correct, **`kxAuto_mono`** preserves it at larger bounds, and **`kxAuto_decides`**
  proves eventual success under the same cubic input conditions, now
  **without any supplied or existential residue data**. This is an exhaustive search, not a
  practical bound on runtime. `Mixed/KXAutoExamples` checks a positive encoded stage and an
  automatic negative answer.
  The pole-expression parser has a verified exponential-solver interface (`frontSqrtPEWith`,
  `SqrtPoleExpSound`); the original `frontSqrtPE` and its witness interfaces retain their
  behavior. `Mixed/FrontSqrtPoleNC` adds **`frontSqrtPNCE`**, dispatching exponential levels to
  `kxDecideNC`, and **`frontSqrtPAuto`**, building the expression tower and searching residue
  choices and bounds automatically. **`frontSqrtPAuto_sound`** proves every answer correct. `Mixed/FrontSqrtPoleNCExamples` checks both answers for dependent classes on
  `θ² = e³ˣ − eˣ + 1`, and an automatic negative answer for
  `∫ √(e^(3eˣ) − e^(eˣ) + e^(2x))/(e^(eˣ) − 1) dx`.

  **Completeness from checked expressions (2026-11-16).** `Mixed/FrontSqrtPoleNCComplete`
  proves finite residue dependence for both parser branches and that the automatic search
  reaches any successful attempt using `primesBelow bound`. With a realization, it eventually
  returns the same Boolean answer (`frontSqrtPAuto_decides_of_attempt`), including `false`.
  `Mixed/KXInputCheck` makes the cubic solver's additional input conditions executable.
  **`frontSqrtPCubicCheck`** (`Mixed/FrontSqrtPoleAccepted`) runs the parser with this checking
  backend and requires an exponential top level. **`frontSqrtPAuto_decides`** proves that every
  expression passing the check eventually receives a persistent, correct answer,
  unconditionally. No successful attempt, residue function, or auxiliary
  search bound is assumed. A passing check establishes eligibility for this completeness
  theorem, not elementary integrability; a failing check does not imply non-elementarity.
  The examples cover accepted positive and negative inputs at two levels and reject degree
  five, missing pole data, and a logarithmic top level.

  Thus, for cubic radicals over a linear base, at every exponential level and under the stated
  input conditions, the Mordell–Weil exception is **decided unconditionally** (standard axioms):
  Manin's kernel theorem is not needed, the canonical height being integral and positive off
  torsion (`ExH.hint_htor`). These completeness theorems do not cover
  non-linear base curves or general higher-genus radicals. `kyDecide` still answers `none` when
  a component is not torsion and neither killing argument over `t = 0` applies. In that case,
  whether a ℤ-combination of the divisors
  is torsion is not decided (it needs relations in the Mordell–Weil group of a curve over a
  function field). The same question limits the non-Kummer decisions with several places at
  infinity or above `0`: they need S-units whose divisors span the places' degree-`0` lattice
  over `ℚ`, and when the classes are not all torsion no such units exist. At a **logarithmic** level
  this is not a Mordell–Weil question: at a place `P` above `t = ∞` (`τ = t^{−1/e}`) the
  `τᵉ`-coefficient of `f = Y′ + ∑ cᵢ uᵢ′/uᵢ` satisfies `f_e + ρ_P t′ ∈ K_P′` with
  `ρ_P = ∑ cᵢ ord_P(uᵢ)/e`, and `ρ_P` is unique (`t` is transcendental over `K_P`), so the residue
  divisor is computable and only single-divisor torsion tests over `Fₘ` are needed. Proved
  (`Mixed/NKResInf`): the residue formula `coeff_liouville_top` (via the truncated logarithm
  `coeff_logDeriv_top` and uniqueness `residue_unique`), and `nk_liouville_noRes`: if all residues
  at infinity vanish, `f = v′ + ℓ` with `ℓ ∈ C` — no logarithm, no unit needed. The proven
  code-level residue test for split places at infinity (`Mixed/NKResSplit`, `Mixed/NKResCodes`):
  invert `Q(T, Z) = T^{ns} P(1/T, Z/T^s)`, Hensel roots at `T = 0` (`split_inf_inv`, truncations
  unique by `hensel_trunc`), residue coefficient `∑ f_{ji} [T^{1+i+sj}] Θʲ`, and a derivative test
  through the Risch differential equation solver; `splitResCk` certifies that all residues vanish
  (`zero_res_codes`). Decider (`Mixed/NKInfRVG0`, `Mixed/NKDecidesInfVG0`): when `splitResCk`
  passes (Newton lifts found by `henselC`, `splitRes0C`), `nk_iffInfVG0` / `nk_decidesInfVG0`
  decide `∫ ∑ bⱼ θʲ` with `exactTLVG` **without any units**, whatever the unit rank. Examples
  (`Mixed/NKZeroResExamples`; `#guard` evaluations of `splitRes0C`, of `τ(f) = 0` and of `exactTLVG … = some false`, the Boolean hypotheses of `nk_iffInfVG0`, which is not instantiated): `∫ √(log² x + x) dx` and `∫ log x · √(log² x + x) dx` are not
  elementary, with no unit supplied. **Ramified places** (single slope `s/e`, `gcd(s, e) = 1`):
  along `t = T^{−e}` the curve is the expanded curve `P(xᵉ, θ)` along `x = T⁻¹`
  (`infSub_comp_expand`, `Mixed/NKResRam`), and `Q(wT, wˢZ) = w^{ns} Q(T, Z)` for `wᵉ = 1`, so a
  Hensel root `Θ` gives the conjugate roots `w^{−s} Θ(wT)` with the same residue
  (`fibre_root_conj`, `zero_res_ramConj`, `Mixed/NKResRamConj`): **one rational residual root per
  place** suffices (`splitResRamCk`, `zero_res_ramConjC`). Decider `nk_iffInfVR0` /
  `nk_decidesInfVR0` / `nk_decidesInfVR0P` (`Mixed/NKInfRVR0`, `NKDecidesInfVR0`, `NKRamZeroCand`:
  units-free gauge candidates). Example (`Mixed/NKZeroResRamExamples`; `#guard` evaluations of `eisCk`, `ramShapeC`, `splitResRamCk`, `traceW` and of the search `searchIVR0P … 0 = some false` at bound 0; no theorem is instantiated, and `nk_decidesInfVR0P` speaks of large bounds only): for
  `θ⁴ − 5 log x θ² + 4 log² x + x log x = 0` (two places at infinity, each ramified),
  `∫ θ dx` is not elementary, with no unit. **Several Newton segments** (any rational slopes
  `sₖ/eₖ`, `Mixed/NKResMulti`, `NKResMultiC`): per segment the polynomial
  `Q(τ, Z) = τ^{K₀} P(τ^{−e}, Z τ^{−s})` (`segPoly`, not monic) has the power-series root
  `Θ = T^{ds} ρ` of each branch rotated to leading coefficient `β ∈ Fₘ` (`segPoly_root`, rotations as
  in `rot_of_pow_eq`); Hensel uniqueness needs no monicity (`seg_trunc`), and the residue at `T^N` is
  `∑ fⱼₗ [τ^{e+el+sj}] Θ̃ʲ` (`coeff_eval_seg`, `zero_res_multi`); certificate `multiResCk`
  (`zero_res_multiC`), deciders `nk_iffInfVMR0`, `nk_decidesInfVMR0` (`Mixed/NKInfRVMR0`,
  `NKDecidesInfVMR0`). Example (`Mixed/NKZeroResMultiExamples`; `#guard` evaluations of `multiResCk` and of the search `searchIVR0P … 0 = some false` at bound 0; no theorem is instantiated, and `nk_decidesInfVMR0` speaks of large bounds only): `∫ θ dx` for
  `θ³ − θ log x + x log x = 0` is not elementary, without the unit. **Units matching the
  residues** (`Mixed/NKResOrd`, `NKResOrdC`, `NKInfRVMR1`, `NKDecidesInfVMR1`): instead of
  `∑ₖ |Γₖ| − 1` independent units, any units `wᵢ = Uᵢ/dᵢ` and rationals `κᵢ` with
  `[T^N] f + (∑ κᵢ ord wᵢ)/N · η` a derivative at every place (`res_match_multi`; orders certified
  by coefficient windows of the truncations, `order_eval_seg`, `ordCk`; certificate
  `multiMatchCk`) give `f = v′ + ∑ κᵢ wᵢ′/wᵢ + ℓ` (`nk_liouville_resU`, via `logSum_qindepP`, a
  version of the `ℚ`-independence reduction keeping "no zeros or poles at the finite places"), so
  `nk_iffInfVMR1` / `nk_decidesInfVMR1` decide with the exact-part test on those units only. An
  elementary `f` has rational residues `ρ_P` and a `ℚ`-principal residue divisor, so such units
  exist over `Fₘ` whenever `f` is elementary (or its residue divisor is torsion) — as codes only
  after a descent to the code field, not yet formalized (see below); the remaining case is a
  non-torsion residue divisor. Example (`Mixed/NKResMatchExamples`): for `θ² = log² x (log² x + x)`
  and `f = (log x/x³) θ` (residues `∓1/8`, `κ = −1/16`), `∫ f` is not elementary. **No rational
  residue** (`Mixed/NKResNone`): the residue of a Liouville form at a place at infinity is a constant
  of `Fₘ` (and antiderivatives descend from the algebraic closure, `not_deriv_of_integral`), so if
  the parametric Risch equation for `[c, η]` at some place has only solutions with zero first
  coordinate (`noResCk`), `∫ f` is not elementary (`nk_not_elem_noRes`; `coeff_place_multi` gives a
  root at every place with the computed residue coefficient). Example
  (`Mixed/NKResNoneExamples`): `∫ 8 log x √(log² x (log² x + x))/(x² (x + 1)) dx` is not
  elementary. The Newton lifts always pass the truncation checks (`Mixed/NKNewton`,
  `segHenselC_truncOK`), and a unit without zeros or poles at the finite places can be normalized
  to a trace-free logarithmic derivative (`Mixed/NKNormUnit`: its norm is a constant,
  `norm_const_of_unitFin`, `normalize_unit`), and the residue divisor of an elementary integrand
  is `ℚ`-principal (`Mixed/NKResPrinc`, `exists_unit_of_residues`: a unit with orders
  `M N ρ_r` at the places at infinity). **Non-constant curves with two places at infinity**
  (`Mixed/NKInf2K`): the curve translated to the computable code field `Kₘ = KF Fc m`
  (`trCurveK`, realized by `psiC`), its inverted curve certified to have a non-torsion difference of
  the two places (`TwoPlaceCertK`, over `Kₘ`): the units are constants (`nk_liouville_two`), and
  `nk_iffInf2K` decides with the exact part and no units. **Example** (`Mixed/NKInf2KExample`,
  data and kernel checks in `NKInf2KExData`, `NKInf2KExChk1`–`6`): `θ² = t⁴ − x t³ − x t² + x t + 1`
  over `t = log x` (genus one, `x`-dependent), the certificate over `K₀ = ℚ(x)` generated and
  checked by the kernel — integral basis with no special points (`globalCheckR`), place series by a
  square-root recurrence, primes `7`, `37` with orders `3`, `4` (explicit ramified branches);
  `∫ θ dx` is not elementary (`not_elementary`; the `exactTLVG` answer is a `#guard`-checked
  hypothesis, its kernel evaluation exceeding the memory budget). Certificate generation over
  `Kₘ` is not automated (curve-specific choices: primes with split, square-derivative reductions
  and small coprime orders, chosen by an external search). **Exponential levels**
  (`Mixed/NKInf2KExp`): the same for `θ` over an exponential level with a single place above
  `t = 0` (`nkShape0`) — `nk_iffET2K`, `nk_decidesET2K` (exact part by `exactT`); and with the
  gauge/rescaled test `exactTLEVG` at infinity, needed when the limit matrix is not triangular in
  the given basis (`Mixed/NKInf2KExpV`, `NKInf2KExpVIff`: `nk_iffET2KV`). **Example**
  (`Mixed/NKInf2KExpExample`, data and kernel checks `NKInf2KExpExData`, `NKInf2KExpExChk1`–`6`):
  `θ² = t⁴ − t³ + 2t² + x² t` over `t = eˣ`, certificate over `ℚ(x)` with primes `13`, `41`
  (orders `3`, `4`); `∫ θ dx` is not elementary, with no computational hypothesis:
  `NKInf2KExpExThm.not_elementary_full` (the `exactTLEVG` answer by `decide +kernel` in
  `NKInf2KExpExRes`, about 6 min and 65G, on a rented machine; control `θ′` exact). **Kernel-checked exact parts.** With `linSolve` structural (fuel,
  irreducible for the elaborator) the whole exact-part test reduces in the kernel; the smaller
  example `NKInfRVExpExample` (`θ² = t² + x t` over `eˣ`) is now a theorem with no computational
  hypothesis: `Mixed/NKInfRVExpExRes` (`exactTLEV … = some false` by `decide +kernel`, about 6 min,
  30G peak) and `NKInfRVExpExThm.not_elementary` (**`∫ √(e²ˣ + x eˣ) dx` is not elementary**, every
  input of `nk_iffETInfV` kernel-checked). The same holds, over algebraically closed constants, for two constant-curve exp examples:
  `Mixed/NKInf2ExpExThm.not_elementary_full` (**`∫ √(eˣ(1 + 25eˣ)(1 − 2eˣ)(1 − 50eˣ)) dx` is not
  elementary**) and `Mixed/NKInf2NExpExThm.elementary_full` (**`∫ √(eˣ − e²ˣ) dx` is elementary**),
  their `hres` proved by `decide +kernel` in `NKInf2ExpExRes`/`NKInf2NExpExRes` (≈ 6.5 min, < 40G
  each). **Staged kernel checks** (`Mixed/NKStageC`, `NKStageC2`, `NKStageE`): the kernel keeps
  every reduction of one declaration, so the exact-part test is split into stages, each a
  `decide +kernel` check against literal data in its own lemma (system set-up, indicial bound,
  `wSys`, each degree step of the coefficient loop with the residual of every basis element and each
  component of the lower solver separately, the final residuals, each coordinate of the relation
  search), assembled by the stage theorems (`exactC_stage`, `exactTL_stage`, `exactC2_stage`,
  `primSysC_stage`, `expSysT_stage`, `loopC_kstageR`, `relRun_stage`, …). The stage modules are
  generated (literals printed by native evaluation, then re-checked by the kernel). With them
  `NKInf2ExThm.not_elementary_full` (13 min, 15G), `NKInf2NExThm.elementary_full` (10 min, 20G)
  and `NKInf2UExThm.not_elementary_full` (8 min, 12G) carry no computational hypothesis.
  Likewise `NKInfRExThm`, `NKInfRNExThm`, `NKInfREExThm`, `NKInfRNEExThm` (the `NKInfR`, `NKInfRN`,
  `NKInfRExp`, `NKInfRNExp` examples: 40, 48, 10 and 13 min, about 70G each — checked on a rented
  120G machine; building them needs that much memory). The log-level genus-one example `NKInf2KExample` still exceeds the memory
  budget (kernel cost ≈ 60 µs per unfolding; the unnormalized fraction codes make even `θ′` cost
  ~150k rational operations). `Mixed/NKStage` (`exactTLVG_stage`) splits the test into the change of
  basis and the solver so each stage can be checked against literal data in its own declaration;
  the direct kernel check of `NKInf2KExample` exceeds even 112G, and each stage alone still exceeds 32G, so witness inputs (checked `θ′`, as in
  `traceW`) and staging inside the degree loop of the solver are needed. Certificate generation for `y² = Q` over a code field is
  automatic (`Mixed/NKCertKF`, `NKCertKFAuto`: square-root series, explicit ramified branches modulo
  `p`, `primeCertG`; `primeCandsK` searches primes `p` and specializations `x ↦ x₀` with `Q` split
  and square derivatives, computing `m_p`; `pickPairK` picks the pair with the smallest
  `pairMult` whose test fails; `autoTwoK` does everything): on the two examples it finds
  `(13, 41)` and `(7, 17)` in about a minute each. The answer is untrusted and checked. Not yet done: the existence theorem for matching
  certificates (the Liouville units have coefficients in `Fₘ` over the full constant field, so a
  descent to the code field is needed), torsion tests over `Fₘ` for non-torsion residue divisors,
  places whose residual roots have no rational `e`-th root, and the exponential level (where the
  coefficient at `T⁰` involves logarithmic derivatives of leading coefficients). At an **exponential** level the residues above `t = 0`
  and `∞` are only defined modulo `a′ ∈ K′`, and the question is whether the residue divisor lies
  in the span of the special places plus torsion — a Mordell–Weil relation question.
  Started on that question (generic, proved, standard axioms): `Mixed/MWIndep` and `Mixed/MWPair`
  show that a non-zero Gram determinant of a symmetric ℤ-bilinear pairing rules out every relation
  `m • D = n • Z`. `Mixed/MWTate` builds the canonical height from any naive height with bounded doubling
  defect (Tate's telescoping: `abs_canon_sub_le`, `canon_double`, `canon_unique`). `Mixed/MWPair` turns
  a bounded parallelogram defect into an exact bilinear pairing and gives a checkable certificate
  `indep_of_approx` (approximations `h(2ᵏP)/4ᵏ` with explicit error `C/(3·4ᵏ)`). `Mixed/FFHeight` is
  the naive height on `K(X)` (invariant under extension of constants, `Mixed/FFBase.ht_map`). **Genus one, done** (`Mixed/FFMorph`, `EllDup`, `EllHeight`, `EllParAux`,
  `EllPar`, `EllNT`, on Mathlib's group law of `y² = x³ + A x + B` over `K(X)`, `char K = 0`): the naive
  height `hN P = ht (x P)` has doubling defect `≤ 11 D` (`hN_double`, via Silverman's resultant
  identities checked by `ring`) and parallelogram defect `≤ 12 D` (`hN_par_upper` through the Gauss
  lemma for the roots `x(P ± Q)` of `W₀X² − W₁X + W₂`, then `hR_par`), `D = max (deg A) (deg B)`; so
  the Néron–Tate pairing `ntPairing` exists on `E(K(X))` and `ell_indep` is a checkable independence
  certificate. Any short curve over `K(X)` reduces to polynomial coefficients by the scaling
  `(x, y) ↦ (u²x, u³y)`, an injective group homomorphism of points (`Mixed/EllScale`: `scaleHom`,
  `scaleHom_injective`, `exists_poly_scale`, `indep_of_scale`; Mathlib has no such isomorphisms), and a cubic model
  `θ² = c₃t³ + c₂t² + c₁t + c₀` reaches short form by `X = c₃t, Y = c₃θ` (`cubic_to_W`) and the
  translation `X ↦ X + a₂/3`, again an injective group homomorphism (`Mixed/EllTrans`: `transHom`,
  `indep_of_trans`). Points over a quadratic extension `K' = F(√d)` reduce to `F`: σ-fixed points descend
  (`Mixed/EllDescent`: `fixed_descends`), anti-fixed points come from the twist `y² = x³ + d²a x +
  d³b` (`anti_descends`), and relations transfer to the descents of `D ± σD`, `Z ± σZ`
  (`indep_of_trace`, `indep_of_twist`). The complete test over `F(√d)`: the trace `traceHom` and the
  twist descent `twistDesc` (`ι⁻¹(P − σP)`, through the injective twist homomorphism `twistHom`,
  `anti_in_range`) are homomorphisms `E(F(√d)) → E(F)`, `E^d(F)`, and a non-zero Gram determinant of
  the sum of the pulled-back pairings rules out every relation (`Mixed/EllCombine`, `Mixed/EllTwist`:
  `indep_of_pulls`, `quad_indep`); `quadPair` iterates along towers `F ⊂ F(√d₁) ⊂ F(√d₁, √d₂) ⊂ …`.
  **Missing:** Jacobians of higher genus (`θⁿ = A(t)` beyond genus one), the
  transformation of the genus-one curves `θ² = A(t)` (`deg A = 3, 4`) to Weierstrass form over the
  function field `Kₘ` (not `K(X)`), and the wiring into `kxDecide`/`kyDecide`.
* **Units outside the order `Fₘ[t][θ]`.** The unit certificates of the non-Kummer deciders
  (`unitC`: `U·V ≡ 1 mod P` with `U, V ∈ Fₘ[t][θ]`) see only units of that order. When the order
  is not integrally closed, a unit of the integral closure may have no power in it (the quotient of
  the unit groups can have a torsion-free unipotent part in characteristic 0). In that case the
  `hunits` hypothesis fails although enough units exist, and the decider does not apply. Started:
  units `U/d` with integrality certificates (`unitsCD`, `Mixed/NKUnitsCD`: `U·V ≡ d²`, `U/d` and
  `V/d` roots of monic polynomials over `Fₘ[t]` checked in Horner form (`unitIC`, `Mixed/NKUnitIC`,
  `Mixed/NKHornerInt`), `g·d² ≡ U′V − d′d`). Regularity at finite branches follows from
  `regularFinite_of_horner`. Done for split, ramified and several-slope places at infinity, logarithmic and exponential
  levels (`nk_decidesInfVGD`, `nk_decidesETInfVGD`, `nk_decidesInfVRD`, `nk_decidesETInfVRD`,
  `nk_decidesInfVMRD`, `nk_decidesETInfVMRD`; `Mixed/NKInfRV*D`, `NKDecides*D`). **Such certificates
  always exist** (`unitsCD_exists`, `Mixed/NKUnitsCDExists`): for any units `uᵢ` of the integral
  closure with code coordinates (`uᵢ = pᵢ(θ)`, `uᵢ⁻¹ = qᵢ(θ)`, both roots of monic polynomials over
  `Fₘ[t]`), clearing denominators (`clear_den`) gives `Uᵢ, Vᵢ, dᵢ`, and every check is complete
  (`zeroModC_complete`, `unitCD_complete`, `unitIC_complete`, `logDerChkD_complete`). S-units above `t = 0` likewise: `uᵢ = (Uᵢ/dᵢ) t^{−jᵢ}` with
  `(Uᵢ/dᵢ)(Vᵢ/dᵢ) = t^{kᵢ}` (`unitsC0D`, `Mixed/NKUnits0D`), deciders `nk_decidesETInf0D`,
  `nk_decidesETInf0RD`, `nk_decidesETInf0MRD`, existence `unitsC0D_exists` (`Mixed/NKUnits0DExists`).
  Constructive (antiderivative-returning) versions with denominators: `nk_integrateInfVMRPWD`,
  `nk_integrateETInfVMRPWD` (`Mixed/NKMultiRWitD`), `nk_integrateETInf0MRPWD`
  (`Mixed/NKMultiR0WitD`); the log terms are `log(Uᵢ/dᵢ)` (`units_logsD`, `units0_logsD`,
  `Mixed/NKUnitsLogsD`). The several-slope shape (`multiShapeRC`) also covers a single split
  (`e = 1`) or ramified slope, so these subsume the split and ramified cases. Example (`Mixed/NKUnitsDExamples`, `#guard`,
  ~1 min): over `t = log x`, `θ² = t²(t² + x)`; the unit `ũ = −(θ/t + t)²/x` (norm `1`) is not in
  `Fₘ[t][θ]` (no power of `θ/t + t` is); with `U, V, d = t²` and the monic relation
  `Z² + (2 + 4t²/x) Z + 1` the checks pass, and **`∫ log x · √(log² x + x) dx` is not elementary**
  (`searchIVMPD … = some false`), controls `ũ′/ũ`, `θ′` found.
* **Completeness of the torsion oracles over function fields** — done (square roots and
  radicals of any order, all mixed deciders; exceptions only in the Mordell–Weil cases). The deciders are parametrized by a certificate provider
  (`keDecideC`, `kqDecideC`, `kqmDecideC`, `kxDecideC`; the old names use the search provider).
  With **local certificates** (`localCert`, `Algebraic/SupLocalCert`: the base points are taken
  among all points of the reduced curve over `𝔽_p`, which exist by Stepanov's elementary Weil
  bound `Weil/Stepanov1–6`, `many_squares`) the oracle over the tower fields `Kₘ` eventually
  answers: `torsOracleLocal_eventually` (any characteristic-`0` field with eventually integral
  data), `kf_torsLocal_eventually` / `kf_torsLocal_exists` (`Mixed/KFSpec`, `Mixed/KFSpecExist`:
  reductions `redAtKF` at integer residues `rs`; outside a finite set of residues the specialized
  base curve is separable — resultant argument, `fSpec_good` — so infinitely many primes admit a
  simple root, `baseOK_infinite_good`; residues making any finite set of tower elements
  specializable exist, `exists_rs`). Consequently **`ke_decided`, `kq_decided`, `kqm_decided`**
  (`Mixed/KEDecides`, `KQDecides`, `KQMDecides`): for accepted data there are residues `rs` such
  that for every large bound `keDecideL`/`kqDecideL`/`kqmDecideL` answer, and correctly; and
  **`kx_decided`** (`Mixed/KXDecides`): `kxDecideL` answers correctly unless `P₊ − ∞` and a pole
  class are both certified non-torsion (the Mordell–Weil case above). For radicals of order
  `n > 2` the oracle side is done too: Stepanov's method for `n`-th powers (`Weil/StepanovN3–6`:
  an `n`-component auxiliary polynomial, independence by a determinant whose `P`-adic valuation has
  a unique minimal term, `many_nth_powers`), local certificates for `n ∣ p − 1`
  (`localCert_isSomeN`, `Algebraic/SupLocalCertN`), the eventual answer `torsOracleLocalN_eventually`,
  simultaneous simple roots of two polynomials modulo infinitely many primes
  (`exists_simple_roots_prime`, primitive element + Gauss's lemma, `Algebraic/SupSimpleRoot2`), and
  for the cyclotomic code fields `Kₘ(ζₙ)` `kfz_query_els` (`Mixed/KRSpec`). The runtime checks of
  `krDecide` after a torsion answer always pass: the norm of the witness descends to `Kₘ`
  (`descendNF_normNF_isSome`: the `φ(n)` embeddings `ζ ↦ ωᵛ` fix its coefficients,
  `Mixed/KRDescend`) and the gcd in the column computation is constant (`kr_gcd_coprime`:
  `Yⁿ − Â` is prime over `Kₘ(ζ)[t]` by Eisenstein and divides no conjugate of the witness,
  `Mixed/KRGcd`, `KRGcdT`). Hence **`kr_decided`** (`Mixed/KRDecides`): radicals `θⁿ = A(t)` over
  an exponential level are decided by `krDecideL`. With ordinary poles, **`ky_decided`**
  (`Mixed/KYDecides`; `kyDecideC` takes a provider, `kyDecideL` uses local certificates):
  for accepted data (`kyConst → kyFieldOK`) there are residues such that for every large bound
  `kyDecideL` answers correctly, unless a component is certified non-torsion while the orders over
  `t = 0` cannot be killed (the Mordell–Weil case above, stated exactly: an `ℓ`-th root of `A(0)`
  for a prime `ℓ ∣ n` but no `n`-th root, or a point `(0, ζᵏ)` of the twist certified
  non-torsion, `kyZeroQ`). The points over the poles are checked as points of `yⁿ = A` over
  `Kₘ ⊗ N` itself (`ky_ptsM`: the field identities are read at the root `X` of `M`,
  `aeval_gammaM`), and the column gcd is constant by `ky_gcd_coprime` (`Mixed/KYGcd`). Over a linear base the number field need not be supplied: **`ky_decided_linear`** (`Mixed/KYFieldExists`) — a field `ℚ[X]/(M)` with a primitive `n`-th root of unity and `n`-th roots of the `κ_q` always exists (`ky_field_exists`: primitive element of `ℚ(ζ, γ_q) ⊆ ℚ̄`, `M` its minimal polynomial) and stays irreducible over every code field (`liftQ_irr_linear`).
  With poles in `Kₘ ⊗ N`, **`kz_decided`** (`Mixed/KZDecides`; `kzDecideC`/`kzDecideL`) gives the
  same statement. The decision is about codes, so its facts are read in a realization of the tower
  over a splitting extension that contains a constant root of `M` (`exists_root_tower`, no
  integrability hypothesis needed). There the points over the poles are valid (`kz_ptsM`). After a change
  of base curve, **`kz_decided_bc`** (`Mixed/KBDecides`) gives the same statement. So the
  torsion oracles of all the mixed deciders over function fields now answer. The only exceptions
  are the stated Mordell–Weil cases of `kxDecide`, `kyDecide` and `kzDecide`.
* **Transcendental towers over conics without a rational point** — no longer a gap: such a conic
  is an ordinary base curve over `ℚ` for the mixed-tower decision (`elM_decides_any`), which
  needs no rational point (`Mixed/ConicExamples`: on `y² = −x² − 1`, `∫ log x/y` is not elementary,
  `∫ x log x/y` is; `elM` answers, correct for every large search bound). Only the older
  genus-`0` reduction by parametrisation (`genus0_pt_decides`) needs the point.

## General algebraic curves

`Curves/` treats an arbitrary curve `F(x, y) = 0` (`F` monic in `y`, irreducible over `C(x)`),
given as `CurveData C L`, and integrands `f = A(x, y)/D(x)`. Everything is proved from local
expansions (Newton–Puiseux, `Curves/Puiseux.lean`, `Branch.lean`):

* **Theory**: branches as differential embeddings into Laurent series (`embG`), integrality from
  branch regularity (`Integral.lean`, `Infinity.lean`), residue-free Liouville forms are exact
  (`SecondKind.lean`), local pole bounds (`Poles.lean`), the exact-part ansatz
  `W(x, y)/(disc · D)` with degree bounds (`Ansatz.lean`), Abel's direction (`Abel.lean`), the
  Liouville lift to the constants of an elementary extension (`Lift.lean`), and reparametrization
  of branch systems (`Reparam.lean`) so that one certified system per point suffices.
* **Certificates**: truncated Puiseux expansions at the special points (roots of `D · disc`) and
  above infinity, checked by a quantitative Hensel argument (`CertBranch.lean`, `HenselQ.lean`,
  `InfEval.lean`); the discriminant and norms `Res_Y(F, W)` by interpolation (`DiscC.lean`,
  `NormC.lean`); covering of the special points (`Cover.lean`).
* **Residue-free decision** `CurveProb.decideRF` (`ProcRF.lean`): exact part by linear algebra on
  the branch expansions, residues, symbolic zero test mod `F`.
  **`decideRF_spec`** (`ProcRFDecide.lean`): `decideRF = some b ⇒ (HasElementaryIntegral f ↔ b)`,
  over any algebraically closed constant field containing the (computable) coefficient field.
* **Logarithmic part** `CurveProb.decideLog P ws` (`ProcLog.lean`): with `ℚ`-coordinates on the
  coefficient field, log witnesses `u_j = W_j(x, y)/Q_j(x)` are **verified** (orders along the
  certified branches equal `m_j · coord_j(residue)`, no zeros or poles elsewhere by the norm), and
  the remainder `f − v′ − Σ (b_j/m_j) u_j′/u_j` is zero-tested.
  **`decideLog_spec`** (`ProcLogDecide.lean`): `decideLog ws = some b ⇒ (HasElementaryIntegral f ↔
  b)`; `some true` comes with the explicit Liouville form.
* **Automatic witnesses** `CurveProb.decideAuto P B Ew` (`ProcLogSearch.lean`): an untrusted
  Riemann–Roch-style linear-algebra search for the `u_j` (multiplier `≤ B`, `x`-degree `≤ Ew`),
  fed to `decideLog`; **`decideAuto_spec`** follows from `decideLog_spec`
  (`ProcLogAutoExample.lean`: both log examples below, witnesses found automatically).
* **Kernel-checked examples** (`decide +kernel`): `∫ √x/x` (`ProcRFExample`), `∫ dx/√(x(x−9)(x−25))`
  is not elementary (over `ℚ(i)`, `ProcRFExampleI`), `∫ dx/((x−1)√x)` is elementary with a
  logarithm (`ProcLogExample`), `∫ (1/y + 1/(x−9))` on `y² = x(x−9)(x−25)` is not elementary
  although its residue divisor is principal (`ProcLogExampleI`).
* **Non-torsion theory for general curves** (`Torsion/`, standard axioms only): the analogue of
  `SupTorsion`/`SupTwoPrimes` without cyclic covers. Functions are handled in integral-basis
  coordinates `∑ cⱼ(x) Bⱼ(x, y)/D(x)` (`LSpace.lean`: `IsIntBasis`, completeness of `L(M ∞ₓ)`);
  exact divisors from norms (`Exact.lean`, `ExactFn.lean`); the kernel of reduction has no
  prime-to-`p` torsion (`KernelField.lean`, `KernelDVR.lean`, `kernel_no_torsionG`); existence of
  the auxiliary function by counting (`Count.lean`, `Exist.lean`), its reduction (`Reduced.lean`,
  `DescendRed.lean`), its norm (`DescendNorm.lean`), the residual zeros by Hensel
  (`Residual.lean`), the `ℓ`-th power step (`EllPower.lean`); **`torsion_descendsG`**
  (`Descend.lean`): over a Henselian DVR, a class of order prime to `p` that is trivial modulo
  `p` is trivial. Then `principal_at_primeG` (`PrincipalMul.lean`), the linear-algebra
  principality test and its invariance under field extensions (`PrincTest.lean`,
  `principal_iff_test` in `PrincCurve.lean`), closure under `gcd` (`Gcd.lean`,
  `principal_two_primes`), and for divisors supported at points of unramified fibres
  (`Unram*.lean`, `PrimeStepUnram.lean`, `TwoPrimesUnram.lean`): **`not_torsion_unram`** — two
  good primes and a failed test for `(m_p m_q) Γ` over the base field prove that no multiple of
  `Γ − c ∞ₓ` is principal.
* **Certificates for non-torsion** (`Torsion/CertBasis*.lean`, `CertBranches.lean`,
  `TestCert.lean`, `ZpLift.lean`, `Eisenstein.lean`, `IntBasisCheck.lean`, `GoodPrime*.lean`,
  `NonTorsionCert.lean`, `NonTorsionMap.lean`): all characteristic-free. The pieces are:
  - integral bases from branch certificates (`isIntBasis_of_cert`, `ibCheck_spec`);
  - branch systems in characteristic `p` from certificates (`hasBranches_of_cert`);
  - the principality test from truncated expansions: a failed test via a left inverse
    (`not_princTest_of_cert`), a passing one via a kernel vector (`princTest_of_cert`);
  - lifting to `ℤ_p` (Hensel, `split_Zp`), and irreducibility over `ℚ_p(x)`, `𝔽_p(x)` and the
    coefficient field by Eisenstein at a point, by an irreducible specialization modulo `p`, or by
    the subset certificate (`irr_all`, `IrrSpec.lean`, `IrrSubset.lean`);
  - the non-speciality and determinant certificates, and reduction of the cover polynomial
    (`cover_red`).

  `hstep_of_prime` instantiates `prime_step_unram` at `O = ℤ_p` from `globalCheck` and
  `primeCheck` (`K` any computable field of characteristic `0` with a certified reduction
  `RedFns p K`). **`not_torsion_of_cert`** combines two primes with `nonPrincCheck`;
  **`not_torsion_of_cert_map`** transfers the result to every curve over an extension, such as
  the algebraically closed constants.
* **Möbius transformations** (`MobCurve.lean`): `mobCurve` (the curve `t = 1/(x − c)`,
  `w = y tᵏ` as a `CurveData` on the same field, via `invP`/`shiftP`); `mobCheck` (the
  transformed `CurveProb`, `f dx = f′ dt` with `f′ = −f/t²`); **`decideLogT_mob_spec`** (answers
  for the transformed problem are answers for the original one, via
  `hasElementaryIntegral_rescale_iff`).
* **Link to integrands** (`ResTors.lean`, `DecideLogT.lean`): `torsResCheck` identifies `s`
  times a component `coord j₀` of the residues with `Γ − c ∞ₓ` up to `div ∏ (x − a)^{e_a}`. The
  residues must be uniform along the certified branches at special points outside `Γ` and above
  infinity; this covers totally ramified points and a single place at infinity.
  **`false_of_torsRes`** shows that a Liouville form, via `curve_abel`, would make that divisor
  torsion. **`decideLogT_spec`** gives soundness of the extended decision.
* **Divisors at arbitrary places** (`RamPrime.lean`, `RamStep.lean`, `Curves/HenselR.lean`,
  `TestCertN.lean`, `RamRoots.lean`, `RamCert.lean`, `RamGood.lean`, `RamNonTors.lean`,
  `RamRes.lean`, `DecideLogP.lean`). The divisor `Γ` is given on the full branch systems
  `x = α_j + T^{N_j}`. The root `k` above `α_j` is the `ζ`-rotation of the `s`-reparametrization of
  the representative `ρ_π` of its place, with `N_j = s e_π`. `Γ` has multiplicity `s Γ_π` there.
  The pieces are:
  - `principal_at_prime_places` and `prime_step_places`: the prime step, with representatives
    over `O`;
  - `hensel_quantR`: Hensel over `O⟦T⟧`, `O` any commutative ring;
  - `rep_root_Zp`, `rep_match`: the representatives over `ℤ_p` from a `rootCheck` over the
    coefficient field whose leading derivative term is a unit modulo `p`;
  - `PlaceCert`: the certificate (`check`, `primeCheck`);
  - `hstep_places_of_prime`, **`not_torsion_places_of_cert`**, `not_torsion_places_map` (in
    `DivGE` form over any extension);
  - `torsResCheckP` and **`false_of_torsResP`**: the residues along the certified roots at
    places, with parameter `x = α_j + T^{N_j}`;
  - `decideLogTP` with **`decideLogTP_spec`**.
* **Kernel-checked examples**:
  - `TriExample.not_elementaryZ` (over `ℚ(ζ₁₂)`, standard axioms): the curve is
    `Y³ + 3xY − x² − 8x = 0` (genus `1`). The integral
    `∫ Y (c/(8(x + 16)) + 1/(12(x − 32))) dx` with `c² = −1` is **not elementary**. In its
    `c`-component the fibre `x = −16` has residue `−1` at the ramified place `(−16, −4)` (`e = 2`)
    and `+1` at the unramified place `(−16, 8)`, and the fibre `x = 32` has residues `0, 1, −1`.
    The witness uses primes `13` and `109` and an `18 × 12` failed test. It is checked by
    `torsOKP` in the kernel, split into eight lemmas (about 2 min in total, at most 9 GB each).
    `not_elementary_of_torsOKP` gives the statement. The certificates were generated by exact
    arithmetic (`scripts/tri_example/gen.py`).
  - `NonTorsionExample.nonTorsion`: on `y² = x (x + 27)(x − 48)` over `ℚ(i)`, `2 P − ∞ₓ` is not
    torsion for `P = (−24, 72)`, with primes `13`, `193` and a `12 × 12` failed test.
  - `DecideLogTExample.not_elementary`: `∫ 72 dx / ((x + 24) √(x (x + 27)(x − 48)))` is **not
    elementary**. `decideLog` alone returns `none`; `decideLogT` returns `some false` in the
    kernel (about 90 s).
  - `DecideLogTExample2.not_elementary2`: `∫ (72/((x + 24) y) + 1/(2x)) dx` on the same curve is
    not elementary. It has residues at the ramified point `(0, 0)` and above infinity; the
    divisor is `4P − 2∞ₓ` with scale `2`.
  - `MobExample.not_elementaryM`: `∫ x dx / √(x (x − 7)(x − 14)(x + 18))` is not elementary.
    Its residues are at the two places above infinity. The Möbius transformation at `x = 12`
    moves them to `(0, ±1)` of `w² = (1 + 12t)(1 + 5t)(1 − 2t)(1 + 30t)`, where `decideLogT`
    (primes `13` and `73`) answers `some false`.
* **Residues at points over a number field** (`BaseChange.lean`): `CurveProb.baseChange` moves an
  integrand to a larger coefficient field `F'` (for example a splitting field, `NFAdjoin`), with
  certificates over `F'`; **`decideLogTP_baseChange_spec`** decides the original integrand.
* **Computed prime data** (`AutoPrime.lean`): `autoPrimeCert` computes all the data at a prime
  (reduced integral-basis certificates with left inverses, base points, non-speciality
  coefficients, an irreducible specialization by `noSmallFactor`, otherwise the subset
  certificate at the first base point), `autoPlaceData` the multiplier
  `m_p` and its witness (smallest `m` with a kernel vector, `nullBasis`), `autoLm` the failed
  test over the coefficient field; `decideLogTPA` (sound by **`decideLogTPA_spec`**) needs only
  the global data and candidate primes. `TriAutoExample.not_elementaryZA`: the trigonal example
  with all prime data computed in the kernel (about 70 s).
* **Integral bases need not be triangular** (`LSpace.lean`, `CertBasisDet.lean`): `IsIntBasis` asks for
  `deg Bⱼ < n` and a non-zero determinant of the coefficient matrix (triangular bases are a special
  case, `det_of_tri`); `ibCheck` uses the determinant `detC` (by interpolation) in the cover
  polynomial, and the check above infinity is semantic (`basisCheckInfS`: true pole orders below
  the syntactic ones), so bases normal at infinity (Trager) are certified.
* **Simple discriminant roots need no certificate** (`Torsion/SimpleDisc.lean`,
  `IntBasisCheckR.lean`, characteristic `0`): if `Res_Y(F, F_Y)` vanishes to order `≤ 1` at `a`
  and `D(a) det [Bⱼ,ᵢ](a) ≠ 0`, the basis is locally independent along every Puiseux system above
  `a` (**`locIndep_of_mult_le_one`**: `∏ₖ f′(rₖ) = Res`, so `2 ord f′(rₖ) ≤ N`, and Lagrange
  interpolation at the `rₖ`; a Dedekind-type criterion; `isIntBasis_of_special_simple`).
  `ibCheckR` relaxes the cover condition of `ibCheck` to: the roots of `D · det` are certified
  points and the cover polynomial with the certified points stripped is separable (`sqfreeStrip`,
  `ibCheckR_spec`). The global certificate (`GlobalFacts.ib`, `globalCheckR`) uses the relaxed
  check; the prime checks (characteristic `p`) and the existence proofs keep the strict one
  (`globalCheck_ib`, `Char0Base.ibS`). This removes the need for rational branch points, which
  over a real field (e.g. `ℚ(x)`) cannot all carry rational ramified branches.
* **Computing the global data** (`Curves/AutoPuiseux.lean`, `Torsion/AutoIntBasis.lean`,
  `AutoPlace.lean`, `AutoPipeline.lean`; the number-field `Field` instance is computable, so
  everything runs natively):
  - `puiseuxAt`: Newton–Puiseux expansions (Newton polygons, edge polynomials, Newton's iteration),
    over a field with a root finder (`rfNF`, complete by `rootsIn_complete`, or `rfHint`, verified
    candidate roots); a missing root is reported as the polynomial to adjoin;
  - `autoIntBasis`: integral bases (local relations at the special points, normalization at
    infinity), checked by `ibCheck`;
  - `autoPlaceCert`: the place certificate of a residue component (places, residues, `Γ`);
  - `autoCurveProb`, `autoGlobal`, `autoTorsWits`, `decideAutoP` (sound by **`decideAutoP_spec`**);
  - `decideAutoPM` (`AutoMob.lean`): the same after a Möbius transformation `t = 1/(x − e)`, so
    that non-uniform residues above infinity become residues at a finite fibre (sound by
    **`decideAutoPM_spec`**, via `decideLogTP_mob_spec`);
  - `decideAutoFull` (`AutoLog.lean`): for each residue coordinate, either the test at
    `m_p m_q Γ` passes over the coefficient field and its kernel vector gives a log witness
    (`logWitOf`), or the non-torsion witness is computed (sound by **`decideAutoFull_spec`**);
  - `decideLoop` (`AutoField.lean`): for an integrand over `ℚ`, the whole decision over number
    fields `ℚ[γ]/(M)`, adjoining a root (`extStep`, Trager's primitive element) whenever a
    polynomial needed by the pipeline does not split (`probeMissing`), with the complete root
    finder `rfNF`; **`decideLoop_spec`**: every answer is correct.
  - `NullTest.lean`, `KernelComplete.lean`: the kernel search is complete — if `testKernel` finds
    no relation (`nullBasis` of the test columns `kerCols` is empty), the principality test fails
    over every extension of the coefficient field (**`not_princTest_of_nullN`**, via
    `nullBasis_complete`). The failed-test certificate of the non-torsion witnesses is now
    `nonPrincOK`: a left inverse (`nonPrincCheckN`) **or** an empty null space recomputed by the
    checker (`not_princTest_of_nonPrincOK`), so it passes whenever the kernel search fails
    (`nonPrincOK_of_testKernel`).
  - **Front end** (`Torsion/Front.lean`): `decideCurveQ Fc A D` decides `∫ A(x, y)/D(x) dx` on
    `F(x, y) = 0` over `ℚ` with no other input — the weights at infinity (`autoK`, `autoKI`), the
    number fields (`decideLoop`), the primes (`autoPairs`: the first primes at which the field has a
    certified reduction) and the precisions are chosen automatically; **`decideCurveQ_spec`**: every
    answer is correct. `emitCurveQ` writes the kernel-checkable certificate file for the answer.
  - **`TriQExample.not_elementary`** (`Torsion/TriQExample.lean`): the first theorem produced end
    to end by the pipeline. On `Y³ + 3xY − x² − 8x = 0`, `∫ Y (4/3 + x/12)/(x² − 16x − 512) dx`
    (rational coefficients) is **not elementary**. `decideLoop` built `ℚ(ζ₁₂)` itself (adjoining `i`,
    then a root of `Y³ − 8` over `ℚ(i)`), and the branch data, the place certificate of one residue
    coordinate, the prime data at `13` and `37` (`m₁₃ = 3`, `m₃₇ = 2`, test at `pairMult = 1`) and the
    failed test were computed natively; `emitNonElem` printed the file, which the kernel checks in
    about 5 minutes (10 GB). Two other coordinates need tests with `c_Γ = 25` and much higher
    precision; one non-torsion coordinate suffices, so `decideAutoFull` now treats the cheap
    coordinates first and stops at the first passing witness.
  - **`EllElemExample.elementary`** (`Torsion/EllElemExample.lean`): the elementary side, end to
    end. `∫ √(x³ + 1)/x dx` on `y² = x³ + 1` is **elementary**: `emitLoop` built `ℚ(ζ₁₂)`, found the
    order `3` of the residue divisor `(0, 1) − (0, −1)` by the kernel search of the principality
    test (primes `13`, `37`), the logarithm `u = W/Q` (`logWitOf`) and the exact part, retrying the
    branch data with more precision (`exs`) until the witness is visible; `emitLog` printed the
    file, checked by the kernel in about 3 minutes (14 GB).
  - `Emit.lean`: **certificate emission** — `emitStage` reruns the last stage of `decideLoop`
    natively over the field it found and prints a Lean file with the certificates behind the
    answer (the branch data of the integrand, and either the log witnesses or a non-torsion
    witness at places), one `decide +kernel` lemma per conjunct of the check, and the theorem for
    the integrand over `ℚ` (`not_elementary`, via `not_elementary_of_torsOKP`, or `decided`, via
    `decideLogTP_baseChange_spec`) — the same shape as `TriExample`, but generated. `emitLoop`
    runs the field loop first (one call from the integrand over `ℚ` to the certificate file); the
    branches above infinity are checked one root at a time (`emitInf`). The emitted
    file is ordinary Lean and is checked by the kernel; nothing in the emitter is trusted.
  - kernel cost of the branch certificates: `rootCheck` evaluates `F(a + Tᴺ, ỹ)` by a Horner
    scheme truncated at the needed precision (`bivEvalT`); `rootCheck_facts` shows that it implies
    the exact check (`rootCheckFull`), so every certificate check keeps its semantics while the
    kernel no longer builds the full composed polynomial (for a branch certificate above infinity
    with `N = 3`, precision 62 and coefficients of size `10²⁰`, the exact check exceeded 16 GB).
  - `NFRootsZ.lean`: a fast root finder `rfNFZ` in number fields — Trager's norm method with an
    (unverified) Zassenhaus factorization over `ℤ` (`ZF.factorZ`: distinct/equal-degree
    factorization modulo `p`, multifactor Hensel lifting, recombination) instead of Kronecker's
    exponential search; its answers are checked by multiplicities exactly like `rfNF`, and every
    use of a root finder is re-certified (`certCheck`), so no proof is needed (a degree-20 norm over
    `ℚ(ζ₁₂)` is split in well under a second). `decideLoop fast …` uses it with `fast = true`,
    and retries the certificates of the integrand with the extra precisions `exs`.

  Only the input curve, integrand, candidate primes and search bounds are supplied. Completeness
  of these searches (`≠ none` for large bounds) is **not** proved: it needs the termination of the
  Newton–Puiseux and integral-basis loops, the finiteness of the extension loop, and the existence
  of good primes with split base points (Chebotarev / Weil-type statements not in Mathlib, or
  global base points over an extended field reduced modulo large primes); irreducibility modulo
  `p` no longer needs an irreducible specialization (subset certificate). The principality test
  from truncated expansions allows the integral-basis denominator to vanish at the support of the
  residue divisor (residues above singular fibres of the model): with `μⱼ` the order of
  `D(αⱼ + Tᴺ)`, `Bᵢ/D = T^{−μⱼ} V` along the branch (`basisSer_truncN`), the rows of the test are the
  coefficients `t < bⱼₖ + μⱼ` of `V` (`rowsN`, `test_rowsN`, `test_negN`), and `testSideN` only
  asks `bⱼₖ + μⱼ ≤ prec`. In practice `rfNF` (Kronecker factorization of norms) is too slow
  beyond small degrees; `rfHint` (verified candidate roots) is used for runs, e.g. the trigonal
  example is recomputed natively in about 12 minutes.
* **Torsion dichotomy** (`torsion_iff_test_places`): with the prime steps at `p` and `q`, some
  multiple of `Γ − c ∞ₓ` passes the principality test iff `m_p m_q` does. The multiplier can be
  lowered to any `mt` divisible by every `gcd(m_p pᵛ, m_q q^w)` (`principal_two_primes_mt`,
  `not_torsion_places_mt`), in particular to `pairMult p q m_p m_q = gcd(m_p p^E, m_q q^E)`
  (`PairMult.lean`, `dvd_pairMult`; e.g. `m₁₃ = 3`, `m₃₇ = 2` give `1` instead of `6`), which keeps
  the linear system over the coefficient field small; `torsOKP` accepts a failed test at `m_p m_q`
  or at `pairMult`, and the automatic path uses `pairMult`. The multipliers `m_p` are searched up
  to `max B (√p + 2)^{2g}` (`hwBound`, a Hasse–Weil-type bound; only a search bound).
* **Finiteness of `Pic⁰` over finite fields, general curves** (`PicTorsion*.lean`, the existence of
  the multipliers `m_p` behind every non-torsion certificate). **`exists_principal_mul`**: over a
  finite field, if for every `M` some `u_M ≠ 0` has `div u_M ≥ M Γ − (M c + s) ∞ₓ` (Riemann's
  inequality), then some multiple `m (Γ − c ∞ₓ)` is principal. The proof stays in the explicit
  branch model: the surplus of `u_M` over `M Γ − (M c + s) ∞ₓ` has total `n s` by the degree theorem
  (`fibre_sum`, `inf_sum`, `surplus_total`); off `Γ` it lies above points `b` with
  `μ(b) = mult_b N(W) − n mult_b Q > 0`, and since the Frobenius `b ↦ b^q` preserves root
  multiplicities of polynomials over `𝔽_q` (`rootMult_frob`), these points satisfy
  `b^{q^{(ns)!}} = b` (`support_fixed`) — finitely many; a pigeonhole on the bounded surplus vectors
  gives `M₁ < M₂` with equal surpluses, and `u_{M₂}/u_{M₁}` has divisor exactly
  `(M₂ − M₁)(Γ − c ∞ₓ)` (order transfer between branch systems at finite points and at infinity).
  **`riemann_unram`**: at unramified places the test has more unknowns than conditions
  (`princTest_of_card_lt`); hence **`exists_principal_test_unram`**: for divisors supported at
  unramified points, some multiple passes the principality test. **`riemann_places`** handles
  arbitrary (ramified) places: conditions are imposed only along one representative root
  `lsub s ρ_π` per place, and the orders along its conjugates `rot ζ (lsub s ρ_π)` are `s` times
  those along it, so the count is again unknowns > conditions; hence
  **`exists_principal_test_places`**: for any degree-`0` divisor over a finite field (given the
  branch data), some multiple `m` passes the test — the multiplier `m_p` always exists
  mathematically. **The search finds it** (`PlaceWitSpec.lean`, `PlaceComplete.lean`):
  `placeWit` now returns a *non-zero* relation of the test columns, and `placeWit_spec` proves
  that it always passes `princWitCheckN`. `placeWit_isSome` proves that the search succeeds
  whenever the test holds over some extension and the precision suffices (via
  `nullBasis_complete`). **`exists_autoPlaceData`**: at a prime passing `PrimeFacts` and the
  checks of `primeCheck` that do not involve `m_p` (`primePre`), there is `m_p ≥ 1` such that
  for every bound `B ≥ m_p` with enough fibre precision at `m_p` (`testSideN`), `autoPlaceData`
  returns data accepted by `primeCheck`. The proof applies `exists_principal_test_places` to
  the reduced curve over `𝕜 ≅ 𝔽_p`. **`autoPlaceData_spec`**: whatever it returns is
  accepted. Two properties of the place data are now checked by `PlaceCert.check`: every place
  carries a root, and `∑ Γ_π = c n`. **`exists_autoPlaceData_tp`** states the precision
  condition on the bound alone: `B s Γ_π ≤ tp_j`, using `testSideN_of_tp` (`D(α_j) ≢ 0` gives
  `μ_j = 0`). `autoCoord` now ends its precision doubling with `tp = B′² · need + 2`, which
  satisfies this condition for every multiplier up to `B′²`, including `pairMult`. It remains
  open that the place search produces correct data at that precision, and that `primePre` and
  `PrimeFacts` hold at some prime.
* **A total decision** (`Torsion/DecideEnum.lean`, completeness in `Torsion/CertExistsFinal.lean`).
  `decideTotal Fc A D N` runs the pipeline `decideCurveQ` first. If that fails, it tries the
  first `N` of **all** certificates `(M, pts, inf, ws, twps)`, i.e. a number field
  `ℚ[γ]/(M)`, branch data, logarithmic and non-torsion witnesses, enumerated through
  `Encodable` instances. Each is checked with the sound `decideLogTP`.
  * `decideTotal_spec`: every answer is correct.
  * `decideTotal_complete`: if valid certificates exist (`CertExists`), the decision answers for
    every large `N`.

  This moves completeness away from the heuristic searches (Newton–Puiseux recursion,
  integral-basis loop, extension loop, prime search) to **existence theorems** for
  certificates. **`CertExists` is now proved for every problem over `ℚ` with valid shape whose
  curve exists** (`certExists_of_curve`), so:
  * **`decideTotal_complete_curve`**: `decideTotal` answers for every large `N`;
  * **`decideTotal_decides`**: for every large `N`, `decideTotal Fc A D N = some b` and
    `HasElementaryIntegral (A/D) ↔ b = true` (standard axioms only).

  The proof of `certExists_of_curve`:
  * a Möbius transformation `t = 1/(x − e)` at a rational `e` with `D(e) ≠ 0` moves the fibre
    above infinity to a regular point. The transformed problem has valid shape
    (`mobT_shapeOK`; `mobCheck`/`mobT` now trim the transformed numerator's coefficients,
    `mobA`), and all its residues above infinity vanish (`resInf_mob_eq_zero`,
    `Torsion/MobInf.lean`: the integrand becomes `−T^{2N} A/D` with `y` integral over `K⟦T⟧`,
    `orderTop_nonneg_of_monic_root`);
  * for such problems (`certExistsN_of_inf0`, `Torsion/NonTorsFinal.lean`), a first number field
    and integral basis give non-special base fibres over the constants with integer abscissas and
    algebraic ordinates (`exists_basepointsR`, `exists_QB_pre`); a number field containing them,
    the branch data and the roots of unity follows (`exists_valid_ext`). If every residue
    coordinate is torsion, logarithmic witnesses exist (`certExistsN_of_tors`). Otherwise the
    genus is positive (`genus_pos_of_nonTors`, Riemann's inequality for the places), and a
    non-torsion witness accepted by `torsOKP` exists (`exists_torsOKP_of_base`: global
    certificate, base-point data, place checks at all large primes with one `m_p` for all
    precisions, `hbase_of_C`);
  * certificates of the transformed problem give certificates of the original one with the
    Möbius option (`certExists_of_mobN`).

  The ingredients (all proved) were:
  * Puiseux data over a number field (`puiseux_split` plus `rootCheck_of_root`);
  * integral-basis certificates;
  * good primes (Schur);
  * `m_p` (`exists_placeWit`, done);
  * failed tests (`nonPrincOK_of_testKernel`);
  * logarithmic witnesses in the torsion case (done, see below).

  Existence pieces done so far:
  * `NFC.exists_nf` (`Algebraic/NFExists.lean`): any finite set of algebraic numbers lies in
    the image of a computable number field `NF M → ℚ̄` with `Kron.irredQ M = true`, via a
    primitive element, an integral multiple and `irredQ_complete`.
  * `exists_branchCert` (`Torsion/CertExistPt.lean`): at every point of a separable monic curve,
    and for every large precision, there are branch certificates passing `certCheck` over every
    coefficient field that reaches the point and the finitely many Puiseux coefficients involved.
    The proof uses `puiseux_split`, a Bézout identity for simple roots, and `rootCheck_of_root`.
  * `coverCheck_complete` (`Curves/CoverComplete.lean`): the cover check is exact.
  * `shapeOK_baseChange`, `valid_of_shapeOK` (`Torsion/ValidBase.lean`): the problem-level
    conditions of `valid` survive base change (`discRC` through its meaning as a resultant).
  * **`exists_valid`** (`Torsion/ValidExist.lean`): for every problem over `ℚ` with valid shape,
    separable at the finite fibres and at infinity (Bézout identities), valid branch data exist
    over some certified number field. They are placed at all roots of `D · disc` and at infinity,
    at precisions above the orders of `R0` and `D`.
  * **`certExists_or_residues`**, **`decideTotal_complete_or_residues`**
    (`Torsion/CertExists.lean`). Separability at the finite fibres follows from `shapeOK`
    (`hsep_of_shapeOK`, via Mathlib's `exists_mul_add_mul_eq_C_resultant`), and so does
    separability at infinity (`Torsion/SepInf.lean`: `resultant_invB_ne_zero`, from
    `F̃(t, tᵏY) = t^{kn} F(t⁻¹, Y)` over Laurent series and invariance of separability under
    `Y ↦ cY`; `hsepI_of_shapeOK`). So for every problem with valid shape, either `decideTotal` answers for every large
    bound, or the integrand has a logarithmic part. In that case valid data exist for which the
    linear system is solvable and the residues do not all vanish. **So the total decision is
    proved complete for every integrand without a logarithmic part.**
  * **Logarithmic witnesses in the torsion case** (`Torsion/LogWitB.lean`,
    `Torsion/CertExistsTors.lean`, standard axioms). For a curve over any constant field `C` of
    characteristic 0 with branches over an algebraically closed `K ⊇ C`, a torsion residue
    coordinate (`TorsOrd`: some `w ≠ 0` has order `m · Λ(res f dx)` along every branch,
    `Λ ∘ ψ₀ = coord_j`) yields a witness `⟨m, W, Q⟩` accepted by `witOK` (`witOK_of_tors`):
    `w = W₁/Q` with `Q` over `F` (`exists_W1`, from `exists_repr_poles`), linear descent of `W₁`
    to `F` along the exact certified branches (`exists_WF`, `fin_roots_F`, `inf_roots_F`),
    exactness of the orders and of the norm (`exact_at`, from `exact_divisor`), and a precision
    bound met by `raise_valid` (which now keeps the ramification indices). Then
    `witCheck_of_tors`, `certExists_of_tors`, and:
    * **`certExists_of_elementary`**: valid certificates exist for **every elementary
      integrand** (torsion from `curve_lift`, `liouville_C`, `curve_abel` over the algebraic
      closure of the constants of the Liouvillian extension);
    * **`decideTotal_complete_of_elementary`**: the total decision answers (`true`) for every
      elementary integrand with valid shape;
    * **`certExists_or_nonTorsion`**: in general, valid certificates exist unless some residue
      coordinate has a non-torsion residue divisor. That case is now also covered
      (`certExists_of_curve`, above).
  * **Certified integral bases exist** (`Curves/Restrict.lean`, `Torsion/IBExist1..8.lean`,
    standard axioms). `CurveData.restrict` views the curve over the certificate field `F`.
    Over `F` itself (branch systems with exact roots in `F⟦T⟧` from the certificates), Trager's
    construction is carried out: improvement at the special points while the reductions modulo
    `x − a` are dependent (`stepB`; the local index `mult_a(discⁿ det B) − n mult_a D`, a natural
    number by the Cramer bound `index_bound`, drops by one), then reduction at infinity while the
    leading terms are dependent (`stepI`; `∑ δⱼ` drops). No integral function vanishes at infinity
    (`evXY_eq_zero_of_vanish`, by norms and a degree count), which also gives `δⱼ ≥ 1` for
    `j ≥ 1`. **`exists_basis`** yields a normalized integral basis; the checks accept it
    (`basisCheckAt_complete`, `basisCheckInfS_complete`: vanishing conditions from regularity, left
    inverses from independence, `exists_leftInvCheck`), after raising the precision
    (`raise_certCheck` with transfer between branch systems). **`exists_ibCert`**: an
    `IntBasisCert` passing `ibCheck` (with `GlobalCert.G`) and `normCheck`, with monic denominator,
    exists at any certified distinct points covering the discriminant.
  * **The residue theorem** (`Torsion/ResThm1..3.lean`, standard axioms): on the line for rational
    functions with split denominator (`sum_res_eq_zero`, by peeling off roots), and on the curve
    (**`curve_res_sum`**): for `f = W(x, y)/Q(x)` the residues along complete branch systems above
    the roots of `Q` and above infinity, divided by the ramification indices, add up to `0`. The
    fibre sums are the residues of the trace `Tr W = [t] Res_Y(F, 1 + tW)` (`map_trW`).
  * **Places** (`Torsion/PlaceExist1..3.lean`): the roots `yₖ(T)` of `F(a + Tᴺ, Y)` are permuted by
    `T ↦ ζT`; the orbits are the places, with ramification the minimal period `e` (dividing `N`,
    `∑ e = n`), each root being `ρ((ζⁱT)^{N/e})` for a place series `ρ` at level `e`; residues along
    a place's roots are `N/e` times the residue along `ρ` (`res_conj_place`).
  * The exhaustive fallback `decideEnum` now also enumerates Möbius transformations
    `t = 1/(x − e)` (`CurveProb.mobT`, checked by `mobCheck`), needed so that the fibre above
    infinity can be made regular for the non-torsion certificates.
  * Tools proved for the torsion case:
    * `exists_kernel_of_ext` (`Torsion/LinDescent.lean`): linear descent of kernels from an
      extension field.
    * `raise_certCheck` (`Torsion/RaisePrec.lean`): raising the precision of branch data over
      the same field.
    * `discr_eq_resultant` (`Curves/DiscrRes.lean`): the power-basis discriminant is
      `± Res(f, f′)`, with the resultant as a product over roots, `resultant_eq_prod_eval`.
    * `res_mul_integral` (`Curves/ResIntegral.lean`): `Res(F, F_Y) · z ∈ C[x][y]` for every
      integral function `z`.
* **Completeness of the branch computations** (first pieces): `rootCheck_of_root`
  (`Torsion/RootCheckComplete.lean`) shows the root check accepts every approximation of a true
  root `ρ` to precision `ord F_Y(ρ) + prec`. `newtonT_root` / `exists_newtonT_root`
  (`Curves/NewtonT.lean`) show the truncated Newton iteration used by `puiseuxAt`, `npRec` and
  `liftRootsAt` is correct. For a simple root, `log₂ L + 3` steps of `newtonT` agree with the
  Hensel root modulo `T^L`. The proof is quadratic convergence (`newton_step`) with the exact
  semantics of the truncated arithmetic (`evalBT_getD`, `sMulT_getD`). The Newton-polygon
  recursion itself (`npRec`: termination and completeness of the branches) is not yet proved.
* **Not proved for the practical pipeline**: `decideTotal` is proved complete through its
  exhaustive certificate enumeration (above), which is a decidability proof, not a usable search.
  For the automatic pipeline `decideCurveQ` / `emitCurveQ` that computes the global data (branch
  expansions with the needed algebraic extensions, integral bases, place certificates, prime
  data), **completeness is not proved**: that
  every search succeeds for large bounds (termination of the Newton–Puiseux and integral-basis
  loops, finiteness of the extension loop, existence of good primes with split base points —
  e.g. from global base points over an extended field — and that the precision of the place data
  is raised enough for the multiplier `m_p`, which the search is now proved to find
  (`exists_autoPlaceData`)). In practice the searches are also limited by
  cost: native runs take minutes to an hour on genus-1 examples over quartic fields, the kernel
  checks of the emitted certificates take minutes and 10–16 GB, and residue coordinates whose
  divisor has a large degree `c_Γ` need tests with many rows (reducing the divisor first is not
  done).

Details of what is and is not treated in each area:

* height three: all towers of two primitives are treated except a nested primitive whose
  residues are constants but which is not a logarithm of an element of the field (`W = 2 u′/u`
  after a change of constants, or `W = u′/u + w′`; the algorithm would first normalise `t₂`);
  an exponential on top of a primitive tower (`Tower.integrateExpPrim`), two exponentials
  (`Tower.integrateExpExp`), a logarithm on top of an exponential tower
  (`Tower.integratePrimExp`) and a non-elementary primitive on top of an exponential tower
  (`Tower.integrateLiExp`) are done; as for two primitives, a primitive `t₂` over `R(x)(eˣ)`
  whose residues are constants but which is not a logarithm of an element of the field is
  not treated (the algorithm would first normalise `t₂`);
* towers of general height (here and in the three classes that follow, the theorem is about a given
  tower structure in a differential field `E` with `F n = ⊤`; Lean constructs no such structure, so
  the "kernel-checked examples" are kernel-checked certificates and decider values, applied to an
  assumed tower): **towers of any number of primitives over `ℚ(x)`** (`tₘ′ = ηₘ ∈ ℚ(x)`)
  are decided (`Tower.PrimN.PrimTower.primN_decides`, `Computable/PrimN*.lean`): the tower lives in
  one differential field `E`, each level `F m = Kc(x, t₀, …, t_{m-1})` is an intermediate field
  with a model of the codes (`CField.monomialVia`), parametric limited integration `limIntP` is
  proved sound and complete (with arbitrary constants) at every level by induction, the
  independence certificate `primCert` (each `ηₘ` has no antiderivative in `F m`) makes every
  `tₘ` transcendental with no new constants (`nd_of_primCert`), and `elemP` is sound
  (`HasElementaryIntegralIn`) and complete (from a Liouville form up to `Kc(x)`, using the new
  `Differential.poly_part_liouville`, `Liouville/PrimitivePolyPart.lean`). **Mixed towers of any
  height** of primitives `tₘ′ = ηₘ ∈ ℚ(x)` and (hyper)exponentials `tₘ′ = bₘ tₘ`, `bₘ ∈ ℚ(x)`, are
  decided too (`Tower.MixN.MixTower.mixN_decides`, `Computable/MixN*.lean`): the Risch
  differential equation `y′ + f y = A` is solved at every level (`rdeM`: `y = Y / D`, no new
  poles, top-degree recursion; at the base the weakly normalised solver `rdeRationalW`; sound and
  complete, uniqueness from `LogIndep`: no non-zero `ℚ`-combination of the exponents is a
  logarithmic derivative in `Kc(x)`, `MixNLog.lean`. `LogIndep` is certified by `logIndepCert`:
  either all exponents are derivatives in `ℚ(x)` (`derivCert`, then `deriv_eq_zero_of_add_proper_eq_logDeriv`),
  or `hermKernelCert` (`MixN.lean`, soundness `logIndep_of_hermKernelCert` in `MixNHexp.lean`):
  a relation `∑ cⱼ bⱼ = e′/e` forces a relation among the Hermite parts and integer residues;
  the relations among the Hermite numerators are computed by elimination (`KerElim.lean`), and
  the residue combinations of a relation space of dimension ≤ 2 are refuted by `nonRatVals` or the
  pair certificate `degenCertQ` (`degenCertQ_sound`); relation spaces of **any dimension** are
  refuted by factoring the squarefree denominator `s` over `ℚ` (Kronecker's method,
  `Computable/Kronecker.lean`: every factor is certified irreducible, `irredQ_sound`, via Gauss's
  lemma and uniqueness of interpolation) and checking that no non-zero combination of the residue
  polynomials is constant modulo every irreducible factor (a linear system over `ℚ`;
  `genResCert_sound`, `Computable/KronCert.lean`; example with three hyperexponentials
  `exp ∫ dx/(x² - k)`, `k = 2, 3, 5`, in `Computable/MixNExample3.lean`). `notSpanCert` (numerators over a common denominator,
  `linSolve`) certifies `ℚ`-independence; both proved sound in `MixNComplete2.lean`), limited integration handles exponential levels through their
  Laurent coefficients, and the Laurent part of a Liouville identity in an exponential extension
  is characterised by `Differential.laurent_part_liouville` (`Liouville/ExponentialLaurentPart.lean`).
  **Towers of primitives with nested data at any height** (`tₘ′ = ηₘ ∈ F m = Kc(x, t₀, …, t_{m-1})`, `ηₘ` and the integrand given by codes with coefficients in `ℚ`:
  `log x`, `log log x`, `li`-type primitives, …) are decided too
  (`Tower.NestP.NestTower.nestN_decides`, `Computable/NestP*.lean`). The key tool is **parametric**
  integration with parameters at every level, proved sound (rational parameters) and complete
  (arbitrary constant parameters) by induction on the level: parametric limited integration
  `paramLim` (`y′ = ∑ cᵢ wᵢ`; `paramLim_spec`, `NestPParamStep.lean`: Hermite reduction of every
  weight, the simple parts cancel — a linear system over the constants, solved exactly by
  `consys`/`nullBasis` — and the polynomial parts give the parametric polynomial problem
  `paramPoly`, `NestPPoly.lean`, whose degree loop calls `paramLim` one level down), and
  parametric elementary integration `paramElem` (`∑ cᵢ wᵢ` has a Liouville form over `F m`;
  `paramElem_spec`, `NestPElem.lean`): the Hermite remainders are put over their lcm `S`
  (checked squarefree, and proved always to pass), the residue test `S ∣ T(∑ cᵢ Rᵢ, S)` is linear
  in `c` (`residueTest_sum`) and becomes a constant system at level `m + 1`
  (sufficiency: `hasElementaryIntegralIn_of_residueTest`; necessity:
  `residueTest_step_primitive`), and the polynomial part is the parametric elementary polynomial
  problem `polyElem` (`NestPElemPoly.lean`: the degree loop down to degree 1, then `paramElem`
  one level down on the degree-0 equation; completeness from `poly_part_liouville`). The
  certificate `nestCert` (each `ηₘ` has no antiderivative in `F m`, read off the `paramLim`
  basis) gives transcendence and no new constants (`nd_of_nestCert`). Kernel-checked examples
  (`Computable/NestPExample.lean`, each for an assumed `NestTower` with `F n = ⊤`): `∫ dx / log x` and `∫ log log x dx` are not elementary;
  `∫ dx/(x log x)`, `∫ log log x/(x log x) dx` and `∫ (log log x + 1/log x) dx = x log log x`
  are. **Towers of exponentials with nested arguments at any height** (`tₘ = exp aₘ`,
  `aₘ ∈ F m` with coefficients in `ℚ`: `eˣ`, `exp(eˣ)`, `e^{x²}`, …) are decided as well
  (`Tower.NestM.NestMTower.nestM_decides`, `Computable/NestM*.lean`). Here the key new tool is
  the **parametric Risch differential equation** `y′ + h′ y = ∑ cᵢ wᵢ` at every level (`prde`,
  proved sound and complete over the constants by induction: `prde_spec`, `NestMRdeExpC.lean`):
  at the base a linear system after a uniform degree bound (`NestMRde0.lean`); at an exponential
  level the normal denominator bound `gcd(e, e′)` (`RDE/NestedBounds.lean`, `rde_pole_bound`),
  the special bound at `t = 0` from the structure theorem (`Z′ = u′/u` forces
  `Z = ∑ qᵢ aᵢ + κ`, `exp_structure`, `Liouville/ExpLogDerivStructure.lean`; `pld_spec`), the
  degree bound with the balanced case through values at infinity (`RDE/ValInf.lean`, `pe_Nb`),
  the top-down coefficient loop calling `prde` one level down (`NestMRdeLoop.lean`,
  `rdeLoop_stage`) and a final constant system (`peOut_complete`). Parametric limited
  integration (`paramLimM_spec`, `NestMLim.lean`) splits every weight as
  `g′ + r/s + L/tᵏ` (`exp_weight_decomp`), cancels the normal simple parts
  (`deriv_eq_laurent_add_sum_proper`, `Liouville/ExpProperSum.lean`) and solves the Laurent
  coefficients with the same loop (`A = 1`, `B = -S a′`; the constant coefficient by `paramLimM`
  one level down). Parametric elementary integration (`paramElemM_spec`, `NestMElem.lean`): the
  residue test over the lcm of the simple parts (necessity `residueTest_step_exponential`,
  sufficiency `hasElementaryIntegralIn_of_residueTest` with `θ = t`), and a coefficient loop
  (`elemLoop_stage`) requiring a solvable Risch equation `y′ + (j - S) a′ y = Pⱼ` for each Laurent
  coefficient `j ≠ S` and an elementary integral one level down for `P_S` (necessity:
  `exp_liouville_split`, from `laurent_part_liouville` and `laurent_coeff_eqs`). The certificate
  `expCertM` gives transcendence of every `exp aₘ` (`tr_of_expCert`).
* **mixed towers of logarithms and exponentials with nested data** (`Computable/NestX*.lean`,
  decision theorem `nestX_decides` in `NestXDecide.lean`): the Risch equations arising in such
  towers have coefficients `f = h′ + ∑ cⱼ wⱼ′/wⱼ` (constant `cⱼ`), a class closed under the
  recursion (`FRep`). The structure theorem `mix_structure` (`NestXStructure.lean`: `Z′ = ∑ cₖ uₖ′/uₖ`
  forces `Z` to be a constant combination of the `tᵢ` (logarithms) and `aᵢ` (exponentials)) gives
  the logarithmic-derivative bound `pldX` (`pldX_spec`) and certificate soundness
  (`mixHyp_succ`, `NestXCert.lean`). Normal denominators `gcd(e, e′)·Lᴺ` come from the residue
  bound `rde_log_denominator` (`RDE/LogBounds.lean`: a pole of `y` beyond that of `g` has order
  `k = ∑ cⱼ ordₚ wⱼ`, bounded by `logBound` via rational recognition `ratVal_spec`); the special
  bound at `t` (`rde_special_bound_reg_R`/`_pole_R`) and the degree bounds use `pldX` at exponential
  levels and limited integration (`limN`, with `η` not a derivative) at logarithmic levels, where
  the balanced case recurses on `f = h₁ vₘ′/vₘ + h₀′ + ∑ cⱼ lc(wⱼ)′/lc(wⱼ)`. Proofs:
  `prde0X_spec` (`NestXRde0.lean`), `prdeExpX_spec` (`NestXRdeE*.lean`), `prdePrimX_spec`
  (`NestXRdeP*.lean`), `expLimStepX_spec`/`expElemStepX_spec` (`NestXLimE.lean`,
  `NestXElemE.lean`), `primLimStep_spec`/`primElemStep_spec` (`NestXLimP.lean`,
  `NestXElemP.lean`), assembled by simultaneous induction (`xspecs`);
* hyperexponentials `t′ = η t` whose `η` has simple poles are done at height two
  (`Tower.integrateHyperexpW`) and inside two height-three towers (`hexpPrim`, `primHexp`). For a general hyperexponential `t₂` over a primitive
  `t₁`, the RDE (`Tower.rdePrimW`) and the negative theorems for the Laurent part and the residue
  test (`CPoly.not_elementary_hexpPrimLaurent`, `CPoly.not_elementary_hexpPrimResidue`) are
  proved, and the whole tower is decided by `Tower.integrateHexpPrim` (the term `c₀ η` left by
  Liouville's exponential step is absorbed as one more logarithmic term `(c₀ η x) x′/x` of the
  primitive step; kernel-checked examples in `Computable/IntegrateHexpPrimExample.lean`:
  `∫ exp (arctan x) log x dx` is not elementary, `∫ exp (arctan x) (1/x + log x/(x²+1)) dx` is).
  A logarithm over a general hyperexponential (`t₂ = log U`, `U ∈ R(x)(t₁)`, `t₁′ = η t₁`) is
  decided by `Tower.integratePrimHexp` (`Computable/IntegratePrimHexp.lean`; examples in
  `Computable/IntegratePrimHexpExample.lean`); a non-elementary primitive over it by
  `Tower.integrateLiHexp` (`Computable/IntegrateLiHexp.lean`); an exponential `exp a(x)` over it by
  `Tower.integrateExpHexp` (`Computable/IntegrateExpHexp.lean`; the Risch differential equation
  over `R(x)(t₁)` with coefficients `g + z η`, `Computable/RDEHexp.lean`, is solved by the weakly
  normalised solver; independence certificate `CPoly.hexpExpIndep`, `Computable/HexpExpIndep.lean`).
  Two general hyperexponentials are decided by `Tower.integrateHexpHexp`
  (`Computable/IntegrateHexpHexp.lean`; RDE with rational coefficient `Computable/RDEHexp2.lean`,
  residue annihilators computed by `findMu`; independence certificate
  `CPoly.hexpHexpIndepFull`, `Computable/HexpHexpIndep.lean` and `HexpHexpIndep2.lean`: the
  coprime-denominator certificate, or — for shared poles — the Hermite-part certificate
  `hexpHexpComb`: `zη₁ + cη₂ = e′/e` forces `z η₁ᴴ + c η₂ᴴ = 0`, which is impossible, or fixes
  `z/c` and then requires `k η₁ + η₂` to have only rational residues. The remaining **degenerate pairs** — both `ηᵢ`
  with only simple poles and no polynomial part, sharing poles — are certified by `CPoly.hexpDegen`
  (`Computable/HexpDegenerate.lean`, soundness `CPoly.hexpDegen_hom` in
  `HexpDegenerateSpec.lean`): over a common squarefree denominator `s` the residue polynomials
  `ρᵢ` are computed; `z η₁ + c η₂ = e′/e` forces `λ ρ₁ + ρ₂` (`λ = z/c`) to take only rational
  values modulo the primes of `s` over any constant field (`Differential.residue_int_of_logDeriv`);
  a verified polynomial identity `D(Λ) ρ₁ ≡ ∑ gⱼ(Λ) (Λ ρ₁ + ρ₂)ʲ (mod s)` (found by
  fraction-free elimination over `ℚ[Λ]`, checked coefficientwise) confines `λ` to the rational
  roots of `D`, each of which is refuted by a non-rational residue value. The combined
  certificate is `CPoly.hexpHexpIndepAll`, used by `Tower.integrateHexpHexp`; kernel-checked
  example with `η₁ = 6/(x³-2)`, `η₂ = 6x/(x³-2)` in
  `Computable/IntegrateHexpDegenerateExample.lean`. `hexpDegen` also accepts the **head
  certificate** `Kron.genResCertHead s [ρ₂, ρ₁]` (`Computable/KronHead.lean`): `s` is factored by
  Kronecker's method and every null-space vector of the non-constant remainder coefficients of
  `ρ₂, ρ₁` modulo the factors must have first entry `0`. This check is **proved exact**. It is
  sound (`genResCertHead_sound`), and when it fails `degenPair_relation`
  (`Computable/HexpDegenerateComplete.lean`) builds integers `c ≠ 0`, `z`, `n_P` and the explicit
  solution `y = ∏_P P^(-n_P)` of `y′ + (c η₂ + z η₁) y = 0`. So, for simple-pole data over `ℚ`
  with rational residue polynomials, the head certificate holds exactly when `η₂` is independent
  of `η₁` modulo logarithmic derivatives. Its exactness relies on the completeness of Kronecker's
  factorisation (`Computable/KronComplete.lean`), which is also proved: `noFactor_complete`,
  `irredQ_complete`, `findFactor_complete` via Gauss's lemma and uniqueness of interpolation, and
  `factorQ_spec` (with enough fuel `factorQ` returns certified irreducible factors whose product is
  the input up to a non-zero constant). Over `ℚ` the unverified preprocessing is
  also proved always to succeed (`Computable/HexpDegenerateDecide.lean`: `lcmSq_spec`,
  `resPoly_spec`, `toRatL_ratQ`, `squarefreeCheck_complete'`). The end-to-end
  `hexpDegen_complete` then states: if `hexpDegen` fails, the simple-pole parts of `η₁` and `η₂`
  satisfy an explicit relation `y′ + (c r₂/s₂ + z r₁/s₁) y = 0` with `c ≠ 0` and `y ≠ 0`. So
  `hexpDegen` decides degenerate pairs over `ℚ` exactly. The whole certificate is also exact over
  `ℚ`: `hexpHexpIndepAll_iff` (`Computable/HexpHexpComplete.lean`) proves that `hexpHexpIndepAll`
  holds **iff** `y′ + (c η₂ + z η₁) y = 0` has only the zero solution for all integers `c ≠ 0`,
  `z`. That is, the precondition `hind` of `integrateHexpHexp_decides` is exactly the condition
  that `t₂` is a new hyperexponential over `ℚ(x)(t₁)`. Its completeness half,
  `hexpHexpIndepAll_complete`, covers the remaining failure of the Hermite-part branch: there
  `k η₁ᴴ + η₂ᴴ = 0` and every residue of the reduced `k η₁ + η₂` is rational. A residue-matching
  lemma (`residue_match`) and `ratResidue_logDeriv` then build `y`. The older identity-based `degenCertQ` is kept as a fast path.) An
  exponential with `t₁`-dependent argument over a
  general hyperexponential is decided by `Tower.integrateExpArgHexp`; its special-denominator bound
  (`Computable/HexpSpecialBound.lean`) is complete without any heuristic: if `z a₀′ - r η` is a
  logarithmic derivative then the Hermite part of `η` satisfies `r ηᴴ = z a₀′`
  (`deriv_eq_zero_of_add_proper_eq_logDeriv`, `RDE/LogDerivRigid.lean`), which determines `r`
  or, when `ηᴴ = 0`, is excluded by the monomial certificate. `x^α` with `α ∈ ℚ` is algebraic (not a monomial);
* **change of variables** (`Elementary/Rescale.lean`): `hasElementaryIntegral_rescale_iff` — `∫ f`
  is elementary for `∂` iff `∫ φ f` is for `φ∂` (`φ ≠ 0`; logarithms, exponentials and algebraic
  elements are preserved by rescaling the derivation);
* **genus zero** (`Algebraic/Genus0.lean`): `genus0_elementary` — in `Kc(x, y)`, `y² = ax² + bx + c`
  (`b² ≠ 4ac`, `√a ∈ Kc`), **every** element has an elementary integral (Euler's substitution
  `t = y − √a x` makes the field `Kc(t)`; rescaling by `1/t′` and rational integrability), e.g.
  `∫ dx/√(x²+1)` (`asinh_elementary`); `genus0_elementary_root` — the same when the quadratic has a
  root in `Kc` (`t = y/(x − e)`), e.g. `∫ dx/√(1−x²)` (`arcsin_elementary`), both via
  `hasElementaryIntegral_of_generated` (a function field generated over the constants by one
  non-constant element is elementary-integrable throughout); and in general
  `genus0_elementary_gen` — **every** element of `Kc(x, √(ax²+bx+c))` (`a ≠ 0`, `b² ≠ 4ac`) has an
  elementary integral, with no condition on `a` or the roots (`√a` is adjoined:
  `Elementary/SqrtExt.lean`), e.g. `∫ dx/√(3−2x²)`.
* **arbitrary elliptic models via change of variables**: `ellDecideCubic`
  (`Algebraic/EllCubic.lean`) for any squarefree cubic `y² = λx³ + μx² + νx + ρ` over `ℚ` (the
  substitution `X = λk²x`, `Z = λk³y` to an integral Weierstrass curve, with the derivation rescaled
  by `1/(λk²)`), and `ellDecideQuartic` (`Algebraic/EllQuartic.lean`) for quartics `y² = q(x)` with a
  rational root `e` (`t = 1/(x − e)`, `Y = y t²`, derivation rescaled by `−1/t²`); both with proved
  specs (`…_spec`: every answer correct) and kernel-checked examples: `∫ dx/√(4x³−4)` and
  `∫ dx/√(x⁴−1)` not elementary, `∫ x dx/√(x⁴−1)` elementary. The general front end
  `ellDecideAny` (`Algebraic/EllGenTw.lean`, used by both) also routes residues at points with
  irrational `y` (one class `d·ℚ²`) to `ellDecideTw` (`ellDecideGenTw_spec`), so e.g.
  `∫ dx/((x−2)√(x⁴−1))` (residue at `(2, √15)`) is decided;
* **mixed towers over a genus-zero base** (`Algebraic/Genus0Tower.lean`): after Euler's
  substitution and rescaling, a tower of logarithms/exponentials over `Kc(x, √(quadratic))` is a
  transcendental tower over `Kc(t)` with `t′ = 1`, decided by `nestX_decides`; e.g.
  `∫ log(x + √(x²+1))/x dx` (`∫ asinh(x)/x`) is **not elementary**
  (`asinh_div_x_not_elementary`). **Automated** (`Algebraic/Genus0Auto.lean`,
  `Genus0AutoSq.lean`): towers are given by *input codes* over `Kc(x, y)` (level `0`: `u(x) + v(x)y`);
  the translation `tr` substitutes a rational parametrisation `x = P(t)/Q(t)`, `y = R(t)/S(t)`
  (homogenised substitution, `evN_tr`: semantically exact), logarithmic levels become
  `.prim (ρ · tr η)` with `ρ = 1/t′`, exponential levels keep their argument; `genus0_decides`: with
  `certX` on the translated tower, `∫ A` is elementary iff `elemNX` answers `true` on `ρ · tr A`.
  `genus0_sq_decides` instantiates Euler's substitution `t = y − s x` for any
  `y² = s²x² + bx + c` (`b² ≠ 4s²c`; `euler_sq`). Examples (`Algebraic/Genus0AutoExample.lean`,
  all computed and kernel-checked): `∫ asinh(x)/x` not elementary, `∫ asinh x` elementary.
  `genus0_root_decides` (`Algebraic/Genus0AutoRoot.lean`, `euler_root`) covers every
  `y² = (x − e)(Ax + k)` (`Ae + k ≠ 0`) through `t = y/(x − e)`, whatever the leading coefficient;
  examples (`Algebraic/Genus0AutoRootExample.lean`): `∫ log x/√(2x²−2)` not elementary,
  `∫ x log x/√(2x²−2)` elementary. More generally `genus0_pt_decides`
  (`Algebraic/Genus0AutoPt.lean`, `euler_pt`): any conic `y² = q(x)` with a rational point
  `(x₀, y₀)` (`t = (y − y₀)/(x − x₀)`); e.g. (`Genus0AutoPtExample.lean`) `∫ log x/√(3x²+1)` not
  elementary, `∫ x log x/√(3x²+1)` elementary. (Conics without rational points, e.g. `y² = −x² − 1`, are handled instead as base curves of the
  mixed-tower decision, `Mixed/ConicExamples`.)
* the algebraic case (Trager, Bronstein) — **started, partial**:
  `Differential.hyp_decides` (`Algebraic/HypDecide.lean`) decides `∫ B(x) dx / √p(x)` for every
  polynomial `B ∈ ℚ[x]` and every squarefree `p ∈ ℚ[x]` of odd degree, in any differential field
  `E = Kc(x)(y)`, `y² = p(x)`, with constants `Kc`. The reduction `hypRed` (computable,
  `Algebraic/HypRed.lean`) writes `B = C′p + Cp′/2 + B₀`, `deg B₀ ≤ deg p − 2` (so
  `∫ B/y = C y + ∫ B₀/y`, `hyp_antiderivative`); `∫ B₀/y` is elementary iff `B₀ = 0`
  (`hyp_core`, `Algebraic/HypCore.lean`: from the `y`-component of a Liouville identity with
  `ℚ`-independent constants (`logSum_qindep`, `Algebraic/QIndep.lean`), the logarithmic terms have
  at most simple poles whose residues `∓mᵢ√p` must cancel, so every norm `aᵢ² − bᵢ²p` divides `p`,
  which by parity kills the logarithmic part; then `2B₀ = 2pe′ + p′e` has only `e = 0`). Kernel
  examples (`Algebraic/HypExample.lean`): `∫ dx/√(x³+1)`, `∫ x dx/√(x³+1)` not elementary,
  `∫ 3x²/(2√(x³+1)) dx = √(x³+1)`. **Finite poles** (`Algebraic/HypCert.lean`):
  `hyp_decides_cert` decides `∫ A(x)/(D(x)√p(x)) dx` whenever the Hermite reduction absorbs all
  finite poles, `A/(Dy) = (W/V·y)′ + B₀/y` (a polynomial identity checked by the kernel; found by
  the linear-algebra solver `hypCertSolve`): elementary iff `B₀ = 0`. `hypCertDecide` returns
  `some b` (proved correct, `hypCertDecide_spec`) or `none` when a genuine simple-pole
  (logarithmic) part remains. Examples: `∫ (x³−2)/(2x²√(x³+1)) = √(x³+1)/x`,
  `∫ (x³+2x²−2)/(2x²√(x³+1))` not elementary. **Completeness** (`Algebraic/HypCertComplete.lean`,
  `hypCertDecide_decides`, any odd degree, any genus): if `D` splits over `ℚ` and all its roots
  are branch points (roots of `p`), the Hermite decomposition has no logarithmic part, and
  `hypCertDecide` always answers; more generally (`hypCertDecide_decides_of_decomp`, any `D`) it
  answers whenever a residue-free Hermite decomposition `A/(Dy) = (W/D·y)′ + B₀/y` exists, i.e. it
  is complete on its whole domain. Genus-2 examples (`Algebraic/HypGenus2Example.lean`):
  `∫ dx/(x²√(x⁵−x))` not elementary, `∫ (3x⁴+1)/(2x√(x⁵−x)) dx = √(x⁵−x)/x`. **Logarithmic parts, elementary direction**
  (`Algebraic/HypLog.lean`): `hyp_log_cert` certifies `∫ A/(Dy) = (W/V)y + (1/K) log((a+by)/d)`
  from two kernel-checkable polynomial identities; example `∫ dx/(x√(x³+1)) = ⅓ log((y−1)²/x³)`.
  **Automatic certificate search, any genus** (`Algebraic/HypLogSearch.lean`). This applies when
  the poles are at rational non-branch points (so the residues `rᵢ` are rational). For
  `K = n·lcm(den rᵢ)`, `n = 1, 2, …`, `hypLogFind` looks for `u = (a + by)/d` with divisor
  `K Σ rᵢ([Pᵢ] − [P̄ᵢ])`. It lifts `y` to a square root `V` of `p` modulo `U = ∏(x−αᵢ)^{2|Krᵢ|}`
  (Lagrange, then Newton), solves `U ∣ a + bV` by a null space over the Riemann–Roch basis, and
  then solves linearly for the Hermite part `W`. Every candidate is re-checked against
  `hyp_log_cert` (`hypLogElem_sound`). `hypDecideLog` combines this with `hypCertDecide`
  (`hypDecideLog_spec`: every answer is correct). A `true` answer here proves elementarity. The
  opposite case — no `n` works, so the answer should be "not elementary" — needs a bound on
  torsion in the Jacobian; for genus ≥ 2 this is proved by hand-supplied certificates (see
  `Jacobian/`, "Not done") but not yet automated. Examples
  (`Algebraic/HypLogSearchExample.lean`, `decide +kernel`): `∫ dx/(x√(x⁵+1))` is elementary
  (genus 2: `(0,1)` has order 5 in the Jacobian, `u = (y − 1 − x⁵/2)/x⁵`), and so is
  `∫ dx/(x√(x³+1))`. **Galois orbits of poles** (`hypLogFindOrb`): for each irreducible factor
  `f` of `D` with a rational residue `z`, the poles are `(α, g(α))` with
  `g = A (z D′)⁻¹ mod f`. The square root `V` is lifted by CRT and Newton modulo `∏ f^{2|n|}`,
  and the rest of the search is unchanged, with the same `hyp_log_cert` check
  (`hypLogElemOrb_sound`). `hypDecideAllLog` combines everything (`hypDecideAllLog_spec`).
  Example: `∫ (3x⁵+4) dx/((x⁵−2)√(x⁵+x²−2))` is elementary (genus 2; the five poles over `x⁵ = 2`
  form the divisor of `(y − x)/(y + x)`).
  **Logarithmic parts on elliptic curves, non-elementary direction**
  (`Algebraic/EllDecide.lean`): `ell_torsion_of_elementary` — for `y² = x³ + ax² + bx + c`
  (`a, b, c ∈ ℤ`, squarefree), rational points `Pᵢ = (αᵢ, βᵢ)`, `βᵢ ≠ 0`, `zᵢ ∈ ℤ`, `D ≥ 1`: if
  `∫ (B(x) + Σ (zᵢ/D) βᵢ/(x − αᵢ)) / y dx` is elementary then `Σ zᵢ Pᵢ` has finite order in
  Mathlib's `E(ℚ)`. Ingredients built here: residues of the Liouville logarithms at `x = αᵢ`
  (`Algebraic/EllResidue.lean`, `EllGlue.lean`, `EllShape.lean`), the coordinate ring is a Dedekind
  domain (`Elliptic/Dedekind.lean`), Abel's theorem in the form "a norm `a² − b²p` whose zeros are
  the `(αᵢ, ±βᵢ)` gives `2 Σ mᵢ Pᵢ = 0`" via Mathlib's `toClass` (`Elliptic/Abel.lean`), transport
  `E(ℚ) → E(C)` (`Elliptic/Transport.lean`), and **Nagell–Lutz** (`Elliptic/NL*.lean`, new: torsion
  points are integral, `y² | disc`) with a kernel-checkable torsion test (`EllNL.torsionTest`,
  `torsionTest_spec`). Example (`Algebraic/EllExample.lean`): `∫ 5 dx / ((x−3)√(x³−2))` is not
  elementary, since `2·(3,5) = (129/100, −383/1000)` is non-integral.
  **Removing a logarithmic part** (`Algebraic/EllLog.lean`): `ell_log_reduce` — if
  `G = c·M/N + R` for `u = a + by` (`N = a² − b²p`, `M = 2p(ab′ − a′b) + abp′`, a polynomial
  identity) then `∫ G/y` is elementary iff `∫ R/y` is (since `u′/u = N′/(2N) + M/(2Ny)`).
  **The decision procedure** (`Algebraic/EllAlgo.lean`): `EllAlgo.ellDecide a b c B pts D fuel`
  for `(B(x) + Σ (zᵢ/D) βᵢ/(x − αᵢ)) / √(x³ + ax² + bx + c)` with rational points: the
  Nagell–Lutz torsion test on `S = Σ zᵢPᵢ`; if `S` has infinite order, *not elementary*; if `nS = 0`,
  an untrusted linear solve (`ellSolve`: Hensel-lifted local expansions of `y`, `nullBasis`) for
  `u = A + By` vanishing to order `n|zᵢ|` at `(αᵢ, sign(zᵢ)βᵢ)`, the kernel check of
  `G = (1/(nD)) M/N + R`, and `hypRed` on `R`. `ellDecide_spec`: every answer `some b` is correct
  (the whole procedure runs inside `decide +kernel`, ~3 s). Examples
  (`Algebraic/EllAlgoExample.lean`, `Algebraic/EllExample.lean`): `∫ (x³+1)/(x√(x³+1))` and
  `∫ (x+1)/((x−2)√(x³+1))` elementary; `∫ 3/((x−2)√(x³+1))`, `∫ (3/(x−2) − 1/x)/√(x³+1)`
  (torsion divisor, but an elliptic remainder) and `∫ (5/(x−3) + x)/√(x³−2)` (non-torsion) not
  elementary. **Completeness** (`Algebraic/EllComplete.lean`, `ellDecide_decides`): on valid input
  with `EllNL.fuelBound a b c` fuel, `ellDecide` returns `some b` and `b` is the truth — a proved
  decision procedure for this class. Ingredients: an explicit fuel bound for the torsion test
  (`Elliptic/NLFuel.lean`: undecided multiples are distinct integral points in a box; squarefree ⇒
  `disc ≠ 0`), the semantics of the solver (`Algebraic/EllSolve.lean`: Hensel lift, column
  blocks ⇔ local vanishing), existence of `u` over `ℚ` (`Algebraic/EllExist.lean`: `Point.toClass`
  injective ⇒ `∏ ⟨x−αᵢ, y−yᵢ⟩^{mᵢ}` principal; evaluation `x ↦ α + t`, `y ↦ Y(t)` into `ℚ[t]/(tᵐ)`;
  conjugation `y ↦ −y` bounds the norm, hence the degrees), `nullBasis` completeness, and "every
  non-zero solution is a valid certificate" (`Algebraic/EllCertValid.lean`: the norm is
  `λ ∏ (x−αᵢ)^{mᵢ}`, and `M ≡ mᵢ yᵢ (x−αᵢ)^{mᵢ−1} N₁` gives the residues). **General integrands**
  (`Algebraic/EllGen.lean`): `ellDecideGen a b c A D fuel` for `∫ A(x) / (D(x) √p(x)) dx` — an
  untrusted Hermite reduction (`V = D`) to `(W/D · y)′ + (B₀ + Σ c_α/(x − α))/y` over the rational
  roots of `D`, residues `c_α = (z/D′)√p(α)` with `√p(α) ∈ ℚ`, a kernel-checked identity, then
  `ellDecide`; `ellDecideGen_spec`: every answer is correct. **Completeness**
  (`Algebraic/EllGenComplete.lean`, `ellDecideGen_decides`): if `D` splits over `ℚ` and `p(α)` is
  a rational square at every root `α` of `D` off the branch points, `ellDecideGen` with
  `fuelBound` fuel always answers. The ingredients are the Hermite decomposition on `y² = p`
  (`Algebraic/HermiteExist.lean`: existence in any differential field with split `D`;
  `Algebraic/HermitePoly.lean`: its polynomial form over `ℚ(x)`; `Algebraic/HermiteBound.lean`:
  `deg W ≤ max(deg A, deg D)`, so it fits the solver's budget; `Algebraic/HermiteUnique.lean`:
  uniqueness via pole orders), a basis vector of the solver's null space with non-zero head, and
  the fact that any solver output passes the kernel check. `Algebraic/EllGenCompleteTw.lean`,
  `ellDecideAny_decides`: if the values `p(α)` all lie in one class `d₀·ℚ²`, the dispatcher
  `ellDecideAny` answers with the explicit fuel `fuelAny` (the maximum of the twists' bounds over
  the rational roots of `D`). The completeness carries over to arbitrary cubics
  (`Algebraic/EllCubicComplete.lean`, `ellDecideCubic_decides`: the normalization always succeeds
  and preserves the square class of `p(α)`) and to quartics with a rational root
  (`Algebraic/EllQuarticComplete.lean`, `ellDecideQuartic_decides`: reversal preserves
  squarefreeness and splitting, `sepCheck` is complete; the pole at `t = 0` — the points at
  infinity — requires the leading coefficient in the same class when `deg A ≥ 1`). Examples (`Algebraic/EllGenExample.lean`): `∫ (x³−6x²−2)/(2(x−2)²√(x³+1))` elementary,
  `∫ 1/((x−2)²√(x³+1))` not. **Residues at points with irrational `y`** (quadratic twists,
  `Elliptic/Scale.lean`, `Elliptic/Twist.lean`, `Algebraic/EllTwist.lean`,
  `Algebraic/EllAlgoTw.lean`): for points `(αᵢ, γᵢ√d)` (`dγᵢ² = p(αᵢ)`), over any constant field
  (`√d` is adjoined to the elementary extension when needed: `Elementary/SqrtExt.lean`,
  `exists_sqrt_ext`), `ell_torsion_twist` (elementary ⇒ `∑ zᵢ (dαᵢ, d²γᵢ)` torsion on
  the twist `Y² = X³ + adX² + bd²X + cd³`; transport `E^d(ℚ) → E(C)` by base change and the
  scaling isomorphism `(x, y) ↦ (u²x, u³y)`, proved additive), `ell_log_reduce_twist`
  (`u = A + √d B y`), and the decision procedure `ellDecideTw` with `ellDecideTw_spec` (every answer
  correct) and completeness (`Algebraic/EllCompleteTw.lean`, `ellDecideTw_decides`: with the twist's
  `fuelBound` it always answers; the existence of `u` is transported from the twist by `X = dx`,
  using uniqueness of Hensel lifts). Examples (`Algebraic/EllTwistExample.lean`):
  `∫ 2/(x√(x³+2))` elementary (twist point `(0, 4)` on `Y² = X³ + 16` has order 3),
  `∫ 1/((x−2)√(x³−1))` not (twist point `(14, 49)` on `Y² = X³ − 343`). **Residues in two quadratic classes**
  (`Algebraic/EllMixed.lean`, `Algebraic/EllAlgoMix.lean`): `ell_torsion_mixed` — if the integral
  with residues at points `(αᵢ, γᵢ√d₁)` and `(αᵢ, γᵢ√d₂)` (`d₁d₂` not a square) is elementary, the
  class-`d₂` divisor is torsion on the twist by `d₂` (a `ℚ`-linear functional on the constants with
  `λ(√d₂) = 1`, `λ(√d₁) = 0` turns the residue relations into integer weights for the
  per-logarithm Abel relations `ell_abel_log`); `ellDecideMix` certifies the class `d₂` by its
  torsion certificate, folds the polynomial remainder into `B` (`ell_log_reduce_twist'_add`) and
  decides the rest with `ellDecideTw`; `ellDecideMix_spec` (every answer correct) and
  `ellDecideMix_decides` (with the two twists' fuel bounds it always answers). Examples
  (`Algebraic/EllMixExample.lean`): `∫ (2 + 4/x − 12/(x+4))/√(x³+16)` elementary,
  `∫ (4/x − 12/(x+4))/√(x³+16)` and `∫ (3/(x−2) + 2/(x−1))/√(x³+1)` not. General integrands
  (`Algebraic/EllGenMix.lean`, `Algebraic/EllGenMixComplete.lean`): `residuePtsMix` splits the
  Hermite residues into the class of the first one and the rest; the dispatcher `ellDecideAll`
  (rational residues, one twist class, two classes) is correct (`ellDecideAll_spec`) and complete
  whenever the values `p(α)` at the roots of the split denominator lie in at most two quadratic
  classes (`ellDecideAll_decides`, fuel `fuelAny`); `ellDecideCubic`/`ellDecideQuartic` now use it
  (their decision theorems allow two classes). **Any number of classes — the elliptic case with
  split denominator is decided** (`Algebraic/EllMulti.lean`, `EllAlgoMulti.lean`, `EllGenMulti.lean`,
  `EllGenMultiComplete.lean`): square roots of distinct square classes are `ℚ`-linearly
  independent (`SqrtIndep.sqrt_indep`, `Elementary/SqrtIndep.lean`: the compositum of the
  quadratic fields is Galois over `ℚ` and its automorphisms separate the classes), so
  `ell_torsion_multi` makes every class's divisor torsion on its twist; `ellDecideMulti` folds the
  certificates of all classes but one into `B`; `groupCls` groups the Hermite residues by class.
  **`ellDecideEll_decides`**: for `y² = x³ + ax² + bx + c` squarefree and any `A, D ∈ ℚ[x]` with
  `D` split over `ℚ`, `ellDecideEll` (fuel `fuelAny`) answers, and its answer is the truth — no
  condition on the residues. `ellDecideCubic`/`ellDecideQuartic` use it, so their decision
  theorems (`ellDecideCubic_decides`, `ellDecideQuartic_decides`) need only a split denominator.
  Example (`Algebraic/EllMultiExample.lean`): `∫ dx/((x³+3x²−4x)√(x³+16))` (three classes) not
  elementary. **Non-split denominators, rational residues on Galois orbits**
  (`Algebraic/EllOrbit.lean`): take an irreducible factor `f` of `D` whose poles `(α, g(α))`
  (`f ∣ p − g²`) carry a rational residue `z`. Subtracting `z · d log((y − g)/(y + g))`
  (`orbit_logDeriv`: `= (p′g − 2g′p)/((p − g²) y)`) moves those residues to the roots of
  `(p − g²)/f`, which has lower degree. This is Cantor reduction in the Jacobian. `ellDecideOrbit`
  iterates it until the denominator splits, then calls `ellDecideEll`. The steps come from an
  untrusted search (Kronecker factors, modular inverses, a rational square root of
  `T²/(f′²p) mod f`), and each is checked by a polynomial identity (`stepOk`).
  `ellDecideOrbit_spec` proves that every answer is correct. **Completeness for quadratic
  and cubic orbits** (`Algebraic/EllOrbitComplete.lean`): for the class `OrbCls` — every
  non-linear irreducible factor of `D` is a simple quadratic or cubic, prime to `p` and `A`, with
  a rational residue
  (`f ∣ A² − z²D′²p`) — `ellDecideOrbitAuto_decides` proves that `ellDecideOrbitAuto` always
  answers, correctly. The proof goes through: `orbitStep_spec` (every Cantor step succeeds and
  passes its check; `h = (p − g²)/f` has degree ≤ 1); `orbCls_step` (the class is preserved,
  with one non-linear factor fewer);
  `factorQ_natDegree_le`; `orbitSearch_complete` (the reduction ends with a split denominator);
  then `ellDecideEll_decides`. Examples (`Algebraic/EllOrbitExample.lean`, `decide +kernel` in about 5 s):
  `∫ −2 dx/((x²+1)√(x³+x−1))` is not elementary (its residues move to the non-torsion point
  `(1,1)`), and `∫ (x³−x+2) dx/((x²+1)(x−1)√(x³+x−1))` is elementary. **Quartics with a square leading coefficient** (no rational root needed;
  `Algebraic/EllQuarticSq.lean`): the points at infinity are rational; the model change
  `X = y − s x² − (a/2s) x − β`, `W = (4s x + a/s) X − c′` gives `W² = P(X)` (cubic, proved
  generically: `W² − P(X) = 8sX (y² − q(x))`), `Kc(x, y) = Kc(X, W)` (via `hypField`), `X′ ≠ 0`
  (else `q` would be a square); after rescaling by `1/X′` the integrand is split as
  `R₁(X) + R₂(X) W` by an untrusted computation in `ℚ(X)[W]` checked by the kernel in
  `ℚ[x][y]/(y² − q)`; the rational part is elementary and `R₂ P / W` goes to `ellDecideCubic`.
  `ellDecideQuarticSq_spec`: every answer is correct (completeness not yet proved). Examples
  (`Algebraic/EllQuarticSqExample.lean`): `∫ dx/√(x⁴+1)` not elementary, `∫ x dx/√(x⁴+1)` and
  `∫ dx/(x√(x⁴+1))` elementary. **Quartics with any rational point** `(x₀, y₀)`, `y₀ ≠ 0`
  (`Algebraic/EllQuarticPt.lean`, `ellDecideQuarticPt_spec`): `t = 1/(x − x₀)`, `Y = y t²` give a
  quartic with square leading coefficient `y₀²`, then `ellDecideQuarticSq`; e.g.
  `∫ dx/√(2x⁴+1)` not elementary, `∫ x dx/√(2x⁴+1)` elementary. Not covered by these
  elliptic procedures (the general ones in the status table cover most of this list): residues at
  non-rational points or with non-rational residues (points over number fields, Mordell–Weil
  torsion over number fields), genus ≥ 2 (Jacobian torsion); even-degree `p`
  (logarithmic parts on the curve: deciding them requires the torsion test for divisors in the
  Jacobian — Riemann–Roch spaces and torsion bounds, absent from Mathlib), general algebraic
  function fields (integral bases, Trager's Hermite reduction), and mixed algebraic–transcendental
  towers (Bronstein);
* antiderivatives: proved identities `Tower.integratePrimData_antiderivative`,
  `Tower.integrateExp_antiderivative`, `Tower.integrateHyperexp_antiderivative`,
  `Tower.integrateHyperexpW_antiderivative`,
  `CPoly.prim2Loop_antiderivative`, `Tower.integratePrim2_antiderivative`,
  `Tower.integrateNestedLog_antiderivative`, `Tower.integrateExpPrim_antiderivative`,
  `Tower.integrateExpExp_antiderivative`, `Tower.integratePrimExp_antiderivative` (height three:
  `A / D = (gn / gd + W)′ + ρ + rem / s`) give the closed-form part explicitly; the logarithmic part is
  left as a sum over the roots of `s` (not expanded into a term language).

The only ingredient that may ever be assumed rather than proved is the correctness of a
zero-equivalence oracle for constants (`Computable/ZeroOracle.lean`); nothing currently uses it.

## Audit and differential testing

* `python3 scripts/audit/audit.py`, on a built tree: scans the sources for `sorry`,
  `native_decide`, axiom declarations, `@[implemented_by]`, `@[extern]`, `unsafe`, `partial` and
  `opaque` (places listed in `scripts/audit/known.txt` are reported as known), then computes in Lean,
  in one pass, the axioms of every theorem and definition of the library and of the headline
  theorems (the README status table and `scripts/audit/headline-extra.txt`). It fails on any axiom
  beyond `propext`, `Classical.choice`, `Quot.sound`, except `RTB.Schanuel.schanuel` in
  the modules of `schanuelModules` (`scripts/audit/Axioms.lean`: `Transcendence/*` and 15 modules of
  `Mixed/`, `SchanuelReal`, `RealModel`, `RealModelTrig`, `LWCheck`, `LWCheckG`, `LWCheckDep`,
  `LogConstRw`, `LamTower2`, `LamTowerN`, `MuTransc`, `AffineVar`, `ShiftRead`, `TrigShiftReal`,
  `MuFreshReal257`, `HypRealModel228`). The exception is per module: the audit does not test that the dependent
  declarations are theorems. There is no GitHub Actions workflow for it: the
  library does not build within the memory and time of a CI runner.
* `scripts/rubi/`: runs `rtb` (and SymPy's `risch_integrate`, and FriCAS if installed) over Rubi's
  integration test suite (RuleBasedIntegration/MathematicaSyntaxTestSuite, MIT licence, not
  included), checks every answer against Rubi's reference antiderivative and clusters the
  refusals (`rubi_extract.py`, `run_rtb.py`, `run_cas.py`, `summarize.py`, `check_rubi.py`; usage
  in each file).

Both are adapted from the `compare/`, `audit/` and `scripts/` directories of
[verified-risch](https://github.com/juniper-here/verified-risch) (Apache License 2.0), a project
that builds on this one; see `NOTICE`.

## Building

```
lake build
```

Some example files check large certificates in the kernel (`decide +kernel`) and need about
10 GB each (`Torsion/TriExample.lean`, `Torsion/TriAutoExample.lean`, …). On machines with less
than ~40 GB of memory, build them one at a time before the full build, e.g.
`lake build RischTragerBronstein.Torsion.TriExample`, then
`lake build RischTragerBronstein.Torsion.TriAutoExample`, then `lake build`.

Last full check (2026-11-29, Mac mini, 25 GB, one module at a time with a limit of 15 minutes
each, after the changes to `Computable/KronFast.lean` and the total integrators): 1268 modules
built or checked, no error; skipped on the time limit, eight generated `decide +kernel` result
files of the `Mixed/NKInf*` examples (`NKInf2ExpExRes`, `NKInf2KExpExRes`, `NKInf2NExpExRes`,
`NKInfREExRes`, `NKInfRExRes`, `NKInfRNEExRes`, `NKInfRNExRes`, `NKInfRVExpExRes`) and the eight
`…ExThm` files that import them. Four of them (`NKInf2KExpExRes`, `NKInfREExRes`,
`NKInfRNEExRes`, `NKInfRNExRes`) were built on the workstation on 2026-11-26; none is imported
by the tool `rtb`.

## License

Apache License 2.0; see `LICENSE` and `NOTICE`. Copies and derived works must keep the copyright
and license notices and credit this project.
The scripts in `scripts/rubi/` and `scripts/audit/` are derived from verified-risch
(https://github.com/juniper-here/verified-risch, copyright 2026 its authors, Apache License 2.0);
`NOTICE` and the header of each file say so.
