# Radicals over a transcendental tower; arctangents of transcendental arguments (a126)

Clusters 4 and 5 of `notes/survey120.md`. Inputs: the survey's 19 + 17 (`survey/raw.jsonl`, default
mode "no answer at this bound", resp. "arctangents together with more than one other
transcendental" / "this tower of two generators is not one of the decided shapes" / "sines,
cosines or arctangents together with the radical … (not a conic)"), and 65 new inputs of the same
shapes (`work/gen.py`, seed 126; N by parameters, E as sympy derivatives).

## Diagnosis, input by input

The decisive observation: **no theory step was missing for the radical/arctangent inputs that are
answerable**; the field of the integrand is, in another variable, a tower that the existing
deciders already take:

| shape | reading | resulting tower | decider |
|---|---|---|---|
| `√(eˣ+a)·log(x+b)`, `xᵏ ∛(eˣ+a) log x`, `√(cx + log x + a) eˣ` | `v = eˣ`, `x = log v` a node (`uDecideXE`) | curve `y² = v + a` (or `y³ = …`) with logarithms on top | `chainC` (uDecideX / uDecide0 / tower certificates) |
| `√(log(αx+β)+a) eˣ` | affine `x = w + r` making `log(α w)` → `log w`, then `u = log w` | curve `y² = u + a` with `exp(u)`, `exp(eᵘ + r)` | `chainC` |
| `atan(eᵏˣ)`, `eˣ atan²(eˣ)` | (affine `x = w/k`), `v = eˣ` without `log v` (`uDecideE0G`) | `ℚ(v)(atan v)`, `atan(v)/v` | `uDecide0` (`atanPrim`) |
| `xᵐ atan(eˣ)`, `p(x)/(atan(eˣ)+c)` | `v = eˣ`, `x = log v` (`uDecideXE`) | two primitives `log v`, `atan v` over `ℚ(v)` | `uDecide0` (`prim2`) |
| `xᵐ atan(log x)`, `atan²(log x)`, `atan(log(αx+β))` | (affine), `u = log x` | `ℚ(u)(atan u)(eᵘ)` | `uDecide0` (`expPrim`) |

The suggested reading `atan u = (1/2i) log((1+iu)/(1−iu))` over `ℚ(i)` was tried first
(`#eval` of `uDecide0`, `chainC` on `(1/(2κ)) log((1+κ eˣ)/(1−κ eˣ))`, `κ = root(−1,2)`): **no
existing decider answers even `log(1 + i eˣ)`** — the number-field certificates of `uRun0` cover
`exp` over `ℚ(κ)` (`expK`, `expExpK`, `expPrimK`, `logExpK`) but not a logarithm of an expression
with `κ` over an exponential level (`Tower3Spec.primExp` over `NFC.NF`). That route needs a new
`UCert0` certificate (`primExpK`: `Tower.decide3 (.primExp a₁ W U)` over `NFC.NF (k²+1)`, with a
`UE → GFrac (GFrac NF)` translator for `U` and its value lemma, ~400 lines on the model of
`expPrimKFor_spec`) and the reading lemma (template: `kap_core` in `UnifiedKappa.lean`, with the
log clause `Λ′ = w′/w`, `w = (1+γa)/(1−γa)`, `(1+γa)(1−γa) = 1+a² ≠ 0`). The change of variable
made it unnecessary for every input of the clusters that it would have answered.

### Survey cluster 4 (19 inputs)

* decided now (N, four modes): 0872 `√(eˣ+2) log(x+2)`, 0876 `x ∛(eˣ+3) log x`, 1284
  `√(log(2−x)+2) eˣ`, 1285 `√(log(2x−1)−1) eˣ`, 1290 `√(−3x+log x−2) eˣ`.
  Argument for N (0872, 0876, and `log(x+b)/√(eˣ+a)`): with `L = log(x+b)` primitive over
  `K = ℚ(x, eˣ, y)`, `∫ y L` elementary forces `∫ y ∈ K + ℚ̄ L`; but
  `∫ √(eˣ+a) = 2y + √a log((y−√a)/(y+√a))` needs a new logarithm (Liouville), so N.
* not radical problems (other clusters): 0113, 0354 (cluster 2/9, coefficient growth, a 20 s
  timeout already before), 0721, 0756, 0771 (dependent exponentials with constants `e^k`,
  cluster 9), 0958 (`log(eˣ+1)/(e^{−x−1}+2)`, constant `e`, cluster 9).
* radicals still open:
  * 1238 `e^{2x−1}/∛(e^{1−2x}+3)`, 1271 `e^{2x+1}/√(e^{−2x−1}+3)`, 1287 `√(e^{2−2x}−3) eˣ`:
    the two exponentials are dependent *up to a transcendental constant*. In the `Realizes`
    semantics `exp(1−2x) = c·exp(2x−1)⁻¹` with an unknown constant `c`; the affine change
    `x = w + 1/2` removes the constant for 1238/1271 (`e^{2w}/∛(e^{−2w}+3)` is decided by the
    default mode through `normDep` in the function semantics, not by `--ref`), not for 1287 (`e`
    stays). Needed: the function semantics of `UE` (README, "dependent exponentials"), or a
    decider uniform in a constant parameter `c`.
  * 0344 (E, a derivative with `∛` of a quotient with `log(eˣ+1)`): the certificate search is
    abandoned at 8 s; E side only, a proposal + check problem.
  * 0877, 0888, 0959: two different algebraic objects (nested radicals, `exp(√(−x−3))` beside a
    radical of a log of a log): towers with two algebraic levels over transcendental ones.
  * 0951 `√(1 + log x/(log x+2))`: the reading `u = log x` gives `√((2u+2)/(u+2))·eᵘ`; the
    radical of a rational function (not a polynomial) over the exponential level is not
    normalised by `chainC` (`radCert` works on `x`-radicands). Needed: the radical normalisation
    `y = w sn/sd` inside the tower reading (cheap: compose `uDecideRN` with `twBase`).

### Survey cluster 5 (17 inputs)

* decided now (N, four modes): 1051 `atan(eˣ)`, 1062 `(2x+2)/(atan(eˣ)+2)`, 1065
  `eˣ atan²(eˣ)`, 1069 `x atan(eˣ)` (all reduce to `atan(v)/v`, `atan²(v)` or two primitives
  `log v`, `atan v` over `ℚ(v)`: dilogarithms).
* open, and what each needs:
  * 1081 `x^{1/4} atan(log x)`: the reading `u = log x` with `root(x, n) ↦ exp(u/n)` (a variant of
    `logSubE`; `ρ` of the node is the root, `D r = r/n` for `D = x d/dx`); then `expPrim`. Not
    done (the lookup-table realization of `twShRho` with the derivation `x d/dx`, ~250 lines).
  * 1106 `atan(eˣ)/√x`: in `v`: `atan v/(v √(log v))`, a radical over a logarithm with a
    primitive `atan v` above: a Kummer level under a primitive (not decided anywhere).
  * 1053 `exp(atan(log x))`: in `u`: `exp(atan u) eᵘ`, the shape `Tower3Spec.expHexp` exists but
    has no `UCert0` certificate on `UE` (needs `runExpHexp` + spec on the model of `runExpPrim`).
  * 1121 `eˣ atan²(log x)`, 1058 `cosh(eˣ) atan(x²)`, 1012, 1060: towers of height three
    (`exp(eᵘ)` over `atan u`), outside `Tower3Spec`.
  * 0990 `atan(2x)/(sinh(x²+x+1)+3)`: `exp(p)` and `exp(−p)` as two nodes (dependent);
    `Tower3Spec.expPrim` decides it after reading `exp(−p) = exp(p)⁻¹`, which needs the pow
    reading for negative multiples beside an arctangent in `refTextE`.
  * 1105 `asin x/√(x²+2x−2)`, 1127 `e^{−√x} asin x`: the curve `y² = 1 − u⁴` / `1 − 6u² − 3u⁴`
    (genus 1) with a primitive on top: needs the genus-1 primitive (`conDecide` is conic-only).
  * 0400, 0429, 0466: derivatives (E) with three or more transcendentals; a proposal + check
    problem (`rtDecidePR` gives up or times out).
  * new input `log(x) atan(eˣ)`: in `v`: `log(log v) atan(v)/v` — a nested logarithm and an
    arctangent over `ℚ(v)`; `Tower3Spec.prim2` takes two primitives over `ℚ(x)` only.

## What was built

`Mixed/UnifiedTwRead.lean` (no sorry, no new axioms; `#print axioms` of `twrRead_ok`, `twrReadP_spec`:
propext, Classical.choice, Quot.sound):

* `uDecideLGw D`, `uDecideLGw_ok : UOK D → UOK (uDecideLGw D)` — `u = log x` for any decider
  (`logSub_core`).
* `uDecideE0G_ok`, `uDecideXE_ok` — the existing `v = eˣ` readings in `UOK` form.
* `twPolyUE`, `twNrm` (canonical polynomial arguments, monic for logarithms), `twShS (s, r)`
  (`x ↦ s x + r`), `twShRho` (the values of the new nodes: the value of the node whose reading
  it is, `List.find?`), `twShInj` (the reading injective on the nodes), `twShiftG D (s, r)`,
  **`twShiftG_ok`**: `UOK D → UOK (twShiftG D (s, r))` — the five `Realizes` clauses for the
  derivation `s d/dx` (the logarithm clause through `L′ = (c a)′/(c a)`, the constant-log clause
  because only `cst c` reads to `cst c`), the generation (`x = s w + r`), the value
  (`hasElementaryIntegral_rescale_iff`).
* `twShCands` (untrusted proposal: roots of linear log arguments, scalings of linear exp
  arguments), `twBase D` (`E0G ⊕ XE ⊕ LGw`), **`twrRead D`**, **`twrRead_ok`**, `twrGate`.
* `TWP`, `TWP.read`, `TWP.val`, `TWP.read_val`, **`twpRun_spec`**, `twrReadP`, **`twrReadP_spec`**:
  extends `UP` with `atan` and non-proportional `exp` so integer-multiple exponentials `exp(k b)`
  collapse to `(exp b)ᵏ` before `twrRead`, deciding inputs like `exp(2x) atan(exp x)`,
  `2 exp(x) atan(exp x)/(exp(2x) + 1)`, and `−exp(−x) atan(exp x) + 1/(exp(2x) + 1)` in `--nocert`
  as well as default/`--total`/`--ref`.

CLI: `a126Text p search radC` = `twrReadP` / `twrRead (chainC (uSearchU search) radC)`, gated,
the last route of the reference chain (after `trigKKNText`), so no answer that existed changes
route; refusals of gated inputs cost the readings (≤ 1.5 s measured on the cluster inputs).

## Gotchas

* Many short names are taken in `Uni` (`polyUE` in `UnifiedIbp`, `polyOf_nodes` in
  `UnifiedRoot2`): the module builds alone and fails only when `CLI/Parse.lean` imports it —
  prefix new names (`tw…`).
* `cases h, ?_` inside an anonymous constructor parses as a two-target `cases`.
* A 4th root `(eˣ+4)^{1/4} log x` makes `chainC` search for > 20 s after `v = eˣ`; the gate admits
  roots of index 2 and 3 only.

## a133: the generators of the radicand on top; the eventual answer (survey130 item 8)

survey130 item 8: "no answer at this bound" on radicals over towers (`√(x + e^{−3x−1}) eˣ`,
`∛(x + e^{−2x−3}) log x`, `(3x − 3)∛(eˣ + 3) e^{√x}`, `√(log(−3x − 2) + 2) e^{2√x} eˣ`). The 25
inputs of a130's raw data with that message, re-run on main 1d32eef: 10 are decided already
(a129: constant offsets; c074, a017, a018, a031–a033, 0845, 0854, 0823, 0156); of the rest, the
radicals over a tower are c073, 0929, 0940, 0927, 0894, 0908 (and 0530 with two algebraic levels).

**Diagnosis.** The eventual-answer theorem the README asks for (missing lemma 1) exists without
poles: `runRootNP_total` (`Mixed/CompleteRoot.lean`: on `clsNPAt n a e` some residues and bound
answer) and the total `decideNP`. The CLI never ran `runRootNP`; and the class failed on these
inputs for a reason unrelated to bounds: `runRootNP` reads the tower from the expression, in the
order of its nodes, **the radicand first**, and requires the radicand to be a polynomial of
positive degree in the **top** generator. For `∛(x + eˣ) log x` the tower is `ℚ(x)(eˣ)(log x)`,
the radicand has degree `0` in `log x`: outside (`clsNPAt` false), although the field is also the
tower `ℚ(x)(log x)(eˣ)`, in which it is inside.

**What was built** (`Mixed/RootPad.lean`, no sorry, standard axioms):

* `rpPadA pre a = 0·p₁ + (0·p₂ + … + a)` (same value; its nodes, in the order of the tower, start
  with those of `pre`); `rpRun D n a pre e`: `D` on `e` with the node `ⁿ√a` replaced by
  `ⁿ√(rpPadA pre a)` (`repl`), the new node valued as the old one; checks `rpOK` (the old node in
  no other node, the new one not a node of `e`, the node sets match). **`rpRun_ok`**: `UOK D →
  UOK (rpRun D n a pre)`.
* `rpNP` (= `rpRun (runRootNP …)`), `rpNP_ok`; the class `rpCls` (`rpOK` and `clsNPAt` on the
  padded expression); **`rpNP_total`**: on the class, `∃ rls N, (rpNP n a pre rls N e).isSome`
  (from `runRootNP_total`); `rpNPk`, `rpDecideT` by `Nat.find`, **`rpDecideT_spec`** (the total
  decision on the class, correct in every realization).
* `rpPre e a` (the exponentials and logarithms of `e` not in `a`), `rpCands`, `rpDecide sch`
  (`rpDecide_ok`), `rpChain` = `rpDecide` as it is, after `w = root(x, k)` (`uDecideRtG`), after
  `v = exp x`/`u = log x` (`twBase`), after both, and after the constant offsets of the exponentials
  (`affExpDecideG`) (**`rpChain_ok`**); `rpGate`: the class after the same readings (no run).

CLI `a133RootText` (last in the reference chain): `rpChain [([], 0)]` (residues none, bound 0:
the larger bounds of `krDecideL` take minutes: `∛(eˣ + 3) log x` at bound 5 > 100 s). On the class
without an answer: "no answer at the bound tried (residues none, bound 0): the expression, or its
reading …, is in the class of rpNP …, where an answer exists at some bound (rpNP_total,
runRootNP_total) and the total function rpDecideT answers (rpDecideT_spec) …".

| input | before (default / --ref) | after (default / --ref) |
|---|---|---|
| c073 `∛(x + e^{−2x−3}) log x` | no answer at this bound / outside | not elementary 1.1 s / 0.6 s |
| 0929 `√(log(−3x−2) + 2) e^{2√x} eˣ` | no answer at this bound / outside | not elementary 3.7 s / 1.5 s |
| 0940 `(3x − 3)∛(eˣ + 3) e^{√x}` | no answer at this bound / outside | in the class, no answer at bound 0 (reason + theorem) |
| 0927 (sum with `√(e^{x−1} + 3)`) | no answer at this bound / outside | in the class, no answer at bound 0 (reason + theorem) |
| 0894, 0908 | no answer at this bound | unchanged (a dependent exponential with an exponential of a root beside; two radicals) |
| new: `∛(x + eˣ) log x`, `∛(x² + eˣ) log x`, `∛(x + e^{2x}) log x`, `∛(x + eˣ) log(x+1)`, `∛(x + eˣ) log² x`, `x∛(2x + eˣ) log x`, `√(log x + 2) e^{2√x}`, `√(x + log x) e^{√x}`, `∛(log x + 3) eˣ` | no answer at this bound | not elementary, 0.1–1.1 s |

The other "no answer at this bound" inputs of the list are not radicals over a tower at a bound:
0783, 0864 (the constants `e⁻³`, `exp(e⁻¹)` as factors: item 7), 0188 (Hermite case: item 9),
1144, 1191 (`sinh(eˣ)`, `sinh(√x) cosh(x + 3)`: exponentials of `±b` and of `√x` beside
`x + 3`), 1204 (`log x/√(log² x + 1)`: a curve with an exponential on top after `u = log x`),
p23, p25 (hidden zeros).

**Left:** with poles (`runRootTowerX`'s class; the Mordell–Weil case of `kyDecideL`), and a bound
schedule beyond `0` within the time limit (the components over an exponential search torsion
certificates at all primes below the bound).


## a135: arctangents beside other transcendentals as primitives over `ℚ` (survey130 item 5)

**Diagnosis.** The readers refused `log(x) atan(eˣ)`, `eˣ atan(log x)`, `x^{1/4} atan(log x)` because
every decided tower with more than two generators asks its primitives to be *logarithms*
(`MT`/`NestX` certificates `ηₘ = vₘ′/vₘ`; `Tower3Spec.nestedLog`/`primExp` with `W = U′/U`), and
over `ℚ` an arctangent is not one. It is a primitive, though, and the library has Risch's primitive
case for towers of primitives with **arbitrary nested derivatives**, `Tower.NestP.nestN_decides`
(`Computable/NestPDecide.lean`), wired nowhere. After the existing readings the target inputs are
such towers: `log(x) atan(eˣ)` in `v = eˣ` is `log(log v) atan(v)/v` over `ℚ(v)(log v)(log log v)(atan v)`;
`eˣ atan(log x)` in `v` is `atan(log log v)`; `x^{1/4} atan(log x)` in `w = x^{1/4}` is
`4w⁴ atan(log w⁴)`; `cosh(x) atan(x)` in `v` is `(v + 1/v) atan(log v)/(2v)`.

**Speed.** `NestP`'s operations (`COps.monomial`) never reduce a fraction: the codes of the nested
levels swell (height 3, `log log x · atan x / x`: 19 s with the nodes in the order of the
expression, 0.04 s in another order, over 60 s in a third; profile: the residue test at level 2
on unreduced level-1 coefficients). Reducing every result (`redF`: a constant denominator divided
out, else `GPoly.redFrac`) brings every order to 0.05–0.15 s at height 3, 0.5–0.8 s at height 4,
about 3 s at height 5 (the cost of a reduced operation grows with the height). Since the algorithm
and the proofs of `NestP` are written for `opsQ`, the reduced tower is a copy: `Tower.NestR`
(`Mixed/NestRDefs.lean`: `redF`, `opsQ` with `normalizeBy redF`, the ops-dependent definitions word
for word; `NestRTower` … `NestRDecide`: copies of `Computable/NestP{Tower,Consys,Basics,Param,
ParamStep,Elem,Decide}.lean` in the namespace `Tower.NestR`, which opens `Tower.NestP` for the generic
parts `paramPoly`, `polyElem`, … ; the only new proof is `redF_sem` and the `normalizeBy` in the model
`MPs`). Gotcha: `open NestTower` inside `Tower.NestR` with `Tower.NestP` open is ambiguous
(`vecOf`, `zc`): write `open Tower.NestR.NestTower`; names of the current namespace win over opened
ones otherwise.

**What was built** (`Mixed/UnifiedNestPrim.lean`, all theorems `propext`, `Classical.choice`,
`Quot.sound`): `npComp` (codes of an expression at level `m`, the node of index `m` the generator,
lower nodes lifted), `npEta` (`g′/g` or `g′/(1 + g²)` of the compiled argument), `npEtaL`/`npLook` (the
derivatives as data: `List (Σ k, Code (k + 1))`, fixed point `npLook_fix`), `npDecideN nodes e`
(at most `npMax = 4` nodes, all `log`/`atan`, then `nodesIn`, `npArgsOK`, `nestCert`, `elemN`),
**`npDecideN_spec`** / `npDecideN_ok`; the realization: `npTower_ht` proves `tₘ′ = evN(ηₘ)` for every
level by induction, at level `m` through the tower truncated above `m` (`npTr`, `npTower`), whose
certificate is `nestCert` of the prefix (`npNestCert_congr`, `npParamLim_congr`, …: the data of a
level depend only on the derivatives below it), then the model's `sem_deriv`. `npChain` = `npCore`
as it is, after `twrRead` (`v = exp x`, `u = log x`, affine changes), after `w = root(x, k)`, after
both (**`npChain_ok`**); `npGate`. CLI `a135Text` last in `refTextE`.

**Measured** (`rtb --ref`, final binary): `log(x) atan(eˣ)` N 0.27 s, `eˣ atan(log x)` N 0.34 s,
`x^{1/4} atan(log x)` N 0.40 s, `cosh(x) atan(x)` N 0.18 s, `atan(log x)/(eˣ + 2)` N 0.40 s. On a130's
194 survey inputs with `atan`/`asin`/`acos`: 139 answered (6 new: 0476, 1179, 1200, a020, c090,
c101); the fresh cluster-5 inputs c090–c119: 28/30 (c100, c116 left); a120's reproducers: 1/3 (a020).
40 generated inputs (`gen/gen.py`: 20 E as derivatives of products with arctangents, 20 N) and
two survey ones: 41/41 in the four modes, slowest 1.6 s; every N confirmed by sympy's
`risch_integrate` on `atan u = (i/2) log((1 − iu)/(1 + iu))` (directly or on the remaining integral
of its decomposition).

**Not covered, and why.** `atan(eˣ)/√x = 2 atan(exp(w²))`, `x^{1/4} atan(eˣ)`, `e^{−√x} atan(eˣ)`,
`atan(exp(x²))`: an exponential `exp(p)`, `p′` not constant, *below* the arctangent. The arctangent of
`v ∈ ℚ(x)(exp p)` has the constant residues `±1/(2i)` (it is `(1/2i) log((1 + iv)/(1 − iv))`), so
`Tower3Spec.liExp` (non-constant residues) refuses its certificate — tried and dropped
(`a135/work/UnifiedLiExpA.lean.dropped`, it builds) — and `primExp` needs the logarithm over the
constants `ℚ(i)` (a132: `decide3` over `NFC.NF [1,0,1]` does not finish; its operations are the
unreduced `monomial` too: a reduced copy of `Integrate3` over `ℚ(i)` is the likely fix). A tower
theory with exponential levels and non-logarithmic primitives (`MixN` allows them only with data in
`ℚ(x)`; `NestX`/`MT` need `ηₘ = vₘ′/vₘ` for the structure theorem) would decide them over `ℚ`.
`e^{−√x} asin x` (a021): genus 1 after `w = √x` (`y² = 1 − w⁴`), unchanged.

## a147: the exponential of a radical beside an arctangent (not done)

`atan(exp(x))/sqrt(x)`, `x^(1/4)*atan(exp(x))`, `exp(-sqrt(x))*atan(exp(x))`: a primitive
(`atan(eˣ)`) over a hyperexponential over `ℚ(w)`, `w = √x`. Looked for an existing shape:
`Tower3Spec.primExp` handles the tower over `ℚ(i)(x)` but not with `w` algebraic over `ℚ(x)`
(over `ℚ(i)(x)` alone it is too slow for the CLI); `liExp` refuses the constant residues of
`1/(1 + e²ˣ)`; NestR has no hyperexponential level. No existing shape was found that accepts these inputs. What is
needed: a Risch equation `y′ + f y = g` over `K(t)` with `K = ℚ(i)(w)(θ)`, `θ = exp(√x)` or `x^{1/4}`,
i.e. NestR extended by one hyperexponential level (`Tower.NestM.rdeStep` over the field of
NestR). Left for a later agent; no code.
