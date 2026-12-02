# a84 (session 17): arcsines over two different conics, three primitives, radicals beside a logarithm

Clone `~/src/rtb-a84` on the Mac at main 7fdefd1. New file `RischTragerBronstein/Mixed/UnifiedAsin2.lean`;
changed `CLI/Parse.lean`, `RischTragerBronstein.lean`, `tests/integrals.txt` (19 vectors).

## The arcsine cluster (75 inputs of a52's sweep, `agents/a52/cluster.tsv`)

Baseline on 7fdefd1 (four modes, 60 s per run; `base_*.tsv`): 45 of 75 decided in the four modes, as the
README says. The 30 others, by kind:

* two conics, genus 1 (`√(4 − x²)` and `√(1 − x²)`: the product of the radicands has four branch
  points): `x acos x acos 2x`, `acos x acos 2x`, `acos x acos(x+1)/√(1−x²)`, `asin x asin(x+1)/(x+1)`,
  `asin x asin(x+1)/√(1−x²)`, `x² asin x asin 2x`, `eˣ acos x acos(x+1)`, `exp(asin(x/3))/√(4−x²)`,
  `1/(√(4−x²) asin(x/4))`, `acos(√x) acos(x)/x` (three square roots, genus 1), and the larger ones
  with `asin(x/3)`, `asin(x/2)`, `asin(x/5)`, `√(11 − x²)`, `acos(x/3)`, `acos(x/4)`;
* one radical of genus 1 (`√(1 − x⁴)`): `acos(x²)²/(x+1)`, `exp(asin(x²))`, a41#157, a41#158;
* three primitives: #683 (`log + asin` inside an arctangent's derivative, E), #1486 (`log x + asin(x/2) −
  atan(x − 1)`, ?), #829, #822;
* the rest: a radical of a logarithm with another argument (#1507), `(3x − 1)^{3/4}` beside
  `(2x − 1)^{3/4}` (#581), `exp(4x + 2)` beside `exp(2x + 2)` (#544), #704/#705, #793/#794, #1107.

No input of the cluster has a compositum of genus 0 (every pair of conics in it has four branch
points). The genus-0 route is shown on new vectors.

**Result** (final binary, four modes, `new_*.tsv`): 48 of 75 decided in the four modes:
`1/(√(4 − x²) asin(x/4))` N (asnRes, 1–3 s), #683 E (axBX under `RealBranch: √(4 − x²) = 2√(1 − x²/4)`,
1–4 s), #734 E (axB2, two `RealBranch` hypotheses, 0–4 s). 17 of the 18 probe vectors are decided
in the four modes (the 18th, `−x/√(4 − x²) + 1/(4√(1 − x²/16) asin(x/4))`, E, is not: the term
`θ′/θ` over the second conic is not recognised by `ldDecide`; dropped).

## What was built (all in `Mixed/UnifiedAsin2.lean`, shape of `uDecideS_spec`)

* **Genus 0: the reading twice** (`asnD2 := asnDC (asnDC asChain)`, `asnD2F`; `asnD2_spec`): the
  composition of the existing proved readings; nothing new to prove. The default mode already read
  twice (unverified display), `--ref` said "outside". Gate `asn2Gate` (tool's choice): exactly two
  classes of proportional radicands of degree ≤ 2 with `a b/gcd(a, b)²` of at most two branch
  points (`branchN`), so genus-1 inputs never pay for it.
* **Genus 1, not elementary by a residue** (`resAtanU`, `resAtanUD`, `resAtanUD_spec`): the
  generalisation of a53's `resAtanD` (θ = atan x) to θ = atan u, u ∈ ℚ(x), with θ′ = En/Ed checked
  by `primChk`, `Ed` squarefree, `deg En < deg Ed`, `En ≠ 0` — exactly the hypotheses of
  `not_elementary_prim_curve` (ResAlgPrim). Over the line of the first conic (`asnRes`,
  `asnRes_spec`): `asnDC (RNG.rnRun (dzRun (resAtanUD resAs)))`; the arcsine of the first conic is
  `atan R(w)` with a rational derivative, the second radical `√(B(w))` with `B` a quartic (the
  elliptic curve). `dzRun` (`dz`, `val_dz`, `nodes_dz`, `dzRun_ok`): the normalisation of a radical
  writes `y = w s + 0·w`; the zero terms are dropped (outside the nodes, when no node disappears) so
  that the product `g · r(θ)` is visible. Gate `asnResGate`: one arctangent, square roots of
  quadratics in two classes with four branch points. In `x` directly: `resAtanUD` beside `resAtanD`
  (`1/(√(x⁴ + 1) atan(x²))`, 6 ms).
* **Two radicals on their real branches** (`brRun2`, `brRun2_spec`, `brFind2`, `axB2`,
  `axB2_spec`): two plans of `RealBranch`, the second found after the first replacement; the run
  checks that the first replacement leaves the node of the second plan and its term unchanged,
  so the second hypothesis is about the original values (`val_repl`, `val_congr`,
  `val_of_node`). With `axS`: #734 elementary (`√(1 − x²/9) = √(1 − (x/3)²)`,
  `√(1 − x²/16) = √(1 − (x/4)²)`).
* **`x` among the proposed antiderivatives** (`AX.candsW`, `candsX`, `axDecideX`, `axDecideX_spec`,
  `axBX`, `axBX_spec`): a copy of `AXS.cands` (untrusted) without the integrations by parts and with
  `F = x` as a column; the check is `axCheckF` unchanged. The full system of `AXS.cands` on #683 is
  underdetermined (the columns `u t/u′` are dependent) and its solution failed the check; the small
  one gives `F = x`, `T = B′/(B² + 1)`, `B = log(2x² + 2x + 2) + asin(x/2)`: #683 elementary under
  `RealBranch: √(4 − x²) = 2√(1 − x²/4)` (the three-primitives input).
* `kumRefL` (Parse only, task 3): `(4x² + 1)∛(x²(x² − 1))/(x(x² + 1))` in `--ref`: the default
  mode's certificates (`kumAuto`, `kumDecide_spec`) before the covers (`covDecide`), only with the
  search and for a radicand of mixed multiplicities (`mixedRadL`).

## Why not more of genus 1

The genus-1 inputs with two primitives (`acos x acos 2x`) need Risch over `K(t₁)(t₂)` with `K` the
function field of an elliptic curve: the polynomial part reduces (by hand) to an elliptic integral
such as `∫ (5 − 8x²)/(2√((1 − x²)(1 − 4x²)))` plus constant multiples of `t₁`, `t₂` — limited
integration on the curve (the MT towers have it, `curveRde`/`paramLimC`, but their levels are
logarithms and exponentials over ℚ: `atan R(w)` is not a level, `certC` wants `η = lv′/lv`).
`exp(asin(x/3))/√(4 − x²)` is the Risch equation `b′ + b/y₁ = 1/y₂` on the biquadratic field; the
Galois split (`b = c y₂`) makes it a rational Risch equation over the line of the first conic, but
the automorphism `y₂ ↦ −y₂` of the differential field is not in the library (`hasElementaryIntegral_map_iff`
gives the transfer once it is built).

## Task 3 (radicals beside a logarithm that time out)

Main (7fdefd1) → final, 60 s per run (default/total have their own 16 s limit):

| input | default | --total | --ref | --nocert |
|---|---|---|---|---|
| `(4x²+1)∛(x²(x²−1))/(x(x²+1))` | N 2 s | N 2 s | > 60 s → **N 2.4 s** (`kumRefL`) | > 60 s (unchanged) |
| `1/∛(x e²ˣ + eˣ + 1)` | no answer 16 s | no answer 16 s | > 60 s | > 60 s |
| `1/(√(x² + 1) + √(x³ + 3))` | no answer 16 s | no answer 16 s | > 60 s | > 60 s |
| `(x + √(x² + 1))/(x + √(x + 3))` | N 9 s | N 10 s | N 9–11 s | > 60 s |
| `1/(√((x+1)³+1) + √(x³ − 2))` | unsupported 16 s | outside 16 s | > 60 s | > 60 s |
| `√(x²+1)√(x²+4)√(x²+3)(…)` | unsupported 16 s | outside 16 s | > 60 s | > 60 s |

* The cube root: `--nocert` (no search) runs `uDecideCovS`, the total decision on the cover
  `x = r + vᵏ`, whose logarithmic part lives over `ℚ(i)` (poles at `x² + 1 = 0`); a gate there
  would have to be checked against the vectors that `uDecideCovS` decides in `--nocert`.
* `1/∛(x e²ˣ + eˣ + 1)`: a76's diagnosis stands (the Risch solver at the higher level and the
  torsion oracle `torsWith` of `rootXrun`); not touched.
* Sums of square roots: the biquadratic split (`biquad`) is fast; the piece on the elliptic curve
  `y² = x³ + 3` with poles at the roots of `x³ − x² + 2 = (x + 1)(x² − 2x + 2)` needs torsion over
  `ℚ(i)` (the certificate search and the total decider both run out of time). Not touched: a gate
  that makes them fail fast would need the whole benchmark again for each guess.

## Lessons

* `perl -e 'alarm …' lake env lean f.lean` does not kill `lean` (lake's child survives the alarm):
  run `lean` directly with `LEAN_PATH=$(lake env printenv LEAN_PATH)` (`runlean.sh`).
* `#eval` of the deciders is interpreted and 10–100× slower than the binary; an `asnD` (with
  `uDecide0`) on #683 ran for 13 minutes interpreted.
* `rw` with a code lemma `∀ u v : LC 0, …` fails on `cCode c : GPoly (GFrac ℚ)` (the motive is not
  type-correct at reducible transparency): `erw`.

## The research notes (agy/r3/answer.md), read at the end; nothing of them is used in the code

* The Weierstrass model `V² = U(U − a²)(U − b²)` of `ℚ(x, √(a² − x²), √(b² − x²))` with
  `U = ab(a + s₁)(b + s₂)/x²`, `V = U(b s₁ + a s₂)/x` and the stated inverse: checked numerically
  with sympy for `a = 1, b = 2` at three rational points (the curve equation exactly, the inverse
  to 1e-17). Useful if the genus-1 cases go to the curve deciders: the whole compositum is one
  curve (`y² = (a² − x²)(b² − x²)` is only the index-2 subfield).
* "Method B" (the involution `s₂ ↦ −s₂` splitting the Risch equation into two rational ones over
  the line of the first conic) is the route noted above for `exp(asin(x/3))/√(4 − x²)`; it needs
  the automorphism of the differential field in Lean, which is the missing piece.
* Its example `x asin(x)/√(4 − x²)` (polynomial part, second kind on `E`) and `asin(x/2)/√(1 − x²)`
  (residues at the places over infinity) are further targets for a primitive over the compositum.
