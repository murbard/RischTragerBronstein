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
