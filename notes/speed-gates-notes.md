# a147: the inputs refused only after the full 16 s (a138's list) — profile, no gate merged

Task: a138's 109 inputs refused only at the time limit (`agents/a138/raw/speed_all.md`). Measured
again on main at a143 (25 s limit, quiet Mac, `agents/a147/speed/r109_{default,ref}.jsonl`):
**31 of the 109 are now answered fast** (E/N, by a139–a143's routes); **78 remain** (`speed/open78.txt`).
Of these, 60 take more than 2 s in `--ref` and 77 more than 3 s in the default mode.

## Method

`--ref` first (one thread: the chain `refTextP → refTextE`); two tools:

* route markers: `dbgTrace` on every `match … with` of `refTextE` (`prof/instr.py`, stderr
  timestamped) — gives the last route entered, unreliable after line ~13715 (closures);
* **macOS `sample`** on the running process after 4 s (`prof/sampall.sh`, `prof/sampana3.py`:
  the chain of `lp_RischTragerBronstein_*` frames holding ≥ 50 % of the samples). This is the
  reliable one; summaries in `prof/samp_ref.summary` (49 inputs, `--ref`) and
  `prof/samp_def0.summary` (default mode, 6 inputs).

## Where the time goes (`--ref`, 49 inputs sampled)

| burning route (frame chain) | inputs | inner cost |
|---|---|---|
| `totalRNS`/`totalRS` → `kumDecideTotal` → `frontIntegrate` → `elMW` → `decideCurveQ` | 8 (f0676 f0681 f0732 f0769 f1005 0687 0749 0764) | `NFC.extStep`/`Kron.quickIrr` (factoring over number fields), `remRoots`, `probeMissing → ZF.factorSqfree` |
| `exDecide` → `EXS.cands` → `EXS.sysRows` | 6 (0877 1134 f1162 f1184 p03 p04) | `LD.clean`/`pmul` of the rows modulo the node relations |
| `rexDecide`/`rexDecideN` → `RXS.sysRowsR` / `EX.nf3` | 4 (f0310 0333 0879 0923) | same, modulo `yⁿ = p` |
| `RNG.rnIter` / `TRX.rxDecide` → `TRX.ckList` → `AX.dnf` | 5 (f0470 f0478 f0482 0504 f0459) | normal forms of the trigonometric candidates |
| `RTX.rtDecideE` → `axCheckE` → `AX.dnf` | 2 (f0333 f0346) | |
| `asinCDecide` → `chainU` → `totalRNS`/`uSearch` | 3 (a029 f0298 f0992) | `factorSqfree`, `Kron` |
| `a129Text` (`daDecide`, `daDecideH` → `lamPrimExp` → `integratePrimExp`, `daTry`) | 3 (f0090 f0512 0874) | `GPoly.hermite`, `REL.zeroNF` |
| `a133RootText` (`rpGate` → `depTryPlans`, `affExpDecideG`) | 3 (0316 f0912 f0922) | `AX.nzT` recursion |
| `uDecideX`/`uDecideS` → `uSearch` → (`biquadDecideG`, `linRadDecideG`, `runRootTowerX`) | 6 (1005 0368 f0953 f0691 f0730 0541) | torsion oracle (`prinTestR`, `nullSearch`), `nfRoots`, `Kron.lagr` |
| `depDecide`/`runLine`/`runRadTower` | 4 (f0444 f0455 f0942 f0910) | `stepMW` Hermite, `expLimStepC`, `curveRde` |
| others (`NE.findSX`, `a143Text`, `a102Text`/`spx`, `biquadUText`, `rexDecide`) | 5 | |

In the default mode the same routes burn in the `refOr` thread, and `integrateText` /
`towerText` burn beside them in `GenAnti.gCheck`/`COps.algExt` (f0346 f0353 f0396 f0403); the
"refused at 8 s" group is the full computation waiting for `ms1` while the quick one has already
refused.

## Why no gate was merged

A gate must lose no answer. The census of the routes' answers (`prof/census_ref.jsonl`, 2054 of
the 4733 vectors in `--ref`, tag of the deciding route and time) shows every burning route above
answers its own vectors fast (`exDecide` ≤ 0.10 s, `rtDecideE` ≤ 0.82 s, `rexDecideN` ≤ 1.9 s),
so a gate exists in principle — but the cheap shape measures tried do not separate the burners
from the answered vectors: for `exDecide` (`feat/Feat.lean`: columns, distinct denominators,
degree of their lcm, product of their sizes, sizes of the normal forms, number of atoms) the
burners are as small as the answered vectors (0877: 3 columns, 2 denominators, 9 terms). The
cost is in the reduction modulo the relations of the nodes (`LD.relA`: radicals of `x + 2`,
`4 − x`, `asin`'s `√(1 − x²)`), not in the size of the system. A sound gate needs a bound inside
`LD.clean` (fuel on the reduction, `none` when exhausted: the spec is unchanged since `none` is
"no decision"), i.e. a library edit of `Mixed/UnifiedLogDeriv.lean` and `Mixed/UnifiedExact.lean`
/ `UnifiedRadExact.lean`; the same applies to `AX.dnf` (TRX/RTX) and to the number-field
factorisation of `decideCurveQ`.

## Suggested next steps

1. Fuel in `LD.clean`/`EX.nf3` and in `AX.dnf` (returning `none`), with the fuel chosen from the
   census (the answered vectors need little); covers 17 of the 49.
2. For the 8 `decideCurveQ` burners: a degree bound on the number fields of `probeMissing`
   (`NFC.extStep`) before `Kron.quickIrr`, refused as "no decision" (`kumDecideTotal` is total,
   so this changes a decision into no answer only on inputs that time out today).
3. Default mode: take the quick thread's refusal before `ms1` when the full computation is in a
   route known to burn (needs a progress flag from `integrateText`; not attempted).

## a151 (2026-12-17): size gates on the exact-part candidates; dependent exponentials (four levels); atan over shifted radicals

### 1. Speed gates (`UnifiedExact`, `UnifiedRadExact`, `UnifiedRexNZ`)

`EX.nf3B B` copies `EX.nf3` and returns `none` when an addition or product would multiply more
than `B` pairs of terms (`cost2`). `EX.nfBound = 20000`; `EX.rowBound = 60000` bounds the term
products of the linear systems (`EXS.sysCostB`, `RXS.sysRowsRB`). These gates sit only in the
candidate generators `EXS.cands`, `RXS.cands` and `RXN.cands` (and `RXN.elimQB`). The deciders
`exDecide`, `rexDecide` and `rexDecideN` answer only after their own checks (`exCheck`,
`rexCheck`, `rexCheckN`) accept a candidate, and no proof unfolds the candidate lists. A gate
that fires can therefore only turn an answer into "no answer"; it cannot change an answer. All
specs compile unchanged.

The gates had to go into the library definitions, not into `Parse`. `exDecide` is called deep
inside `chainU`, `chainK`, `ibpD`, `uDecideMob` and `uDecideConP`/`conFin`: sampling showed the
cost of 0877, 1134, f1162, f1184, p03 and p04 there.

Mistake made along the way: `RXN.elimQB` first used `rl0`/no nonzero test where the original
`RXN.nf0` uses `LD.nzA`/`LD.relA`/`exNZ`. That lost `x^(x−3/2)(x log x + x − 1)/(2√(x^x − x))`
and 7 relatives. The fixed version uses the same arguments as `nf0`.

Not done:
* `AX.dnf`, inside the trusted checks `ckC`/`axCheckE` (TRX and `rtDecideE`; f0333, f0346,
  0504). It already has the hard-coded `bigN 200000` gate. Lower values (5000–50000) cut 0504 to
  0.4–3 s, but they lose 1 to 12 answers among the 547 benchmark vectors that go through these
  routes (the `x^x`-radical vectors decided by `rexDecideN`/TRX, and
  `-x^2 exp(x)/(3(x eˣ+1)^(1/3)…)`). The bound stays at 200000.
* f0310 (`a133RootText → rpGate → depTryPlans → REL.zeroNFw → AX.nzT`) and f0459 (`rxCands →
  AXS.evD`) burn in code these gates do not reach.
* Default mode spends its 16 s on several chains in turn. The gates give 3 of the 78 inputs
  under 2 s, against 0 before.

Measured on 78 inputs (`speed-gates-notes.md`, a147), 25 s limit, Mac load 10–18:

| mode | before: total / timeouts / answers | after: total / timeouts / answers |
|---|---|---|
| `--ref` | 1136 s / 39 / E 1, N 1 | 995 s / 33 / E 1, N 1 (+f1184 N; f0942 N at 26 s on both binaries) |
| default | 910 s / 50 rejected / E 1 | 885 s / 47 rejected / E 1, N 1 (f1184) |

### 2. Four exponential levels (`Mixed/ExpDepNest.lean`)

a141's Laurent nests were "outside the class" when written with `exp(−A)`, because `normDep`
only handles arguments that are polynomials in `x`. Written with `1/exp(A)`, `uDecideS` (MT mixed
towers) already decided them at every height. `EDN.step` finds two exponential nodes `exp a`,
`exp b` with `exNF e (b − q a)` of empty numerator. `propZ_val` then gives `val b = q·val a` in
every model. The step replaces `exp b` by `tOf a q = exp(a)^q` (`depPowZU`), checked by
`replOK`/`repl_core`. `repl_F` transfers `RealizesF` and `Gen` through the replacement. The
`ExpRel` of the new node follows from `exp(qa) = exp(a)^q`: that is the content of the function
semantics `RealizesF`, not an axiom. `edDecideU` makes at least one step (at most 8), then
`depDecide` or `uDecideS`. Proved: `edDecideU_spec` (function semantics).

Results (`--ref`; main binary: outside the class in all cases): the level-3 nest gives N in
0.08 s; the level-4 nest `exp(C)` gives N in 0.6 s; `d/dx exp(B)` gives E in 0.3 s. The
derivative of the level-4 `exp(C)` is not decided within 60 s in `--ref`/`--total`: the
expression has about 40 nodes and the checks of the exact part grow with it. It is not a vector.

### 3. atan(exp(root(…))) (`Mixed/NestPrimShift.lean`)

`atan(exp(√x))`, `atan(exp(∛x))`, products with `x`, `log x` or `1/√x`, and the arguments
`2√x` and `√x·exp(√x)` were already decided by a135's `npChain`. New in a151: `npRootSh` takes
the changes `(1/α, −β/α)` for linear radicands `αx + β`, and `npChainS = twFirst (twShiftG
npChain)` runs `npChain` after each change. This decides `atan(exp(√(x+1)))`,
`atan(exp(√(2x+1)))`, `atan(exp(∛(x+2)))`, `x·atan(exp(√(x+1)))` and
`atan(exp(√(x−1)))/x`. Proved: `npChainS_ok`.

**Blocked (documented, not done).** A hyperexponential with a non-linear argument under the
atan: `atan(exp(x²))`, `atan(exp(x^(3/2)))`, `atan(eˣ)/√x`, `x^(1/4)·atan(eˣ)`,
`atan(eˣ)·exp(x²)`. Here `θ = exp(p)` with `deg p ≥ 2` (or `p` algebraic) sits below the
arctangent. `npChain` needs the base field ℚ(w), w = root(x, k), with the tower above it
consisting only of logarithms and arctangents. These inputs need either:

* NestR over a hyperexponential base level, that is, the parametric problems `paramLim₀` and
  `paramElem₀` over ℚ(x)(θ) with θ'/θ = p'. That means Risch's parametric problem at an
  exponential level, with the arctangent's derivative `θ p'/(1 + θ²)` as a coefficient; or
* `Tower3Spec.primExp` over ℚ(i), which a132 measured as too slow.

Neither fits in this round. `atan(exp(x²))·x³` would also need the reading `u = x²`
(`UnifiedEvenSub` does that only for even rational functions and asin).

### Vectors

15 vectors, all correct in all four modes; the checks are in newvectors-checks.tsv. E vectors:
sympy derivatives of the given antiderivatives, checked against high-precision central
differences at x = 1/10, 3/10, 7/10. N vectors: a degree argument on the Risch equation of the
top exponential, or an affine change of x mapping the input onto an input the main binary
decides N.
