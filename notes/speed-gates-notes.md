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
