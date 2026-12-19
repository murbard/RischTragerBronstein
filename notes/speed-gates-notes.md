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

<!-- continues notes/speed-gates-notes.md (after the a151 section) -->

## a156 (2026-12-17): the cost of the refusals; a size gate on high-degree logarithms; divisor lists from prime factors

### Where the time goes

216 inputs: the 93 survey inputs refused only at the 16–20 s limit (survey152 item 7, a151's
leftovers), plus 123 Rubi integrands of the a153 run that were refused late or answered only after
more than 10 s. Each input was run under `rtb --ref` and in the default mode (25 s limit,
3–4 at a time), and the busiest threads were sampled with macOS `sample` for 30 s
(`_a156/sampall.py`, `deep2.py`). Per input, the dominant route under `refTextE`
(154 inputs slow in `--ref`):

| dominant route | inputs | what burns |
|---|---|---|
| `uDecideS` (`uSearch → Sup` torsion search) | 44 | `branchCN`, `nullSearch`, `nfRoots`, `ZF.factorSqfree`, on small algebraic integrands |
| `runLine` (`uRun .line`) | 31 | `frontOK → comp0` expanding `log(c (13x + 11)⁶⁶⁷)` and similar (Rubi `re0xx`) |
| `totalRNS → decideCurveQ` | 15 | `NFC.extStep`, Kronecker factoring over number fields |
| `rexDecideN` | 9 | `LD.nf` on the same high-degree logarithms |
| `cfChain`, `chainU`, `conDecide` | 9 | the same |
| `pseudoRef` / `pseudoAnti` | 5 | `ratRootsF → divsN`: `(List.range (n + 1)).filter (· ∣ n)` with `n = 5¹³`, `3²⁰`, … |
| `biquadUText`, `acsText`, `a126/a134Text`, others | 50 | scattered |

In the default mode the same work shows up under `integrateText` (`lineTotal`,
`curveShow/decideCurveQW`, `kumTotal`, `towerAnti` with `gCheck`) and `integrateTextQuick`.

The algebraic slow inputs (the `uDecideS` and `decideCurveQ` rows: `cc032`
`(x + 1)(2x⁴ − 2x³ + 3x² − x − 1)^(1/3)/(1 − 2x)`, `cc044`, …) are small. On every
feature tried (tree size, largest constant, number of distinct radicals and of merged radicands,
degrees of radicands and of the rational part, tower height, node kinds;
`_a156/lean/feat.lean`) they lie inside the range of the 4985 benchmark vectors and of the 4025
answered a152/a153 inputs. A shape test cannot refuse them without losing answers, so they were
left alone.

### 1. Divisor lists from the prime factors (`Computable/DivsFast.lean`)

`CPoly.divsN n = (List.range (n + 1)).filter (· ∣ n)` (rational-root candidates) and
`CPoly.Kron.divsZ` (Kronecker's interpolation values) built a list of length `n`. For the
constant coefficient `5¹³` of `(7x + 5)¹³` that is 1.2·10⁹ cells, and for `3⁴¹` it is
astronomical. The replacement is `divsS n`. It takes `p = Nat.minFac n`, lists the divisors of
`n / p` and their products with `p`, then `dedup` and `mergeSort`. Its cost is that of
`Nat.minFac`. Proved: `mem_divsPF` (membership ↔ divisibility, via `Nat.dvd_mul` and the
primality of `minFac`), `divsS_sorted`, `divsS_eq : divsS n = (List.range (n + 1)).filter (· ∣ n)`
(`Pairwise.eq_of_mem_iff`). The compiled code is switched by `@[csimp] divsN_eq_divsS`
(RatRoots.lean) and `@[csimp] divsZ_eq_divsZF` (Kronecker.lean). No decider, statement or proof
changed. Axioms: propext, Classical.choice, Quot.sound.

Effect (`--ref`, main binary → a156): `x^(5/2)(3x + 2)/(49x² + 70x + 25)^(5/2)` refused at
20.9 s → E 1.5 s; `(3x + 2)(9x² + 12x + 4)^(5/2)/(7x + 5)¹³` timeout → E 3.1 s;
`(5x² + 3x + 2)^(3/2)(13x² + 11x + 7)/(19x + 17)⁷` timeout → E 0.2 s;
`1/((3 − 2x)^(21/2)(2x² + x + 1)¹⁰)` timeout → E 4.1 s;
`1/((x² − 2x + 3)^(21/2)(2x² + x + 1)¹⁰)` timeout → E 4.9 s. These are the five new vectors.

### 2. The size gate (`a156BigGate`, CLI/Parse.lean)

The gate measures `PE.a156LogDeg`, the largest degree in `x` of the argument of a logarithm,
read syntactically (integer powers as products, without expanding), and `PE.a156Bits`, the
largest number of bits of a constant. It fires when the degree is over 250 or a constant has
over 120 bits. On the 4985 benchmark vectors and the 4025 answered a152/a153 inputs, the largest
values are degree 323 (one input, `3 log(56994475926865715 (13x + 11)³²³) + 2`, answered only by
`towerAnti` in the default mode, 3 s) and 79 bits. The Rubi `re0xx` family has degrees 323–828
and one constant of 1705 bits.

* `refTextE`, before every route: the gate fires on degree > 400, on bits > 120, or on two or
  more high-degree logarithms (`PE.a156BigCnt`, where a logarithm under a root or an inverse
  counts twice). A single logarithm of degree 250–400 still goes through: `uDecideS` decides
  `(3 log(5x¹⁹) + 2)² log(7 (13x¹⁷ + 11)²³)/x` (degree 391, N, 17 s) and
  `(11x + 7)¹³ log(2 (5x¹⁷ + 3)¹⁹)` (degree 323, E, 19.5 s).
* `integrateCore` (default mode, `--total`): over the gate, only `towerAnti`, and only on trees
  of at most 2500 nodes (`PE.a156Size`). It answers the degree-323 input above. On the 7779-node
  `(3 log(…(13x + 11)³²³) + 2)⁴` it took the whole time limit.
* `integrateTextQuick`: refuses over the gate.

The answer is "outside the class of uDecide (uClass is false)" with the reason, or
"unsupported:" in the default mode. It is a refusal, not a decision, so no theorem is involved.

### 3. `pseudoAnti` bound

`Main.answer` runs `pseudoText` before any time limit starts. On
`1/((3 − 2x)^(41/2)(2x² + x + 1)²⁰)` its rational-root search ran for minutes, even with
`divsS` (`dedup` over the divisors of large smooth numbers). `pseudoAnti` now returns `none` on
trees of more than 400 nodes. The benchmark vectors with one radical have at most 365 nodes, and
the answered survey/Rubi inputs at most 280. That input is now refused at the 16 s limit in the
default and `--total` modes.

### Before / after (25 s limit, main binary at 0451edf vs a156, same machine, load 5–20)

| set | mode | refused ≥ 16 s | refused < 2 s | answered | total time |
|---|---|---|---|---|---|
| Rubi slow (123) | `--ref` | 105 → 71 | 8 → 37 | 7 → 12 | 2792 s → 1948 s |
| Rubi slow (123) | default | 119 → 83 | 0 → 31 | 1 → 6 | 1989 s → 1404 s |
| survey refused late (93) | `--ref` | 42 → 42 | 21 → 22 | 23 → 23 | 1255 s → 1254 s |
| survey refused late (93) | default | 51 → 47 | 2 → 3 | 28 → 32 | 1089 s → 1070 s |

In `--ref`, the 29 inputs the gate stops are refused in 0.03–0.05 s (they took more than 25 s). In
the default mode, 28 of the 33 inputs over the gate are refused in 0.05–0.5 s. `re055`
(`1/√(3 log(…(13x + 11)³²³) + 2)`) takes 8 s in `towerAnti`. Four inputs still take 16 s:
`re037` and `re070` (decided by `uDecideS` in `--ref` at 17–20 s, past the default limit), and
`re079` and `re080` (one logarithm of degree 323 beside `log(13x²³)³`). The reference chain lets
all four through, and the default mode waits for it (`orRefLate`). No input lost an answer. In the default mode, four survey inputs
gained one near the 16 s limit (`f269`, `f521`, `f523`, `s0472`); that is load noise, not this
change.

### Benchmark (4990 vectors: the 4985 plus the five new ones)

| mode | ok | wrong | timeout | changed vs baseline | total time (baseline) | slowest |
|---|---|---|---|---|---|---|
| default (20 s) | 4990 | 0 | 0 | 0 | 2068.1 s (2017.1 s) | 7.43 s |
| `--total` (20 s) | 4990 | 0 | 0 | 0 | 2248.5 s (2187.8 s) | 7.36 s |
| `--ref` (20 s) | 4990 | 0 | 0 | 0 | 1179.7 s (1128.9 s) | 7.24 s |
| `--nocert` (60 s) | 4990 | 0 | 0 | 0 | 1112.3 s (1065.4 s) | 7.15 s |

The five new vectors account for 13–20 s of each total. The remaining 2–4 % comes from the
shared machine's load (5–8 during the runs). The main binary and the a156 binary were then run
side by side on the 4985 old vectors in `--ref`: 1158.5 s against 1157.5 s, with the same
answers.

### Not done

* **The algebraic burners** (`uDecideS` torsion search, `decideCurveQ`, `biquadUText`): see
  above. No shape test separates them from answered inputs. What would help is a cheaper
  torsion search or a time budget inside `uSearch` that is passed down as data.
* **The trusted checks** (`AX.dnf` in `ckC`/`axCheckE` for f0333, f0346, 0504;
  `REL.zeroNFw → AX.nzT` for f0310; `AXS.evD` for f0459) were not touched. `AX.dnf` already has
  a151's `bigN 200000` bound, and lowering it loses answers (a151). A memoized or
  proposal-plus-check `dnf` needs a normal form that can be checked more cheaply than it is
  computed, and none was designed in this round.
* **TrigMu2** (`sin(x+1)cos(x+√2)/(2 + cos x)`, 30 s). Both offsets `1` and `√2` survive any
  single translation `x ↦ x − h`. The tower keeps two independent μ's, so the
  translation-invariance theorem alone would not reduce it to a142's one-μ route. Normal forms
  in ℚ(i)(μ₁)(μ₂) are the remaining route, and they were not attempted.

<!-- a161: append to notes/speed-gates-notes.md (continues the a156 section "The algebraic burners").
The survey of a161 is a separate new file, notes/survey161.md (continues notes/survey152.md),
delivered as /media/bigdisk/rtb-scratch/agents/a161/survey161.md. -->

## a161 (2026-12-18): a search budget for `rtb --ref`, counted in the certificates

a156 left the algebraic burners of `--ref` (`uDecideS → uSearch → Sup…` torsion searches,
`totalRNS → decideCurveQ`, `biquadUText`) alone: no shape test separates them from answered
inputs. a161 passes a budget down to the certificates instead, as data.

### Where the time of a refused `uSearch` goes

`uSearch` proposes `UCert`s whose `KumCert`s end in a front end `FrontSel` (`supPts`, `supMob`,
`hypPts`, `hypMob`, `supPtsO`, `supMobO`) over a number field `M`, with an **order-search bound**
`B` (30, 80 or 140). Running a front end costs (a) the exact torsion search `torsSearch` over the
field (`supPrincipalC`/`colsNF`/`branchCN`; grows fast with the degree of `M`, no fuel argument)
and (b) the torsion oracle modulo two primes `orderSearchR`: one principality test `prinTestR` per
step `m = 1 … B`, the step `m` a linear system growing with `m` (and with the size of the
numbers: `cc044`, over a quadratic field, takes 2.5 s at 40 steps, 5 s at 50, 10.6 s at 60 and
29 s at 80). Sampled on cc032 (`(x+1)(2x⁴−2x³+3x²−x−1)^{1/3}/(1−2x)`): `supPts` over a sextic
field, B = 80, fails after 11.8 s, then the same with B = 140; with B capped at 40 each
certificate takes ≈ 0.4 s.

### Measured step counts (all 5274 vectors)

* A diagnostic executable (not delivered; `a161/diag/A161Diag.lean`) traced every certificate of
  `uSearch` on every vector (20 s limit, uncapped): 350+ vectors are answered by the search;
  the field degree of an answering front end is at most 8 (`v00512` `supPts` deg 8,
  `v00620` `hypMob` deg 8); 79 vectors are answered after certificates with B ≥ 80.
* The 79 rerun with every bound capped at 40: 73 keep their answer; the others need more
  (`v00406` 41–50, `v00511` 81–100, `v00512` 71–80 in the diagnostic).
* **Which answers of `--ref` depend on the search at all:** all 3488 radical vectors under
  `RTB_BCAP=0 RTB_DCAP=0` (every front end cut): 20 change (`root(x⁶+1, 6)`, `root(x⁸+3, 8)`,
  `(√(x²+1)+√(x²+2))²`, `1/(x·∛(x³+4x²+3x+1))`, …); the other 3468 are answered by other routes
  first (v00511 and v00512 among them).
* Those 20 under the budget: 18 answered at 40 steps; **`1/((x−1)∛(x²+1))` needs exactly 44
  steps** (`quotT` → `supPts` over a sextic field) and **`1/(√x+√(x+1)+√(x+2))` exactly 62**
  (a `multi` certificate, `supPts` over an octic field). Distribution of the steps needed by the
  20: ≤ 40 for 18, 44, 62.

### The budget (`CLI/Parse.lean`, `Mixed/UnifiedBudget.lean`)

* `A161Bud ⟨bcap, dcap, mcap⟩`, default `⟨60, 10, 80⟩`: a certificate with a front end over a
  field of degree > `dcap` is not run; the others run with every order-search bound `B` replaced
  by `min B cap`, `cap = mcap` for `biquad`/`biquadT`/`multi`/`multiT` certificates, `bcap`
  otherwise (`a161Cap`, `a161UcCap`, `a161Run`). The margins: 60 > 44 (×1.36), 80 > 62 (×1.29),
  10 > 8. The default mode has no budget; `RTB_BCAP`, `RTB_MCAP`, `RTB_DCAP` change the caps,
  `RTB_NOBUDGET=1` removes the budget.
* `uSearchB bud p τ run := uSearch p τ (a161Run bud run)` is a search like any other, and
  `Uni.uSearchAns search e` (new, `Mixed/UnifiedBudget.lean`) is the first answer of `uRun` on the
  certificates of a search, **without** the fallback `uDecide`. `uSearchAns_spec`: an answer of
  `uSearchAns` is correct for every search (`#print axioms`: `propext`, `Classical.choice`,
  `Quot.sound`).
* `a161Decide` (in `refTextE`, at the `uDecideS` call): an answer of the budgeted search →
  printed as `[certified decision: the value of uSearchAns … under the search budget of --ref
  (uSearchAns_spec …)]`; no answer and a cut certificate (found by a second pass of `uSearch`
  that runs nothing, `a161Over`) and `uClass` → `no answer: search budget exhausted at step N
  (rtb --ref): the front end … over a number field of degree d, with an order search of bound B
  (stopped after N steps | not run: degree over 10), gave no certificate; the default mode runs
  the full search` (N = the cap, 0 for the degree gate); no answer and nothing cut → the existing
  `uDecideS` path, unchanged (the full search ran, so nothing is lost). The refusal replaces the
  fallback `uDecide` only when a certificate was cut.
* Step counts, not time: the same input gives the same answer or refusal on every run.

### Before / after (63 slow inputs of a156's list and the a152/a153 runs, `--ref`, 30 s limit, load 12–17)

| | main 371a78d | a161 |
|---|---:|---:|
| answered | 1 (ra017 E) | 1 (ra017 E) |
| refused by the budget | — | 18 |
| … under 2 s | — | 10 (cc032 is 3.8 s, cc044 9.9 s) |
| timeout 30 s | 62 | 44 |

Refused by the budget (time after, all 30 s timeouts before): f459 0.7 s, ra003 0.8, ra004 0.5,
ra011 1.4, ra012 2.4, ra015 3.4, ri088 1.8, ri108 1.3, ri111 1.3, ri113 0.8, ri114 1.5, s0992
3.8, s1042 0.5, cc032 3.8, cc044 9.9, ra022 20.4, ra023 21.9, s0978 19.9 (the last three: the
degree gate skips their degree-14/16 front ends; the remaining time is spent before them, in
certificates under the caps or in other routes — not profiled).

### Benchmark (5274 vectors, clone at 371a78d + a161, load 12–17)

All four modes: ok 5274, wrong 0, timeout 0, no answer changed against `tests/baseline*.txt`,
nothing over 10 s. Default 2617 s (slowest 9.1 s, `root(2x^6+1, 6)`), `--total` 2624 s (9.0 s),
`--ref` 1717 s (9.4 s), `--nocert` 1266 s; the baselines (quiet Mac) 2130 / 2308 / 1198 / 1130 s —
the difference is the load (12–17, other agents' runs). The 78 new vectors (`# a161`, from the
survey) answer correctly in all four modes, at most 3 s.

### Audit

`scripts/audit/audit.py` (a153) on the clone, `schanuelModules` extended to the seven allowed
module groups: AUDIT PASSED. It found `Mixed/KXPellEExample.lean` and `Mixed/KXMWExample4.lean`
both declaring `Curves.MT.KXEx.A4`, `hchk4`, … (the root module imports both, as with
`KXMWExample5` in 0451edf): `KXPellEExample` now lives in `Curves.MT.KXExPE`. 68 declarations
use `RTB.Schanuel.schanuel`, all in the allowed modules (`Transcendence.SchanuelLog` 14,
`LindemannLinear` 2, `Mixed.SchanuelReal` 9, `RealModel` 12, `RealModelTrig` 19, `LWCheck` 7,
`LWCheckG` 4, `LogConstRw` 1).

### Not done

* **44 of the 63 still time out in `--ref`.** Their time is in front ends the budget does not
  count: the exact torsion search `torsSearch` over fields of degree 6–8 (`quotT` → `supMob` over
  a sextic: ri087, ri089, ri101–ri104, ri109, ri110, ri112, ri122, ri123, 23–30 s per
  certificate; `supMob`/`hypMob` over octic fields: ri099, ri100, ra016, s0717), which has no
  fuel argument and lives in `Mixed/KumSearch.lean` (below `Unified.lean`: a fuel there means
  rebuilding most of the library); and routes before or outside `uDecideS`: trigonometric
  inputs without a `UE` (ri082, ri092–ri095), the `where` curves (f470, f478, f480, f483: the
  `algTextR`/`decideCurveQ` route), several square roots and Chebyshev binomials of two
  linear radicals (ra001, ra002, ra024, ri083–ri085, s0974, s1011, s1023: `biquad`/`multi`
  generation or other `refTextE` routes).
* **`decideCurveQ` and `biquadUText` have no budget.** `decideCurveQ` is reached through the
  fallback `uDecide` (`totalRNS → kumDecideTotalS → integrateKum → decideTotal`) and through
  `algTextR`; a fuel would have to be added to `decideTotal`, which `decideTotal_decides`
  proves complete — a budget there needs a new statement ("answer or out of fuel").
* The budget is not applied to the long-sum path `longSumRef` of `--ref`.
* A deterministic count of the *work* of a step (the size of the linear system of `prinTestR`)
  would refuse cc044 faster than a count of steps; it needs `orderSearchR` to return its
  work, a library change.

## a164 (2026-12-18): where the remaining `--ref` timeouts spend their time; two radicals through their product; roots of one linear polynomial; a split reading

### Profile of the 44 timeouts of a161's list (`--ref`, main binary 34c767e, macOS `sample`, 25 s)

The heaviest path of the main thread, by sampled frames. Nothing loops in the certificate
search itself: `torsSearch` is called with bound 2 (two `supPrincipalC` tests), and the time is
inside one primitive call.

| primitive where the time is | inputs | route that reaches it |
|---|---|---|
| `Sup.branchCN` / `branchStepNF` / `colsNF` (exact torsion test `supPrincipalC` inside `torsSearch`, bound 2) | f470, f480, ra016, ra024, ri092, ri099–ri104, ri110 (and ri082, ri093, ri095, ri109, ri112, ri122, ri123) | `uSearch` → `a161Run` → `uSearchAns` → `supMobFrontA`/`supPtsFrontC` → `superLogDecide` → `torsOr` |
| `NFC.rootsInZ` → `CPoly.squarefreeCheck` (naive extended gcd on norm polynomials) or `ZF.factorSqfree` | ri084, ri085, ri087, ri089, f478, f483, ra001, ra002, ra021, ri094, s0717, s0737, s0984, s0990, s1034, s1041, g018, g040 | `supPtsFrontC` → `nfRoots`, and `decideCurveQ` → `decideLoop` → `stageNF` → `probeMissing` |
| `decideCurveQ` (`Kron.quickIrr`/`factorMod`, `DegCert.ddf`) | ra014, s1022 (and part of f478, f483, ra001, s0990) | `totalRNS` → `kumDecideTotal` → `frontIntegrate` → `elMW` → `decideTotal` |
| `biquadUText` (`kumData`, `comp0`) | ri083, s0974, s1011, s1023 | `refTextE` biquadratic route |
| `KS.frontStages` → `sqrtRootField` → `BigPrime.ddfU`; `Kron.noFactor` | ra022, ra023, s0994 | `integratePE` stages |
| `hypMobFront` → `superFrontMobF` | s0978 | `linRadDecideG` |
| `krDecideC` | s1086 | |

### Item 1 (fuel for `torsSearch`, `decideCurveQ`, `biquadUText`): not done

A step fuel bounds the number of calls, and these inputs make one or two calls that each take
longer than the 20 s limit. The fuel that would help is inside the primitives (`branchCN`'s
column reduction over a sextic or octic field, `squarefreeCheck`'s gcd of norm polynomials of
degree 30–60, `quickIrr`), which are in `Sup/` and `CPoly` below `Unified.lean`. An "answer or
out of fuel" theorem for `decideTotal` would need its fuel threaded through `decideLoop`/`stageNF`
and the `decideTotal_decides` completeness statement restated; a `@[csimp]` faster gcd in a new
module would not reach code already compiled against the old definition. cc044's work-per-step
count needs `orderSearchR` to return its work (a161's note): not attempted.

### Two radicals of one order through their product (`Mixed/UnifiedProdD.lean`)

`prodD D n a₁ a₂` is a161's `uDecideProd` (`root(a₁,n) root(a₂,n) = root(a₁a₂,n)` on the
principal branch, `pSig`) with the decider `D` as a parameter; `prodD_ok : UOK D → UOK (prodD D …)`.
`chebX` is `chebDecide` (Chebyshev's criterion on `xᵐ(a + bxᵏ)^p`) followed by `uDecideX` when the
expression is one root of a two-term polynomial; `prodCheb` = `prodD chebX` when the nodes are
exactly two roots of one order with different radicands. In `refTextE` it runs right after
`chebDecide`. r101 `(x+1)^(−1/3)(x²−x+1)^(−1/3)`: 11.3 s → 0.04 s (`--ref`), 4.1 s by default
(the antiderivative search keeps its 4 s).

### Roots of one linear polynomial (`Mixed/UnifiedLinRoot.lean`)

`linRoot_elem`: in `E` generated over `Kc` by `x` (`x′ = 1`) and `y`, `yᴺ = p₀ + p₁x`, `p₁ ≠ 0`,
every element has an elementary integral (`y′ ≠ 0`; `E = Kc(y)`; rescale by `1/y′`; then
`hasElementaryIntegral_rational_in`, as in `linCurve_elem`). `linRootD` answers `elementary` on a
single node `root(a, N)` with `a` of degree one (`linRootD_ok`); `r2D` is `uDecideR2` with a decider
parameter (`r2D_ok`); `linR2 = r2D linRootD` on two roots of one linear radicand with coprime
orders (`linR2_ok`). ri084 `1/(√x − x^(−1/3))` and ri085: timeout in all modes → 1 ms (`--ref`).

### A quotient split into parts (`a164SplitText`, `CLI/Parse.lean`)

When `refText` has not decided (`a155Decided` false) and the input is `c·∏n/∏d` with one factor of
the numerator a sum of at least two term groups, each term over the denominator (common factors
cancelled) is a part; the reading is checked at ≥ 4 finite sample points (`candPts`, `agree … 6`)
and stated on the answer line, then a127's `termwiseRef` decides the parts. A0517 (Rubi) is
`asinh(x/2)/(3x+1) − 2 log(√(x log(−x−2)+1) + 3)` differentiated: parts `1/((3x+1)√(x²+4))`
(`uSearchAns`), `−3 asinh(x/2)/(3x+1)²` (`conPDecide`) and the logarithmic-derivative term
(`acsDecideP`): elementary in 3.3 s (`--ref`), 4.1 s (default; it timed out before: the default
`integrateText` spends > 600 s in `frontSqrtAutoShow → frontSqrtSumW → elMW → GPoly.hermite`).

### Trigonometric input with two radicals

`integrateCore` skips `torsAnti`/`paramAnti`/`towerAnti` after an "unsupported: trigonometric"
answer when there are at least two radicands and a trigonometric argument (`a164NoAnti`):
the derivative of `(asin(x/2) + asin(x)) sin(3x+2)` (radicals `√(1−x²)`, `√(4−x²)` beside a sine and
a cosine): 3.4 s → 0.08 s, still unsupported (`towerAnti` → `gaussM` spent the 3 s without an
answer; the input is elementary, no route reads it).

### Cluster 7 (c002, g018, g040, genus ≥ 2)

c002: `supPtsFrontC` → `torsOracleC` → `orderSearchR`/`nullSearchF`, in both `integratePE` and
`uDecideS`; g018/g040: `decideCurveQ` → `stageNF` → `probeMissing` → `rootsInZ` →
`squarefreeCheck` (half the samples). With `RTB_NOBUDGET=1` all three run past 150 s in `--ref`:
no clear fix; a faster `squarefreeCheck` (modular gcd) is the first candidate.

## a166 (2026-12-18): the primitives of the torsion test over number fields

### What was measured

Profiles (`sample`, inclusive counts) of the 44 `--ref` inputs that a164 left at the time limit,
plus c002, g018, g040, f002, f021, g025 and `eˣ √(x²+1) √(x²+2)`, on main 8e9625e:

| cost | inputs |
|---|---|
| `branchCN`/`truncPows` (columns of `supPrincipalC`) | f470, f480, ra016, ra024, ri092, ri093, ri099–ri104, ri110 |
| `rankFull`/`linSolve` over the field (exact elimination) | ri082, ri095, ri109, ri112, ri122, ri123 |
| `NFC.norm` (reduction modulo `M`) | 40–75 % everywhere, inside the two above |
| `squarefreeCheck` of norms in `rootsInZ` | f478, g018, g040 |
| `prinTestK` (exact) + `orderSearchR` + `kumData` | f021 |
| `supPtsE` → `torsSearch` → columns | f002 |
| `paramLimC` → `GPoly.hermiteLoop`/`redFrac` | g025 (past 400 s in `--ref` and by default) |
| `curveRdeG` (`rdeColsG`, `nullBasis` over `ℚ`) | `eˣ √(x²+1) √(x²+2)` (49.5 s with `--no-limit`) |

### What changed (all proved equal to the old functions; untrusted parts are checked)

* **`squarefreeCheck` modulo two primes** (`Computable/SqfFast.lean`). `modTest p s`: clear
  denominators, leading coefficient nonzero mod `p`, `squarefreeCheck` over `ZMod p`;
  `coprime_of_mod` (Gauss's lemma, `IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`) lifts
  coprimality of `F mod p` and `F′ mod p` to `ℚ`. `sqfQ s = modTest p₁ (trim s) || modTest p₂
  (trim s) || squarefreeCheck s` with `sqfQ_eq : sqfQ = squarefreeCheck` (`p₁ = 1000003`,
  `p₂ = 999983`). The `trim` matters: `normPoly` is a Lagrange interpolant whose list can end
  in zeros. `rootsInZ` (untrusted) first tries every shift with the modular test alone (`modQ`,
  `modQ_sound`), then the exact test; `factorSqfree`'s recombination skips a candidate whose
  constant term does not divide the polynomial's (an exact filter).
* **Branch jets and powers by Miller's recurrence** (`Algebraic/SupColsFast.lean`). `powSer g n
  a c k`: the coefficients of `g^{a/n}` (`O(k deg g)`, one inversion). `odeOK` checks a candidate
  `U` by `n g U′ = a g′ U` below `X^{ℓ−1}` (with `g` truncated to `ℓ` so long radicands do not
  inflate the check); `ode_uniq` gives `pow_jet : Uⁿ ≡ gᵃ (mod X^ℓ)`. `branchCNF` (the jet
  `g^{1/n}`) and `powsFast` (the powers `Vⁱ` as `g^{i/n}`) fall back to Newton / `truncPows` when
  the check fails; `branchN_unique` gives `branchCNF_eq` and `agreeL_powsFast`. The products
  `(X+α)ᵃ Vⁱ` come row by row (`rowsAux`, `mulXa`; tail-recursive through
  `@[csimp] rowsAux_eq_TR`), only for `a ≤ M / n`. `colsNH_eq : colsNH = colsN`,
  `@[csimp] supPrincipalC_eq_H`. On `1 − x³` over `ℚ`: jets of order 30 / 60, 11 / 87 ms → 2 / 5 ms.
* **The modular rank test first in `torsSearch`** (`Algebraic/SupTorsRed.lean`). `torsSearchK tbl
  ker`: `tbl = redTbl redAt ps` holds the first three primes of `redPs` (1009…1069) where `M`
  has a simple root mod `p` (computed once per search); `modFull` there ⇒ no relation
  (`nullSearch_eq_none_of_modAny`). Otherwise a proposed relation `ker cols` is checked over the
  field (`relOK`, `nullSearch_isSome_of_relOK`), and only then the exact search runs.
  `torsSearchK_eq`, `torsSearchK_spec` (same statement as `torsSearch_spec`).
* **A multimodular relation** (`Algebraic/SupKerNF.lean`, untrusted). Over `𝔽_q[θ]/(M)`,
  `q` a 31-bit prime, the columns are reduced one after another against an echelon basis until
  the first dependent column `f`; the relation with coefficient `1` on `f` is unique, so its
  images agree for good primes; Chinese remainders and rational reconstruction until two
  successive lifts agree (at most 32 primes). ri109 `(1−x³)^{1/3}/(x+1)`: the torsion tests at
  108 columns, degree 6, take 6 primes (185 bits), 1.3 s, where the exact search did not finish.
* **The torsion oracle with the proposal** (`Algebraic/SupTorsRedO.lean`). `prinTestKK`,
  `torsDecideRK`, `torsWithK`, `torsOracleK` with `torsOracleK_eq : torsOracleK redAt ker =
  torsOracle redAt`, `torsOracleK_spec`; `@[csimp] nfRedAt_eq_F`. The front ends of
  `SupMobFront.lean`, `SupMobFrontIota.lean`, `SupFrontOracleFirst.lean` use
  `torsSearchK`/`torsOracleK` with `KerNF.kerNF M`; their specifications are unchanged.
* **`a165FreshSmall` beside an exponential** (`CLI/Parse.lean`): degrees adding up to 4, where
  a165 allowed 2. `eˣ √(x²+1) √(x²+2)`, `e²ˣ √(x²+3) √(x²−x+1)`, `eˣ √(x+1) √(x³+2)`: N in ~1.7–2 s
  in every mode (before: `--ref` "outside the class", default 16 s / time limit).

### Results and what remains (`--ref`, 40 s)

* **f021** `1/(x y) where y³ = −x³ + 2x² − 2x + 2`: timeout (> 25–40 s) → **N in 11.8 s** (all four modes).
* **c002** (1.1 s → 0.7 s refusal in `--ref`), **g018** (2.6 s → 0.6 s refusal in `--ref`), **ri084/ri085** (0.1 s E, via a164).
* **`eˣ √(x²+1) √(x²+2)`** and 4 quartic/cubic exponential-radical vectors: **decided in 1.7–2.2 s** (all four modes).
* **Why most of the 44 `--ref` timeouts remain (> 40 s), and the next bottlenecks:**
  1. **`witW` exact elimination + `TorsFast` wiring** (`ri101`–`ri104`, `ri109`, `ri110`, `ri112`, `ri122`, `ri123`, `ra024`, `ri087`, `ri089`, `f470`, `f480`): `torsSearchK` finds the principal order `N` in ~1.3 s via `KerNF.kerNF`, and then `logJ`/`logJT` calls `witW` (`SupLogAlgo.lean`), which runs `supPrincipalC` → exact `nullSearch` over `NF M` on the 108–380 columns to build `W : BPoly F` instead of reconstructing `W` from `KerNF.kerNF`! Also `Mixed/TorsFast.lean` (`supPtsFrontHF`) still calls `torsSearch` without `KerNF`, and `SupMobFront*` calls `superFrontMobF`/`superFrontPts` (3 evaluations of `tors` per component instead of `superLogDecideF`'s 1).
  2. **Trig-radical substitution `s = sin x` / `t = tan x`** (`ri092`–`ri095`, `ri082`): odd-cosine integrands `g(sin x) cos x` expand through `T = e^{ix}` to degree-4/8 curves over `ℚ(i)` instead of degree-2 conics in `s = sin x`.
  3. **Two linear radicals** (`ra001`, `ra002`, `r106`): `uDecideMobG` (`Mixed/UnifiedMobRad.lean`) only passes `chainU` (omitting `chebDecide` / algebraic curve routes).
  4. **High-degree biquadratics** (`ri083`, `s0974`, `s1011`, `s1023`: `biquadUText` on degree 4–5 radicands), **`s1086`** (`x (e^{-2x-1} - 2)^{1/3}` in `krDecideC`, 36 s), **`g025`** (`GPoly.hermiteLoop`/`redFrac` over a height-2 log tower), and **`f002`** (degree-4 number field + 380-column system).

## a170 (2026-12-18): multimodular `witWK` + single-eval `superLogDecideK`, linear-radical Möbius variable, and exact quotients over log-exp denominators

### What changed (all proved; untrusted proposals are checked exactly)

* **Multimodular logarithmic witness `witWK` and single-evaluation `superLogDecideK`**
  (`Mixed/SupWitFast.lean`, `Mixed/TorsFast.lean`, `Mixed/SupFrontHint.lean`,
  `Algebraic/SupMobFront.lean`, `Algebraic/SupMobFrontIota.lean`,
  `Algebraic/SupFrontOracleFirst.lean`).
  * `witWK ker f n d α β mq N`: forms `cols := colsNH f n d (gammaL α β mq N) (N * ∑ q, mq q)`
    once, tries `ker cols` checked over the field by `relOK cols cs`, and reconstructs `W : BPoly F`
    via `unflatten n d (combCols cols cs)` (`relOK_sound_W` lifts `relOK` directly to `toB W ≠ 0`,
    `degX W ≤ (N * ∑ q, mq q) / n`, `degY W < n`, and `VanishAtN`, avoiding syntactic equality with
    `nullSearch`), falling back to `witW` only if `ker` fails (`witWK_spec`, `witWK_isSome`).
  * `logJTK` and `superLogDecideK`: memoize `torsJ` across `List.finRange (dim F)` once, return
    `some false` immediately on `some none` (`torsJ` skips zero coordinates of the residue vector),
    build each nonzero component's witness once via `witWK`, and pass the memoized array into
    `logMT` (`superLogDecideK_spec`, `superFrontFK_eq`, `superFrontK_spec`, `superFrontPtsK_spec`,
    `superFrontMobFK_spec`).
  * `SupMobFront*` and `TorsFast`: wire `superFrontPtsK (Sup.KerNF.kerNF M)` and
    `superFrontMobFK (Sup.KerNF.kerNF M)` together with adapted `ℚ`-coordinate bases (`adaptBasis`
    on `ptsResiduesZ`/`mobResiduesZ`/`mobResidues`, reducing nonzero residue components from 6 to
    1–2 over sextic fields) into `hypPtsFront`, `hypMobFront`, `supPtsFront`, `supMobFront`,
    `supPtsFrontA`, `supMobFrontA`, `supPtsFrontC`, `supPtsFrontO`, `supMobFrontO`, `supPtsFrontH`;
    fix `ptsShowCore` in `SupMobFront.lean` so antiderivative display memoizes `logJTK` instead of
    re-evaluating `logJ` 12 times inside `logMT`; and add `torsOracleFK` (`prinTestKK` with
    `prinTestRF`, `torsOracleFK_eq`) and `torsSearchK` (`redTbl`) to `TorsFast.supPtsFrontHF`
    (`supPtsFrontHF_eq`).
* **Proved Möbius / linear-radical change of variable** (`Mixed/LinRadMob.lean`, `CLI/Parse.lean`).
  * Because `mobX α β γ δ k` wraps `(α + (−γ) w^k)⁻¹` in `.inv` even when `γ = 0`, `polyOf`
    previously failed on transformed polynomial radicands and `chebMono` failed on `.inv(3 + 0 w²)`.
    `radPolyNorm` (`radPolyNorm_ok`, via `uDecideRNG_spec` + `KS.rootSplit` even when denominator
    factors are constant) normalizes transformed radicands back to `ofPolyU r₀`; `uDecideCGRat`
    (`uDecideCGRat_ok`, via structural rational extraction `monoRat_val`) reduces node-free factors
    to constants for `chebRun`; and `mobInnerD` (`mobInnerD_ok`) chains `chainU`, `chebFastD`,
    `uDecideCGRat`, `uDecideCovF` (`x = u^g`), `uDecideSGR` (superelliptic residues at infinity over
    `ℚ`), and `uDecide` guarded by `smallRadOrdDeg e 2 4`.
  * For two linear radicals of equal or non-dividing orders (`ra002`: two order-6 radicals),
    `MFLin.mfLinRun` (`mfLinRun_spec`) generalizes `MonoFresh` to signed integer powers `root(nᵢ, Lᵢ)^{zᵢ}`
    at a pair of linear radicals (`z₁ > 0`, `z₂ ≠ 0`, `gcd(|z₁|, n₁) = gcd(|z₂|, n₂) = 1`), rewriting
    the product into one fresh radical `root(N, L₁^{e₁} L₂^{e₂})` where one exponent equals `N − 1`
    when `n₁ = n₂` (`e₁ + e₂ = N`), so `radPolyNorm` extracts a single Möbius radical
    `root(6, (3x + 2)/(7x + 5))` and `uDecideMobLin` reduces `ra002` to a rational Chebyshev
    monomial (`linRadMobDecide_ok`).
* **Exact derivatives and certified antiderivatives over transcendental denominators**
  (`Mixed/UnifiedExactNZ.lean`, `CLI/Parse.lean`).
  * `sInv` (`val_sInv`) splits `.inv (a · b)` into `.inv a · .inv b` so multi-factor denominators
    `(-x - 1)(x - 3)(L₁ L₂ + 3)²` invert atom-by-atom; `nf3_of_nf3B` and `nzRec_of_nzRecB` bridge
    bounded `EX.nf3B` (`EX.nfBound`) and `RXN.nzRecB` (`RXN.elimQB`) to exact `LD.nf3` and
    `RN.nzRec_ne`, allowing `exCheckN` (`exCheckN_hei`), `exDecideN` (`exDecideN_spec`), and
    `exAntiFindN` (`exAntiFindN_deriv`) to verify `(q F)′ + ∑ cᵢ uᵢ′/uᵢ` over height-2 logarithmic
    denominators without running `paramLimC` → `GPoly.hermiteLoop`/`redFrac`. Candidate solving in
    `EXSN.candsN` uses rational point evaluation (`ptsRows`) so distinct denominator powers never
    cross-multiply past `EX.rowBound`, and `EXSN.heavyTowerDen` gates height-2+ multi-primitive
    squared denominators out of unguarded `integrateTF`/`uDecideS` fallbacks.

### Before / after on the 22 target inputs (25 s limit, Mac mini)

| id | integrand | before `--ref` | before default | after `--ref` | after default | after `--total` | after `--nocert` |
|---|---|---|---|---|---|---|---|
| `ri101` | `1/((1 - x^3)^(1/3)*(x + 1))` | TIMEOUT (25.00s) | U (16.06s) | **E (2.40s)** | **E (2.20s)** | **E (2.24s)** | **E (1.04s)** |
| `ri102` | `x/((1 - x^3)^(1/3)*(x + 1))` | TIMEOUT (25.00s) | U (16.06s) | **E (3.03s)** | **E (4.06s)** | **E (4.05s)** | **E (1.70s)** |
| `ri103` | `(2 - 3*x)/((x*(1 - 2*x)*(1 - x))^(1/3)*(1 - 3*x))` | TIMEOUT (25.03s) | U (16.07s) | **E (1.38s)** | **E (2.68s)** | **E (2.76s)** | **E (1.46s)** |
| `ri104` | `(5*x^2 + 3*x + 2)/((1 - x^3)^(1/3)*(x^2 - x + 1))` | TIMEOUT (25.01s) | U (16.05s) | TIMEOUT (25.00s) | U (16.05s) | U (16.07s) | TIMEOUT (25.01s) |
| `ri109` | `(1 - x^3)^(1/3)/(x + 1)` | TIMEOUT (25.00s) | U (16.04s) | **E (1.70s)** | **E (4.06s)** | **E (4.06s)** | **E (1.76s)** |
| `ri110` | `(1 - x^3)^(1/3)/(x^2 - x + 1)` | TIMEOUT (25.00s) | U (16.05s) | **E (4.92s)** | **E (5.24s)** | **E (5.80s)** | **E (4.84s)** |
| `ri112` | `(1 - x^3)^(1/3)/(x + 2)` | TIMEOUT (25.01s) | U (16.05s) | U (13.43s) | U (16.05s) | U (16.06s) | TIMEOUT (25.00s) |
| `ri122` | `(x + 1)/((1 - x^3)^(1/3)*(x^2 - x + 1))` | TIMEOUT (25.00s) | U (16.05s) | **E (3.55s)** | **E (4.04s)** | **E (4.87s)** | **E (3.49s)** |
| `ri123` | `(x + 1)^2/((1 - x^3)^(1/3)*(x^3 + 1))` | TIMEOUT (25.00s) | U (16.05s) | **E (3.65s)** | **E (4.05s)** | **E (4.92s)** | **E (3.45s)** |
| `ra024` | `(7*x + 5)/((3*x + 2)*(27*x^3 - 8)^(1/3))` | TIMEOUT (25.00s) | U (16.05s) | **E (1.77s)** | **E (4.06s)** | **E (4.07s)** | **E (1.85s)** |
| `ri087` | `1/((x^3 - 1)*(x^3 + 2)^(1/3))` | TIMEOUT (25.00s) | U (16.05s) | **E (8.72s)** | **E (9.03s)** | **E (9.93s)** | **E (8.89s)** |
| `ri089` | `1/((x^3 + 3*x^2 + 3*x)*(x^3 + 3*x^2 + 3*x + 3)^(1/3))` | TIMEOUT (25.00s) | U (16.05s) | **E (8.83s)** | **E (9.09s)** | **E (9.93s)** | **E (9.01s)** |
| `f470` | `x*y/(y + x) where y**3 = -x**3 + 2*x**2 + 3*x + 1` | TIMEOUT (25.02s) | TIMEOUT (25.01s) | TIMEOUT (25.01s) | TIMEOUT (25.01s) | TIMEOUT (25.01s) | TIMEOUT (25.01s) |
| `f480` | `1/(x + 1)/(y + x) where y**3 = -3*x**3 - 2*x**2 - 1` | TIMEOUT (26.38s) | ? (24.56s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) |
| `f021` | `1/(x*y) where y**3 = -x**3 + 2*x**2 - 2*x + 2` | N (12.27s) | N (12.18s) | **N (11.64s)** | **N (11.40s)** | **N (11.48s)** | **N (12.02s)** |
| `f002` | `1/(x + 2)/(y + 1) where y**2 = 3*x**4 + 2*x**2 - x + 3` | TIMEOUT (25.00s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) | TIMEOUT (25.00s) |
| `r106` | `(3*x + 2)^(3/2)/(7*x + 5)^(7/6)` | TIMEOUT (25.00s) | U (16.06s) | **N (0.04s)** | **N (0.04s)** | **N (0.04s)** | **N (0.04s)** |
| `ra001` | `1/((3*x + 2)^(5/2)*(7*x + 5)^(7/6))` | TIMEOUT (25.00s) | U (16.06s) | **N (0.04s)** | **N (0.04s)** | **N (0.04s)** | **N (0.05s)** |
| `ra002` | `(7*x + 5)^(11/6)/(3*x + 2)^(7/6)` | TIMEOUT (25.00s) | U (16.05s) | **N (0.04s)** | **N (0.05s)** | **N (0.05s)** | **N (0.05s)** |
| `s0717` | `(3 - x)**(1/4)*sqrt(-2*x**3 + x**2 - 3*x - 2)` | TIMEOUT (25.00s) | U (16.04s) | **N (0.04s)** | **N (0.05s)** | **N (0.04s)** | **N (0.04s)** |
| `s0737` | `(2*x + 3)**(1/5)*sqrt(3*x**2 - 3*x - 3)` | TIMEOUT (25.00s) | U (16.05s) | **N (0.04s)** | **N (0.04s)** | **N (0.04s)** | **N (0.04s)** |
| `g025` | `3*((-x-1)*(x-3)*(x-1)*(L1*L2+3) + ...)*exp(x)/((-x-1)*(x-3)*(L1*L2+3)**2)` | TIMEOUT (25.00s) | U (16.03s) | **E (0.14s)** | **E (0.15s)** | **E (0.15s)** | **E (0.15s)** |

### Not done, and why

1. **Final exactness linear system `exactTest` over `NF M` (`ri104`, and the 8–9 s tail of `ri087`,
   `ri089`)**: On `ri104` `(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))`, `witWK` reconstructs the
   logarithmic witnesses `Wⱼ` over the sextic field in ~1.5 s, after which `superLogDecideK` calls
   `exactTest` (`Algebraic/SupLogAlgo.lean`) → `CPoly.linSolve` over `NF M` on the degree-bounded
   exactness basis `basisN n (deg f) (boundH + n)` (~150–200 columns over `ℚ[θ]/(M)` when `D` is
   quadratic or cubic). Adding a multimodular `linSolveNF` proposer for `exactTest` checked by
   multiplying out `M · f · v′ = T` in `BPoly (NF M)` is the direct next step.
2. **`orderSearchR` in `Algebraic/SupRedOrder.lean` (`ri112`, `f470`, `f480`, `f002`, and ~10 s of
   `f021`)**: `TorsFast.prinTestRF` uses linear-time `colsNG` + `KerP.kerModP` over `𝔽_p`, whereas
   `orderSearchR` (called by `SupTorsRedO.torsOracleK` in `SupMobFront*`, below the `SupMobFront`
   import cut) still calls `prinTestR` = `nullSearch (colsN ...)` (quadratic jet powers + one
   elimination per column) up to `bound = 80` orders × 2 primes = 160 times when a divisor is
   non-torsion (`N`). In addition, `radCurveText` (`CLI/Parse.lean`, used for `... where y^n = ...`
   inputs `f470`, `f480`, `f002`) invokes `refTextE` without passing `a161DefBud`, so the 60-step
   certificate budget does not cap `... where ...` curve inputs. Replacing `prinTestR` inside
   `orderSearchR` via `@[csimp]` (or wiring `torsOracleFK` into `SupMobFront*`) and passing
   `a161DefBud` in `radCurveText` will address both.

Continues `notes/speed-gates-notes.md` (after `## a166`, resolving bottleneck #2 on `ri092`–`ri095`, `ri082`, plus `r504` and `r507` from `notes/survey161.md` cluster 1).

## a171 (2026-12-18): trigonometric-radical parity substitutions, `L = tan u` beside `(c(1 + L²))^{1/n}`, and `acos L` / `asin L` beside linear square roots

### Why the seven inputs failed or timed out

* **`ri092`–`ri095` and `ri082`** (trigonometric radicals):
  `(sin² x + 5 cos² x)^{5/2} cos x`, `(−5 sin² x − cos² x)^{3/2} cos x`,
  `cos x cos(2x)/(2 − 5 sin² x)^{3/2}`,
  `(−2(sin x − 1) cos³ x + sin x cos(2x))/(√(sin² x − 5) sin² x)`, and
  `cos² x/√(cos⁴ x + cos² x + 1)`.
  In `default` and `--total`, `integratePE` / `radTrigDecide` only substituted `u = tan(c x)` when
  the trigonometric functions were already written as `sin/cos`, and otherwise fell back to the
  half-angle substitution `u = tan(x/2)`, doubling the degree of every trigonometric polynomial
  inside a radical (e.g. `cos⁴ x + cos² x + 1` became a degree-8 hyperelliptic radicand in `u`).
  In `--ref` and `--nocert`, `vsub` (`vDecideX`, `Mixed/UnifiedSinSub.lean`) required a literal
  top-level factor `cos x` or `sin x` with argument `x` alone (`a = 1`, `b = 0`) and routed only to
  `uDecideKA` / `uDecideX` (missing Chebyshev/biquadratic/denominator-clearing routes and `ri095`'s
  sum of an odd-`cos` term and an odd-`sin` term), so all five fell through to `T = e^{i x}` over
  `ℚ(i)` and exceeded 25–40 s.
* **`r507`** `(3x + 2)² atan(3x + 2)/(9x² + 12x + 5)^{1/3}` (`notes/survey161.md`, cluster 1):
  `9x² + 12x + 5 = 1 + (3x + 2)²`, an arctangent of `L = 3x + 2` beside a cube root of `1 + L²`.
  `Mixed/TanSub.lean` handled only `n = 2` (`√(1 + L²)`), and after `W = (1 + i L)/(1 − i L) = e^z`
  the cube root `Y = (W + 1)(1 + L²)^{1/3}` satisfies `Y³ = 4 W (W + 1)` over the exponential level
  `W` with denominator powers of `W + 1` (a factor of `A(W) = 4 W (W + 1)`, not a full power of
  `A(W)`).
* **`r504`** `√7 √x / (3 acos(5x) + 2)` (`notes/survey161.md`, cluster 1):
  combines the arccosine node `2 atan(√(1 − 25x²)/(1 + 5x))` (in an affine denominator
  `3 acos(5x) + 2`), the linear radical `√x`, and the constant radical `√7`, so `default` reported
  "several different radicals" and `--ref` reported "outside the class of uDecide".

### What was proved and wired

1. **`Mixed/TrigSinSub.lean`** (`Uni.trigSinCosTan_spec`):
   - `Uni.hei_of_uok`: any `UOK` decider returning `some true` on `e` yields
     `HasElementaryIntegral (UE.val x ρ e)` in *any* differential field realizing `e`, without
     needing `UE.Gen` (restrict to the `DerivClosed` subfield generated over the constants of `E`
     by `x` and `ρ(e.nodes)`, apply `UOK`, and lift back by `HasElementaryIntegral.over_ext`).
   - `Uni.sinCosSubG_spec` & `Uni.sinCosSubG_hei`: two-state parity reading `parV` in `C` (`b = true`,
     `u = S`, `S′ = a C`, `C² = 1 − S²`) or `S` (`b = false`, `u = C`, `C′ = −a S`, `S² = 1 − C²`)
     for any `a ∈ ℚ \ {0}`, rescaling the derivation by `(±1/(a V))` and adjoining the complementary
     trig generator and `x` (`x′ = 1`, primitive) as a two-step elementary tower for the `false`
     direction (`HasElementaryIntegral` equivalence when `TE.Gen` holds, and unconditional
     `HasElementaryIntegral` on `some true` without `TE.Gen`).
   - `Uni.tanSubG_spec` & `Uni.tanSubG_hei`: two-state `C`-parity reading `parTan` in `t = S/C`
     (`S = t C`, `C² = (1 + t²)⁻¹`, `(a(1 + t²))⁻¹ dt/dx = 1`), handling arbitrary even-degree
     combinations such as `cos² x / √(cos⁴ x + cos² x + 1)`.
   - `Uni.trigSinCosTanG_spec`, `Uni.trigSubUD_ok`: combines `chebDecide`, `bqPartD` (`uDecideKA`,
     `uDecideORX`), `uDecideKX`, and denominator clearing inside radicals (`RSQ.sqRun`), plus
     top-level parity distribution `splitTermsTE` (`HasElementaryIntegral.add` + `trigSingleG_hei`
     when every distributed term is decided elementary, deciding `ri095`).
2. **`Mixed/TanSubRad.lean`** (`Differential.SuperData.four_dl_branch`,
   `Curves.MT.MTower.krDecideBr_correct`, `Curves.MT.Front.rootCompBr_spec`,
   `Uni.uDecideKRBr_spec`, `Uni.ext_const_sq`, `Uni.TNR.tnRadDecide_spec`):
   - `SuperData.four_dl_branch` and `MTower.krDecideBr_correct`: on `yⁿ = A(t)` over an exponential
     level `t` with `A(0) = 0`, `A` squarefree, and `gcd(n, deg A) = 1`, `(0, 0)` is the unique
     place above `t = 0` (`ordAt t = n`). Any `w ≠ 0` with `Supp w` (no zeros or poles over `t ≠ 0`)
     makes `wⁿ t⁻ʳ` (`r = ord_{(0,0)} w`) have order `0` at every finite place, hence constant
     (`const_of_ordAt_zero`), so `four j (dl w) = 0` for all `0 < j < n`. `rootCompBr` factors
     `A(t) = t^r A₁(t)`, strips `A₁` and `t` separately from a component denominator, and pads the
     numerator by `t^{r l − u}` so denominators dividing `t^u A₁(t)^l` (such as `(W + 1)^4` with
     `A(W) = 4 W (W + 1)`) reduce directly to one `rdeOKFr` call with no cyclotomic field or torsion
     oracle (`uDecideKRBr`).
   - `Uni.ext_const_sq`: reusable finite constant quadratic extension `F(√κ)` in `Type` (`κ ∈ ℚ \ {0}`,
     `AdjoinRoot` of an irreducible factor of `X² − κ`, `isElementaryExtension_of_finiteDimensional`,
     `γ² = κ`, `γ ≠ 0`, `γ′ = 0`).
   - `Uni.TNR.tnRadDecide`: in `E(i)` (`i² = −1`), `z = 2 i atan L`, `W = (1 + i L)/(1 − i L)`,
     `Y = (W + 1) root(n, c(1 + L²))` (`Yⁿ = 4 c W (W + 1)^{n − 2}`) under `((1 + L²)/(2 i p)) d/dx`,
     with a two-state `i`-parity reader `sgW`, routed to `uDecideKRBr`, `uDecideRPF`, `uDecideSQ`,
     `uDecideBr .x`, `uDecideS`.
3. **`Mixed/AcosRadSub.lean`** (`Uni.ACR.acosRadDecide_spec`):
   - `stripConstRoots_val`, `deriv_eq_zero_of_pow_rat`: top-level constant roots `root(k, r)`
     (`k ≥ 1`, `r ∈ ℚ \ {0}`) have nonzero constant values in `E` and factor out cleanly.
   - Two applications of `ext_const_sq` adjoin `i` (`i² = −1`) and `γ` (`γ² = 2 p / cₓ`) to `E`;
     with `u₀ = val (AT.arcU ac L)` (`u₀′ = p / C`, `C = √(1 − L²)`), `z = i (u₀ + β / α)`
     (matching any affine arc subterm `b₀ + a₀ · arc` discovered by `arcLinOf`) and
     `T = L − i C = exp z` under `(−i C / p) d/dx`, `θ = γ T √(d₀ + cₓ x)` satisfies
     `θ² = T (T² + b_mid T + 1)`. A `(Bool × Bool)` `(i, γ⁻¹)`-parity reader `sgT` produces a
     `ℚ`-coefficient `UE` in `z`, `T`, `θ`, decided by `acosRadUD`.
4. **CLI wiring** (`RischTragerBronstein/CLI/Parse.lean`):
   - `a171TrigSubText` (using `polyBase`/`polyRatio` to extract any common linear angle `q + a x`
     across integer-multiple trig arguments, plus optional certified antiderivative display in
     `u = sin(…)` / `cos(…)` / `tan(…)`): wired after `vsub` in `refTextE` (before `trigV` and
     `half`), before `totalPE` / `integratePE` half-angle expansion in `totalText`, `integrateCore`,
     and `integrateTextQuick`, and in `a171Late`.
   - `a171TanRadText` and `a171AcosRadText`: wired in `a171Late` (`refText`) and after
     `rootTrigDecide` in `integrateCore` and `integrateTextQuick`.
   - New modules for `RischTragerBronstein.lean`:
     `RischTragerBronstein.Mixed.TrigSinSub`,
     `RischTragerBronstein.Mixed.TanSubRad`,
     `RischTragerBronstein.Mixed.AcosRadSub`.

### Before / after on the seven target inputs and four-mode benchmark

| id | integrand | before (`--ref` / `default`) | after (`default` / `--total` / `--ref` / `--nocert`) |
|---|---|---|---|
| `ri092` | `(sin(x)^2 + 5*cos(x)^2)^(5/2)*cos(x)` | > 25 s timeout / 16 s limit | **E** (0.32 s / 0.35 s / 0.04 s / 0.04 s; antiderivative in `u = sin(x)`) |
| `ri093` | `(-5*sin(x)^2 - cos(x)^2)^(3/2)*cos(x)` | > 25 s timeout / 16 s limit | **E** (0.05 s / 0.05 s / 0.04 s / 0.04 s) |
| `ri094` | `cos(x)*cos(2*x)/(2 - 5*sin(x)^2)^(3/2)` | > 25 s timeout / 16 s limit | **E** (0.08 s / 0.08 s / 0.06 s / 0.07 s) |
| `ri095` | `(-2*(sin(x) - 1)*cos(x)^3 + sin(x)*cos(2*x))/(sqrt(sin(x)^2 - 5)*sin(x)^2)` | > 25 s timeout / 16 s limit | **E** (0.07 s / 0.08 s / 0.07 s / 0.07 s; parity split) |
| `ri082` | `cos(x)^2/sqrt(cos(x)^4 + cos(x)^2 + 1)` | > 25 s timeout / 16 s limit | **E** (1.06 s / 1.09 s / 0.95 s / 0.40 s; `u = tan(x)`) |
| `r507` | `(3*x + 2)^2*atan(3*x + 2)/(9*x^2 + 12*x + 5)^(1/3)` | `outside the class` (0.31 s) / `unsupported` (0.50 s) | **N** (2.00 s / 2.94 s / 2.26 s / 2.19 s) |
| `r504` | `sqrt(7)*sqrt(x)/(3*acos(5*x) + 2)` | `outside the class` (2.33 s) / `unsupported` (2.60 s) | **N** (0.07 s / 3.53 s / 2.55 s / 1.39 s) |

Four-mode benchmark on 5529 vectors (5514 baseline + 15 new a171 vectors; zero changed answers against `tests/baseline*.txt`):
* `default` (20 s): `ok 5529, wrong 0, timeout(20s) 0, no answer/rejected 0` (2390.3 s, slowest 8.67 s)
* `--total` (20 s): `ok 5529, wrong 0, timeout(20s) 0, no answer/rejected 0, outside the class 0` (2593.1 s, slowest 8.80 s)
* `--ref` (20 s): `ok 5529, wrong 0, timeout(20s) 0, no answer/rejected 0, outside the class 0` (1371.3 s, slowest 7.99 s)
* `--nocert` (60 s): `ok 5529, wrong 0, timeout(60s) 0, no answer/rejected 0, outside the class 0` (1363.7 s, slowest 8.79 s)
