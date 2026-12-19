

## a179 (2026-12-19): gates, normalizations and cheap readings — survey174 causes 4, 7, parts of 1 and 5

Continues `notes/survey174.md` (a174's `notes-survey174.md`; the section "The 64 default-mode
non-answers of the new sample, by cause, ranked"). Files: `Mixed/CheapRead179.lean` (new),
`CLI/Parse.lean` (`a179…`), `Main.lean`. Measured on the Mac mini, clone of main eb9fae4, load 9–30.

### 1. What was wrong in the survey's diagnosis

* **n002, n004, n013 need no Risch equation.** The survey proposed an ansatz `∫ = R θʲ` reduced to a
  Risch differential equation over the two transcendentals. The proved decider `Uni.RTX.rtDecideE`
  (`rtDecideE_spec`: an exact derivative plus logarithms and arctangents, the candidates of the
  library `RTS.cands`, checked in normal forms) already decides the three inputs in 1–90 ms; the gate
  `Uni.xlRefuse` stood before it in `refTextE` (`xlS`) and in `Main.answer` (`xlRefuseText`).
  `PE.a179XlExact?` runs `rtDecideE` (under its own gate `rtGate`) on the inputs that `xlRefuse`
  refuses, before the refusal; nothing else changes (an input that `rtDecideE` does not decide is
  refused as before, 1–90 ms later). In the default mode the answer carries the checked
  antiderivative of `towerText` (`Lev.spec`), e.g. `x ∛(eˣ + log x)`.
* **n232 is not a sum of parts without a common node**: `tan x` and `sin x/x` share the pair
  `sin x`, `cos x`, so `termGroups` gives one group and `termwiseRef` does not apply. What holds is
  the nested case of the same theorems: the nodes of `sin x/x` are among those of the other term,
  whose field is the field of the sum. `termwise_not (N) … (f₁ : N) (f₂ : E)` asks exactly this
  (`f₁` not elementary over the subfield `N`, `E` generated over `N` by steps, `f₂` elementary over
  `E`). `a179SplitText`: the terms whose nodes are not all the nodes of the sum (`small`) are
  grouped by common nodes and decided each in its field; the other terms together, in the field of
  the sum. With no term over the whole field it is `termwiseRef`'s case, now also reached when a
  part is nested more than three times (n234: `refTextP` then decided the whole only).
  n238 is not decidable this way: its first part alone gets no answer (two radicals over `log(−x)`
  beside `asinh`).
* **f027 needs only the merge** `√(x+1) √(x+3) = √(x²+4x+3)` (the radical of `acosh(x+2)`);
  `2√(x²/4+1)` is read by the chain as it is. **f006 and r2002 are not behind a normalization**:
  `(2x² − √(x⁴+4x²+3) acosh(x²+2))/(x² √(x⁴+4x²+3))` (f006 with the product merged) and
  `(5 exp(7 log 2 √(13x+11)/√(187−221x)) + 3)²/(121−169x²)` (r2002 with `2^w = exp(w log 2)`) get
  no answer either (16 s limit; `--ref` outside in 0.4 s for r2002): a primitive over a genus-1
  curve, and an exponential of an algebraic function over a conic.

### 2. The readings (`Mixed/CheapRead179.lean`, namespace `Uni.CR179`)

Identities of the real functions `rv` (real logarithm, principal real roots), as a163's
`InvCompRead.lean`: `logRoot_rv` (`0 < a`), `logMul_rv` (`p = a b`, `a, b ≠ 0`), `rootMul_rv`
(`p = a b`, `a, b ≥ 0`), `rootDiv_rv` (`p = a/b`, `a, b ≥ 0`), `rootCst_rv`, `rootPow_rv`, and
`replU_rv` (a subterm replaced by a term of the same value). `logRoot_cpx`: `Log(a^{1/n}) = Log(a)/n`
for the principal complex branches, every `a ≠ 0` — needed for g063 `√x log(√(−3x−2))`, whose real
domain is empty. `radCurve_root`, `sqCurve_root`: the algebra of the `where` reading, in any field.
The hypotheses `p = a b`, `p = a/b` are equalities of values; the tool establishes them as
polynomial identities (`a179Factor`: exact divisions; `PE.rat?` and a gcd for the quotient) and
checks the whole reading at sample points (`peGuard`).

Where the hypotheses hold: the factors are arguments of other logarithms, or radicands of other
radicals, of the input, so they are positive on the real domain of the input. For the radical of a
quotient the reading holds where numerator and denominator are both positive; where both are
negative the input is the reading with other roots of the same radicands, which the decision (for
every realization of the root nodes) covers.

Order and termination (`PE.a179Rd`, at most six steps): a split of a radical is not followed by a
merge, nor the radical of a quotient by the quotient of radicals (the first version looped between
`root(N/D) → root N/root D` and `root(a)ʲ/root(b)ʲ → root(a/b)ʲ` and returned n121 unchanged).

Early or late: every reading runs only when the chain gave no decision (`a179Late`, outermost in
`refText`; the suite has no vector without a decision, so no vector reaches it), except
`log(root(a, n)) = log(a)/n` beside another radical (`a179Pre`, before every mode), because g063
does not end in the chain (25 s in `--ref`). Six suite vectors are read by `a179Pre` (four with
`log((−x²−2x−1)^{1/4})` beside `asin(x/3)` and `x^{4/3}`, `log((x²+3)^{1/4})/(x log(√(x+1))) + …`,
`log((x+1)^{1/4})/(x+1) + 1/(√(1−x²) asin x)`); their answers are unchanged in the four modes.

### 3. `where` curves with exponentials or logarithms

`whereParts` asks for a polynomial curve and a rational integrand in `x`, `y`. `a179WherePre`
(in `Main.answer`, before every mode, only when `whereParts` fails) reads `F − G` as a polynomial in
`y` (`PE.a179YC`, coefficients trees without `y`, simplified by `PE.a179Simp`), and accepts
`c yⁿ + c₀` and `c y² + c₁ y + c₀` with `c` a nonzero rational. The integrand with
`y = root(−c₀/c, n)`, resp. `root(b²/4 − c₀/c, 2) − b/2`, is printed, parsed back, checked at sample
points, and answered by the mode as an ordinary input. A first version decided the read integrand
inside `algTextR` with the reference chain: that runs before the time limit of the default mode,
and the two generator artefacts of survey161 (`y eˣ/y where x y + y² = …`, `y log x/y where y³ = …`)
went from an immediate refusal to more than 25 s; as a reading before the mode it is under the
mode's limits, and the default mode prints its antiderivative. Factors common to the numerator
and the denominator are cancelled when `c₀ ≠ 0` (`y ≠ 0` on the curve), which answers the two
artefacts (E: the integrands are `eˣ` and `log x`). Why this is the
decision on the curve for every root: `UE.Realizes` asks of a root node only `ρ(root(a, n))ⁿ = a`,
so every root of the radical's equation is a realization, and every root `y` of the curve gives one
(`radCurve_root`, `sqCurve_root`). There is no separate theorem of the shape of `radDecideD_spec`
(which is stated for curves over `ℚ[x]`, `BPoly ℚ`): the statement used is the decider's own, read
with this remark. **n035** (`y³ − 3y = log x`): not a radical after a Tschirnhaus shift; the
non-Kummer deciders (`Mixed/FrontNK*.lean`, `NK*.lean`) have no hook in `CLI/Parse.lean` at all
(no route of `refTextE` calls them), and their front end takes a curve over the constants
(`MTower Fc`), not a cubic over `ℚ(x, log x)`: a new front end, not a missing route.

### 4. The 4 s wait (`withThree`, `msE` in `Main.lean`)

`withThree` takes a certified "elementary" of the decision routes (`refOr`) only from `msE = 4000`
on: until then it waits for the full computation, which may bring an antiderivative. Measured on the
1714 suite vectors with label E and a baseline time in 0.12–4.6 s (`chk/mse_default.tsv`,
`chk/val_default.tsv`): with `RTB_MSE=0`, 782 answers come from the decision routes; with the
default `msE`, 568 of these are full answers with an antiderivative that arrives before 4 s, 101 are
full answers without one, and 113 are waits (the certified "elementary" taken at 4 s). The tag of
the deciding function does not separate the kinds (`uDecideS`, `uDecideKA`, `uDecideHL`,
`uDecideMob`, `nqDecide`, `linR2` occur in both; only 40 waits have a tag that never loses an
antiderivative). The predictor "the certified antiderivative alone (`towerText`) has ended without
one" — implemented as `RTB_EARLYE=1` — ends 90 of the 113 waits earlier (median 0.41 s, at most
3.6 s) and loses the antiderivative of 59 answers (those whose antiderivative comes from a decision
route of `integrateText`, not from `towerAnti`: `log(x + √(x²−x−2))`, `x √(x + √(x²+x+1))`,
`exp(6x) sin(3x)`, `log(x⁴ + x⁻⁴)`, …; a grace period does not help: the full answer arrives up to
seven times later than the two other computations); 23 waits remain (`towerText` itself runs past
4 s). Of the survey's 13 inputs, six are no waits in the default mode on this machine (0.2–1.1 s,
answered by `towerText`), three end at 0.2–0.7 s with `RTB_EARLYE=1` (n130, n197, r1201), four stay
at 4 s (n030, n046, n058, r1200).
Since no certificate tag of the suite may
change, the default is unchanged and the switch is opt-in. In `--total` (`withTwo`, no third
computation) nothing was changed; 12 of the survey's 13 inputs wait there.

### 5. Not done

* Fractional powers of sines and cosines (r4000, r4002, r4003, r6000): with `u = sin x`,
  `cos^{1/q} x = (1 − u²)^{1/(2q)}` is one radical `w`, `dx = du/w^q`, so every rational function
  of `sin x` and `cos^{1/q} x` is a rational function on `w^{2q} = 1 − u²`; `parV` of
  `Mixed/TrigSinSub.lean` reads integer powers of the complementary function only, and its proofs
  (`sinCosSubG_spec`) would have to carry the root node. a177 works in that file.
* n020 (time), n238, f006, r2002, n035 (above); the wait of `--total`.
* n232 and n234 take 10–14 s (the chain first fails on the whole in 8–9 s): no vector for them.
