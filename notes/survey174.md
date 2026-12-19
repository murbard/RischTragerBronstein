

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

<!-- Continues notes/survey174.md (the item "fractional powers of trigonometric and hyperbolic
functions": r4000, r4002, r4003, r6000, listed as not done by a174 and a179), and
notes/speed-gates-notes.md (after the a171 section: the parity reading `parV`). -->

## a184 (2026-12-19): fractional powers of sines, cosines and hyperbolic functions

### What failed and why

* r4000, r4002, r4003 (`cos(a x + b)^(p/3)` times a polynomial in `cos`, or over `√(2 sin + 2)`):
  a171's `sinCosRead` answers only when `parV` returns the odd parity (`g(U) V`, so that
  `dx = dU/(±aV)` leaves no `V`). An expression even in `V` needs `√(1 − u²)` in the integrand, and
  a root of `V` itself (`cos^(1/3)` read in `u = sin`) was refused by `parV` (`root` of an odd
  reading). The half-angle routes (`hDecideX`, `trxH`) do decide some of these, slowly
  (`(7cos²3x − 4) cos(3x)^(1/3)`: 11 s) or not at all (`cos(x)^(1/3)`: outside in 12 ms).
* r6000 (`2^(1/3)/(2 sinh(5x + 3)^(2/3))`): `1/sinh(x)^(2/3)` was decided (`depDecide`, function
  semantics) and a158 reads translations, but nothing read `x = y/5` (a162 proved
  `hei_affR`/`hei_scaleX`; no route used them), and nothing took the constant `2^(1/3)` out
  before a decider of the function semantics.

### What was done

* `Mixed/TrigFracPow.lean` (1154 lines). `gradV b q : TE → Option (ℕ × UE)`: the degree `j` in
  `r` and the coefficient `g(u)`, with `r^q = V`, `r^(2q) = 1 − u²`; products add degrees and
  reduce by `r^(2q) = 1 − u²`, inverses give `2q − j` over `1 − u²`, sums need equal degrees, the
  node `root(V, q)` (`q ≥ 2`) has degree `1`, every other node needs an argument of degree `0`.
  `fracE0`: `±a⁻¹ g(u) r^(j−q)`, with `r^s = Z^(s/d)`, `Z = root(1 − u², 2q/d)`, `d = gcd(s, 2q)`
  (for `j < q` the inverse of `r^(q−j)`), so that the decider in `u` sees `(1 − u²)^(1/3)` and not
  the sixth root to the fourth power, which no decider normalizes. `fracRho` realizes every
  `root(1 − u², k)`, `k ∣ 2q`, by `r^(2q/k)`. `fracOK`: `a ≠ 0`, `q ≥ 1`, the node `root(V, q)`
  present for `q ≥ 2`, the reading injective on the nodes, no node of the input read as a root of
  `1 − u²` of order dividing `2q`, positive root orders. `fracPowG_spec`: for every `UOK D`, the
  value of `D` on `fracE0` is the decision for the input; proof as `sinCosSubG_spec` (the shadow
  node is `root(1 − u², 2q)` with the value `r`, then `subG_spec` twice: `r` a root, `a x` an
  arctangent of `±u/V`, `V = r^q`). The lemmas `gradV_nodes`, `gradV_nodes_fwd`, `gradV_node`,
  `gradV_val` mirror `parV_*`.
* The decider in `u`: `fracPowUD = linRadMobDecide, trigSubUD`, then the same behind `cfRun`
  (`cfPlan`): `linRadMobDecide` first (r4000 without its constant: 10.1 s in `--ref` with
  `trigSubUD` first, 2.6 s with this order, of which 2.5 s are the chain before the route).
* The CLI tries `(b, q)` for `b = cos` then `sin` and `q = 1` then the orders of the nodes
  `root(V, q)` of the input.
* `Mixed/CstFactorRead.lean` (239 lines): `isCT`, `splitC`, `splitC_spec`, `hei_splitC`, on the
  pattern of a168's `hei_shiftRead` (`DS_eq_of_mem`, `hei_congr_DS`, `hei_const_mul_iff`). The
  module does not use `RTB.Schanuel.schanuel` (the corollary with `uok_real` was left out for
  that reason), so nothing is added to `schanuelModules`.
* `a184AffText` uses a162's `hei_affR` with `k = 1/κ`, `s = −c/κ`; the read expression is the
  literal `substX`, so its arguments print as `5*(1/5*x + -3/5) + 3`; the chain normalizes them.

### Measurements (Mac mini, `--ref`, before → after)

See `before-after-ref.txt` in the agent directory. cos(x)^(1/3): outside 12 ms → N 13 ms;
r4003: outside → N 22 ms; r4002: outside → N 63 ms; r4000: outside 7.7 s → N 7–12 s
(2.6 s without the constant); r6000: outside 0.9 s → N 1.8 s.

### Left

* `exp(exp(exp(x))) cos(x)`, `exp(exp(x) + exp(exp(x))) sin(2x)`: `TrigExp2Sum` needs the
  characters `q + i s` with `q, s ∈ ℚ[x, v₁, v₂]`, `q ≠ 0`; `topNodeInfo` reads `exp(i r)` with
  `r` free of `i` only, and `hom_exp2Base`, `kappa_zero_SQ3` are stated for `i s` only. A
  restatement of `xe2TryBases_spec` (460 lines) and of its transcendence lemma is needed. Not
  started.
* `cos(x) tan(exp(exp(x)))`: `no_liouville_exp_point` is general (`θ′ = ηθ`, `θ` transcendental
  over `F`), but its use needs `θ = exp(2i e^{e^x})` transcendental over
  `F = ℚ(i)(x, e^{ix}, e^x, e^{e^x})` with no new constant, and tower codes for `F` to check that
  `cos(x)/(2i e^x e^{e^x})`-type residues are not constant; `LaurentLogDecide` has codes for
  `ℚ(i)(x)(T)` and `ℚ(i)(x)(v)(T)` only, and `hom_exp2Base` has no third generator `e^{ix}`.
  Not started.
* Sums of terms of different degrees in `r` (`cos(x)^(1/3) (1 + sin x)` in `u = cos`): termwise
  only for E, as in a171; `trigMix` (a177) covers `q = 1`.
* `(13 sin²x − 8) sin(x)^(3/5)` (= `(−5 sin(x)^(8/5) cos x)′`) and
  `sin(x)^(2/3) (8 sin²x − 5)`: `--ref` does not return in 60–100 s, on the main binary too (a
  route of the chain before the late routes; default mode answers E in 1 s). Not investigated.

## a183 (2026-12-19): theorems under the sample-point readings; sums whose parts share a node; non-Kummer curves from the CLI

Continues `notes/survey174.md` (after the a179 section "gates, normalizations and cheap readings";
survey174's causes 4 and 7 and its inputs n035, n235, n238). Files: `Mixed/GermEq183.lean`,
`Mixed/ExactSplit183.lean`, `Mixed/WhereCurve183.lean`, `Mixed/FrontNK183.lean` (new),
`CLI/Parse.lean` (`a183…`, wording of `a178ReadText`, `a179Pre`, `a179ReadText`, `a179WherePre`),
`Main.lean` (one line). Measured on the Mac mini, clone of main with a175–a179 merged, load 7–15.

### 1. The readings: one theorem instead of one per reading

a172 proved a field statement per reading (`exp(−a) = 1/exp(a)`, …), each with its own embedding
of one germ field in the other. That is not needed. For expressions `e₁`, `e₂` good at `z₀`:

* `hei_gR_nodes`: if the nodes of `e₁` are among those of `e`, then `e₁` has an elementary integral
  over its own germ field iff over the germ field of `e`. Proof: the node values of `e` in the order
  of `e.nodes` are `Differential.Steps` over any subfield containing `x` (`steps_nodes`: a root, an
  exponential, a logarithm or an arctangent of an element of the field of the nodes before), and
  `hei_iff_steps` moves the question along steps.
* `hei_germ_eq`: if `fv e₁ = fv e₂` near `z₀`, the two values are the same element of the germ field
  of `e₁ + e₂`; apply `hei_gR_nodes` twice.

So a reading keeps the decision as soon as it is an identity of the complex functions near one good
point, whatever it does to the nodes (new nodes, fewer nodes, other radicals). The identities are
then statements about `Complex.log`, `Complex.exp`, `cpow` only: `logRoot_fv`, `expInt_fv`,
`rootPow_fv` hold at every point; `logProd_fv`, `rootProd_fv` hold near a real point where the
arguments are positive (`RPos`; `rposChk` reads this off the enclosures `Uni.RM.gk`).
What the tool checks per input: `Uni.RM.goodChk` at a rational point on the input and on the
reading (so `Good` holds for both, `goodChk_spec`); the point is printed. The algebra of the
reading itself (the radicand is the product named, the replaced subterm) is done by the glue of
`a179ReadText` on normal forms, as before; there is no verified checker `rdEq : UE → UE → Bool`
whose `true` gives `fv e₁ = fv e₂` near `z₀` — the certificate line names the theorem that covers the
reading, it is not a kernel-checked instance per input. (That checker is the remaining step.)

**The axiom.** `Uni.RM.realizes_R` and `gen_R` depend on `RTB.Schanuel.schanuel` through the fifth
clause of `UE.Realizes` (logarithms of rational constants are transcendental). The first version of
`hei_germ_eq` inherited it (`#print axioms` showed it). The steps need the four equations only, so
the proofs of `realizes_M`, `closed_M`, `T_deriv`, `realizes_R`, `gen_R` are repeated in
`GermEq183.lean` for `Real4` (four clauses and `True`, so the projections are those of `Realizes`).
A cleaner fix, for whoever next edits `Mixed/RealModel.lean`: split `realizes_M` there.

**`where` curves.** `whereRad_spec` is `radDecideD_spec` over a tower: given `UOK D`, `D e = some ans`,
the nodes of `e` those of a tower `w` and the radical `root(a, n)` (`a` over `w`, the radical not a
node of `w`), then for every realization `(x, ρ)` of `w` and every `y` with `yⁿ = val a` generating
the field with them, `ans` is the truth for `val x (update ρ (root n a) y) e`. Proof: `update` gives a
realization of `e` (the radical is not below any node of `w`: `sz`, `root_not_mem`). `whereSq_spec`
for `y² + b y + c₀ = 0`: `y + b/2` is a root of the radical's equation and generates the same field.

### 2. Sums whose parts share a node

`termwiseRef` needs parts without a common node. With a common node the additivity fails in general
(`f + (g − f)`), but one direction always holds: if one part has an elementary integral over the
field of the sum, the sum has one iff the other part has one. `part_spec` moves a `UOK` decision of a
part to the field of the sum (`zsum_spec`: the missing nodes are put back one at a time, each a
step); `exactSplit_ok` is the combinator, `exactSplitL_ok` its list form.
The route (`a183SplitText`) tries at most 3 single summands `h` (fewest atoms first) that share a
node with the rest and lack a node of the sum; `h` and the rest go through the chain; an answer
needs both decided and at least one "elementary". It runs only when the chain has no decision, so
no answer changes; cost on an undecided sum: the chain on up to 3 summands and rests.

* n235 = (an exact derivative through `log(x^{1/3})`) + `log(log x)`: N, 1.1–2.5 s in the four modes
  (before: rejected in 0.2–0.8 s). Part 1 is read by a178 and decided by `nestXDecideN`.
* n238 is **not** decided: its first part, `−1/(6 x √((log(−x)+3)/(log(−x)+2)) (log(−x)+2)^{3/2}
  asinh(…)^{2/3})`, has no decision by itself (16 s, a radical tower over a logarithm with an
  `asinh`; a182's subject). The split has nothing to add until that part is decided.
* Simple sums of this kind that main already decided (`cos(log x)/x + 1/log x`,
  `exp(x) cos(exp(x)) + exp(exp(x))`, …) are unchanged.

### 3. Non-Kummer curves from the command line

The verified front end existed (`frontNKLog`, `frontNKLog_sound`, a single place at infinity over a
logarithm; `frontNKLogW`, `frontNKLogW_valid` with the antiderivative) but was not reachable from
`rtb`, and was not in the import closure of `CLI/Parse.lean`. `a183NKText` (called in `Main.answer`
before `algTextR`, the same in every mode) parses `<integrand> where <F> = <G>` with `parseXY`,
reads `F − G` as a polynomial in `y` (`PE.a179YC`), divides by the rational leading coefficient,
reduces the powers `yᵏ`, `k ≥ n`, of the integrand by the curve, and calls `frontNKLogShow` on the
coefficients over the line `y = x` (`nkLine`). It applies only to inputs that `whereParts` (curves
over `ℚ[x]`) and `a179WherePre` (radicals and quadratics) do not read.

| input | before (4 modes) | after (default / --total / --ref / --nocert) |
|---|---|---|
| `y where y^3 + y = x*log(x)` (README) | rejected 0.04 | N 5.15 / 5.10 / 5.19 / 5.20 (4.4 s at low load) |
| `y*(log(x) + 1) where y^3 + y = x*log(x)` | rejected | E + antiderivative `(3/4) x log(x) y − y²/4`, 5.0–5.3 |
| `y where y^3 + y = log(x)` | rejected | N 1.9–2.0 |
| `y/x where y^3 + y = log(x)` | rejected | E + antiderivative, 1.8–2.4 |
| `y where y^3 + log(x)*y = log(x)^2` (README, `NKDecidesTRExamples`) | rejected | N 2.0–2.3 |
| `y*log(x) where y^3 - y = log(x)` | rejected | N 2.0–2.3 |
| `y where y^4 + y = log(x)` | rejected | N 8.0–10.0 |
| `y where y^3 - 3*y = log(x)^2` | rejected | N 8.4–9.0 |
| `y^2/x where y^3 + y = log(x)` (elementary: `3y⁵/5 + y³/3`) | rejected | no answer, 2.2–2.5 (refusal: exact part or trace part) |
| n035 `1/(x*(y^2 - 1)) where y^3 - 3*y = log(x)` | rejected 0.03 | refused 0.06: a denominator with `y` (`nk_iffTVR` has no front end) |
| `y where y^3 + y = exp(x)` | rejected | refused 0.06: exponential top level (`nk_decidesTEV`, `nk_decidesTRE` have no front end) |

Findings:
* **The time is the front end's**, 2–10 s of compiled code for degree 3–4 (the `#guard`s of the
  library take 30–40 s interpreted). The README example itself is at the 5 s limit for a test
  vector, so the vectors are the `log x` curves (2 s); a faster `traceCodes`/`searchTVP` is the next
  step before larger curves are useful from the CLI.
* **`y²/x` on `y³ + y = log x` is elementary and gets no answer**: the antiderivative is
  `3y⁵/5 + y³/3 = (3/5) t y² + (4/15) y − (4/15) t` (`t = log x`), while `y/x` (antiderivative
  `(3/4) t y − y²/4`) is found. `frontNKLogW` returns `none`: the exact part search on the basis of
  the shape (`searchTVP`, `nkCandV`) or the trace part; which of the two was not investigated. An
  incompleteness of the front end at its bounds, not a wrong answer; found by the Liouville check
  in the variable `y` (`chk/check_vectors.py`).
* **Rebuild cost of the merge**: `import Mixed.FrontNK183` in `CLI/Parse.lean` brings about 125
  `Mixed/NK*` / `Sys*` modules into `lake build rtb` (they were built only by the root module
  before); in the clone they took about 12 minutes (89 in a first parallel pass, 36 one at a time)
  plus their C compilation.
* n035 needs a front end for `nk_iffTVR` (integrands with a denominator `D(t)`), and a reduction of
  `1/(y² − 1)` modulo the curve (its inverse has the denominator `t² − 4`, `t = log x`: the norm of
  `y² − 1`), that is coefficients rational in `t`, which `polyOf` refuses.

### Independent checks

`chk/check_vectors.py` (sympy 1.14, mpmath; workstation): the elementary parts of the 8 split
vectors by differentiation; the E vector on a curve by implicit differentiation with `y` the real
root (40 digits, 3 points); the N vectors on curves by Liouville's theorem in the parameter of the
curve (`x = e^t`, `t = q(y)`: `∫ p(y) e^{q(y)} dy`, a linear system for the polynomial `r` with
`r′ + q′ r = p`; for the rational cubic `y³ + t y = t²` in the parameter `s = y/t`).

## a182 (2026-12-19): a root of any order over a tower, in a denominator — survey174 cause 1 and class ii

Continues `notes/survey174.md` (the section "The 64 default-mode non-answers of the new sample, by
cause, ranked", cause 1, and a179's section on the gate `Uni.xlRefuse`). Files:
`Mixed/KumTowerDeg.lean`, `Mixed/KumTower.lean` (new), `CLI/Parse.lean` (`PE.a182Kum?`,
`a182KumText`, one line in `xlS`), `Main.lean` (one branch). Measured on the Mac mini, load 8–12.

### 1. What the task sketch said, and what is true

* The sketch: "for `θⁿ = a` over a tower, `∫ B θʲ` is elementary iff a Risch equation over the
  tower has a solution, with a logarithmic part only when the eigen-character is trivial". As
  stated this is false: `∫ dx/√(x² + 1) = log(x + √(x² + 1))`, a logarithm in the component
  `j = 1`, and the equation `y′ + (1/2)(a′/a) y = 1/a` has no solution. The true statement needs
  hypotheses excluding torsion divisors: `gcd(n, deg A) = 1` and, over an exponential, `A(0)` not
  a constant times an `n`-th power (so `ⁿ√A(0) ∉ Fₘ`). Those statements were already proved for
  towers of any height: `krDecideC_correct` (a157, exponential on top) and `kp_decides_pow`
  (logarithm on top). Nothing new was needed in the theory of the positive side.
* The real obstacle (measured, gate `xlRefuse` lifted in a diagnostic build): the parametric
  Risch-equation solver at the top level takes 40.3 s on `1/∛(eˣ + log x)`, 39.3 s on
  `x/∛(eˣ + log x)`, and does not end in 60 s on `1/(eˣ + log x)^{2/3}`,
  `1/(eˣ + x log x)^{1/4}`, `log x/∛(eˣ + log²x + x)`. Hence the refusal at once since a89.
* The numerator cases of the task (`∛(eˣ + log x)`, `x ∛(eˣ + log x)`, `1/√(x + log x + eˣ)`)
  were already N in 0.1–0.2 s before this work (`uSearchAns`, `uDecideXLD`).

### 2. The degree lemma (`Differential.kumRde_no_sol`)

`K = F(t)`, `t′ = η t`, no `e ≠ 0` in `F` with `e′ = r η e` (`r > 0`); `0 < j < n`; `A ∈ F[t]`
squarefree, `deg A = m > 0`, `a₀ = A(0) ≠ 0`; `B ≠ 0`, `deg B ≤ m`, and `B(0) = 0` if
`deg B = m`; no `e ≠ 0` with `n a₀ e′ + j a₀′ e = 0`. Then `y′ + (j/n)(A′/A) y = B/A` has no
solution `y ∈ K`.

Proof. (i) At a normal prime `P ∤ A`, a pole of order `k` of `y` gives a pole of order `k + 1`
of the left side; at `P ∣ A` (simple) the leading coefficient is multiplied by `−k + j/n ≠ 0`
(`jn_ne_natCast`), a pole of order `k + 1 ≥ 2 > 1`. So `y ∈ F[t, 1/t]` and
`A y′ + (j/n) A′ y = B`. (ii) Lowest degree `e` of `y`: the coefficient of `tᵉ` on the left is
`a₀ (y_e′ + e η y_e) + (j/n) a₀′ y_e`. If `e < 0` it vanishes, and `w = y_eⁿ a₀ʲ` has
`w′ = −n e η w`, excluded. If `e = 0` and `B(0) = 0` it vanishes, excluded by the kernel
hypothesis. (iii) Top degree `d ≥ 0` of `y`: the coefficient of `t^{d+m}` vanishes only if
`w = y_dⁿ a_mʲ` has `w′ = −(n d + j m) η w`, excluded since `n d + j m > 0`; so the left side has
degree `d + m`, which exceeds `deg B` when `deg B < m`, or when `B(0) = 0` (then `e ≥ 1`,
`d ≥ 1`). No hypothesis on `gcd(n, m)`; that one is used by `krDecideC_correct` to exclude
`θʲ`-parts of the logarithms.

Transfer to the tower: `MTower.kumRde_none`, `MTower.rdeOKFr_kum_false` (the certified solver's
check `rdeOKFr` is `false` on this data, by `rdeOKFr_iff`), `krNeg`/`MTower.krNeg_correct`.

### 3. The front end and the route

* `frontRootENeg` (component `j ≥ 1`, exponential top), `frontRoot0Neg` (component 0, by `elM`),
  `frontRootSumNeg`, `frontRootAutoNeg`; `Uni.runRootNeg`, `uDecideKumT`, `uDecideKumX`
  (`swapE`), `uDecideKumR` (`w = x^(1/k)`); all `…_sound`/`…_spec`/`UOK`.
* `SE.splitN` returns `θ⁻² = A θ/A²`: the numerator is reduced against `A` by `stripG`
  (`stripG_spec`) before the degree test; without it `1/(eˣ + log x)^{2/3}` is not seen.
* Dependent exponentials (`e^{3x}` beside `eˣ`): the reading `up.read` of a92's `PE.xlDeg?`.
* Gate (untrusted): `Uni.xlRefuse` (before the refusal) or `Uni.kumGate` (one root in a
  denominator, at least two exponentials or logarithms). The second covers towers outside
  `xlFamily` (`e^{eˣ}`, `log log x`, `e^{x²}`, `log(x + 1)`), which used to run 16–20 s to no
  answer. Cost when the route does not answer: 0.1–0.2 s (tower certificate and one squarefree
  test).

### 4. Measures (four modes: default / `--total` / `--ref` / `--nocert`, seconds)

See `newvectors-checks.tsv` (18 vectors, before and after). Before: 15 refused at once, 3 with
no answer in 16–20 s. After: N in 0.08–0.82 s in every mode.

### 5. Not done, with the exact case

* `A(0)` a constant times an `n`-th power: `1/√(eˣ + log²x)`, `√(eˣ + log²x)`,
  `1/∛(eˣ + log³x)`, `g017` (`A(0) = 1`). The logarithms can then have `θʲ`-parts
  (`krZ ≠ none`); needs the kernel branch of `krDecideC` and its Risch equation, or a degree
  lemma for the twisted equation. `√(log²x + eˣ)` (exponential typed last) is N in 10.9 s by the
  existing chain; the parsed order `√(eˣ + log²x)` has the logarithm on top and is outside.
* `gcd(n, deg A) ≠ 1` (`1/√(e^{2x} + eˣ + log x)`): the points at infinity split, torsion test
  at infinity needed (`krDecideC` assumes one place at infinity).
* `deg B > deg A` after reduction (`e^{2x}/(eˣ + log x)^{2/3}`, `1/(eˣ + log x)^{4/3}`, a
  root in a numerator times a polynomial in `t`): the polynomial part of the Risch equation has
  to be solved (bounded degree, one linear system per coefficient).
* A logarithm on top, the radicand below it (`g017`-like: `(log(x + 2) + …)/(∛(eˣ + 1) + 3)`):
  `rapE` puts the nodes of the radicand first, the top level is a logarithm and `A` has degree
  0 in it; this is a primitive extension over the field of the root (Bronstein's primitive case
  over an algebraic curve over a tower: `kyDecide` with a base that is itself a tower), not a
  Kummer extension of the top level. Measured: `elM` and `frontRootCNeg` return `none` for every
  component.
* A logarithm on top with the radicand of positive degree in it and the root in a denominator
  (`1/∛(log x + …)` with no exponential in the radicand): the analogous lemma (`A` monic,
  `deg B ≤ deg A − 2` gives N) was not written; the existing routes answer the small cases.
* `n025` `√(eˣ + 1) √(log x + 1)`: N in 0.2 s once read as `√((eˣ + 1)(log x + 1))`
  (`uSearchAns`); a179's reading `root(a) root(b) = root(a b)` is applied only when the product
  is a radicand of the input. Not added (it changes the parser's route for two-radical inputs).
