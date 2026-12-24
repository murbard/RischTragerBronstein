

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

<!-- Continues notes/survey174.md, after the section "a184 (2026-12-19): fractional powers of
sines, cosines and hyperbolic functions" (its "Not covered" list names the three inputs of this
section), and the a173 items on `Mixed/TrigExp2Sum.lean` and `Mixed/LaurentLogDecide.lean`. -->

## a188 (2026-12-19): three stacked exponentials beside sines and cosines; the fifth root of a sine

### What failed and why

* `exp(exp(exp x)) cos x`, `exp(eˣ + exp eˣ) sin 2x`: read through `t = exp(i x)`, the top nodes
  are `exp(exp(exp x) ± i x)`: exponents with a real part. a173's `topNodeInfo` accepts only
  `exp(κ s)`, and `hom_exp2Base`, `kappa_zero_SQ3` are stated for the characters `κ s`.
* `cos(x) tan(exp(exp x))`: four exponential nodes (`eˣ`, `exp eˣ`, `exp(i x)`, `exp(i exp eˣ)`);
  `lauLogDecide` has codes for `ℚ(i)(x, T)` and `ℚ(i)(x, v, T)` only.
* `(13 sin²x − 8) sin(x)^(3/5)` and siblings: sampled the running `rtb --ref` (macOS `sample`):
  `refTextE` → `half` (`u = tan(x/2)`, `Uni.hDecideX`) → `uDecideX` → `uDecideS` → `uSearch` →
  `ratSplitDecideG` → `linRadDecideG` → `kumCertsT` → `Prep.run` → `Sup.supMobFrontA` →
  `Sup.nfZeta` → `NFC.rootsInZ` → `ZF.factorSqfree` → `ZF.edf` (`powModM`): equal-degree
  factorization of a large polynomial for a root of unity in a number field. a184's route
  (`a184FracPowText`, in `a184Late`) decides the three inputs at once but stands after the chain.

### The sketch of the task that is false, and the statement proved instead

The task proposed the admissible group `A = ℚ[x, v₁, v₂] + i·ℚ[x, v₁, v₂]` and the unchanged
reduction of `y′ + χ y = A` to polynomials in `v₂`. Both fail:

* `v₂′/v₂ = a₂′` and `v₁′/v₁ = a₁′` lie in `ℚ[x, v₁, v₂]`, and `e′ = μ e` has the solution
  `v₂^m v₁^k` for `μ = m a₂′ + k a₁′`: `BaseOK.hom` is false for that group.
* `eˣ exp(eˣ + exp eˣ) = (exp(exp eˣ))′`: here `χ = v₁ + v₁ v₂`, `A = v₁`, and the solution of
  `y′ + χ y = A` is `y = 1/v₂`, not a polynomial.

Proved (`Mixed/TrigExp2SumC.lean`):

* `hom_exp2Base_gen`: for `q, s ∈ SQ{x, v₁, v₂}`, `κ² = −1`, if `q + κ s ≠ m·lv₂ + k·lv₁` for all
  integers `m, k`, then `e′ = (q + κ s) e`, `e ∈ Fl x [v₂, v₁]` gives `e = 0`. Proof as for `hom_exp2Base`: `Fl x [v₂, v₁] = (Fl x [v₁])(v₂)` with
  `v₂` transcendental (`transcendental_exp2Base`), comparison of degrees and of the top
  coefficients in `v₂`, then `hom_expBase` one level down.
* The decider uses `A = ℤ·q⋆ + κ·SQ{x, v₁, v₂}`, where `q⋆` is the one non-zero real part of the
  logarithmic derivatives of the top nodes and `deg_{v₂} q⋆ ≥ 1` (gate `xe2ReGate`): then
  `n q⋆ + κ s = m lv₂ + k lv₁` forces `n = 0` and `s = 0` by degrees and by `κ ∉` the real
  subring (`ev3_inj`, `kappa_zero_SQ3`).
* `xe2_no_rde_gen`: the polynomial reduction, under the extra gate that the coefficient
  `q₀ + i s₀` of `v₂⁰` in `χ` has `s₀ ≠ 0` or `q₀ = 0` (a pole of `y` at `v₂ = 0` of order `m`
  needs `c′ + (χ₀ − m lv₂) c = 0` with `c ∈ C(x, v₁)`, excluded by `hom_expBase` in these two
  cases). `eˣ exp(eˣ + exp eˣ)` is refused (`none`), `eˣ exp(eˣ + exp eˣ) cos x` is decided (N).

`Mixed/LaurentExp2Decide.lean`: `lauCheckWithη_sound` is `lauCheckWith_sound` with the base nodes
as a list and `θ′/θ` given by a code (`no_liouville_exp_point` is already general in `η`);
`lauStepη_sound` builds `F = K_B⟮T⟯` over an abstract base model with a subfield `S ⊇ F` in which
`b′ = n η_θ b` has no non-zero solution; `lx2Try_spec` instantiates the base with
`K₃ = K₂⟮v₂⟯` (`M₂.monomialIn w₃`), `S = Fl x [T, v₂, v₁]`, `BaseOK` for `κ·SQ{x, v₁, v₂}` from
`hom_exp2Base`, and `hom_zero_b` with the one generator `T`: `n s_θ = k s_T` is excluded by the
degrees in `v₂` (gate: the trimmed lengths of the two imaginary parts differ).

### Kernel time

`lx2Try_spec` first did not finish in 25 minutes: the elaborator accepted
`⟨algebraMap K₂ K₃ b, hb⟩` with `hb : algebraMap K₂ K' b = z` for the goal
`algebraMap K₃ K' (algebraMap K₂ K₃ b) = z` by unfolding, and the kernel did not terminate on
the same definitional equality (found with `debug.skipKernelTC` and by truncating the proof with
`sorry`). With `IsScalarTower.algebraMap_apply` the module builds in 42 s.

### Results

16 new vectors (`# a188`), all four modes agree; see the before/after table of the final
report. Slowest new vector: 4.0 s (default mode, `(13 sin²x − 8) sin(x)^(3/5)`), 3.7 s for the
residue route.

### Not done

* The gate `s₀ ≠ 0 ∨ q₀ = 0`: inputs where a solution has a pole at `v₂ = 0`
  (`eˣ exp(eˣ + exp eˣ)` alone is decided E by other routes; with further factors there is no
  decision).
* Two different real parts; `s_θ`, `s_T` of equal degree in `v₂`; non-constant or irrational
  poles in `θ`; the hyperbolic analogue of `gradV`; sums of terms of different degrees in the
  root (item 4 of the task).

<!-- continues notes/survey174.md (after the a183 section "theorems under the sample-point readings; sums whose parts share a node; non-Kummer curves from the CLI") for Part A, and notes/one-radical-speed-notes.md (after the a181 section "the eigenfunction decision on yⁿ = G, G not squarefree, products of radicals of any orders") for Part B -->

## a189 (2026-12-19): non-Kummer `where` curves — denominators, the missed elementary case, speed; the eigenfunction decision for sums

Files: `Mixed/NKFast189.lean`, `Mixed/FrontNKR189.lean`, `Mixed/EigSum189.lean`,
`Mixed/EigSumDecide189.lean`, `Mixed/EigSumUni189.lean`, `CLI/NK189.lean` (new); `CLI/Parse.lean`
(one import; the text of `a181EigText`; `a189EigSumText`, `a189EigEarly`, `a189Late`; the chain of
`refText`), `Main.lean` (`a189NKText` in place of `a183NKText`; `isEigAnti`). Measured on the Mac
mini, clone of main at 616a78f, load 6–10. All new theorems: `propext`, `Classical.choice`,
`Quot.sound`.

### Part A — `… where yⁿ + ∑ aᵢ yⁱ = 0` over a logarithm

**The missed elementary case (a183 "not done" 5).** `y^2/x where y^3 + y = log(x)`
(`∫ = 3y⁵/5 + y³/3`) got "no answer" in 2 s. Cause, found by running the pieces of `frontNKLogW`
separately: the exact part answered (`some true`, candidate `(2/5)t + (4/15)y + (3/5)t y²`), the
power sums were accepted, and the trace part `τ = −(2/3)/x`, an element of the base line, was
handed to `elMW`, whose level-0 case is `decideTotal` with the bound `N = 3`: it answers for
`1/x` and has no answer for `(−2/3)/x`. Nothing mathematical: the bound of an enumeration.
The fix is not a larger bound: `frontNKLogR` decides the trace part with a166/a170's `elMWFR`,
which over a line always answers (`elMWFR_isSome_line`); `nkRCore_isSome_line` states that over
the line the trace part never blocks an answer, and `elMWFR_elM`, `elMWFR_valid` give the
decision and the antiderivative as before. The same change makes every `τ` over the line
decided (`(y^2 + 1)/x`, `y^2`, … were answered before only when `τ` happened to be inside the
enumeration).

**Denominators in `y` (survey174 n035).** `nk_iffTVR` (a110) is the theorem for
`∑ (bⱼ(t)/D(t)) θʲ`, `D` squarefree, with the residue-free certificate `Bᵏ ≡ U D mod P`
(`resCert`). The front end `frontNKLogR ps es ds N`:
* reads the integrand `(∑ eⱼ θʲ)/(∑ dⱼ θʲ)` and the curve from the trees as typed (`nkE`, the
  tower of `ps ++ es ++ ds`);
* computes, **untrusted**, the inverse `V` of the denominator modulo the curve by the extended
  Euclidean algorithm over `Fₘ(t)` (`invModU`), the reduced numerators `bⱼ` and the common
  denominator `D` (`nkRedR`), and `k`, `U` with `Bᵏ ≡ U D` for the least `k ≤ n` (`nkResK`);
* **checks** (`nkRChk`): the shape `nkShape`, `den · V ≡ 1` and `den · ∑ (bⱼ/D) Yʲ ≡ num` modulo
  the curve (zero tests of the reduced operations), `squarefreeCheck D`, `resCert`, the power
  sums `traceCF`;
* decides the exact part on the candidate basis of the shape (`nkCandV`, `exactTLSWF`) and the
  trace part by `elMWFR`.
`nkR_eq`: the denominator does not vanish at `θ` and `num(θ)/den(θ) = ∑ (bⱼ/D) θʲ`; `nkR_iff`:
the decision; `nkR_valid`: `num/den = τ + (∑ Yᵢ θⁱ)′`; `frontNKLogR_sound/_valid` and
`frontNKLineR_sound/_valid` (the line of the CLI). **n035 is in the proved class and is
elementary**: `1/(x (y² − 1))` on `y³ − 3y = log x` reduces to `B/(t² − 4)`, the poles `y = ±1`
lie over `t = ∓2` where the curve is ramified (`3y² − 3 = 0`), `B² ≡ U·(t² − 4)`, and the
answer is `∫ = 3y` (indeed `y′ = 1/(3x(y² − 1))`). `1/(y² − 1)` on the same curve: not elementary
(with `x = exp(y³ − 3y)` it is `∫ 3 exp(y³ − 3y) dy`). What stays outside, with the reason
printed: a pole with a residue (`1/(x (y − 1))` on `y³ + y = log x`: `D = t − 2`, no certificate
— and the integral *is* elementary, `3y²/2 + 3y + 4 log(y − 1)`: the class of `nk_iffTVR` has
no logarithms at finite poles), a reduced denominator that is not squarefree in `t`
(`(y⁴ + 1)/(x y² (3y² + 1))`: `D = t⁴ + (4/27) t²`).

**Speed.** Profile of the README example `y where y^3 + y = x*log(x)` (4.2 s; `sample`, and a
scratch executable timing the pieces): 3.8 s in the prelude of the exact part, 0.5 s in the
check of the power sums, the tower and the trace part negligible. `exactTG`/`exactTLSW` take
the derivation matrix of the power basis as the *function*
`fun i j ↦ (dPowC O1 P dθ i).getD j 0`: each entry recomputes the row `(θⁱ)′ mod P`, a product
and a remainder over `Fₘ(t)`; the matrix `(T′ + T M) T⁻¹` asks for `N⁴` entries, and recomputes
the rows of `T′ + T M` for each column of `T⁻¹`. `exactTLSWF` and `traceCF` (`NKFast189.lean`)
build the table of the rows once and the matrix `T′ + T M` once; `exactTLSWF_eq`, `traceCF_eq`
are equalities of functions (`getD_map_range`), so every theorem about `exactTLSW`/`traceC`
applies unchanged. Exact part 3.8 s → 1.0 s (degree 4: 7.2 s → 1.4 s). What is left (0.8–1.3 s
for degree 3) is the exact part itself, `exactTG` on a 3 × 3 system over `Fₘ(t)`, and the
reduction/certificate for the inputs with a denominator (0.4 s).

**An exponential top level: not done.** `y where y^3 + y = exp(x)` is outside every `nk_*`
theorem over an exponential (`nk_iffTEV`, `nk_iffTRE`, `nk_decidesTEV`, `nk_decidesTRE`): they
require a single place above `t = 0` (`nkShape0`: `d₀ (n − i) < n ord₀ aᵢ`), and here `a₀ = −t`,
`a₁ = 1` (`1·2 < 3·0` fails: above `t = 0` the curve `y³ + y = 0` has three places). A curve in
that class would be `y³ + exp(x) y = exp(x)`; a front end for it needs the certificate data of
`exactTEV` (`dg, r, C, Ci, dg0, Tc, Ti`, found by `searchTEV`) wired as a183 did for
`exactTLSW` — not attempted. The refusal names the reason.

### Part B — the eigenfunction decision beyond one term

**What is proved.** a181's theorem is for one term `B y/Pᵏ`. For a term `B yʲ/Pᵏ` the residue
argument needs more than `Hyp`: the rotation of a branch at a zero of `G` of multiplicity `aᵢ`
multiplies `yʲ` by a root of unity that is `≠ 1` iff `n ∤ j aᵢ`, and at infinity iff
`n ∤ j deg G`. `Hyp` gives this for `j = 1` only at *one* factor for each `δ` (the faithful
character) and `n ∤ deg G`; for a general `j` the conditions are the structure
`EigCurve.HJ n G fs j` (`0 < j < n`, `n ∤ j aᵢ` for all `i`, `n ∤ j deg G`). Under `Hyp` and
`HJ j` for every `j ∈ J`:
* `res_finite_pow`, `res_infinite_pow`: no residue of `B yʲ/Pᵏ dx` at any branch
  (`res_twist_zero` with the root `rʲ` at the roots of `P` and at infinity, `res_regular_zero`
  elsewhere);
* `eig_second_kind_sum`: a Liouville form of `∑_{j∈J} Bⱼ yʲ/P^{kⱼ}` is exact
  (`CurveData.curve_second_kind`, the residue of a sum);
* `exists_Q_sum`: the coordinates of the antiderivative on `1, y, …, yⁿ⁻¹` (`EigCurve.li`,
  `deriv_term`) solve `Q′ + j (Θ/P) Q = Bⱼ/P^{kⱼ}` for each `j ∈ J`;
* `exists_poly_sol_gen`: a181's `exists_poly_sol` for any `Θ′` that is not an integer multiple
  of `P′` at the roots of `P` (`nonint_pow` for `Θ′ = jΘ`);
* **`eig_sum_decides`**: for `Hyp` over `ℚ` and `TermOK` for each `j ∈ J` (the conditions of
  a181's reduction with `jΘ` in place of `Θ`),
  `HEI (A/D + ∑_{j∈J} Bⱼ yʲ/P^{kⱼ}) ↔ ∀ j ∈ J, Remⱼ = 0` in every `E = Kc⟮x⟯⟮y⟯`;
  `eig_term_decides` (one term), `eig_sum_iff_terms` (the sum is elementary iff each term is),
  `eig_term_anti` (`(S yʲ/Pᵏ)′ = B yʲ/Pᵏ⁺¹`).
The sketch of the task ("under `Hyp`, for each `j`") is true only with `HJ` added for each `j`
present: without it a term can have residues and the statement proved here does not apply (the
equivalence "sum elementary iff each component is" is still true in general, by averaging over
the rotations, but that is not what is formalised: the route here is the vanishing of the
residues).

**The function.** `EigU.eigSumDec n G ts` (`ts` a list of `(j, Rn, Rd)`, `j < n`, `j = 0` the
rational part): the coefficients are gathered by exponent (`coef`, `sum_coef`), `hypOK` and, for
every `j ≠ 0` with a nonzero coefficient, `termOK` (`hjOK`, a181's `decOK` with `jΘ`, the
identity `Rn Pᵏ = B Rd`) are checked; `eigSumDec_spec`. `Uni.uDecideEigSum`: the top-level
summands of an expression whose only node is `root(n, G)`, each `R(x) · root(n, G)^e` with
`e ∈ ℤ` (a167's `MF.fl`; `y^e = G^q yʲ`, `normT`); `uDecideEigSum_ok : UOK uDecideEigSum`.
In `refText`: `a189EigEarly` (before the chain, when `G` is not squarefree — the chain decides
most sums over a squarefree radicand and prints its own antiderivatives) and `a189Late`.

**Examples** (`G = x²(x + 1)³(x + 2)`, `n = 5`; before → after, default / `--ref`):
`G^(2/5)` no answer 16 s / 2.2 s → N 0.17 / 0.04 s; `x G^(4/5)` no answer → N; `G^(1/5) +
G^(2/5)` no answer 16 s / 1.9 s → N 0.17 / 0.04 s; `G^(1/5) + 1/x` no answer 16.4 s / 7.5 s → N;
`(x y + y³)′` E 4.09 s / 2.0 s → E with the antiderivative 0.18 / 0.04 s; the same `+ 1/(x² +
1)` E 4.09 / 2.2 s → E 4.06 / 0.04 s (the rational part's integral is not printed, so the
default mode still waits for the full computation).

**Antiderivative display.** `a181EigText` and `a189EigSumText` print `antiderivative = …` and a
`[certified: decision and antiderivative, the eigenfunction decision …]` line for an elementary
answer; `Main.isEigAnti` makes the default and `--total` modes take such an answer of the
decision routes at once (as "not elementary" is), instead of at `msE` = 4 s:
`(121x² + 251x + 90)/30 · √x (x + 1)^{1/3} (x + 2)^{1/5}` 4.06 s → 0.19 s.

**Not done.** Poles outside the zeros of `G` with zero residue, `n ∣ deg G` with zero residue at
infinity, rational radicands (task B6); a character `j` failing `HJ` (e.g. `n = 4`, `j = 2`:
`y²` is a square root, with its own residues); products of different radicals inside a sum (a
single product is a181's `mfRun`; the sum reading needs one common radical node, so
`(x⁵ + x³)^(2/4)`, which the parser reduces to a square root, is not read); the antiderivative
of the rational part of an elementary sum.

## a187 (2026-12-19): one root over an exp/log tower — numerators of any degree, poles of order 2, and where the 40 s really go

Continues `notes/survey174.md` (a182's section "a root of any order over a tower, in a
denominator", its list "not done"). Files: `Mixed/KumRdeRed.lean`, `Mixed/KumPeel.lean`,
`Mixed/KumTowerK.lean` (new), `CLI/Parse.lean` (`PE.a187Kum?`, `a187KumText`, one import line,
one line in `xlS`), `Main.lean` (one branch). Measured on the Mac mini, load 14–17.

### 1. Profile of the solver: a correction to a182's diagnosis

a182 wrote that "the parametric Risch-equation solver at the top level takes 40 s" and treated
the solver as the obstacle. Instrumented copies of `prdeExpC`/`prdePrimC` in a diagnostic
executable (gate lifted) say otherwise: the degree bounds and the number of equations are small
(a loop of 2–5 coefficient equations one level down); the time goes elsewhere.

* **Without an `n`-th root of `A(0)`** (`krZ = none`; `e^{2x}/(eˣ + log x)^{2/3}`): the
  coefficient loop of `prdeExpC` hands every right-hand side to the solver one level down as an
  unreduced fraction (`residE`, `O.mul (rk b) (O.inv lcA)`). The second equation,
  `y₀′ + y₀/3 = −(3/4) log x − 1/(4x)`, arrives with a numerator of degree 77 and a denominator
  of degree 38 in `log x`: 57 s. The same equation on a reduced code: a few ms.
  With `redL` on the right-hand sides and on the solutions (`prdeRedC`, `prdeTopN`,
  `Mixed/KumRdeRed.lean`, proved equivalent: `rdeOKFr_eq_rdeOKN`) the whole decision takes
  0.5 s on `e^{2x}/(eˣ + log x)^{2/3}` and 1.1 s on `1/(eˣ + log x)^{4/3}`. It is still not a
  safe route: 21 s on `(x e^{2x} + log x)/(x + log x + eˣ)^{1/4}`, more than 40 s on
  `1/(log x + eˣ + e^{2x})^{1/3}`, `e^{2x}/(log log x + eˣ)^{2/3}`,
  `x e^{4x}/(eˣ + log x)^{5/3}` (the loop ends; the final residual check `peOutC` works on
  unreduced codes again). `krPlain` (`krPlain_correct`) is therefore proved but not wired into
  `rtb`.
* **With an `n`-th root of `A(0)`** (the kernel branch; `1/√(eˣ + log²x)`): `krDecide`
  answers `some false` in 40 s, of which `krTorsC` ≈ 12 s, `krWit` ≈ 10 s, `krCol` ≈ 13.5 s,
  the last `peOutC` ≈ 5.5 s, and the loop of Risch equations itself 0.1 s. So the kernel branch
  is slow in the torsion oracle, the witness and the column, all three on unreduced codes, not
  in the Risch equation. Not repaired here (see "not done").
* A lesson measured twice while writing the checker below: *reducing more is not faster*. A
  `redL` is a Euclidean algorithm over a coefficient field whose own operations do not reduce;
  after every operation it costs more than the growth it prevents
  (`1/(eˣ + log x)^{7/3}`: 13 s with no reduction in the checker, 37 s with a reduction after
  each product, more than 60 s with one after each operation). Straight-line polynomial
  arithmetic needs no reduction for a zero test; only the inputs of a solver must be reduced.

### 2. The top coefficient (`Differential.kumRde_top`)

`K = F(t)`, `t′ = η t`, no `e ≠ 0` in `F` with `e′ = r η e` (`r > 0`); `0 < j < n`; `A ∈ F[t]`
squarefree, `deg A = d > 0`, `A(0) ≠ 0`, leading coefficient `a`; `B ≠ 0` with leading
coefficient `b`. If `y ∈ K` solves `y′ + (j/n)(A′/A) y = B/A`, then `deg A ≤ deg B` and there is
`u ∈ F` with

    n a (u′ + (deg B − d) η u) + j (a′ + d η a) u = n b.

Proof. As in a182's `kumRde_no_sol`: `y` has no pole at a normal prime other than `t`
(`j/n ∉ ℤ`, `kumRde_regularAt`), so `y = N/t^k` with `N ∈ F[t]`, `N ≠ 0`, and
`n A (N′ − kηN) + j A′ N = n B t^k` in `F[t]`. Let `i₀` be the trailing degree of `N`, `c` its
trailing coefficient and `b = deg N`, `u` its leading coefficient.
*Bottom*: if `i₀ < k`, the coefficient of `t^{i₀}` on the right is `0`, so
`n A(0)(c′ + (i₀ − k) η c) + j A(0)′ c = 0`, and `w = A(0)ʲ cⁿ ≠ 0` satisfies
`w′ = n (k − i₀) η w`: excluded. Hence `k ≤ i₀`: `y` is a polynomial of degree `b − k`. (This
uses `A(0) ≠ 0` only; the kernel condition of the degree lemma is not needed, because nothing is
asked of `B(0)`.)
*Top*: the left side has degree `≤ d + b`; if `deg B + k < d + b`, the coefficient of `t^{d+b}`
gives `n a (u′ + (b − k) η u) + j (a′ + d η a) u = 0`, and `w = aʲ uⁿ` satisfies
`w′ = −(n (b − k) + j d) η w`, so `1/w` is excluded (`n (b − k) + j d > 0`). Hence
`deg B = d + b − k`, that is `deg y = deg B − d ≥ 0`, and the coefficient of `t^{d+b}` is the
displayed equation.

In the tower: `MTower.kumRde_topT`, and `MTower.rdeOKFr_kum_top_false`: if the equation of the
top coefficient, `rdeOKFr` one level down on the potential `topFr`
(`((deg B − d) + j d/n) g′ + (j/n) a′/a`) and the reduced right-hand side `b/a`, has no
solution, then the equation at the top has none.

### 3. The certificate (`krCert`, `MTower.krCert_correct`)

For `w = B/(tᵏ Aˡ)` and any polynomial `Y`, put `y₀ = Y/(tᵏ Aˡ⁻¹)`. The equation
`y′ + f y = w` has a solution iff `y′ + f y = w − (y₀′ + f y₀)` has one (linearity). By
`Differential.kum_cert_resid`,

    y₀′ + c (a′/a) y₀ = ((Y′ τ − Y τ′) a + (c − s) a′ Y τ)/(τ² a^{s+1}),   τ = tᵏ, s = l − 1,

so the residual is `krNum/(t^{2k} A^{s+1})` with
`krNum = B τ A^{s+1−l} − ((Y′ τ − Y τ′) A + (j/n − s) A′ Y τ)`, a polynomial computed by
straight-line arithmetic (`evP_krNum`; the derivative of a polynomial code is `GPoly.derivT`,
`deriv_evP`). The checker answers

* `some true` when `krNum = 0` (`y₀` is a solution);
* `some false` when `krNum = B₁ τ² A^s` (so the residual is `B₁/A`), `B₁ ≠ 0`, and either the
  hypotheses of a182's degree lemma hold for `B₁` (`rdeOKFr_kum_false`), or the equation of the
  top coefficient of `B₁/A` has no solution one level down (`rdeOKFr_kum_top_false`);
* `none` otherwise.

Every answer, for every `Y` and `B₁`, is the decision of `∫ B θʲ/(tᵏ Aˡ)` (through
`krDecideC_correct`, under its hypotheses: exponential on top, `gcd(n, deg A) = 1`,
`gcd(j, n) = 1`, `A(0) ≠ 0`, `krZ = none`). The proposer (`krPropose`, untrusted): for `l = 2`
and `deg A = 1` one Hermite step (`N = R(ρ)/((j/n − 1) A′(ρ))` at the root `ρ` of `A`), then the
polynomial part from the top coefficient down, each coefficient by `rdeSolFr` one level down on
reduced codes, until the residual has degree `< deg A` or a coefficient equation has no
solution. It proposes nothing for `l ≥ 3`, for `l = 2` with `deg A ≥ 2`, and for `l = 2` over
three or more levels (13 s to minutes: those inputs keep their old answer), nor a polynomial
part when `k > 0`.

Front end: `frontRootEK`/`frontRoot0K`/`frontRootSumK`/`frontRootAutoK` (`Mixed/KumTowerK.lean`):
a182's reading of the expression, every component decided (a zero component is `true`; `e₀` by
`elM`, either answer), the answer their conjunction. `Uni.uDecideKumK_spec`,
`Uni.uDecideKumKR_spec`.

### 4. In `rtb`

`PE.a187Kum?` after `PE.a182Kum?`, with the same untrusted gate (`Uni.xlRefuse` or
`Uni.kumGate`, also with `exp(k b)` read as the `k`-th power of `exp(b)`; `Uni.kumGateR` after
`w = x^(1/k)`), in `xlS` and in `Main.answer`. "Elementary" is answered only where
`Uni.xlRefuse` would refuse (then with the antiderivative of `towerText` in the default mode
when that route finds one): a first version answered every elementary input of the gate and
took two existing vectors (`(1/x + eˣ)/(2√(log x + eˣ))` and one more) away from the routes
that print their antiderivative in `--total` (seen by comparing the outputs of the two binaries
on the 190 vectors with a root, an exponential and a logarithm; the benchmark statuses did not
show it). With the restriction the outputs of those 190 vectors are unchanged in the four modes (first 160 characters of each
line; apart from the 13 new vectors, only the seconds in "the search for a certified antiderivative was
abandoned after … s" differ, on two inputs; `work/cmpout_final.txt`). None of the 989
N vectors with an exponential and a root but no logarithm is answered by the new route
(`work/cmpout3.txt`, default mode). Cost of the route where it gives up: about 0.9 s on
`1/√(e^{5x} − x e^{3x} + (x−1)eˣ + x²)` (3.4 s → 4.3 s, measured alternately on the two
binaries); on the 177 older vectors with a root, an exponential and a logarithm the total time
moves like that of the other vectors (ratio 1.12 against 1.11 between the two benchmark runs).

Targets of the task and other inputs, before (binary of `~/src/rtb`, 616a78f) and after, answer and
seconds in the modes default / `--total` / `--ref` / `--nocert` (`-` no answer, `T` cut at 20 s):

| input | before | after | |
|---|---|---|---|
| `sqrt(exp(x) + log(x)**2)` | - 1.18 / - 1.00 / - 0.64 / - 0.62 | - 0.88 / - 0.86 / - 0.54 / - 0.50 | target 1 (kernel): unchanged |
| `1/sqrt(exp(x) + log(x)**2)` | - 0.25 / - 0.26 / - 0.29 / - 0.23 | - 0.30 / - 0.29 / - 0.31 / - 0.32 | target 1 (kernel): unchanged |
| `1/(exp(x) + log(x)**3)**(1/3)` | - 0.28 / - 0.28 / - 0.29 / - 0.26 | - 0.31 / - 0.35 / - 0.36 / - 0.33 | target 1 (kernel): unchanged |
| `exp(2*x)/(exp(x)+log(x))**(2/3)` | - 0.18 / - 0.23 / - 0.25 / - 0.23 | N 0.41 / N 0.43 / N 0.49 / N 0.45 | target 2: decided |
| `1/(exp(x)+log(x))**(4/3)` | - 0.29 / - 0.28 / - 0.25 / - 0.30 | N 0.45 / N 0.44 / N 0.46 / N 0.45 | target 2: decided |
| `1/sqrt(exp(2*x)+exp(x)+log(x))` | - 0.33 / - 0.33 / - 0.36 / - 0.32 | - 0.33 / - 0.35 / - 0.35 / - 0.34 | target 3 (gcd ≠ 1): unchanged |
| `sqrt(exp(x)+1)*sqrt(log(x)+1)` | - 0.93 / - 0.67 / - 0.18 / - 0.24 | - 0.80 / - 0.75 / - 0.17 / - 0.17 | target 5: unchanged |
| `1/(exp(x)+log(x))**(7/3)` | - 0.36 / - 0.24 / - 0.30 / - 0.33 | - 0.38 / - 0.37 / - 0.40 / - 0.43 | l = 3: no proposal, unchanged (N in 13 s with one) |
| `1/(exp(x)+log(log(x)))**(4/3)` | - 19.70 / T 20.03 / T 20.02 / T 20.03 | T 20.02 / T 20.02 / T 20.02 / T 20.02 | l = 2, three levels: no proposal; both binaries stop at the tool's own 16 s limit, after 19.3 s before and 22.9 s now (the new route repeats about 3 s of a182's front work before giving up): slower, no answer either way |
| `(exp(3*x)+x)/(exp(2*x)+exp(x)+log(x))**(5/3)` | - 0.64 / - 0.81 / - 0.72 / - 0.64 | - 1.11 / - 1.10 / - 1.02 / - 1.14 | l = 2, deg A = 2: no proposal, unchanged |
| `exp(2*x)/(exp(x)+log(log(x)))**(2/3)` | - 19.05 / - 19.62 / T 20.02 / T 20.02 | N 5.48 / N 5.67 / N 5.47 / N 5.42 | three levels, l = 1: decided |
| `exp(x)/(exp(x)+log(x))**(3/2)` | - 16.26 / - 16.31 / T 20.03 / T 20.02 | N 0.38 / N 0.44 / N 0.42 / N 0.43 | decided |
| `(2*exp(2*x)*(exp(x)+log(x)) + exp(2*x)*(exp(x)+1/x)/2)/sqrt(exp(x)+log(x))` | E 4.34 / E 4.37 / E 0.36 / E 0.35 | E 4.44 / E 4.48 / E 0.50 / E 0.42 | E (d/dx of e^{2x} √(eˣ + log x)), already answered: unchanged |
| `exp(x)*log(x)+exp(x)/x + (exp(x)+1/x)/(exp(x)+log(x))**(2/3)` | E 0.30 / E 0.07 / E 0.14 / E 0.11 | E 0.19 / E 0.07 / E 0.07 / E 0.07 | E, already answered (a179): unchanged |

The 13 new vectors (`newvectors.txt`, all N): 0.33–0.76 s in the four modes; before, 11 refused at once
and two (`1/(eˣ + log x)^{3/2}`, `e^{2x}/√(eˣ + log x)`) without an answer after 16 s (cut at 20 s
in `--ref` and `--nocert`). Each is checked independently with sympy (`checks/check_vectors.py`:
Hermite step, forced coefficients, the coefficient equations decided by `risch_integrate`).

Benchmarks on the final binary (5808 vectors; the Mac shared with four other agents, load 6–10), against
the baseline `merge180-184/b_*.out` (5795 vectors): no status and no answer letter changed in any mode,
`checks/cmpbase.py`.

* `python3 scripts/bench.py 20 tests/integrals.txt`:
  `ok 5808, wrong 0, timeout(20s) 0, no answer/rejected 0`  
  `complete certified answers: 4556; elementary certified without its antiderivative: 1105; certified after a change of variable made by the tool: 86`  
  `total time of the correct answers 2673.8s, slowest 9.06s (root(2x^6+1, 6))`  
  (baseline: 2401.5 s, slowest 7.31 s)
* `python3 scripts/bench.py 20 tests/integrals.txt --total`:
  `ok 5808, wrong 0, timeout(20s) 0, no answer/rejected 0, outside the class 0`  
  `complete certified answers: 4579; elementary certified without its antiderivative: 1229; certified after a change of variable made by the tool: 0`  
  `total time of the correct answers 2850.0s, slowest 8.53s (root(2x^6+1, 6))`  
  (baseline: 2574.2 s, slowest 7.36 s)
* `python3 scripts/bench.py 20 tests/integrals.txt --ref`:
  `ok 5808, wrong 0, timeout(20s) 0, no answer/rejected 0, outside the class 0`  
  `complete certified answers: 3171; elementary certified without its antiderivative: 2637; certified after a change of variable made by the tool: 0`  
  `total time of the correct answers 1455.9s, slowest 6.73s (root(2x^6+1, 6))`  
  (baseline: 1438.4 s, slowest 7.03 s)
* `python3 scripts/bench.py 60 tests/integrals.txt --nocert`:
  `ok 5808, wrong 0, timeout(60s) 0, no answer/rejected 0, outside the class 0`  
  `complete certified answers: 3176; elementary certified without its antiderivative: 2632; certified after a change of variable made by the tool: 0`  
  `total time of the correct answers 1387.3s, slowest 6.71s (root(2x^6+1, 6))`  
  (baseline: 1374.1 s, slowest 7.40 s)

Slowest new vector: 0.67 s (default), 0.64 s (`--total`), 0.60 s (`--ref`), 0.63 s (`--nocert`).
The totals in the default and `--total` modes are 11 % above the baseline on the older vectors, uniformly
over the file (machine load: the ratio is 1.12 on the 177 older vectors with a root, an exponential and a
logarithm and 1.11 on the 5618 others; `--ref` and `--nocert`, run later under less load, are within 1 %).

### 5. Not done

* **The kernel branch** (`A(0)` a constant times an `n`-th power: `√(eˣ + log²x)`,
  `1/√(eˣ + log²x)`, `1/(eˣ + log³x)^{1/3}`): profiled (section 1), not repaired. A certificate
  route needs the logarithmic part with a `θʲ`-component (the kernel element `ⁿ√A(0)`): a
  checker for "the residual is `c · (kernel column)` plus a solvable part" and a degree lemma
  with a nonempty kernel. An idea not pursued: the specialisation `t = 0` (the integrand
  `e(0) θ₀ʲ` one level down must be elementary) would give N at once for the two denominators,
  but needs the theory of places of `Fₘ(t, θ)` above `t = 0`.
* **`gcd(n, deg A) ≠ 1`** (`1/√(e^{2x} + eˣ + log x)`): `krDecideC_correct` assumes it
  (the place at infinity is then not totally ramified and a logarithm can have a `θʲ`-part);
  nothing here removes that hypothesis. `kumRde_top` itself does not need it.
* **A logarithm on top** (the analogue of `kumRde_no_sol`/`kumRde_top` for `t′ = η`): not
  started.
* **`g017`, `n025`** (`√(eˣ + 1) √(log x + 1)`): not started.
* **Positive answers**: the checker answers `some true` and the decider is proved for both
  answers, but every elementary input tried was already answered by a179's exact-derivative
  route before the gate; no new E vector. No printer for the certificate `y₀` (the antiderivative
  is `y₀ θʲ`): the default mode borrows `towerText`.
* `l ≥ 3`, `l = 2` with `deg A ≥ 2` or over three levels, `k > 0`: no proposal (time).

<!-- Continues notes/survey174.md, after the section "a188 (2026-12-19): three stacked
exponentials beside sines and cosines; the fifth root of a sine" (its "not done" items 1, 2 and
a184's two unvouched N answers are the subject of this section). -->

## a195 (2026-12-21): the gates of `xe2DecideC`, the cost and the degree gate of `lx2Decide`

* **Laurent solutions** (`Mixed/TrigExp2SumL.lean`). a188's counterexample
  `eˣ exp(eˣ + exp eˣ) = (exp(exp eˣ))′` (solution `1/v₂`) is handled by shifting: `Y = v₂ᴷ y`
  turns `y′ + χ y = A` into `Y′ + (χ − K lv₂) Y = v₂ᴷ A`, and with `K` such that the real part of
  the `v₂⁰`-coefficient of the shifted character is `0` the polynomial reduction applies. What the
  reduction really needs is `r lv₂ − q₀ ∉ ℤ lv₁` (`r ≥ 1`); a Wronskian test covers the
  remaining `q₀` (`exp(x eˣ) cos(exp eˣ)`: `q₀ = (1 + x) eˣ`). The shift `K ≤ 6` is a proposal;
  `xe2_no_rde_lau` is proved for every `K`.
* **Several real parts.** `G = ℤ c + {P(v₂) | P(0) = 0}` meets `ℤ lv₂ + ℤ lv₁` in `0` when the
  Wronskian of `c, lv₂, lv₁` is not `0` (or `c = 0`); this admits `exp(exp eˣ)` beside
  `exp(eˣ exp eˣ)` and `exp(x eˣ)` beside `exp(exp eˣ)`.
* **`lx2Decide` speed.** The search over the choices of the four exponentials (4⁴ ordered tuples) is
  unchanged; the time was in `COps.monomial` arithmetic on unnormalized fractions three levels
  deep (every sum cross-multiplies, every derivative squares the denominator, also when all
  denominators are `1`). `COps.monomialF` (`Mixed/CFracFast.lean`) adds the polynomial fast path
  with a proof that it models the same field, and `lauResCodeChkF` tests `r′ ≠ 0` without
  inverses: 0.4 s on the three a188 vectors (they ran 3.6–5.9 s), so the assignment was not
  picked from the tower structure (not needed for the target).
* **Equal degrees.** `n s_θ = k s_T` is excluded by a cross product of coefficients at one index
  (`lxCross_ne`), so `s_θ = v₂ + x`, `s_T = v₂` pass.
* **a184's unvouched answers.** Both reduce, with `u = sin x`, to curves of genus 1
  (after an eigenspace split for `cos(x)^(1/3)/(2 + cos x)`), and the residue divisors are
  points of `y² = x³ ± 1` over `ℚ(3^(1/3))` and `ℚ(2^(1/3), √−3)`; non-torsion is shown by two
  reductions of incompatible orders (`work/torsion_check.py`). The other eigencomponent of the
  second input, `2 du/((3 + u²)(1 − u²)^(1/3))`, *is* elementary (sum of logarithms of the flex
  tangents; remainder 0 to 40 digits, `work/omega2.py`) — a classical example.
* **Not covered.** Poles of `r(θ)` outside `ℚ(i)` (`cos 2x/(2 + sin(exp eˣ))`: poles
  `θ = i(−2 ± √3)`, needs the residue test over `NF M` with `i` mapped into `M`) and of order
  above 2; `s_θ = λ s_T` with `λ ∈ C(x, v₁) \ ℚ` (the cross product vanishes); a hyperbolic
  `gradV` (`u = cosh`, root of `u² − 1`; `sinh(x)^(1/3)/(2 + cosh x)` still runs 16 s to no
  answer), sums of terms of different degrees in the root, two roots of one complementary
  function; `exp(exp eˣ) cos x + exp(exp(2eˣ)) sin x` (`exp(2eˣ)` is not read as `v₂²` there).

## a193 (2026-12-21): residues at the finite places of a where-curve; characters failing `HJ`

Files: `Mixed/NKProp193.lean` (unverified proposals), `Mixed/FrontNKP193.lean`, `Mixed/EigRed193.lean`,
`CLI/NK193.lean`, `CLI/Eig193.lean`; hooks in `Main.lean` (`a193NKText` in place of `a189NKText`,
then `a193EigRedText`).

**Part A — what was proved, and what was not.** The task asked for a Rothstein–Trager residue
criterion on the curve (residues at the finite places must be constants; subtract the logarithmic
part; fall back on the residue-free decision). What is formalised is the *constructive half plus a
necessary condition*, not the criterion itself:
* `nkSubC_spec`: for any proposed `(c, U)` and `(Wn, Wd)`, `f − ∑ c U′/U − ∑ (Wn/Wd)′` is computed
  exactly (with `θ′` from the Bezout identity), and `∫ f` is elementary iff `∫` of the rest is
  (the subtracted part is elementary whatever was proposed). So every answer after a successful
  subtraction is certified in both directions (`nkTry_sound`, `nkTry_valid`).
* the proposals come from local Laurent expansions at places `(t₀, a)` with `a ∈ ℚ` a root of the
  denominator and `P(t, a)` of degree one in `t` (unverified, `P193.propRoot`): rational
  residues and polar parts only.
* when no proposal passes, the only "not elementary" route is the trace test `nk_trace_nec`
  (if `∫ Tr(f)/n` is not elementary then `∫ f` is not). A non-constant residue is *not* by itself
  turned into "not elementary": there is no formal statement "a residue at a finite place of the
  curve that is not constant ⇒ not elementary". An N answer comes either from a189's checked
  route after a subtraction, or from the trace test; the text printed does not say which.
* not done: number-field places (`NF M`: `1/(x (y² − 2))` is refused), places where `P(t, a)`
  is not linear in `t`, non-squarefree reduced denominators beyond what the polar-part proposal
  removes (`1/(x (y − 1)²)` works: its polar part `−4/(y − 1)` is subtracted), the exponential
  top level (Part A.2), and the speed of the quartic (A.3: 2.1–2.5 s, unchanged).
* speed: the proposals cost time: `1/(x (y − 1)²)` takes 6.6–7.2 s, `1/(x (y − 1)(y − 2))`
  4.1–4.6 s (not among the vectors for the first; the series expansion `P193.cSer`/`evS` with
  `K` terms and the second `nkRun` on the larger denominator are the suspects, not profiled).

**Part B.** On `yⁿ = G`, a sum of eigen-terms whose exponents share `d = gcd(n, j₁, …) > 1` is
a sum on `v = y^d/ρ`, `v^{n/d} = G₁`, `G = ρ^{n/d} G₁` (`EigU.redProp` proposes `ρ` from the
squarefree chain, the identity is checked); `Kc(x, y)` is algebraic over `Kc(x, v)`, so
`hasElementaryIntegral_isAlgebraic_iff` transfers the decision (`EigU.eigRedDec_spec`). This
replaces the "averaging over rotations" argument a189 had in mind: no root of unity is used. The
reduced curve must satisfy a189's `EigCurve.Hyp`/`HJ`; when it does not (`n′ ∣ deg G₁`:
`root(x²(x + 1)³(x + 2), 6)³ = x(x + 1)√((x + 1)(x + 2))`; a pole outside the zeros of `G`:
`root(x²(x + 1)³, 6)³/(x + 2)`) the input stays undecided. Mixed classes: `uDecideEigMix k`
splits off a class decided elementary (a183's `ES.exactSplit_ok`) up to `k` times; a sum with two
non-elementary classes is not decided (it needs "elementary ⇒ every class elementary", a trace to
`Kc(x, y^d)`).

Observed, not fixed: `y^3 where y^6 = x^2*(x+1)^3` runs for over 60 s in the default and `--ref`
modes on both the main binary and the clone (the default time limit of 16 s does not fire), while
`root(x^2*(x+1)^3, 6)^3` answers in 0.07 s; the hang is before the timed part (the reading of the
curve), not investigated.

## a190 (2026-12-21): one root over an exp/log tower — the coefficient criterion along a rational branch (kernel branch, `gcd(n, deg A) ≠ 1`), `n025`

Continues `notes/survey174.md`, after the section "a187 (2026-12-19): one root over an exp/log
tower — numerators of any degree, poles of order 2, and where the 40 s really go" (its list "Not
done", items 1–4). Files: `Mixed/KumSeries.lean`, `Mixed/KumSeriesInf.lean`,
`Mixed/KumTowerS.lean` (new); `CLI/Parse.lean` (`PE.a190Kum?`, `a190KumText`,
`PE.a190RootMerge`, one import line, three chain edits), `Main.lean` (one `else if`).

### 1. What replaced the kernel branch: a necessary condition, not the Risch equation

a187 measured `krDecide` on `1/√(eˣ + log²x)`: 40 s, of which the torsion oracle, the witness and
the kernel column take 35 s. The task proposed a certified checker for "a residual that is a
kernel-column multiple plus a solvable part". I did not build that. In the kernel branch
(`A(0) = κ βⁿ`, `β` one level down, `κ` a rational) `θ` has a branch **rational** over
`Fₘ` at `t = 0`, and there a much cheaper argument works:

* `Fₘ(t, θ)` embeds in `Fₘ((t))` (`t ↦ X`, `θ ↦ κ^{1/n} β (A/A(0))^{1/n}`), the derivation
  becomes `δ + g′ X d/dX`, **diagonal on the coefficients**: `(z′)_q = z_q′ + q g′ z_q`
  (`Curves.coeff_dS_single_one`).
* A logarithmic derivative `u′/u`, `u = X^r w (1 + E)` (`E` of positive order), is
  `r g′ + w′/w + (1 + E)′/(1 + E)`; for `q ≠ 0` its coefficient of index `q` is that of the
  derivative of a truncated `log(1 + E)`, again `V′ + q g′ V` (`LaurentSeries.coeff_logDeriv_tw`).
* Liouville: if `∫ f` is elementary, every coefficient `f_q`, `q ≠ 0`, of the expansion of `f` is
  `V′ + q g′ V` for some `V` one level down (`SuperData.coeff_liouville_zero`; the data lifted
  to a realization over all the constants by `kr_lift`, which also supplies `κ^{1/n}`).
* From a truncated expansion (`SuperData.coeff_criterion`): `A ≡ κ Pⁿ` and `R Aˡ ≡ B Pʲ` modulo
  `t^{K+1}` give the coefficients `R_i`, `i ≤ K`, of `B θʲ/(tᵏ Aˡ)` up to the constant `σʲ`.

The checker `krSer` (`MTower.krSer_correct`) checks the two congruences on untrusted `P`, `R`,
`κ` and calls the tower's Risch solver `rdeOKFr` one level down on the reduced coefficient
`R_i`; `false` from the solver proves N. The proposer (`krSerPropose`) uses a182's `krZ` for
`z` with `zⁿ A(0)` rational, the binomial series on reduced codes, and the first index without
solution, `K = k + 4`.

**Consequences.** No torsion oracle, no witness, no kernel column; no condition on
`gcd(n, deg A)`, `gcd(j, n)`; the right-hand sides are reduced before the solver (a187's 57 s vs
milliseconds). But the criterion is **necessary, not sufficient**: it never proves E. On the
three targets it refutes at `q = 1` (`1/√(eˣ + log²x)`: `f₁ = −1/(2 log³x)`, `V′ + V = f₁` has
no solution in `ℚ(x, log x)`).

### 2. `gcd(n, deg A) ≠ 1`: the branch at infinity

`Mixed/KumSeriesInf.lean`: with `τ = 1/t` (an exponential, `τ′ = −g′ τ`) and
`θ₁ = θ τ^{N/n}` (`n ∣ N`, `deg A ≤ N`), `θ₁ⁿ = A*(τ)` (the reflected polynomial) and
`B θʲ/(tᵏ Aˡ) = B* θ₁ʲ/(τ^{k'} A*ˡ)` over the same field; `krSerInf`/`krSerInf_correct` reduce to
`krSer`. `1/√(e^{2x} + eˣ + log x)` (`A(0) = log x` is not a square, the leading coefficient
`1` is) is refuted at the coefficient of `τ³`
(`V′ − 3V = 3/8 − (log x)/2` has no solution in `ℚ(x, log x)`; sympy check), N in 0.5–0.8 s. What replaces `krDecideC`'s hypothesis `gcd(n, deg A) = 1`:
nothing on the degree — a rational branch over `t = 0` or `t = ∞`. The "no logarithm with a
`θʲ`-part" side is not needed: the criterion bounds every logarithmic derivative at once.
`krDecideC_correct` itself is unchanged, and the E side for `gcd ≠ 1` is not done.

### 3. The decider and the route

`Curves.MT.Front.frontRootESer` (a182's `frontRootENeg` with `krSerAuto2` = `t = 0` then
`t = ∞`), `frontRootSumSer_sound` (`kl_componentsW`: one refuted component `j ≥ 1` refutes the
sum), `Uni.uDecideKumSX_spec` (parsed order, then exponentials of the radicand last: `swapE`),
`Uni.uDecideKumSR_spec` (after `w = x^(1/k)`). The component `j = 0` is **not** tried
(`frontRootCSer` answers `none`): it is a182's (`frontRoot0Neg`), run under the same gate just
before; running it again cost 5 s on the elementary input
`((eˣ + 2 log x/x)/(2√(eˣ + log²x)) − 1/x)(√(eˣ + log²x) + log x)/eˣ`, which then lost its answer
in `--total` (16 s limit). In `rtb`: `PE.a190Kum?` after `PE.a187Kum?` in the `xlS` chain (same
gate: `Uni.xlRefuse`, `Uni.kumGate`; `Uni.kumGateR` for `uDecideKumSR`), and in `a179Late`
only for the late gate (`Uni.kumGateK` and not the first gate: no route runs twice). N only.
The route is skipped when the input has no logarithm and no exponential of an exponential: on
13 existing vectors of that kind (`1/√(2e^{2x} − 2eˣ + x²)`, `eˣ/√(x² e^{4x} + e^{2x} + 1)`, …)
the first version answered N before `uKEq`/`uDecideKEK`, which had answered them; same answer,
another certificate (found by diffing the printed outputs of the two binaries in `--ref` on the
1032 N vectors with an exponential or a logarithm and a root). With the restriction those 13
print exactly as before.

### 4. `n025`: merging two radicals

`PE.a190RootMerge`: `root(a, n) root(b, n) → root(a b, n)` (`a ≠ b`, also `u root(a, n)
root(b, n)`), the last of a179's cheap readings (theorem `Uni.CR179.rootMul_rv`, a179). a179's
`PE.a179RootMerge` only merged when the product is a radicand of the input. `√(eˣ + 1) √(log x + 1)`
is then N in 0.2–0.7 s (by the existing chain on `√((eˣ + 1)(log x + 1))`), with
`1/(√(eˣ + 1) √(log x + 1))`, `∛(eˣ + 1) ∛(log x + 1)`, `√(eˣ + x) √(log x)`.

### 5. Measures

Default / `--total` / `--ref` / `--nocert`, seconds (`-`: no answer), old binary (bbbcca3) →
new (agent scratch `work/all_old.out`, `work/all_new.out`; the final report has the table).

* `√(eˣ + log²x)`: `-` 0.7/0.7/0.4/0.4 → N 2.2/0.8/0.6/0.6; `1/√(eˣ + log²x)`: `-` → N 0.4;
  `1/∛(eˣ + log³x)`: `-` → N 0.6; `1/√(e^{2x} + eˣ + log x)`: `-` → N 0.5;
  `n025`: `-` 0.6/0.6/0.1/0.1 → N 0.3/0.3/0.2/0.2.
* Unchanged, no answer: `1/(eˣ + log x)^{7/3}`, `1/(eˣ + log log x)^{4/3}` (both binaries at the
  tool's 16 s limit), `(e^{3x} + x)/(e^{2x} + eˣ + log x)^{5/3}`, `g017` (14.2 s → 16.0 s in
  the default mode, the route tries `uDecideKumSR` before giving up), `1/(e^{2x} + eˣ + 1/x⁴)^{1/4}`,
  `1/(e^{3x} + eˣ log x + x)^{1/3}`, `e^{−x}/√(eˣ + log²x)`, `1/(e^{4x} + eˣ + log x)^{1/4}`.
* Benchmarks (5882 vectors): `wrong 0`, `timeout 0`, no status changed, certified counts =
  baseline + 18 in the four modes; the touchable class 2–3 % slower in the default and `--total`
  modes; the elementary vector `-(exp(x)/3 + 1/3)/((x + exp(x))**(2/3)…` 5.4 → 6.4 s.

### 6. Not done

* **`g017`** and every input with `A(0)` a constant and coefficients over `ℚ(x)` or with
  logarithms whose equations are solvable (`log x/∛(eˣ + 1)`, `x/∛(e^{x²} + 1)`): the criterion
  is vacuous (`V′ + q V = c log x` has `V = c(log x/q − 1/q²)`). `g017` needs the exponential
  case over a curve whose base field is itself a tower (`kyDecide` over a tower, survey161 §3).
* **`1/(eˣ + log x)^{7/3}`**, three levels with `l = 2`, `deg A = 2` with `l = 2`: no rational
  branch (`A(0) = log x` not a cube, `3 ∤ deg A`): a187's `krCert` route, whose proposer does
  not cover them (task item 2, not started).
* **Positive answers in the kernel branch**: the criterion is one-sided; no E vector.
* **A logarithm on top** (radicand of positive degree in a top `log`): not started. (The
  coefficient criterion has an analogue at `L = ∞` — the derivation is triangular there, not
  diagonal — used only in the written check of the `n025` family.)
* **Item 5 (sharing a182's and a187's front work)**: only the `j = 0` duplication and the second
  call in `a179Late` were removed, and exp-only inputs skip the route
  (`1/√(e^{5x} − x e^{3x} + (x − 1)eˣ + x²)` is back to its old route and time). The components
  are still compiled again after a182/a187: one shared compilation would remove the remaining cost.

<!-- Continues notes/survey174.md, after the section "a190 (2026-12-21): one root over an exp/log
tower — the coefficient criterion along a rational branch (kernel branch, `gcd(n, deg A) ≠ 1`),
`n025`" (its list "Not done": `1/(eˣ + log x)^{7/3}`, three levels with `l = 2`, `deg A = 2` with
`l = 2`, and `g017`). -->

## a213 (2026-12-24): one root over an exp/log tower — the branch over `Fₘ(ⁿ√A(0))`, the residue at a pole (`g017`), and the order of the routes on deep towers

Files: `Mixed/KumSeriesAlg.lean`, `Mixed/KumSeriesPole.lean` (new); `Mixed/KumTowerS.lean`
(`krSerAuto2` → `krSerAuto3`, `frontRootEPole`, `frontRootCSer`, `outFirst`, `swapRunV`, `swapEV`,
`swapOut`, `topExpU`, `uDecideKumSG`, `uDecideKumSX`); `CLI/Parse.lean` (the certificate text of
`PE.a190Kum?`, `PE.a213Deep`, `a213DeepText`; no chain edit); `Main.lean` (`withLimitRace`,
`a202Bud`, the step of a182/a187/a190 in `answer`); `RischTragerBronstein.lean` (two imports).

### 1. No rational branch: the branch over an algebraic extension, untwisted and traced down

a190's criterion needs a branch of `θ` over `t = 0` rational over `Fₘ` (`A(0) = κβⁿ`, `β ∈ Fₘ`).
On `1/(eˣ + log x)^{7/3}` (`A = t + log x`), `(e^{3x} + x)/(e^{2x} + eˣ + log x)^{5/3}`,
`1/(eˣ + log log x)^{4/3}` there is none: `A(0)` is `log x` or `log log x`. The branch exists
over `K = Fₘ(β)`, `βⁿ = a₀ = A(0)`: `θ = β P(t)`, `P = (A/a₀)^{1/n} ∈ Fₘ[[t]]`, and

* the derivation of `K((X))` is still `δ + g′ X d/dX`, diagonal; Liouville gives, for each
  index `q = i − k ≠ 0`, `V ∈ K` with `V′ + q g′ V = βʲ Rᵢ`, `R = B Pʲ/Aˡ` (coefficients in `Fₘ`)
  (`SuperData.coeff_liouville_zeroK`, `coeff_criterionAlg`: a190's proofs with the series over
  any differential extension `K` of the base; `embG_dSW` already allowed it);
* **untwisting** (`Differential.untwist`): `β′/β = a₀′/(n a₀)`, so `W = V/βʲ ∈ K` solves
  `W′ + (q g′ + (j/n) a₀′/a₀) W = Rᵢ`, an equation with coefficients in `Fₘ`;
* **descent by the trace** (`Differential.rde_descent`, from `trace_deriv`):
  `Tr_{K/Fₘ}(W)/[K : Fₘ]` solves it in `Fₘ`. In the proof `K` is the splitting field of
  `Xⁿ − a₀` with the unique extended derivation (`differentialFiniteDimensional`); no
  irreducibility of `Xⁿ − a₀` is needed.

So an index whose untwisted equation has no solution in `Fₘ` refutes the integral. The tower's
solver takes the potential `(i − k) g′ + (j/n) a₀′/a₀` as an `FRep` with one logarithmic term
(as a187's `topFr`). Checker `krSerB` (`MTower.krSerB_correct`, every certificate), proposer
`krSerBPropose` (binomial series of `(A/a₀)^{1/n}` and `(A/a₀)^{j/n − l}` on reduced codes, no
`n`-th root of anything; the candidate indices are those with `Rᵢ ≠ 0`), `krSerBAuto`, and
`krSerAuto3` = `krSerAuto2` (a190: `t = 0`, `t = ∞`) then `krSerBAuto` (`krSerAuto3_correct`).
When `A(0) = κβⁿ` the new check is a190's up to `W = β^{-j} V`; it runs after a190's so that
a190's certificates do not change.

Three things made it fast (measured with a compiled profile, section 4):

* the checker is run on the certificate **cut at the candidate index** `i` (modulo `t^{i+1}`):
  its zero tests on the unreduced powers `Pⁿ`, `Aˡ`, `Pʲ` modulo `t^{k+5}` took 15–80 s
  interpreted on the three-level input, against 1.5 s for the expansion itself;
* the Risch equation is solved **once** (by the checker; the proposer no longer solves it to
  choose the index);
* a component with `B = 0` is refused before any expansion (`krSerAuto3`; the component
  `j = 1` of `θ²/A²` cost 0.65 s of expansions of zero).

On the three targets the refuting index is `i = 1`:

| input | `R₁` | potential | |
|---|---|---|---|
| `1/(eˣ + log x)^{7/3}` (`θ²/A³`) | `−(7/3)/log⁴x` | `1 + 2/(3x log x)` | `Fₘ = ℚ(x, log x)` |
| `(e^{3x} + x)/(e^{2x} + eˣ + log x)^{5/3}` (`(t³ + x) θ/A²`) | `−(5/3) x/log³x` | `1 + 1/(3x log x)` | |
| `1/(eˣ + log log x)^{4/3}` (`θ²/A²`) | `−(4/3)/(log log x)³` | `1 + 2/(3 x log x log log x)` | `Fₘ = ℚ(x, log x, log log x)` |

Why no solution (written argument, `checks/check_vectors.py`): with `Y` the logarithm in `a₀ = Yᵉ`
(`Y′ = μ ∈ F`, `F` the field below), a solution `W ∈ F(Y)` has no pole at `Y = λ ≠ 0` (normal
place, the order would rise), so `W = ∑_{a ≤ m ≤ b} w_m Yᵐ`. The coefficient of `Yᵐ` is
`w_m′ + w_m + (m + 1 + e j/n) μ w_{m+1}`. At the top, `w_b′ + w_b = 0` unless `b` is the exponent
`−s` of the right-hand side (`e^{−x} ∉ F`), so `b ≤ −s`; at the bottom, `(a + e j/n) μ w_a` is the
coefficient of `Y^{a−1}`, non-zero since `e j/n ∉ ℤ`, so `a − 1 = −s`: `a > b`, impossible.

### 2. `g017`: the residue at a normal pole with a rational branch

`g017 = (−3x + log(√x + 2) + log(√x + 3) − 3)/(∛(e^{√x} eˣ + 1) + 3)`. a190: "the criterion is
vacuous there (`A(0) = 1`, all coefficient equations solvable); it needs Bronstein's exponential
case over a curve whose base is a tower". It does not. `1/(θ + 3) = (θ² − 3θ + 9)/(A + 27)`:
every component has the denominator `A + 27 = e^{√x} t + 28` (`t = eˣ` on top), which
`frontRootESer` refuses (a182's shape `B θʲ/(tᵏ Aˡ)`). The obstruction is at the **normal
place** `t = τ = −28 e^{−√x}`, `θ = −3`: rational over `Fₘ` (`A(τ) = −27 = (−3)³`), unramified
(`A(τ) ≠ 0`), and `τ` is not a constant — the pole moves.

With `X = t − τ`: `X′ = g′ t − τ′ = a + g′ X`, `a = g′ τ − τ′`, and the derivation of `Fₘ((X))` is
`(z′)_k = z_k′ + k g′ z_k + (k + 1) a z_{k+1}` (`Curves.coeff_dS_normal`): triangular, not
diagonal. If `a ≠ 0`:

* a pole of order `r ≥ 1` of `v` gives the coefficient `−r a v_{−r} ≠ 0` of `X^{−r−1}` in `v′`
  (`coeff_deriv_pole`), so a simple pole of `f = v′ + ∑ cᵢ uᵢ′/uᵢ` forces `v` regular;
* `u′/u` has the coefficient `a · ord(u)` at `X⁻¹` (`coeff_logDeriv_pole`: `u = X^r w (1 + E)`);
* hence `f₋₁ = a ∑ cᵢ ord(uᵢ)` (`coeff_liouville_series_pole`, on the curve
  `SuperData.coeff_liouville_pole`): **`f₋₁/a` is a constant**.

For `f = B θʲ/D`, `D = (t − τ) D₁`, `D₁(τ) ≠ 0`, along the branch `θ(τ) = β`:
`f₋₁ = B(τ) βʲ/D₁(τ)` (`SuperData.pole_criterion`). The checker `krPole`
(`MTower.krPole_correct`) takes untrusted codes of `τ`, `β`, `D₁` and makes six zero tests
one level down (`A(τ) = βⁿ`, `D = (t − τ) D₁`, `β`, `D₁(τ)`, `a ≠ 0`, and the derivative of
`B(τ) βʲ/(D₁(τ) a)` non-zero): no Risch equation, no expansion. The proposer `krPoleAuto`:
`τ = −d₀/d₁` when the denominator has degree 1 in `t` (any `d₀, d₁ ∈ Fₘ`: `g017`), otherwise the
non-zero rational roots of a denominator with rational coefficients (`ratRootsQ`); `β` a
rational `n`-th root of the rational `A(τ)`. For `g017`:
`f₋₁/a = −27 N/(28 (1 + 1/(2√x)))` with `N` the numerator, not a constant.

For one exponential over `ℚ(x)` this is the residue test of the `ky`/`kz` deciders; here the
tower below `t` has any height, `τ` is any element of `Fₘ`, and the criterion is one-sided.

**The order of the tower.** `rspE` puts the nodes of the radicand first, so a logarithm that
occurs only outside the radicand (`log x/(√(eˣ + 1) + 2)`, `g017`) ends on top and the route
gives `none` (`.prim` on top). `Uni.outFirst` rewrites the radicand as
`0·u₁ + … + 0·u_r + expLast a` (`u_i` the exponentials and logarithms of the integrand outside
it), `Uni.swapOut` runs the decider on that. The rewriting has the same value in every field
(`expLast_val`, `outFirst_val`: it commutes sums and products and adds `0·u`), so the new
`swapRunV_ok` needs no zero test; `swapEV` is `swapE` without the test of `swapRun` in normal
forms, which took 8.8 s of 35 s interpreted on `1/(eˣ + log log x)^{4/3}`. `topExpU` (untrusted
gate) skips an order whose top is a logarithm before any component is compiled (5.4 s of the
10 s of `g017`).

### 3. Deep towers: the criteria beside the chain, not before or after it

`1/(eˣ + log log x)^{4/3}` had no answer at the limit in every mode, and the criterion alone
answers in 2.9 s: the time went to the routes before it in the chain (`PE.a182Kum?` 8.1 s,
`PE.a187Kum?` 7.5 s, both `none`; on `g017` 4.4 s and 3.2 s), and in the default and strict
modes these run in a thread stopped after 3 s (`RTB_MSK`), after which the chain starts again
from the beginning.

Putting `PE.a190Kum?` first on such inputs was tried and **rejected**: on the 68 test vectors
with at least three exponentials and logarithms that the route reads, `(x² + 1)/∛(eˣ + log(x + 1)
+ log x)` went from 1.6 s to no answer within the 15 s of `--ref` (the Risch equations of the new
criterion over `ℚ(x, log x, log(x + 1))` are slow, and a182's degree lemma answers at once),
and seven "elementary" vectors lost 1.1–2 s in the default mode.

What is done instead (`Main.lean`): on such an input (`PE.a213Deep`, an untrusted gate) the route
runs in its own thread **beside** the chain, and the first decision is taken
(`withLimitRace`). Both are certified decisions of the same question, so the verdict does not
depend on which thread ends first; the certificate text printed can. In the default and strict
modes the race is with the step of a182/a187 (`RTB_MSK`, 3 s), the criteria having `RTB_MSD`
(6 s); with `--ref`/`--nocert` it is with the whole reference function (`a202Bud`). The chain of
`refText` is unchanged, so `--no-limit` and every input outside the gate behave as before.

### 4. Measures (VM, main binary fdda48d against the a213 binary; seconds; `-` = no answer)

| input | before: default / `--total` / `--ref` / `--nocert` | after |
|---|---|---|
| `1/(exp(x)+log(x))^(7/3)` | - 1.30 / - 1.36 / - 1.29 / - 1.31 | N 1.41 / N 1.35 / N 1.32 / N 1.35 |
| `(exp(3*x)+x)/(exp(2*x)+exp(x)+log(x))^(5/3)` | - 3.54 / - 3.48 / - 3.66 / - 3.57 | N 1.52 / N 1.52 / N 0.99 / N 0.99 |
| `1/(exp(x)+log(log(x)))^(4/3)` | - 16.13 / - 16.13 / - 15.13 / - 15.14 | N 2.83 / N 2.88 / N 2.94 / N 2.97 |
| `1/(exp(x)+log(x))^(8/3)` | - 1.49 / - 1.50 / - 1.40 / - 1.46 | N 1.47 / N 1.45 / N 1.42 / N 1.46 |
| `exp(x)/(exp(x)+log(x))^(7/3)` | - 1.37 / - 1.42 / - 1.39 / - 1.35 | N 1.46 / N 1.42 / N 1.38 / N 1.42 |
| `1/(exp(x)+x+log(x))^(7/3)` | - 2.11 / - 2.08 / - 2.09 / - 2.05 | N 2.35 / N 2.28 / N 2.35 / N 2.37 |
| `1/(exp(x)+log(x))^(9/4)` | - 2.05 / - 1.87 / - 1.86 / - 1.83 | N 2.02 / N 1.85 / N 1.99 / N 1.84 |
| `1/(exp(2*x)+exp(x)+log(x))^(5/3)` | - 2.88 / - 2.96 / - 2.95 / - 2.96 | N 1.14 / N 1.12 / N 0.76 / N 0.76 |
| `1/(exp(x)+log(x)^2)^(7/3)` | - 2.14 / - 2.13 / - 2.13 / - 2.11 | N 2.06 / N 2.17 / N 2.13 / N 2.07 |
| `1/(exp(x)+log(x))^(5/2)` | - 16.96 / - 17.05 / - 15.14 / - 15.14 | N 1.14 / N 1.16 / N 1.15 / N 1.21 |
| `1/(exp(x)+log(x))^(7/2)` | - 17.24 / - 17.30 / - 15.12 / - 15.14 | N 1.38 / N 1.36 / N 1.46 / N 1.44 |
| `g017` | - 16.13 / - 16.12 / - 24.05 / - 24.53 | N 4.21 / N 4.21 / N 4.37 / N 4.45 |
| `log(x)/((exp(x^2)+1)^(1/3)-2)` | - 1.90 / - 2.06 / - 0.81 / - 0.80 | N 0.51 / N 0.63 / N 0.53 / N 0.51 |
| `(x+log(x))/((exp(x)+1)^(1/4)+2)` | - 2.46 / - 2.50 / - 1.03 / - 1.05 | N 0.68 / N 0.63 / N 0.69 / N 0.63 |
| `log(x)/((exp(x^2)+1)^(1/3)+3)` | - 1.92 / - 1.88 / - 0.79 / - 0.85 | N 0.49 / N 0.48 / N 0.49 / N 0.51 |
| `log(x+1)/((exp(x)+1)^(1/4)-3)` | - 2.36 / - 2.41 / - 1.07 / - 1.05 | N 0.69 / N 0.67 / N 0.69 / N 0.65 |
| `(log(x)+log(x+1))/(sqrt(exp(x^2)+1)+2)` | - 17.34 / - 17.43 / - 15.13 / - 15.15 | N 0.71 / N 0.63 / N 0.64 / N 0.65 |
| `log(log(x))/(sqrt(exp(x)+1)+2)` | N 6.66 / N 6.67 / N 4.46 / N 3.22 | N 0.67 / N 0.66 / N 0.65 / N 0.67 |

Also decided now (not added as vectors): `1/(eˣ + log x)^{10/3}` (2.3 s),
`x/(eˣ + log log x)^{5/3}`, `1/(eˣ + log log x)^{5/3}` (2.7–3.1 s; before: the limit).

Where the time of the route goes, compiled (`g017`, 3.6 s of the 4.2 s): `comp` of one component
into the four-level tower 0.65–0.70 s, and it runs for `a` and for each `eⱼ` in
`frontRootSumSer`, then again inside each front end (`frontRootEPole`, `frontRootESer`): four to
five compilations. Each call rebuilds the tower data (`ksOf Fc E` is a function, evaluated at
each access). Sharing the compiled components between the front ends would bring `g017` under
3 s; it needs the `_data`/`_sound` lemmas of a190's front ends restated on compiled data, and
was not done.

### 5. Not done

* **The E side with `gcd(n, deg A) ≠ 1`** (a190's item 3): both criteria are necessary
  conditions and answer N only; `krDecideC_correct` still assumes `gcd(n, deg A) = 1`.
* **The branch at `t = ∞` over `Fₘ(ⁿ√lc(A))`** (the analogue of §1 for a190's `krSerInf`): not
  written; no target needed it.
* **Poles not rational over `Fₘ`**: `τ` a root of a factor of the denominator of degree ≥ 2 in
  `t` that is not rational, or `A(τ)` not the `n`-th power of a rational (the checker accepts any
  `β ∈ Fₘ`; the proposer only finds rational ones: a `β` such as `log x` is not proposed). A
  branch over an extension at a pole would need §1's untwisting and trace there.
* **Poles of order ≥ 2 at `t = τ`** and the full triangular system: only the residue is used.
* **A logarithm on top of the tower** (a190's item 4): unchanged.
* **a187's `krCert` proposer** (task item 2 as written): not extended. The input it was meant
  for is N by §1 in 2.9 s, with one Risch equation one level down and no Hermite reduction.
* **Shared compilation of the components** (§4): `g017` stays at 4.2–4.5 s.

<!-- Continues notes/survey174.md, after the section "a213 (2026-12-24): one root over an exp/log
tower — the branch over `Fₘ(ⁿ√A(0))`, the residue at a pole (`g017`), and the order of the routes
on deep towers" (its list "Not done": positive answers / the E side with `gcd(n, deg A) ≠ 1`,
poles of order ≥ 2 at `t = τ`, a proposer for a187's `krCert` on three levels). It also closes
part of item 7 of notes/survey208.md (a216's analysis: w034, w190, w211). -->

## a220 (2026-12-24): one root over an exp/log tower — the Hermite shift of a component (both answers, any denominator), run beside the chain

Files: `Mixed/KumHerm.lean`, `Mixed/KumTowerH.lean` (new); `Mixed/KumTowerS.lean` (the docstring
of `frontRootEPole` only); `CLI/Parse.lean` (one import; `PE.a220Gate`, `PE.a220Kum?`,
`a220KumText`, `a220GateText`, `a220RaceText`; **no chain edit**); `Main.lean` (`waitTask`,
`firstSome2`, the argument `tx` of `withTwo` and `withThree`, `a202Bud`, the step of
a182/a187/a190 in `answer`, the refusal of `xlRefuseText`); `RischTragerBronstein.lean` (two
imports).

### 1. One identity for the five items

`θⁿ = A(t)`, `t = exp g` on top of a certified tower, `A ∈ Fₘ[t]` squarefree of positive degree,
a component `(B/D) θʲ` of the integrand. For `y = N/E ∈ Fₘ(t)`:
`(y θʲ)′ = (y′ + (j/n)(A′/A) y) θʲ` (`deriv_mul_radical`). So if

`B/D − B₂/D₂ = y′ + (j/n)(A′/A) y`            (*)

then `(B/D) θʲ − (B₂/D₂) θʲ` is the derivative of `y θʲ`, and `∫ (B/D) θʲ` is elementary iff
`∫ (B₂/D₂) θʲ` is: `MTower.krShift_hei`. (*) is the vanishing of the polynomial
`krShiftNum = (B D₂ − B₂ D) E² A − D D₂ ((N′E − N E′) A + (j/n) A′ N E)` in `t`: straight-line
arithmetic and one zero test (`krShift`; also `n > 0`, `D, D₂, E ≠ 0`). Nothing else is assumed:
not `gcd(n, deg A) = 1` (a187), not a rational or algebraic branch over `t = 0` (a190, a213), not
`D = tᵏAˡ`, not `j ≥ 1`. The proof is the identity; all the work is in the untrusted proposer.

Three conclusions, all in `MTower.krHAuto_correct` (an iff for whatever `krHAuto` returns):

* **`B₂ = 0` ⇒ elementary** (`krShift_elem`). This is item 1 (a190's E side with
  `gcd(n, deg A) ≠ 1`: a187's theorem needed the coprimality only for its N side; here the E
  side has its own statement), the poles of order ≥ 3 at the zeros of `A` of item 5 (w034) and
  the three levels of item 3.
* **`D₂ = (t − τ) D₁` ⇒ a213's residue criterion on the shifted component** (`krPoleTry`,
  `krPole_correct`): item 2. A pole of order `r ≥ 2` at a moving `t = τ` is lowered to a simple
  pole by `r − 1` Hermite steps; the criterion then reads the residue of `B₂/D₂`. No new
  analysis: the Laurent recursion that a direct proof would need is the Hermite reduction.
* **`D = c tᵏ Aˡ`, `gcd(n, deg A) = 1`, the residual `B₁/A ≠ 0` ⇒ a187's checker `krCert`** on
  `(Y, B₁)` of the proposal (`krCert_correct`, either answer), when `l ≤ cl` (`cl = 2` in
  `rtb`): item 3. a187's `krPropose` did one Hermite step for `deg A = 1` on two levels; this
  proposer is not limited in `l`, `deg A` or the height.

### 2. The proposer (`krHPropose`, untrusted)

* the component in lower terms: the powers of `A` common to `B` and `D` are removed first
  (`B Dᵣ = Bᵣ D` is checked by `krHAuto`); without it the compiled component of w034 has
  `deg D = 12` and `l = 11` and the proposer took 6–64 s;
* `D = c tᵏ Aˡ (t − τ)ʳ`, `τ = −d_{r−1}/(r d_r)` of the cofactor (any element of `Fₘ`: `8 − log x`,
  `x³ − x`, `7/x`); `r − 1` steps `c_s/(t − τ)ˢ`, `−s (g′τ − τ′) c_s = R(τ)/(τᵏ A(τ)^λ)`
  (`krTauH`); if `R(τ) = 0` at the end the pole is gone and the proposer goes on;
* Hermite steps at the zeros of `A` for any `deg A`: `(j/n − s) A′ N ≡ R` modulo `A` by an
  extended Euclid in `Fₘ[t]` (`krHermH`, `divModHU`);
* the polynomial part from the top coefficient down: a Risch equation one level down with the
  potential `((deg R − deg A − k) + j deg A/n) g′ + (j/n) a′/a` (`krPeelH`, the tower's
  `rdeSolFr`);
* **reduction of the codes**: with `redL` (the executable Euclid on nested fractions) the second
  Hermite step of `1/(eˣ + log x)^{5/2}` took 21 s (7 s in `lNumU`, 14 s in the exact division);
  with the unchecked candidate of `Mixed/MTRedFast.lean` (`rFU`) and a division that reduces at
  each step (`divModR`) the whole proposal takes 0.9 s. The checker does not depend on it.

### 3. The front end (`Mixed/KumTowerH.lean`)

a187's `KumTowerK` front end with `krHAuto` for the components, and three changes:

* `j = 0` goes through `krHAuto` first too (`krHAuto_correct` has no hypothesis on `j`): on
  `(x/(∛(eˣ + log x) − 2)²)′` the component without the root has the denominator
  `(eˣ + log x − 8)³` and `elM` over the tower did not end in 100 s; the shift decides it
  (the input: no answer → E 7.2 / 4.2 s in the default and strict modes; in `--ref`/`--nocert`
  the thread is cut at `RTB_MSH`, 3 s on the VM). `elM` (`frontRoot0K`) only when the shift has no answer, and not at all when the caller
  passes the bound `N = 0` (`rtb` does when a196's gate `a196KumOK` fails);
* `frontRootSumH` decides the components `j ≥ 1` first and answers "not elementary" as soon as
  one is refuted (every component compiling), without the component `j = 0`: on
  `log log x/(√(eˣ + 1) + 2)²` that component took 6 s in `elM`, the refutation 0.9 s;
* `Uni.kumGateH` (a gate for `rtb`): one root in a denominator over exactly one exponential, the
  radicand containing it and `x` outside it — the inputs of item 5 that the gates of
  a182/a187/a190 (two exponentials or logarithms) leave out.

### 4. In `rtb`: beside the chain, not in it

First attempts, measured on the VM:

* after `PE.a190Kum?` in the chain: useless for the E inputs, because a190's criteria do not
  end on them (w034: > 55 s) and a182/a187 take 14–16 s on the three-level ones;
* before `PE.a182Kum?`: w034 E in 1.3 s, but every input it does not answer pays its time:
  `1/(eˣ + x + log x)^{7/3}` N 2.1 s → 11.4 s, `g017` N 4.0 s → no answer in the default mode
  (the 3 s of `RTB_MSK` used up). Rejected.

So the route has no place in the chain. `Main.lean` starts it in its own thread
(`t220 = a220RaceText s true`, under `a220GateText`) and

* the step of a182/a187/a190 ends when these have ended, **as before**, or when `t220` has an
  answer (`withLimitRace msK 0`; on a deep tower `firstSome2 T190 t220 false`: a190's thread is
  awaited as before, `t220` is not);
* "not elementary" from `t220`: the answer;
* "elementary" from `t220`: the answer where `xlRefuseText` would refuse (default mode: with
  the antiderivative of `towerText` if it has one within `RTB_MSK`, a196's step); elsewhere it
  only ends the step, and `withTwo`/`withThree` take it as a decision beside the full answer
  (`tx`): the full answer is awaited for its antiderivative until `RTB_MSE` (4 s), as for the
  reference decision. A first version that printed the decision at once lost the
  antiderivative of a dozen vectors of the suite in `--total` (`(eˣ + 1)/√(eˣ + x)`: E with
  `2√(eˣ + x)` → E alone) and made `x² e^{x²}/(…(x e^{x²} + x)^{3/4}…)` 2.3 s slower in the default
  mode; with `tx`, on the 246 vectors of the suite under the gate: default 379 s → 349 s,
  `--total` 410 s → 378 s (main binary → a220, same machine and load), no answer loses its
  antiderivative, none is more than 1 s slower;
* before the refusal of `xlRefuseText` the thread, if still running, is awaited for at most
  `RTB_MSK` (3 s) more (`waitTask`);
* `--ref`/`--nocert` (`a202Bud`): beside the reference function with `RTB_MSH` = 3 s
  (`withLimitRace`; on a deep tower beside a190's thread too, `firstSome2 … true`, `RTB_MSD`);
* `--no-limit`: after the routes, when they have no answer.

Budgets, as asked: the route costs no wall time to an input that the others answer; an input
that was refused at once and is under the gate waits at most 3 s (`RTB_MSK`, `RTB_MSH`) for the
thread before the same refusal.

### 5. Results (VM, seconds; `-` no answer, `O` outside the class, `T` over 30 s)

| | input | before (main faf1f18): default / `--total` / `--ref` / `--nocert` | after (a220) | vector |
|---|---|---|---|---|
| E | `(-4*exp(x)/3 - 4/(3*x))/(x**2*(exp(x) + log(x))**(7/3)) - 2/(x**3*(exp(x) + log(x))**(4/3))` = (x**-2*(exp(x)+log(x))**(-4/3))′ | - 16.5 / - 16.5 / - 15.1 / - 15.1 | E 4.8 / E 1.8 / E 1.3 / E 1.3 | yes |
| E | `(-7*exp(x)/3 - 7/(3*x))/(exp(x) + log(x))**(10/3)` = ((exp(x)+log(x))**(-7/3))′ | - 11.5 / - 11.5 / - 4.7 / - 4.7 | E 4.1 / E 1.1 / E 0.7 / E 0.7 | yes |
| E | `x*(-exp(x)/3 - 1/(3*x*log(x)))/(exp(x) + log(log(x)))**(4/3) + (exp(x) + log(log(x)))**(-1/3)` = (x*(exp(x)+log(log(x)))**(-1/3))′ | - 16.3 / - 16.3 / - 15.3 / - 15.3 | E 5.5 / E 5.5 / E 1.5 / E 1.5 | yes |
| E | `(-4*exp(x)/3 - 4/(3*x*log(x)))/(exp(x) + log(log(x)))**(7/3)` = ((exp(x)+log(log(x)))**(-4/3))′ | - 16.5 / - 16.4 / - 15.4 / - 15.4 | E 6.0 / E 6.0 / E 2.0 / E 2.0 | no |
| E | `x*(2*exp(x)/3 + 2/(3*x*log(x)))/(exp(x) + log(log(x)))**(1/3) + (exp(x) + log(log(x)))**(2/3)` = (x*(exp(x)+log(log(x)))**(2/3))′ | E 7.1 / - 16.2 / - 15.2 / - 15.2 | E 2.2 / E 5.2 / E 1.2 / E 1.2 | yes |
| E | `(exp(x)/3 + 1/(3*x*log(x)))*log(x)/(exp(x) + log(log(x)))**(2/3) + (exp(x) + log(log(x)))**(1/3)/x` = (log(x)*(exp(x)+log(log(x)))**(1/3))′ | E 7.1 / - 16.2 / - 15.2 / - 15.2 | E 2.4 / E 5.3 / E 1.2 / E 1.3 | yes |
| E | `(-5*exp(2*x) - 5/(2*x))*log(x)/(exp(2*x) + log(x))**(7/2) + 1/(x*(exp(2*x) + log(x))**(5/2))` = (log(x)*(exp(2*x)+log(x))**(-5/2))′ | - 17.3 / - 17.4 / - 15.1 / - 15.1 | E 2.5 / E 2.0 / E 0.8 / E 1.0 | yes |
| E | `(-5*exp(3*x) - 5/(3*x))/(x*(exp(3*x) + log(x))**(8/3)) - 1/(x**2*(exp(3*x) + log(x))**(5/3))` = ((exp(3*x)+log(x))**(-5/3)/x)′ | - 16.7 / - 16.7 / - 15.1 / - 15.1 | E 2.5 / E 1.9 / E 1.4 / E 1.4 | yes |
| E | `x*(-3*exp(2*x) - 3/(2*x*log(x)))/(exp(2*x) + log(log(x)))**(5/2) + (exp(2*x) + log(log(x)))**(-3/2)` = (x*(exp(2*x)+log(log(x)))**(-3/2))′ | - 16.6 / - 16.5 / - 15.5 / - 15.5 | E 6.0 / E 6.2 / E 2.0 / E 1.9 | no |
| E | `(-3*exp(2*x) - 3/(2*x))*exp(-x)/(exp(2*x) + log(x))**(5/2) - exp(-x)/(exp(2*x) + log(x))**(3/2)` = (exp(-x)*(exp(2*x)+log(x))**(-3/2))′ | E 18.0 / E 18.0 / E 15.2 / E 15.2 | E 4.8 / E 4.9 / E 0.9 / E 0.9 | yes |
| E | `(-3*exp(2*x) - 3*exp(x)/2 - 3/(2*x))/(exp(2*x) + exp(x) + log(x))**(5/2)` = ((exp(2*x)+exp(x)+log(x))**(-3/2))′ | E 7.7 / E 7.7 / E 15.4 / E 15.4 | E 2.6 / E 2.1 / E 0.8 / E 0.9 | yes |
| E | `x*(-6*x*exp(2*x**2) - 3/(2*x))/(exp(2*x**2) + log(x))**(5/2) + (exp(2*x**2) + log(x))**(-3/2)` = (x*(exp(2*x**2)+log(x))**(-3/2))′ | E 6.9 / E 7.0 / E 3.6 / E 3.6 | E 4.6 / E 4.6 / E 0.5 / E 0.5 | yes |
| E | `(-4*exp(x)*exp(exp(x))/3 - 4/(3*x))*log(x)/(exp(exp(x)) + log(x))**(7/3) + 1/(x*(exp(exp(x)) + log(x))**(4/3))` = (log(x)*(exp(exp(x))+log(x))**(-4/3))′ | - 17.0 / - 17.0 / - 16.0 / - 15.9 | E 6.5 / E 6.5 / E 2.5 / E 2.4 | no |
| E | `-2*x*(exp(x)/3 + 1/(3*x))/(((exp(x) + log(x))**(1/3) - 2)**3*(exp(x) + log(x))**(2/3)) + ((exp(x) + log(x))**(1/3) - 2)**(-2)` = (x/((exp(x)+log(x))**(1/3)-2)**2)′ | - 3.2 / - 3.3 / - 3.2 / - 2.5 | E 7.2 / E 4.2 / - 3.2 / - 3.1 | no |
| E | `-3*(exp(x)/3 + 1/(3*x))*log(x)/(((exp(x) + log(x))**(1/3) + 1)**4*(exp(x) + log(x))**(2/3)) + 1/(x*((exp(x) + log(x))**(1/3) + 1)**3)` = (log(x)/((exp(x)+log(x))**(1/3)+1)**3)′ | - 11.4 / - 11.4 / - 5.1 / - 4.3 | - 11.4 / - 11.4 / - 5.5 / - 4.5 | no |
| E | `-2*exp(x)*log(x)/(3*((exp(x) + 1)**(1/3) - 2)**3*(exp(x) + 1)**(2/3)) + 1/(x*((exp(x) + 1)**(1/3) - 2)**2)` = (log(x)/((exp(x)+1)**(1/3)-2)**2)′ | - 23.0 / - 23.1 / - 22.3 / - 20.8 | E 6.3 / E 6.3 / E 2.3 / E 2.3 | no |
| E | `-2*x*(exp(x)/2 + 1/(2*x))/((sqrt(exp(x) + log(x)) + 1)**3*sqrt(exp(x) + log(x))) + (sqrt(exp(x) + log(x)) + 1)**(-2)` = (x/(sqrt(exp(x)+log(x))+1)**2)′ | - 17.7 / - 17.7 / - 15.1 / - 15.1 | E 5.8 / E 5.8 / E 1.9 / E 1.9 | no |
| E | `(1 - (exp(x)/3 + 1/3)/(x + exp(x))**(2/3))/(-x + (x + exp(x))**(1/3))**2` = (1/((x+exp(x))**(1/3)-x))′ | E 13.8 / E 16.1 / T 30.0 / T 30.0 | E 4.1 / E 4.1 / E 1.3 / E 1.3 | yes |
| E | `-(exp(x)/3 + 1/3)/((x + exp(x))**(2/3)*((x + exp(x))**(1/3) - 1)**2)` = (1/((x+exp(x))**(1/3)-1))′ | E 11.5 / E 11.6 / E 11.7 / E 11.4 | E 4.1 / E 4.1 / E 0.3 / E 0.3 | yes |
| E | `x*(2 - 2*(exp(x)/3 + 1/3)/(x + exp(x))**(2/3))/(-x + (x + exp(x))**(1/3))**3 + (-x + (x + exp(x))**(1/3))**(-2)` = (x/((x+exp(x))**(1/3)-x)**2)′ | - 16.1 / - 16.1 / T 30.0 / T 30.0 | E 12.8 / E 12.6 / E 12.5 / E 12.2 | no |
| E | `-2*(exp(x)/3 + 1/3)*log(x)/((x + exp(x))**(2/3)*((x + exp(x))**(1/3) - 1)**3) + 1/(x*((x + exp(x))**(1/3) - 1)**2)` = (log(x)/((x+exp(x))**(1/3)-1)**2)′ | E 10.3 / E 10.6 / E 7.6 / E 6.7 | E 7.1 / E 7.1 / E 4.3 / E 4.3 | no |
| E | `x*(-4*exp(x)/3 - 4/3)/(x + exp(x))**(7/3) + (x + exp(x))**(-4/3)` = (x*(x+exp(x))**(-4/3))′ | E 1.1 / E 2.7 / E 0.2 / E 0.2 | E 1.1 / E 2.7 / E 0.2 / E 0.2 | yes |
| E | `x*(-3*exp(2*x) - 3/2)/(x + exp(2*x))**(5/2) + (x + exp(2*x))**(-3/2)` = ((x+exp(2*x))**(-3/2)*x)′ | E 1.6 / E 1.9 / E 0.9 / E 0.8 | E 1.6 / E 1.9 / E 0.2 / E 0.2 | yes |
| N | `log(x)/((exp(x^2)+1)^(1/3)-2)^2`  | - 3.9 / O 3.7 / O 1.9 / O 1.9 | N 0.8 / N 0.7 / N 0.8 / N 0.7 | yes |
| N | `(x+log(x))/((exp(x)+1)^(1/4)+2)^2`  | - 6.7 / O 6.8 / O 3.4 / O 3.4 | N 1.3 / N 1.4 / N 1.3 / N 1.4 | yes |
| N | `log(x)/((exp(x^2)+1)^(1/3)+3)^3`  | - 6.4 / O 6.5 / O 3.1 / O 3.1 | N 1.6 / N 1.6 / N 1.6 / N 1.6 | yes |
| N | `log(x+1)/((exp(x)+1)^(1/4)-3)^2`  | - 7.2 / O 7.5 / O 3.7 / O 3.7 | N 1.5 / N 1.5 / N 1.4 / N 1.4 | yes |
| N | `(log(x)+log(x+1))/(sqrt(exp(x^2)+1)+2)^2`  | - 17.5 / - 17.5 / - 15.1 / - 15.1 | N 1.7 / N 1.7 / N 1.7 / N 1.7 | yes |
| N | `log(log(x))/(sqrt(exp(x)+1)+2)^2`  | N 14.4 / N 14.5 / N 9.1 / N 7.4 | N 1.5 / N 1.4 / N 1.4 / N 1.5 | yes |
| N | `log(x)/((exp(x^2)+1)^(1/3)-2)^3`  | - 6.6 / O 6.6 / O 3.2 / O 3.2 | N 1.5 / N 1.5 / N 1.6 / N 1.6 | yes |
| N | `log(x)/((exp(x)+x)^(1/3)-2)^2`  | - 4.2 / O 4.2 / O 2.2 / O 2.1 | N 0.9 / N 0.9 / N 0.9 / N 0.9 | yes |
| N | `x*log(x)/((exp(x)+1)^(1/3)-2)^2`  | N 4.8 / N 4.7 / N 2.8 / N 2.7 | N 0.7 / N 0.7 / N 0.7 / N 0.7 | yes |
| N | `1/((x+exp(x))^(1/3)-1)^2`  | - 4.8 / O 5.3 / O 4.0 / O 3.8 | N 0.2 / N 0.2 / N 0.2 / N 0.2 | yes |
| N | `1/(root(x+exp(x),3)-x)`  | N 0.9 / N 0.9 / N 0.8 / N 0.9 | N 0.8 / N 0.8 / N 0.8 / N 0.8 | yes |
| N | `log(x)/(root(x+exp(x),3)-x)^2`  | - 4.8 / O 4.7 / O 2.3 / O 2.3 | - 4.6 / O 4.5 / O 2.2 / O 2.2 | no |
| N | `x/((x+exp(x))^(1/3)-1)^2`  | - 5.3 / O 5.2 / O 4.1 / O 3.9 | N 0.3 / N 0.3 / N 0.3 / N 0.3 | yes |
| N | `1/(x+exp(x))^(7/3)`  | N 0.5 / N 0.5 / N 0.6 / N 0.6 | N 0.5 / N 0.5 / N 0.5 / N 0.6 | no |
| N | `log(x)/((x*exp(x)+1)^(1/3)-2)^2`  | - 4.7 / O 4.6 / O 2.3 / O 2.3 | N 0.9 / N 0.9 / N 0.9 / N 0.9 | yes |

### 6. Item 5 (survey208 item 7, a216's analysis)

| input | after a220 |
|---|---|
| w034 `(x⁻²(eˣ + log x)^{−4/3})′` | E in the four modes (pole of order 3 at the zero of `A`: three Hermite steps, `B₂ = 0`) |
| w190 `(1/(∛(x + eˣ) − x))′` | E in the four modes (4.1 / 4.1 / 1.3 / 1.3 s; before E 13.5 / 16.2 s and no answer in `--ref`/`--nocert`): the pole `t = x³ − x` of order 2 on each component, removed by one step at `τ`; `Uni.kumGateH` |
| w211 `(eˣ/(∛(x + eˣ) − 1))′` | E 1.1 / 2.7 / 0.2 / 0.2 s already before (not by this route); `(1/(∛(x + eˣ) − 1))′`: E 11.5 s → 4.1 / 4.1 / 0.3 / 0.3 s |
| w038 = w034 `+ √(log x)` | not done: two different radicals in a sum; `Uni.uDecideKumH` takes one root. Needs a term-wise split with a proof that the two parts cannot cancel (the two radicals generate linearly disjoint extensions), which is not in the library for towers |
| w042 `(1/3 + 1/(3x))/((x + log x)^{2/3}(∛(x + log x) − 2)) + eˣ/√x` | not done: the first term is a root over a **logarithm** on top (`θ³ = t + x`, `t = log x`); `krShift_hei` is proved for either kind of top level (`krShiftNum` uses the derivation of the level), but the decoupling `kl_componentsW`, the proposer's peeling and a213's residue criterion are for `t = exp g`; and it is again a sum with another radical (`√x`) |

### 7. Not done, and why

* **No antiderivative is printed** for the new E answers: the checker holds `y = N/E` with
  `(y θʲ)′` the component, but `rtb` prints the decision and its theorem; printing needs the
  codes shown as expressions (`showLC`) and the statement about the printed text.
* **N side, `β = ⁿ√A(τ)` not rational** (a213's proposer `krPoleTry` looks for a rational `β`):
  `log x/(∛(x + eˣ) − x)²` (`β = x`) stays without answer (4.6 s / outside the class 2.2 s).
  (`1/(∛(x + eˣ) − x)`, a simple pole, was and is N by the search of `uSearchAns`.)
* **Several moving poles**, or `τ` algebraic over `Fₘ` (a factor of degree ≥ 2 of `D` that is
  not a power of a linear one): the proposer handles `D = c tᵏ Aˡ (t − τ)ʳ` only;
  `log x/((∛(eˣ + 1) − 2)²(∛(eˣ + 1) − 3)²)`: no answer 16 s / outside the class 16 s /
  N 11.8 / N 10.8 s, before and after.
* **a187's checker on `l ≥ 3`** (`cl = 2`): `krCert` took 9 s on `1/(eˣ + log x)^{5/2}`
  (5.7 s in one zero test on unreduced nested fractions) where a190's criterion answers in
  0.4 s; a pole of order ≥ 3 at the zeros of `A` with a non-zero residual is left to a190/a213.
  The E answers are not concerned (`B₂ = 0` needs `krShift` only).
* **Speed of the shift on `deg A = 2`, `l = 4`**: `(x (e^{2x} + eˣ + log x)^{−7/3})′` E in
  7.8 s in `--ref`/`--nocert`, no answer in the default and strict modes (the thread is cut at
  `RTB_MSK`); also `(log x/(∛(eˣ + log x) + 1)³)′` (no answer, pole of order 4).
* **A pre-existing default-mode timeout**, not caused by a220 and not fixed:
  `(1/(∛(eˣ + log x) − 2))′` typed as sympy prints it: E 0.2 s in `--total`/`--ref`/`--nocert`,
  over 30 s in the default mode (main binary too).
* **w038, w042**: above.
