

## a176 (2026-12-19): survey161 cluster 3 — `g082` through two readings and the chain, `g003` through a product-denominator proposal; what `g017` still needs

*(Continues `notes/survey161.md`, after the a173 section; the items "g082", "g003, g017" of its lists of open inputs.)*

### 1. `g082` `√(2x + 4) e^{√x} e^{√(2x + 3)}`: not elementary, by the decider

The field `ℚ(x, √x, √(2x+3), √(2x+4))` is a `(ℤ/2)²` cover of the line branched over four points, of genus 1: no rational parametrization, and three radicals are outside every total integrator.

**What was tried first and abandoned.** The fibre-product curve as one curve for the front end (`frontDecideF` on the quartic model `[[1],[],[-14,0,-8],[],[1]]`, a primitive element of the three square roots): the certificate and completeness checks pass in milliseconds, but `frontDecideF` returned `none` for the bare `w` already at `N = 2` and did not finish in 40–100 s on the exponential integrands (`feas1.out` in the agent's scratch directory). Not pursued.

**What is adopted.** Two changes of variable that are already verified, composed, then the whole chain:

1. `w = √(2x + 4)` as the variable (`uDecideMobG`, a155): `x = (w² − 4)/2`, the other radicands become quadratics in `w`: `√(w² − 1)` (= `√(2x+3)`) and `√((w² − 4)/2)` (= `√x`);
2. the conic of `√(w² − 1)` read on the lines through its point **at infinity** (`uDecideConPG`/`conInf`, a164; the leading coefficient 1 is a square): `w = (s² + 1)/(2s)`, `√(w² − 1) = (s² − 1)/(2s)`: rational poles only. The third radical becomes a square root of a quartic in `s`, after the square denominator is moved out (`RSQ.sqRun`): `Y² = 2s⁴ − 28s² + 2`;
3. the reading is now one radical `yⁿ = p(s)` (genus 1) under a tower of two exponentials: the class of `runRadTower`/`integrateKum`, which is total there, and answers *not elementary*.

The two combinators apply a decider `D` to an expression they build but do not expose it. `Mixed/MobConRead.lean` defines the expressions (`mobRead`, `conReadInf`, `conReadPt`, `conReads`, `mobConReads`), proves `uDecideMobG D k a₀ e = (mobRead k a₀ e).bind D` (`uDecideMobG_eq`) and the transfer of a decision for each reading (`mobRead_ok`, `conReads_ok`, `mobCon_ok`, `mobConReads_ok`: for `UOK D`, `D e₂ = some ans` with `e₂ ∈ mobConReads k a₀ e` gives `ans = true ↔ HasElementaryIntegral (UE.val x ρ e)` in every field realizing the nodes of `e`). So the CLI can print the reading, run the whole chain on it (`a162Chain`) and keep its report. `a176MobConText` (`CLI/Parse.lean`, last in `refText` through `a176Late`, only when no decision was reached): two or three radicals, all square roots of linear polynomials, an exponential or logarithm node, no trigonometric argument, no arctangent; with three roots only the readings at infinity (the finite rational points of `conPts` give poles at irrational `s` and the same input took 83 s); with two roots a finite point when there is no point at infinity.

**Cost.** 13–15 s in the four modes, all of it in `integrateKum` on the genus-1 curve: `frontDecideF` on `kumC 2 [2, 0, −28, 0, 2]` takes 12–13 s already at `N = 0`. Under the default mode's 16 s limit this is borderline (one run, at machine load 22, gave "no answer within the time limit"; the runs at load 10 took 13.4–14.8 s). Not a benchmark vector for that reason: `tests/slow.txt`.

**Independent check** (`checks/g082_check.py`, sympy): with `u, v, w` the three roots, the integral is elementary iff `y′ + (u + v)′ y = w` has a solution in `K = ℂ(x, u, v, w)`; the orders at the four places over infinity put `y` in `L(2(P₁ + … + P₄))` (basis `1, x, u, v, w, uv, uw, vw`), and the linear system has no solution.

**Inputs with two roots** that the modes `--total`, `--ref`, `--nocert` called outside their class are now decided there through the same reading, in 0.1–0.3 s: `√(2x+4) e^{√(2x+3)}` (N), `e^{√(x+1)+√(x+2)}` (N), and their derivative companions (E). `e^{√x + √(2x+3)}` stays undecided in these modes: its conic `2w² + 3` has no rational point (neither at infinity, 2 is not a square, nor finite).

### 2. `g003`: a product of two repeated denominators

`g003` is the derivative of `F = √(3x + 4)/(D₁ (θ + 2))`, `D₁ = (1 − x) log x + 1`, `θ³ = eˣ + log(√x + 1) + 2`. Two things stopped the ansatz route (`a143Text`):

* **the proposer**: `AP.setup` gives each term one non-polynomial denominator `Dₖ^{m−1}`; `F` has the product `D₁ (θ + 2)`: both stages returned no proposal;
* **the check**, with `F` supplied by hand: `IND.rtQC` → `none`, `rtQG nzE` → `none`. Measured piece by piece: `nzE` proves `θ + 2 ≠ 0` but no product with `D₁`; `IND`'s independence test knows `x`, `log(c₀ + c₁x)`, `exp p(x)` but not `log(√x + 1)`. With `F` written `√(3x+4) · 1/D₁ · 1/(θ + 2)` the normal form of `F` still fails under `nzE`, also with an added test `P = c ∏ Aᵢ^{kᵢ}` over the denominators of the integrand (prototype `PNZ.prodT`, not kept), and succeeds under `nzN`; with `1/(D₁ (θ + 2))` in one piece it fails under `nzN` as well.

What works: the proposal with the inverses of products split, `1/(D₁ D₂) → 1/D₁ · 1/D₂` (`sInv`, value-preserving but nothing needs proving: the proposal is untrusted), checked by `rtQG` with the **norm certificate** `RTX.nzN`/`RTX.fListN` (a151: proved sound, "not wired into `apRun`" because failing tests cost 98 s there). `Mixed/AntiProdDen.lean`: `APD.setupP` (the single denominator `∏ Dₖ^{mₖ−1}` over two or three repeated non-polynomial denominators), `APD.stagesP` (the first stages of `AP.stages`), `APD.apRunP`, `apRunPD_ok : UOK apRunPD`, `apRunP_anti`.

**Cost and gate.** On `g003` the proposal takes 30 ms and the check 18–20 s: the normal forms of the integrand and of `F′` have 738/1040 and 567/810 terms (numerator/denominator) and the cross multiplication `propG` goes through `clean` (insertion into a list). A faster exact check needs a different polynomial representation in `UnifiedLogDeriv.lean`/`UnifiedAsinEx.lean` (low in the import graph; not touched). The route is therefore gated narrowly — a radical whose radicand contains an exponential or a logarithm, and at least two repeated non-polynomial denominators — and runs last, only when nothing was decided. No vector of `tests/integrals.txt`, `tests/slow.txt`, `tests/proposal-only.txt` passes the gate (scanned with a diagnostic binary), so the benchmark cannot be affected. `--ref`/`--nocert`: elementary with the antiderivative in 20–21 s; `--total`: its 16 s limit is reached (`--total --no-limit`: 21.5 s); the default mode does not decide it (no answer in 150 s with `--no-limit`). A smaller input of the same shape, the derivative of `1/((log x + 2)((eˣ + x)^{1/3} + 1))`, goes from "no answer"/"outside" to elementary with its antiderivative in 2.3–4.1 s in the four modes (new test vector).

Two more derivatives of this shape (`x/((x log x + 1)(√(eˣ + log x) + 3))`, three denominators with `√(x + log x)`) do not reach the route: an earlier route of the chain runs for more than 100 s on them, in the main binary as well.

### 3. `g017`: what is missing

`(−3x + log(√x + 2) + log(√x + 3) − 3)/((e^{√x} eˣ + 1)^{1/3} + 3)`. Measured on neighbours: `x/((e^{x²+x} + 1)^{1/3} + 3)` and `1/((e^{x²} + 1)^{1/3} + 3)` are decided not elementary in 0.2 s (`kyDecide`: a radical over an exponential level with an ordinary pole); with a logarithm in the coefficient, `x log(x + 2)/((e^{x²+x} + 1)^{1/3} + 3)`, the answer is "outside the class". The missing piece is the radical-over-exponential decider (`kyDecide`) with a **base field that is itself a tower** (here `ℂ(w, log(w + 2), log(w + 3))` after `w = √x`), i.e. the residue criterion over `K₀(t)(y)` with `K₀` transcendental of positive height; then the product `e^{√x} eˣ = e^{w² + w}` is one exponential after `w = √x`. Not started.

### 4. Pole factors algebraic over a transcendental level

`1/(e^{2x} − x − log x)`, `eˣ/(e^{2x} − x − log x)` (not elementary: the residues at `t₁ = ±√(x + t₀)` are not constants) and `(2e^{2x} − 1 − 1/x)/(e^{2x} − x − log x)` (elementary, `u′/u`) were already decided in the four modes in 0.1–0.2 s on the merged a170–a173 binary: the transcendental case needs nothing. They were in no test file; added as vectors. The case **below a radical** (the factor `t₁² − x − t₀` in a denominator of an integrand over `K(t₁)(y)`, by `kz` with the resultant criterion) is not done.
