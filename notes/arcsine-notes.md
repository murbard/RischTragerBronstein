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


# a86 (session 18): two arcsines over a compositum of genus 1

Clone `~/src/rtb-a86` on the Mac at main 3472cc1. New files `RischTragerBronstein/Mixed/AsinTPCore.lean`
(the theory, no expressions) and `RischTragerBronstein/Mixed/UnifiedAsinTP.lean` (the decider on unified
expressions); changed `CLI/Parse.lean` (one attempt `asnTPa` after `asn2`), `RischTragerBronstein.lean`
(two imports), `tests/integrals.txt` (13 vectors).

## The cluster

Six of the seven two-primitive inputs of the list are now decided in the four modes, all *not
elementary*: `acos x acos 2x`, `x acos x acos 2x`, `x² asin x asin 2x`, `asin x asin(x+1)/(x+1)`,
`asin x asin(x+1)/√(1−x²)`, `acos x acos(x+1)/√(1−x²)` (0.1–3.7 s). Not decided: `eˣ acos x acos(x+1)`
(an exponential over the tower: the Risch equation `b′ + b = t₁t₂` over `K(t₁, t₂)`, `K` of genus 1;
outside the gate, it fails as before), and `exp(asin(x/3))/√(4−x²)` (task 2, not done, see below).
The cluster: 48 → 54 of 75 decided in the four modes (21 left).

## What was built

At the level of the line `w` of the first conic (`asnDC`, then `RNG.rnRun`, `dzRun`), the integrand is a
polynomial in two arctangents with coefficients in `F = ℚ(w, y)`, `y² = P(w)`, `P` a squarefree quartic:
`θ_e = atan u`, `u ∈ ℚ(w)`, with `θ_e′ = η_e ∈ ℚ(w)` (even under `σ: y ↦ −y`), and `θ_o = atan(v y)`
with `θ_o′ = η_o ∈ ℚ(w) y` (odd).

* **The reduction** (`TP.reduce`, untrusted, exact rational arithmetic in `CPoly`): the leading term
  `a θ_b^i θ_t^j` (largest degree in `θ_t`, then in `θ_b`) is removed by `a = h′ + δ_b η_b (+ δ_t η_t when
  i = 0)`, `h ∈ F` found by an ansatz `h = N/D` (`D` the denominator of `a` with each multiplicity lowered
  by one; even and odd parts in `y` apart, the odd one through `h′ + h P′/(2P)`), the linear system
  solved by `EXS.solveLin`. When no such `h` exists with the allowed constants, the same with both
  constants reduces the leading coefficient to `δ η` (needed for `x acos x acos 2x`, whose coefficient
  `(3/16) η_o + (−w s/8)′` has a triple pole before that step).
* **The check** (`tpChkG`, `tpChkG_val`): `lhs − R ≡ q H′` in the normal forms of `UnifiedAsinEx` (`dnf`,
  `nfF`, `propG`, the radical relations of `e`), so `e = (q H)′ + R` in every field realizing the nodes.
  Used three times: for the integrand (`tpChk`), and for `θ_o′` itself
  (`lhs = q_n/(m_q M_q) · y⁻¹`, `H = θ_o`, `R = 0`: `θ_o′ = q⁻¹ · …`).
* **Remainder in `F`** (`tp1`, `tp1_ok`, `tpRem_ok`): `∫ e` elementary iff `∫ g`, `g` decided by `D₀`
  (`uDecideS` with the mode's search) in the field of its own nodes, the arctangents put back with
  `zsum_spec` (each is the arctangent of an element of the field before it). Both answers.
  `acos x acos 2x`, `x² asin x asin 2x` (and the new `asin x asin 2x`, `asin x asin(x/2)`, …): the
  remainder `(8x² − 5)/(2 y)`-type is decided not elementary by `uDecideS` on the quartic curve.
* **Leading coefficient refuted** (`AsinTPCore.lean`, `tp_not_elem`; `tp2At`, `tp2At_spec`):
  - `lead_cond`: with `θ_b` transcendental over `F` and `θ_t` over `F(θ_b)`, a Liouville form of
    `R = ∑ c_{ij} θ_b^i θ_t^j` forces its leading coefficient `a = d′ + k_b η_b + k_t η_t`, `k_t = 0`
    when `i₀ > 0` (`coeffs_step_primitive` at `θ_t`, then at `θ_b`; `liouville_step_primitive` for the
    degree `0` cases);
  - `split_rel`: `d = d₀ + d₁ y` (`quad_decomp_mem`, `y ∉ C(w)` by `no_sqrt`), the even part
    `a₀ = d₀′ + k_e η_e` and the odd part `a₁ P = d₁′ P + d₁ P′/2 + k_o q_o` (`quad_unique`);
  - `even_cert`: `a₀ = Q′ + A/L`, `η_e = N/L` (`L` squarefree, proper), `A ≠ k N`
    (`eq_zero_of_deriv_eq_proper_fraction`); the witness `A_i N_j ≠ A_j N_i` when `k_e` may be nonzero;
  - `odd_cert`, `no_simple_pole`, `simple_pole_data`: `d₁′ P + d₁ P′/2` has no simple pole at a prime
    `π ∤ P` (a pole of order `k` of `d₁` gives one of order `k + 1`: `isUnitAt_deriv_pole`), while
    `N/(m M₁) − κ q_n/q_d` has one along every prime factor of `m` (`m` squarefree, prime to `M₁`, `N`,
    `P`, and to `q_d` when `k_o` may be nonzero);
  - the transcendence of the two arctangents from the same two certificates (`η_e ∉ D(F) + C η_o`:
    even part; `η_o ∉ D(F) + C η_e`: odd part, the simple pole of `η_o` along the factor `m_q` of its
    denominator, `1 + w²` in the examples), `transcendental_primitive`,
    `transcendental_second_primitive`; the field `F = T.F 0` of `exists_kumBase` (as in `ResAlgPrim`).
  `asin x asin(x+1)/(x+1)`: leading coefficient `1/(x+1)·dx/dw` (even part, a simple pole not
  proportional to `η_e`); `asin x asin(x+1)/√(1−x²)`: after `θ_e²θ_o/2`, the coefficient `−η_o/2` of
  `θ_e²` (odd part); `x acos x acos 2x`: `(3/16) η_o` at `θ_e` (odd part, the pole `1 + w²`).
* `asnTP D₀ = asnDC (RNG.rnRun (dzRun (TP.tpD D₀)))`, `asnTPS_spec` (for every search); gate
  `asnTPGate` (two arctangents, the other nodes square roots of polynomials of degree ≤ 2 in two classes
  with `2 < branchN`).

## Independent check (sympy, `py/indep.py`)

The same reduction re-implemented at the `x` level over `ℚ(x, s₁, s₂)` with `sympy.integrate` for the
limited integrations: `e = H′ + g` checked; for the remainders in `F` the `s₁ s₂` component
`ω = g₃ s₁s₂ dx` has no finite poles, zero residues at the four points at infinity, and nonzero periods
(e.g. `asin x asin 2x`: `ω = (8x² − 5)/(2y) dx`, half-periods `−3.3412…`, `0.2735… i`), so it is not exact
and, being residue-free, not elementary; for `x acos x acos 2x`, `x asin x asin 2x`: the coefficient of
`θ₁` is `h′ + (3/16) η₂` (`h = ∓x s₂/8`), the forbidden constant nonzero; `asin x asin 2x/√(1−4x²)`:
`(1/2) η₂` at `(1, 1)`; the `(x+1)`, `x²+1` and `t₁′` inputs: a leading coefficient `1/(x+1)`,
`1/(x²+1)`, `−η₂/2` without limited integral (a logarithm, an arctangent, `asin(x+1)` itself).

## Not done

* **Task 2** (`exp(asin(x/3))/√(4−x²)`): `QuadSplit.quadConj` is the automorphism `y ↦ −y` of a
  quadratic extension commuting with the derivation, and `hasElementaryIntegral_quadConj_iff`
  transfers the question; what is missing is the rest of Method B: the exponential step
  (`∫ a T` elementary over `F(θ)(T)` iff `b′ + θ′ b = a` in `F(θ)`), the transcendence of `T = e^θ`
  over `F(θ)` (`nθ′` not a logarithmic derivative: residues `±n i` at `w = ±i`), the Risch equation
  in the primitive extension (`b ∈ F`), then the odd part `b₁′ + (P′/(2P) + θ′) b₁ = a₁` over `C(w)`
  refuted by a simple pole of `a₁` where the coefficient is regular (`no_simple_pole` adapts).
  Estimated 800+ lines; not started.
* **Task 3** (fail-fast gates): not started.
* `asin(x)² asin(2x)`, `x asin x asin 2x/√(1−x²)`: in the gate, undecided (3–4 s, no answer).

## Lessons

* `rcases ⟨-, …⟩` clears a component *and the hypotheses that depend on it*: name it `_e`.
* `split at h` on a `match` whose branches contain `let … := if ev then …` splits the `if` first;
  keep the tested data in a separate function (`tp2Core`) and write the checks right-nested
  (`a && (b && …)`) so that one flat `obtain ⟨…⟩` destructures them.
* `set y := ρ … with hy` does not rewrite hypotheses obtained later: `rw [← hy] at h`.



# a90 (session 19): the exponential of an arcsine over a compositum of genus 1; second-kind leading coefficients

Clone `~/src/rtb-a90` on the Mac at main 889cf5d. New files `RischTragerBronstein/Mixed/AsinExCore.lean`
(the theory, no expressions), `Mixed/UnifiedAsinXP.lean` (the decider for `exp(c·asin)`),
`Mixed/UnifiedAsinTPD.lean` (the second-kind leading coefficient for two arcsines); changed
`CLI/Parse.lean` (`asnTPa` now calls `asnTP3`; a new attempt `asnXPa` after it), `RischTragerBronstein.lean`
(three imports), `tests/integrals.txt` (14 vectors).

## The cluster

`exp(asin(x/3))/√(4 − x²)` is now decided (not elementary) in the four modes, 0.1–1.6 s. The cluster:
54 → 55 of 75 decided in the four modes (20 left: `exp(x) acos x acos(x+1)` (task 3, not done),
`acos(x²)²/(x+1)`, `exp(asin(x²))` and a41#157/#158 (one radical of genus 1, `√(1 − x⁴)`),
`acos(√x) acos(x)/x` (three square roots), the three-primitive inputs #1486, #829, #822, and the "rest"
list of a84 (#1507, #581, #544, #704/#705, #793/#794, #1107, …)). `und30_new.tsv` in the scratch dir has
the four-mode answers of a84's 30 undecided inputs on the final binary.

## Task 1: `exp(asin(x/3))/√(4 − x²)` (a86's plan, shortened)

The reading of the conic of the arcsine on a line `w` (`asnDC`; `uDecideConP` tries every square root
in turn, and the decider refuses a reading where `θ′` is odd, so the conic of the arcsine is the one
kept) gives `F = ℚ(w, y)`, `y² = P(w)` (genus 1), `θ = atan u` with `θ′ = r_e/s_e ∈ ℚ(w)` and
`τ = exp(c θ)`, `τ′ = η τ`, `η = c θ′ ∈ ℚ(w)`; the integrand is a Laurent polynomial in `τ` over `F`.

The tower is taken in the order `F ⊂ F(τ) ⊂ F(τ)(θ)` (not `F(θ)(τ)` as in a86's plan): the integrand
does not contain `θ`, so Liouville's theorem at `θ` over `F(τ)` (`liouville_step_primitive`) only moves
a constant multiple of `θ′ ∈ F` into the `τ⁰` term, and Liouville at `τ` over `F`
(`rde_step_exponential_laurent`) gives `b ∈ F` directly: no "solution in `F(θ)` lies in `F`" step.
What is proved (`EXC.ex_not_elem`):

* `τ` transcendental over `F` (`transcendental_exponential`): `b′ = m η b` in `F` splits into
  `b₀′ = m η b₀` and `b₁′ + b₁ p′/(2p) = m η b₁`; the norm `b₁² p` satisfies `z′ = 2 m η z`; both
  `b₀ = 0` and `z = 0` by `hyperexpW_homogeneous` (the monomial certificate of `η`; the residues
  `∓ i c` at `w = ±i` are not rational), `hom_zero`;
* `θ` transcendental over `F(τ)`: a derivative `θ′ = d′`, `d ∈ F(τ)`, gives one with `d ∈ F`
  (`liouville_step_exponential` with an empty sum), whose even part `θ′ = d₀′` is refuted by
  `even_cert` (`s_e` squarefree, `deg r_e < deg s_e`);
* the even and odd parts of `b′ + k η b = c_k` (`k = j − n ≠ 0`):
  `b₀′ + k η b₀ = c₀ₖ` and `b₁′ + (p′/(2p) + k η) b₁ = c₁ₖ` in `ℚ(w)`, refuted by the verified solver
  `rdeRationalW` returning `none` (`rdeRationalW_complete`, through `rde_none`, `even_none`,
  `odd_none`; the homogeneous equations by `hyperexpMonomialCheck` of `kη` (`scaleMu`) and of
  `H_n/H_d = p′/(2p) + kη`).

No automorphism `y ↦ −y` is needed: the decomposition `d = d₀ + d₁ y` (`decomp`, `quad_decomp_mem`)
and its uniqueness (`uniq`, `no_sqrt`) suffice. 600 lines with the decider.

The decider (`UnifiedAsinXP`): `xev` (untrusted) reads the integrand as a Laurent polynomial in `τ`
(`exp(g)` with `g` a rational multiple of `atan u`, `linC`, proved `linC_val`); the check
`e ≡ (∑ cⱼ τʲ)/τⁿ` is `tpChkG` (a86's normal forms handle the exponential atom and its inverse). Not
elementary (`xpNo`): one power whose even or odd Risch equation has no solution. Otherwise (`xpE`) all
the Risch equations are solved (`rdeRationalW`, untrusted there), `e = (q H)′ + g` is checked
(`tpChk_val`) and `g` (the `τ⁰` coefficient, in `F`) is decided by `uDecideS` (`tpRem_ok`): elementary
`√(4 − x²) e^{asin x} + asin(x/2)` and the not elementary `… + 1/(√(1−x²)√(4−x²))` (first kind).
Gate `asnXPGate`: one exponential, one arctangent, square roots of polynomials of degree ≤ 2 in two
classes with `2 < branchN`.

## Task 2: second-kind leading coefficients (`asin(x)² asin(2x)`, `x asin x asin 2x/√(1 − x²)`)

No Weierstrass model was needed. Where a86's reduction stops, Liouville forces the leading coefficient
`a = d′ + k_b θ_b′ + k_t θ_t′` with `d ∈ F` (`lead_cond`); the right side has the antiderivative
`d + k_b θ_b + k_t θ_t ∈ E(Const K)`, so `∫ a` would be elementary over `E`
(`hasElementaryIntegral_iff_liouvilleIn` backwards). Hence: **if `∫ a` is not elementary, neither is
`∫ e`** (`TPC.tp_not_elem_D`: `tp_not_elem` with the certificate replaced by
`¬HasElementaryIntegral a`). The decision of `∫ a` is the existing `uDecideS` on the quartic curve
(the same that decides a86's remainders), the nodes of `e` put back (`TP.rem_ans`, from `tpRem_ok`);
`tp3At_spec`, `asnTP3 = asnDC (RNG.rnRun (dzRun (tpD3 D₀)))`, `tpD3 = tpD ∘ orElse tp3`. The four
vectors `asin(x)² asin(2x)`, `x asin x asin 2x/√(1−x²)`, `acos(x)² acos(2x)`, `asin(x) asin(2x)²` are
decided in 0.4–4.7 s. The r4 note (`agy/r4/answer.md`) was read; its Weierstrass map and Hermite
identity are not used (the route above needs neither the curve model nor `l(O) = 1`).

## Task 3 (`exp(x) acos x acos(x+1)`): not done

Analysis: with the tower `F ⊂ F(T) ⊂ F(T)(θ₁) ⊂ F(T)(θ₁)(θ₂)` (`T = eˣ` first, as in task 1) the
transcendence steps are those of task 1 and a86 (`liouville_step_exponential` with an empty sum turns
`θ₁′ = d′`, `d ∈ F(T)`, into `d ∈ F`), and `lead_cond` is generic over the base field, so it applies
over `F(T)`: after `H = T θ₁ θ₂` the leading coefficient at `θ₂¹` is `−T θ₁′ ∈ F[T]`, and
`−T θ₁′ − k η = d′`, `d ∈ F(T)`, gives (`rde_step_exponential_poly`, `j = 1`) `b′ + b = −θ₁′` in `F`,
whose odd part `b₁′ + (p′/(2p) + 1) b₁ = …` is refuted by `odd_none` (`η = 1`: `hyperexpMonomialCheck`
passes by `deg G_d ≤ deg G_n`). Missing: a reduction with coefficients in `F[T, T⁻¹]` (each limited
integration a family of Risch equations per power of `T`), its check, and the core theorem (a variant
of `tp_not_elem` over `F(T)`); estimated 500 lines.

## Independent checks (sympy, `py/`)

* `indep_xp.py` (no code shared with Lean): the Risch equation `b′ + c θ′ b = g` over
  `ℚ(x, s₁, s₂)`, split in the four components, searched with denominators `(A₁A₂ den g)^m`, `m ≤ 3`,
  numerators of degree ≤ 12: no solution for the seven N vectors; the companion gives
  `b = √(4 − x²)` (derivative checked).
* `indep_tp.py` (a86's reduction): the four task-2 vectors stop at a leading coefficient
  `c₃ s₁s₂` with `c₁ = c₂ = c₀ = 0`, `ω = (8x² − 5) dx/y` (resp. `−2(x² − 1) dx/y`), no finite poles,
  residue `0` at infinity, nonzero periods (`−6.682…`, `0.547… i`; `2.935…`, `0.945… i`): a residue-free
  differential with a nonzero period has no elementary integral.

## Lessons

* A `classical` at the top of a long proof made `residuePolyW_smul … : … (smul kq Gn) …` fail to unify
  (`whnf` timeout): the `DecidableEq ℚ` instance of the statement and the classical one differ inside
  `rdeRationalW`. Keep `classical` out of proofs that mention the computable checks.
* A `(kernel) deterministic timeout` came from `⟨algebraMap F F⟮τ⟯ f, rfl⟩` and `rfl` closing
  `algebraMap F⟮τ⟯ K (algebraMap F F⟮τ⟯ c) = algebraMap F K c` inside an argument of
  `liouville_step_primitive` over `F⟮τ⟯` with `F = T.F 0`: `IsScalarTower.algebraMap_apply` instead.
  Bisect kernel timeouts by replacing the tail of the proof with `sorry` (each run 1–3 min).
* Lower `maxHeartbeats` (600000) while developing: with 3200000 a looping elaboration ran 25 minutes
  at 10 GB before the alarm; `kill` of the stray `lean` was refused by the permission classifier.



# a93 (session 20): two arcsines and an exponential; one arcsine over `y² = 1 − x⁴`; constant nodes generalized

Clone `~/src/rtb-a93` on the Mac at main b473d5e. New files `RischTragerBronstein/Mixed/AsinTXCore.lean`
(the theory: `TXC.tx_not_elem`, `TXC.p1_not_elem`), `Mixed/UnifiedAsinTX.lean` (the deciders `TX.txD`,
`asnTX`, `P1.p1D`), `Mixed/UnifiedCstGen.lean` (`cgen_core`, `cgN`, `axBC`); changed `CLI/Parse.lean` (three
route functions `asnTXText`, `asnP1Text`, `axBCText` before `refTextE`; `asnTXText` called at the top of
`refTextE`, the two others in the chain after `asnXPa`), `RischTragerBronstein.lean` (three imports),
`tests/integrals.txt` (26 vectors).

## The cluster

58 of 75 decided in the four modes (17 left): `exp(x) acos x acos(x+1)` (N, 0.1–0.3 s; it took 30 s to
reach "no answer" in `--ref` before), `acos(x²)²/(x+1)` (N, 0.2–2.2 s), a41#158 (E, 0.2–0.4 s, under the
usual `RealBranch` of the two syntactic forms of `√(1 − x⁴)`). Left: `exp(asin(x²))`, a41#157,
`acos(√x) acos(x)/x`, #1486, #829, #822, and a84's "rest" list (#1507, #581, #544, #704/#705, #793/#794,
#1107, …).

## Task 1: `eˣ acos x acos(x+1)` (a90's plan)

After `asnDC` (the line `w` of the first conic), `RNG.rnRun`, `dzRun`: nodes `√P(w)` (`P` a squarefree
cubic or quartic), `atan u_e` (`θ_e′ ∈ ℚ(w)`), `atan u_o` (`θ_o′ ∈ ℚ(w) y`) and `exp g`, `g ∈ ℚ(w)` (here
`g = −2w/(1 + w²)`, `η = g′ = (2w² − 2)/(w² + 1)²`).

* **The theorem** `TXC.tx_not_elem` (`Mixed/AsinTXCore.lean`): tower `F ⊂ F(τ) ⊂ F(τ)(θ_b) ⊂ F(τ)(θ_b)(θ_t)`.
  `τ` transcendental over `F` (the proof of `ex_not_elem`: `hom_zero` on the even part and on the norm of
  the odd part); a derivative in `F(τ)` of an element of `F` is one in `F` (`liouville_step_exponential`,
  empty sum: `hlift`), so `θ_b`, `θ_t` are transcendental over `F(τ)`, `F(τ)(θ_b)` by a86's `even_cert`
  / `odd_cert` (`hEnot1`, `hOnot1`); `lead_cond` (generic in the base) over `F₁ = F(τ)`; for the key
  `(0, 0)` (no arctangent left) Liouville at `θ_t` then at `θ_b` (`liouville_step_primitive` twice),
  which leaves a logarithmic sum in `F₁`; then `rde_step_exponential_laurent` over `F` with that sum:
  for `m₀ ≠ n` a solution `b ∈ F` of `b′ + (m₀ − n) η b = a₀ₘ₀ + a₁ₘ₀ y`, whose even or odd part
  `EXC.even_none` / `EXC.odd_none` refute. 650 lines; the first version compiled in 10 s on the Mac.
* **The decider** (`TX`, `Mixed/UnifiedAsinTX.lean`): `xev` reads `e` as a polynomial in `θ_b, θ_t` with
  coefficients Laurent polynomials in `τ` over `F` (`XPol`, keys `((i, j), k)`); `xreduce` removes the
  leading term `(∑ₖ aₖ τᵏ) θ_b^i θ_t^j`: `hₖ′ + k η hₖ = aₖ` for `k ≠ 0` by `rdeRationalW` on the even and odd
  parts (`solveK`), `a₀ = h₀′ + δ_b η_b (+ δ_t η_t)` by `TP.liF`; at `(0, 0)` only the powers `k ≠ 0`.
  Not stuck: `e = (q H)′ + g` (`tpChk`), `g ∈ F` decided by `uDecideS` (`tpRem_ok`). Stuck: `tx2Core`
  checks `e ≡ (q H)′ + R` with `R` grouped by keys (`gUE`, `groupR`, distinct keys, coefficients
  expressions in `y`, `τ` only: `gOK`), `θ_e′` (`primChk`), `θ_o′` (`tpChkG`, a86's `oData`), `g′ = G_n/G_d`
  (`gChk` on `ratOf g`), the monomial certificate of `η`, and one power `m₀` of the leading coefficient
  with `txKey` (`XP.xpKey`'s check). `tx2Core_spec` → `tx_not_elem`. Both orders of the arctangents.
* **The hook**: `asnTXGate` (two arctangents, one exponential, square roots of quadratics in two classes
  with `2 < branchN`). In the chain after `asnXPa` the target answered N but only after 30 s (the routes
  before spend it in `exDecide` on the readings: `sample` of the running `rtb` showed
  `refTextE → exDecide → EXS.cands → sysRows/LD.mred`), so the route is a function `asnTXText` called at
  the top of `refTextE`, right after `relPE`: 0.1 s in `--ref`, 0.3 s in the default mode.
* Vectors: 10 N products (`exp(±x, ±2x)` times two arcsines/arccosines, powers 1–2, `x eˣ …`,
  `/√(1 − x²)`), 4 E (exact derivatives, plus `1/√(1−x²)`, `eˣ√(1−x²) − x eˣ/√(1−x²)`, `x/√(1−x²)`), 3 N
  with a remainder (`1/(√(1−x²)√(1−4x²))`, `eˣ/√(1−x²)` — the stuck key `(0, 0)` — and `eˣ/√(−x²−2x)`).

## Task 2: one arcsine over `y² = 1 − x⁴`

* **`acos(x²)²/(x+1)`** (`P1`): read in `x` directly (one node `√(1 − x⁴)`, one `atan(y/x²)` with
  `θ′ = η₁ y` odd). `θ′` has no finite simple pole (`oData` gives `m_q = 1`): the obstruction is at the
  places over `∞`, so a86's simple-pole certificate does not prove `θ` transcendental. Instead
  (`TXC.p1_not_elem`): `θ′ = d′`, `d ∈ F`, gives the odd part `b′ + (p′/(2p)) b = η₁` in `ℚ(w)`, refuted by
  the verified solver (`EXC.rde_none`; its homogeneous hypothesis proved by hand: `(b² p)′ = 0`, and
  `(b p)² = c p` contradicts `no_sq_poly` for the squarefree `C c · p`); the monomial certificate cannot be
  used (the residues `1/2` of `p′/(2p)` are rational). Then `coeffs_step_primitive` at `θ` over `F`: the
  leading coefficient is `d′ + κ θ′`; its even part (`P′ + A/L`, `A ≠ 0`) or odd part (a simple pole,
  `odd_cert`) refutes it. `tpChkG` only gives `θ′ = q⁻¹ η₁ y` for some `q ∈ ℚ`: the theorem takes the scale
  `cq` (the equation for `d₁/cq`). Decider `P1.p1D` (`red1` with `TP.liF`, `p1Core`), hook `asnP1Text` in
  the chain after `asnXPa`, gate `asnP1Gate` (exactly one arctangent and one square root of a polynomial
  of degree ≥ 3). Vectors: `acos(x²)²/(x+1)`, `acos(x²)/(x+1)`, `asin(x²)/(x+1)`, `asin(x²)²/(x²+1)`,
  `asin(x²)³/(x−2)`, `acos(x²)²/(x+1) + 1/√(1−(x²)²)`, all N.
* **a41#158** (`UnifiedCstGen`): the existing `axB` (RealBranch for the two forms of `√(1 − x⁴)`, then
  `axS`) decides the same integrand with `exp(1)` in place of `exp(2/3 + √6/2)`; with `√6` the certificate
  search `AXS.cands` finds nothing, because `6` (like `3`) has no square root modulo its prime
  `ℓ = 2147483489` (`3` is its non-residue `zNR`) and `point` fails at every seed. `cgen_core`: a node `r`
  without `x` (an exponential, or a root of a nonzero rational) replaced by a fresh node `t = exp(k)`,
  `k ∈ ℚ`; `e′ = repl r t e` is realized by `ρ′ n = val ρ (repl t r n)` (`ρ′ t = ρ r`: constant by
  `cstX_deriv`, nonzero), generated over the field of constants of `E` (the nodes inside `r` are
  constants), with the same value; any `UOK` decider on `e′` decides `e` (`cgRun_ok`, `cgN_ok`). `axBC =
  brRun (cgN axS 3)`, `axBC_spec` under `RealBranch` of the original plan. Vectors: a41#158 and the same
  with `√2/3`, `exp(√3)`.
* **Not done**: `exp(asin(x²))` (`η = θ′` odd: the Risch equation over `F` is a coupled 2×2 system over
  `ℚ(x)`, outside `rdeRationalW`; alternatively `u = x²` turns it into a90's setting
  `exp(asin u)/(2√u)` over the compositum of `√u` and `√(1 − u²)`, but no verified substitution `u = x²`
  with arctangent nodes exists — `chebDecide` has one for Chebyshev binomials only); a41#157 (after the
  generalization `exp(√6/2)` and `exp(√6)` become independent constants, and the identity needs
  `exp(√6) = exp(√6/2)²`, true only in the function semantics).
* `asin(x²)²/(x+1) + 2x asin(x²)/(√(1−x⁴)(x+1))` is not decided: the input writes `√(1 − x⁴)` in a second
  syntactic form, three nodes, outside `asnP1Gate` (a `brRun` around `p1D` would take it).

## Task 3: not started.

## Independent checks (sympy, `py/`)

* `indep_tx.py` (no code shared with Lean): the reduction at the `x` level over `ℚ(x, s₁, s₂)` with
  `T = e^{ax}`, each Risch equation split into the four components `s₁^i s₂^j`, searched with rational
  ansatz: the 10 N products and N6 stop at `T¹ θ₁^p θ₂^q` with no solution in the component `s₁` (`h′ + a h
  = ∓θ₁′`), N4 at `T¹` of the key `(0, 0)`; E1, E5 reduce to `0`, E2 to `1/√(1−x²)`, E7 to `x/√(1−x²)`
  (elementary), N3 to `1/(√(1−x²)√(1−4x²))` (an elliptic integral of the first kind).
* `indep_p1cg.py`: the a41#158 family is `d/dx atan(x² + asin(x²) + c)` (to 1e-160 at three points); the
  P1 leading coefficients `1/(x+1)`, `1/(x²+1)`, `1/(x−2)` have nonzero residues (not derivatives in `ℚ(x)`).

## Lessons

* A route that answers in 0.1 s can still cost 30 s in its place in the chain: look at the time of the
  `none` of the earlier routes (`sample PID` on the Mac, the PID from `$!`) before choosing the place.
* `UE.noX` already exists (`UnifiedLogProd`, another meaning): name helpers after the file.
* `congr 1` on `(val g)′ * τ = Gn/Gd * τ` ran into a `whnf` timeout; prove the factor separately and `rw`.
* `exact hK1 _` failed to unify a coercion `↑(algebraMap F₁ F₁(b) z)` with `algebraMap F₁(b) K (…)` when
  the argument was a metavariable; with the argument explicit it is accepted.

## Benchmarks (final binary, clone, 2164 vectors, two modes at a time on a loaded Mac)

| mode | result | total | main (2138) | new 26 vectors |
|---|---|---|---|---|
| default (20 s) | ok 2164, wrong 0, timeout 0 | 1225.1 s, slowest 9.93 s (an old vector) | 1095 s | 30.2 s, max 4.4 s |
| `--total` (20 s) | ok 2164, wrong 0, timeout 0 | 1321.2 s, slowest 10.74 s (same) | 1189 s | 26.6 s |
| `--ref` (20 s) | ok 2164, wrong 0, timeout 0 | 683.8 s, slowest 8.50 s | 661 s | 15.3 s, max 2.3 s |
| `--nocert` (60 s) | ok 2164, wrong 0, timeout 0 | 618.0 s, slowest 8.59 s | 593 s | 12.1 s, max 2.2 s |

The old vectors cost about 9 % more in the default and `--total` modes, the same slowest vector
(`sqrt(exp(5*x)-exp(x)+2)/(exp(x)-1)`): the load average of the Mac was 8–9 (other agents); `--ref` and
`--nocert` are within 2 %.



# a98 (session 21): the substitution `u = x²`, dependent constant exponentials, two square roots merged

Clone `~/src/rtb-a98` on the Mac at main 4dab200. New files `RischTragerBronstein/Mixed/UnifiedEvenSub.lean`
(the reading `u = x²`), `Mixed/UnifiedAsinB.lean` (`asnEvB`, `asnP1B`, the function-semantics replacement of
dependent constant exponentials, the padding, `axBCF`), `Mixed/UnifiedAsinMG.lean` (two square roots merged,
`asnMG`); changed `CLI/Parse.lean` (two route functions: `a98Text` called in the chain after `axBCText`, and
`asnMGText` called at the top of `refTextE` after `asnTXText`), `RischTragerBronstein.lean` (three imports),
`tests/integrals.txt` (25 vectors).

## The cluster

61 of 75 decided in the four modes (14 left): `exp(asin(x²))` (N, 0.1–2.0 s), a41#157 (E, 3.5–4.3 s, in the
function semantics under `RealBranch`), `acos(√x) acos(x)/x` (N, 1.0–1.9 s). `und30_new.tsv`: a84's 30
undecided inputs on the final binary (16 decided in the four modes). Left: the three-primitive
inputs #1486, #829, #822/#823, and a84's "rest" list (#1107, #1233, #1316, #1507, #544, #581, #704/#705,
#793/#794). Also newly decided in the four modes: `asin(x²)²/(x+1) + 2x asin(x²)/(√(1−x⁴)(x+1))` (a93's "smaller gap").

## Task 1: `exp(asin(x²))` — option B, the substitution `u = x²`

Option A (the coupled 2×2 system `b₀′ + c k b₁ = g₀`, `b₁′ + (p′/(2p)) b₁ + c k b₀/p = g₁`, `k = ±2x`, over
`ℚ(x)`, a verified solver and its `rde_none`) was not started: the reading is cheaper and needs no new
theory, because the field does not change.

* **The reading** (`EVS.esig`): `x ↦ √u` (the node `RR = root(2, x)` in the new language), every maximal
  node-free subexpression whose rational function is `n(x²)/d(x²)` (`ratOf`, `halfP`) written `n(u)/d(u)`
  (`evRead`, never a constant), the nodes carried along. The checks (`evOK`): `RR` is not the image of a
  node, the reading is injective on the nodes.
* **The theorem** (`evRun_ok`, the shape of `uDecideConG_spec`): `w = x²`, `ρ′(RR) = x`, the images of the
  nodes given the values of the nodes (`eRho`), the derivation `c d/dx`, `c = 1/(2x)` (`c w′ = 1`); the
  integrand `evE e = (1/(2 RR)) · esig e` has the value `c · e` (`esig_val`); `Realizes` clause by clause
  (`esig_root/exp/log/atan/cst`: the preimage of a node is a node of the same kind); `Gen`: `x = ρ′(RR)`.
  Then `hasElementaryIntegral_rescale_iff`. 630 lines, compiled at the first attempt but for two typos.
* **The route** (`asnEv = evRun (asnXP-behind-its-gate)`, `asnEvS_spec`); `asnEvB` (`brRun` first, for the
  inputs that write `√(1 − x⁴)` twice: both forms have the same image in `u` and the injectivity check
  refuses them; `asnEvBS_spec`). Gate `asnEvGate`: an exponential, an arctangent, a square root of an even
  polynomial of degree ≥ 4.
* Vectors: 9 N (`exp(asin(x²))`, `exp(acos(x²))`, `exp(±asin(x²))`, `exp(2 asin(x²))`, `exp(asin(x²)/2)`,
  `/ (x²+1)`, `x² ·`, `+ x ·`, `/√(1−x⁴)`), 5 E (`x exp(asin(x²))`, `x exp(acos(x²))`, `x³ exp(asin(x²))`,
  `(x exp(asin(x²)))′`, `x exp(acos(x²))/√(1−x⁴)`).

## Task 2: a41#157 — dependent constant exponentials, and an expanded denominator

The diagnosis was half right: after `exp(4/3) ↦ exp(2/3)²`, `exp(√6) ↦ exp(√6/2)²` (by hand) the input was
still not decided, even with `3` in place of the constant: the denominator `(x² + θ + c)² + 1` is written
expanded, so `AXS.cands` has no subterm `B·B + c` to propose `B′/(B² + c)`, and the nonzero tests of
`axCheckF` (`kls` uses the same subterms) cannot invert the expanded denominator.

* **Dependent exponentials** (`XD`): in the function semantics (`RealizesF`; `ExpRel` gives
  `exp(c₂)¹ = exp(c₁)ᵏ` from `1 · c₂ = k · c₁`), `exp(c₂)` is replaced by `exp(c₁)ᵏ` (`depPowU`) with
  `c₂ = k c₁` checked on linear forms `α + β a` in one atom `a` (`linA`, `linA_val`, `linK_val`), through
  `repl_core` and `repl_F` (the relations carried to the new expression): `xdRun_okF`, `xdN_okF`
  (`UOKF`: correct in the function semantics). Integer ratios only (`k ≥ 2`); a rational ratio would need
  a fresh node of value `∏ θᵢ^{cᵢ}` (Bézout, as `normDep`).
* **The padding** (`PAD`): for a denominator `D` of `e` quadratic in an arctangent `θ` (`polyInT`, expression
  coefficients), `B = θ + q₁/(2q₂)`, `c = q₀/q₂ − (q₁/(2q₂))²` constant at random points modulo `ℓ`
  (`sqCands`, untrusted); the integrand `e + (T + −T)`, `T = B′/(B² + c)`, has the same value and nodes
  (`padRun1_ok`), and `axS` on it proposes and checks `T` itself.
* `axBCF = brRunF (xdN (cgN (padRun axS) 3) 4)` (`brRunF_spec` is `brRunD_spec` with a `UOKF` decider;
  `axBCF_spec`), gate `axBCFGate` (an arcsine and a planned pair). Vectors: a41#157, the `exp(√3)` /
  `exp(2√3)` variant, the factored a41#158 form with `exp(1/3) exp(√2)` / `exp(2/3) exp(2√2)`.

## Task 3: `acos(√x) acos(x)/x` — two square roots merged

`acos(√x) = atan(√(1 − √x²)/√x) = atan(√(x − x²)/x)`, and `atan(√(x − x²)/x) acos(x)/x` is decided by a84's
`asnD2` (two conics, the compositum of genus 0) in 2.6 s. The rewrite needs no hypothesis:

* `MG.mg_core`: `M = √m` (`m = a₁ · a₂[r₁² ↦ a₁]`, node-free) a new node of value `r₁ r₂`, `A′ = atan(M/q)` of
  value `ρ(A)`; `(r₁r₂)² = m` and `r₁r₂/q = b` checked by `zeroT` (the normal form of `AX.nfF` over the
  context `e`, numerator `0`; `zeroT_val`); `e₃ = repl A A′ e` realized, of the same value (`val_replA`).
* The field of `e₃` lacks `√x`: `subG_spec` (UnifiedSub) with the generator `θ = r₁`, `θ² = a₁` in the field
  of `e₃`, `r₂ = M/θ` (`mgRun_ok`).
* `asnMG = mgRun (asnD2 or asnDF behind their gates)`, `asnMG_spec`; `asnMGText` at the top of `refTextE`
  (the routes before it took 5 s to say "outside"). Gate `asnMGGate`: an arctangent with a nested square
  root.
* Vectors: `acos(√x) acos(x)/x`, `acos(√x) asin(x)/x`, `asin(√x) acos(x)/(x + 1)`, `1/((x + 1) acos(√x))`, all N.
  Also decided (not added: no independent check): `asin(√x) asin(x)`, `acos(√x) acos(x)`.
* Not done: the three-primitive inputs #1486, #829, #822 (quotient-form antiderivatives, the residue
  criterion over three primitives).

## Task 4: the two forms of `√(1 − x⁴)` before `P1.p1D`

`asnP1B` (`brRun (P1.p1D D₀)` with the plan of `brFind`, gated by `asnP1Gate` on the replaced expression),
`asnP1BS_spec`. Vectors: the target, its `acos` version, `asin(x²)/(x−2) + x asin(x²)/√(1−x⁴)` (N), and
`(asin(x²)²/(x+1))′` (E).

## Independent checks (sympy, `py/indep_ev.py`, `indep_ev.out`)

No code shared with Lean, no substitution: (1) the coupled Risch system at the `x` level with rational
ansatz (denominators `den(g) p^m`, `m ≤ 3`, numerators of degree ≤ 14): no solution for the 9 N vectors,
the solution found and checked by differentiation for the 5 E vectors; (2) P1 vectors: the top coefficient
`1/(x+1)` has residue `2` at the ramified place over `−1` where `θ′ dx` is regular, `1/(x−2)` residue `1`;
(3) the E vectors: `F′ − f` at three points (50 digits) for the stated antiderivatives (`atan(x² + asin(x²) + c)`
for the a41#157 family); (4) the merged vectors: `g θ₁ = B′ + c θ₂′` forces `g − 2β₂θ₁′` exact, and `dx/x`
has residue `2` at the ramified place over `0` (`1/(x+1)`: over `−1`) where `θ₁′ dx` is regular.

## Benchmarks (final binary, clone, 2226 vectors, two modes at a time, Mac load average 7–8)

| mode | result | total | main (2201) | new 25 vectors |
|---|---|---|---|---|
| default (20 s) | ok 2226, wrong 0, timeout 0 | 1091.9 s, slowest 9.46 s (an old vector) | 986 s | 35.5 s, max 5.1 s |
| `--total` (20 s) | ok 2226, wrong 0, timeout 0 | 1180.6 s, slowest 10.34 s (same) | 1078 s | 31.8 s, max 4.1 s |
| `--ref` (20 s) | ok 2226, wrong 0, timeout 0 | 664.3 s, slowest 9.00 s (same) | 598 s | 18.6 s, max 3.5 s |
| `--nocert` (60 s) | ok 2226, wrong 0, timeout 0 | 613.4 s, slowest 8.77 s (same) | 554 s | 11.8 s, max 3.6 s |

The old vectors cost 6–8 % more in every mode, spread evenly over unrelated vectors (median ratio 1.06 in
`--ref`, the largest increases on `exp`/`cos` towers that none of the new routes reach): the load of the
Mac, not a route.

## Lessons

* A reading that changes the variable but not the field (`u = x²`, the value of `x` a node) is the
  conic-reading proof with one more node; the hardest part was nothing.
* Before proving a relation in the function semantics, try the input with the relation substituted by
  hand: a41#157 had a second obstacle (the expanded denominator).
* A new node with a value in the field (`M = √x √(1 − x)`) needs no hypothesis; when the old nodes leave the
  expression, `subG_spec` takes the decision down to the smaller field.
* `rtb` children survive a killed `bench.py`: kill them by the clone's cwd (`lsof -a -p PID -d cwd`).




# a100 (session 22): quotient antiderivatives over several primitives; the arctangent of a sum of three primitives

Clone `~/src/rtb-a100` on the Mac at main 6a4b29b. New files `RischTragerBronstein/Mixed/UnifiedAsinQ.lean`
(the proposals `AXQ.candsQ`, the check `axCheckK`, the routes `axDQ`, `axQ1`, `axQ2`, `axQD`),
`Mixed/AsinS3Core.lean` (the theory: `S3C.top_residue`, `S3C.lim_cert`, `S3C.s3_not_elem`),
`Mixed/UnifiedAsinS3.lean` (the decider `S3.s3D`, the route `S3.asnS3`); changed `CLI/Parse.lean` (two route
functions `a100Text`, `a100TextD`; `a100Text` called at the top of `refTextE` after `relPE`, before
`asnTXText`; `a100TextD` in the chain after `a98Text`), `RischTragerBronstein.lean` (three imports),
`tests/integrals.txt` (18 vectors). Diff: `a100.diff`.

## Triage of the 14 inputs left by a98 (main 6a4b29b, 30 s per run; `rem14_base.tsv`)

All 14 were "unsupported"/"outside" in the four modes. Expected answers: E by an explicit antiderivative
checked with sympy (`py/indep_E.py`, F′ − f at three points to 1e−170), N by the argument given.

| input | what it is | expected | needs |
|---|---|---|---|
| #1107 | `(√(√(2x²+x−1) + asin(x/2)))′` | E | the nested radical as a column; `√(4−x²) = 2√(1−x²/4)` (RealBranch) |
| #704 | `(atan(exp(2x²+4x−2)) + e² e^{−3x} asin(x/3))′` | E | `exp(4x²+8x−4) = exp(2x²+4x−2)²` (normDep), a monomial column |
| #793 | `(log L + log asin(x/3) + (4/3) log x)′`, `L = log((−(x+1)²)^{1/4})` | E | logarithmic terms `c u′/u` of the atoms |
| #822 | `(x/atan(√(x−2)) + asin(x/3)³/(exp(2x+1) + asin(x/2)))′` | E | quotient columns `N/D`; two RealBranch plans; `1/(exp(2x+1)+asin(x/2))` nonzero (two eliminations) |
| #829 | `((exp(√x) + acos(x/2) + atan(x+2)³)/(x + log(atan √x)))′` | E | quotient columns; one plan |
| #1486 | `(B′ + 1/((x−1)²+1) − 1/((x−3)²+1))/(B²+1)`, `B = log x + asin(x/2) − atan(x−1)` | N | the residue at `B² + 1` over three primitives (`g/B′` not constant) |
| #823 | #822 with `−3/(2√(1−x²/4))`: `+ (−2 θ₂′) asin(x/3)³/B²`, `B = exp(2x+1) + asin(x/2)` | N | Hermite + residue in the exponential `exp(2x+1)` over three primitives and three radicals |
| #705 | #704 with `√(11−x²)`: `4(x+1) r U/(U²+1)`, `r = √(11−x²)/√(9−x²)` | N | the residue `r/(2i)` at `U = i` of the exponential `U` (not constant), over `C(x, √(9−x²), √(11−x²))(θ)(T)` |
| #794 | #793 with `log((−x²−2x−3)^{1/4})` in one term: `(4/(3x)) M/L` | N | the coefficient of `M` has a simple pole at `L = 0` (residue `8(x+1)/(3x)`); tower `θ, L, M` over a field with `x^{1/3}`, `√(9−x²)`, two fourth roots |
| #544 | `(q^{1/4})′ + 2e² T²/θ − e² T θ′/θ²`, `T = e^{2x}`, `θ = asin(x/2)` | N | the Risch equation `b′ + 4b = 2e²/θ` in `F(θ)` (no pole at `θ = 0` possible) |
| #581 | `log θ`, `θ = acos(x/4)`, with `(3x−1)^{3/4}`, `(2x−1)^{3/4}` | N | the residue at `θ = 0` of the coefficient after the leading one: `−(1/3)/(3x−1)^{3/4}` not constant; base field of large degree |
| #1233 | `(−(x+1) log(2x+2)/√(4−x²) + θ₂)/(x θ₃² + θ₂²)` | N? | Rothstein–Trager at `x θ₃² + θ₂²` (roots `θ₃ = ±iθ₂/√x`) over two conics |
| #1316 | `θ₃′/(2√(atan θ₃)(θ₅² + 1))`, `θ_k = asin(x/k)` | N? | a radical of a nested primitive beside a third primitive |
| #1507 | `(4x+3)θ/(2p₁√(log p₂)) + √(log p₁)/√(4−x²)`, `p₁ = 2x²+3x+1`, `p₂ = 2x²+4x+1` | N? | square roots of two different logarithms over a conic |

Cheapest groups: the five E (one proposal mechanism and its check), then #1486 (one residue). The other
eight need Risch over towers with an exponential or several radicals beside the primitives.

## Task 2, E side: quotient antiderivatives (`UnifiedAsinQ`)

* **Why AXS failed.** Its columns are `u t/u′` for the atoms `u`; the denominators `exp(2x+1) + asin(x/2)`,
  `x + log(atan √x)` are not atoms, and its large systems are underdetermined (a84), the solution found
  not the intended one (on #1107 after the real branch `AXS.cands` returned a combination of `x t/x′`
  columns that failed the check).
* **The proposals** `AXQ.candsQ` (untrusted): `N/D` for `D` in `sqDens` (the factors repeated in a product
  under an inverse) and `N` in `monos` (`1`, `x`, and for each term of `EXS.terms e` the product of its
  factors that are `x`, exponentials, logarithms, arctangents, or inverses of such); `monos` themselves;
  the nested radicals (`nestRoots`); `x`, `θ`, `θ²`, `x θ`; the recognised terms of `ldDecide`; the
  logarithmic terms `u′/u` of the atoms with nonzero derivative; the arctangent terms of `AXS`. At most
  120 columns; the system modulo `ℓ = 2147483489` at `n + 6` points (`AXS.points`, `evD`), `solveM`, `ratRec`.
* **The check** `axCheckK k` (`axCheckK_hei`): `axCheckF` with `nzT e f k` in place of `nzT e f 1` and the
  logarithmic terms `L = ∑ c D′/D` (`RTX.lgUE`, `lgUE_hei`): `e − (R + L + T) ≡ q F′`. `k = 2` is needed
  for `1/(exp(2x+1) + asin(x/2))` (`nfF` with one level fails on the integrand itself).
* **The routes**: `axDQ` (no hypothesis, `axQ0_spec`), `axQ1 = brRun axDQ` (`axQ1_spec`, one `RealBranch`),
  `axQ2 = brRun2 axDQ` (`axQ2_spec`, the two plans of `brFind2`), `axQD = brRunF (depRun axDQ)` (`axQD_spec`,
  function semantics; `depRun_axDQ_okF`). Gates (the tool's choice): `axQGate` (an arcsine and a squared
  denominator, a nested radical, or a logarithm of a non-rational function), `axQDGate` (an arcsine and
  at least three exponential nodes).
* **Placement**: `a100Text` (`axDQ`, `axQ1`, `axQ2`, then `asnS3`) at the top of `refTextE` after `relPE`:
  `(asin(x/3)²/(exp(x) + asin(x/2)))′` took 17 s in `--ref` before reaching the chain position
  (`asnTXText` and the routes of the chain; main's binary also needs 17 s to say "outside"), 0.5 s
  first. `a100TextD` (`axQD`, `normDep`) stays in the chain after `a98Text`.
* Results: #1107 `axQ1`, #704 `axQD`, #793 `axQ1`, #822 `axQ2`, #829 `axQ1`, elementary in the four modes
  (0.1–4.1 s; the default mode takes a certified "elementary" of the decision routes only from 4 s).

## Task 2, N side: the residue at `B² + c` over three primitives (`AsinS3Core`, `UnifiedAsinS3`)

* **`top_residue`** (generic base `F`, constants of `K` in `F`): `t₁, t₂, B ∈ K` primitives with derivatives
  `η₁, η₂, η_B ∈ F`, `η₁ ∉ D(F)`, `η₂ ∉ D(F) + C η₁`, `η_B ∉ D(F) + C η₁ + C η₂`; a Liouville form of
  `g/(B·B + c)` (`g ∈ F`, `c ∈ ℚ∖0`, `η_B ≠ 0`) with `uᵢ, v ∈ F(t₁)(t₂)(B)` gives `(g/η_B)′ = 0`. Proof: the
  tower by `transcendental_primitive`, `transcendental_second_primitive`, and for `B` two
  `liouville_step_primitive` with empty sums (a derivative in `F(t₁)(t₂)` of an element of `F` is
  `c₁η₁ + c₂η₂ + d′`); then `residueTest_step_primitive` over `F(t₁)(t₂)` with `sd = X² + c` (squarefree,
  `sq_add_C_squarefree`), `b = g`, `r = ρX`, `ρ = −g/(2cη_B)` (`sd ∣ r(C η_B · 2X) − g` with quotient
  `−g/c`); `residueTest r sd = 2ρ′X²` (`mapCoeffs (X² + c) = 0`), and `X² + c ∣ aX²` forces `a = 0`
  (`eq_zero_of_dvd_X_sq`). The generalisation of a86's `lead_cond`/`tp_not_elem` from two primitives to
  three is at the top of the tower only (the residue), not at the polynomial part.
* **`s3_not_elem`** (`F = Cc(w)`, `Cc` the constants of the Liouville field, as in `tp_not_elem`):
  `tᵢ′ = Nᵢ/L` (`ℚ[X]`, `L` squarefree, `deg Nᵢ < deg L`), `det3 N₁ N₂ N₃ i₁ i₂ i₃ ≠ 0`, `B = ∑ kᵢ tᵢ`
  (`k₃ ≠ 0`), `E = Kc(w, t₁, t₂, t₃)`, `g = g_n/g_d`, and `(g_n L)_{j₁}(g_d M)_{j₂} ≠ (g_n L)_{j₂}(g_d M)_{j₁}`
  (`M = ∑ kᵢ Nᵢ`): `∫ g/(B² + c)` is not elementary. `lim_cert`: `∑ aᵢ Nᵢ/L = d′` with `d ∈ Cc(w)` gives
  `∑ aᵢ Nᵢ = 0` (`eq_zero_of_deriv_eq_proper_fraction`, the setup of `even_cert`), and `indep3` (the
  adjugate of the minor, by `linear_combination`) all `aᵢ = 0`; the tower contains the image of `E` and the
  constants (`hcf`, as in `tp_not_elem`).
* **The decider** `S3.s3D`: exactly three nodes, `e = g · (B·B + c)⁻¹` (`splitG`, `g` without nodes), `B` a
  rational combination of nodes (`linB`, `coefOf`, `sum_three`), the nodes logarithms or arctangents of
  rational functions (`primData`, checked by `primChk`); the data (`lowest`, `lcmC`, `minor`, `wit`) computed
  and checked (`Cert.ok`: the cross-multiplications `Nᵢ Ed_i = En_i L`, `squarefreeCheck L`, the degrees,
  the minor, `k₃ ≠ 0`, `g_d ≠ 0`, the witness), three orders of the nodes tried. `s3D_spec`,
  `asnS3 = s3D or asnDC (RNG.rnRun (dzRun s3D))` (`asnS3_spec`): #1486 is read on the line of its conic
  (the two syntactic forms of `√(1 − x²/4)` by the both-signs reading of `asRead2`); both signs give *not
  elementary*. Gate `asnS3Gate`: a subterm `(B·B + c)⁻¹` with three primitives in `B`.
* Results: #1486 N in the four modes (0.6–0.7 s); new N vectors over `ℚ(x)` (`1/((log x + atan x +
  log(x+1))² + 1)`, …, 0.0–0.2 s) and over a conic (`x/((asin x + log x + atan 2x)² + 4)`). The E twin
  `(1/x + 1/(x²+1) − 1/((x−1)²+1))/((log x + atan x − atan(x−1))² + 1)` (`g = B′`) is refused by the witness
  (no answer from the route; outside in `--ref`: `atSum` would need the arcsine gate).

## Independent checks (sympy, `py/`)

* `indep_E.py`: the five cluster E inputs, `F′ − f` at three points (≤ 1e−172) for the antiderivatives of
  the triage table. `indep_E2.py`: the eight new E vectors (derivatives of `gen_e.py`'s `F`), `F′ − f = 0`.
* `indep_N.py`: the five N vectors: `e = g/(B² + c)` (40 digits); `(g/B′)′ ≠ 0` at three points (so the
  residue `g/(2i√c B′)` at `B = i√c` is not constant: Rothstein–Trager); the rational derivatives of the
  primitives have residue matrices of full rank (`1/x`, `1/(x²+1)`, `1/((x−1)²+1)`, `1/(x+1)`, `2/(4x²+1)`),
  the arcsine's derivative is not rational (the primitives are algebraically independent).

## Benchmarks (final binary, clone, 2278 vectors, two modes at a time)

| mode | result | total | main (2260) | common 2207 vectors vs a97's run of main | new 18 vectors |
|---|---|---|---|---|---|
| default (20 s) | ok 2278, wrong 0, timeout 0 | 1084.1 s, slowest 8.92 s (an old vector) | 1030 s | 986.8 s vs 1018.8 s, no status change | 33.2 s, max 4.05 s |
| `--total` (20 s) | ok 2278, wrong 0, timeout 0 | 1181.2 s, slowest 9.17 s (same) | 1113 s | 1077.3 s vs 1077.0 s | 37.2 s, max 4.37 s |
| `--ref` (20 s) | ok 2278, wrong 0, timeout 0 | 638.6 s, slowest 8.71 s (same) | 625 s | 583.5 s vs 600.0 s, none slower by 0.5 s | 10.0 s, max 3.29 s |
| `--nocert` (60 s) | ok 2278, wrong 0, timeout 0 | 593.6 s, slowest 8.70 s (same) | 572 s | 544.8 s vs 616.2 s, none slower by 0.5 s | 9.6 s, max 3.34 s |

The totals above main's are the 18 new vectors and the Mac's load (another agent's benchmark ran beside
`--ref`/`--nocert`, load 6–7); vector by vector against a97's outputs (`cmp.py`) no status changes, at most
one vector slower by 0.5 s (default, +0.64 s, `sqrt(exp(4x)+exp(x)+2)/(exp(2x)−4)`, untouched by the gates);
a few arcsine inputs are faster (`exp(x) acos(√x)` 0.69 → 0.06 s, `3/(2√(4−x²)√(asin(x/2)))` 0.53 → 0.04 s in
`--ref`; not investigated). The four outputs: `b_default.out`, `b_total.out`, `b_ref.out`, `b_nocert.out`.

## What remains (8 of 75; the cluster at 67 of 75 in the four modes)

#823, #705, #544 (an exponential over a tower with primitives and radicals: a Hermite step and the
residue criterion in the exponential, `StepResidueTestExp` exists in the library), #581, #794 (the residue
at `θ = 0` resp. `L = 0` of a coefficient after Liouville at a logarithm, over base fields with several
radicals), #1233 (Rothstein–Trager at `xθ₃² + θ₂²` over two conics), #1316, #1507 (radicals of primitives).
All expected N.

## Lessons

* A `let ns := …` at the top of a decider becomes a `have` in the hypothesis after `unfold`, and blocks
  `split_ifs`: `dsimp only at h` first. Write `if c then none else (…).bind …` rather than `do`-notation
  with an early `if … then none` (the latter unfolds to `none.bind` / `pure ().bind`).
* `let ι2 : F → K₂ := fun f ↦ algebraMap … (algebraMap … f)` loses `map_zero`, `map_mul`: make it a
  `RingHom` (`(algebraMap _ _).comp (algebraMap _ _)`); the coercions to `K` stay `rfl`.
* A route that answers in 0.3 s can sit behind a route that takes 16 s to fail (`asnTXText` on two arcsines
  and an exponential): time main's binary on the input before choosing the place.
* `AXS`-style proposals: a small system with the intended columns is better than a large one with all
  integrations by parts (underdetermined; the free variables set to `0` give a solution that the check
  rejects).



# a102 (session 24): a part split off and decided in a smaller field (#705, #544, #794)

Clone `~/src/rtb-a102` on the Mac at main 2dd782e. New files `RischTragerBronstein/Mixed/UnifiedSplitN.lean`
(the trusted core: `SPX.sub`, `SPX.frOK`, `SPX.Plan.ok`, `SPX.spxRun`, `SPX.simpRun`, and their correctness)
and `Mixed/UnifiedSplitNP.lean` (the untrusted plans `SPX.plans`, the deciders `spxD₁`, `spxD₂`, `monoD`, the
routes `spxN`, `spxF`, `spxB`, the gate `spxGate`); changed `CLI/Parse.lean` (one import, the route function
`a102Text`, and `a102Text` appended at the very end of the chain of `refTextE`), `RischTragerBronstein.lean`
(two imports), `tests/integrals.txt` (17 vectors). Diff: `a102.diff`.

## The idea

The three inputs are a sum `e = e₁ + e₂` with `e₂` elementary and `e₁` decidable by an existing decider
once it is written in a smaller field than the field of `e`:

* #705: `e₁ = 4(x + 1) √(11 − x²) U/(√(9 − x²)(U² + 1))`, `U = exp(2x² + 4x − 2)`, `e₂ = (e² e^{−3x}
  asin(x/3))′`. On the real branch `√(9 − x²) = 3s`, `s = √(1 − x²/9)`; with the fresh root
  `M = √(81 (1 − x²/9)(11 − x²))` of value `9 s √(11 − x²)`, `√(11 − x²)/(3s) = M/(27 (1 − x²/9))`, and
  `uDecideS` decides `e₁` on the curve of `M` (the residue `r/(2i)` at `U = i` is not constant). The two radicals of `e₁` are the obstacle
  ("several different radicals"), not the exponential.
* #544: `e₁ = 2 exp(4x + 2)/θ − exp(2x + 2)/(√(4 − x²) θ²)`, `θ = asin(x/2)`, `e₂ = ((−x² − 2x + 2)^{1/4})′`.
  The two exponentials are `κ T²`, `κ T` with `T = exp(2x)` (a fresh exponential of value
  `exp(4x + 2)/exp(2x + 2)`) and `κ = exp(2x + 2)²/exp(4x + 2)` a constant (an expression in the nodes, zero
  derivative): `e₁ = κ (2T²/θ − T/(2√(1 − x²/4) θ²))`, decided by a84's `asnDF` (the conic on a line, a primitive
  and the exponential of a polynomial, `Tower.decide3`).
* #794: `e₁ = (4/(3x)) M/L`, `L = log((−x² − 2x − 1)^{1/4})`, `M = log((−x² − 2x − 3)^{1/4})`, `e₂ = (log L +
  log asin(x/3))′`. With the fresh logarithms `L₀ = log(−x² − 2x − 1)` of value `4L` and `M₀` of value `4M`,
  `e₁ = (4/(3x)) M₀/L₀`, decided by `uDecideS` (the residue at `L₀ = 0` is `2(x + 1)M₀/(3x)`).

## The route (`SPX`)

* **A plan** (`Plan`): `g`, fresh nodes with values `σ = [(nᵢ, vᵢ)]` (`vᵢ` expressions in the nodes of `e`),
  a constant `κ`. `g[σ]` (`sub`) replaces the fresh nodes of `g` by their values (whole nodes only), and
  `val ρ (g[σ]) = val ρ' g` for `ρ' = ρ` updated by the values (`val_sub`, no hypothesis).
* **The checks** (`Plan.ok`): `frOK` for each fresh node (not a node of `e`; `root k a`: `vᵏ = a`; `exp a`:
  `v′ = a′ v` by `dUE` and the zero test, `v ≠ 0` by `nzU`; `log a`: `v′ a = a′`, `a ≠ 0` by `ratOf`/`P_ne_zero`,
  `a` not a rational constant (the fifth clause of `Realizes`); the arguments without nodes); the other nodes
  of `g` are nodes of `e`; `κ′ = 0` (`kOK`: a rational, or the zero test of `dUE κ`), `κ ≠ 0` (`nzU`: a
  product of nonzero rationals and exponential nodes); the nodes of `g[σ]` and `κ` among those of `e`;
  `zOK g (e.nodes.reverse)` (the nodes of `e` put back one at a time over the field of `g`).
* **`rlz_sub`**: `ρ'` realizes `g + zsum(e.nodes.reverse)` (a node of `e` keeps its value and its argument's
  value; a fresh node is realized by `frOK`). The field it generates is the field of `e` (`gen_mono`).
* **`spxRun D₁ D₂ p`**: `D₁ g = some b`, `D₂ (e − κ g[σ]) = some true` (*elementary*). **`spxRun_ok`**: for
  correct `D₁`, `D₂` (the shape `UOK`), `spxRun D₁ D₂ p` is correct for every plan `p`:
  `∫ e ↔ ∫ κ g[σ]` (`hasElementaryIntegral_add_iff_left`), `↔ ∫ g[σ]` (`const_mul` both ways),
  `= ∫ val ρ' g`, decided by `D₁` in the field of `e` (`zsum_spec`).
* **`simpRun S D`** (`simpRun_ok`): `D` on `S e`, an expression of the same value (zero test) with nodes among
  those of `e`, the nodes put back (`zsum_spec`). Used for `D₂` with `S = simpE` (the terms merged, the powers of
  the roots reduced): `e − κ g[σ]` has many terms that cancel only after `√a⁻¹ = √a/a`.
* **`monoD`** (`monoD_ok`): an exact derivative of the product `F` of the transcendental factors of one term,
  checked by a100's `axCheckK` without logarithmic or arctangent terms (`e₂` of #705 is `(exp(2 − 2x)
  exp(x)⁻¹ θ)′`, which `axDQ` does not find on the simplified form).
* **`spxD₁ = uDecideS ∨ asnDF`**, **`spxD₂ = simpRun simpE (monoD ∨ uDecideS ∨ axDQ)`**,
  **`spxN = spx plans spxD₁ spxD₂`** (`spxN_ok`), **`spxF = depRun spxN ∨ spxN`** (`spxF_okF`, the function
  semantics), **`spxB`**: `brRunF spxF` on the plan of `brFind` (or `spxF` without one). **`spxB_spec`**: in
  every differential field realizing the nodes in the function semantics (`RealizesF`) and satisfying
  `RealBranch` for the plan of `brFind`.

## The plans (untrusted, `SPX.plans`)

* `factors`: a product flattened into a coefficient and factors `fᵏ` (`k ∈ ℤ`), equal factors merged
  (syntactic equality); `expand`: one sum factor of positive power distributed at a time, so that
  `(U² + 1)/(U² + 1)` cancels before anything is expanded (#705's numerator is `… + 3√(9 − x²)(U² + 1)(…)`).
* The selections of `e₁`: the terms with a sum containing an exponential in their denominator (`denExpT`),
  then the terms containing the nodes of a set: the exponentials inside a denominator sum, all the
  exponentials of polynomials, each logarithm, each exponential. A selection of all the terms only when the
  plan has fresh nodes.
* The rewritings: `redRoots` (`rᵏ = r^(k mod n) a^(k div n)`); `logResc` (`log(ᵏ√a) ↦ log(a)/k`, fresh
  `log a` of value `k log(ᵏ√a)`); `mergeSq` (two square roots of polynomials occurring together in every
  term: `√a₁ √a₂ = M/d`, `M = √(d² a₁ a₂)` fresh, value `d √a₁ √a₂`, `d` clearing the denominators: `uClass`
  wants an integer radicand); `expNorm` (exponentials `exp(mᵢ t + c)` of one polynomial with one constant:
  `T = exp t` of value `∏ exp(…)^kᵢ` with `∑ kᵢ mᵢ = 1`, `∑ kᵢ = 0`, `κ = exp(c)` as `E₁ · value⁻ᵐ¹`, the same
  power of `κ` in every term).
* The gate `spxGate`: an arcsine (an arctangent of an expression with a square root) and two exponential or two
  logarithmic nodes. Last in the chain of `refTextE`: only inputs that every other route leaves "outside"
  reach it (the remaining inputs of the cluster fail it in 0.1–0.4 s in `--ref`).

## Results (four modes, 60 s limit; final binary)

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| #544 | N 2.2 s | N 0.9 s | N 0.8 s | N 0.8 s |
| #705 | N 1.0 s | N 1.0 s | N 0.8 s | N 0.8 s |
| #794 | N 1.3 s | N 1.4 s | N 1.1 s | N 1.1 s |

All three under `RealBranch` for the radical of the arcsine (`√(4 − x²) = 2√(1 − x²/4)`, `√(9 − x²) =
3√(1 − x²/9)`, the two forms of `√(1 − x²/9)`) and in the function semantics (`exp(4x² + 8x − 4) =
exp(2x² + 4x − 2)²`, `exp(−x) = exp(x)⁻¹`).

## Vectors (17; `py/indep.py`, `py/indep.out`)

Three families, with both answers (the E twins decided by `spxB` itself or by a100's `axQD`/`axB`):
the residue at a constant point of an exponential over two merged square roots (#705, `2x √(x² + 1) e^{x²}/
(√(x² + 4)(e^{2x²} + 1)) ± (e^{∓x} asin/acos(x/2))′`, `√(x + 3) eˣ/(√(x + 1)(e^{2x} + 1)) + (eˣ asin(x/3))′`;
E: the same with the ratio of radicals `1`); a polynomial in an exponential with coefficients `c/θ` (#544
and its expanded form, `e^{2x+3}/asin x + (e^{x+3}/asin x)′`, `(e^{4x+1} + e^{2x+1})/asin(x/2)`; E: `(q^{1/4} +
e^{2x+2}/asin(x/2))′`, `(e^{x+3}/asin x)′`); logarithms of roots (#794, its variants with `x² + 1` and with
`log((x + 2)^{1/3})/(x log √(x + 3))` added to #793, `log((x² + 3)^{1/4})/(x log √(x + 1)) + (log asin x)′`;
E: `log((x + 1)^{1/4})/(x + 1) + (log asin x)′`).

Independent checks (sympy, no code shared with Lean): N vectors `e − F′ − e₁ = 0` at three points (≤ 1e−169)
with the residue of `e₁` non-constant at three points (`(h/a′)′ ≠ 0` for `h U/(U² + 1)`; `C/L′` with a nonzero
derivative for `C M/L`) or a nonzero coefficient `c_j/θ` of `Tʲ`, `j ≠ 0` (the Risch equation `y′ + j b′ y =
c_j/θ` has no solution in `F(θ)`: a pole of order `m ≥ 1` at `θ = 0` gives one of order `m + 1`); E vectors
`F′ − e = 0` at three points.

## What remains (5 of 75; the cluster at 70 of 75 in the four modes)

* **#823** (`#822 − 2θ₂′θ₃³/B²`, `B = U + θ₂`, `U = exp(2x + 1)`): `e₁ = c₂/B² + c₁/B` with `c₂ = (2θ₂ −
  3/(2s₂))θ₃³`, `c₁ = −2θ₃³ + θ₃²/s₃` (`s_k = √(1 − x²/k²)`, `θ_k = asin(x/k)`, the other terms the exact
  derivative of `x/atan(√(x − 2))`). Hermite at `B` (normal: `B′ − 2B = θ₂′ − 2θ₂ ≠ 0`): `a = −c₂/(θ₂′ − 2θ₂) =
  θ₃³ + c θ₃³`, `c = 1/(s₂(θ₂′ − 2θ₂))`; the simple part `b/B`, `b = −c′θ₃³ − 3cθ₃′θ₃² + 2cθ₃³`, residue
  `ρ = b/(θ₂′ − 2θ₂)`, of degree `3` in `θ₃` with the nonzero coefficient `−3cθ₃′/(θ₂′ − 2θ₂)` of `θ₃²`: not a
  constant (#822 has `c = 0`). Equivalently, in a93's order `F(τ)(θ₃)(θ₂)` (`F = C(w, y)` after the first
  conic on a line): the residue at the non-constant point `θ₂ = −τ` of the primitive `θ₂` over
  `F(τ)(θ₃)` (`residueTest_step_primitive` with `sd = X + τ` after the Hermite term `(a/(θ₂ + τ))′`). What is
  missing is the tower facts of `AsinTXCore.tx_not_elem` (τ transcendental over `F`, `θ_b`, `θ_t` over
  `F(τ)`) as a reusable lemma (they are inside its proof), the new theorem (~400 lines), and a decider that
  reads `B = τ + θ` and the numerators (the reading of `asnTX`). The split itself would come from `SPX` with
  `D₁` the new decider.
* **#581**: after the integration by parts against `log θ` (`θ = acos(x/4)`, `G = (2/3)(3x − 1)^{1/4}`),
  `e₁ = (1/3)/((3x − 1)^{3/4} √(16 − x²) θ) − (2x − 1)^{3/4}/(√(16 − x²)(3x − 1)^{3/4})`: the residue at
  `θ = 0` is `−(1/3)(3x − 1)^{−3/4}`. The decision needs `θ` transcendental over `Cc(x, √(16 − x²), (3x −
  1)^{1/4}, (2x − 1)^{1/4})`; `Elementary/TraceDeriv.trace_deriv` reduces it to the conic (if `−1/r = d′` then
  `−1/r = (Tr d/N)′` with `Tr d/N ∈ Cc(x, r)`), where the conic on a line gives it. Then the residue
  criterion for a primitive over an arbitrary base (`residue_of_lift_prim`). Not done.
* **#1233** (Rothstein–Trager at `xθ₃² + θ₂²` over two conics), **#1316** (`√(atan θ₃)` beside `θ₅`),
  **#1507** (`√(log p₁)`, `√(log p₂)`): radicals of primitives and quadratic poles in two primitives; no
  `SPX` split helps (the obstruction involves every term).

## Benchmarks (final binary, clone, 2311 vectors, two modes at a time)

| mode | result | total | main (2294) | common 2267 vectors vs a99's run of main | new 17 vectors |
|---|---|---|---|---|---|
| default (20 s) | ok 2311, wrong 0, timeout 0 | 1095.9 s, slowest 6.89 s (`root(2x^6+1, 6)`) | 1054 s | 1038.2 s vs 1043.9 s, no status change | 18.5 s, max 4.03 s |
| `--total` (20 s) | ok 2311, wrong 0, timeout 0 | 1196.0 s, slowest 6.78 s (same) | 1140 s | 1125.7 s vs 1129.6 s, no status change | 24.1 s, max 4.04 s |
| `--ref` (20 s) | ok 2311, wrong 0, timeout 0 | 651.9 s, slowest 7.65 s (same) | 626 s | 632.4 s vs 608.7 s, no status change | 9.0 s, max 2.31 s |
| `--nocert` (60 s) | ok 2311, wrong 0, timeout 0 | 604.5 s, slowest 7.15 s (same) | 577 s | 586.5 s vs 558.6 s, no status change | 8.3 s, max 2.38 s |

The route is last in the chain and gated, so it runs only on inputs that every other route leaves outside;
the 4–5 % in `--ref`/`--nocert` is spread over unrelated vectors (the two largest increases, +1.0 s, are
`root(2x^6+1, 6)` and `cbrt(x^3+x+1)`, algebraic, which never reach the gate): the load of the Mac (a101's
work beside the benchmark). The four outputs: `b_default.out`, `b_total.out`, `b_ref.out`, `b_nocert.out`.

## Lessons

* Before new theory, split the integrand: three of the eight "hard" inputs were an elementary part plus a
  part that an existing decider handles in a smaller field. The obstacle was the field (two radicals, two
  exponentials with a constant ratio, logarithms of roots), not the Risch step.
* A fresh node with a value in the field needs no hypothesis (a98's lesson, generalized): `ρ'` = `ρ` updated
  by the values; `zsum_spec` puts the nodes of `e` back, and the field is the same.
* `MG.zeroT` fails on `cst 0` (the normal form keeps the zero monomial): special-case constants (`kOK`).
* `split_ifs` splits an `if` inside a `match` branch together with the outer one; `by_cases` and
  `simp only [h, ↓reduceIte]` are more predictable.
* `polyOf` refuses `x/3`; `ratOf` with a constant denominator (`polyQ`) accepts it.




# a103 (session 25): a double pole at a non-constant point (#823); `log θ` by parts and a pole at `θ = 0` over radicals (#581)

Clone `~/src/rtb-a103` on the Mac at main faad0c2. New files `RischTragerBronstein/Mixed/AsinRSCore.lean`
(`RSC.lin_residue`, `RSC.rs_not_elem`), `Mixed/UnifiedAsinRS.lean` (the reading `RS.rev`/`RS.decomp`, the check
`RS.rsCore`, `rsCore_spec`, the deciders `rsD`, `rsD₁`, `simpRunK`, `rsD₂`, `rsSpx`, `rsIn`, the route `rsB`,
`rsB_spec`, the gate `rsGate`), `Mixed/AsinLogCore.lean` (`ACC.ac_not_elem`), `Mixed/UnifiedAsinLog.lean`
(`LG.nzTK`, `LG.acCore`, `acCore_spec`, `acD`, `lgPrep`, `lgSplit`, `lgB`, `lgB_spec`, `lgGate`); changed
`CLI/Parse.lean` (one import; two route functions `a103Text`, `a103LText`; one call
`(a103Text p search).orElse fun _ ↦ a103LText p` at the top of `refTextE` after `a100Text`),
`RischTragerBronstein.lean` (four imports). Diff: `a103.diff`; vectors: `newvectors.txt` (16).

## Task 1: #823, the residue at `θ₂ = −τ` (`AsinRSCore`, `UnifiedAsinRS`)

* **`lin_residue`** (generic base `F₀`, `t` primitive and transcendental over `F₀`, no new constants): a
  Liouville form of `A(t) + a₂/(t + β)² + a₁/(t + β)` (`A ∈ F₀[t]`, `a₁, a₂, β ∈ F₀`) gives `δ = η + β′ ≠ 0` (else
  `t + β` is a constant) and `ρ′ = 0` for `ρ = (a₁ + (a₂/δ)′)/δ`: the Hermite step `v ↦ v − h/(t + β)`,
  `h = −a₂/δ`, leaves `A + b₁/(t + β)`, `b₁ = a₁ + (a₂/δ)′`, and `residueTest_step_primitive` with
  `sd = X + β` (squarefree: degree 1), `b = A·sd + b₁`, `r = C ρ` gives `X + β ∣ T(Cρ, X + β) = C ρ′`.
* **`rs_not_elem`**: the data of `TXC.tx_not_elem` (`F = C(w, y)` the curve after the first conic on a line, `τ`,
  `θ_e`, `θ_o`, `eb` choosing the bottom `b` and the top `t`); the integrand `∑ c_k bⁱ tʲ + a₂/(t + β)² +
  a₁/(t + β)` (`c_k, β ∈ C(w, y, τ)`, `a₁, a₂ ∈ C(w, y, τ, b)`); `δ = (t + β)′`, `a₁ δ² + a₂′ δ − a₂ δ′ = ∑ n_k bᵏ`
  (`n_k ∈ C(w, y, τ)`); some `k₀ ≥ 1` with `n_{k₀} = (∑ₘ (b₀ₘ + b₁ₘ y) τᵐ)/τⁿ` and a nonzero `b₀ₘ₀` or `b₁ₘ₀`.
  Proof: the tower of `tx_not_elem` (copied: τ over `F`, `b` over `F(τ)`, `t` over `F(τ)(b)`, `hcf`), then
  `lin_residue` over `F(τ)(b)`: `ρ` is a constant, `ρ δ³ = N` with `δ ∈ F(τ)`, so `∑ n_k Xᵏ − ρ δ³` is a
  polynomial over `F(τ)` with the root `b`, its coefficient `n_{k₀}` vanishes, and `τ` transcendental over `F`
  with `y ∉ C(w)` (`huniq`) refutes it. **Not done as asked: the tower facts are copied into `rs_not_elem`,
  not exported as a separate lemma** (the nested `F⟮τ⟯⟮b⟯` types and their `let` instances do not fit a lemma
  statement without restating them; a reusable form would conclude with `IntermediateField Cc K` fields
  `F ≤ F₁ ≤ B₀`, transcendence and closure facts, as listed in `rs_not_elem`'s proof).
* **The reading** (untrusted): `RS.rev` evaluates the expression to `N/Bᵐ` (`N` a polynomial in `b`, `t`
  over `F[τ, τ⁻¹]`, `XPol` of `TX`), `B = t + β` from a sum of the integrand with one term `c t`
  (`bCands`); an inverse strips the factors `B` by synthetic division (`divB`, `stripB`) down to a monomial
  `c τᵏ`; `decomp` expands at `t = −β` (`m ≤ 2`); `numN` computes `N = a₁δ² + a₂′δ − a₂δ′` with `TX.xder`.
* **The check** `rsCore`: the data checks of `tx2Core`; `e ≡ P + a₂·(B·B)⁻¹ + a₁·B⁻¹` by `zeroTK 2` (the
  zero test of `MG.zeroT` with two levels of elimination: `t + τ ≠ 0` needs them, as in a100); the derivatives
  `D = dUE(B)`, `dUE(a₂)`, `dUE(D)` and `a₁D² + a₂′D − a₂D′ ≡ ∑ n_k bᵏ` by `zeroTK 2`; the nodes; `k₀ ≥ 1` and
  a coefficient with nonzero numerator and denominator (`fNZ`). `rsCore_spec` (the prefix of `tx2Core_spec`
  for the data, then `rs_not_elem`).
* **The route** `rsB`: `brFind2` (the two syntactic forms of `√(1 − x²/4)` and of `√(1 − x²/9)`, as a100's
  `axQ2`; else `brFind`), then `rsIn = rsSpx ∨ rsD₁`: `rsSpx = SPX.spx plans rsD₁ rsD₂` (the split of a102 with
  `D₁ = rsD₁ = asnDC (RNG.rnRun (dzRun rsD))` and `D₂ = rsD₂`, `spxD₂`'s deciders after `simpRunK`: a102's
  `simpRun` checks `e₂ ≡ simpE e₂` with `MG.zeroT` at one level, which fails on #823's `e₂` with `B⁻²`; `simpRunK`
  uses `zeroTK 2`), or `rsD₁` on the whole integrand (one term: no plan). `rsB_spec` under `RealBranch` for
  the plans of `brFind2` and `brFind`.
* **Placement**: at the top of `refTextE` after `a100Text` (gate `rsGate`: two arcsines, an exponential, an
  inverted sum containing an exponential and an arctangent). At the end of the chain the single-term vectors
  took 6.5–10 s in `--ref`: `asnTXText` spends ~5 s on them before failing.
* Results: #823 N in the four modes (default 5.0 s, `--total` 3.7, `--ref` 3.6, `--nocert` 3.6; the two
  `zeroTK` of `rsCore` and the `zeroTK 2` of `simpRunK` are the cost); the family 0.6–1.1 s.

## Task 2: #581, `log θ` by parts, then the residue at `θ = 0` (`AsinLogCore`, `UnifiedAsinLog`)

* **`ac_not_elem`**: `θ′ = r_e/s_e ∈ ℚ(w)` (`s_e` squarefree, `deg r_e < deg s_e`, `r_e ≠ 0`), `R` a finite set of
  nonzero elements with a power in `C(w)`, `E` generated by `w`, `θ`, `R`, `g, h ∈ C(w)(R)` with `(g/θ′)′ ≠ 0`:
  `∫ (g/θ + h)` is not elementary. Proof: `L₀ = Cc(w)` (derivation-closed), `F₀ = L₀(ψR)` finite over `L₀`
  (`finiteDimensional_adjoin`, the radicals integral) and derivation-closed (`r′ = (rⁿ)′ r/(n rⁿ)`, the closure
  argument of `DerivClosed.adjoin`); `η = d′` with `d ∈ F₀` gives `N·η = (Tr d)′` (`trace_deriv`,
  `Algebra.trace_algebraMap`), so `η = (Tr d/N)′` in `C(w)`, refuted by `TPC.even_cert`; `θ` transcendental
  over `F₀` (`transcendental_primitive`); `residueTest_step_primitive` with `sd = X`, `b = g + X h`,
  `r = C(g/η)`: `X ∣ C (g/η)′`. No conic theory is needed beyond `even_cert`: the conic is read on a line by
  the decider.
* **The split** (`lgPrep`, untrusted; `lgSplit`): the node `L = log u` occurring once in its terms
  (`SPX.terms`), `A` the merged coefficient; for `A = c·root(n, p)ᵏ` with `p` of degree 1,
  `G = c n/((k + n) p′)·root(n, p)^(k+n)` (`G′ = A`); `e₁ = C − G·dUE(L)`; `tpChk` checks `e = (q G L)′ + e₁`,
  `zOK` and `tpRem_ok` decide `e` by `e₁` in its own field. `e₁ ≡ 0` (`MG.zeroT`) returns no answer at once
  (the E twins are exact derivatives: without it the route spent 5 s failing on each reading).
* **The decider** `acD` (after `asnDC`, `RNG.rnRun`, `dzRun`): one arctangent node, the others roots of rational
  functions (`isRootR`); `g`, `h` from the terms with `θ⁻¹` and without `θ`; `acCore`: `primChk`, the degrees,
  `e ≡ g/θ + h` (`zeroTK 1`), `dUE(g·(r_e/s_e)⁻¹) = dρ` and `nzTK 1 e dρ` (new: the normal form's numerator
  known nonzero by `nzT`, `nzTK_val`). `acCore_spec` → `ac_not_elem`. `lgB = brRun (lgSplit acD₁)` on the plan
  of `brFind` (`√(16 − x²) = 4√(1 − x²/16)`), `lgB_spec`; gate `lgGate` (the logarithm of an arcsine).
* Results: #581 N in the four modes, but slow: default 10.0 s, `--total` 10.4 s, `--ref` 6.9 s, `--nocert` 7.0 s
  (not added to the vectors). The cost is `nzTK` on the derivative of the residue after the reading
  (`(3x − 1)^{1/4}` becomes a fourth root of a polynomial of degree 8 in `w`); `nzTK` with the context
  reduced to `ρ` is worse (49 s), the level (1 or 2) does not matter. Faster: check `ρ^N ≡ R(w)` (`N` the lcm of
  the root orders) by a zero test and `R′ ≠ 0` on rational functions (`(ρ^N)′ = Nρ^{N−1}ρ′`), or a
  logarithmic-derivative test for a monomial `ρ`. The family is fast (0.2–2.4 s).

## Task 3: assessment (#1233, #1316, #1507)

* **#1233** `(−(x+1) log(2x+2)/√(4−x²) + θ₂)/(xθ₃² + θ₂²)`: `residueTest_step_primitive` applies as is with the
  quadratic `sd = X² + xθ₃²` (squarefree, normal) over `F(θ₃)(log(x+1))`, `F` the two conics; `r` of degree 1 by
  the extended Euclid; the obstruction `T(r, sd) mod sd ≠ 0` is a computation in `F(θ₃, L)[X]/(sd)`. Missing:
  the tower `C(w, y) ⊂ (θ₃) ⊂ (L) ⊂ (θ₂)` (three primitives over the genus-1 curve: `tx_not_elem`'s
  `even_cert`/`odd_cert` with a logarithm in place of the exponential, as `S3C.top_residue`'s `hT1`–`hT3`), and a
  decider reading the quotient. ~600–900 lines.
* **#1316** `θ₃′/(2√A(θ₅² + 1))`, `A = atan θ₃`: a square root of a nested primitive beside a third primitive:
  the Kummer component of `√A` gives the Risch equation `b′ + (A′/(2A)) b = c` in `F(θ₃, θ₅, A)`; needs a Kummer
  tower over primitives (`exists_kumBase` with `KindC.prim`) on the curve of the two conics. Large.
* **#1507** `(4x+3)θ/(2p₁√L₂) + √L₁/(2√(1 − x²/4))`, `Lᵢ = log pᵢ`: the biquadratic Kummer extension
  `F(θ, L₁, L₂)(√L₁, √L₂)`; the `√L₂`-component `b′ + (L₂′/(2L₂)) b = (4x+3)θ/(2p₁L₂)` has no solution (a pole of
  order `m ≥ 1` at `L₂ = 0` gives the coefficient `L₂′β(1/2 − m) ≠ 0` at order `m + 1`; `m = 0` forces
  `b₀ = (4x+3)θp₂/((4x+4)p₁)` and then `b₀′ ≠ 0`). The a84/a93 Kummer machinery (`exists_kumBase`, `KindC.prim`)
  is the natural base. ~500–800 lines.

## What remains (3 of 75; the cluster at 72 of 75 in the four modes)

#1233, #1316, #1507 (all expected N); #581 is decided but slow (7–10 s).

## Independent checks (sympy, `py/indep.py`, `py/indep.out`)

#823 family (N): `e − F′ − a₂/B² − a₁/B = 0` at three points (60 digits), `ρ′ ≠ 0` at three points for
`ρ = (a₁ + (a₂/δ)′)/δ`, `δ = B′` (the residue at `t = −β` is not constant); (E): `F′ − e = 0`. #581 family (N):
`e − (G log θ)′ − g/θ − h = 0` (≤ 1e−189), `(g/θ′)′ ≠ 0` at three points; (E): `F′ − e = 0`. All OK.

## Benchmarks (final binary, clone, 2342 vectors = 2326 + 16, two modes at a time)

| mode | result | total | main (2326) | common 2300 vectors vs a101's run | new 16 vectors |
|---|---|---|---|---|---|
| default (20 s) | ok 2342, wrong 0, timeout 0 | 1147.4 s, slowest 7.02 s (`root(2x^6+1, 6)`) | 1089 s | 1096.6 s vs 1079.1 s, no status change | 26.2 s, max 4.05 s |
| `--total` (20 s) | ok 2342, wrong 0, timeout 0 | 1243.7 s, slowest 7.04 s (same) | 1184 s | 1185.1 s vs 1169.1 s, no status change | 24.7 s, max 4.04 s |
| `--ref` (20 s) | ok 2342, wrong 0, timeout 0 | 673.4 s, slowest 6.77 s (same) | 650 s | 650.4 s vs 628.9 s, none slower by 0.5 s | 13.6 s, max 3.52 s |
| `--nocert` (60 s) | ok 2342, wrong 0, timeout 0 | 626.7 s, slowest 7.05 s (same) | 599 s | 604.0 s vs 582.6 s, none slower by 0.5 s | 14.1 s, max 3.75 s |

The routes are gated (`rsGate`, `lgGate`); vector by vector (`cmp.py`) one common vector is slower by more than
0.5 s (`1/x`, +1.3 s in default and `--total`, untouched by the gates: load). The 2–3 % on the common vectors is
the Mac's load (a104's work beside the benchmark). The four outputs: `b_default.out`, `b_total.out`,
`b_ref.out`, `b_nocert.out`. #823 after the benchmarks: 4.0 / 3.9 / 3.6 / 3.6 s; #581: 9.0 / 10.7 / 7.1 / 7.1 s.

## Lessons

* A route that answers in 0.5 s can sit behind `asnTXText` (5 s to fail on two arcsines, an exponential and
  radicals of degree ≤ 2): time the routes before the chosen place (`a100`'s lesson again).
* `MG.zeroT` (one level) fails on remainders with `(t + τ)⁻²`; use `zeroTK 2` there (a100's `nfK 2`).
* `SPX.plans` has no plan for a single term (and none for "all terms" without fresh nodes): try the decider on
  the whole integrand too.
* An exact-derivative input (`e₁ ≡ 0` after the integration by parts) makes the nonzero test fail on every reading
  of `asnDC`; test `e₁ ≡ 0` first.
* Profile untrusted+checked deciders with `unsafeBaseIO` timers through `@[implemented_by]` in a probe file; the
  interpreter is ~10× slower than the binary.




# a106 (session 26): a quadratic pole in the top arcsine (#1233); the square root of a logarithm split off (#1507)

Clone `~/src/rtb-a106` on the Mac at main 8564a14. New files `RischTragerBronstein/Mixed/AsinQRCore.lean`
(`QRC.quad_residue`, `QRC.qr_not_elem`), `Mixed/UnifiedAsinQR.lean` (`QR.linZ`, `linZ_val`, the reading `qev`,
`lder`, `prep`, the check `qrCore`, `qrCore_spec`, the deciders `qrTry`, `qrAt`, `qrD`, `qrD₁`, the route `qrB`,
`qrB_spec`, the gate `qrGate`), `Mixed/AsinQKCore.lean` (`QKC.not_sq_adjoin`, `QKC.no_sqrt_closure`,
`QKC.y_not_mem`), `Mixed/UnifiedAsinQK.lean` (`QK.quadG_spec`, `ysplit`, `qkCore`, `qkCore_spec`, `qkTry`, `qkD`,
`qkU`, `qkD₁`, `qkB`, `qkB_spec`, `qkGate`); changed `CLI/Parse.lean` (one import hunk; two route functions
`a106Text`, `a106QKText`; one call `(a106Text p).orElse fun _ ↦ a106QKText p search` in `refTextE` right after the
a103 call), `RischTragerBronstein.lean` (four imports). Diff: `a106.diff`; vectors: `newvectors.txt` (18).

## Task 1: #1233, the residue at `t² + a` (`AsinQRCore`, `UnifiedAsinQR`)

`(−x log(x + 1) − x log 2 + √(4 − x²) θ₂ − log(x + 1) − log 2)/(x √(4 − x²) θ₃² + √(4 − x²) θ₂²)` =
`(θ₂ + c)/(θ₂² + xθ₃²)`, `c = −(x + 1)ℓ/√(4 − x²)`, `ℓ = log(2x + 2)`.

* **`quad_residue`** (generic base `F₀`, `t` primitive transcendental, no new constants): a Liouville form of
  `A(t) + (β₁ t + β₀)/(t² + a)` with `Δ = 4η²a + a′² ≠ 0` gives `ρ₀′ = 0`, `ρ₀ = (2ηaβ₁ + a′β₀)/Δ`. Proof:
  `residueTest_step_primitive` with `sd = X² + a` (squarefree: `a ≠ 0` since `Δ ≠ 0`), `b = A·sd + β₁X + β₀`,
  `r = ρ₁X + ρ₀` (`ρ₁ = (a′β₁ − 2ηβ₀)/Δ`; `r(a′ + 2ηX) − b = sd·(2ηρ₁ − A)`); `T(r, sd) − 2ρ₁′ sd =
  2ρ₀′X − 2ρ₁′a − ρ₁a′` has degree `≤ 1` and is divisible by `sd`, hence `0` (`eq_zero_of_dvd_of_natDegree_lt`).
  (The second condition, `(ρ₁²a)′ = 0`, is not used.)
* **`qr_not_elem`**: `F = C(w, y)` (`exists_kumBase`), the tower `F ⊂ F(ℓ) ⊂ F(ℓ)(b) ⊂ F(ℓ)(b)(t)` with `ℓ` a
  logarithm (derivative `N_ℓ/L`, even), `θ_e′ = N_e/L` over the same squarefree `L`, a witness
  `N_e[i]N_ℓ[j] ≠ N_e[j]N_ℓ[i]` (`even_cert` with `A = N_e`, `N = N_ℓ`, any `k`; `N_ℓ ≠ 0`), `θ_o` odd (`odd_cert`
  through `split_rel` with the even part `k₁η_ℓ + k₂η_e`). `hlift`: a derivative in `F(ℓ)` of an element of `F`
  is `κη_ℓ + d′` (`liouville_step_primitive`, empty sum). Then `quad_residue` over `F(ℓ)(b)`: `N = κΔ` with
  `N = ∑ n_k bᵏ`, `Δ = ∑ d_k bᵏ`, `n_k, d_k ∈ C(w, y, ℓ)`; `b` transcendental over `F(ℓ)` kills every coefficient
  (`hpolyb`), so `n_{k₀} = 0` for a power `k₀` absent from `Δ`, and `d_{k₁} = 0` would make `Δ = 0`; both are
  polynomials in `ℓ` with a nonzero coefficient `b₀ + b₁y` (`hpolyℓ`: `ℓ` transcendental, `EXC.uniq`). For
  #1233 (`t = θ₂`, `b = θ₃`): `k₀ = 1` (`n₁ = −2x(x + 1)η₂η₃ℓ`), `k₁ = 2`.
* **The reading** (`UnifiedAsinQR`): a full rational reading of `e` is not needed and the normal forms cannot
  prove `t² + a ≠ 0` (`zeroTK 2 g (g − g)` is false on every reading of #1233). Instead `e = U + W·D⁻¹`
  syntactically (`linZ`, `linZ_val`, no hypothesis: `D⁻¹ = c₂⁻¹(t² + a)⁻¹` holds in any field), then zero tests
  without the inverse: `D ≡ c₂(t·t + a)`, `W ≡ c₂(β₁t + β₀)`, `U ≡ P(t)`, `c₂ ∈ F` a nonzero `r₀` or `r₁y`. The
  polynomials (`qev`, untrusted) read `log(x + 1)` as `ℓ` and the constant logarithms as `0`; `ℓx = log(x + 1) +
  c₀` with `c₀` tried among `0` and the constant logarithms of `e` (`c0Cands`), and the zero tests decide which
  is right (#1233: `c₀ = log 2`). `N`, `Δ` computed formally (`lder`), checked against `dUE t`, `dUE a` by
  `zeroTK 2`. The constant nodes are absorbed through `hconst` (`cstX_deriv`): `ρ(log g) = ℓ − c₀`.
* **The route** `qrB`: `brFind` (`√(4 − x²) = 2√(1 − x²/4)`), `asnDC`, `RNG.rnRun`, `dzRun`, `qrD` (both orders
  of the arctangents, at most three inverted subterms containing `t`). Gate `qrGate`: two arcsines, a
  non-constant logarithm, no exponential, an inverted sum containing the square of an arctangent. In
  `refTextE` right after `a103Text`. No vector of the suite passes the gate (`probe/gate.lean`).
* Results: #1233 N in the four modes (default 0.50 s, `--total` 0.50, `--ref` 0.36, `--nocert` 0.38); the family
  0.2–0.5 s. The E twins (`(η₂θ₁ − θ₂η₁)/(θ₁² + θ₂²) + 1/(x + 1)`, `(log(θ₂² + xθ₃²))′`) are outside every route
  (5–16 s to say so); the route stays silent on them (`N = Δ`: no power `k₀`).

## Task 2: #1507, `√L₂` split off (`AsinQKCore`, `UnifiedAsinQK`)

`(4x + 3)θ/(2p₁√L₂) + √L₁/(2√(1 − x²/4))` = `θL₁′/(2√L₂) + √L₁θ′`, `Lᵢ = log pᵢ`, `θ = asin(x/2)`.

* **The idea**: with `y = √L₂`, `e = U + W y`, `U = √L₁θ′`, `W = θL₁′/(2L₂)`, both in the field `N` of the other
  nodes. If `y ∉ N`, `∫ e` elementary over `E = N(y)` makes `∫ U` elementary over `N`
  (`hasElementaryIntegral_quadratic_split`, Elementary/QuadSplit, unused until now by the deciders). `∫ U` is
  decided *not elementary* by `uDecideS` on the read `U` (the tool already decided `√L₁/(2√(1 − x²/4))` by
  `asinCDecide`).
* **`quadG_spec`** (unified): `subG_spec`'s construction of `N` (derivation-closed, `Realizes`, `Gen` in `N`),
  then `quad_decomp_mem` (`gen_closure`) and the quadratic split; the decision for `U` comes from `D` on `U` and
  `zsum_spec` (`zOK U Rl`, the other nodes of `e` put back).
* **`y_not_mem`**: `θ`, `L₁`, `L₂` primitives with derivatives `Nᵢ/L` (`S3.cert_deriv`), a nonzero minor
  (`S3C.lim_cert`); `θ` over `C(w)`, `L₁` over `C(w)(θ)`, `L₂` over `M = C(w)(θ)(L₁)` (two
  `liouville_step_primitive`, as `top_residue`'s `htrB`); the roots `R` (`r^n ∈ C(w, θ, L₁)`) are integral, so `L₂`
  stays transcendental over `M(R)` (`Transcendental.extendScalars`, Mathlib) and is not a square in `M(R)(L₂)`
  (`not_sq_adjoin`: `r² = X s²` in `M(R)[X]`, `no_sq_poly`). **A first version with the trace
  (`trace_deriv` down from `M(R)`) ran 8 min at 8 GB without finishing**: the five nested `IntermediateField`
  levels; the algebraic-extension argument needs no derivation on `M(R)` and compiles in seconds.
* **The split** (`ysplit`, untrusted; `none` for zero parts, otherwise `uDecideS` chokes on `θ·0` terms):
  `1/(v y) = y/(v L₂)`, `1/(u + v y) = (u − v y)/(u² − v² L₂)`; checked by `zeroTK 2`. `qkCore`: the nodes of `U`,
  `W` in `e` and free of `y`, no other node contains `y`, the nodes of `e₀ = U + zsum(Rl)` are the three
  primitives, roots of expressions in `x, n₁, n₂` and constants (`nodeOK`), the certificate (`primData`,
  `lowest`, `lcmC`, `minor` of `UnifiedAsinS3`).
* **The route** `qkB srch`: `brFind` (the two forms of `√(1 − x²/4)`), `asnDC`, `RNG.rnRun`, `dzRun`, `qkD (qkU
  srch)`, each `√(log a)` node tried as `y`. Gate `qkGate`: two square roots of logarithms, an arcsine, no
  exponential. Called after `a106Text`.
* Results: #1507 N in the four modes (default 2.9 s, `--total` 2.9, `--ref` 2.6, `--nocert` 2.7); the family
  0.06–0.5 s. The E twin `(asin x √log(x + 1) + √log(x + 2))′` is decided E by the existing routes (2.3–2.7 s);
  the route answers only *not elementary*.

## Task 3 (#1316): not done

`θ₃′/(2√A(θ₅² + 1))`, `A = atan θ₃`: one radical only (`U = 0` in the split above, no conclusion). Needs the
Kummer component `b′ + (A′/(2A))b = θ₃′/(2(θ₅² + 1))` over `F(θ₃, θ₅, A)` on the curve of the two conics.

## Secondary task (#581 under 3 s): not done

The residue `ρ = g/θ′` is a monomial in the original variable (`(1/3)(3x − 1)^{−3/4}`), but after the conic on
a line and `SPX.terms` it is a sum of 44 terms, so a syntactic logarithmic-derivative test (`(ρ′/ρ)` rational,
`monoLD`, written and proved but not used, `unused/UnifiedMonoLD.lean`) does not apply. Next step: regroup the
terms of `g` by their common root factors (all 44 share `∏ yᵢ^{kᵢ}`), check `g ≡ R(w)·∏ yᵢ^{kᵢ}` with one zero
test, and apply `monoLD` to the product (`ρ′ = (R′/R + ∑ kᵢ pᵢ′/(nᵢpᵢ))ρ`).

## Independent checks (sympy, `py/indep_qr.py`, `py/indep_qk.py`, outputs `*.out`)

#1233 family (10 N): `e − P − (β₁t + β₀)/(t² + a) = 0` at three points (≤ 1e−158), and `ρ₀′ ≠ 0` at three points
for `ρ₀ = (2ηaβ₁ + a′β₀)/(4η²a + a′²)` (the residue at `t² + a` is not constant). #1507 family (7 N): `e − U −
W y = 0` at three points; `U` not elementary: classical for `1/log(x + 1)`, `√log x`, `1/√log(x + 3)`,
`x/√log(x + 2)` (li, erfi types), the tool's `asinCDecide` on the original form for `√L₁/(2√(1 − x²/4))`; the E
twin `F′ − e = 0`.

## What remains (1 of 75; the cluster at 74 of 75 in the four modes)

#1316. #581 is decided but slow (7–10 s).

## Lessons

* A zero test of `e − form` needs the normal forms to prove every inverted denominator nonzero; when they cannot
  (`t² + a`), split `e = U + W·D⁻¹` syntactically and test only the inverse-free identities.
* Deep `IntermediateField` towers (5 levels) can make elaboration explode; replace derivation arguments on the top
  level by algebraic ones (transcendence is preserved by algebraic extensions: `Transcendental.extendScalars`).
* `UE` constructor names shadow nothing, but a local `Ne : ℚ[X]` shadows `Ne.symm`: write `_root_.Ne.symm`.
* A constant node (`log 2`) beside a logarithm is absorbed by reading `ℓ = log(x + 1) + log 2` as one variable;
  `hconst` puts the constant into `Kc`.





# a107 (session 27): #581 as one monomial residue; #1316, `√(atan θ₃)` beside a third arcsine, by a residue at `θ₅² + 1`

Clone `~/src/rtb-a107` on the Mac at main 0656cb4. New files `RischTragerBronstein/Mixed/UnifiedMonoLD.lean`
(a106's unused file, now used: `ML.monoLD`, `ML.monoLD_spec`), `Mixed/UnifiedAsinLogM.lean` (`LG.monoG`,
`LG.acCoreM`, `acCoreM_spec`, `acDM`, `acDM_ok`, `acDM₁`, `lgBM`, `lgBM_spec`), `Mixed/AsinAKCore.lean`
(`AKC.no_quad_pole`, `AKC.quad_residue_c0`, `AKC.quad_res0`, `AKC.ak_not_elem`), `Mixed/UnifiedAsinAK.lean`
(`AK.akCore`, `akCore_spec`, the reading `akFind`/`denRead`, `akD`, `akD_ok`, `akD₁`, `akB`, `akB_spec`, the gate
`akGate`); changed `CLI/Parse.lean` (one import hunk; `a103LText` calls `LG.lgBM` in place of `LG.lgB`; one route
function `a107AKText`; one call `match a107AKText p with` in `refTextE` right after the a106 call),
`RischTragerBronstein.lean` (four imports). Diff: `a107.diff`; vectors: `newvectors.txt` (16).

## Task 1: #581 under a second (`UnifiedMonoLD`, `UnifiedAsinLogM`)

* **The cost** was `nzTK` on the derivative of the residue `g/θ′` (a103): after the conic read on a line, `g` is a
  sum of 44 terms `c ∏ fᵏ y^{−3}` (`y = ⁴√P(w)`, `P` of degree 8, `f` rational factors).
* **The regrouping** (`LG.monoG`, untrusted): the root factors `yᵢ = root(nᵢ, aᵢ)` of the terms (`SPX.terms`),
  the exponents `kᵢ` of the first term; every term has `kᵢ + nᵢ jᵢ` (else no proposal) and contributes
  `c ∏ fᵏ ∏ aᵢ^{jᵢ}` to a rational function `R` (exact arithmetic in `ℚ(w)`, `rfN`); the proposal is
  `g₁ = R ∏ yᵢ^{kᵢ}`. For #581 `R(w) y^{−3}`, one term.
* **The check** (`acCoreM`): a103's `acCore` with `g₁` in place of `g` in the one zero test `e ≡ g₁/θ + h`
  (`g` itself is never checked), and in place of `nzTK`: `ML.monoLD (g₁ · (r_e/s_e)⁻¹) = (N, D)` with `N` a nonzero
  polynomial (`monoOK`). `monoLD_spec` gives `ρ ≠ 0`, `D(w) ≠ 0` and `ρ′ = (N/D) ρ` for `ρ = g₁/θ′`, so `ρ′ ≠ 0`.
  `acCoreM_spec` → `ACC.ac_not_elem` (the rest of `acCore_spec` unchanged). Cheap checks before the zero test.
* `acDM`: `monoG` when it proposes, else a103's `acCore` (the family members whose residue is not a monomial).
  `lgBM = brRun (lgSplit (asnDC (RNG.rnRun (dzRun acDM))))`, `lgBM_spec`; `a103LText` calls `lgBM` (same gate).
* Results: #581 N in the four modes, 0.45–0.59 s in the benchmarks instead of 7–10 s; the new
  family (four inputs with `(3x − 1)^{3/4}`, `(5x + 1)^{3/4}`, `(2x − 1)^{3/4}`, `(x + 2)^{2/3}`) 0.1–0.3 s.
  In the interpreter the whole route on #581 takes 2.5 s.

## Task 2: #1316, `θ₃′/(2√A(θ₅² + 1))`, `A = atan θ₃` (`AsinAKCore`, `UnifiedAsinAK`)

* **The idea**: put `t = θ₅` on top. The tower `F = C(w, y) ⊂ F(b) ⊂ F(b)(A) ⊂ M = F(b)(A)(z) ⊂ M(t)` (`b = θ₃`,
  `z = √A`); the integrand is `U + β₀/(t² + a)` with `β₀ = G/z ∈ M`, `G ∈ C(w, y)`. The residue test at `t² + a`
  over `M` (no Kummer component, no Risch equation) forces `β₀/η_t` constant, i.e. `z ∈ F`; but `z ∉ F(b)(A)`.
  (The Kummer route `kp_liouville_kummer` would need a `SuperData` over `F(b)(t)`, an algebraically closed
  extension for `hnd`, the orders at the non-branch places, and then the Risch equation `a′ + aA′/(2A) = c/A`
  in `F(b, t)(A)`; the residue route needs none of it.)
* **`no_quad_pole`** (generic `F₀`, `t` primitive, transcendental, no new constants): `d′ = α + β/(t² + a)`,
  `d ∈ F₀(t)`, `a ≠ 0`, forces `β = 0` (`deriv_eq_poly_add_proper` with `s = X² + a` squarefree; the setting of
  `residueTest_step_primitive`: `isFractionRing_adjoin_simple`, `not_dvd_deriv_of_irreducible_primitive`).
* **`quad_residue_c0`**: `QRC.quad_residue`'s computation read at the coefficient `0`: `2ρ₁′a + ρ₁a′ = 0`,
  `ρ₁ = (a′β₁ − 2ηβ₀)/(4η²a + a′²)`. **`quad_res0`**: for `a′ = 0`, `β₁ = 0`, `η ≠ 0`: `(β₀/η)′ = 0`.
* **`ak_not_elem`** (the prefix of `TPC.tp_not_elem` up to `b` transcendental over `F` and `hα`): `A′ = κη_b/(b² + a_A)`
  is not a derivative in `F(b)` (`no_quad_pole`, `κη_b ≠ 0`), so `A` is transcendental over `F(b)`
  (`transcendental_primitive`); `z ∉ F(b)(A)` (`QKC.not_sq_adjoin`); `η_t` is not a derivative in `F(b)(A)`: by
  `liouville_step_primitive` (`A` over `F(b)`) it would be `c A′ + d₁′`, `d₁ ∈ F(b)`, `c = 0` by `no_quad_pole`, and
  then `deriv_ne_of_not_limited` (`b` over `F`, `hα` from the even/odd certificates); so `t` is transcendental over
  `F(b)(A)` and over `M` (`Transcendental.extendScalars_of_isIntegral`, `M` finite over `F(b)(A)`: an explicit
  `Algebra.IsIntegral.of_finite` instance, the search for `Algebra.IsAlgebraic` timed out). `M` derivation-closed
  (`z′ = (A′/(2A)) z`). Then `quad_res0` over `M`: `(G/(z η_t))′ = 0`, a constant `k ∈ F`, so `z = G/(η_t k) ∈ F`.
  Five nested levels (`T.F 0`, `F⟮b⟯`, `⟮A⟯`, `⟮z⟯`, `⟮t⟯` in `quad_res0`): the file compiles in ~20 s (no trace).
* **The reading** (`akFind`, untrusted): after `brFind` (`√(9 − x²) = 3√(1 − x²/9)`), `asnDC`, `RNG.rnRun`, `dzRun`:
  five nodes `y = √P` (`deg P ≥ 3`), `z = √(atan v)`, `v = b` or `s·b`, `b = atan u_b`, the other arctangent `t`; the
  parities by `atanEta`; an inverted subterm `D` containing `t` (`QR.invCands`), `e = U + W D⁻¹` (`linZ`), `c₂` and `a`
  from the terms of `D` (`denRead`: each term with `z¹` and `t⁰` or `t²`), `G = fev W`.
* **The checks** (`akCore`): the five nodes and no other, `polyOf a = P`, squarefree, `primChk` for `θ_e` (`r_e/s_e`
  proper, `s_e` squarefree), the odd data of `tx2Core` (`tpChkG`, `oData`), `vOK` (`v = b`, or `v = s·b`, `s ≠ 0`),
  `linZ`, `c₂` and `G` nonzero (`c2NZ`: `r₀` or `r₁ y`), `a ≠ 0`, `U` without `t`; last the two zero tests
  `D ≡ c₂ z (t·t + a)`, `W ≡ G` (`zeroTK 2`). `akCore_spec`: `A′ = (1/s) b′/(b² + 1/s²)` from the arctangent
  clause of `Realizes`, `z² = A` from the root clause, `e = U + (G/c₂)/(z (t² + a))`, then `ak_not_elem`.
* **The route** `akB` (`brFind`, `brRun`, `akD₁ = asnDC (RNG.rnRun (dzRun akD))`), `akB_spec` under `RealBranch`.
  Gate `akGate`: a square root of the arctangent of an arctangent (or of `s ·` one). No vector of the suite passes it
  (the four `√(atan …)` vectors have `atan(x)`, `atan(x − 3)`). In `refTextE` right after the a106 call.
* A combinator for a square root of a perfect square (`√(Q²)` read as `±Q`, both decisions agreeing, `sqRun_ok`) was
  written and proved because a probe without `brFind` showed such a node in the arcsine's argument; with `brFind`
  first no reading of the family has one, so it was dropped (kept in `UnifiedAsinAK.withSq.lean`, not in the diff).
* Results: #1316 N in the four modes (default 0.6 s, `--total` 0.5, `--ref` 0.4, `--nocert` 0.4); the family
  (`a = 2, 3`; `asin x` with `asin(x/2)`; `acos(x/2)` inside; `atan(2 asin(x/3))`; `G = x`, `1/(x + 1)`; `U =
  asin(x/3)`, `U = √A`; `acos(x/3)` as `t`) 0.3–0.9 s. The E twin #1315 `(√(atan(asin(x/3))))′` stays E in the four modes
  (0.1–1.2 s, existing routes; it passes the gate, but its readings have no second conic: `akFind` needs five
  nodes).

## Independent checks (sympy, `py/indep.py`, `py/indep.out`)

#581 family (5 N): `e − (G log θ)′ − g/θ − h = 0` at three points of `(1/2, 1)` (≤ 1e−190), `(g/θ′)′ ≠ 0` there.
#1316 family (10 N): `e − U − G/(z (t² + a)) = 0` at three points, `ρ′ ≠ 0` for `ρ = G/(z t′)` (the residue at
`t² + a` is not a constant). All OK.

## What remains (0 of 75; the cluster at 75 of 75 in the four modes)

Nothing of the cluster. #581 now 0.4–0.6 s.

## Benchmarks (final binary, clone, 2478 vectors = 2462 + 16, two modes at a time)

| mode | result | total | main (2462) | common 2435 vectors vs a105's run | new 16 vectors |
|---|---|---|---|---|---|
| default (20 s) | ok 2478, wrong 0, timeout 0 | 1227.3 s, slowest 7.09 s (`root(2x^6+1, 6)`) | 1202 s | 1201.3 s vs 1221.2 s, no status change, none slower by 0.5 s | 7.7 s, max 0.77 s |
| `--total` (20 s) | ok 2478, wrong 0, timeout 0 | 1324.6 s, slowest 6.97 s (same) | 1296 s | 1295.1 s vs 1313.7 s, no status change | 8.0 s, max 1.12 s (#1315) |
| `--ref` (20 s) | ok 2478, wrong 0, timeout 0 | 759.6 s, slowest 6.74 s (same) | 746 s | 744.0 s vs 741.6 s, no status change | 5.2 s, max 0.62 s |
| `--nocert` (60 s) | ok 2478, wrong 0, timeout 0 | 713.7 s, slowest 6.60 s (same) | 695 s | 698.1 s vs 691.8 s, none slower by 0.5 s | 5.4 s, max 0.65 s |

#581 in the benchmarks: 0.59 / 0.56 / 0.45 / 0.46 s; #1316: 0.56 / 0.53 / 0.41 / 0.43 s; the #581 family 0.11–0.29 s,
the #1316 family 0.33–0.77 s. Vector by vector (`cmp.py`), three common vectors are slower by more than 0.5 s in
`--total` (`exp(x) acos(x) acos(x+1) + …` +2.0 s, `asin(x) asin(2x+1)` +1.2 s, `exp(x)/(exp(2x)+sin(x))` +0.5 s) and
one in `--ref` (+0.5 s); none passes `lgGate` or `akGate`, and re-timed alone they take 2.3–4.5 s and 1.3–2.5 s from
run to run (load: a108 works beside). The four outputs: `b_default.out`, `b_total.out`, `b_ref.out`, `b_nocert.out`.

## Lessons

* A sum of many terms that is a monomial in disguise: regroup by the root factors (untrusted) and let the one
  existing zero test carry the identity; the logarithmic derivative of a monomial in rational functions and roots
  is a rational function, so `ρ′ ≠ 0` becomes "a polynomial is nonzero".
* A radical of a lower primitive (`√A`) beside a pole of a top primitive (`θ₅² + 1`): the residue at the pole lives
  in `F(b)(A)(z)` and is a constant only if `z` is in the base. No Kummer machinery when the square root sits below
  the pole.
* Transcendence over an algebraic step: `Transcendental.extendScalars_of_isIntegral` with an explicit
  `Algebra.IsIntegral.of_finite`; the instance search for `Algebra.IsAlgebraic` from `FiniteDimensional` timed out
  over nested `IntermediateField`s.
* An atan of a primitive transcendental over `F(b)`: `A′ = κη/(b² + a)` has a simple pole; derivatives in `F(b)` have
  none (`deriv_eq_poly_add_proper`), the residue test would not see it (the residue `1/(2i)` is constant).
