

## a175 — order hints in genus 1, the exact part and the residue denominators of `superLogDecideK`; where the remaining time goes

### What changed

* **`Mixed/SupOrdHint.lean` (new).** `torsOracleK` runs `orderSearchR` (up to `B` exact tests
  `prinTestR` modulo `p`) at the first two good primes below `B`. For `(1 − x³)^{1/3}/(x + 2)`
  the field of the poles has degree 6 and its first primes with a root are 61, 67, 73; the
  orders of the reduced divisor are 21, 21, 3, each test `m ≤ 21` costing a null-space search on
  `m · deg Γ` columns. The new oracle `torsOracleKH`:
  1. `OrdHint.ordHint` (untrusted), genus 1 only (`(n, deg f) = (2, 3)` or `(3, 2)`): at the
     first three good primes below `B + 100`, `ptCount` counts `#C(𝔽_p)` (a multiple of the order
     of every class of degree 0), `redOrd` divides it by its prime factors as long as the test
     `kerPrin` (array elimination `KerP.kerModP` on a166's `colsNH`, checked by `kerTest`) still
     accepts; `bestPair` keeps the two primes with the smallest
     `t = gcd(m_p p^(m_p+m_q), m_q q^(m_p+m_q))`;
  2. `torsOracleHK` decides from the proposal: `m_p Γ̄`, `m_q Γ̄` principal (`prinTestRH`, the
     array test first, `prinTestRH_eq : prinTestRH … = prinTestR …`), then the exact test of `tΓ`
     over the field (`prinTestKK`). `torsOracleHK_eq : torsOracleHK … = torsOracleH …`, so
     `torsOracleHK_spec` is a166's `torsOracleH_spec`;
  3. otherwise `torsOracleK`, unchanged. `torsOracleKH_spec` has the statement of
     `torsOracleK_spec`; the fifteen uses in `SupMobFront`, four in `SupMobFrontIota`, four in
     `SupFrontOracleFirst` are renamed, nothing else in the proofs changes.
  A first version also proposed orders in higher genus by searching `m ≤ B` at three primes:
  `c002 --ref` went from a budget refusal in 0.8 s to one in 18.5 s (the orders are of the size
  of `#Jac(𝔽_p) ≈ p³`, never found). Removed: in genus ≥ 2 `ordHint` is `none`.
  `KerP.kerModP`, `kerTest` and their lemmas moved unchanged from `Mixed/TorsFast.lean` (which
  imports the new file through `SupMobFront`).
* **`Mixed/SupExactFast.lean` (new).** `exactTestK ker … = (exactTest …).isSome`
  (`exactTestK_eq`): the solution of the exact-part system is proposed by `ker` on
  `cols ++ [w]` (`solPropose`), checked by `solOK` (length and `lcombK cs cols − w = 0`), and a
  checked solution makes `linSolve` succeed (`linSolve_isSome_of_solOK`, from
  `CPoly.linSolve_complete_map`); without a proposal the function is `exactTest`. `exactSolK` is
  the same for the display (`ptsShowCore`).
* **`Mixed/SupWitFast.lean`.** `superLogDecideK` calls `exactTestK`; `torsJL`, `logJTKL` compute
  `denJ` (the common denominator of the coordinates of all the residues) once per component and
  pass it to `mqJL`; before, `mqJ` recomputed it for every point and root of unity, inside
  `gammaL` and again inside `witWK` (22 % of `ri087`). `torsJL_eq`, `logJTKL_eq` are `rfl`-level.
* **`CLI/Parse.lean`, `Main.lean`.** `radCurveParts`/`radCurveText`/`algTextR` take the budget of
  `rtb --ref`; a budget refusal of the search on the radical curve is the answer (the other curve
  front ends would run the same search unbudgeted). `f480 --ref`: no answer in 25 s before, the
  refusal "degree 12 over 10" in 1.6 s now.

### Where the time still goes (profiles with `sample`, final binary)

* **ri104** `(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))`: never reaches `exactTestK`. All samples
  are in `torsSearchK → prinK → colsNH → rowsAuxTR → mulXa → NFC.norm`: the exact columns of the
  direct test `N ≤ 2` over the degree-6 field, for a divisor whose multiplicities (the integer
  coordinates of the residues after clearing `denJ`) are large. Not finished after 180 s. What is
  missing is a principality test over `NF M` that does not build the exact columns: e.g. a
  proposal `h = Σ cᵢ xᵃ yᵇ` from `kerNF` checked by the divisibility of `N_{K(x,y)/K(x)}(h)` and
  the vanishing orders at the points directly (one Taylor expansion per point), with the proof
  that this check implies `PrincipalMulN`; and the same without the test `N = 1, 2` first when
  the oracle answers. Neither is in the tree.
* **ri087/ri089**: after the change, `nfRoots/NFC.rootsInZ` is about half of the time, and is
  called twice on the same polynomial (in `mobResiduesZ` for the coordinate basis, in
  `superFrontMobFK`); sharing the result needs the front end to take the list of roots as an
  argument (the spec holds for any list containing the roots), which touches `superFrontMobFK`
  and its three callers.
* **f021, f470** (`… where y³ = cubic`): `compData → CPoly.linSolve` over `NF M` (the Hermite
  system of each component), twice per certificate (`mobResiduesZ`, `superFrontFK`) and for
  several certificates of the search (`hypMobFront`, `supPtsFrontC`, `kumCertsT`). f470 does not
  finish in 170 s. `compData_spec` uses only `linSolve_sound` (through `hermiteS_of_linSolve`), so
  a `compDataK` with a `kerNF` proposal checked by `solOK` would satisfy the same spec; it needs
  `superFrontFK` restated with it (an equality with the `linSolve` version would need the
  solution to be unique, i.e. independent columns). Not done.
* **f002** (`y² = quartic`, pole at `x = −2`, `1/(y + 1)`): `kumSupPtsE → supPtsE →
  superFrontPtsG → superLogDecideG → torsOr → torsSearch → colsNH`: the same exact columns as
  ri104, in the generic (non-`K`) front end, outside the budget of `--ref`.
* **c002** (genus 3, pole field of degree 6), **g018** (`y⁴ = quartic`, residues
  `36845/82944 · 3^{1/4} i^k` at the four places at infinity), **g040**
  (`(n, deg f) = (4, 6)`): see the final report; none is decided, the missing statements are
  listed there.

<!-- a180: continues notes/speed-gates-notes.md (append after the a175 section) -->
## a180 — the superelliptic front ends over number fields: lattice basis of the residues, reduced divisors in genus 1, Hermite systems by checked proposals, coordinates chosen inside

Targets: the "not done" list of a175 (`ri104`, `ri087`, `ri089`, `f021`, `f470`, `f480`, `f002`)
and five undecided inputs of survey174. All measurements on the Mac mini, one `rtb` process of
mine at a time, the other agents' builds and benchmarks running beside (load 8–24).

### Where the time went (profiles of the a175–a179 binary, `sample`)

* `ri104` `(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))`: all samples in
  `torsSearchK → prinK → colsNH → rowsAuxTR → mulXa → NFC.norm`. The cause is upstream of the
  torsion test: `adaptBasis` takes for the first vectors of the basis of `ℚ[θ]/(M)` a maximal
  independent subfamily of the residues, the other residues are *rational* combinations of
  them, and `superLogDecideK` multiplies every divisor by the common denominator of the
  coordinates. Here (field of degree 6, nine points) the denominator is 49 and the two
  non-trivial components have degree 312 (`[0,0,0,98,49,0,16,110,39]`, …).
* `ri087`, `ri089`: `NFC.rootsInZ` three times on the same polynomial (`extFieldP`,
  `mobResiduesZ`, `superFrontMobFK`), in each of the two racing threads.
* `f021`, `f470`: `compData → CPoly.linSolve` over `NF M` (exact Gaussian elimination for the
  Hermite system of each component), in `mobResiduesZ`/`ptsResiduesZ` (the residues, only to
  choose the basis) and again in `superFrontFK`; `OrdHint.ordHint → kerPrin` on the divisors as
  they stand.

### What changed

1. **Lattice basis of the residues** (`Mixed/SupFrontK2.lean`: `latZ`, `latReduce`, `adaptLat`;
   `Algebraic/SupMobFront.lean`: `adaptBasis := adaptLat adaptBasisQ`, the old function renamed
   `adaptBasisQ`). Untrusted, as before: `coordsOf` checks the basis. When every residue has
   integral coordinates in the basis of `adaptBasisQ` nothing changes. Otherwise `latZ` computes
   a `ℤ`-basis of the lattice generated by the residues (Euclid, column by column), `latReduce`
   reduces it pairwise so that the *coordinates of the residues* (the multiplicities) are small,
   and the basis is completed. On `ri104`: denominator 1, components of degree 51
   (`[0,1,2,13,0,11,13,11,0]`); the multiplicities 13 and 11 are those of the residues
   themselves.
2. **The torsion question on a reduced divisor in genus 1** (`Mixed/TorsReduce.lean`). A lattice
   basis is not enough when the residues really have large coordinates: the oracle
   `torsOracleKH` then tests `m · deg Γ` columns modulo `p` for `m` up to the order of the group.
   On a curve of genus 1 the class of `Γ − (deg Γ)∞` is the class of one point.
   * `PrincipalMulN.transfer`, `principalMulN_transfer_iff`: on one family of points with
     multiplicities `m₁, m₂, m₃`, if the divisors of `m₁ + m₂` and of `m₂ + m₃` are principal,
     `N m₁` is principal iff `N m₃` is. Proof: the divisor calculus of `PrincipalMulN.lincomb`
     with the function `W₁ W₂₃ᴺ/W₁₂ᴺ`.
   * `redOK` checks a proposed reduction (distinct valid points, `m₁` the given divisor, the two
     principal divisors by `relOK` on a166's `colsNH`); `torsRed prop f n tors₀` asks `tors₀`
     about the divisor of `m₃` when the check passes — the answer is `1` without asking when that
     divisor is `0` (`torsEmp`, `principalMulN_empty`) — and about the given divisor otherwise.
     `torsRed_spec : TorsSpecN f n tors₀ → TorsSpecN f n (torsRed prop f n tors₀)` for every
     proposal (`0 < n`, `f` squarefree, `gcd(n, deg f) = 1`).
   * `redPropose ker` (untrusted), `(n, deg f) = (2, 3)` or `(3, 2)`, `deg Γ ≥ 4`: `ker` proposes
     `W ∈ L((deg Γ + 1)∞)` vanishing on `Γ`; the norm of `W` divided by the abscissae of `Γ` is
     `c (x − a′)` (the residual zero `P′ = (a′, b′)`; when `a′` is the abscissa of points of the
     list, `P′` is the one where `W` vanishes one order more), `m₂ = P′`, `m₃ =` the other points
     over `a′` (`m₂ + m₃` is the divisor of `x − a′`); when the quotient is a constant, `Γ` is
     principal and `m₂ = m₃ = 0`.
   * `witPropose`, `redTable`, `kerT` (untrusted): the witness of `N Γ` that `superLogDecideK`
     needs afterwards is proposed as `W₃ W₁₂ᴺ/(x − a′)ᴺ` (products in the function field) or, in
     the principal case, as the relation of the reduction itself, through the argument `ker` of
     `witWK`, which checks it as before.
3. **Hermite systems by checked proposals** (`Mixed/SupFrontK2.lean`): `compDataK ker` solves
   the Hermite system of a component by a proposal of `ker` checked by `solOK`, and is `compData`
   otherwise; `compDataK_spec` is the conclusion of `compData_spec` (through
   `hermiteS_of_solOK`, the proof of `hermiteS_of_linSolve` from the checked identity). a175's
   `solPropose` does not work on these systems: their columns are dependent (`W = c D` is in the
   kernel) and the first relation that `Sup.KerNF.kerNF` finds does not involve the right side.
   `solProposeD` drops the last column of such a relation and asks again.
4. **Front ends** (`Mixed/SupFrontK2.lean`): `superLogDecideR` (`superLogDecideK` with `torsRed`
   and `kerT`; `superLogDecideR_spec`), `superFrontK2`/`superFrontFK2`
   (`superFrontFK2_eq`, `superFrontK2_spec`), `superFrontPtsK2` (`superFrontPtsK2_spec`),
   `superFrontMobFK2` (`superFrontMobFK2_spec`): the statements of a170's `…K` theorems.
   **Coordinates chosen inside**: `superFrontFK3 pre mkc`, `superFrontPtsK3`, `superFrontMobFK3`
   compute the points and the Hermite data once and take the coordinates `mkc (pre res)` from
   the residues `res` of that data; `superFrontPtsK3_eq`, `superFrontMobFK3_eq` say that they are
   the `K2` front ends in those coordinates, hence `superFrontPtsK3_spec`,
   `superFrontMobFK3_spec` for every `pre`, `mkc`. `hypPtsFront`, `hypMobFront`, `supPtsFrontC`,
   `supMobFrontA` use them with `resTU M` (`adaptBasis` on the residues) and `coordsTU M`
   (`coordsOf`): `ptsResiduesZ`/`mobResiduesZ` (roots of the denominator, ordinates, Hermite
   systems, all computed a first time only to choose the basis) are no longer called by these
   four; the statements of their `_spec` and `_specI` theorems are unchanged. The other front
   ends (`supPtsFront`, `supMobFront`, `supPtsFrontA`, the `O` and `H` variants) use the `K2`
   functions.
   A first version passed the coordinates as one function `mk res`: the compiler specializes the
   callee on the instance *term* and evaluates it again at every use of `coord` (`ri087` went
   from 7.5 s to 13.8 s, `resCoords → adaptLat → qSolve` under `zJ` in the profile). With the
   data `pre res` bound by a `let` and the instance `mkc tu` built from it — the shape the front
   ends had before — the basis is computed once.
5. **Display** (`ptsShowCore`): the same oracle (`torsRed`), `compDataK`, and no display of a
   logarithm of a function of degree above 150 (the decision does not need the display).

### Measurements (seconds, Mac mini, 40 s limit; before = the a175–a179 binary)

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| `ri104` `(5x²+3x+2)/((1−x³)^{1/3}(x²−x+1))` | no answer (16 s limit) → **E 17.4** | no answer → **E 14.9** | timeout → **E 15.1** | timeout → **E 15.5** |
| `ri087` `1/((x³−1)(x³+2)^{1/3})` | E 7.0 → 4.8 | E 8.2 → 4.4 | E 5.8 → 4.5 | E 6.7 → 4.5 |
| `ri089` `1/((x³+3x²+3x)(x³+3x²+3x+3)^{1/3})` | E 8.7 → 4.9 | E 8.0 → 4.5 | E 6.1 → 4.6 | E 7.2 → 4.6 |
| `f021` `1/(x y)`, `y³ = −x³+2x²−2x+2` | 13.6 → 6.3 | 12.6 → 6.0 | 10.4 → 6.3 | 12.0 → 6.2 |
| `f470`, `f002` | timeout, unchanged | timeout | timeout | timeout |
| `f480` | timeout | timeout | 1.3 → 1.2 (budget refusal) | timeout |
| `c016`, `r1302` (survey174) | unsupported after 16 s, unchanged | outside the class | timeout | timeout |
| `r1301` | unsupported 3.4 → 2.3 | outside 3.5 → 2.2 | outside 2.1 → 1.8 | outside 2.4 → 1.8 |
| `c020`, `g062` (genus ≥ 2) | no answer, unchanged | no answer | no answer (31.5 → 29.2; 1.3 → 0.7) | timeout |

On 99 further inputs `g(x) (a ± x³)^{±j/3}/q(x)` (`work/cands.txt`, default mode, 20 s): 91 were
decided before and after with the same answers, the sum of their times going from 226.6 s to
139.3 s; four of the eight undecided ones are decided now:
`(3x + 2)/((1 − x³)^{1/3}(x² − x + 1))` elementary in 5.3–5.8 s (not a vector: no independent
check of an "elementary" without its antiderivative) and
`g(x)/((x³ − 2)^{1/3}(x² − 2x + 4))`, `g = x + 1, 2x − 1, x² + 1`, not elementary in 2.5–3.5 s in
the four modes (the three new vectors; independent check `checks/ncheck_cubic2.py`: a divisor of
the residues of orders 4 and 14 modulo primes above 37 and 73).

### What it does not do, and where the time goes now

* **`ri104` is decided but takes 15–17 s**, at the limit of the default mode (16 s) — it can
  fall on either side under load, and it is not a vector. Profile (`--ref`, 13 s of samples
  under `sample`, all in `supMobFrontA → superFrontFK3`): `logMT` 5.4 s (the products `mulB`
  of the logarithm arguments, of degree 51, over the field of degree 6), `logJTKL`/`witWK`
  2.7 s (the exact check `relOK` of the proposed witness and the columns `colsNH`), the rest
  mostly `torsRed` (`redOK`: two exact relations) and `redPropose` (about 2.6 s and 0.8 s in
  the profile of the previous build). Under 5 s
  needs logarithms in *product form* (`Σ cᵢ log wᵢ` with the small functions `W₁₂`, `W₃`,
  `x − a′` instead of the expanded witness of `N Γ`), which changes `superLogDecide`, `logMT`
  and the completeness argument `exact_complete`; not attempted.
* **Principality over `NF M` without exact columns** (TASK item 1) is done for the *positive*
  direction only, and with exact columns of the small size: proposals come from the multimodular
  kernel (`kerNF`), the exact part is `relOK` on `colsNH` at degree `deg Γ + 1` and `n` (the
  reduction) and once at degree `N · deg Γ` in `witWK` (the witness). The negative answers
  still come from the two-prime argument of `torsOracleKH` (now on the reduced divisor, of
  degree `n − 1`).
* **`ri087`/`ri089` 4.4–4.9 s, not under 3 s.** `--ref` profile of `ri087` (3.5 s of samples):
  `NFC.rootsInZ` 1.15 s in `KS.extFieldP` and 1.05 s in `superFrontMobFK3` (the same
  polynomial; before: three times), `superFrontFK3` 1.0 s. Sharing the roots between
  `extFieldP` (which builds the field) and the front end needs the front end to take the roots
  as an argument with a checked-roots hypothesis in `supMobFrontA_spec` and in its users in
  `Kum*`; not done.
* **`f470`, `f002`, `f480`, `c016`, `r1302` undecided.** `f470` (profile, default): 70% of the
  samples in `supPtsFrontC → superLogDecideR → redPropose → colsNH → mulXa → NFC.norm` — the
  exact columns at degree `deg Γ + 1` over the field of the points, for a divisor that the
  lattice basis does not make small; the proposal is computed exactly where a modular proposal
  would do (`KerNF.kerNF` wants exact columns as input). A `redPropose` that builds its columns
  modulo primes and lifts only the relation is the next step. `compDataK` no longer appears in
  that profile above 3% of the samples (profile of the build before the last one; the last
  change does not touch this path).
* **The `--ref` budget** is not extended to these front ends (TASK item 2, last part): `f470`
  and `f002` still run past the limit in `--ref`.
* **`c020`, `g062`** (genus ≥ 2): `redPropose` proposes nothing outside `(n, deg f) = (2, 3)`,
  `(3, 2)`; a181's subject.

<!-- a185: continues notes/speed-gates-notes.md (append after the a180 section) -->
## a185 — order certificates in genus ≥ 2 on superelliptic curves: chains of small principal divisors

Targets: five undecided inputs of survey174 on `yⁿ = f(x)` in genus ≥ 2 (`c002`, `g040`, `g018`,
`c020`, `g062`). All measurements on the Mac mini, one `rtb` process of mine at a time beside
the other agents' builds and benchmarks (load 9–20).

### Where the time went

`c002` `(−2x² + x + 3)(−x⁴ − 2x² − 3x)^{1/3}/(3x + 1)`: genus 3, three poles above `x = −1/3`
over a field of degree 6, residues `b ζᵏ` up to a rational factor, so the two coordinate
divisors are `2P₀ + P₁` and `P₀ + 2P₂` (degree 3) and the answer is "is `P₀ − P₂` torsion?".
It is not, and all four modes spent their time in the order search (`torsSearchK`), which
cannot end: there is no bound on the order. The route that ends it (two reductions, a175) needs
a multiple of the order of the reduced class at two primes. In genus 1 that is the point count
(`ptCount`, checked by Hasse's bound). In genus ≥ 2 `torsDecideH` accepts any hinted `N_p` for
which `prinTestR` holds: a function of `L((N_p deg Γ)∞)` vanishes on `N_p Γ̄`. The orders here
are 4826 (at 43) and 6843 (at 61): the matrix would have 14478 columns and jets of that depth.
So no hint was ever produced in genus ≥ 2 (`ordHint` is gated to genus 1).

### The certificate: a chain

`Mixed/TorsChain.lean`. A certificate at `p` is

* a list `V` of points of the reduced curve with `y ≠ 0`, pairwise distinct, in which the
  points of `Γ̄` come first, in the order of `Γ` (the check compares lists);
* effective divisors `R_k` on `V` (vectors of multiplicities) with, for each, the coefficients
  `cs` of a function of `L((deg R_k)∞)` vanishing on `R_k` — checked by `relOK` on `colsNH`,
  the same matrix as `prinTestR`, but of degree at most `4g`;
* integers `z_k` with `∑ z_k R_k(P) = N · Γ̄(P)` for every `P ∈ V`.

`PrincipalMulN.zcomb`: on one family of points with `y ≠ 0`, if every `e.1` of a list is
principal (`PrincipalMulN … e.1 1`) and `∑ e.2 · e.1 q = N · m q` in `ℤ` for every `q`, then
`PrincipalMulN … m N`. Proof: the product `∏ W_k^{z_k}` in the function field (the witnesses are
non-zero, `zpow`), its orders at the points by `S.ordAt` multiplicativity, at infinity by
`zsum_swap`, elsewhere `0`; then `S.divisor_of_vanish` as in `principalMulN_transfer_iff`.
`chainOK_sound` turns the Boolean check into `PrincipalMulN`, and `prinTestR_of_chain` into the
old test (`principalMulN_iff_test` backwards), so nothing downstream changes:
`torsDecideCh_spec` has the statement of `torsDecideH_spec`, `torsOracleCh_spec` and
`torsOracleKC_spec` are `TorsSpecN` for every proposal, `torsOracleKP_spec` is the statement of
`torsOracleKH_spec` and replaces it in the front ends (`SupMobFront`, `SupMobFrontIota`,
`SupFrontOracleFirst`: 23 occurrences renamed, one import).

The cost of the check is negligible (0–2 ms in every case measured): at most a few hundred
relations with at most `4g + 1` columns.

### The proposal: smooth residual divisors and a walk on labels

`Mixed/TorsChainProp.lean`, namespace `Sup.ChainProp`, untrusted (no theorem; everything it
returns is checked by `chainOK`). All arithmetic on `ℕ` modulo `p`.

* `V`: all `𝔽_p`-points with `y ≠ 0`. Jets of the monomials `xᵃ yʲ` at each point by Hensel
  lifting of `y` (`yjet`).
* `residual A`: the function of least pole order in `L((deg A + g)∞)` vanishing on `A`
  (`KerP.kerModP`); its other zeros `D′` (degree ≤ `g`) are computed by orders at the points of
  `V`; accepted when the orders add up to the pole order, i.e. all zeros are in `V` ("smooth").
  Then `R = A + D′` is principal and `D′ ∼ −A`.
* nodes `(c, D, z)`: `D ∼ cΓ̄`, with `z` the integer vector expressing `D − cΓ̄` on the
  relations. Seeds `A = jΓ̄ + D_c` (label `−(j + c)`, `j ∈ {1,…,8,10,12,15,19,24,30,38,48}` —
  consecutive `j` give labels whose sums coincide, the walk then has nothing new to try), walk
  `A = D_a + D_b (+ D_c)` (label `−(a + b + c)`), half of the draws among the last 16 nodes so
  that the labels grow past the order. A divisor met again with another label, or an empty
  `D′`, gives a multiple of the order; five multiples are combined by Bézout on the `z`.
* three mistakes cost a rebuild each and are worth recording: (i) closing a label after a
  *failed* attempt forbids the other divisors of the same class (`D_a + D_b` and `D_c + D_d`
  with the same sum are different divisors with independent chances) — labels are closed by
  successes only, attempts are remembered by divisor; (ii) dense seeds `j = 1..40` produce
  nodes whose pairwise sums collide, and the walk stalls with 5 nodes; (iii) the certificate
  must list the points of `Γ̄` in the order of `Γ`, since `chainOK` compares
  `chNZ (chDiv V m)` with the reduced `Γ` as lists.
* cost caps (`chainHint`): genus 2 to 5, `gcd(n, deg f) = 1`, `p^g ≤ chainCap = 2·10⁶`, the
  first three checked good primes only, at most `500 + 16√(p^g)` residual divisors per prime,
  at most six rounds of seeds; two certificates, a third when `t > 2`, the pair of smallest `t`.

Measured (standalone harness, Mac): genus 2 `y² = x⁵ − x + 1` at `p ≤ 211`: orders 71–48229 in
2–100 ms; genus 3 (twelve curves/primes below 110): orders up to 389047 in 20–430 ms, 68
certificates out of 74 attempts in the last sweep; genus 4 `y³ = x⁵ + x + 1`: 42 at 19 (30 ms),
147889 at 31 (260 ms), nothing at 37 and 43 (too few smooth divisors: the walk has 2–10 nodes;
failures cost 80–320 ms); genus 6: nothing (hence the gate `g ≤ 5`).

### Results

| input | before (default / --total / --ref / --nocert) | after |
|---|---|---|
| `c002` | no answer 16 s / no answer 16 s / budget refusal 0.5 s / > 25 s | N 1.2–1.3 s in all four (hint 43: 4826, 61: 6843, `t = 1`) |
| `g062` `−1/((x − 2)(2x⁵ − …)^{1/3})` | no answer / no answer / refusal / > 25 s | unchanged |
| `c020` | no answer / no answer / > 25 s / > 25 s | unchanged |
| `g018` | no answer / no answer / refusal / > 25 s | unchanged |
| `g040` | no answer / no answer / > 25 s / > 25 s | unchanged |
| eleven genus-3 siblings (`1/((x − 1)(x⁴ + x + 1)^{1/3})`, …) | no answer / no answer / refusal or > 22 s / > 22 s | N 0.5–3.6 s |
| `1/(x (x⁵ + x + 1)^{1/3})` (genus 4) | no answer / no answer / refusal 18.5 s / > 22 s | N 1.4–3.4 s (19: 42, 31: 147889, `t = 7`) |

### What does not work, and why

* `g062`, `c020` (after the Möbius change of variable), `(x⁵ + x + 1)^{1/3}/(x − 1)`,
  `1/((x − 1)(x⁵ + 2)^{1/3})`: genus 4 over a field of degree 6. A prime is usable only if it
  splits completely in that field *and* passes `goodPrime` (the non-speciality certificate
  needs `g` base points away from `Γ`): for `g062` the only good prime below 160 is 139, for
  the two others 61, 67, 73, …; `p⁴` is then `1.4·10⁷` to `3.7·10⁸`, the walk needs about
  `√(p^g)` smooth divisors with a smoothness probability near `1/g!`, and 61 alone took 1.6–3.2 s
  in the harness with one success out of two. Raising `chainCap` would decide some of them
  and make every failure in genus 4 cost seconds; I kept the cap.
* `1/((x − 1)(x³ + x + 1)^{1/4})`, `(x³ + x + 1)^{1/4}/(x − 1)`: genus 3 but the field
  `ℚ(i, 3^{1/4})` has degree 8 and no good prime below 160 has `p³ ≤ 2·10⁶`.
* `g018` `(2x² + 2x − 1)(3x⁴ − x³ − x² − 3x + 1)^{1/4}`: `n = 4 = deg f`, four places at
  infinity, and the quartic has no rational root, so no Möbius change brings it to the coprime
  model over ℚ; over the field of a root (degree 4, what route 6 uses) the places at infinity
  need `i` and a fourth root, a field of degree 32. Nothing in `SupPrincipalMul` (one place at
  infinity throughout: `PrincipalMulN` is "`sΓ − (s deg Γ)∞` principal") applies.
* `g040`: `(n, deg f) = (4, 6)`, gcd 2, genus 7, and the sextic has no rational root: outside
  the coprime framework as well, and beyond the genus gate.
* The principality witness over the field when the class *is* torsion (part 2 of the task) was
  not touched: no input of the targets reaches it (every class met is non-torsion, `t ≤ 13`,
  and `prinTestKK` on `tΓ` answers at once). A torsion class of large order in genus ≥ 2 would
  still meet the size of `prinTestKK` at `t · deg Γ` columns.

<!-- a186: continues notes/speed-gates-notes.md (append after the a180 section) -->
## a186 — the superelliptic front ends over number fields, second pass: checked relations among the points, logarithms as a sum, the exactness test in division form, roots and Hermite systems by wider proposals

Targets: the "not done" list of a180 (`ri104` 15–17 s, `ri087`/`ri089` 4.4–4.9 s, `f021` 6 s,
`f470`, `f002`, `f480` undecided). All measurements on the Mac mini, one `rtb` process of mine at
a time, four other agents building and benchmarking beside (load 6–28; the machine was 10–20 %
slower during the final measurements than during a180's, so "before" is measured again, back to
back, on the binary of commit 616a78f).

### Two sketches of the task that do not hold as stated

* **"`redPropose` modulo primes, lift only the relation" (item 1) does not decide `f470`.** The
  cost is not in the proposal. On `f470` (`x y/(y + x)`, `y³ = −x³ + 2x² + 3x + 1`; certificate
  on the quotient `n′ = 2`, points over `ℚ[θ]/(θ² − 18θ + 84)`) the residue divisors are
  `[160,0,0,160,1130,0,864,0]` and `[2,0,2,0,0,0,0,0]`. A reduction of the first to one point
  needs a function of `L(2315 ∞)`: the *relation itself* has two thousand coefficients in the
  number field, whose heights grow like the square of the degree, and `relOK` must check it
  exactly; the reduced point `P′` has a height of the same order. Lifting only the relation
  does not make it smaller. What does work is the opposite direction — many relations of very
  small degree, see below — and on `f470` these reduce the divisor only to
  `[0,0,0,0,1130,0,1024,0]`: the two points left are independent of the small relations, and
  "is `1130 P + 1024 Q − 2154 ∞` torsion" on a curve of genus 1 is a question about one point
  `[1130]P + [1024]Q` of astronomical height. Deciding it needs the group law modulo primes
  *with a proof* (injectivity of the reduction on torsion, for points outside the family the
  front end carries); that is a different theorem, not done here.
* **"Do not multiply out the witness of `N Γ`; accept a product form in the completeness of
  `superLogDecide`" (item 2)**: correct, but the *product form of the exactness test* is not
  the fast one. `logMTG` (proved here: `logMTG_eval`, `superLog_soundG`) takes the family
  `W₁, …, W_J` and builds `M = ∏ Wₜ`, `T = … − Σ cₜ Wₜ′ ∏_{s≠t} W_s` with shared prefix and
  suffix products; on `ri104` with 18 relations the product has degree over 60 anyway and the
  test took 13.6 s. The fast form divides instead of multiplying: see "division form" below
  (6 s at that stage, 1.3 s with the relations found modulo primes).

### What changed

1. **The torsion question along integer combinations of principal divisors**
   (`Mixed/SupPrinCongr.lean`). `PrincipalMulN.congrSum`: on one family of points
   `(α_q, β_q)` of `yⁿ = f`, if `λ₁, …, λ_K` are principal (`PrincipalMulN … (λₖ) 1`) and
   `m₃ = m₁ + Σ eₖ λₖ` with `eₖ ∈ ℤ`, then `PrincipalMulN … m₁ N → PrincipalMulN … m₃ N`;
   `principalMulN_congrSum_iff` (both directions, by `−e`); `principalMulN_zero`. Proof: the
   function `W₁ ∏ₖ Wₖ^{N eₖ}` in the function field (negative exponents allowed there) and
   a180's passage from a function with the right orders back to a polynomial witness.
   a180's `PrincipalMulN.transfer` is the case `K = 2`, `e = (−1, 1)`.
2. **Checked relations and decompositions** (`Mixed/SupLogProd.lean`).
   * `relWit f n d α β (λ, cs)` keeps a proposed relation when `relOK (colsNH …) cs` holds and
     returns `(λ, W)`, `W = lsumB cs basis`; `relWit_spec`: `W ≠ 0`, of `y`-degree `< n`, with
     the support bound and the orders `λ` at the points (`RelSpec`), by a166's `relOK_sound_W`.
   * `cmpChk R len mq (r, e)` keeps a proposed decomposition `mq = r + Σ eₖ λₖ` when it holds
     coefficient by coefficient over `ℤ` (lengths included), and is `(mq, [])` otherwise;
     `cmpChk_spec`.
   * `superLogDecideC ker f n ζ tors B B₁ a b G R cd` / `superLogDecideC_spec`: for every list
     `R` of relations with `RelSpec` and every decomposition `cd` of the `mqJ`, the answer is
     correct. The oracle `tors` is asked about the reduced divisors `cdR cd j` only (`torsZ`:
     the zero divisor has order 1 without asking); a `some none` (not torsion) on a reduced
     divisor is `not elementary` by `congrSum` backwards and a175's criterion; when all are
     torsion of orders `Nⱼ`, the witnesses `Wⱼ` of `Nⱼ Γ′ⱼ` (`witJ`, as before but on the
     small divisor) and the relation functions `Wₖ` enter the exactness test with constants
     `cⱼ = bⱼ/(Nⱼ Lⱼ)` and `dₖ = Σⱼ cⱼ Nⱼ eⱼₖ` (`pfC`).
   * `superLogDecideP ker prop …` composes the three with an arbitrary
     `prop : CPoly F → ℕ → List (F × F) → List (List ℕ) → relations × decompositions`;
     **`superLogDecideP_spec`**: the statement of `superLogDecideK_spec`
     (`ans = true ↔ HasElementaryIntegral (integrandE …)` under `TorsSpecN f n tors`), for every
     `prop`.
3. **The exactness test in division form** (`Mixed/SupLogProdMT.lean`,
   `Mixed/SupLogProdComplete.lean`). With `P = ∏ᵢ (x − aᵢ)` (the abscissae of the points), for a
   function `W` whose zeros lie over the `aᵢ` (and at infinity), `D = P f W′/W` is a polynomial
   in `x, y` (`f W′` is the derivation `derivB`, which stays polynomial). `dlogB` proposes it
   (multiply by the conjugates `W(x, ζᵏ y)`, divide by the norm, which is a polynomial in `x`),
   `divOK f n P W D` checks `W D − P · derivB W = 0` after `reduceB`; `divOK_eval`: then
   `P f W′ = D W` in the field. `logMTD f n a G B B₁ c Dv e = ([P], f h_P + P B₁ − Σₜ cₜ Dₜ + …)`
   and `logMTD_eval` identify the right side of the test with `P f` times
   (integrand `− Σ cₜ (Wₜ′/Wₜ − Σᵢ eₜᵢ/(x − aᵢ))`): no product of the `Wₜ` anywhere, the
   unknown `v` is found in the same space `basisN` as before.
   **`superLog_soundD`**: a solution of `exactTest` on `logMTD`, all `divOK` true, every `Wₜ`
   non-zero of `y`-degree `< n` ⇒ `HasElementaryIntegral`. **`exact_completeG`**: for every
   family `c, W, Dv, e, λ` over `Fin J` with `Wₜ` vanishing to order `λₜ` at the points within
   the support bound, `divOK` true, and `resK = Σₜ cₜ (λₜ(q) − eₜ(fibre q))` at every point, if
   the integrand is a Liouville form then `exactTest … (logMTD …) ≠ none`. The proof is the port
   of `exact_complete` (a175) to a family: the difference is a function without residues, the
   pole orders are bounded as before, only the bookkeeping of the logarithmic derivative changes
   (a sum over `t` instead of one factor per coordinate). The decider returns `none` when a
   `divOK` fails (it never does when `dlogB` works; the fall-back keeps the proof independent of
   `dlogB`).
4. **The proposer** (`Mixed/SupRelPropose.lean`, untrusted, `relProposeNF`). Nothing when every
   divisor already has degree at most `2 (deg f + n)`. Otherwise: candidates `λ ≥ 0` of degree
   at most 4 without a full fibre (`enumV`), a quick necessary test modulo the first two primes
   of `redPs` with good reduction (`relQuickNF`: the columns modulo `p`, computed once — the
   first version rebuilt the reduction at every candidate and took 6 s), `ker` and `relOK` on
   the survivors (exact, but at degree ≤ 4); the fibres are relations too. The divisors are
   then reduced greedily (`descend`: subtract or add the relation that lowers a convex cost,
   normalize modulo fibres), and a second phase tries multiples `k v` (`k deg v ≤ 24`) of the
   primitive part of what is left. A class `RelProposer F` (low-priority default: no proposal)
   carries the proposer to `superLogDecideR` without changing the signature of any front end.
   On `ri104` (`supMob`, field of degree 6, 14 points after the Möbius change, components of
   degree 64, 2, 64): 18 relations — collinear triples, `2P + 2Q`, `3P₃`, `6P₅`, `6P₆`, `6P₉`,
   fibres — reduce the components to `0`, one point of order 3, `0`; `superLogDecideP` takes
   1.3 s where `superLogDecideR` took 12 s.
   **Three guards, added after the first benchmark run.** That run (default and `--total`,
   5800 vectors) had no wrong answer but lost a180's three vectors
   `g/((x³ − 2)^{1/3}(x² − 2x + 4))`, `g = x + 1, 2x − 1, x² + 1` (N in 2.5–3.4 s before; 16 s,
   two of them without answer): on their divisors (degree 24 on 12 points) the proposer tested
   hundreds of candidates exactly, to gain a reduction from degree 24 to 20. Now (a) no
   proposal without a test modulo a prime, (b) at most 80 exact tests, (c) the relations are
   used only when they make *every* divisor small (degree at most `2 (deg f + n)`); otherwise
   `superLogDecideR` is a180's path unchanged. The three vectors are back at 2.9–3.6 s.
5. **`superLogDecideR`** (`Mixed/SupFrontK2.lean`): `superLogDecideP` with the proposer of the
   class, a180's `torsRed`/`redTable`/`kerT` on what is left (the table only when there is no
   proposal); `superLogDecideR_spec` has the same statement and is proved from
   `superLogDecideP_spec` and `torsRed_spec`. **Gate `divCap = 1200`**: no answer when a divisor
   to hand to the oracle (reduced, if there are relations) has degree above 1200 — every
   principality test would then be a linear system with over a thousand unknowns over the
   field. This is the only place where an input could lose an answer; none of the 5800 vectors
   does (benchmarks below).
6. **The Hermite systems on all the primes** (`Mixed/KerNFWide.lean`, untrusted). `kerNF` lifts
   a relation from at most 32 primes of 31 bits. After a quotient and a Möbius change the
   Hermite system of `compDataK` can have a solution beyond 990 bits (`f470`, certificate
   `hypMob` over a field of degree 4: 49 columns, 36 rows, coefficients of 40 digits): the
   proposal failed in 0.3 s and the exact elimination `compData → linSolve` took 20 s.
   `kerNFn np` is the same loop on `np` primes, `kerNFw` on all 98; `kerW ker` (the first
   proposal, then `RelProposer.kerW`) feeds `compDataK` in `superFrontK2`, `superFrontFK2`,
   `superFrontFK3` and in the untrusted residue and display functions: 0.4 s on that system.
   The statements (`compDataK_spec` holds for every kernel) do not change.
7. **Roots over the number field** (`Mixed/NFRootsKer.lean`, untrusted; `Sup.nfRoots`,
   `nfSqrt`, `nfNth` in `Algebraic/SupMobFront.lean` call it). `NFC.rootsInZ` reads the root
   belonging to a factor `Mz` of the norm from `gcd(g, Mz(X − sθ))`, a Euclidean algorithm over
   `ℚ[θ]/(M)` with rational coefficient growth: 65 % of `ri087` (profile of the first build of
   this pass: 1306 of 3452 samples in `supMobFrontA`, 926 in `KS.extFieldP`, both under
   `rootsFromNZ → egcdAux`). `rootsFromNK` reads `X − α` from the first relation among
   `g Xⁱ, h Xʲ` truncated below degree 2 (one call of `kerNF`), keeps `α` when
   `g(α) = 0 = h(α)`, and uses the gcd for that factor otherwise. **A first version without the
   fall-back lost a root** when the kernel gave no proposal (seven roots found as six on
   `(2x² − x + 5)/((x³ − 2)^{1/3}(x² − 2x + 4))`: a decided input, 2.8 s, went undecided); it
   was caught on the candidate inputs before any benchmark, and the fall-back makes the list
   contain every root of `rootsInZ`. Measured on 14 inputs: the same sets of roots, 160–570 ms
   instead of 280–1240 ms where the field has degree 6 and the polynomial 6–9 roots, no gain
   where the roots are few and the norm is the cost.
8. **Display** (`ptsShowCore`): when there are relations, the logarithms printed are those of
   the decision, `cₜ log(Wₜ/∏(x − aᵢ)^{eₜᵢ})`, with `v` from `exactSolK` on `logMTD`. On
   `ri104` the antiderivative is printed for the first time (twelve logarithms, constants in
   `ℚ(g)`, `g⁶ + 3g⁵ + 6g⁴ + 3g³ + 9g + 9 = 0`), but only by `--no-limit`: the display
   recomputes the roots, the Hermite data and the proposal (about 5 s) and the default mode
   allows 4 s after the decision.

### Measurements (seconds, Mac mini, 40 s limit; before = binary of 616a78f, after = the build before the proposer guards; back to back, load 6–12)

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| `ri104` `(5x²+3x+2)/((1−x³)^{1/3}(x²−x+1))` | no answer at the 16 s limit → **E 4.07** | no answer (16 s) → **E 4.07** | E 17.90 → **3.56** | E 15.80 → **3.21** |
| `ri087` `1/((x³−1)(x³+2)^{1/3})` | E 5.49 → 4.15 | E 5.72 → 4.14 | E 5.01 → 4.04 | E 4.62 → 3.28 |
| `ri089` `1/((x³+3x²+3x)(x³+3x²+3x+3)^{1/3})` | E 6.06 → 4.35 | E 6.17 → 4.47 | E 5.74 → 3.97 | E 4.81 → 3.34 |
| `f021` `1/(x y)`, `y³ = −x³+2x²−2x+2` | N 7.67 → 7.17 | N 7.36 → 7.75 | N 7.69 → 7.58 | N 6.37 → 6.33 |
| `f470` | timeout, unchanged | timeout | timeout → **budget refusal 26.5** | timeout |
| `f480` | timeout | timeout | budget refusal 1.41 → 1.52 | timeout |
| `f002` | timeout | timeout | timeout | timeout |

The final build (with the three guards of the proposer; load 5, not back to back — the main copy
had been rebuilt from a later commit by then): `ri104` 4.06/4.06/2.89/3.14, `ri087`
4.07/4.06/3.01/3.24, `ri089` 4.06/4.06/3.24/3.53, `f021` 6.54/6.41/6.14/6.16 in the four modes
(default, `--total`, `--ref`, `--nocert`), `f470 --ref` budget refusal in 22.9 s, `f480 --ref`
refusal in 1.25 s, the other entries timeouts as above.

(On the quieter machine of the first measurements the binary of 616a78f gave `ri104` E in
15.0/16.1/14.7/15.3 s, `ri087` 4.45/4.55/4.44/4.40, `ri089` 4.61/4.81/4.53/4.60, `f021`
6.03/6.11/6.48/6.11: the "before" column above is 10–20 % slower than that, and so is the
"after" column.) In the default and `--total` modes the answers `E` of `ri104`, `ri087`, `ri089`
are printed at 4.06–4.5 s because the search for a displayed antiderivative is abandoned 4 s
after the start; the decision itself is the `--ref`/`--nocert` time (2.9–3.5 s).

Further inputs of the same families (default mode, before → after): `1/((x³+1)(x³+3)^{1/3})`
E 4.97 → 4.07, `1/((x³−8)(x³+1)^{1/3})` E 5.12 → 4.09, `1/((x³+8)(x³−1)^{1/3})` E 5.57 → 4.14
(`--nocert`: 4.15 → 2.97, 4.42 → 2.98, 4.47 → 3.10); `1/((x³−3)(x³+5)^{1/3})` E 5.6 → 5.4;
`g/((x³−2)^{1/3}(x²−2x+4))` for `g = x, 1, 2x²−x+5`: N 1.9, 1.9, 2.9 → 1.9, 1.5, 2.3;
`g/((1−x³)^{1/3}(x²−x+1))` for `g = 1, x`: E 4.1, 3.8 → 3.0, 3.2. Still without answer in 16 s,
before and after: `1/((x³−2)(x³+1)^{1/3})`, `1/((x³−2)(x³+3)^{1/3})` (10–12 s in the root
finder alone: the norm has one factor of high degree), `(2x+3)/…`, `(3x+7)/((x³−2)^{1/3}(x²−2x+4))`.

### What it does not do, and where the time goes now

* **`ri087`/`ri089`: 3.0–3.5 s for the decision, at the 3 s goal but not under it; 4.06 s in the
  default mode.**
  Profile of `ri087` (`--nocert`, 2465 samples): `supMobFrontA` 1656 — `nfRoots → rootsInK`
  765 (`kerNF` 297, `normPoly → lagr` 272), `superFrontFK3` 715 (`superLogDecideR` 505) — and
  `KS.frontStages → extFieldP → nfRoots` 528 on the same polynomial. **The roots are still
  computed twice** (item 3 of the task): sharing them means that `extFieldP` hands its roots to
  the front end through the certificate, i.e. a new constructor argument in
  `Mixed/KumCert.lean`/`KumSearch.lean` and `…A2` variants of the front ends with checked-roots
  hypotheses; those files are outside the set this pass could edit (a185 works beside them),
  so only the root finder itself was made cheaper. In the default mode the floor is the 4 s
  allowed to the display.
* **`f021` unchanged (6.3–7.8 s).** Profile (`--nocert`, 5688 samples): the time is spread over
  the certificates of the quotient curves — `KumCert.run → quotCheckT → zeroE → comp0` about
  1000, `KumCert.innerOK` 574, `kumData/kumRaw` 310, two `hypMobFront` (1001 and 845, of which
  `compData → linSolveF` 690: the Hermite proposal fails there even on 98 primes),
  `supPtsFrontC` 452 (`superLogDecideR` 302). Nothing in it is the logarithmic part.
* **`f470` undecided** (see the first section). `--ref`: 46.7 s after the gate alone, 26.5 s
  with the wide kernel (22.9 s on the quieter machine at the end); profile of the remaining time (18861 samples): `hypMobFront` 3320, the
  rest in the certificate search itself (`kumData`, `PE.canon`, `sqrtRootField → irredQF`,
  `quotCheckT`, and a second `uSearch` of 2091 samples that `a161Decide` runs to find the front
  end to name in the refusal) — over the 20 s of the benchmark limit, but `f470` is not a
  vector.
* **`f002` undecided and outside the budget** (item 4): its route is `Uni.orD → uDecideQ4E →
  certRNPE → kumSupPtsE → supPtsE → superFrontPtsG → superLogDecideG → torsSearch → colsNH`
  (`Mixed/ConstPieceE.lean`, `Mixed/OneRad.lean`; all 8580 samples of a 10 s profile are in
  `colsNH → rowsAuxTR → mulXa → NFC.norm`). That decider runs before the certificate search and
  does not go through `a161Run`; budgeting it means a capped copy of `kumSupPtsE` and of its
  callers in files this pass did not edit.
* **`f480` undecided** (default; `--ref` refuses at once: field of degree 12 > `dcap`). Its
  divisors are small (`[0,0,0,0,0,0,1,1,4]`, `[0,3,3,0,…]`, `[0,0,0,4,1,1,0,0,0]`, no relation
  proposed); the time is the order search of `torsRed → torsSearchK → prinK → colsNH` over the
  field of degree 12, and in `superLogDecideP` the multiplicities `mqJL` are recomputed at
  every use (1400 of 8600 samples; a `List.ofFn` at the top would remove that part).
* **The display of `ri104` in the default mode** (5 s, limit 4 s).
* **`divCap`** is a constant, not a cost estimate: a divisor of degree 1100 is still tried.

## a192 — genus-1 superelliptic integrals over number fields, third pass: non-torsion by the group law modulo primes, with a proof

Targets: a186's "not done" (`f470`, `f480`, `f002` undecided; `ri104`, `ri087`/`ri089`, `f021`,
four inputs without answer in 16 s). Mac mini, load 15–18 during all measurements (five other
agents benchmarking); single measurements vary by ±1.5 s, so the small targets were measured
back to back against the main binary.

### Why the genus-1 oracle did not finish on `f470`

a186 reduced the residue divisor of `f470` (`x y/(y + x)`, `y³ = −x³ + 2x² + 3x + 1`) to
`1130 P + 1024 Q` by small relations. The chain oracle (`torsDecideCh`/`torsOracleKH`) bounds a
torsion order by `t = gcd(N_p p^e, N_q q^e)` correctly and cheaply, but then *decides* with one
exact test `prinTestKK` of `t Γ` over the number field: `t · deg Γ` unknowns, i.e. a column
space of `L(2314 t ∞)` that is never even written down. The missing piece is not a better
order, it is a last test that never leaves the finite field.

### The certificate (`Mixed/TorsNeg.lean`, proved)

* `chainNegOK` / `chainNegOK_sound`: on a family `V` of points, relations `R_k` checked
  principal (small columns), `Σ z_k R_k + D = N m` pointwise, and `D` (one point, in practice)
  not principal by the exact test on `D` alone ⇒ `N m` not principal (`PrincipalMulN.congrSum`
  backwards).
* `NegRed.principal_reduce`: over `ℤ_p`, a principal `N`-multiple with integral points reduces
  to a principal multiple modulo `p` (normalising the function: `exists_lift_bivar`,
  `exists_normalize`); with `RedValid` this is `not_principal_of_chainNeg`.
* `torsDecideNT_spec`: chains at `p ≠ q` (a185's `chainTestR`) and a negative chain at `ℓ` for
  `t = gcd(N_p p^(N_p+N_q), N_q q^(N_p+N_q))` ⇒ no multiple of `Γ` is principal (`some none`).
  `torsOracleNT_spec`: `TorsSpecN` for every hint.

### The proposal (`Mixed/TorsNegProp.lean`, untrusted)

Genus 1 only (`(n, deg f) = (2, 3)` or `(3, 2)`): on the reduced curve every class is a point
or `0`; `addNeg` finds the third zero of the function of least pole order through two points
(`ChainProp.residual`), one relation of degree ≤ 3 per step; `smul` doubles and adds;
`certPos` gives the order from `#E(𝔽_p)` (`OrdHint.ptCount`) divided by its prime factors;
`certNeg` the point `t Γ̄ ≠ 0`. `negHint` takes the first four good primes below 1000, the pair
with smallest `t`, and the first prime where `t Γ̄ ≠ 0`. `torsBigNF`: instance of the new
class `TorsBig` (`Mixed/TorsBig.lean`) over `NF M`.

### Wiring

* `superLogDecideR` (`Mixed/SupFrontK2.lean`): `TorsBig.tors` is asked first about the residue
  divisors (reduced when relations are proposed), stopping at the first non-torsion one
  (`bigTblUntil`); if one is not torsion, `superLogDecidePM` with that table decides
  (`tblOnly_spec`); otherwise the old path, with `torsSel divCap` (the big oracle above
  `divCap`, the old one below; `torsSel_spec'`). `superLogDecideC` (`Mixed/SupLogProd.lean`)
  now returns `some false` when one component is not torsion even if another has no answer
  (the two `if`s swapped; proof unchanged up to the names of the cases).
* Memoisation (`f480`): `mqJL` recomputed every residue `resK` and its coordinate for every
  component, point and term of `negJL`, twice (in `superLogDecideR` and again in
  `superLogDecideP`). `coordTbl` (one table `i, k, j`), `denT`/`mqT` (the same formulas on a
  table), `mqsM`, **`mqsM_eq`** (equal to the old list), `superLogDecidePM` (multiplicities
  given), **`superLogDecidePM_eq`**. `f480` default 7.7–9.9 s → 4.8 s.
* `supPtsE` (`Mixed/ConstPieceE.lean`, the cubic model over the field of the poles, route of
  `f002`): `torsOr (torsNegNF …)` before `torsSearch`; `supPtsE_spec` unchanged.

### Results (s; before = main binary bbbcca3, after = clone, same load)

| target | default | --total | --ref | --nocert |
|---|---|---|---|---|
| f470 | >30 → 7.3–7.5 N | >30 → 9.0 N | 22.5 refusal → 7.1–8.8 N | >30 → 7.2–8.6 N |
| f480 | >30 → 4.8 N | >30 → 4.5 N | 1.2 refusal → 1.5–2.2 refusal | >30 → 5.5 N |
| f002 | >30 → 6.7–7.7 N | >30 → 6.8 N | >30 → 6.7 N | >30 → 6.8 N |
| ri104 | 4.1–4.3 → 4.1–5.8 (noise) | 4.1 → 5.2 | 3.1 → 4.2 | 3.0 → 4.4 |
| ri087/ri089 | 4.1–5.8 both, unchanged | | | |
| f021 | 6.0–8.6 both, unchanged | | | |
| x1–x4 | no answer in 16 s, unchanged | | | |

(ri/f021 rows: the "before" column of the first back-to-back pair at load 16 was 4.34/4.60/4.56/8.64,
"after" 4.14/6.81/5.19/9.27, second pair 4.10/5.09/5.83/8.57 vs 5.84/5.00/4.99/8.25: no
systematic difference.)

### What remains (profiles, sampling)

* `f470` (7 s): two thirds in `KS.kumCertsT` / `comp0` / `KumCert.innerOK` (the quotient-curve
  certificates of the Kummer front end, `PE_canon`, `quotCheckT`), not in the torsion part
  (`torsOracleNT` < 5 %). This is item 3 (shared `nfRoots`) territory.
* `f002` (7 s): the largest share in `DegCert.powModAux` (degree certificates of the factor
  search of `PF.buildField`/`rootsAll`), then `nullSearch`/`linSolve` of `superFrontNF`
  (another route run first), then `superLogDecideG` with `torsNegNF` (`firstGood` ~ 1/6).
* `f480 --ref`: the budgeted search refuses ("order search not run: degree over 10") before the
  front end in which `TorsBig` is used; the default mode decides.

(Merge note: the f480 vector `1/(x + 1)/(y + x) where y**3 = -3*x**3 - 2*x**2 - 1` is kept out of tests/integrals.txt because `--ref` refuses it before the deciding code; it is N in the other three modes.)

## a191 — orders of Jacobians from character sums (directed chains in genus 4); radical curves twisted by their leading coefficient

Targets (survey174, no answer in any mode at bbbcca3): `g018`
`(2x² + 2x − 1)(3x⁴ − x³ − x² − 3x + 1)^{1/4}`, `g040`
`(3 − 2x)/((−2x² − 2x + 1)(3x⁶ − 2x⁵ + 3x⁴ − 3x² + 3x − 2)^{1/4})`, `g062`
`−1/((x − 2)(2x⁵ − x⁴ − x³ + x² − 3x − 2)^{1/3})`, `c020`
`(−x² − 2x − 3)(−x⁶ − x⁵ + 3x⁴ + x³ + 3x² + 3x − 2)^{1/3}/(3x − 1)`. Measurements on the Mac
mini beside five other agents (load 10–28).

### Genus 4: the order first, then a directed chain (`g062`, `c020`)

a185's walk finds a multiple of the order of `[Γ̄]` in `Jac(𝔽_p)` by a collision among labelled
smooth divisors: `√(p^g)` of them. In genus 4 over the field of the points (`ℚ(∛36, ζ₃)` for
`g062`) the first primes where the points are rational are 139 and 163, `p⁴ ≈ 4·10⁸`: out of the
cap, and the hint was never produced. What `chainTestR` needs is only *some* multiple `N` and an
integer combination of small checked relations equal to `NΓ̄`; the group order is such a multiple
and costs almost nothing on a superelliptic curve:

* `L(T) = ∏_χ L_χ(T)` over the non-trivial characters of order dividing `n`; each `L_χ` has
  degree `D = deg f − 1`, its first two coefficients come from the character
  sums `S₁ = ∑_{𝔽_p} χ(f(x))`, `S₂ = ∑_{𝔽_{p²}} χ(N f(x))` (`p²/2` evaluations, conjugates
  together; `c₂ = (S₁² + S₂)/2`), and the others from the functional equation `c_{D−k} = c_D conj(c_k)/pᵏ` with `c_D`
  an element of norm `p^D` of `ℤ[ω]` or `ℤ[i]` (all `D + 1` factorizations times units tried;
  only those making every `c_{D−k}` integral and consistent with `c₁, c₂` survive). For `D ≤ 5`
  three coefficients determine the rest; usually one candidate for `#Jac = ∏ L_χ(1)` survives,
  a few dozen when `S₁ = 0`. Nothing here is trusted: a wrong candidate only fails the test.
* The chain: the fibres of `x` through the points of `Γ̄` are rational (`n` points each, their
  sum is the divisor of `x − x_φ` plus `n∞`), so any integer vector on these points is a
  divisor of known class after adding fibres. Node `i` is a smooth divisor
  `D_i ∼ c_iΓ̄ + δ_i + (fibres)`, `δ_i` small; a step looks for a smooth residual of `2D_i + E`,
  `E` the normalization of `jΓ̄ − 2δ_i − δ` over small `δ` and `j ≤ 5`: `c_{i+1} = −(2c_i + j)`.
  `log₂ N` steps of about `g!` attempts. For a target `T` the digits `m_i ≥ 0` of a greedy
  expansion give a divisor `A_T` of class `TΓ̄`: one kernel decides `TΓ̄ ∼ 0`. Each candidate `N`
  is tested, then divided by its prime factors while the test holds.
* Measured (harness, Mac, loaded): `g062` at 139/163: `N = 16120933`, `4732686`, `t = 1`,
  proposal 316 ms for two primes; `y³ = x⁵ + x + 1`: 320 ms; `c002`: 59 ms (the walk took
  similar times there). Worst case when the chain cannot advance: `zetaAtt = 20000` residuals per
  prime, at most 4 primes plus a third certificate; at `p = 409` (genus 4) 3000 residuals take
  0.44 s, so the bound is about 3 s per prime. Not tightened (successful runs at `p ≈ 400` need
  more than 3000).
* `t = gcd(N_p p^e, N_q q^e)` with `e = N_p + N_q` and `N ≈ 10⁷` has `10⁸`-bit powers:
  `gcd_mul_pow_trunc` (`p ∤ N_q` beyond `p^k > N_q`) proves the exponent can be cut at
  `⌊log₂ max⌋ + 1`; `torsDecideChF_eq`: the decision with `tFast` is `torsDecideCh`.

Results: `g062` N in 1.2–1.6 s, `c020` N in 4–5 s, all four modes (before: no answer in 16 s /
refused by the budget in `--ref` / > 25 s in `--nocert`). `c020` has `gcd(3, 6) = 3` but a
cube leading coefficient: the Möbius front end moves a root of `f` to infinity (quintic model,
one place at infinity) and the new oracle decides on that model.

Placement: `torsOracleKP` (the oracle `SupMobFront` imports) moved from `TorsChainProp` to
`TorsChainZeta` (it needs `chainHintZ`), the import of `SupMobFront` changed accordingly; the
statement of `torsOracleKP_spec` is unchanged.

### Several places at infinity: the twist (`g018`)

Sketch (b) of the task, moving a root `a` of `p` to infinity, works for `n = deg p`
(`deg p̃ = deg p − 1` prime to `n`) — that is what `supMobFrontA` already does — but the poles
of `g018` are the four places at infinity, which become the points above `u = 0` with ordinates
`lc^{1/n} iᵏ`: the field must contain `3^{1/4}`, `i` and `a` (degree 32 per a185). The fix is
not in the curve machinery: `y₁ = κy`, `κⁿ = lcⁿ⁻¹`, satisfies `y₁ⁿ = lcⁿ⁻¹ p(x)`, leading
coefficient `lcⁿ`, ordinates `lc · ζᵏ`; an integrand homogeneous of weight `w` in `y` becomes
`κ^{−w}` times the same expression in `y₁`. Proof (`rawSoundN_twist`, for any decider `R`): the
realization is pushed into a finite extension whose constants contain a root `κ` of the checked
irreducible factor of `Xⁿ − lam` (`MTower.exists_nf`, same integrability), `(x, κy)` generates the
same field and realizes the twisted curve, and a nonzero constant factor does not change
elementary integrability (`hei_const_mul_iff`). With the field of `i` and a root of `p` (degree
8) the existing Möbius front end decides `g018` ("not elementary": `∞₀ − ∞₂` is not torsion;
independently, orders 22298 at 109 and 18793 at 193, `t = 1`). Gate (in `rtb`, checked before the field search of `twInfo`): `n ∈ {3, 4}` (for `n = 5`,
`1/x³ (2x⁵ − 1)^{1/5}` spent over 20 s in the search for the field of `ζ₅` and a root, degree
20, when the gate was after it); before the chain only when
the radicand has at least three terms (the binomials `a xᵈ + b` are read by a substitution in
0.1 s and kept that way; the twist runs after the chain for them).

### `g040`: not done

`y⁴ = f`, `deg f = 6`: two places at infinity, ramified (`e = 2`), ordinates `±√3` up to the
twist; `f(−1) = 0`, but `x = −1 + 1/u` gives `(y u²)⁴ = u² f̃(u)`, a radicand with a double
factor at `u = 0` (the two places at infinity are the two points of the normalization there).
Everything in `PrincipalMulN`/`chainOK_sound` assumes a squarefree radicand with
`gcd(n, deg) = 1`; with a multiplicity the functions `L(m∞)` have another basis (`yʲ/uᵏ` with
`k ≤ ⌊2j/4⌋`) and the jets at `u = 0` need the Puiseux branch `v ~ u^{1/2}`. Sketch (a)
(valuations at the places from the expansion in `1/x`, the predicate generalized to supports at
infinity) is the right statement but a new divisor calculus. The genus is 7, beyond the
character-sum proposal too (`deg f ≤ 6`, `gcd = 1`).
