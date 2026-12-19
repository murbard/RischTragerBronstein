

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
