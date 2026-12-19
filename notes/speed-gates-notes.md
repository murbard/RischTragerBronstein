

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
