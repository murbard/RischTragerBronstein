# One radical of a polynomial with random coefficients: why it was slow, what is fast now (a124)

Family: `R(x) ⁿ√P(x)`, `n = 2, 3`, `3 ≤ deg P ≤ 6`, rational coefficients, `R` rational with few
or no poles. a120's survey: 11/35 unanswered at degree 4, 7/19 at degree 5, 7/14 at degree 6.

## Causes (profiled with `sample`, then each decider timed alone with a scratch `diag` executable)

1. **Square root of a quartic whose leading coefficient is not a square** (`√(−2x⁴ + 2x + 3)`,
   `√(6x⁴ + …)`): the residues of a pole-free integrand sit at the two places at infinity, defined
   over `ℚ(√lc)`. a83's cubic model (`Q4.quartProp`) needs a rational point (square `lc`, a small
   rational root, or a small `x₀` with `P(x₀)` a square); without one every quartic route refused,
   and `uDecideS`'s search fell to `hypMobFront`: a branch point moved to infinity over the
   degree-4 field of a root of `P`, `torsSearch → supPrincipalC → colsNF/branchesN` there
   (minutes; the leading coefficient alone was not the cause: `√(2x⁴ + x + 1)` has the point
   `x₀ = 0`). The constant-curve deciders (a83 … a118, built for `∫ g(eˣ) = ∫ g(v)/v dv`) are
   stated for every expression in `x` (`UOK`), but the CLI reached them only through `uDecideE0G`
   (an exponential required) or `PE.constPiece?` (exponentials required).
2. **Square root of a sextic without a rational root** (genus 2): the residue of a pole-free
   integrand is at `∞₊ − ∞₋`; a116's quintic model needs a rational root, and a118's model at an
   irrational root certifies only *finite* pole orbits (the infinity residues are killed by its
   trace functional). Nothing else short of the degree-6 root field.
3. **Cube root of a cubic** (genus 1, three places at infinity over `ℚ(ζ₃, ∛lc)`): only the
   Möbius front end at a branch point over the root field and the torsion search there
   (`∛(2x³ + x + 1)` > 300 s; even with a rational root, 10 s+).
4. Odd degree with a rational pole (`1/((x − 4)√(quintic))`): `uDecideS`'s torsion oracle;
   a109/a111's Mumford pairs (`uDecideSQ6Mu`) answer in milliseconds.

## Routes (all `UOK`, chained by `orD`; `uDecideOR_spec` in the shape of `uDecideS_spec`)

* `OneRadKap.lean`: **`kapNRun_ok`** — a88's twist `ⁿ√a = ⁿ√κ ⁿ√(a/κ)` for every index `n`
  (`kapN_core`: the realization extended by a root of `Xⁿ − κ`, `e = c γʲ ê` checked in normal
  forms). With `κ = lc` the points at infinity of the twist are rational.
* `OneRadCube.lean`: **`cubeRunW_ok`** — a cube root of a cubic projected from a rational point
  `(x₀, c)` (infinity when `lc = c³`, a rational root, or `P(x₀) = c³`) onto `W² = Δ(s)`
  (`s = (y − c)/(x − x₀)`, `W = 2A(s)T + B(s)`), then a83's cubic model from the known rational
  point `(s₀, B(s₀))` of that quartic (`quartAtRun_ok`), each step checked by `biratRun`'s zero
  tests; **`revRun_ok`** — `u = 1/(x − x₀)`, `w = y u^{d/2}`: the points at infinity of an even
  radicand become a pole orbit above `u = 0`.
* `OneRad.lean`: `uDecideOR` by family (`OneRad.info`, an untrusted gate):
  * odd degree: `uDecideSG` (residue-free) → `uDecideSQ6Mu` (Mumford pairs, N) → `uDecideSHE`
    (full decision over the field of the poles);
  * quartic: `SG` → `SQ6Mu` → twist + `SQ6Mu` → `uDecideQ4E` (a83 + full decision) → twist +
    `Q4E`;
  * sextic: `SG` → `SQ6Mu` → twist + `SQ6Mu` → `uDecideS6X` (rational root) → twist + `S6X` →
    `uDecideSHMob` → twist + `SHMob` → `revAny uDecideSHMob` (`x₀ ∈ {0, ±1, ±2}`);
  * a square factor `q² s` (`deg s ≥ 3`): `rnRunD_ok` (`uDecideRN`'s check with any decider),
    then the odd / quartic chains;
  * cube root of a cubic, no pole outside infinity (`OneRad.invFree`): `SG` → `cubeRunW SHE` →
    twist by `∛lc` + `cubeRunW SHE`; other cube roots: `SG` only.
* Hook: `CLI/Parse.lean`, `refTextE`, just before the final `uDecideS` (all earlier, cheaper routes
  keep their answers and times; the default and strict modes get the answer through `refOr`).

## What remains slow (reason)

* **Cube roots of sextics** (genus 4, three places at infinity, `n = 3` targets): `biratRun` only
  maps to square roots, and no `n = 3` decider handles places at infinity over `ℚ(ζ₃, ∛lc)`;
  14 of the 28 remaining grid failures.
* **Poles over quadratic fields** (`3/((x² + 3x − 1)√(quintic))`, a120 #1159, #1166, #1194; cube
  roots #1160, #1167, #1177, #1209, #1215): `uDecideSHE`'s field of poles and ordinates has
  degree 8 and its oracle does not end; `SQ6Mu` / `SHMob` need the residues on one line.
* **A square factor in a sextic with poles** (`√((x+1)² q₄(x))` with poles, grid g258/g259): the
  normalized integrand has poles at the root of the square factor; the old route answers in 6–10 s.
* **E answers through a torsion divisor at infinity** on sextics are not produced by the new
  sextic chain (`SHMob` is N-only); only random-coefficient inputs (non-torsion) are fast.

## Measurements (Mac, rtb md5 05d842db…, shared load)

* Grid + a120 + task inputs (291): slow (no answer or > 5 s) `--ref` 99 → 27, default 97 → 24;
  no answer changed, no wrong answer (table: `before-after.md`).
* Benchmarks, 3123 vectors: default ok 3123 (1867.6 s, slowest 8.56 s), `--total` ok 3123
  (2003.3 s), `--ref` ok 3123 (1162.0 s), `--nocert` (60 s) ok 3123 (1105.6 s); wrong 0, timeout 0;
  no status change against the reference tree's baselines; the vectors slower by > 0.5 s re-timed
  back to back with the old binary are load noise (same times ± 0.1 s).
* 65 new vectors (18 E, 47 N): ok 65 in the four modes; slowest default 4.06 s, `--total` 4.07 s,
  `--ref`/`--nocert` 9.0 s (`(-3x³ + x² + 5x + 3)^(-2/3)`: the twisted cube route, 2–5 s unloaded;
  the default mode answers these in 0.5 s through the integrator).
