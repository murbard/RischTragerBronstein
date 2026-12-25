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


## a128: the residues at infinity computed; poles one at a time; what remains

Grid: 226 random integrands `R(x) ⁿ√P(x)` (`n = 2, 3`, `deg P = 3 … 6`, coefficients in
`[−5, 5]`, `P` irreducible or a product of two factors, `R ∈ {1, x, x², x + c}` times no pole, a
rational pole or `c/(x² + bx + c)` with irrational roots; one derivative `(S ⁿ√P^k)′` per cell;
seed 128, `a128/grid/gen.py`). a124's own grid was lost with `/tmp`; this one is not modelled on
it and has many more poles.

### What was done

1. **Residues at infinity when `n ∣ j deg P`** (`SupInfRes.lean`, `SupInfFront.lean`).
   `super_decides_gen` used `n ∤ j deg P` only to make the residues of `R yʲ/P` at the places at
   infinity vanish (`res_inf_zero`: the coefficient sits off the lattice `nℤ` of the dilated
   series). When `n ∣ d j` (`d = deg P`, `q = dj/n`), the same computation gives the residue along
   the twist `c` as `−n cʲ λʲ [t^{q+1+deg R−d}] (rev R · (rev P)⁻¹ · Vʲ)`, `V = W/λ`,
   `Vⁿ = rev P/lc P`, `V(0) = 1` (`res_inf_cert`). `infCheckQ` proposes `U ≈ (rev P)⁻¹` and `V`
   modulo `Xᴹ` (`M = q + 2 + deg R − d`), checks `rev P · U ≡ 1`, `lc · Vⁿ ≡ rev P`, `V(0) = 1`
   and the vanishing of the coefficient over `ℚ` (`infCheckQ_sound` → `InfOK`); `InfOK` maps to
   any field (`res_inf_zero_of`) and replaces the hypothesis in copies of `super_decides_gen` /
   `_pow_gen` (`super_decides_genR`, `super_decides_pow_genR`; the rest of the proof is
   unchanged). `uDecideSGR` contains `uDecideSG` (`InfOK` holds when `n ∤ dj`).
   Decided: holomorphic differentials (`y⁻¹ dx`, `y⁻² dx`, `x y⁻² dx`, `x² y⁻² dx` on
   `y³ = sextic`; `y⁻² dx` on `y³ = cubic`; `dx/y`, `x dx/y` on `y² = sextic`) and exact
   derivatives, in 1–3 ms of the decider (0.1 s for the tool).
2. **Poles over a quadratic field, square root of odd degree** (`OneRadX.lean`): a124's `odd2D`
   ends with `uDecideSHE`, whose field of the poles and ordinates has degree 8 (it refuses after
   ~1 s, and `uDecideS` then runs for minutes). a105's `uDecideSHP` (one pole at a time over the
   field of that point, degree ≤ 8, certificate prime) answers in 0.05–2 s; a96's
   `uDecideSHNFast` is the fallback (0.7–1.5 s). Both answer only *not elementary*.
3. **Cube roots of cubics in `--ref` / `--nocert`**: the holomorphic ones (`(cubic)^{−2/3}`) now
   go to `uDecideSGR` (0.06–0.1 s, was 2–10 s; the default mode's `kumDecide` took 0.4 s).

Measurements (Mac, loaded by other agents, load 9–14): grid `--ref` slow-or-unanswered 87 → 79,
default 89 → 80; no answer changed, no wrong answer. By family (`--ref`, before → after):
`n2 d5` 7 → 2, `n3 d6` 36 → 32, `n2 d4` 1 → 2 (one quartic answered by a124's chain in
4.3 s before and 5.5 s after, under load: a124's route, unchanged), everything else unchanged.

### What remains, and why (the cost of the torsion oracle in genus 3 and 4)

* **Cube roots of sextics with a non-zero residue at infinity** (`x ∛(sextic)`, `x/∛(sextic)`,
  `x² (sextic)^{2/3}`: 32 of the 79). The divisor of the residues is `r(∞₀ + ζ∞₁ + ζ²∞₂)`; a
  `ℚ`-functional with values `(2, −1, −1)` (one with `ℓ(1) = 2`, `ℓ(ζ) = −1`, through
  `z ↦ z/(β^k s)`, `s` the residue) turns it into `2∞₀ − ∞₁ − ∞₂ = 3∞₀ − (x)_∞`, and that is
  torsion iff `∞₀ − ∞₁` is (`σ: y ↦ ζy` acts by a unit of `ℤ[ζ]`). Every piece of a118's
  route has an `n = 3` analogue: the model at a root `θ` of an irreducible factor `g` of `P`
  (`t = 1/(x − θ)`, `w = y t²`, `w³ = P̃(t)` of degree 5, coprime) where `∞ⱼ ↦ (0, ζʲβ)`;
  `abel_componentR`, `principal_at_prime_N`, `PrincipalMulN.gcd/of_dvd`, `principal_reduce`,
  `supPrincipalC_complete` are stated for every `n`; the residue `s ∈ ℚ(θ)` can be certified
  non-zero by a computation in `NF g` with proposed truncations as above; and `m (Q₀ − ∞′)`
  principal modulo `p` has a cheap *certificate* (`W` with `3a + 5j ≤ m`, vanishing to order `m`
  at `(0, β)`: a jet check, `VanishAtN` is literally that). The obstruction is **size**: the
  Jacobian has dimension 4, `#J(𝔽_p) ≈ p⁴`, and the usable primes are `p ≡ 1 (mod 3)` with a
  root of `g` (7, 13, 19, …): orders around 2 400 at `p = 7` and 28 000 at `p = 13`, so the
  checked `W` has thousands of coefficients and the jet check is `O(m²)` (seconds at `p = 7`,
  minutes at `p = 13`), and two primes are needed (`principal_at_prime_N` only controls the
  prime-to-`p` part; two embeddings over the same `p` do not help). The square-root sextics have
  `#J ≈ p²` and Cantor chains (a111). A route within ~2 s needs reduced-divisor arithmetic on
  `C₃,₅` curves (Arita / Miura ideals) with checked double-and-add chains, as a111 did for
  genus 2 — a project of its own. The design above (model at `θ`, functional `(2, −1, −1)`,
  `(4, 1, 1)` as the effective form `mqZ`, the positive certificate `u^m W₀` from a single-point
  `W₀`) is ready for it.
* **Cube roots of quartics and quintics with poles** (24 of the 79; genus 3 and 4, one place at
  infinity): the full decision needs the field `ℚ(ζ₃, ∛P(a))` of the poles (degree 6 for a
  rational pole) and the same torsion orders (`p³`, `p⁴`); `uDecideSHFFast` refuses or does not
  end.
* **Cube roots of cubics with poles** (12; genus 1): `cubeD` (a124's projection and a83's model,
  then `uDecideSHE`) answers the rational poles in 0.5–9 s under load and refuses or does not end
  on quadratic poles (`cubeRunW` with `uDecideSHP` / `uDecideSHNFast` is not faster); a124 kept it
  off the poles for that reason, and a128 too.
* **Square roots of sextics with poles over a quadratic field** (6): the residues at infinity are
  killed by a118's trace functional only together with a Mumford pair on the finite orbit
  (`f ≡ q₀ w²` modulo the quadratic, i.e. `f(a₁)f(a₂)` a square); random coefficients give none,
  and `uDecideSHP` needs odd degree.
* `x √(quintic)/(x² − x + 2)`-type inputs where `uDecideSHP` and `uDecideSHNFast` both refuse
  (2 on the grid).

Note: `Mixed/ConstMobSq.lean`, `BiquadFast.lean` and several other files committed in main
861cdc9 are not imported by `RischTragerBronstein.lean` and `ConstMobSq.lean` does not compile
(unknown fields of `Differential`, `Uni.subPowRun_ok` missing); a128 does not use them.


## a181: the eigenfunction decision on `yⁿ = G`, `G` not squarefree, products of radicals of any orders

**Statement proved** (`Mixed/EigPoly.lean`, `EigCurve.lean`, `EigRes.lean`, `EigDecide.lean`,
`EigUni.lean`). Data `EigCurve.Hyp n G P Θ fs`: `P` squarefree, `n Θ G = P G′`, `fs` a list
`(pᵢ, aᵢ)` with `pᵢ ∣ P`, `pᵢ ∣ nΘ − aᵢ P′`, `0 < aᵢ < n`, `P ∣ ∏ pᵢ` (so every root of `P` is a
root of `G` of multiplicity `aᵢ`: `Hyp.mult_G`), for every `0 < δ < n` some `aᵢ` with
`n ∤ δ aᵢ`, and `n ∤ deg G`. Then for `k ≥ 1`, in every differential field generated by `x`, `y`
(`yⁿ = G(x)`) over constants: `∫ B y/Pᵏ` is elementary iff `Rem = 0` for a (any) reduction
`B = P S′ + (Θ − (k−1) P′) S + Rem`, `deg Rem ≤ deg P − 2` (`EigCurve.eig_decides`).

**What was false in the task sketch.** "A residue at infinity in a nontrivial eigenspace is
impossible for `n > 2`" is false: the form `R(x) y dx` is an eigenvector of the deck group, and
at an *unramified* place the deck group permutes the `n` places over the point, so the residues
are `ζᵏ r` with `r` arbitrary. Only at places fixed by a nontrivial deck transformation acting
on `y` by `κ ≠ 1` is the residue `0`. For `g018` (`n = deg G = 4`) the residue at each of the 4
places at infinity is `±(36845/82944)·3^{1/4}·iᵏ` (sympy, expansion of `(1 − u)^{1/4}`), so
`g018` is a torsion question (`∞₀ − ∞₂` on a genus 3 curve) and is *not* decided by the
eigenfunction theorem. The correct statement is the one above: the eigen-form has no residue
where the branch rotation moves `y`, i.e. at every point `a` with `n ∤ ord_a G`
(`res_twist_zero`) and at infinity when `n ∤ deg G`; where `n ∣ ord_a G` the point is not a root
of `P`, so not a pole (`res_regular_zero`).
"Logarithms survive only in the trivial eigenspace" is also not how the proof goes: with all
residues `0`, `curve_second_kind` makes the whole Liouville form exact, and then only the
`y`-coordinate of `v` is used (`exists_Q`).

**No Capelli.** Mathlib has no general irreducibility criterion for `Xⁿ − g` here; the
irreducibility over `C(x)` (needed for `CurveData`) is `EigCurve.li`: a shortest relation
`∑ bᵢ yⁱ = 0` normalised and differentiated gives `(U/V)′ = δ (Θ/P)(U/V)` with `0 < |δ| < n`,
impossible by `Hyp.no_log` (at a root of `pᵢ` with `n ∤ δ aᵢ` the logarithmic residue of `U/V`
would be `δ aᵢ/n ∉ ℤ`).

**The denominator bound.** `Q = U/V` with `Q′ + (Θ/P)Q = B/Pᵏ`: at a root `a` of `V` not of
`P`, an order count gives a contradiction (`EigPoly.loc_nonroot`); at a root of `P` where the
pole of `Q` has order at least `k`, the leading terms give `Θ(a) = m P′(a)` with `m ∈ ℤ`
(`loc_root`), impossible because `Θ(a)/P′(a) = aᵢ/n` (`Hyp.nonint`); so `V ∣ U Pᵏ⁻¹`
(`den_dvd`). Then `S = Q Pᵏ⁻¹` is a polynomial with
`P S′ + (Θ − (k−1)P′) S = B`, and the leading coefficient of `S ↦ P S′ + Θₖ S` on `xˢ` is
`lc(P)(s + deg G/n − (k−1) deg P) ≠ 0` (`n ∤ deg G`), so the triangular reduction is injective
modulo degree `< deg P − 1` (`EigPoly.rem_eq_zero`).

**Routes.** `Uni.uDecideEig` (one radical of a polynomial times a rational function),
`Uni.uDecideEigM` (after `MF.mfRun`: `∏ root(nⱼ, aⱼ)^{kⱼ} = c · root(N, ∏ a^{m_a})`). CLI:
`a181EigText` — before the chain when the product has at least two radicals and `N > 2`
(a167's own route is gated to `N = 2`), else `a181Late` (only when undecided).

**Measurements** (Mac, shared load; before = main binary of the a175–a179 merge).

| input | before `--ref` / default | after `--ref` / default |
|---|---|---|
| `g080` | outside 0.16 s / unsupported 0.18 s | N 0.05 s / N 0.07 s |
| `√x (x+1)^{1/3} (x+2)^{1/5}` | > 25 s / no answer 16 s | N 0.04 s / N 0.17 s |
| `((x²+1)²(x³+x+1))^{1/3}` | outside 0.07 s / no answer 16 s | N 0.06 s / N 0.19 s |
| `(x²+1)^{1/3} √(x³+2)` | outside 0.07 s / unsupported 0.17 s | N 0.04 s / N 0.17 s |
| `g018`, `g040`, `c002` | no answer (1.9 s, > 25 s, 0.7 s `--ref`) | unchanged |

**What remains** (reason): `n ∣ deg G` — needs the residue `r` at infinity computed and linked
to `infSub` (when `r = 0` the same theorem holds; when `r ≠ 0` it is torsion); poles outside
`rad G` and `g018`: order certificates in `Jac(𝔽_p)` for genus ≥ 2 (not started: no verified
Jacobian arithmetic beyond the modular principality test of the genus 1 hint); sums
`∑ Rⱼ yʲ` (each eigen-component separately: the projection onto eigenspaces of a Liouville form
with residues is not proved); rational radicands are reached only through `mfRun` (polynomial
radicands with integer exponents).

## a193 (2026-12-21): characters failing `HJ` on yⁿ = G

Part B of a193 (the reduction `v = y^d/ρ`, `v^{n/d} = G₁`, modules `Mixed/EigRed193.lean` and `CLI/Eig193.lean`) is written up in `notes/survey174.md`, section "a193".

<!-- continues notes/one-radical-speed-notes.md (a new section at its end); refers to notes/survey194.md cause 7 and notes/survey208.md items 7, 8 -->

## a216 (2026-12-23): products of radicals of different radicands; powers of a Möbius radical

### What was measured first (main binary at fdda48d, Hyperstack VM)

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| w190 `√(x+1)∛(x−1)/(x²+1)` | no answer 16 s | no answer 16 s | timeout 25 s | timeout 25 s |
| w191 `(x³(x−1)²)^{1/5}/(x+1)` | no answer 16 s | no answer 16 s | timeout | timeout |
| w192 `√(x²+1)∛(x³+x+1)/x` | no answer 16 s | outside 16 s | timeout | timeout |
| w197 `√x∛(x+1)⁶√(x+2)/(x(x+1))` | unsupported 5.4 s | outside 4.9 s | outside 2.4 s | outside 2.4 s |
| f028 `√(x + √(3x³+x²+x+3))` | unsupported | outside | outside | outside |
| r1100 `121√11 x^{5/2}(7x²+5)/(3x²+2)^{9/4}` | unsupported 16 s | outside 16 s | timeout | timeout |
| r1101 `… /(3x²+2)^{7/4}` | unsupported 16 s | outside 16 s | timeout | timeout |
| r1300 | unsupported 7.4 s | outside | outside | outside |

Monomial products with one Chebyshev shape (`√x (x³+1)^{1/4}`, `√(x+1)(x²+1)^{1/3}`,
`(7x²+4x+3)/(6√(x+1)(x²+1)^{2/3})`, `(x−1)^{1/3}√(x²+1)`) were already decided in 0.1–0.3 s by
`twoRadDecide`; the open ones are products with a rational factor that is not a monomial
(r1101: `7x²+5`; w190: `1/(x²+1)`).

### Three readings tried, two kept

1. **`Uni.monoRead`** (the product as `c'·ᴸ√A`, `Mixed/MonoRad.lean`): for r1101 the radical is
   `⁴√(11² x² (3x²+2)³)`; `uDecide`'s one-radical routes decide it (E, 3.5–5.2 s in the four modes).
   The field of the reading is smaller than the field of the input, hence `subRoots_spec`
   (finite extension, `hasElementaryIntegral_elementary_iff`).
   Wiring detail: the 1 s probes on the input run in threads that are not interrupted; when
   one is left running, `answer` must return `late = true` or the process does not exit after
   printing (seen as `--ref`/`--nocert` timeouts with the answer printed in 12 ms).
2. **`Uni.uDecideRQJM`** (`Mixed/RadMobPow216.lean`): `RQ.mobNorm` (a97) required the exponents
   modulo `n` to be `±1`. w191 has residues `3, 2 (mod 5)`: `y = (x−1)·w³`, `w⁵ = x/(x−1)`. The
   new element is `w = (y sd/sn)ᵘ/(r₀/r₁)ᵛ`, `j u = 1 + v n` (`rqj_alg`). With reading 1 this
   would also decide `x^{3/5}(x−1)^{2/5}/(x+1)` (typed as two radicals) in every mode (measured:
   E 5.1 / 5.1 / 1.2 / 1.1 s with the `twoRadDecide` probe alone); with the final probe, which
   also asks the total deciders of the reference function, the input stays on its old route
   (`--nocert` E 0.5 s, the three other modes no answer, as before). The probe was widened
   because the reading slowed a suite vector, `1/((x−1)^{1/4}(x³+x²+x+1)^{1/4})` (`prodCheb`,
   5 ms on the input; with the reading the default mode passed 20 s under load). A mode-aware
   probe (keep the input only if the mode at hand decides it quickly) would give both.
3. **`Uni.LR216.hei_linRead`** (`t = (αx+β)^{1/L}` as the variable, `Mixed/LinRoot216.lean`,
   proved in the germ fields by composing a162's `hei_affR`, a206's `hei_powX` and a183's
   `hei_germ_eq'`): as a pre-reading of `Main.answer` it gave r1101 as `2t⁶(7t⁴+5)/(3t⁴+2)^{7/4}`,
   which only `--ref` decides (8 s, `uDecideTw191`: `4 | deg`, twist by `27^{1/4}`, a field of
   degree 8); default and `--total` stop at 16 s, `--nocert` at 25 s, and it took
   `x^{3/5}(x−1)^{2/5}/(x+1)` away from `linRadMobDecide` in `--nocert`. Not wired. The theorem is
   kept: it is the reading that turns w190 into one square root (below).

### Why w190 stays open

`s = √(x+1)`, `c = ∛(x−1)` satisfy `s² = c³ + 2`: the field is the function field of that
elliptic curve (j = 0) and the integrand is `3c³ s/((c³+1)²+1) dc`: one square root over
`ℚ(c)`, 12 simple poles over `c³ = −1 ± i`. The automorphism `τ : (c, s) ↦ (ζ₃c, −s)` permutes
the six poles over `c³ = −1 + i` and multiplies the residue by `−ζ₃`; the residue divisor of a
basis element is `(4 − 2ε)·P` for a sixth root of unity `ε ∈ End(E)`, `P = (c₀, √(1+i))`. So
the integral is elementary iff `P` is a torsion point of `y² = x³ + 2` over a field of degree
12 (it is surely not; not proved here). In the tool: `--ref` on the `c`-form says `search budget
exhausted at step 0: the front end supPts over a number field of degree 12, with an order search
of bound 80 (not run: degree over 10)`; the default mode with `--no-limit` did not answer in
170 s (Mac, main binary). What is needed is a non-torsion certificate for one point of a
genus-1 curve over a field of degree 12 by reduction modulo two primes of degree 1 (a192's
`torsDecideNT` with a207's `nfRedAt`), whose gates now exclude genus 1 with irrational poles
of degree 6. w192 and w197 are worse: no linear radicand to remove (w192), or three radicals
whose product radical `⁶√(x³(x+1)²(x+2))` is a genus-1 curve with a non-squarefree radicand
(`uDecide`: outside the class, 2 s).

### survey208 item 7: roots over towers whose radicand mixes `x` with the monomial

Read from the answers of the tool and from the class definitions of a182/a187/a190 (README);
no profiling was done.

| input | what it is | where the Kummer routes stop |
|---|---|---|
| w034 `2(−2xeˣ − 3eˣ − 3 log x − 2)/(3x³(eˣ + log x)^{7/3})` | `(x⁻²(eˣ+log x)^{−4/3})′`, E | refused by `xlRefuse` (3.5 s). In a182's setting `θ³ = A = t + log x`, the component is `B θ²/A³`: a pole of order `l = 3`. a187's proposer `krPropose` does one Hermite step (`l = 2`, `deg A = 1`); a190's series criterion only answers N and has no rational branch here (`A(0) = log x` is not a rational times a cube). The README of a190 lists `1/(eˣ + log x)^{7/3}` as not done for the same reason. Needed: the Hermite step of `krPropose` iterated for `l ≥ 3` (the checker `krCert_correct` already accepts any `Y`). |
| w038 = w034 `+ √(log x)` | E + N | two different radicals in a sum: `outside the class of uDecide` (10 s); no term-wise split when the terms have different radicals over a tower. |
| w042 `(1/3 + 1/(3x))/((x+log x)^{2/3}(∛(x+log x) − 2)) + eˣ/√x` | `(log(∛(x+log x) − 2))′ + eˣ/√x`, E + N | timeout. The first term is a root over a **logarithm** on top (`θ³ = t + x`, `t = log x`) with the pole factor `θ − 2` (i.e. `t = 8 − x`, a non-constant pole): a182/a187/a190 require `t = exp g` on top and denominators `tᵏAˡ` only. |
| w190@208 `(3y² − eˣ − 1)/(3y²(y − x)²)`, `y³ = x + eˣ` | `(1/(y − x))′`, E | timeout. The pole is at `y = x`, i.e. `t = x³ − x`: not a zero of `A = t + x` and not `t = 0`, so the component is not of the shape `B θʲ/(tᵏAˡ)`. It is the "ordinary pole `t = c`, `c` non-constant" case (KY/KZ/KB deciders exist in the library; no front end reaches them from this input in time). Note `t = y³ − x`: the field is `ℚ(x, y)` with `y′ = (1 + y³ − x)/(3y²)`; a197's reading in `u = y` needs `P(y) = c eˣ` with `P` over `ℚ`, and here `P` contains `x`. |
| w211@208 (the same curve, `(y − 1)²` below, times `eˣ`) | E | as w190@208, pole at `t = 1 − x`; `--ref` 19.3 s at survey time, timeout at load. |

Common cause: in all five the radicand is `t + r(x)` or `t + log x`, of degree 1 in the top
monomial with a coefficient from below, and the poles of the integrand are at non-constant
values of `t` or of order ≥ 3 at the zero of `A`. The Kummer series/certificate routes cover
poles at `t = 0`, `t = ∞` and at the zeros of `A` up to order 2.

<!-- continues notes/one-radical-speed-notes.md (a new section at its end, after a216's); refers to README "What is missing", item 4, and notes/survey208.md items r1100, r1101, r1300, w190, w192 -->

## a229 (2026-12-24): several radicals on one curve by a checked primitive element

### The design, and why no irreducibility is needed for the reading

The README's item 4 asks for "primitive element, minimal polynomial by elimination, checked".
A resultant-based elimination would have to be verified, and the minimal polynomial would need
an irreducibility certificate before anything could be said. Neither is needed for the reading.
What a curve decider needs (`algTotal_spec`, `linDecide_spec`, `swapDecideD_spec`, …) is: a
root `y` of `F(x, ·)` in the field, the field generated by `x, y`, and the integrand as an
expression in `x, y`. For radicals `R_j^{n_j} = a_j(x, R_1..R_{j-1})` and `Y` a polynomial in
`x` and the `R_j`, the three facts are identities between polynomials in the `R_j`:
`F(x, Y) = 0` and `d_j(x) R_j = G_j(x, Y)`. They are checked by rewriting modulo the relations
(`Uni.MC.red`: replace `R_j^{n_j}` by `a_j`, highest index first, fuel-bounded) and a zero test
of the normal form. Rewriting is sound in every field where the relations hold, whatever the
degree of the tower (`ev_red`), so a certificate that passes is valid in every realization;
when the tower of radicals is not a field of the expected degree the normal form is not unique
and a true identity may fail the test, which only loses the answer. Irreducibility is asked
later, of the curve `F` alone, by the curve decider (`curveCertC`, `eisSepChk`, or none at all
for the degree-one and radical routes).

The data are untrusted (`Uni.MC.propose`): linear algebra over `ℚ(x)` on the normal forms of
`1, Y, …, Y^D`, `D = ∏ n_j ≤ 12`. Candidates for `Y`, in order: the last radical, the product,
the sum, `Σ j R_j`, the last two, an alternating sum. A curve that a quick route reads is
preferred.

### What the curves look like

| input | `Y` | curve | route that reads it |
|---|---|---|---|
| `√(x+√(x²+1))` | outer radical | `y⁴ − 2xy² − 1` | degree one in `x` (`linDecide`): always elementary |
| `√(1+√(x³+1))` | outer radical | `y⁴ − 2y² − x³` | radical in `x` (`swapFind`): `x = ∛(y⁴−2y²)`, then `uDecide` in `y` |
| `√(1+∛(x²+1))` | outer radical | `y⁶ − 3y⁴ + 3y² − 2 − x²` | radical in `x`: `x = √(…)` |
| `∛(1+√(x³+1))` | outer radical | `y⁶ − 2y³ − x³` | radical in `x` |
| `√(x³+1) ∛(x²+1)` | product | `y⁶ − (x³+1)³(x²+1)²` | radical in `y` (a216 reads it first) |
| `√(x+√(x³+1))` | outer radical | `y⁴ − 2xy² + x² − x³ − 1` | none |
| `√(√(x²+1)+√(x²−1))` | (degree 8) | — | none |

A nested radical `ⁿ√(c + ᵐ√p(x))` with `c` constant always gives a curve that is a radical in
`x` when `p` is a power of `x` plus a constant, and the decision is then the one-radical
decision in the variable `y` with the derivation `(dx/dy) d/dy` (a202's `swapRead_real`).
This is the family that `rtb` now decides.

### What was measured (VM, load 45–55 from other agents throughout; times are inflated)

The general curve integrator (`algDecide`, interpreted, on `y⁶ = (x³+1)³(x²+1)²`) did not end
in 15 minutes; `algText` in `rtb` has no clock of its own and did not end within 3 s on any of
the non-quick curves above. Hence the gate `Uni.MC.quickCurve` in `a229MultiPre`: without it
the refusals of `√(x+√(x³+1))` went from 0.4 s to 3.6 s (the whole budget) for no decision.
With the gate they are at 0.5–0.9 s (before: 0.4–0.8 s). With three radicals
(`√(√(x²+1)+√(x²−1))`, degree 8) the proposer alone used the whole 3 s budget (1.9 s → 4.9 s
for a refusal), so `rtb` proposes for exactly two radicals and stops at the first candidate
with a quick curve (`Uni.MC.proposeQuick`); that refusal is back at 1.9 s. One refusal remains
slower: `√(√(x⁴+1)+1)/x` (1.0 s → 3.9 s): the curve `y⁴ − 2y² − x⁴` is a radical in `x` of
order 4, and the one-radical routes in `y` do not end within the 3 s budget (`RTB_MS229`).

### The constant factor (r1100, r1101)

r1100 `121√11 x^{5/2}(7x²+5)/(3x²+2)^{9/4}`: a216's product reading makes one radical
`⁴√(11² x² (3x²+2)³)`-like with the constant inside, and for the exponent 9/4 no route ended.
Without the constant factor the input is decided in 40 ms by `linRadMobDecide`. `Uni.CF.splitC`
sets the constant product aside (`constFactor_real`: the constant part is a nonzero constant in
every realization because each radical of a nonzero rational has derivative 0 — `constE_deriv`
— and the generation hypothesis passes to the rest because constants are in `Kc`). The gate in
`a229ConstPre`: the constant part contains a radical and the rest has at least two different
radicals; so r1101 (`…^{7/4}`) is read this way too and stays E, 4.9 s → 4.4 s.

### Not reached

* r1300 `(−3^{1/3}x + 2^{1/3}(1−√3))/(√(3x³−2)(−3^{1/3}x + 2^{1/3}(1+√3)))`: the constants
  `3^{1/3}`, `2^{1/3}`, `√3` are inside the rational part. With `x = (2/3)^{1/3} u` it is
  `(u − 1 + √3)/((u − 1 − √3)√(u³−1))` up to a constant, which `acsDecideP` decides (E, ~15 s on
  the loaded VM). A verified reading needs: the substitution `x = αu` with `α` a radical
  constant (a change of the variable by a constant factor in `Realizes`), and the identity
  `3^{1/3}·(2/3)^{1/3} = 2^{1/3}` between chosen roots — which is true only up to a cube root
  of unity in the `Realizes` semantics, so the answer would have to be stated for each choice
  or proved independent of it. Not written.
* w190 `√(x+1)∛(x−1)/(x²+1)`, w192: the reading exists (`y⁶ = (x+1)³(x−1)²`, a216's reading),
  the decision on that curve needs residues at `x = ±i` on a curve of degree 6 and a
  torsion test there; no route ends (16 s, as before).
* `GeomIrr` for curves from nested radicals without a totally ramified place
  (`y⁴ − 2xy² − 1`: two places at infinity): `curveCertC` has nothing; an Eisenstein-type
  certificate over an extension, or irreducibility from the tower itself (degree of
  `ℚ̄(x)(R₁)(R₂)` by two radical-irreducibility tests), would give `clsCurve`-style membership
  for all of these. For this particular curve the degree-one branch of `mClass` decides.

<!-- continues notes/one-radical-speed-notes.md (after its last section) -->

## a224 (2026-12-24): the certificate search on radical curves recompiled its integrand

### What was slow
`root(2x^6+1, 6)` and `x*y/(y + x) where y**3 = -x**3 + 2*x**2 + 3*x + 1` were the slowest
vectors of every mode (6.5–7.4 s on the Mac; on the VM 18.5 s with `--ref`/`--nocert`, and no
answer at the 16 s clock in the default mode and with `--total`). a217's profile names
`kumCertsT → KumCert.run → kumRaw → comp0`. Profiles of the two (perf attached to the process,
call graphs folded; counts by instrumented copies of the search) say more precisely:

* **`root(2x^6+1, 6)`**: 44 certificates are run, almost all of them front ends that fail, on a
  handful of curves that the search reaches again and again through different chains of changes
  of variables (the self-map of the Fermat-type curve gives an exponential regress, cut only by
  the fuel). Before each inner certificate the six identities of the change of variables
  (`quotCheckT`) were computed, and the whole search was repeated for each of the six passes
  (`heavy = 0..5`), the list of changes of variables being recomputed in each pass.
* **the cubic `where` vector**: after three changes of variables the integrand of the last
  curve is a substituted tree of size 1095; compiling it in the function field takes 1.4 s, and
  it was compiled about seven times (the plan's `kumData`, the residue test, the conic test,
  the necessary-condition filter `innerOK`, each front end), then again inside the checks.

### What was done
1. **`comp0` with a table** (`Mixed/FrontExpr.lean`). `comp0M O e t` compiles `e` and returns
   the value, the hash of `e`, and the table extended by the sums, products and inverses met
   (found again by hash, then equality of trees; the table stops growing at 1024 entries).
   `comp0M_spec`: on a table whose entries are values of `comp0`, the value is `comp0 O e` and
   the table returned is again such a table. `comp0S O e = (comp0M O e []).1`, and
   `@[csimp] comp0_eq_comp0S : @comp0 = @comp0S`. A substituted tree repeats the images of `x`
   and `y` at every leaf; with the table each is compiled once.
2. **The inner certificate first** (`Mixed/KumCert.lean`). `KumCert.runL` is `run` with the
   `quotT` case in the other order (inner certificate, then `quotCheckT`);
   `KumCert.runL_eq : c.runL n p e = c.run n p e`, `@[csimp] KumCert.run_eq_runL`. A failing
   certificate behind a change of variables no longer pays the check. This replaces the filter
   `KumCert.propose`/`innerOK` in the searches (still defined, with its theorem; not called).
3. **The search as a plan and an interpreter** (`Mixed/KumSearch.lean`, untrusted code).
   `KStep` is either a family of certificates by pass (`certs`) or a change of variables to a
   new curve (`wrap n' p' q' mk`); `kumPlanC n sp q plain c0 eD` is the old body of `kumCertsT`
   with its `tryList`/`wrapS` calls turned into steps (generated mechanically from the old
   body: same steps, same order). `kumCertsR` is the plain interpreter (the old search, kept as
   reference); `kumCertsM` the one with a state `KSt`:
   * plans by curve and integrand (made once for all passes and all ways of reaching it);
   * canonical forms `PE.canon` by curve and integrand;
   * the certificates of a new curve run on the canonical tree `Σ Rⱼ(x) yʲ` of the substituted
     integrand, behind an identity change of variables `quotT x y 1 x y 1 1 n' p' (canonical
     tree)`: the substituted tree is compiled by the check of that identity only, once, and
     only when a certificate has answered;
   * "dead" curves: a curve (with its integrand) explored without an answer in the same pass
     with at least as much fuel is not explored again, provided the checks of the changes of
     variables that led to it the first time hold (thunks, each computed at most once);
   * a curve that is its own ancestor on the way is skipped.
   `kumCertsAll vf fuel n sp q plain heavies run` runs the passes with one state;
   `kumCertsT … heavy run = kumCertsAll true … [heavy] run`; `searchKS` uses
   `kumCertsAll true 4 … [0..5]`. In `CLI/Parse.lean`, `kumAuto`, `ratRadDecide`, the
   linear-radical site and `uSearch` call `kumCertsAuxA` (all passes, one state) instead of a
   `findSome?` over the passes of `kumCertsAux`; the two sites that interleave other searches
   between the passes keep `kumCertsAux` (sharing within a pass only).

### Why no answer changes
* (1) and (2) are equalities of functions, proved; the compiled code is the only thing that
  differs.
* (3) is untrusted by design: `kumDecideTotalS_eq` uses only `∃ c, c.run n p e = some b` and
  the uniqueness of the value of `run` among certificates (`KumCert.sound`). What could change
  is *which* inputs find a certificate. The argument that none is lost: the answer of
  `run (quotT … e' inner)` is the answer of `inner` on `(n', p', e')` if the check holds, and
  `none` otherwise; so a curve all of whose certificates failed (on its canonical tree) fails
  behind any chain — this needs that the first exploration was not itself cut by a failing
  check upstream, hence the stored checks (`vf = true`). The canonical tree and the substituted
  tree are equal in the function field (that is the identity `quotT`'s check, which `run`
  verifies), and the plan is made from the substituted integrand as before, so the same
  changes of variables are proposed. `vf = false` is used only by the second pass of
  `a161Decide`, which proposes and runs nothing behind the search.
  This is an argument about untrusted code, not a theorem. It was tested: the old and the new
  search (a driver calling both, `--bud`) on all vectors of `tests/integrals.txt` to which the
  search applies (684): 670 the same result, 0 different, 13 over 90 s in both or one;
  those 13 rerun at 150 s: two are found by the new search where the old one timed out or took
  88 s; one, `root(x^2*(x+1)^3,6)^3/(x^2+1)`, ends "none" after 107 s with the old search and
  not within 150 s with the new one (the time is in the making of the plans on canonical
  forms; the tool answers this input in 20 ms by another route, with both binaries).

### Two designs that were measured and dropped
* Making the plan of a new curve from the canonical tree: the changes of variables proposed
  from it differ, and the cubic vector did not end in 5 minutes.
* Using the canonical tree directly as the `e'` of the outer `quotT`: its third identity then
  compares two large normal forms (> 160 s). Hence the identity `quotT` in between.

### What remains in the two vectors
`root(2x^6+1, 6)`: 3.5–4.1 s on the loaded VM (was 18.5): the six passes still run the front
ends of the first curve. The cubic vector: 7.3–7.6 s (was 18.3): `PE.canon` of the last
substituted integrand (≈1.2 s), the third identity of the parent change of variables, the check
of the identity `quotT` (≈1.1–1.5 s, one compile of the tree of size 1095 with the table), the
front end that answers (≈0.85 s). A canonical form computed without going through the tree
(substitution on `RVec` directly) would remove the first and the third.

### Recipe
`perf` on the VM: `perf_event_paranoid` is 4 and the packaged `perf` is for another kernel;
`sudo -n /usr/lib/linux-tools/6.8.0-60-generic/perf record --call-graph dwarf -p <pid>` on one's
own process works; uprobes do not. Fold with any stack-collapse script; count calls with an
instrumented copy of the function in a scratch executable.

<!-- continues notes/one-radical-speed-notes.md (after the section of a224) -->

## a238 (2026-12-25): the slowest vectors after a224 — Euclid's cofactors, repeated inverses, three recomputations

### Method
`perf record --call-graph dwarf` on the build VM, the command started under `perf`
(`sudo -n …/perf record -F 150 --call-graph dwarf,16384 -o X.data -- ./rtb …`; attaching with
`-p` gave no usable samples here), stacks folded, then three small scripts (kept in the agent
directory, `vm-scripts/`): inclusive share per function, a top-down tree with the runtime frames
removed, and "who is the innermost caller of F / what does the innermost F call". The last one is
what separated the Euclidean loop's own divisions from its cofactor arithmetic. One trap: the
linker folds identical specialisations, so a frame named `EllAlgo.modInv` or
`…squarefreeCheck…sqfQ…` can be any function with the same body; the callers tell which.

### What the profiles said (seconds on the loaded VM, the Mac is ≈ 2.7 times faster)

1. **Unused Bézout cofactors.** `GPoly.redFrac` (the normal form of every fraction at every
   level of a tower, `Computable/GReduce.lean`), `CPoly.normCoeff` and `Tower.normCoeff` (the
   same for `R(x)`), `RFC.normPair` (`RatFuncC`), and `GPoly.squarefreeCheck` call the *extended*
   Euclidean algorithm and read only the gcd. `GPoly.algInv` (inverse in an algebraic
   extension), `EllAlgo.modInv` and `NFK.modInvK` (inverses in the number fields `NF f`) read the
   gcd and the first cofactor only. In the innermost `egcdAux` frame of the profile of
   `√(e⁷ˣ − x e³ˣ + (x−1)eˣ + x²)/(x(eˣ−1))`: 17 % of the run in the division, 32 % in the
   products and differences of the cofactors; `1/√(e⁵ˣ − …)`: 21 % against 40 %. `redFrac` alone
   was 47–64 % of the square-root-over-an-exponential vectors.
2. **The inverse of the leading coefficient of the divisor at every step of a division.**
   `CPoly.divModAux` computes `lead p / lead d` and `GPoly.divModAux`
   `O.mul (lead p) (O.inv (lead d))` at each step. Over a number field an inverse is an extended
   Euclidean algorithm over `ℚ`; at a level of a tower the inverse of a fraction is put in normal
   form by a gcd. On `eˣ/(e³ˣ + sin x)` (arithmetic of `ℚ(i)(x)`), 60 % of the run was
   `modInv`, more than half of it called from the division loop.
3. **`uDecideQ4E` on `1/((x+2)(y+1))`, `y² = 3x⁴+2x²−x+3`** (the slowest vector, 16–17 s):
   80 % under `supPtsE`. (a) `torsJ` recomputed the common denominator `denJ` of the residue
   divisor for every point (33 %): `superLogDecideG` now runs as `superLogDecideGL`, on the list
   forms `torsJL`/`logJTL` with the denominator computed once per component
   (`superLogDecideG_eq_GL`, `@[csimp]`). (b) The instance `coordsOf M T us` is
   `if coordsChk … then … else nfCoords`; the compiler specialises the functions under `supPtsE`
   on the instance *term* and evaluates it where a coordinate is read, so the check ran again at
   every reading (≈ 17 %): `supPtsEF` runs the check once and passes the structure built from its
   proof (`supPtsE_eq_F`, `@[csimp]`).
4. **`uDecideHP2` on `√(e³ˣ − eˣ + x²)/((eˣ−2)⁵(eˣ+1))`**: `uDecideSPAQ` is a chain of five
   front ends, each of which recomputed `sqrtRedQ e` and the gate of `runSqrtG` (`compsAgree`,
   two compilations of the integrand): 24–50 % of the run. `uDecideSPAQF` computes both once
   (`uDecideSPAQ_eq_F`, `@[csimp]`; `runSqrtG_eq_gate` is the lemma that a front end behind
   `runSqrtG` is `(sqrtGate …).bind F`). In the same vector the untrusted proposal `HP.hpProp2`
   divided out `T − c` with the general `tpDivMod` (a monomial added to the whole quotient at
   every step, each through the gcd of `QF.mk'`): `HP.tpDivLin` is Horner's rule and returns the
   same list (compared on 20 580 cases in a scratch executable; the proposal is untrusted and its
   result is checked as before).

### What was done for 1 and 2
In `Computable/Euclid.lean` and `Computable/GEuclid.lean`, for `CPoly` and for `GPoly` over any
`COps`:

* `divModAuxI d c` — the division loop with the inverse `c` given; `divModI` computes
  `c = (lead d)⁻¹` once and only if a step is made; `divModAuxI_eq`, and
  `@[csimp] divMod_eq_I : @divMod = @divModI`. For `GPoly` the two sides are the same lists of
  codes for any operations (no model, no law of the operations is used); for `CPoly` the only
  law is `a / b = a * b⁻¹`.
* `gcdAux`, `gcdG` — Euclid's loop on the remainders; `egcdAux_fst`, `egcd_fst`:
  `(egcd p q).1 = gcdG p q`.
* `egcdAux1`, `egcd1` — the loop with the first cofactor; `egcdAux1_eq`, `egcd1_eq`.
* `@[csimp]` equalities for the callers: `GPoly.redFrac_eq_G`, `GPoly.squarefreeCheck_eq_G`,
  `GPoly.algInv_eq_G`, `CPoly.normCoeff_eq_G`, `Tower.normCoeff_eq_G`, `RFC.normPair_eq_G`,
  `NFK.modInvK_eq_G`, `EllAlgo.modInv_eq_G`.

Nothing else changes: `egcd` itself is untouched (a few dozen other definitions read
`(egcd …).1`; they keep the extended loop, and each can be given the same two-line equality when
a profile asks for it). All theorems are about the old names; the kernel never sees the new code.
The whole library below `rtb` recompiles (Euclid.lean is at the bottom of the import graph).

### The `--nocert` input of 427 s
`root(x^4*(x+1)^6*(x+2)^3*(x+3),12)^4 + root(x^4*(x+1)^6*(x+2)^3*(x+3),12)^6`. The time is in
`Uni.covCandsL` (`UnifiedCoverAuto.lean`): the list of changes of variable
`x = (α + β vᵏ)/(γ + δ vᵏ)` between the rational zeros and poles of the radicand, `2 ≤ k ≤ n`,
computes for *every* candidate the radicand in `v` and its factors by multiplicity
(`KS.rootSplit`) before one is tried: here 110 polynomials of degree up to 168; and the list is
made three times (`uDecideSC → uDecideCovF`, `uDecideCovS` in `refTextE`, a212's thread). The
reference function has no clock of its own; `a202Bud` (`Main.lean`) puts the inputs of a gate
under the budget `RTB_MSR`. New gate `a238CovGate` (`CLI/Gate238.lean`): one radical over
`ℚ(x)` with `(r + r(r−1)/2)(n−1) n deg ≥ 6000` (`r` rational zeros and poles). On the vectors
of `tests/integrals.txt` the measure is at most 1800 except for
`root(x^4*(x+1)^6*(x+2)^3,12)^4/(x+5)` and `…/(x+7)` (10 296), which answer in under a second
by another route, before the budget matters. The input now ends at the clock in the four modes.
Making `covCandsL` lazy (candidates produced as they are tried) would remove the cause; it is
used by proved routes whose theorems unfold it, so it was not done here.

### Measured and dropped
* The untrusted Pell search `pellDSearch` at the levels above `ℚ(x)` (84 % of
  `√(e⁵ˣ − e³ˣ + log²x)/(log x (eˣ−1))`): a variant keeping the rows in echelon form
  (12.5 s against 13.8 s in a scratch executable), `pellDSearchC` (18.6 s), and no normal form of
  the coefficients (the search then fails). The time is in the coefficient arithmetic itself;
  the changes of 1 and 2 are what moved this vector.
* A Bézout certificate for squarefreeness computed in fast arithmetic and checked generically:
  superseded by `squarefreeCheck_eq_G`.

### What remains (see the table in a238/final-report.md)
* `1/((x+2)(y+1))` on the quartic: the torsion oracle `torsNegNF` (group law modulo primes,
  `goodPrime`) and `compData`, which is computed twice — once by `PF.residuesR` to adapt the
  coordinates, once inside `superFrontFG` in the adapted coordinates. Removing the second needs
  the lemma that `compData` does not depend on the coordinates.
* The trigonometric family `eˣ/(e³ˣ + sin x)`, `log(x) tan³(x²+x)`: generic nested fractions
  over `ℚ(i)(x)` (`GPoly.residueCheck`, `hPreG`, `remLogOK`). No recomputation was found; a
  dedicated arithmetic for `ℚ(i)` (inverse by the norm instead of Euclid) would be the next step.
* The cube-root vector `(…)^(1/3)/(3x−1)`: the chain hints of the torsion oracle
  (`ChainProp.search`, `kerModP`), and the route is run twice (once under `a161Decide → uSearch`,
  once by the main chain).
* The long sums of exponentials times polynomials at ≈ 5.0–5.2 s in the default mode only: the
  time is the same on the VM and on the Mac, i.e. a clock, not arithmetic (`gaussM` runs twice,
  in two threads, with the same input).
