# Points of finite order over a transcendental base: survey and plan (a53, session 1, on main a4ead5f)

## Summary

1. **The `tests/slow.txt` cases are not a torsion question.** `√(x³+1)/(x sin²x)` and its variants
   are towers *over a curve with constant coefficients* (`y² = x³+1` over ℚ); the only torsion test
   they could need is the one over ℚ̄, which exists. They fail for a front-end reason, stated
   precisely: the mixed-tower codes are over ℚ (`LC 0 = GPoly (GFrac ℚ)`, `Mixed/LTTower.lean`),
   and a primitive level must be a logarithm of a coded element (`certLevel`, `Mixed/MTCert.lean`:
   `η = lv′/lv`). `sin x` needs `exp(i x)` (argument `i x`, not a ℚ-code), `atan x` needs
   `log((1+ix)/(1−ix))`. No change of variable removes `i`: after `z = i x` the curve is
   `y² = i z³ + 1`, whose branch set is not Galois-stable, so it has no model over ℚ. For genus 0
   the tool rationalises the curve and works over `ℚ(i)(w)(τ)` (`trigConDecide`, `tDecideRtL`);
   for genus ≥ 1 nothing applies. Measured on a4ead5f, `--ref`: every `g(x, ⁿ√p)·R(sin, cos, atan)`
   with `yⁿ = p` of positive genus is "outside" (`√(x³+1)·sin x`, `√(x³+1)/sin x`,
   `√(x³+1)·atan x`), while the same with `exp`, `log` is decided (`radTower`).
2. **Increment done this session** (proved, standard axioms, hooked in `rtb`): the
   non-constant-residue case over a radical curve `yⁿ = p(x)` of any genus, for `exp(i(d + qx))`
   (sines and cosines: `Mixed/ResAlg.lean`, `Mixed/UnifiedResTrig.lean`: `not_elementary_exp_curve`,
   `resD_spec`, `resTrig_spec`) and for `atan x` (`Mixed/ResAlgPrim.lean`,
   `Mixed/UnifiedResAtan.lean`: `not_elementary_prim_curve`, `resAtanD_spec`). These deciders answer
   only *not elementary*; they decide the four vectors of `slow.txt`. The complement (constant
   residue coefficient: `√(x³+1)·sin x`, `√(x³+1)·atan x`) stays undecided (item W4).
3. **The real torsion gaps over a transcendental base** are four, in decreasing order of what
   they block: (G1) Mordell–Weil relations for radicals of genus ≥ 2 over an exponential level
   (`kyDecide`, `kzDecide` exceptions; only genus 1 and `y³ = quadratic` have independence
   certificates); (G2) non-Kummer curves `F(t, θ) = 0` over a level: torsion of the differences of
   the places at infinity / above 0 (`hunits`), certificates exist only for `θ² = Q` with two
   places (`TwoPlaceCertK`), with no existence theorem; (G3) general curves over a tower field
   `Kₘ`: no torsion oracle at all (`Torsion/`, `Curves/` are over ℚ and number fields);
   (G4) transcendental constants `ℚ(λ)`, `λ = log c`: no curve over `ℚ(λ)` is treated.
4. **Route**: everything except the independence side of G1 reduces to the scheme already used
   for radicals — specialise, reduce modulo `p`, bound the order, test principality — and needs
   no Néron specialisation theorem. Independence in genus ≥ 2 needs a new certificate; the
   cheapest sound one is by elliptic or CM quotients, the complete one is a Manin map on
   divisors (soundness elementary, completeness = the theorem of the kernel, to be a named Prop).

## 1. What is proved (torsion test over a transcendental base)

| curve over `K = Fₘ(t)` or `Fₘ` | one divisor: torsion or not | relations between classes | files |
|---|---|---|---|
| `θ² = A(t)`, any degree, log or exp level | decided, complete (`ke/kq/kqm_decided`; local certificates, Stepanov) | not needed at a log level | `Algebraic/SupLocalCert*`, `Weil/Stepanov*`, `Mixed/KFSpec*`, `KQMDecides` |
| `θ² = cubic(t)`, exp level, linear base | decided | decided: `kxDecideNC_decides`, `kxAuto_decides`, `frontSqrtPAuto_decides` (heights `ExH.certQ_exists_nc`, Manin fast path, twists, constant curves by Northcott) | `Mixed/KX*`, `ExH*`, `Manin*`, `EllIso*`, `QHeight*` |
| `θⁿ = A(t)`, exp level | decided (`kr_decided`, `ky_decided`, `kz_decided`, `kz_decided_bc`) | only `n = 3`, `deg A = 2`, rational data (`kyIndep3_sound/complete`); relation found when it exists (`ky_decided_rel`) | `Mixed/KR*`, `KY*`, `KZ*`, `KYIndep3*`, `Abel3Sum` |
| `θⁿ = A(t)`, log level | decided (`kv_decided`), no Mordell–Weil exception (`kv_forward_neg`) | not needed | `Mixed/KV*` |
| `θ² = Q(t)` non-Kummer shape, two places at infinity | a certificate checker (`TwoPlaceCertK`), automatic search (`NKCertKFAuto`); **no existence theorem** | — | `Mixed/NKInf2K*`, `NKCertKF*` |
| `F(t, θ) = 0` general over a level | sound deciders given units (`nk_decides…PM`), or zero residues (`…VG0`, `…VR0`, `…VMR0`), or matching units (`…VMR1`); **no torsion oracle** | — | `Mixed/NK*` |
| `F(x, y) = 0` over ℚ (base curve, any tower on top) | decided (`decideTotal_decides`, `Torsion/CertExistsFinal`) | not needed (`elM_decides_any`: the parametric problem never arises) | `Torsion/`, `Curves/`, `Mixed/MT*` |
| constants `ℚ(log c)` | no curve; only rational towers (`cxDecide_spec`, `RatFuncCRoots`) | — | `Mixed/UnifiedCxL` |

## 2. The gaps, as statements

Notation: `T : MTower Fc ks Cc L`, `Kₘ = KF Fc m` the computable code field, `F m = T.F m`.

**G1 (independence in genus ≥ 2).** For `θⁿ = A(t)` over an exponential level, `Δ` a pole class
and `δ₀` a difference of places above `t = 0`, both certified non-torsion:

    theorem ky_indep_or_rel (hacc : kyAccept …) :
      (∃ N > 0, ∃ μ, IsPrincipalS (N • Δ + μ • δ₀))            -- found by kyDecideRL
      ∨ (∃ k, kyIndepCert n A Δ δ₀ k = true)                   -- to be defined
    theorem kyIndepCert_sound : kyIndepCert n A Δ δ₀ k = true →
      ∀ N > 0, ∀ μ, ¬ IsPrincipalS (N • Δ + μ • δ₀)

Today `kyIndepCert` exists for `ky3OK` only. Missing: `n = 4, 6`; `n = 3` with `deg A ≠ 2`;
`n = 2` with `deg A ≥ 5` (the README's completeness statements stop at cubics; to be read in
`kxDecide` whether higher degree reaches the exception at all); data outside ℚ,
`ℚ·ζʲ`; non-linear bases.

**G2 (non-Kummer, existence of the unit/torsion certificates).**

    theorem twoPlaceCert_exists (hQ : Squarefree Q) (hdeg : Even Q.natDegree) :
      ¬ IsTorsion (P∞⁺ − P∞⁻) → ∃ cert, TwoPlaceCertK Q cert = true
    theorem nk_units_exist_of_torsion :           -- the converse side, with a descent to Kₘ
      (∀ i j, IsTorsion (Pᵢ − Pⱼ)) → ∃ us : List (code units over Kₘ), unitsCD … us = true ∧ rank = r − 1

The second needs the descent of a unit from `F m` (full constants) to the code field, stated as
missing in the README. With both, `nk_decides…PM` loses its `hunits` hypothesis when all classes
are torsion, and answers by `nk_iffInf2K` when one is not (two places); `r ≥ 3` places with some
non-torsion differences is G1 again (relations among several classes).

**G3 (a torsion oracle for a general curve over `Kₘ`).**

    def torsOracleK (F : BPoly Kₘ) (D : divisor data over Kₘ ⊗ N) (rs : ℕ → ℤ) (bound : ℕ) :
      Option (Option (ℕ × witness))
    theorem torsOracleK_sound, torsOracleK_eventually      -- as torsOracleLocal_eventually

`torsOracleLocal_eventually` is already stated for "any characteristic-0 field with eventually
integral data"; what is specific to radicals is the reduced curve and its point count
(`SupLocalCert`, Stepanov for `yⁿ = f`). For a general plane curve the reduction, the local
parameter at a simple point and the order of a function there are in `Torsion/` over number
fields (`CertExistsFinal`). The gap is the composition `Kₘ → 𝔽_p` (`redAtKF`) with that pipeline.

**G4 (transcendental constants).** For `A ∈ ℚ(λ)[x]`:

    theorem sup_torsion_const_transc : torsion of D on yⁿ = A over ℚ(λ)̄ ⇔ torsion over ℚ(λ)(…)
    -- then ℚ(λ) = K₀ of the tower λ over ℚ: the oracle kf_torsLocal with one more level

There is no new mathematics: `ℚ(λ)` is a rational function field, i.e. a code field `K₁` with the
trivial derivation; `Algebraic/PadicTransc` and `KFSpec` already specialise such generators.
What is missing is the front end (a curve whose coefficients contain `λ`) and the statement that
`λ` transcendental makes the generic answer the answer (`LogQ` gives the transcendence only under
the stated hypothesis for `log c`).

**G5 (front end, not torsion): tower data over a number field over a curve.**

    theorem elM_decides_nf (N : number field) : the statement of elM_decides_any with LC 0 over N

Covers `sin`, `cos`, `atan` over a base curve of positive genus completely (both answers).

## 3. Routes

* **Order bound without Néron.** For one divisor `D` over `K = Fₘ(t)`: choose integer residues
  (`exists_rs`), reduce to `𝔽_p` at two good primes; the prime-to-`p` torsion injects, so the
  order divides a computable `M`; test `M'·D` principal for `M' ∣ M` by a Riemann–Roch space over
  `K` (linear algebra over a computable field). Complete as soon as good primes exist with points
  (`baseOK_infinite_good`, a Weil bound). This is the proof of `kf_torsLocal_eventually`; for G3
  it needs a Weil bound for a general curve. Elementary substitute for Weil in general: Stepanov
  is specific to `yⁿ = f`; for a plane curve use the cover `x : C → ℙ¹` and
  `exists_simple_roots_prime` (a point of `C(𝔽_p)` for infinitely many `p`, by a simple root of a
  specialised resultant) — one point suffices for the local certificate when the reduced curve's
  class group order is read from two primes rather than from point counts. To check in
  `SupLocalCert` how many points the certificate really needs.
* **Relations (G1).** Three sound certificates, in increasing cost:
  1. *Quotients.* A relation `NΔ + μδ₀ ∼ 0` on `C` pushes forward to every quotient `C → C'`.
     For `θⁿ = A(t)` and `d ∣ n`, `C' : θ'ᵈ = A`; for `n = 4, 6` the quotients `d = 2, 3` are of
     genus ≤ 1 when `deg A ≤ 4` (`d = 2`) resp. `deg A ≤ 3` (`d = 3`). Independence on one quotient (existing `certQ`,
     `kyIndep3`) proves independence on `C`. Sound, not complete (the images may be dependent).
  2. *Manin map on divisors.* For `ω` of the first kind with Picard–Fuchs operator `L ω = dφ`,
     `μ_ω(∑ nᵢPᵢ) = ∑ nᵢ (L∫^{Pᵢ}ω − φ(Pᵢ))` is additive and vanishes on principal divisors;
     a non-zero Wronskian of `μ(Δ), μ(δ₀)` excludes relations (`indep_of_wronskian` generalises
     verbatim). For `θⁿ = A(t)` with `A` depending on `x`, `L` is first order in the `ζ`-eigenspace
     decomposition, and vanishing on principal divisors is the residue theorem on `ω ∧ dlog u` —
     provable with the Laurent expansions of `Algebraic/Super*` (`res_liouville*`). Completeness
     is the theorem of the kernel (Manin; Chai): a named Prop `MKTsup n A`, as `MKT K` is today.
  3. *Heights on the Jacobian.* Only for genus 2 through the Kummer surface; not planned.
* **G2** is the order-bound route applied to `P∞⁺ − P∞⁻`, plus the descent of units (Galois
  descent on the constants, as `descendNF_normNF_isSome` does for cyclotomic constants).
* **G5** is engineering: `LC 0` over `NFC.NF f` requires the base-curve layer (`curveOps`,
  `Torsion/` oracle over `N`) with a number-field parameter. The oracle side exists
  (`kzDecide` works in `Kₘ ⊗ N`). An intermediate target that avoids touching `Mixed/MT*`:
  the single-exponential theorem `expGen_decides` (generic in the base, used for
  `MTower.expLift`) instantiated with base `N(x, y)`.

## 4. Work plan

| # | item | closes | size (lines of Lean) | depends on |
|---|---|---|---|---|
| W0 | **done**: residue criterion at a constant point of `exp(c x)` over `yⁿ = p`; `resTrig` | `√(x³+1)/(x sin²x)`, `…cos²x`, `√(4x³+4)/(x sin²x)`, `g/sin`, `g·cot` | 1014 written | — |
| W1 | **done** for `atan x`: the same for a primitive `θ′ = r(x)/s(x)`: `residue_prim_point` (`p′ = C η`), `hermite_prim_point` (`g = hη`: `hη(a₂/(θ−α)² + a₁/(θ−α)) = (−a₂h/(θ−α))′ + (a₁hη + a₂h′)/(θ−α)`), `MTower.no_prim_ratfunc` (transcendence by `transcendental_primitive` twice and `eq_zero_of_deriv_eq_proper_fraction`); certificate `((a₁g + a₂(g/η)′)/η)′ ≠ 0`, all data rational. `not_elementary_prim_curve` is stated for any proper `r/s` with squarefree `s`; the reading `resAtanD` only for `atan x` (`r/s = 1/(x²+1)`). Left: `atan` of a polynomial (`r = u′`, `s = 1 + u²`, needs `deg u′ < deg(1+u²)` and the squarefree check at run time) | `√(x³+1)/(x atan²x)`; `g/atan`, `g/atan²` | 809 written; 150 left | W0 |
| W2 | W0 with both residue terms mixed (`a₂ ≠ a₁α`, `a₂ ≠ 0`): zero test of `(a₁−a₂/α)g′ + (a₂/(cα))g″` needs `1, i` independent over `ℚ(x, y)`: linear disjointness of `ℚ(i)` and the function field (`curve_irr` over `Kc`) | `g(1/sin² + 1/sin)` | 200 | W0 |
| W3 | poles of order ≥ 3 (iterate `hermite_exp_point`), several nodes in `g` (any algebraic `g`: replace `exists_kumBase` by `HasBase`/`curveCertC`) | `g/sin³`, nested radicals | 300 | W0 |
| W4 | G5 for one exponential: `expGen_decides` (`Mixed/ExpGen.lean`, generic in the base `F₀`, hypothesis `ExpLift F₀ t η P`) over `F₀ = N(x, y)`; it needs the Risch equations `y′ + i m y = Λ` on the curve with a number-field coefficient: either the curve layer over `N`, or the real form `u′ − m v = Λ₁`, `v′ + m u = Λ₂` over ℚ-codes (a 2×2 system on a curve; the system solvers `primSysC` are for tower levels) | `√(x³+1) sin x` (N), `(√(x³+1) sin x)′` (E) | 3000–5000 | the RDE on the curve (`Mixed/MTRde0`) |
| W5 | G1.1 quotient certificates for `n = 4, 6` and for `n = 2` hyperelliptic with a degree-2 map to a genus-1 curve (`A(t) = B(t²)`) | part of the `kyDecide` exception | 1500 | `ky_decided_rel`, `certQ`, `kyIndep3` |
| W6 | G2: `twoPlaceCert_exists` by the order-bound route | removes "certificate generation not automated / no existence theorem" for `θ² = Q` | 2500 | `KFSpec`, `NKCertKF` |
| W7 | G3: `torsOracleK` for plane curves over `Kₘ` | `hunits` for general non-Kummer `θ` | 6000+ | W6, `Torsion/CertExistsFinal` |
| W8 | G1.2 Manin map on divisors of `θⁿ = A`, soundness; completeness under `MKTsup` | the whole `kyDecide` exception, conditionally | 4000 | `Algebraic/Super*` |
| W9 | G4 curves over `ℚ(λ)` | new input class (`√(x³ + log 2)`-type constants) | 1500 | front end |

Order: W5 next (the first torsion-theoretic item with a bounded size and existing certificates
on the quotient), then W6. W2/W3 are small extensions of what was written and can be done on
demand. W4 is the complete answer to the `slow.txt` class (both answers) and is independent of
the torsion theory; it competes with W5 for the next slot only if inputs of that class matter
more than the Mordell–Weil exceptions.

Estimates of W4–W9 are from reading statements and file sizes of the analogous existing pieces,
not from a design; the routes of §3 marked "to check" are unverified.

## 5. Why W0 (and W1) were chosen first

It is the only item that closes listed undecided inputs within one session, it settles the
question asked about `slow.txt` (front end, not torsion) with a theorem rather than a remark, and
its field-level core (`MTower.no_liouville_exp_curve`: a Liouville form in `F(θ)`, `F` the
function field of a curve over the constants of the ambient field) is the residue step that W4
also needs. It answers *not elementary* only; the complement (`w` constant) is undecided there
and falls through to the other routes.

## Session 2 (2026-12-01, on main 7a2b34d)

### The check asked for: square roots of degree ≥ 5 do reach the Mordell–Weil exception

`kxDecideC` (`Mixed/KXCodes.lean`) has no condition on `deg A`: when a pole class and `P₊ − ∞`
are both certified non-torsion it returns `none` whatever the degree. Only the completeness layer
(`kxInputCheck`: `degG A = 3`) is cubic. Measured with `rtb` at 7a2b34d:

| input | `--ref` | default |
|---|---|---|
| `sqrt(exp(3*x)-exp(x)+x^2)/(x*(exp(x)-1))` | not elementary | not elementary |
| `sqrt(exp(5*x)-exp(x)+x^2)/(x*(exp(x)-1))` | outside | no answer at this bound |
| `sqrt(exp(4*x)-exp(x)+x^2)/(x*(exp(x)-1))` | outside | no answer at this bound |
| `sqrt(exp(5*x)-exp(x)+1)/(exp(x)-1)` (constant curve) | not run | no answer within 16 s |
| `sqrt(exp(5*x)+x*exp(x)+1)/(exp(x)-2)` | not elementary (non-constant residue) | not elementary |

So the genus-2 exception is a real undecided input class, and so is the genus-1 quartic (two
places at infinity; the README's "transformation of `θ² = A`, `deg A = 4`, to Weierstrass form").

### W5 as planned in session 1 is withdrawn

The quotient certificate does not see the exception. For `θⁿ = A` the integrand is split into
its `θʲ` components; a component with `gcd(j, n) > 1` already lives on the quotient
(`root_reduce`, `kr_decidedG`), and for `gcd(j, n) = 1` the residue divisor is
`∑ₖ ζ^{jk} (Pₖ)`, whose push-forward to every proper quotient `θ'ᵈ = A` is `0`. The relation
question for those components lives in the new part of the Jacobian, where a quotient gives no
information. For square roots of degree ≥ 5 there is no quotient at all. W5 is replaced by W5′.

### W5′: a Manin certificate from a Pell equation (no curve theory, no kernel theorem for soundness)

Setting: `θ² = A(t)`, `A ∈ F[t]` of degree `2g+1`, `(F, δ)` the differential field of the lower
level, points `P_j = (c_j, y_j)` with `δ c_j = 0`. A relation `∑ n_j (P_j − ιP_j) ∼ 0` is a
function `U = p + qθ`, `p, q ∈ F̄[t]`, with `p² − A q² = κ ∏ (t − c_j)^{2 n_j}`. The derivations
`∂ = d/dt` and `δ` (coefficientwise) commute, so `δ(∂U/U) = ∂(δU/U)`. With

    ∂U/U = ∑ n_j/(t − c_j) + ∑ n_j y_j/((t − c_j) θ) + R/θ,   deg R ≤ g − 1,
    δU/U = δκ/(2κ) + Q/θ,                                     deg Q ≤ g,

the compatibility is the polynomial identity

    Q′A − ½ Q A′ = ∑ n_j B_j + (δR) A − ½ R δA,   B_j = (A δy_j − ½ y_j δA)/(t − c_j).

It is linear in the unknowns `(Q, R, δR)`: `3g+1` equations, `3g+1` unknowns. When the matrix is
invertible, `R = ∑ n_j ρ_j`, `δR = ∑ n_j σ_j` with `ρ_j, σ_j ∈ F^g` computed by linear algebra in
the code field, and a relation forces `∑ n_j (δρ_j − σ_j) = 0`: the vectors
`m(P_j) = δρ_j − σ_j` are a Manin map. When the matrix has a kernel, the kernel coordinates are
unknown functions and one more differentiation eliminates them.

Checked by computation (`agents/a53/s2/manin.py`, `manin2.py`, sympy):
* `g = 1`, `y² = t³ − t + X²`: `m(1, X)/m(0, X) = (3X² − 1)/2`, equal to the ratio of the
  README's `mu Q = 4(1 − 3X²)/(X(27X⁴ − 4))` and `mu P = −8/(X(27X⁴ − 4))`.
* `g = 2`, `y² = t⁵ − t + X²`, points `(1, X)`, `(0, X)`: the matrix has rank 6 of 7; after
  eliminating the kernel coordinate the condition is
  `30 N X⁴ − 5 N X² + 6 N − 24 μ = 0`, which forces `N = μ = 0`. So
  `∫ √(e⁵ˣ − eˣ + x²)/(x(eˣ − 1))` is expected not elementary, and this route would prove it.
* Rank of the matrix on other families: `t⁵ − t + X² + X t(t−1)`: 7 of 7; `t⁵ + X t³ + X²`:
  7 of 7; `t⁵ + X t + 1`: 6 of 7; `t⁷ − t + X² + X t(t−1)`: 9 of 10; `t³ + X`: 3 of 4.
  The kernel case is therefore the general case and must be part of the certificate format.

Proved this session (`Mixed/PellManin.lean`, standard axioms, 107 lines, no input reached):
`pell_deriv`, `pell_logDeriv_mul`, `pell_logDeriv`, `logDeriv_comm`, `pell_compat` — the
identities `dU/U = (dK·qθ + 2 dp·K − p·dK)/(2qθK)` for any derivation `d` and
`δ(∂U/U) = ∂(δU/U)`, in a commutative ring or a field.

Left, in order:

| # | item | size |
|---|---|---|
| a | from `pell_logDeriv` to the two displayed forms: `q ∣ ∂p·T − p·(∑ n_j T/(t − c_j))`, `T = ∏(t − c_j)`, degree bounds of `S`, `Q` (needs `q(c_j) ≠ 0`, `gcd(p, q) = 1`, `deg p`, `deg q` from the Pell equation), values `S(c_j) = n_j y_j ∏_{i≠j}(c_j − c_i)` | 600 |
| b | the bridge: a function with the divisor of `hnorel` in `kxe_norel` (`S.ordAt`, `dK`, `dZ`) is `U/∏(t − c_j)^{n_j}` with `U` as above (`integral_of_regular'`, conjugation `θ ↦ −θ`, `const_of_ordAt_zero` in `Algebraic/Super*`); the derivation `δ` on `C⟮x⟯⟮y⟯` with `δ x = 0` | 800 |
| c | the certificate: executable linear solve over the code field, a format for the kernel case (a list of derived relations, each a linear combination or a derivative of earlier ones), soundness | 800 |
| d | wiring into `kxDecide` after the relation search, examples, CLI | 500 |
| e | completeness: the theorem of the kernel as a named Prop, as `MKT` | 200 |

The same construction covers even degree (`deg A = 2g + 2`, two places at infinity, with one more
point) and is the natural route for the quartic genus-1 inputs above. For `θⁿ = A`, `n > 2`,
the Pell equation becomes a norm equation of degree `n`; not designed.

The rest of the ranking is unchanged: W6 after W5′; W1's leftover (`atan` of a polynomial) on
demand.

## Session 3 (2026-12-01, clone at 7a2b34d plus `PellManin.lean`)

### Step (b) is smaller than estimated

`principal_cert` (`Algebraic/SuperPrincipalSem.lean`) already turns a principal divisor
(`IsPrincipalS`) into a polynomial `W = ∑ Wᵢ(x) yⁱ` with a weight bound and jet conditions
`VanishAtN` at the points. So the bridge needs no new order theory: about 270 lines instead of
800, written and proved.

* `Mixed/PellBridge.lean` (159 lines): `wOf p q = p + q y`, `norm_dvd_of_vanish` (the norm
  `p² − A q²` vanishes to the order of `W` at a point, `p + qβ = 0` there, one more order when
  `q` vanishes at the abscissa), `prod_pow_dvd`, and **`pell_of_vanish`**: from the weight bound
  and the jet conditions, `p² − A q² = κ ∏(x − cⱼ)^{2nⱼ}`, `κ ≠ 0`, `q(cⱼ) ≠ 0`,
  `p(cⱼ) + q(cⱼ)βⱼ = 0`. Polynomials over a field only.
* `Mixed/PellPrincipal.lean` (107 lines): **`Differential.SuperData.pell_of_principal`**: on
  `y² = A(x)` over `C`, `deg A = 2g+1`, if `∑ 2nⱼ(Pⱼ) − (2∑nⱼ)∞` is principal (`IsPrincipalS`,
  points over an algebraically closed `K ⊇ C`), then `p, q ∈ C[x]` exist with `deg p ≤ ∑nⱼ`,
  `q = 0 ∨ deg q + g + 1 ≤ ∑nⱼ` and the Pell data above over `K`.

Not written, the last link of (b) (estimate 150 lines): from the hypothesis of `kxe_norel` (a
function `f` with `ordAt f = N·dK + μ·dZ` at every finite point) to `IsPrincipalS` of
`f · ∏(x − c_q)^{N m_q} · x^{|μ|}`, by `ordAt_X_sub` (`Algebraic/SuperAbelCore.lean`),
`ordAt_mul`, `ordAt_pow`; the same reading of the divisor is done for cubics in
`hnorel_of_group` (`Mixed/KXAbel.lean:84`). Note that `P₊ = (0, β₀)` has `β₀ ∈ K`, so the Pell
data are over `K`, which is a differential field in the `kx` setting (`hK`).

### Step (a), part

* `Mixed/PellCompat.lean` (53 lines): `Wd d p q A = 2A(p·dq − dp·q) + pq·dA`;
  **`pell_compat_ring`**: for two commuting derivations of a commutative ring,
  `2AK·d₂W₁ − W₁(d₂A·K + 2A·d₂K) = 2AK·d₁W₂ − W₂(d₁A·K + 2A·d₁K)`, `K = p² − Aq²`, by `ring`.
  So the compatibility needs no field and no `θ`; `pell_logDeriv`/`pell_compat` of session 2
  explain it but are not on the proof path any more. **`Wd_dvd`**: if `K = kE`, `dK·T = K·u`
  and `q` is coprime to `E`, then `E ∣ W_d·T` (existence of `Q = W_δ/(2K)` and
  `S = W_∂T/(2K)`).

Left in (a) (estimate 350 lines): the two instances of `Wd_dvd` on `K[x]` (`d = d/dx` with
`T = ∏(x − cⱼ)`, and the coefficientwise `δ` with `T = κ`, `δcⱼ = 0`), `IsCoprime q E` from
`q(cⱼ) ≠ 0`, the degree bounds `deg Q ≤ g`, `deg S ≤ g + r − 1` from `deg p`, `deg q`, the values
`S(cⱼ) = nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)`, and the substitution of `W_δ = 2KQ`, `W_∂ T = 2KS` into
`pell_compat_ring` to get the displayed linear identity of session 2.

### Step (c): not started

The certificate format for a matrix with a kernel is still to be designed; both target inputs
need it for a different reason each:
* `sqrt(exp(5*x)-exp(x)+x^2)/(x*(exp(x)-1))`: rank 6 of 7 (session 2), so one elimination step.
* `sqrt(exp(4*x)-exp(x)+x^2)/(x*(exp(x)-1))`: even degree. `principal_cert`, `degree_eq'` and
  all of `Algebraic/Super*` assume `gcd(n, deg p) = 1`, so the quartic is outside the curve
  layer the bridge uses. It needs either a Möbius change of `t` moving a rational branch point
  to infinity (I did not check whether `t⁴ − t + x²` has one over `ℚ(x)`) or the non-Kummer
  layer. This target is not reachable by the Pell route as built; unless such a branch point
  exists it belongs to G2.

Revised sizes for W5′: (b) 270 done + 150 left; (a) 53 done + 350 left; (c) 800; (d) 500.

## Session 4 (2026-12-01)

### Design of (c): the certificate, kernel case included

**What (a) delivers** (`Mixed/PellLinear.lean`, `pell_linear`, proved). Over the differential
field `(K, δ)`, for Pell data `p² − A q² = κ E`, `E = ∏(X − cⱼ)^{2nⱼ}`, `T = ∏(X − cⱼ)`,
`δcⱼ = 0`, `q(cⱼ) ≠ 0`: polynomials `S₂`, `Q₁` with

    (L)  2A·δS₂ − S₂·δA = T·(2A·Q₁′ − Q₁·A′),        (V)  q·S₂ = 2p′T − p·u,  E′T = E·u,

hence `S₂(cⱼ) = βⱼ u(cⱼ) = 2nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)` (from `p(cⱼ) = −q(cⱼ)βⱼ`), and
`deg S₂ ≤ g + r − 1`, `deg Q₁ ≤ g` (`r` points). This replaces the form with `R`, `B_j` of
session 2: the unknowns are the coefficients of `S₂` and `Q₁`, and the values (V) are rows of
the same kind as the others.

**Unknowns.** `s ∈ K^{g+r}` (coefficients of `S₂`), `y ∈ K^{g+1}` (coefficients of `Q₁`),
`n ∈ ℤ^r` (constants: `δn = 0`). Put `z = (s, n) ∈ K^{g+2r}`.

**Data computed from the input, over the code field `F ⊆ K`** (matrices of polynomials'
coefficients): `M_y`, `M_s`, `M_δ` with (L) ⟺ `M_δ·δs + M_s·s = M_y·y` (`3g + r + 1` rows),
and the value rows `V_j·s = 2βⱼT_j(cⱼ)·nⱼ`.

**A certificate is a list of steps, each producing a row `a ∈ F^{g+2r}` with `a·z = 0`:**

| step | data | check | row produced |
|---|---|---|---|
| `val j` | — | — | `(V_j, −2βⱼT_j(cⱼ)e_j)` |
| `alg w` | `w ∈ F^{3g+r+1}` | `w·M_y = 0`, `w·M_δ = 0` | `(w·M_s, 0)` |
| `lin λ` | `λ` on earlier rows | — | `∑ λᵢ aᵢ` |
| `diff i w` | earlier row `aᵢ = (a_s, a_n)`, `w` | `w·M_y = 0`, `w·M_δ = a_s` | `(δa_s − w·M_s, δa_n)` |

(`diff`: from `a_s·s + a_n·n = 0`, `δ(a_s)·s + a_s·δs + δ(a_n)·n = 0`, and
`a_s·δs = w·M_δ·δs = −w·M_s·s` by (L) and `w·M_y = 0`.)
**Final check:** `r` of the produced rows have `s`-part `0` and their `n`-parts form a matrix of
non-zero determinant; then `n = 0`. **Side checks, explicit in the certificate:** `δcⱼ = 0` for
every pole abscissa, `βⱼ² = A(cⱼ)`, `βⱼ ≠ 0`, the `cⱼ` distinct, `deg A = 2g + 1`.

**Soundness** is an induction on the list (each rule preserves `a·z = 0` for every solution of
(L), (V) with `δn = 0`); with the bridge (`pell_of_principal`) and `pell_linear` it gives: no
`n ≠ 0` with `∑ 2nⱼ(Pⱼ) − (2∑nⱼ)∞` principal, `nⱼ ≥ 0`. Signs and zero entries of `n`: the
divisor `N·Δ + μ·δ₀` is read with `Pⱼ` or `ιPⱼ` according to the sign, so the certificate is
run for each sign pattern (four for `r = 2`), points with `nⱼ = 0` dropped.

**Completeness** is not claimed. The rules are exactly prolongation of the linear differential
system; when the Manin map of the curve separates the classes a certificate of length at most
`2g + r` exists (one `diff` per dimension of `H¹_dR`), which is the theorem of the kernel.

The example of session 2 in this format (`y² = t⁵ − t + X²`, points `(1, X)`, `(0, X)`): the
matrix has a one-dimensional kernel, one `diff` step eliminates it, and the final rows are
`(30X⁴ − 5X² + 6, −24)` and its derivative `(120X³ − 10X, 0)`, determinant `24(120X³ − 10X) ≠ 0`.
(These numbers are from the session-2 computation in the `R`, `B_j` form, not recomputed in the
`S₂` form.)

### The quartic target belongs to G2

`t⁴ − t + x²` has no root in `ℚ(x)`: a root is integral over `ℚ[x]`, so a polynomial `r(x)`;
`deg r ≥ 1` gives `deg r⁴ = 4 deg r ≠ 2`, and a constant `r` gives `r⁴ − r + x² ≠ 0`. So there is
no rational branch point to move to infinity, `gcd(2, deg) = 2` stays, and
`sqrt(exp(4*x)-exp(x)+x^2)/(x*(exp(x)-1))` is outside `Algebraic/Super*`: it is a G2 input
(two places at infinity), not a W5′ target.

### Proved in session 4

* `Mixed/PellLinear.lean` (116 lines): the derivations `dX = d/dX` and `dC` (coefficients,
  `dC X = 0`) of `K[X]`, `dC_dX` (they commute), and **`pell_linear`**: for
  `p² − A q² = κE`, `κ ≠ 0`, `E ≠ 0`, `dC E = 0`, `dC T = 0`, `E′T = Eu`, `IsCoprime E q`:
  `S₂`, `Q₁` with `W_∂·T = K·S₂`, `W_δ = K·Q₁`, (L) and `q·S₂ = 2p′T − p·u`.
* `Mixed/PellTwo.lean` (92 lines): **`pell_two`**: the instance for two points
  `E = (X − c₁)^{2n₁}(X − c₂)^{2n₂}`, `c₁′ = c₂′ = 0`, with the values
  `S₂(c₁) = 2n₁β₁(c₁ − c₂)`, `S₂(c₂) = 2n₂β₂(c₂ − c₁)`.

### Left after session 4

| item | content | estimate |
|---|---|---|
| a, degrees | `deg S₂ ≤ g + 1`, `deg Q₁ ≤ g` from `W_∂T = KS₂`, `W_δ = KQ₁`, `deg p ≤ n`, `deg q ≤ n − g − 1`: needs `natDegree (dC z) ≤ natDegree z` and the case `deg q = 0` | 100 |
| a, `r` points | `pell_two` is for `r = 2` only; general `r` needs `E′T = Eu` for a finite product with `u(cⱼ) = 2nⱼ∏_{i≠j}(cⱼ − cᵢ)` | 120 |
| b, last link | `kxe_norel` hypothesis → `IsPrincipalS` (not started; `hnorel_of_group` in `Mixed/KXAbel.lean:84` is the model) | 150 |
| c | checker and soundness of the certificate above | 800 |
| d | wiring into `kxDecide`, CLI | 500 |

## Session 5 (2026-12-01)

### Correction of the session-2 numbers for the quintic

The condition `30NX⁴ − 5NX² + 6N − 24μ = 0` reported in session 2 (and repeated in session 4)
is wrong. `manin2.py` took the first answer of sympy's `solve` without checking it; substituted
back it leaves the residual `−N t³`, so it was not a solution. The conclusion `N = μ = 0` stands,
but for a different and simpler reason, recomputed in the `S₂`/`Q₁` form with rank checks
(`agents/a53/s2/manin4.py`, `cert5.py`):

* Target `y² = t⁵ − t + X²`, points `(1, ±X)`, `(0, ±X)`: the system (L) + (V) has 11 equations
  in 11 unknowns, rank 10, augmented rank 11. Its one left null vector gives the **algebraic**
  relation `±2NX = 0` in all four sign patterns. No `diff` step is needed.
* The functional is explicit and the same for the four sign patterns:
  `φ(P) = ∑_{i ≤ 4} P_i + (1 − X²) ∑_{5 ≤ i ≤ 8} P_i`, `ν₁ = 2X`, `ν₂ = 0`. The three families of
  conditions of `alg_cert_sound` were checked symbolically.
* With `N = 0` the remaining system for `μ` alone needs one `diff` step (final condition
  `−48μ/(35X³) = 0`); this case is not needed: a relation with `N = 0` or `μ = 0` is a torsion
  statement about one class, which the existing oracle has already excluded in the exception.
* Positive control: on `y² = t³ + Xt² + Xt + X²` the function `U = ½t(t−1) + t + X + θ` has norm
  `¼t²(t−1)²`, i.e. a true relation with `n = (1, 1)` at `(1, −(1+X))`, `(0, −X)`. The system is
  consistent there (rank 8 of 8, unique solution, `δs = s̃`): the method does not exclude it.

`r = 2` suffices for the target: `x` in the denominator is an element of the base field, the only
pole in `t = eˣ` is `t = 1`, and the second point is `P₊` above `t = 0`.

### Proved in session 5

* `Mixed/PellDegree.lean` (166 lines): `coeff_dC`, `natDegree_dC_le`, `natDegree_WdC_le`,
  `natDegree_WdX_lt`, **`pell_two_deg`**: `pell_two` with `deg S₂ ≤ g + 1`, `deg Q₁ ≤ g`
  (hypotheses `deg A = 2g+1`, `deg p ≤ n₁+n₂`, `deg q + g + 1 ≤ n₁+n₂`).
* `Mixed/PellCert.lean` (114 lines): **`alg_cert_sound`** (the step `alg` with the value rows:
  a linear functional `φ` with `φ(2A Xᵏ) = 0` (`k ≤ g+1`),
  `φ(T(2A(Xᵏ)′ − XᵏA′)) = 0` (`k ≤ g`), `φ(Xᵏ δA) = ν₁c₁ᵏ + ν₂c₂ᵏ` (`k ≤ g+1`) gives
  `ν₁S₂(c₁) + ν₂S₂(c₂) = 0`), **`pell_two_alg`**, and **`pell_two_none`**: with `ν₂ = 0 ≠ ν₁`,
  Pell data at two points force `n₁ = 0`.
* Linter: `PellLinear`, `PellTwo`, `PellDegree`, `PellCert` build without warnings (unused simp
  arguments removed, `linter.unusedSectionVars` off as elsewhere in the project, one long
  line). Left: a deprecated `if_pos` in `PellBridge.lean:155` and `push_neg` in
  `PellPrincipal.lean:84`.

### Left for the target `sqrt(exp(5*x)-exp(x)+x^2)/(x*(exp(x)-1))`

| item | content | estimate |
|---|---|---|
| b, last link | `kxe_norel` hypothesis → `IsPrincipalS`, per sign pattern | 150 |
| glue | `pell_of_principal` (`r = 2`, `Fin 2`) → hypotheses of `pell_two_none` over `K`; `φ` from a weight list, its conditions as a Boolean check over the code field | 250 |
| d | call in `kxDecide`'s exception branch, example theorem, CLI | 400 |

Not needed for the target and not formalised: the `diff` step, `r > 2` points, completeness.

## Session 6 (2026-12-01)

### Proved: the glue

* `Mixed/PellGlue.lean` (95 lines): `PellManin.phiW w` (the functional `P ↦ ∑ wᵢPᵢ` of a weight
  list) and **`Differential.SuperData.no_principal_two`**: on `y² = A(x)` over `C`,
  `deg A = 2g+1`, points `(c₁, β₁)`, `(c₂, β₂)` over an algebraically closed differential `K ⊇ C`,
  `c₁ ≠ c₂`, `c₁′ = c₂′ = 0`, `βⱼ ≠ 0`: if a linear functional satisfies the three families of
  conditions with `ν₁ ≠ 0`, then `2n₁(P₁) + 2n₂(P₂) − 2(n₁+n₂)∞` is not principal
  (`¬IsPrincipalS`) for `n₁, n₂ > 0`. Composition of `pell_of_principal`, `pell_two_deg`,
  `pell_two_none`.
* `Mixed/PellGlueC.lean` (87 lines): `phiW_map`, `dC_map`, and
  **`no_principal_two_code`**: the same with a weight list `w : List C`, `c₁, c₂, ν₁ ∈ C` and the
  conditions as `(g+2) + (g+1) + (g+2)` equalities between elements of `C` (hypothesis
  `(algebraMap C K a)′ = algebraMap C K a′`). For the target: `w = [1,1,1,1,1,1−X²,1−X²,1−X²,1−X²]`,
  `ν₁ = 2X`, `c₁ = 1`, `c₂ = 0`.

### Not done in session 6, exactly

1. **Last link of (b)** (not started). From the hypothesis of `kxe_norel` — `f ≠ 0`, `N > 0`, `μ`,
   `ordAt f (α, β′) = N·dK c β m cl k0 (α, β′) + μ·dZ β₀ (α, β′)` at every finite point — to the
   `IsPrincipalS` of `no_principal_two_code`. For one pole `q` in the class (`r = 1` in `kx`'s
   indexing, which is the target's case): `U = f · polyX((X − c_q)^{N m_q} · X^{|μ|})` has orders
   `2N m_q` at `(c_q, β_q)`, `2|μ|` at `(0, ±β₀)` (sign of `μ`), `0` elsewhere, by `ordAt_X_sub`,
   `ordAt_mul`, `ordAt_pow`; the case `μ = 0` is excluded separately (it is the torsion of the
   class, already certified non-torsion). Two sign patterns of `μ`; the sign of `β_q` is fixed by
   `dK`. A class with several poles gives more than two points and needs `pell_two` for `r`
   points (not written).
2. **Wiring (d)** (not started): a theorem in the shape of `kx_not_elementary_mw`
   (`Mixed/KXNotElemMW.lean`) whose hypothesis is the Boolean check of `no_principal_two_code` on
   the codes instead of the group condition; a decider in the shape of `kxDecideMW0`
   (`Mixed/KXMWDecide.lean`) that runs `kxDecide` and, on `none`, computes the weight list by
   linear algebra over the code field and checks it; the search for `w` (a left null vector) is
   untrusted. Then the front end (`frontSqrtPE…`/`uDecideSP`) and `CLI/Parse.lean`, and the four
   benchmarks. I have not read `KXNotElemMW`/`KXMWDecide` beyond their README description, so the
   400-line estimate of session 5 is not better founded than before.

## Session 7 (2026-12-01)

### Read: the form the decider needs

`kx_not_elementary_mw` (`Mixed/KXNotElemMW.lean`) lifts the Liouville form to a realization
`TE : MTower Fc ks (constants E) E` (`kqm_lift`) and calls `kx_forward_mw`
(`Mixed/KXForwardMW.lean`, 273 lines) with the group condition `hgrpK`. There:
* `C = TE.F m` (the level below the exponential), `K = AlgebraicClosure (TE.F m)`;
* abscissae `xK q = algebraMap (TE.F m) K (sem (kqC … q))`, ordinates
  `βK q = c_q · prodRoots rtsK … · algebraMap (…)` in `K` (not in `C` in general);
* `b0K ∈ K` with `b0K² = A(0)`; the group condition is quantified over `N > 0` and all `μ : ℤ`;
* the cubic enters only through `hdeg3'` and `kxe_norel_group`; the generic statement underneath
  is `kxe_norel` (`Mixed/KXNoRel.lean`), whose hypothesis `hnorel` is the divisor statement.

So the wiring needs a `kx_forward_norel`: `kx_forward_mw` with `hnorel` in place of `hgrpK` and
without `hdeg3`. `K` needs the derivation of the algebraic closure (`algDifferential`,
`Elementary/AlgDeriv.lean`) with `(algebraMap C K a)′ = algebraMap C K a′`, and the constancy of
the abscissa, `(sem (kqC … q))′ = 0`, as an explicit check (it is `kxConst`-like but on the
abscissa, not on the residue).

### Proved: the last link of (b) for two points

`Mixed/PellLink.lean` (115 lines): **`Differential.SuperData.no_div_two`**: under the hypotheses
of `no_principal_two_code`, no `f ≠ 0` has
`ordAt f = n₁·(1_{P₁} − 1_{ιP₁}) + n₂·(1_{P₂} − 1_{ιP₂})` at all finite points, `n₁, n₂ > 0`
(ordinates `β₁, β₂ ∈ K`, abscissae in `C`). With `P₁` the pole (`n₁ = N m_q`) and
`P₂ = (0, ±β₀)` (`n₂ = |μ|`, the sign of `μ` choosing the ordinate) this is the hypothesis
`hnorel` of `kxe_norel` for one pole in the class and `μ ≠ 0`.

### Left, exactly

1. Adapter (est. 60 lines): `hnorel` in the literal form of `kxe_norel` (`ℚ`-casts, `dK` as a
   sum over `Fin r` with the class filter, `dZ`) from `no_div_two`, for `r = 1`, `μ > 0` and
   `μ < 0`; the case `μ = 0` from the non-torsion certificate of the class (to be located in
   `kx_forward_mw`: it is where `kxTorsC … = some none` is used).
2. `kx_forward_norel` and `kx_not_elementary_pell` (est. 300 lines, mostly a copy of
   `kx_forward_mw` with the cubic lines removed).
3. The Boolean check on codes (`w`, `ν₁` as codes of level `m`; the three families through
   `GPoly` arithmetic and `isZero`; `δc = 0` by `isZero (deriv c)`), its soundness against
   `no_div_two` (est. 250 lines), and the untrusted search for `w`.
4. Decider, front end, CLI, example theorem, benchmarks.

## Session 8 (a58, 2026-12-01, clone `rtb-a53b` at fecb109)

### Result

`sqrt(exp(5*x)-exp(x)+x^2)/(x*(exp(x)-1))` is decided *not elementary* in the four modes
(default, `--total`, `--ref`, `--nocert`), in about 0.3 s (1 s in `--total`). The four steps left
after session 7 are done, with one change of design: the torsion oracle is not used.

### Change of design: `n₂ = 0` in the Pell chain, no torsion oracle

Session 7 planned the case `μ = 0` of `hnorel` from the non-torsion certificate of the class
(`kxTorsC … = some none`). Measured: with the parameters of the examples (`[17, 19, 23]`, bound
30) the oracle does not answer for the class on the quintic (`kxTors = none`; the order of the
reduced class exceeds the bound), so `kxDecide` returns `none` for that reason and not because
both classes are certified. With primes `5, 7` and bound 200 it answers `some none`, at a cost:
1.3–3.4 s on the target, more than 60 s in genus 3 (`t⁷ − t + x²`), and its evaluation in the
kernel (`decide +kernel`) took about 9 GB on the Mac and stalled (stopped).

The algebraic step never looked at the second point: `ν₂ = 0`. So the chain holds for `n₂ = 0`.
Edited in place (leaf files, statements only weakened in their hypotheses):
* `PellTwo.pell_two`, `PellDegree.pell_two_deg`: `hq₂`, `hp₂` and the value `S₂(c₂)` are under
  `0 < n₂` (`IsCoprime ((X − c₂)^0) q` is trivial);
* `PellCert.pell_two_none`: calls `alg_cert_sound` directly (`ν₂ = 0`), no `S₂(c₂)`;
  `pell_two_alg` (general `ν₂`) gets the hypothesis `0 < n₂`;
* `PellGlue.no_principal_two`, `PellGlueC.no_principal_two_code`, `PellLink.no_div_two`: the
  hypothesis `0 < n₂` is removed.

So `no_div_two` with `n₂ = 0` says that `P₁ − ιP₁` is not torsion: the certificate proves the
non-torsion of the class as well, and `kxe_norel` needs nothing else.

### Proved (all standard axioms; 864 lines in 7 new files)

* `Mixed/PellAdapter.lean`: `PellManin.Cert P g c₁` (the certificate as a Prop: `c₁′ = 0`,
  `∃ ν₁ ≠ 0, w`, the three families, second abscissa `0`);
  **`Differential.SuperData.hnorel_pell`**: for a class with one pole `q₀`, `Cert S.p g (c q₀)`
  gives the hypothesis `hnorel` of `kxe_norel` literally (`ℚ`-casts, `dK`, `dZ`): `μ ≥ 0` with
  the point `(0, β₀)`, `μ < 0` with `(0, −β₀)`.
* `Mixed/KXForwardPell.lean`: **`kx_forward_pell`** (the set-up of `kx_forward_mw` without the
  cubic, `kxe_norel` with `hnorel_pell`; hypotheses `cs.length = 1`, `degG A = 2g + 1`, `kxZ`,
  the certificate at the abscissa) and **`kx_not_elementary_pell`** (the certificate in every
  realization; lift by `kqm_lift`).
* `Mixed/PellCheck.lean`, over any `CField α K O`: `phiC`, `pellChk O A g c₁ ν₁ w` (the check on
  codes), **`pellChk_sound`** (`pellChk = true → Cert (toPoly M A) g (M.sem c₁)`), and the
  untrusted `pellSearch` (Gaussian elimination with the operations of `O`: a vector orthogonal
  to the `3g + 4` equation polynomials with `φ(δA) ≠ 0`).
* `Mixed/KXPellDecide.lean`: `kxPellOK` (Boolean: one pole, `kxOK`, `kxConst`, `kxRepOK`, `kxZ`,
  odd degree, `pellSearch` then `pellChk`), **`kxPellOK_not_elementary`**, `kxDecidePell`
  (`kxDecideNC`, then `kxPellOK`), **`kxDecidePell_correct`** (the statement of
  `kxDecideNC_correct`).
* `Mixed/FrontSqrtPolePell.lean`: `frontSqrtPPell` (= `frontSqrtPAuto` with `kxDecidePell`),
  `frontSqrtPPell_sound`. `Mixed/UnifiedSqrtPolePell.lean`: `uDecideSPP`, `uDecideSPP_spec`
  (the shape of `uDecideS_spec`), `frontSqrtPPell_irr`.
* `Mixed/KXPellExample.lean`: `hchk5` (`pellChk` for `A = t⁵ − t + x²`, `c₁ = 1`,
  `w = (1,1,1,1,1,1−x²,1−x²,1−x²,1−x²)`, `ν₁ = 2x`, by `decide +kernel`), `cert5`, and
  **`not_elementary_pell5`**: `∫ √(e⁵ˣ − eˣ + x²)/(x(eˣ − 1))` is not elementary on every
  realization of the tower, every check kernel-verified.
* CLI: `uDecideSPP` in place of `uDecideSP` (`refText`, route `powP`), `frontSqrtPPell` in place
  of `frontSqrtPAuto` (`poleRoute`).

### Measured (sympy prediction, then `rtb` in the four modes)

| input | algebraic certificate (sympy, `agents/a58/cand.py`) | `rtb` |
|---|---|---|
| `√(e⁵ˣ − eˣ + x²)/(x(eˣ − 1))` | yes, `ν₁ ∝ 2x/(1 − x²)` | N, four modes |
| `√(e⁵ˣ − eˣ + x²)/(x(eˣ + 1))` | yes | N, four modes |
| `√(e⁵ˣ − eˣ + 4x²)/(x(eˣ − 1))` | yes | N, four modes |
| `√(e⁷ˣ − eˣ + x²)/(x(eˣ − 1))` (genus 3) | yes (nullity 2) | N, four modes |
| `√(e⁵ˣ − e³ˣ + x²)/(x(eˣ − 1))` | no (rank 9 of 9) | undecided, as before |
| `√(e⁵ˣ − eˣ + 1)/(eˣ − 1)` (constant curve) | no (`ν₁ = 0`) | undecided, as before |
| `√(e³ˣ − eˣ + x²)/(x(eˣ − 1))` (cubic) | no | N as before (heights) |

### Left

1. **The `diff` step** (session 4's format): needed when the algebraic step alone gives no
   functional (`t⁵ − t³ + x²`, the cubic `t³ − t + x²`, `t⁵ + xt³ − xt + 1`: no functional, by sympy). It needs `pell_two` with the
   derivative of the row, i.e. the unknowns `δs`, and a certificate list instead of one `w`.
2. **Several poles in the class, or several classes** (`cs.length > 1`): `pell_two` for `r`
   points. The functional of the target reads only the first point, so for `r` poles the
   statement would be `∑ νⱼ nⱼ βⱼ ∏(cⱼ − cᵢ) = 0` and needs an independence argument on the `βⱼ`.
3. **`kxZ = none`** (`√A(0) ∉ Fₘ`) is the non-exceptional case, decided by `kxDecide` when its
   oracle answers. On the target the oracle does not answer at the bounds of the examples
   (see above), and the same is to be expected for other radicands of degree ≥ 5; `kxPellOK` could replace it there too:
   `hnorel_pell` does not need `β₀ ∈ Fₘ`, only `kx_forward_pell` takes `b₀` from
   `kx_zero_twist`. Not done.
4. Constant curves (`δA = 0`): the method gives nothing (`ν₁ = φ(δA) = 0`); Northcott/heights
   over `ℚ` in genus ≥ 2 are a different item.
5. Completeness is not claimed anywhere (`pellSearch` is a search; G1 remains open in general).

## Session 9 (a59, 2026-12-01, clone `rtb-a59` at db8c57c)

### Result

Both items left first in session 8 are done, by one chain that replaces neither file of the
algebraic chain:

* the **`diff` step**: `sqrt(exp(5*x)-exp(3*x)+x^2)/(x*(exp(x)-1))` (no algebraic functional) is
  decided *not elementary* in the four modes;
* **several poles**: `sqrt(exp(5*x)-exp(x)+x^2)/(x*(exp(2*x)-1))` (poles `t = 1`, `t = −1`,
  residues `1/2`, `1/2`: one class) is decided *not elementary* in the four modes. The candidate
  of the brief, `…/(x*(exp(x)-1)*(exp(x)-2))`, is already decided *not elementary* on main (by
  `uDecideSPP`; my reading, not checked in the code: `A(2) = 30 + x²` is not a square, so the
  residue at `t = 2` is not constant and the pole is not in a Mordell–Weil class).

### The design that was formalised (simpler than session 4's table)

Session 4's rows had an `s`-part and an `n`-part, value rows `val j`, and a final determinant.
None of this is needed:

1. **The system is (L) alone.** For Pell data at `r` points (`pell_multi`): `S`, `Q` with
   `deg S < g + r`, `deg Q ≤ g`,
   `(L) 2A·δS − S·δA = T·(2A·Q′ − Q·A′)`, `T = ∏(X − cⱼ)`, and `S(cⱼ) = 2nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)`
   where `nⱼ > 0`. A *row* is `a ∈ F^{g+r}` with `a·s = 0` (`s` the coefficients of `S`).
2. **One rule.** From a derivable row `a` (a linear combination of earlier rows; `a = 0`
   allowed) and weights `w` with `φ_w(2A Xᵏ) = aₖ` (`k < g + r`),
   `φ_w(T(2A(Xᵏ)′ − XᵏA′)) = 0` (`k ≤ g`): the row `aₖ′ + φ_w(Xᵏ δA)`. (`a·s = 0` gives
   `a′·s + a·δs = 0`; `φ_w` of (L) gives `a·δs = ∑ sₖ φ_w(Xᵏ δA)`.) With `a = 0` it is the
   algebraic step of session 5.
3. **Final check**: the row `ν(1, c, c², …)`, `ν ≠ 0`, is derivable for the abscissa `c` of one
   pole of positive multiplicity. Then `S(c) = 0`, so `n = 0` at that pole: contradiction. No
   value row, no determinant, no independence of the `βⱼ`, no sign pattern (the ordinates do not
   enter the certificate), and points of multiplicity `0` are allowed, so the poles outside the
   class and the point above `t = 0` with `μ = 0` are covered by the same certificate (the
   non-torsion of the class comes with it, as in session 8).

The value rows are redundant in principle: `S dt/(Tθ)` is a differential of the third kind, (L)
says that its `δ`-derivative is exact, and residues commute with `δ`, so `δ(S(cⱼ)/βⱼ) = 0` is a
consequence of (L). Checked on five curves (`t⁵ − t³ + X²`, the cubic, `t⁵ + Xt³ − Xt + 1`,
`t⁷ − t³ + X²`, the control): with or without the rows `2A(cⱼ)(δS)(cⱼ) = δA(cⱼ)S(cⱼ)` the ranks
are the same at every round.

### Computed first (sympy, `agents/a59/diffcert.py`, `ctl.py`, `two.py`, `three.py`)

Prolongation over `ℚ(X)`: `R₀` = rows of the algebraic step, `R_{i+1} = R_i +` the rows of rule
2 for `a ∈ R_i`; stop when the rank is stable; "closes" = `(1, c, c², …) ∈ R`.

| curve, points | rank of `R` by round | closes |
|---|---|---|
| `t⁵ − t + X²`, `1, 0` (run with the value rows only) | 2, 3, 4 of 4 (the point `1` at round 0) | yes |
| `t⁵ − t³ + X²`, `1, 0` | 2, 4 of 4 | yes (the target) |
| `t³ − t + X²`, `1, 0` (cubic) | 1, 2, 3 of 3 | yes |
| `t⁵ + Xt³ − Xt + 1`, `1, 0` | 2, 4 of 4 | yes |
| `t⁷ − t³ + X²`, `1, 0` | 3, 5 of 5 | yes |
| `t⁵ − t³ + 4X²`, `1, 0`; `t⁵ − Xt³ + (X−1)t + X²`, `1, 0`; `t⁵ − t³ + X²`, `−1, 0` | 2, 4 of 4 | yes |
| `t⁵ − t + X²`, `1, −1, 0` | 2, 3, 4, 5 of 5 | yes (the two-pole target) |
| `t⁷ − t + X²`, `1, −1, 0` | 3, 4, 5, 6 of 6 | yes |
| `t⁵ − t + 1` (constant curve), `1, 0` | 0 | no (`δA = 0`: nothing, as expected) |
| **control** `t³ + Xt² + Xt + X²`, `1, 0` (true relation, session 5) | 1, 2, 2 of 3 | **no**, as it must |
| the control curve with the points `2, 0` | 1, 2, 3 of 3 | yes |
| `t⁵ − t³ + X²`, `1, −1, 0` | 2, 4, 4 of 5 | **no** |
| `t³ − t + X²`, `1, −1, 0` | 1, 2, 3, 3 of 4 | **no** |

The last two are not failures of the method: there is a true relation. On `y² = t⁵ − t³ + X²`
the function `y − X` has divisor `3(0, X) + (1, X) + (−1, X) − 5∞`, so
`(P₁ − ιP₁) + (P₋₁ − ιP₋₁) + 3(P₀ − ιP₀) ~ 0`; on the cubic the three points are collinear
(`y = X`). The rank stops one short of full in both, which is what the theorem of the kernel
predicts (one relation). So `sqrt(exp(5*x)-exp(3*x)+x^2)/(x*(exp(2*x)-1))` and
`sqrt(exp(3*x)-exp(x)+x^2)/(x*(exp(2*x)-1))` are relation cases (`N·Δ + μ·δ₀ ~ 0` with
`(N, μ) = (1, 3)` resp. `(1, 1)`); `rtb` does not answer them (before and after), and whether
they are elementary is not settled here (`½·log((θ − x)/(θ + x))` has the right residues at
both poles in the first one; the remainder was not examined).

### Proved (standard axioms; 10 new files, 1954 lines; nothing upstream edited)

* `Mixed/PellMulti.lean`: `dC_prod_eq_zero`, `derivative_prod_pow_mul`
  (`E′T = E·∑ eⱼ∏_{i≠j}(X − cᵢ)`), **`pell_multi`**: `pell_two` + `pell_two_deg` for `r`
  points (`Fin r`), multiplicities `0` allowed.
* `Mixed/PellDiff.lean`: the inductive `PellManin.Der P T g n a` (derivable rows: `zero`, `add`,
  `smul`, `diff`, `congr` on the first `n` coordinates), **`Der.sound`** (derivable rows vanish
  on every solution of (L) with the degree bounds, over any differential `K ⊇ C` whose
  derivation extends that of `C`), `PellManin.CertD P g ts c`, **`pell_multi_none`** (Pell data
  at the points `ts` have multiplicity `0` at the point read by the certificate).
* `Mixed/PellMultiLink.lean`: **`no_principal_multi`**, **`no_div_multi`** (no `f ≠ 0` with
  `ordAt f = ∑ⱼ nⱼ(1_{Pⱼ} − 1_{ιPⱼ})`, `n_{j₀} > 0`).
* `Mixed/PellMultiAdapter.lean`: **`hnorel_multi`**: the hypothesis `hnorel` of `kxe_norel`,
  literally, for a class containing a pole `q₀` of non-zero multiplicity, from
  `CertD S.p g (0 :: poles) c_{q₀}`. All the poles are points (multiplicity `N·m_q` in the class,
  `0` outside), plus `(0, ±β₀)` with multiplicity `|μ|`.
* `Mixed/PellDCheck.lean`: `pellDChk O A g ts c steps mu` (a step is `(lam, w, row)`: the
  combination, the weights, and the row it produces, compared coordinatewise so that later steps
  use the normalized codes of the search), **`pellDChk_sound`**; the untrusted, bounded
  `pellDSearch` (the prolongation above by Gaussian elimination on the codes; a row is kept when
  it raises the rank; see "Left", item 2, for the bounds).
* `Mixed/KXForwardPellD.lean`: **`kx_forward_pellD`**, **`kx_not_elementary_pellD`**:
  `kx_forward_pell` without `cs.length = 1`, for a pole `q₁` with `kxMNm ≠ 0` and the
  certificate reading `c_{q₁}`.
* `Mixed/KXPellDDecide.lean`: `kxPellTs`, `kxPellD1`, `kxPellDOK` (some pole `q₁` of non-zero
  multiplicity has a certificate), **`kxPellDOK_not_elementary`**, `kxDecidePellD` (answers only
  *not elementary*; no bound), **`kxDecidePellD_correct`**.
* `Mixed/FrontSqrtPolePellD.lean`: `frontSqrtPellD`, **`frontSqrtPellD_sound`**;
  `Mixed/UnifiedSqrtPolePellD.lean`: `runSqrtPD`, `uDecideSPPD` (`uDecideSPP`, then the
  certificate once on the first candidate), **`uDecideSPPD_spec`** (the shape of
  `uDecideS_spec`).
* `Mixed/KXPellDExample.lean`: **`not_elementary_pellD53`**
  (`∫ √(e⁵ˣ − e³ˣ + x²)/(x(eˣ − 1))`, four `diff` steps) and **`not_elementary_pellD5two`**
  (`∫ √(e⁵ˣ − eˣ + x²)/(x(eˣ − 1)(eˣ + 1))`, five steps, three points), on every realization of
  the tower, every check `decide +kernel`; `MTower.kxMNm_ne_zero` (every pole has a non-zero
  multiplicity under `kxOK`, `kxConst`, `kxRepOK`).
* CLI: `uDecideSPPD` in place of `uDecideSPP` (`refText`, route `powP`); in `poleRoute`,
  `frontSqrtPellD` after `frontSqrtPPell` at `N = 1, 2, 3`.

### Two things measured on the way

* **The certificate is run once, after the deciders with bounds.** A first version called it at
  every stage of the prefix search (`kxDecidePell` then the certificate, inside
  `frontSqrtPPellStage`): the failing search was repeated at each stage and the undecided inputs
  above went from 2.7 s to 16 s (`--ref`). `kxPellDOK` uses no bound, so it is now a separate
  front end called once (3.6 s on the same input with the final, bounded search), and nothing
  changes for an input answered by the earlier deciders.
* **Kernel evaluation.** `decide +kernel` on `kxPellDOK` (search included) exceeds 7 GB; on
  `pellDChk` with the certificate of `pellDSearch` (rational-function entries) too. What works:
  a certificate with polynomial entries (`agents/a59/certgen.py`: the same prolongation, each
  null vector scaled by the lcm of its denominators), the rows stated in the steps, and for the
  three-point example the conditions of each step checked in separate kernel reductions (peak
  5.7 GB, 2 minutes for the file). `kxMNm` does not reduce in the kernel at all, hence
  `kxMNm_ne_zero`.

### Left

1. **Relation cases** (the two inputs above): the certificate correctly does not exist; the
   relation `N·Δ + μ·δ₀ ~ 0` is explicit (`y − x`) and the answer needs the elementary side of
   the Mordell–Weil exception for genus ≥ 2 and for several poles, which is not written.
2. **The search is bounded, not complete.** A first version of `pellDSearch` had no bound and
   did not return within 150 s on
   `sqrt(exp(5*x)-x*exp(3*x)+(x-1)*exp(x)+x^2)/(x*(exp(x)-1))` (`--ref`; main: "outside" in
   15 s). Now (same session, after review): the weights are taken in a basis of the kernel of
   the `Q`-conditions computed once (`prepD`), so a round is a system of `g + r` equations;
   the rank of the rows is carried; and the search gives up (`none`) after 12 rounds, above 40
   weights, or as soon as a code of an elimination exceeds the size 250 (`szLC`: bits of the
   rational coefficients). The successful searches of the examples need a cap between 100 and
   250 with this elimination order (rows first); with the weights first one of them needs 1000.
   Measured on that input: `--ref` 16.6 s (main 15.0 s), `--nocert` 18.9 s (18.6 s), default
   "no answer at this bound" as on main; `--total` exceeds 20 s on main too. sympy closes this
   input and the search with cap 1000 and the weights first finds a certificate in 17 s
   (interpreted), so it is decidable by the method but not within the bound: a cheaper
   elimination (fraction-free, or modulo a prime in `𝔽_p(x)` and lifted) would get it.
3. **The points of the certificate are all the poles.** For poles in several classes a smaller
   system (the poles of one class) would do and would not be disturbed by a relation in another
   class. `hnorel_multi` would be the same with the class filter in the list of abscissae.
4. `kxPellDOK` tests `kxMNm ≠ 0` at run time; by `kxMNm_ne_zero` the test is redundant.
5. Unchanged from session 8: `kxZ = none` (`√A(0) ∉ Fₘ`), constant curves, completeness (the
   theorem of the kernel as a named Prop).

## Session 10 (a63, 2026-12-01, clone `rtb-a63` at 24fd8da)

### Result

* **Item 1 (the size cap).** `sqrt(exp(5*x)-x*exp(3*x)+(x-1)*exp(x)+x^2)/(x*(exp(x)-1))` is
  decided *not elementary* in the four modes (1.5 s `--ref`, 1.7 s default, 3.4 s `--total`,
  1.5 s `--nocert`; main: undecided, 16 to 21 s). The certificate search takes 20 ms and its
  check 240 ms. The checker `pellDChk` and its soundness are unchanged.
* **Item 2 (constant curves).** `sqrt(exp(5*x)-exp(x)+1)/(exp(x)-1)` is decided *not
  elementary* in the four modes (4.2 s `--ref` and `--nocert`, 8.1 s default and `--total`;
  main: time-out in `--ref` and `--nocert`). The constant curves that the new decider does not
  answer fail in under 1 s in `--ref` and `--nocert` instead of timing out.
* **Item 3 (relation cases).** Not implemented. What it needs is written below, with the two
  examples worked out by hand and measured.

### Item 1: where the time went, and what replaced the cap

Measured first, with a test executable around `pellDSearch` (compiled, not interpreted):

| what | measured |
|---|---|
| one field operation on the codes `LC 0` with `normC` | 50 to 300 µs (search of `t⁵ − t³ + x²`: 155 ms; with the arithmetic below: 3 ms) |
| `pellDSearch`, target, cap 250 / 1000 / 3000 (codes `LC 0`) | gives up in 1.6 s / 7.6 s / no end in 100 s |
| the same in fast arithmetic, cap 1000 / 3000 | gives up in 11 ms / no end in 60 s |
| `pellDChk` on the certificate with rational entries (sizes 459, 292 bits) | about 10 s |

So there were three separate costs, and none of them was the elimination being fraction-ful:

1. **The arithmetic.** The codes of level 0 go through the computable field at every
   normalisation. `Mixed/PellFast.lean`: `ℚ(x)` as a pair of dense integer polynomials
   (`Array Int`) in lowest terms; gcd by a primitive remainder sequence after a coprimality test
   modulo `2³¹ − 1` (which answers almost every gcd of the search). 50 to 100 times faster.
2. **The growth is in the algorithm, not in the entries.** `pellDSearch` solves at each round a
   system whose data are the rows of the round before, so the degrees are multiplied by about
   `n = g + r` per round (target: 6 → 40 → 300 → 1200). No cap is right for that: 250 loses the
   target, 3000 does not end. `Mixed/PellDConn.lean`, `pellDSearchC`: the linear algebra is
   done once on the data of the curve. With `Wq` the weights killed by the `Q`-conditions, one
   elimination of an `n × (d + n)` system gives a basis of `W₀` (the weights of the algebraic
   step) and weights `w_k` with `φ_{w_k}(2A Xʲ) = δ_{jk}`. Then a row `a` gives the row
   `∇a = a′ + φ_w(Xᵏ δA)`, `w = ∑ aₖ w_k`, by the step `(e_i, w, ∇a)`, with no system to solve;
   sizes add up instead of multiplying. Because `∇(f a) = f ∇a + f′ a`, differentiating each
   row found once reaches the same span as the prolongation. At most `n` rows, so the search
   ends by itself after at most `n` steps; a failing search costs what a successful one costs.
3. **The check.** `pellDChk` works on unreduced fractions; on rational entries of a few hundred
   bits it costs seconds. Every step is scaled by `lcm(denominators)/gcd(numerators)` of its
   weights (`Fast.sclFR`: the step `(f e_i, f w, ∇(f a))`), so the certificate has polynomial
   entries when the curve has. Target: check 10 s → 240 ms.

`pellDFind` (`KXPellDDecide.lean`) runs `pellDSearchC` in the fast arithmetic when the level
below the exponential is `ℚ(x)` (codes of level 0 whose normal form does not involve the curve
generator), with a cap of 100000 bits that no input met; when it gives up without an answer
(the map `Wq → Fⁿ` not onto, never seen) it runs the old prolongation in the fast arithmetic
with the old cap 250. At higher levels the old search on the codes is unchanged. A modular
search (`𝔽_p(x)`, rational reconstruction) was not needed and was not written.

Measured, search plus check (test executable), old → new:

| curve, points | old (cap 250) | new |
|---|---|---|
| `t⁵ − t³ + x²`; `0, 1` | 155 ms | 4 + 35 ms |
| `t⁵ − t + x²`; `0, 1, −1` | 1020 ms | 9 + 121 ms |
| `t⁷ − t³ + x²`; `0, 1` | 265 ms | 4 + 42 ms |
| `t⁷ − t + x²`; `0, 1, −1` | 300 ms | 6 + 45 ms |
| `t⁵ + x t³ − x t + 1`; `0, 1` | none in 505 ms (found at cap 1000 in 2.2 s) | 6 + 74 ms |
| target `t⁵ − x t³ + (x − 1) t + x²`; `0, 1` | none in 1.6 s | 20 + 239 ms |
| constant `t⁵ − t + 1`; `0, 1` | none, 29 ms | none, 2 ms |
| relation `t⁵ − t³ + x²`; `0, 1, −1` | none, 756 ms | none, 18 ms |
| relation `t³ − t + x²`; `0, 1, −1` | none, 501 ms | none, 8 ms |

**Order of the deciders.** On the target, `uDecideSPP` (three bounds, a torsion oracle at each)
takes 10.4 s before giving up, and the rest of the `--ref` chain 4 s more. Since the certificate
is now fast with or without success, `uDecideSPPD` runs it first and `uDecideSPP` after
(`uDecideSPPD_spec` unchanged in statement); the same in `poleRoute` of the default mode. This
reverses the order chosen in session 9, whose reason (a failing search of seconds) is gone.

### Item 2: constant curves

**Where the time-out was** (stack sample of `rtb --nocert`): not in the Pell path, which fails
in 30 ms, but in the route `dep`: `depDecide` reads `g(eˣ)` as the algebraic function `g(v)/v`
and `kumDecideTotalS` reaches `torsOracle` on `y² = v⁵ − v + 1`, whose `orderSearchR` tests
`m Γ̄` principal for `m = 1, 2, …`. The algebraic input `sqrt(x^5-x+1)/(x*(x-1))` has the same
time-out on main (120 s, `--ref`), so this is a weakness of the algebraic torsion oracle in
genus 2, not of the exponential layer.

**What decides it.** For `g` with constant coefficients the integral is `∫ g(v)/v dv` on a
curve over `ℚ`, and the question is the torsion of one class (here `(1, 1) − (0, 1)`), which
the two-prime oracle answers. Computed (Cantor's algorithm, `agents/a63/jac.py`, then the same
in Lean): the reduced orders are 29, 71, 21, 237, 193, 90 at `p = 3, 5, 7, 11, 13, 17`. The
oracle rejects 3 and 7 (too few points for its certificate of good reduction) and takes 5 and
11: 71 + 237 tests of growing size. A single test costs 15 ms at `m = 29`, 211 ms at `m = 71`.

The proof of `torsDecideR_spec` uses the orders only through "`m_p Γ̄` and `m_q Γ̄` are
principal". So primes and orders can be proposed by untrusted code and checked by two tests:

* `Mixed/TorsHint.lean`: `torsDecideH`, **`torsDecideH_spec`** (the statement of
  `torsDecideR_spec`), `torsOracleH`, **`torsOracleH_spec`** (`TorsSpecN`, for any proposal);
  `Cantor.order`, `Cantor.hint` (untrusted: orders in `Jac(𝔽_p)` on Mumford representations,
  for `y² = f` of odd degree; the two primes of smallest order among the first `np` good ones).
* `Mixed/SupFrontHint.lean`: `supPtsFrontH`, **`supPtsFrontH_specI`** (`supPtsFrontO` with
  `torsOracleH`; the proof is `superFrontPts_spec` with the new oracle).
* `Mixed/UnifiedConstCurve.lean`: `kumSupPtsH`, **`kumSupPtsH_spec`**, `certRNH`,
  `ordField`, **`rawSoundN_certH`**, `uDecideSH`, **`uDecideSH_spec`**; `uDecideE0G D` (`g(exp x)` as
  `g(v)/v` for any decider `D`), **`uDecideE0G_spec`** (`uDecideE0_spec` with `subG_spec`);
  `uDecideCH = uDecideE0G uDecideSH`, **`uDecideCH_spec`** (the shape of `uDecideS_spec`).

On the example it picks 5 and 17 (orders 71, 90), tests `5Γ` over `ℚ` and answers in 4.4 s.
Nothing upstream was edited: every layer above the oracle was already generic in it.

**The gate** (`Uni.sqrtPConstCurve`, untrusted, used by the tool only): the input of `powP`
whose radicand has constant coefficients and degree at least 5. On such an input `constP`
(`uDecideCH`) is tried after `powP`, and `dep`, `pow` are not run.

**The field of the ordinates.** `uDecideSH` works over `ordField`: `ℚ` with the square roots
of the values of the radicand at the rational poles adjoined (`Sup.extNth`, at most two, as the
tool does for algebraic inputs; untrusted, the front end checks irreducibility). So
`sqrt(exp(5*x)+exp(x)+1)/(exp(x)-1)` (`A(1) = 3`) and `sqrt(exp(5*x)-exp(x)+2)/(exp(x)-1)` are
decided too, in 8 to 14 s (the tests modulo `p` and the test over the field are in `ℚ(√3)`).

**Not covered** (it fails in under 1 s now): genus 3
(`sqrt(exp(7*x)-exp(x)+1)/(exp(x)-1)`: the reduced orders are of the size of `p³` and exceed
the bound 400; one test at such an order would itself be long). An integrand with `x` outside
`eˣ` is not a function of `eˣ` alone, so the reading `g(v)/v` does not apply to it:
`sqrt(exp(5*x)-exp(x)+1)/(x*(exp(x)-1))` is already *not elementary* by its non-constant
residue; the case of a constant residue with `x` elsewhere in the integrand is the
Northcott/heights case of session 8, untouched.

### Item 3: relation cases, what deciding them needs

Worked by hand for `θ² = t⁵ − t³ + x²`, integrand `θ/(x(t² − 1))`. `U = (θ − x)/(θ + x)` has
divisor `(P₁ − ιP₁) + (P₋₁ − ιP₋₁) + 3(P₀ − ιP₀)`, the residues of the integrand at `P₁`, `P₋₁`
are `1/2`, and

    θ/(x(t² − 1)) = ½ · U′/U + (t³/x − (5x − 2)/2)/θ.

The second term has no pole at `t = ±1`. For the cubic `t³ − t + x²` the same with
`(t/x − (3x − 2)/2)/θ`. So the integrand is elementary iff the pole-free remainder is. Measured:

| remainder | `rtb`, four modes |
|---|---|
| `(exp(x)/x-(3*x-2)/2)/sqrt(exp(3*x)-exp(x)+x^2)` | *not elementary*, 0.2 to 0.7 s |
| `(exp(3*x)/x-(5*x-2)/2)/sqrt(exp(5*x)-exp(3*x)+x^2)` | undecided (outside / no answer at this bound) |
| the cubic integrand minus `½ U′/U`, typed unsimplified | undecided: the poles do not cancel syntactically |

Hence `sqrt(exp(3*x)-exp(x)+x^2)/(x*(exp(2*x)-1))` is not elementary, and the tool would say so
with the three pieces below; the quintic case needs a fourth.

1. **The reduction theorem** (small, all ingredients exist): `uDecideLg D Ls e = D (e − L)`,
   `L = lgUE Ls` the logarithmic terms `∑ c D′/D` (`UnifiedRadTrans.lean`), under the check
   that the nodes of `e − L` are nodes of `e`. Correctness from `lgUE_hei`, `realizes_mono`,
   `HasElementaryIntegral.add/.sub`, for any `D` correct in the shape of `uDecideS_spec`.
   About 60 lines. Not written.
2. **A normal form of `e − L`**: the deciders must see `e₁′ √a` with the poles cancelled.
   `SE.split` and `reduceT` do this for the tool's own expressions; `e − L` has to be handed
   over in that form, with the correctness of the rewriting (the same value).
3. **The proposal of `U` and `c`** (untrusted). The failing certificate search gives the
   multiplicities: when the rows have corank 1, `S` is determined up to a factor and
   `nⱼ ∝ S(cⱼ)/(βⱼ ∏_{i≠j}(cⱼ − cᵢ))`. Then `U = p + qθ` with
   `p² − A q² = κ ∏(t − cⱼ)^{2nⱼ}` by linear algebra, and `c` from one residue. For `N = 1`
   the simple family `U = (θ − h)/(θ + h)`, `h` interpolating the ordinates, covers both
   examples.
4. **For genus ≥ 2: the pole-free integrand `G(t)/θ`** over an exponential, which the tool
   does not decide in genus 2 (second row of the table). This is a separate gap, and the
   larger one.

### Benchmarks (clone `rtb-a63`, 1421 vectors)

`bench.py 20`: ok 1421, wrong 0, timeout 0. `--total`: ok 1421, wrong 0, timeout 0, outside 0.
`--ref`: ok 1421, wrong 0, timeout 0, outside 0. `60 --nocert`: ok 1421, wrong 0, timeout 0,
outside 0.

### Left

1. Item 3, pieces 1 to 4 above.
2. Constant curves: genus 3 and more (orders too large for the tests); a constant residue
   with `x` elsewhere in the integrand.
3. `torsOracleH` is hooked only in `uDecideCH`. The algebraic input
   `sqrt(x^5-x+1)/(x*(x-1))` still times out: `uDecideSH` decides it (4.4 s in the test
   executable) but is not in the chain of `refText` for algebraic inputs.
4. The fast arithmetic covers level 0 only. Below a logarithm or a second exponential the old
   bounded search on the codes runs, with its cap of 250.
5. The cubic relation case `sqrt(exp(3*x)-exp(x)+x^2)/(x*(exp(2*x)-1))` exceeds 20 s in
   `--total`, on main and here (the time is in the deciders after the certificate, whose
   failing search takes 8 ms); `--ref` 8.5 s, `--nocert` 20.6 s of 60.
6. Unchanged: `kxZ = none`, completeness (the theorem of the kernel).

## Session 11 (a66, even degree; 2026-12-01, clone `rtb-a66` at daa9e3f)

### Result

`sqrt(exp(4*x)-exp(x)+x^2)/(x*(exp(x)-1))` and `sqrt(exp(6*x)-exp(x)+x^2)/(x*(exp(x)-1))` are
decided *not elementary* in the four modes (0.1 to 0.7 s; main: "no answer at this bound" /
"outside"). So is every even radicand with a pole of non-constant squared
residue (`…/(x*(exp(x)+1))`, `…/(exp(x)-1)`): the first branch of `kxDecide`, whose proof does
not use the parity. The Pell route needed no new certificate format: the checker `pellDChk`, its
soundness `pellDChk_sound`, the search `pellDFind` and the Prop `PellManin.CertD` are used
unchanged, with `g = ⌊deg A / 2⌋`. What was odd-degree-only was (i) the bridge from a function
to the Pell data (`principal_cert`, with its bound at infinity), (ii) the degree bounds of
`pell_multi` (from `deg p ≤ ∑ nⱼ`), (iii) `Nat.Coprime 2 (deg A)` carried by `kx_forward_pellD`
and by the front end `frontSqrtPEWith`. Each has a replacement that asks nothing at infinity.
Session 4's reading ("the quartic target belongs to G2, not to W5′") was too pessimistic: no
place-at-infinity layer is needed, because the statement that the elementary integral needs
does not mention infinity.

### The statement for `deg A = 2g` (what the elementary-integral condition becomes)

`θ² = A(t)` over `t = eˣ`, `A` squarefree of degree `2g` (genus `g − 1`), `F` the field below.
At infinity there are two places `∞₊`, `∞₋` (when the leading coefficient is a square in the
constant-extended field) or one place of degree 2; above `t = 0`, `P₊ = (0, β₀)`, `P₋ = (0, −β₀)`.
In a Liouville form `f = v′ + ∑ cᵢ uᵢ′/uᵢ` the orders of the `uᵢ` are constrained by the residues
of `f` only at the places where `t` is a unit-free local coordinate, i.e. at the finite places
with `t ≠ 0`: at the places above `t = 0` and above `t = ∞` the logarithmic derivative `u′/u` is
regular whatever the order of `u` (there `t′/t = 1`: an order `k` contributes the constant `∓k`
to the value, not a pole). So the logarithms may have any orders at `P₊`, `P₋`, `∞₊`, `∞₋`, and
the condition for a class `Δ` of poles with a non-zero residue is:

    a Liouville form exists  ⇒  ∃ N > 0, μ, λ ∈ ℤ :  N·Δ + μ·(P₊ − P₋) + λ·(∞₊ − ∞₋) ~ 0.

(Sums of conjugate places are principal: `P₊ + P₋ − ∞₊ − ∞₋ = div t`.) For odd degree the last
term is absent. In the formalisation this is `kxe_norel` as it stands: its hypothesis `hnorel`
quantifies over functions with prescribed orders at the **finite** points only, and its proof
(`kxm_core`) never used `Nat.Coprime 2 (deg A)` — the hypothesis was only threaded through the
callers. So the non-elementary direction for even degree is: *no function has finite divisor
`N·Δ + μ·δ₀`*, the orders at infinity free; a three-class independence statement in place of a
two-class one. The class `∞₊ − ∞₋` being torsion is the classical Pell–Abel equation
`p² − A q² = κ` for `√A`.

The residues at the infinite places enter the Pell data, not the integrand: a function `U` with
finite divisor `∑ 2nⱼ (Pⱼ)` is `p + qθ` with `p² − A q² = κ ∏(t − cⱼ)^{2nⱼ}` and
`deg p = deg q + g = ∑ nⱼ + |λ|`, unbounded. The differential `S dt/(Tθ)`
(`S = W_∂ T / K`, `T = ∏(t − cⱼ)`) is of the third kind with residues `±2nⱼ` at `Pⱼ`, `ιPⱼ` and
`∓λ` at `∞±`, so `deg S ≤ g + r − 1` exactly (one more coefficient than a differential regular
at infinity: the top coefficient is `λ` times a square root of the leading coefficient of `A`),
and `Q/θ` (`Q = W_δ / K`) is regular at infinity, `deg Q ≤ g`. Both bounds are independent of
`λ`, and they follow without any place at infinity from two expressions of each polynomial:

    q S = 2p′T − p u,            p S = (2A q′ + q A′) T − A q u,       (u = E′T/E, deg u ≤ r − 1)
    q Q = 2 δp − (δκ/κ) p,       p Q = 2A δq + q δA − (δκ/κ) A q,

whence `2 deg S ≤ deg A + 2r − 2`, `2 deg Q ≤ deg A`. With `deg A ≤ 2g + 1`: `deg S < g + r`,
`deg Q ≤ g` — for `deg A = 2g + 1` the bounds of session 9, for `deg A = 2g` the same shape. The
identity (L) `2A·δS − S·δA = T(2A·Q′ − Q·A′)` and the values
`S(cⱼ) = 2nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)` are those of `pell_linear` (degree-free already). Hence the
certificate of session 9 (rows derivable from (L), final row `ν(1, c, c², …)`) is sound for even
degree with `n = g + r` coordinates, `g = deg A / 2`, and it now excludes `λ` as well; nothing
about infinity appears in it. For the target: `g = 2`, points `0, 1`, four coordinates, ranks
1, 2, 3, 4 (sympy), four `diff` steps.

### Proved (standard axioms; 8 new files, 1671 lines; nothing upstream edited)

* `Mixed/PellEven.lean`: `p_mul_Wd` (the second expression of `W_d`), **`pell_multi_gen`**
  (`pell_multi` with `deg A ≤ 2g + 1` and no hypothesis on `deg p`, `deg q`),
  **`pell_multi_none_gen`** (Pell data of any degree have multiplicity `0` at the point read by
  a certificate `CertD P g ts c`).
* `Mixed/PellEvenLink.lean`: **`one_le_ordAt_wOf_iff`** (off the branch locus,
  `ord_{(α, β)}(p + q y) ≥ 1 ⟺ p(α) + q(α)β = 0`), **`pell_of_div`** (a function whose finite
  orders are `2nⱼ` at `Pⱼ` and `0` elsewhere is `p + q y`, `p, q ∈ C[x]`, with
  `p² − A q² = κ∏(x − cⱼ)^{2nⱼ}`, `q(cⱼ) ≠ 0`, `p(cⱼ) + q(cⱼ)βⱼ = 0`: `integral_of_regular'`,
  then the root multiplicities of the norm `U·Ū` are read from the orders of `U` at `(α, ±β)`
  — `ord_{(α,β)} Ū = 0` because `ord_{(α,−β)} U = 0` — and at the branch points; no bound at
  infinity, replacing `principal_cert` + `pell_of_vanish`), **`no_div_multi_gen`**
  (`no_div_multi` without `Nat.Coprime 2 (deg A)`).
* `Mixed/PellEvenAdapter.lean`: **`hnorel_multi_gen`** (the hypothesis `hnorel` of `kxe_norel`,
  literally, any degree).
* `Mixed/KXForwardPellE.lean`: **`kx_forward_pellE`**, **`kx_not_elementary_pellE`**: no
  coprimality, and no `kxZ` (`√A(0) ∈ Fₘ`): `β₀` is taken in the algebraic closure, which is all
  `kxe_norel` asks (session 8, "Left" 3, for this chain). **`kx_forward_const_gen`**: a
  Liouville form forces the squared residues to be constants (`kxConst`), any degree — the
  proof of `kx_forward_const`, which never used its hypothesis `Nat.Coprime 2 (deg A)`.
* `Mixed/KXPellEDecide.lean`: `kxPellEOK` (`kxOK`, `kxConst`, `kxRepOK`, some pole with
  `kxPellD1`), **`kxPellEOK_not_elementary`**; `kxDecidePellE` (*not elementary* when `kxOK`
  holds and `kxConst` fails — the first branch of `kxDecide` — or when `kxPellEOK` passes),
  **`kxDecidePellE_correct`**.
* `Mixed/FrontSqrtPolePellE.lean`: `frontSqrtPEvenWith` (the compilation of `frontSqrtPEWith`
  for a squarefree radicand of even positive degree below an exponential),
  **`frontSqrtPEvenWith_sound`**, `frontSqrtPEvenWith_irr`, `frontSqrtPellE`,
  **`frontSqrtPellE_sound`**.
* `Mixed/UnifiedSqrtPolePellE.lean`: `runSqrtPEv`, `uDecideSPPE`, **`uDecideSPPE_spec`** (the
  shape of `uDecideS_spec`).
* `Mixed/KXPellEExample.lean`: **`not_elementary_pellE4`** (`∫ √(e⁴ˣ − eˣ + x²)/(x(eˣ − 1))`),
  **`not_elementary_pellE6`** (`e⁶ˣ`), on every realization of the tower, the certificates the
  output of `pellDFind`, every check `decide +kernel` (the file builds in 50 s).
* CLI: `uDecideSPPE` after `uDecideSPPD` in `powP` (`refText`); `frontSqrtPellE` after
  `frontSqrtPellD` in `poleRoute`. The two front ends answer on disjoint inputs (parity of the
  degree); the new one stops at the parity test on an odd radicand.

### Checked independently of the Pell route

* sympy prolongation (`agents/a66/dc.py`, session 9's `diffcert.py` with `g = deg // 2` and no
  value rows): the point read is in the span exactly for the curves that `rtb` answers:
  `t⁴ − t + X²` (ranks 1, 2, 3, 4 of 4), `t⁶ − t + X²` (2, 3, 4, 5 of 5), `t⁸ − t + X²` (6 of
  6), `2t⁴ − 2t + X²`, `Xt⁴ − Xt + X²`, `t⁴ − t + 4X²`, `t⁴ + t³ − 2t + X²`,
  `t⁴ + t³ − t − 1 + X²` at `1, −1, 0` (5 of 5); and with a smaller rank but the pole in the
  span: `t⁴ − t² + X²` (2 of 4), `t⁶ − t³ + X²` (3 of 5), `(t² − 1)(t² − 4) + X²` at `1`, at `2`
  (2 of 4), at `1, 2` (3 of 5). Not in the span (true relations, see below): `t⁴ − t³ + X²`,
  `t⁴ + Xt − X`, `t⁴ − t² + X²` at `1, −1`, the curves of the E examples.
* Mordell–Weil independence by reduction (`agents/a66/indep.py`, no Pell equation and no
  derivation): `y² = t⁴ + at² + bt + c` is `Y² = X³ + aX² − 4cX − 4ac + b²`
  (`X = 2(y + t²)`, `Y = 2(X + a)t + b`, origin `∞₊`, `∞₋ ↦ (−a, −b)`). At a specialization
  `x = x₀`, for primes `p` with `ℓ ∥ #E(𝔽_p)` the map `Q ↦ dlog((#E/ℓ)Q)` is a homomorphism
  `E(ℚ) → ℤ/ℓ`; a matrix of rank 3 of its values at `D₁ = P₁ − ιP₁`, `D₂ = P₊ − P₋`,
  `D₃ = ∞₊ − ∞₋`, with `ℓ` prime to the torsion, excludes every relation. `t⁴ − t + x²` at
  `x₀ = 2, 3` and `t⁴ − t + 4x²` at `x₀ = 2`: rank 3 for `ℓ = 3, 5, 7`. `t⁴ − t² + x²`: rank 1,
  and `D₂`, `D₃` are torsion exactly (the involution `t ↦ −t` fixes the four points and acts as
  `−1` on the Jacobian), so `D₁` is independent of them. Control `t⁴ + xt − x`: no conclusion.

### E examples and relation cases (the route never answers them; it must not)

On an even-degree curve a relation may use the places at infinity only. `A = h² − κ(t − 1)²`
makes `U = h + θ` a function with `U·Ū = κ(t − 1)²`: `Δ + λ(∞₊ − ∞₋) ~ 0`, and
`½ log(U/Ū)` has derivative `e₁θ` with simple poles of residues `∓1` at `(1, ±√A(1))`:

| integrand (an exact derivative) | relation | `rtb` |
|---|---|---|
| `½ D log((e²ˣ+1+θ)/(e²ˣ+1−θ))`, `θ² = (e²ˣ+1)² − x(eˣ−1)²` | `Δ + λδ∞` | no answer / outside in the four modes (13 to 30 s) |
| the same with `e³ˣ + 1` (degree 6) | `Δ + λδ∞` | no answer (time limit in the four modes) |
| `θ² = (e²ˣ+1)² − x e²ˣ(eˣ−1)²` | `Δ + μδ₀ + λδ∞` | no answer / outside |
| `θ² = (e²ˣ+1)² + x`, `U = e²ˣ + 1 + θ`, norm `−x` (a Pell unit, no finite pole) | `δ∞` torsion | no answer / outside, 0.1 to 0.6 s |
| `D(θ/(x(eˣ − 1)))`, `θ² = e⁴ˣ − eˣ + x²` | — | default: elementary (13 s); other modes: time limit |
| `Dθ`, `D(xθ)`, `θ² = e⁴ˣ − eˣ + x²` | — | elementary, four modes (new vectors) |

For the first two the certificate search was timed alone: it fails in under 0.3 s (as it must:
`S(1) ≠ 0` on the solution given by `U`); the time is that of the deciders after it, as on main
(first row, `--ref`: 12.6 s on main, 13.6 s here; second row, default without limit: 45.1 s and
45.5 s).
A bounded-degree reading of the odd case (asking `deg p ≤ ∑ nⱼ`) would have answered *not
elementary* on these: they are the test that the orders at infinity are free.

Relation cases met among the natural N candidates (undecided, correctly):
`t⁴ − t³ + x²` (`θ − x`: `Δ + 3δ₀ + λδ∞`), `t⁴ + xt − x` and `x²t⁴ − t + 1` (`A − (leading
term)²` is linear in `t` with root `1`: `U = t² + θ` resp. `xt² + θ` has norm `−x(t − 1)` resp.
`t − 1`, with divisor `ιP₁ + ∞₋ − 2∞₊`, so `Δ + 3δ∞ ~ 0`),
`t⁴ − t² + x²` with the poles `1, −1` (`θ − x`: `Δ₁ + Δ₋₁ + 2δ₀`; the residue divisor is
`Δ₁ − Δ₋₁`, see "Left" 2).

### Measured

New vectors (31: 28 N, 3 E), four modes: all correct, slowest 3.5 s (`--total`, the two-pole
quartic `√(e⁴ˣ + e³ˣ − eˣ − 1 + x²)/(x(e²ˣ − 1))`). Nineteen of the N are by the certificate,
nine by a non-constant residue. The failing search costs 0.03 to 0.3 s interpreted on the relation cases above; on the
slow E examples the whole new route costs about 1 s of 13 in `--ref` (the compilation of the
integrand and `kxOK`, `kxConst`, `kxRepOK` run before the search).

### Benchmarks (clone `rtb-a66`, 1467 + 31 vectors; two modes run at a time)

`bench.py 20`: ok 1498, wrong 0, timeout 0. `--total`: ok 1498, wrong 0, timeout 0, outside 0.
`--ref`: ok 1498, wrong 0, timeout 0, outside 0. `60 --nocert`: ok 1498, wrong 0, timeout 0,
outside 0. Slowest new vector: 0.7 s default, 3.4 s `--total`, 2.7 s `--ref` and `--nocert`.

### Left

1. **The rest of `kxDecide` in even degree.** Done here: the first branch (a non-constant
   squared residue: `√(e⁴ˣ − eˣ + x²)/(x(eˣ + 1))`, `A(−1) = x² + 2`; `…/(eˣ − 1)`, residue `x`;
   `…/(x(eˣ − 1)(eˣ − 2))`; also genus 0, `√(e²ˣ + x)/(eˣ − 1)`) and the Mordell–Weil exception
   by the certificate. Not done: the branches that answer *elementary* or use the torsion
   oracle (all classes torsion, then the parametric Risch equation `kxSolveC`): their theorems
   carry `Nat.Coprime 2 (deg A)` through `class_witness`, `class_not_principal` and the
   Riemann–Roch layer at the one place at infinity, and were not read further. So on an even
   radicand with constant residues the tool answers only *not elementary*, and only by the
   certificate.
2. **The certificate reads one point.** With several poles it needs `S(c) = 0` at one pole for
   every solution, which a relation among the points that is not a multiple of the residue
   divisor destroys (`t⁴ − t² + x²` at `1, −1`). The exact condition is on the combination
   `N·Δ_{k₀}`: a final row `∑ⱼ νⱼ (1, cⱼ, cⱼ², …)` with the `νⱼ` matched to the multiplicities
   would do (needs the `βⱼ` in the final check; session 8, "Left" 2).
3. **Relation cases, the elementary side** (session 10, item 3), now also with `λ ≠ 0`: the
   candidate logarithm is `p + qθ` of unbounded degree; `λ` can be read from the corank-1
   solution `S` (its top coefficient).
4. Genus 0 (`deg A = 2`) with poles: every class is principal, the certificate cannot exist;
   `√(e²ˣ − eˣ + x²)/(x(eˣ − 1))` is undecided (a rational parametrisation over `ℚ(x)` exists:
   the point `(0, x)`).
5. The same chain proves the odd case without `kxZ` (`kx_not_elementary_pellE` has no parity
   hypothesis); the front end `frontSqrtPEvenWith` is gated to even degree, so this is not used
   for `√A(0) ∉ Fₘ` in odd degree. Removing the gate would need a look at the cost on the
   inputs that `kxDecide` answers.
6. Unchanged: levels above 0 use the bounded search on the codes
   (`√(e⁴ˣ − eˣ + log²x)/(log x (eˣ − 1))`: undecided in 0.5 s); completeness (the theorem of
   the kernel); `x/((eˣ − 1)√(e⁴ˣ − eˣ + x²))` is answered in the default mode only (the unified
   reading does not reduce `e₁`; the same for odd degree).

## Session 11b (a65, relation cases, 2026-12-01, clone `rtb-a65` at daa9e3f)

### Result

* **The relation cases with a remainder that the tool decides are answered**, in the four modes,
  in 0.1 to 0.5 s. `sqrt(exp(3*x)-exp(x)+x^2)/(x*(exp(2*x)-1))` is *not elementary* (main, as
  session 10 measured: no answer after 8.5 s `--ref`, 20.6 s `--nocert`, over 20 s `--total`). Derivatives of
  elementary functions on such curves are *elementary*, in any genus:
  `((5*x-2)*exp(2*x)-3*x+2)/((exp(2*x)-1)*sqrt(exp(5*x)-exp(3*x)+x^2))` is
  `(log((θ − x)/(θ + x)))′`.
* **The quintic target `sqrt(exp(5*x)-exp(3*x)+x^2)/(x*(exp(2*x)-1))` is reduced, not
  decided**: proposal and check pass (`c = 1/2`, remainder `(2t³ − 5x² + 2x)/(2xθ)`, as
  session 10 found by hand), and no decider answers the remainder. The gap is not in the
  relation: `1/sqrt(exp(5*x)-exp(3*x)+x^2)` itself is undecided in the four modes (see "Left").

### Pieces 1 to 3 of session 10, as built

1. **The reduction** (`Mixed/UnifiedRel.lean`, 236 lines). `relCheck e e' Ls`: the nodes of the
   logarithmic terms `Ls` and of the remainder `e'` are nodes of `e`, and `e − (L + e') = 0`,
   `L = lgUE Ls`, in the normal forms `AX.nf4` over the nodes of `e` (the zero test: the
   numerator reduced by the relation of the radical is the empty polynomial).
   `relCheck_iff`: then `⟦e⟧` has an elementary integral iff `⟦e'⟧` has, and `ρ` realizes `e'`.
   `relRun D Ls e' e` (the check, the nodes of `e` among those of `e'` so that `Gen` passes to
   `e'`, then `D e'`), `relRun_spec`, `relRun_ok : UOK D → UOK (relRun D Ls e')`; `relE`
   (`e' = 0`: *elementary*, no decider, no `Gen`), `relE_spec`.
2. **The normal form is the proposal's business.** No rewriting theorem was needed: the
   remainder is handed over already in lowest terms (`G/θ`, `G ∈ ℚ(x)[t, 1/t]`) by the
   untrusted code, and the check above proves it equal to `e − L`. So piece 2 of session 10
   costs nothing in proofs.
3. **The proposal** (`Mixed/UnifiedRelProp.lean`, `RelP.relProp`, untrusted, 250 lines): its
   own arithmetic in `ℚ(x)[t]` and `ℚ(x)(t)` on the fractions of `PellFast` (Euclid, lowest
   terms), the reading `e = u + vθ` (`ev2`), the rational constant poles `cⱼ ≠ 0` of `v`
   (`ratRoots`), the ordinates `βⱼ = √A(cⱼ) ∈ ℚ(x)` (`fsqrt`), `h` by interpolation through
   `(cⱼ, ±βⱼ)` for every sign pattern, with and without the point above `t = 0`, and for each
   `h`: `W = (A′h − 2Ah′)/(A(A − h²))` (`U′/U = Wθ` for `U = (θ − h)/(θ + h)`, `′` the
   derivation `d/dx + b′ t d/dt`), `c = (v/W)(c₁)` if it is a rational constant, and the
   remainder `G = (v − cW)A`, accepted when its denominator is a power of `t`. The Pell
   solution of the failing certificate search was not used: for `N = 1` this family is enough
   (`p = h`, `q = 1`).

Two things the check needed that session 10 did not foresee:

* **`θ ± h ≠ 0`.** `nf4` inverts a polynomial only when a test knows it nonzero; `nzD` (the test
  of `rtCheck`) does not know `θ − x`. `nzE` of `UnifiedRadTransE.lean` does
  (`nzRootW`: `h² − A = −t(t² − 1)` is known nonzero).
* **`A ≠ 0` in degree 5.** The remainder is `G/θ` and `L` has `1/(2A)` (the derivative of the
  root), so the check needs `θ ≠ 0` and `A ≠ 0` in every realization. The flags of `fListD`
  know the root of the cubic nonzero and not that of `t⁵ − t³ + x²` (nor `nzD`, `nzE` the
  radicand). `nzT e f k` with `k` levels of elimination does: `K P′ + L P` (`RN.elimKL`) has
  one term in `t` less, so a polynomial in `x`, `t` with `k + 1` terms is known nonzero at
  depth `k`. `REL.flK`: the flags of `fListD e 1` and the roots whose radicand passes `nzT` at
  depth 8 (`atomNZK_ne`, `flK_ok`); the test of `zeroNF` is `nzE || nzT … 8`.

**The decider**: `uDecideRel srch e` = `relProp`, then `relE` or `relRun` with
`D = uDecideS (srch e')` then `uDecideTw`; `uDecideRel_spec` (the shape of `uDecideS_spec`).

**The hook.** `relPE` (`CLI/Parse.lean`): the reading of `powP` (`exp(k b)` the `k`-th power of
`exp(b)`, `pRun_spec`), then `uDecideRel` with the empty search, so the answer does not depend
on the mode and `--nocert` uses nothing unchecked. It is the first step of `refTextE`
(`direct` costs 1.5 s on these inputs, and 12 s on a sum of two of them), and `Main.lean` runs
`relText` before the full answer in the default and strict modes (otherwise the full answer
runs the deciders with poles to their bounds: 8 s before the reference decision is taken).
Outside the shape (one square root, one exponential, rational constant poles with ordinates in
`ℚ(x)`, a constant `c`, a remainder without poles) the proposal fails before any decider runs; the
single-pole inputs of sessions 8 to 10 get no proposal (`t⁵ − t + x²` with the pole `1`:
`h = x` cancels it and creates poles at `−1`, `±i`).

**A cost found by the benchmark and removed.** The first version computed `W` and the
remainder for every candidate `h` and rejected afterwards. On
`sqrt(exp(7*x)-exp(x)+x^2)/(x*(exp(2*x)-1))` (session 9's vector; no relation) the candidates
`h = x`, `h = xt`, … leave factors such as `t⁵ + t³ + t − x²` in `A − h²`, and the gcds of
`ℚ(x)[t]` by Euclid's algorithm with coefficients in `ℚ(x)` took 15 s before the rejection
(33 s in `--total`). Now `tryH` first divides `A − h²` by `t` and by the `t − cⱼ` and gives up
unless the cofactor is a constant (another zero of `A − h²` is a zero or a pole of `U`, hence a
pole of the remainder): 0.1 to 0.7 s on that vector, as before this session. `relText` over the
1467 vectors of main, interpreted: 0.3 s in total, no answer on any of them (the new decider
changes no existing answer and no existing certificate line).

### Measured (four modes; the remainders by the deciders of main)

| input | proposal | answer, time |
|---|---|---|
| `√(e³ˣ − eˣ + x²)/(x(e²ˣ − 1))` | `h = x`, `c = 1/2`, `G = (2t − 3x² + 2x)/(2x)` | N, 0.16 s |
| `√(e³ˣ − eˣ + 4x²)/(x(e²ˣ − 1))` | `h = 2x`, `c = 1`, `G = (t − 6x² + 4x)/x` | N, 0.16 s |
| `√(e³ˣ − 4eˣ + x²)/(x(e²ˣ − 4))` | `h = x`, `c = 1/8`, `G = (8t − 3x² + 2x)/(8x)` | N, 0.17 s |
| `√(e³ˣ − eˣ + x²)(e²ˣ + 1)/(x(e²ˣ − 1))` | `c = 1`, `G = (t³ + t − 2x² + 2x)/x` | N, 0.17 s |
| `√(e⁶ˣ − e²ˣ + x²)/(x(e⁴ˣ − 1))` (`t = e²ˣ`) | `c = 1/4`, `G = (2t − 3x² + x)/(2x)` | N, 0.18 s |
| `√(e^{3x²} − e^{x²} + x²)/(e^{2x²} − 1)` | `c = 1/4`, `G = t − 3x²/2 + 1/2` | N, 0.18 s |
| the first plus `(log U)′` | `c = 3/2` | N, 0.33 s |
| `(log U)′` on `t³ − t + x²`, on `t⁵ − t³ + x²`, on `t⁷ − t⁵ + x²` | `c = 1`, `G = 0` | E, 0.08 to 0.3 s |
| `(log U + θ)′` on `t³ − t + x²` | `c = 1`, `G = θ′θ` | E, 0.44 s |
| `√(e⁵ˣ − e³ˣ + x²)/(x(e²ˣ − 1))` | `c = 1/2`, `G = (2t³ − 5x² + 2x)/(2x)`, check passes | undecided (3 to 9 s) |

`c` and `G` were recomputed with sympy from the definitions (`agents/a65/check2.py`), the E
vectors differentiated (`check.py`), and each remainder `G/θ` of an N vector typed in is
*not elementary* on its own in the four modes (by `depDecide` etc., not by this session's code:
it has no pole, so it gets no proposal).

### Left

1. **Pole-free integrands in genus ≥ 2 over an exponential** (piece 4 of session 10; now the
   only obstacle for the quintic target). Measured: `1/sqrt(exp(5*x)-exp(3*x)+x^2)`,
   `x/…`, `exp(3*x)/…` and the remainder are undecided in the four modes; only the exact
   derivative `θ′` is answered. What the answer should be, by hand: with no poles at finite
   `t ≠ 0`, Liouville's logarithms have divisors supported above `t = 0` and `∞`; if
   `P₀ − ιP₀` is not torsion (the Manin certificate with the one point `0`, sessions 8 and 9,
   proves exactly this) there are none, and the question is `(Bθ)′ = G/θ`, i.e.
   `B′A + BA′/2 = G` with `B ∈ ℚ(x)[t, 1/t]`. For `A = t⁵ − t³ + x²`,
   `G = t³/x − (5x − 2)/2`: the top coefficient needs `b_d′ + (d + 5/2) b_d = 0` for
   `d + 5 > 3` and the bottom one `x² b_m′ + (m x² + x) b_m = 0` for `m < 0`, neither has a
   rational solution, so `B = 0 ≠ G`: **expected N, not proved**. The theorem to write is the
   pole-free branch of the `kx` solver (`kxDecideNC`) for a radicand of odd degree `2g + 1`
   with `hnorel` from `hnorel_pell`/`hnorel_multi` at the point `0` instead of the cubic
   arithmetic, plus the linear system for `B`. Then `uDecideRel` decides the quintic target
   with that decider as its `D`, with no other change (`relRun_ok` is generic).
2. **The family of `U`.** Only `U = (θ − h)/(θ + h)` with one constant `c` (`N = 1`, all the
   poles in one class, ordinates in `ℚ(x)`). Not covered: a multiple `N > 1` of the class
   principal (`U = p + qθ` from the Pell equation `p² − Aq² = κ∏(t − cⱼ)^{2nⱼ}`, by linear
   algebra, with the multiplicities read from the corank-1 rows of the failing certificate);
   poles in several classes with different constants (iterate the proposal on the remainder:
   `relRun` composes); ordinates in a quadratic extension; a logarithm instead of an
   exponential (`ev2` reads exponentials only; the check is indifferent).
3. A remainder that still has poles (a relation for a part of the poles) is rejected by the
   proposal although `relRun` with `D = uDecideSPPD` would be sound; not tried.
4. `relCheck` gives up when the normal forms exceed the size bound of `nf4` (`AX.big`); not
   met on the examples (degree 7 passes in 0.3 s).
5. Unchanged from session 10: items 2 to 6 of its list.

### Benchmarks (clone `rtb-a65`, 1467 vectors of main plus 11 new)

`bench.py 20`: ok 1478, wrong 0, timeout 0 (1204.8 s, slowest 12.72 s, a cube-root vector of
main). `--total`: ok 1478, wrong 0, timeout 0, outside 0 (1257.1 s, slowest 11.33 s,
`root(2x^6+1, 6)`). `--ref`: ok 1478, wrong 0, timeout 0, outside 0 (422.4 s, slowest 10.32 s,
the same). `60 --nocert`: ok 1478, wrong 0, timeout 0, outside 0 (383.1 s, slowest 10.88 s, the
same). The new vectors take at most 0.5 s in each mode.


## Session 12 (a68, pole-free integrands in genus ≥ 2, 2026-12-01, clone `rtb-a68` at 886c00f)

### Result

* **`1/sqrt(exp(5*x)-exp(3*x)+x^2)` is decided *not elementary* in the four modes** (0.2 s
  `--ref` and `--nocert`, 0.7 s `--total`, 1.8 s default; main: undecided in the four modes), and
  so are `x/θ`, `e³ˣ/θ`, `θ`, `θ/x`, `1/(xθ)`, the same on `t⁷ − t³ + x²` (genus 3), on
  `t⁵ − t + x²`, on `t⁵ − x t³ + (x − 1) t + x²`, and over `t = e²ˣ`, `t = e^{x²}`.
* **The quintic relation case `sqrt(exp(5*x)-exp(3*x)+x^2)/(x*(exp(2*x)-1))` is decided *not
  elementary* in the four modes** (0.36 to 0.42 s; main: reduced, not decided, 3 to 9 s), and
  the genus 3 case `sqrt(exp(7*x)-exp(5*x)+x^2)/(x*(exp(2*x)-1))` (0.7 s): session 11b's
  `relRun` with the new decider on the remainder, no other change.
* No new certificate format and no new mathematics on the curve: the pole-free branch existed
  (`keDecide`, `ke_core_nontors`), and what it lacked in genus ≥ 2 was a proof that
  `P₊ − ∞` is not torsion. The Manin certificate of sessions 8 and 9 with the **one point `0`,
  reading that point**, is that proof.

### Where the gap was

`keDecide` (`Mixed/KEDecide.lean`, sessions before the Pell route) already decides
`B(t) θ/(tᵏ Aˡ)`, `θ² = A(t)` of odd degree over `t = exp(…)`, `A(0) ≠ 0`:

1. `A(0)` not a constant times a square in `Fₘ`: `P₊ − ∞` is not torsion
   (`nontors_of_nonsquare`), answer = solvability of `y′ + ½(A′/A) y = B/(tᵏAˡ)` (`rdeOKFr`).
2. otherwise the torsion oracle over the code field `Kₘ` (reductions modulo `p`), and with an
   order `N` the parametric Risch equation.

On `A = t⁵ − t³ + x²`, `A(0) = x²` is a square, and the oracle does not answer in genus 2 over
`ℚ(x)` (`frontSqrtE` evaluated on this input returns `none`; the tool says "no answer at this
bound" after 0.5 to 1.5 s). The class is not torsion, and the Manin certificate proves it; the
equation of step 1 then answers.

So a65's description ("the pole-free branch of the `kx` solver with `hnorel` from
`hnorel_pell`") is right in substance, but the statement to reuse is `ke_core_nontors`, whose
hypothesis is `∀ N > 0, ¬ IsPrincipalS (gammaP β₀) N` (no multiple of `P₊ − ∞` principal), not
`kxe_norel` (which needs a pole with a non-zero residue).

### The statement

`θ² = A(t)`, `deg A = 2g + 1`, `A(0) ≠ 0`, `β₀² = A(0)` in the algebraic closure of `Fₘ`,
`P± = (0, ±β₀)`. If `w` has divisor `N(P₊ − ∞)`, `N > 0`, then `w² t^{−N}` has the finite
divisor `N(P₊ − P₋)` (`div t = P₊ + P₋ − 2∞`), which `no_div_multi_gen` (session 11) excludes
from a certificate `CertD A g [0] 0`: one abscissa, `n = g + 1` coordinates, the differential
`S dt/(tθ)` with `deg S ≤ g`, final row `ν(1, 0, …, 0)` (it reads `S(0) = 2Nβ₀`). Hence
(`nontors_of_certD`) no multiple of `P₊ − ∞` is principal, and by `ke_core_nontors` a Liouville
form `e₁θ = v′ + ∑ cᵢ uᵢ′/uᵢ` gives `a ∈ Fₘ₊₁` with `a′ + ½(A′/A) a = e₁`: the integral is
`aθ` or does not exist. In a65's variable `B = a/…`: `(Bθ)′ = (B′A + BA′/2)/θ`; the bounded
linear algebra for `B` is not written again, it is the verified Risch solver of the tower
(`rdeOKFr`, complete: `rdeOKFr_iff`), so the answer is a decision in both directions and holds
at every level (`Fₘ` any certified tower below the exponential; the certificate search is fast
only at level 0, as before).

The search `pellDFind` and the checker `pellDChk` are used unchanged with `ts = [0]`, `c = 0`.

### Proved (standard axioms; 2 new files, 416 lines; nothing upstream edited)

* `Mixed/KEPell.lean` (210 lines):
  **`Differential.SuperData.nontors_of_certD`** (`n = 2`, `deg p ≤ 2g + 1`, `β₀² = p(0) ≠ 0`,
  `CertD p g [0] 0` ⟹ `∀ N > 0, ¬ IsPrincipalS K (gammaP β₀) N`);
  **`MTower.ke_forward_pell`** (a Liouville form and the certificate in the realization give
  `rdeOKFr … = true`: the proof of `ke_forward_N` with `nontors_of_certD` in the place of
  `nontors_of_nonsquare`); `kePellChk` (`pellDFind` then `pellDChk` at `[0]`, `0`,
  `g = ⌊deg A/2⌋`), `keDecidePell` (when `A(0) ≠ 0` and `kePellChk` passes: `some (rdeOKFr …)`;
  else `none`), **`MTower.keDecidePell_correct`** (the statement of `keDecideC_correct`; the
  elementary integral is lifted by `ke_lift`, the certificate holds in every realization by
  `pellDChk_sound`, the converse is `ke_backward_plain`).
* `Mixed/UnifiedSqrtPell.lean` (206 lines): `kePellSolve` (the solver of `frontSqrtPEWith` for
  an empty list of poles), `evP_kxDen_nil`, `frontSqrtKP`, **`frontSqrtKP_sound`**,
  `frontSqrtKP_irr`; `runSqrtKP`, **`runSqrtKP_spec`**, `uDecideKP` (the one node that is not
  an exponential or logarithm is `√aU`), **`uDecideKP_spec`** (the shape of `uDecideS_spec`);
  `uDecideRelK` (`uDecideRel` with `uDecideKP`, then `uDecideS`, `uDecideTw` on the
  remainder), **`uDecideRelK_spec`**.
* CLI (`CLI/Parse.lean`, 3 places): `uDecideKP` in `powP` after `uDecideSPPE` (the reading
  `exp(k b) = exp(b)ᵏ`, `pRun_spec`); `relPE` calls `uDecideRelK`. `Main.lean` unchanged (the
  default and strict modes reach both through `relText` and the reference decision).
  `--nocert` uses the same code: the certificate is proposed by `pellDFind` and enters only
  through `pellDChk` (as for `uDecideSPPD`).

The front end is `frontSqrtPEWith` with no pole (parity, squarefreeness, `A(0) ≠ 0`, the
denominator of `e₁` a constant times `tᵏAˡ`), so `frontSqrtPEWith_sound` and
`frontSqrtPEWith_irr` are reused; the integrand must be `e₁θ` with no rational part.

### Refusals (the route gives no answer; checked by `#eval` of `uDecideKP`)

| input | why | `rtb` |
|---|---|---|
| `1/√(e⁵ˣ + x²)`, `(5x − 2)/√(e⁵ˣ + x²)` | `5(P₊ − ∞) = div(θ − x)`: torsion, the search finds no certificate (9 ms) | N and E by `uDecideS` (`keDecide` with the witness), as on main |
| `1/√(e⁵ˣ − eˣ + 1)` | constant curve, `δA = 0`: no certificate (19 ms) | N by the constant-curve route of session 10 (6 to 12 s, as on main) |
| `1/√(e⁵ˣ + x eˣ)` | `A(0) = 0` | undecided (as on main) |
| `1/√(e⁴ˣ − eˣ + x²)` | even degree | undecided (as on main) |
| `√(e⁵ˣ − e³ˣ + x²)/(eˣ − 2)` | a pole | N by `uDecideSPPD` (0.15 s) |

`(5x − 2)/√(e⁵ˣ + x²) = (log((θ − x)/(θ + x)))′` is the torsion example with an elementary
integral that is not of the form `(Bθ)′`: a decider that concluded "no logarithm" without the
certificate would be wrong on it.

### Checked independently (`agents/a68/check.py`, sympy and Cantor's algorithm of `a63/jac.py`)

1. The E vectors are derivatives: `(xθ)′`, `(eˣθ)′`, `(θ/x)′`, `(e⁻ˣθ)′` on `t⁵ − t³ + x²`,
   `(xθ)′` on `t⁷ − t³ + x²`, `(log((θ − x)/(θ + x)))′` on `t⁵ + x²`.
2. `P₊ − ∞` is not torsion, without the Pell equation and without the derivation: a torsion
   class of order `N` over `ℚ(x)` has reduction of order `o` with `N = o·pᵏ` at a good
   `(x₀, p)`; two primes with incompatible orders exclude it. `t⁵ − t³ + x²`: 28 at
   `(1, 3)`, 38 at `(1, 5)`; `t⁵ − t + x²`: 29, 71; `t⁵ − x t³ + (x − 1)t + x²`: 28, 38;
   `t⁷ − t³ + x²`: 49, 385; `t⁷ − t⁵ + x²`: 71, 258. Control `t⁵ + x²`: order 5 everywhere.
3. `D(B)A + B·D(A)/2 = G` has no solution `B ∈ ℚ(x)[t, 1/t]` (`D = d/dx + η t d/dt`): the
   coefficients of `B` are forced from the top (`b′ + (i + n/2)η b = r` has at most one
   rational solution) and an equation fails. `G = 1`, `x`, `t³`, `1/x`: `B = 0` forced;
   `G = A`: `B = 2/5` forced, residual `−2/5` at `t³`; `G = A/x`: `b′ + (5/2)b = 1/x` has no
   rational solution; `(xθ)′ + 1/θ`: `B = x`, residual 1. Controls `(xθ)′`, `(θ/x)′`,
   `(tθ)′`, `(θ/t)′`: `B` found.
4. The remainders of the relation vectors recomputed: `c = 1/2`,
   `G = (2t³ − 5x² + 2x)/(2x)` (quintic), `G = (2t⁵ − 7x² + 2x)/(2x)` (`t⁷ − t⁵ + x²`),
   `c = 3/2` with the same `G` for the sum with `(log U)′`; each is N by 3.
5. On the torsion curve `t⁵ + x²`: `1 − c(5x − 2) ≠ 0` for every constant `c`, and `B = 0`
   is forced: `1/θ` is N.

### Measured

New vectors (23: 17 N, 6 E), four modes: all correct. Slowest new vector: 6.5 s default and `--total`, 2.2 s `--ref`, 2.3 s `--nocert` (`1/√(e⁵ˣ − x e³ˣ + (x − 1)eˣ + x²)`).

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| `1/√(e⁵ˣ − e³ˣ + x²)` | 1.8 s | 0.7 s | 0.19 s | 0.17 s |
| `√(e⁵ˣ − e³ˣ + x²)/(x(e²ˣ − 1))` | 0.36 s | 0.37 s | 0.42 s | 0.36 s |
| `√(e⁷ˣ − e⁵ˣ + x²)/(x(e²ˣ − 1))` | 0.66 s | 0.71 s | 0.74 s | 0.71 s |
| `1/√(e⁷ˣ − e³ˣ + x²)` | 1.5 s | 1.5 s | 0.49 s | 0.47 s |
| `1/√(e⁵ˣ − x e³ˣ + (x − 1)eˣ + x²)` | 6.4 s | 6.5 s | 2.3 s | 2.2 s |

(alone on the machine, before the benchmarks). `uDecideKP` interpreted: 0.1 to 1.1 s on the
inputs it answers, 9 to 22 ms on those it refuses.

### Benchmarks (clone `rtb-a68`, 1545 vectors of main plus 23 new; two modes at a time)

`bench.py 20`: ok 1568, wrong 0, timeout 0 (1210.1 s, slowest 11.01 s, `root(2x^6+1, 6)`, a
vector of main). `--total`: ok 1568, wrong 0, timeout 0, outside 0 (1334.0 s, slowest 11.83 s,
the same). `--ref`: ok 1568, wrong 0, timeout 0, outside 0 (464.7 s, slowest 10.92 s, the same).
`60 --nocert`: ok 1568, wrong 0, timeout 0, outside 0 (422.8 s, slowest 10.84 s, the same).

### Left

1. **A rational part.** `uDecideKP` asks `e = e₁θ` (`e₀ = 0` after `SE.split`). `e₀ + e₁θ`
   needs the sum front end (`frontSqrtSum` with this solver for the root part); not written.
2. **Negative multiples in the reading.** `exp(-x)/sqrt(exp(5*x)-exp(3*x)+x^2)` is undecided
   in the four modes although `1/(exp(x)*sqrt(…))` is decided (N, 0.15 s): the reading of
   `powP` (`toUP`/`polyBase`) does not take `exp(−x)` as `exp(x)⁻¹` here. Not this session's
   code; the solver takes `tᵏ` in the denominator.
3. **The torsion case in genus ≥ 2 beyond what the oracle finds.** When `P₊ − ∞` is torsion
   the certificate fails and `keDecide` decides only if its oracle finds the order (it does on
   `t⁵ + x²`, order 5). A proposal of the order by Cantor's algorithm at two specializations
   (as `torsOracleH` for constant curves, session 10) would cover the rest; no example at
   hand that needs it.
4. **`A(0) = 0`** (`t | A`): `θ² = t·A₁`, one place above `t = 0`, ramified; `keDecide`'s
   theory assumes `A(0) ≠ 0` and nothing here changes that. **Even degree** without poles:
   the units `p² − Aq² = κ tⁿ` (the classes `δ₀` and `δ∞` both enter); `ke_core_nontors`
   carries `Nat.Coprime 2 (deg A)`. The statement would be: no function with finite divisor
   `μδ₀`, orders at infinity free, i.e. `no_div_multi_gen` at `[0]` again (it has no parity
   hypothesis), but the conclusion "the logarithms are constants times powers of `t`" needs
   the Pell units excluded as well (`μ = 0`: `p² − Aq² = κ`), a second certificate.
5. **Levels above 0**: `pellDFind` uses the bounded search on the codes there (session 10,
   "Left" 4); the theorem has no restriction.
6. Constant curves without poles in genus 3: `1/sqrt(exp(7*x)-exp(x)+1)` gives no answer
   within 40 s in `--ref` here (the certificate is empty, and the route of session 10 is
   limited to genus 2); not compared with main.
7. Unchanged: session 11b's list (the family of `U`, `N > 1`, several classes).

## Session 12 (a69, even degree, elementary side; 2026-12-01, clone `rtb-a69` at 886c00f)

### Result

* **Elementary answers in even degree** (session 11, "Left" 1 and 3; session 11b, "Left" 2): the
  E examples of session 11 are answered *elementary* in the four modes, with the same answer and
  the same time in each (no search argument, no certificate data): `½ D log(U/Ū)` on
  `θ² = (e²ˣ+1)² − x(eˣ−1)²` in 0.5 to 0.8 s (main: no answer / outside, 13 to 30 s), the same
  with `e³ˣ + 1` (degree 6) in 1.1 to 1.4 s (main: time limit), with `μ ≠ 0`
  (`θ² = (e²ˣ+1)² − x e²ˣ(eˣ−1)²`) in 1.0 s, the Pell unit `e²ˣ + 1 + θ` of norm `−x` on
  `θ² = (e²ˣ+1)² + x` in 0.02 s (the tool reads this curve as a conic in `e²ˣ`; the Pell unit
  `e²ˣ + eˣ + 1 + θ` on the quartic `(e²ˣ+eˣ+1)² + x`: 0.3 s), and `D(θ + ½ log(U/Ū))` in 2.3 s.
* **Genus 0 (`deg A = 2`) is reduced, and decided on the elementary side only.** The function
  always exists and is found; `√(e²ˣ − eˣ + x²)/(x(eˣ − 1))` gets a checked proposal
  (`U = θ − t + 1 − x`, `c = 1`) and its remainder
  `((2x² − x − 1)t − 2x³ + 3x²)/((2x² − x)θ)` has no pole, but no decider of the tool answers a
  pole-free integrand on a conic over an exponential (`1/√(e²ˣ − eˣ + x²)` is outside the four
  modes), so the target stays undecided (0.6 s instead of 0.3 s). Exact derivatives on conics
  (`D log((θ − x)/(θ + x))`, sums of the three kinds of logarithms, with `(Bθ)′`) are answered.
* Item 3 (relations among several poles that block the certificate): designed and checked in
  sympy, not formalised (see below).

### What was built

Nothing new was needed in the trusted reduction: `REL.relCheck_iff` and `relRun_ok` of session
11b take any list of logarithmic terms `c · D′/D` and any remainder. New:

1. **The proposal** (`Mixed/UnifiedRelPropE.lean`, `RelPE.relPropE`, untrusted). `e = e₁θ`,
   `θ² = A ∈ ℚ(x)[t]` of degree `≥ 2`, `t = exp(b)`, `b ∈ ℚ[x]`. The poles of `e₁A` at
   `t ≠ 0` must be simple, at rational constants `cⱼ` (at most three) and at most one point
   `c(x)` of `ℚ(x)` (a factor of degree 1 of the denominator), with ordinates `βⱼ ∈ ℚ(x)`, and
   the numbers `rⱼ = ρⱼβⱼ/(b′cⱼ − cⱼ′)` (`ρⱼ` the residue of `e₁` in `t`; `(t − c)′ = b′t − c′`)
   rational constants; the
   multiplicities `nⱼ⁰` are the smallest integer vector proportional to the `rⱼ` (the sign of
   `nⱼ⁰` chooses the point above `cⱼ`). For `N ∈ {1, 2, 3}`, `μ ∈ {0, ±1, ±2}` (when
   `√A(0) ∈ ℚ(x)`), `d ∈ {d₀, d₀+1, d₀+2}` (`d₀ = max(g, ⌈M/2⌉)`, `M = N∑|nⱼ⁰| + |μ|`) and the
   two branches at infinity (when the leading coefficient of `A` is a square): the linear
   system over `ℚ(x)` for `p` (`deg ≤ d`) and `q` (`deg ≤ d − g`) saying that `p + qΘ`
   vanishes to the order `N|nⱼ⁰|` along the branch `Θ = ±βⱼ + …` of `√A` at `cⱼ` (Taylor
   coefficients of the square root, `serSqrt`), to the order `|μ|` at `t = 0`, and that
   `p + qΘ∞` has degree at most `M − d` (`Θ∞ = s₀t^g + …`; these `2d − M` equations are absent
   when `2d = M`, the only case tried when the leading coefficient is not a square; for odd
   degree `deg p ≤ M/2`, `deg q ≤ (M − deg A)/2`, nothing at infinity; `M ≤ 12` and at most 16
   unknowns, so that residues in a ratio like `1 : 100` fail at once). There are `2d` equations
   and `2d − g + 2` unknowns: always a solution for `g = 1`, a relation for `g ≥ 2`. A system is
   first specialised at a rational `x₀` and dropped when it has full rank there (then it has
   full rank over `ℚ(x)`); otherwise its null space is computed over `ℚ(x)` (`PellFast`'s
   fractions). For a solution: the norm `p² − Aq²` must have no zero outside `0` and the `cⱼ`;
   `V = 2W = (2A(pq′ − p′q) + pqA′)/(A(p² − Aq²))` (`U′/U − Ū′/Ū = Vθ`); `c = (e₁/V)(c₁)` must be
   a rational constant; the remainder is `G/θ`, `G = (e₁ − cV)A`, accepted when its denominator
   is a power of `t`. The logarithmic terms are `c log(p + qθ) − c log(p − qθ)`.
2. **Exact derivatives** (`solveB`, untrusted): `B ∈ ℚ(x)[t, 1/t]` with `B′A + BA′/2 = G` by
   undetermined rational coefficients (`B = B̃/t^s`, the denominator of the coefficients
   `gcd(d, d′)` for `d` the denominator of `G` in `x`, numerators of degree at most that of `G`
   plus `deg gcd + 1`; a linear system over `ℚ`, at most 60 unknowns). Without poles `c` is not
   given by a residue: `c` and `B` are solved together (`G = e₁A`, one more column `VA`); if
   that fails `c` is the ratio of the leading or of the trailing coefficients of `e₁` and `V`.
   The search stops at the first proposal whose remainder is `0` or `(Bθ)′`; else it returns
   the first two proposals.
3. **The check of `F′`** (`Mixed/UnifiedRelExact.lean`, 97 lines): `REL.exactK e F` (`e = qF′`
   in normal forms, `q ∈ ℚ`), **`exactK_hei`**, `exactD`, **`exactD_ok`**. It is `axCheckE` with
   the flags `flK e 8` and the test `nzE || nzT … 8` of `zeroNF`: `rtDecideP` (flags `fListD`)
   answered nothing on `θ′` for the radicand `(e²ˣ+1)² − x(eˣ−1)²`, which it cannot prove
   nonzero (the same obstacle as session 11b's "A ≠ 0 in degree 5").
4. **The decider** `uDecideRelE D`: the proposals in turn; `relE` when the remainder is `0`,
   else `relRun (dF D F)` (`exactD F`, then `D`); **`uDecideRelE_ok : UOK D → UOK
   (uDecideRelE D)`**. For the tool: `relDE` (`rtDecideE`, `uDecideS` without search,
   `uDecideTw`; `relDE_ok`) and `uDecideRelX` = `uDecideRelE` with `relDE`, then a second
   `uDecideRelE relDE` on the remainder (**`uDecideRelX_ok`**, **`uDecideRelX_spec`**, the
   shape of `uDecideS_spec`). All on `propext`, `Classical.choice`, `Quot.sound`.
5. **The hook**: `relPE` (`CLI/Parse.lean`) runs `uDecideRelX` when `uDecideRel` gives no
   answer; `Main.lean` is unchanged (`relText`). No search argument is used, so `--nocert`
   depends on the proposal only through `relCheck`, `exactK`.

Where the time goes: the proposal takes 0.1 to 0.25 s *interpreted*; the rest is `relCheck`
(the normal form of `e − L − e′` over `x`, `t`, `θ`). With a non-zero remainder the first
version ran `relCheck` twice (`relE`, then `relRun`): now `relE` only when the proposal says
`0` (4.3 s → 2.3 s on `D(θ + ½ log(U/Ū))`).

### Measured (four modes; the times agree within 5 % across the modes)

| integrand = D of | curve | the relation | time |
|---|---|---|---|
| `½ log(U/Ū)`, `U = h + θ` | `(t²+1)² − x(t−1)²` | `2Δ + 2δ∞ ~ 0` (norm `x(t−1)²`), `c = 1/2` | 0.8 s |
| the same | `(t³+1)² − x(t−1)²` | | 1.4 s |
| the same | `(t⁴+1)² − x(t−1)²` (degree 8) | | 2.3 s |
| the same, `t = e^{x²}` | `(t²+1)² − x(t−1)²` | | 1.0 s |
| the same | `(t²+1)² − x t²(t−1)²` | with `2δ₀` | 1.0 s |
| the same | `(t²+1)² − x(t−1)²(t+2)²` (two poles) | | 3.4 s |
| the same | `(xt²+1)² − (x+1)(t−1)²` | | 1.4 s |
| `log(U/Ū)` | `(t²+1)² − x(t²−1)` (poles `±1`) | `Δ₁ + Δ₋₁ + 2δ∞ ~ 0`, `c = 1` | 0.5 s |
| `log(U/Ū)` | `(t²+x)² − (t−1)²` | | 0.6 s |
| `log(U/Ū)` | `(t²+t+1)² − x(t−1)³` | `3Δ + …` | 2.2 s |
| `½ log(U/Ū)`, Pell unit `t²+t+1+θ`, norm `−x`; the same `+ xθ` | `(t²+t+1)² + x` | no pole, `δ∞` torsion | 0.3, 0.9 s |
| `½ log(U/Ū)`, Pell unit, norm `−x` | `(t²+1)² + x` (read with `T = e²ˣ`: the conic `(T+1)² + x`) | no pole | 0.02 s |
| the same `+ θ`, `+ xθ` | `(t²+1)² + x` | `c` and `B` solved together | 0.04 s |
| `½ log(U/Ū) + θ` | `(t²+1)² − x(t−1)²` | `B = 1` | 2.4 s |
| `3/2 log(U/Ū) + tθ` | `(t²+1)² − x(t−2)²` | `B = t` | 4.0 s |
| `log((θ−x)/(θ+x))` | `t² − t + x²`, `2t² − 2t + x²` (genus 0) | `Δ + δ₀` | 0.06 s |
| the same `+ θ/x`, `+ tθ/x`, `2 log + (t+x)θ` | `t² − t + x²` | | 0.3 to 0.6 s |
| `log((θ−x)/(θ+x)) + ½ log` of the Pell unit `t − ½ + θ` | `t² − t + x²` | one function for the sum | 0.25 s |
| `log(U/Ū)`, `U = t + ½ + θ` (norm `¼ − x`), `+ xθ` | `t² + t + x` | | 0.01, 0.03 s |
| `3 log(U/Ū) + xtθ` | `4t² + t + x` | | 0.05 s |

Every vector is printed by `agents/a69/gen.py` from the antiderivative, and the printed string
is compared numerically (30 digits, three points) with the sympy derivative of the
antiderivative before it is written.

A pole at a point of `ℚ(x)` (added last): `U = t² + θ` on `t⁴ + t + x² + 1` (norm
`−(t + x² + 1)`, the pole at `t = −x² − 1`) 0.24 s; `U = t² − x + θ` on
`t⁴ − (x+1)t² + xt + x²` 0.8 s; `U = t² + t + θ` on `(t² + t)² + xt + 1` (pole at `−1/x`)
0.6 s. On main: no answer at the time limit.

Failing inputs: the Manin vectors of sessions 8 to 11 (no relation) cost 0.03 to 0.08 s
interpreted in the proposal (every system has full rank at `x₀`); a genus 0 input with a
remainder that is not a derivative costs 0.35 s more than on main (all the systems are solved,
two proposals checked).

### Genus 0, what is missing (item 2)

On a conic every divisor of degree `0` is principal, so with `g = 1` the proposal always
succeeds: `2d` equations, `2d + 1` unknowns (`N = 2`, `2d = M` when the leading coefficient is
not a square, e.g. `2t² − 2t + x²`). The integrand is then `c(U′/U − Ū′/Ū) + G/θ` with `G/θ`
free of poles, and the question is the pole-free one: is `G/θ = (Bθ)′ + c₁L₁ + c₂L₂`, `L₁`, `L₂`
the logarithmic derivatives of the two units (a Pell unit: `∞₊ − ∞₋ ~ 0`; a function with
divisor `P₊ − P₋`)? The elementary side is what `solveB` and the second `uDecideRelE` look for.
The *not elementary* side needs the theorem that a Liouville form of a pole-free `G/θ` has this
shape with `B ∈ ℚ̄(x)[t, 1/t]` of bounded degree: the pole-free branch of `kxDecide`
(`kxDecideNC`, `kxSolveC`), which is proved for odd degree through the Riemann–Roch layer at the
one place at infinity; and then a decision of the linear differential system for the
coefficients of `B` with the constants `c₁`, `c₂` as parameters. A rational parametrisation
does not turn this into a known case: with `w = (θ − x)/t` on `t² − t + x²`,
`t = (2xw + 1)/(1 − w²)` and `w′ = (2xw − 2w + 1)(1 − w²)/(2(xw² + w + x))`, not a polynomial
in `w`, so `ℚ(x)(w)` is not a monomial extension of `ℚ(x)`. Not started.

### Item 3 (several poles, a relation that is not a multiple of the residue divisor): design

Checked with sympy (`agents/a69/lin.py`, on session 11's `dc.py`): for `t⁴ − t² + x²` at the
points `1, −1, 0` the derivable rows have rank 2 of 5 and contain no `(1, cⱼ, cⱼ², …)`, but they
contain `½(1, 1, 1, 1, 1) − ½(1, −1, 1, −1, 1)`. So `S(1) − S(−1) = 0` for every solution, i.e.
(`S(cⱼ) = 2nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)`, both products equal to `2`) `n₁β₁ = n₋₁β₋₁`: the relation
`Δ₁ + Δ₋₁ + 2δ₀ ~ 0` and nothing else. For the residue divisor `Δ₁ − Δ₋₁` of
`eˣ√(e⁴ˣ − e²ˣ + x²)/(x(e²ˣ − 1))` (`β₋₁ = −β₁`, `n₁ = n₋₁ = N`) this forces `N = 0`: *not
elementary*, expected, not proved. The statement to formalise:

    CertL P g c ν :  the row  a_k = ∑ⱼ νⱼ cⱼᵏ  is derivable (Der), and
    (∀ j, νⱼ ≠ 0 → 0 < nⱼ)  ⇒  ∑ⱼ νⱼ nⱼ βⱼ ∏_{i≠j}(cⱼ − cᵢ) = 0

(the proof of `pell_multi_none_gen` with the sum kept; `pell_multi_gen` gives `S(cⱼ)` only for
`nⱼ > 0`, which is why `ν` must be supported on the poles of the class with a non-zero
multiplicity). Then `no_div_multi_gen`, `hnorel_multi_gen` with the hypothesis
`∑_q ν_q m_q β_q c_q ∏_{i≠q}(c_q − c_i) ≠ 0` in the code field in place of `m_{q₀} ≠ 0` (the
point `0` gets the weight `0`), the same change in `kx_forward_pellE`, a checker `pellDChk` with
the final row `∑ⱼ νⱼ cⱼᵏ` and a search that solves for `μ` and `ν` together. Six files to copy
and adapt; none written.

### Left

1. Genus 0, the *not elementary* side (above): the pole-free theorem for even degree. The same
   theorem for `g ≥ 2` would decide the remainders of the relation cases in even degree.
2. Item 3 (above).
3. The family of the proposal: several poles at non-constant points or conjugate ones (a
   root finder in `ℚ(x)` and its extensions is missing), ordinates in a quadratic
   extension of `ℚ(x)`, multiple poles (`D(θ/(x(eˣ − 1)))` on the quartic: default mode only,
   14 s, as on main), more than three poles, `N > 3`, `|μ| > 2`, `deg p > d₀ + 2`, a logarithm
   in place of the exponential.
4. Without poles and without a solution `(c, B)`, `c` is a guess (ratio of the leading or
   trailing coefficients); with a decider of pole-free remainders the right statement is a
   parametric one (`c₁L₁ + c₂L₂` with unknown constants).
5. `relCheck` is the cost (0.5 to 4 s): the normal form of `e − L − e′` with the denominators
   `p ± qθ`, `A`, and those of `e`.

### Benchmarks (clone `rtb-a69`, 1545 vectors of main plus 31 new, two modes at a time)

`bench.py 20`: ok 1576, wrong 0, timeout 0 (1197.4 s, slowest 11.56 s, `root(2x^6+1, 6)`).
`--total`: ok 1576, wrong 0, timeout 0, outside 0 (1302.5 s, slowest 11.16 s, the same).
`--ref`: ok 1576, wrong 0, timeout 0, outside 0 (459.0 s, slowest 10.36 s, the same).
`60 --nocert`: ok 1576, wrong 0, timeout 0, outside 0 (420.4 s, slowest 10.22 s, the same).
Slowest new vector: 3.9 s in each mode (`D(3/2 log(U/Ū) + tθ)` on `(t²+1)² − x(t−2)²`).

## Session 13 (a72, relations among several poles; 2026-12-01, clone `rtb-a72` at 74462ab)

### Result

`exp(x)*sqrt(exp(4*x)-exp(2*x)+x^2)/(x*(exp(2*x)-1))` (residue divisor `Δ₁ − Δ₋₁` on
`t⁴ − t² + x²`, where `Δ₁ + Δ₋₁ + 2δ₀ ~ 0`) is decided *not elementary* in the four modes (0.16 s
default, 0.65 s `--total`, 0.2 s `--ref` and `--nocert`; main: "no answer at this bound" /
"outside"). So is the quintic `exp(x)*sqrt(exp(5*x)-exp(3*x)+x^2)/(x*(exp(2*x)-1))` (`Δ₁ − Δ₋₁`,
with `Δ₁ + Δ₋₁ + 3δ₀ ~ 0`), and every input found whose poles are related among themselves while
the residue divisor is not a multiple of the relation: 17 new vectors, 15 of them undecided on
main (five at its time limit in some mode). Item 3 of session 12 (a69's design `CertL`) is
formalised as designed, with one simplification: no condition on the support of `ν`.

### The statement

For Pell data `p² − A q² = κ ∏ⱼ (t − cⱼ)^{2nⱼ}` at the points `(cⱼ, βⱼ)` (distinct constant
abscissae; `q(cⱼ) ≠ 0`, `p(cⱼ) + q(cⱼ)βⱼ = 0` where `nⱼ > 0`), the polynomial `S` of the identity
(L) has the value `S(cⱼ) = 2nⱼβⱼ∏_{i≠j}(cⱼ − cᵢ)` at **every** point, not only where `nⱼ > 0`:
where `nⱼ = 0`, `q S = 2p′T − p u` and `p S = (2A q′ + q A′)T − A q u` give
`q(cⱼ)S(cⱼ) = p(cⱼ)S(cⱼ) = 0` (`T(cⱼ) = 0`, `u(cⱼ) = 2nⱼ∏ = 0`), and `p`, `q` do not both vanish
at `cⱼ` because the norm does not. So a derivable row `a_k = ∑ⱼ νⱼ cⱼᵏ` gives, for any weights
`νⱼ` in the code field,

    ∑ⱼ νⱼ nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ) = 0                                         (R)

one linear relation that the multiplicities of every principal divisor `∑ nⱼ(Pⱼ − ιPⱼ)` (orders
at infinity free) satisfy. The certificate of sessions 9 and 11 is the case of `ν` supported at
one point. For the hypothesis `hnorel` of `kxe_norel` (no function with finite divisor
`N·Δ_{k₀} + μ·δ₀`): the points are `0` and the poles, the weight of `0` is `0` (its multiplicity
and its sign are unknown), `nⱼ = N m_q` on the poles of the class `k₀` and `0` on the others, and
(R) is contradicted when

    W = ∑_{q ∈ k₀} ν_q m_q β_q c_q ∏_{i≠q} (c_q − c_i) ≠ 0

(the factor `c_q` is `c_q − 0`). The ordinates of one class are `β_q = γ_q ∏_T √g` with
`γ_q = c̃_q (η c_q − c_q′) R_q / B(c_q)` in the code field and the same last factor for the whole
class (`kxm_abs`), so `W ≠ 0` is a check on codes: `kxLW q₁ νs` with `γ_q` in place of `β_q`. The
weights of the poles outside the class are free (their terms vanish), which is why the support
condition of the design would have been a loss: a row mixing two square classes is usable.

### Proved (standard axioms; 8 new files, 1452 lines; nothing upstream edited)

* `Mixed/PellLin.lean`: `CertL P g ts a` (the abscissae are constants and the row `a` is
  derivable), **`pell_multi_all`** (`pell_multi_gen` for distinct abscissae with `S(cⱼ)` at every
  point), **`pell_multi_lin`** (the relation (R) for Pell data of any degree, `deg P ≤ 2g + 1`).
* `Mixed/PellLinLink.lean`: **`no_div_multi_lin`** (no function with finite divisor
  `∑ nⱼ(Pⱼ − ιPⱼ)` when the `nⱼ` violate (R); `pell_of_div`, then `pell_multi_lin`).
* `Mixed/PellLinAdapter.lean`: **`hnorel_multi_lin`** (the hypothesis `hnorel` of `kxe_norel`,
  literally, from `CertL A g (0 :: poles) a`, `a_k = ∑_q ν_q c_qᵏ` and `W ≠ 0` on abstract
  ordinates).
* `Mixed/PellLCheck.lean`: `sumZ`, `pellLChk` (the steps of `pellDChk`, the final row
  `∑ᵢ νsᵢ csᵢᵏ`), **`pellLChk_sound`**, `sem_sumZ_ofFn`; `loopL`, `finalL`, `pellLSearchC`
  (untrusted).
* `Mixed/KXForwardPellL.lean`: `kxLT`, `kxLW` (the code of `W`), `eval_prodLin_erase`,
  **`kx_forward_pellL`**, **`kx_not_elementary_pellL`** (no parity, no `kxZ`).
* `Mixed/KXPellLDecide.lean`: `pellLFind` (untrusted), `kxPellLOK`,
  **`kxPellLOK_not_elementary`**, `kxDecidePellL`, **`kxDecidePellL_correct`**.
* `Mixed/FrontSqrtPolePellL.lean`: `frontSqrtPAnyWith` (the compilation of `frontSqrtPEvenWith`
  without its parity test, for a solver whose contract `SqrtPoleExpSoundE` asks no parity),
  **`frontSqrtPAnyWith_sound`**, `frontSqrtPAnyWith_irr`; `frontSqrtPellL` (no answer with fewer
  than two poles, before any compilation; else `frontSqrtPAnyWith` with `kxDecidePellL`),
  **`frontSqrtPellL_sound`**, `frontSqrtPellL_irr`.
* `Mixed/UnifiedSqrtPolePellL.lean`: `runSqrtPL`, `uDecideSPPL`, **`uDecideSPPL_spec`** (the
  shape of `uDecideS_spec`).

### The search (untrusted) and the check

`pellLSearchC`: the closure of the rows under `∇` (session 10's connection, `connD`, `nablaD`,
`pushD`, run until every row has been differentiated instead of stopping at a target), then one
null space: the pairs `(mu, ν)` with `∑ muᵢ rowᵢ = ∑_q ν_q (1, c_q, c_q², …)`, `q` over the poles
only. So `mu` and `ν` are solved together, and the basis of the solutions is returned, each
vector scaled to polynomial entries (`Fast.sclFR`). Over `ℚ(x)` only (`PellFast`); no proposal at
higher levels. `kxPellLOK` takes the first basis vector for which some pole `q₁` of non-zero
multiplicity has `kxLW q₁ ν ≠ 0` and `pellLChk` passes; a basis is enough because `W` is linear
in `ν`. The gate: at least two poles (with one pole the row is a multiple of `(1, c, c², …)`,
the certificate of `kxPellEOK`).

### Where it is hooked

* default mode (`poleRoute`): `frontSqrtPellD`, then `frontSqrtPellE`, then `frontSqrtPellL`,
  before the deciders with a torsion oracle.
* `refText` (`powP`): `uDecideSPPL` **first**, before `uDecideSPPD`. `uDecideSPPD` ends with
  `uDecideSPP` (three bounds, a torsion oracle at each), which costs seconds before the new
  route would be reached: with the route after `uDecideSPPE`, the quintic target took 1.1 s in
  `--ref` and `exp(x)*sqrt(exp(3*x)*(exp(2*x)-1)*(exp(2*x)-4)+x^2)/(x*(exp(2*x)-1)*(exp(2*x)-4))`
  6.7 s; first, 0.26 s and 0.74 s. With fewer than
  two poles the route stops in `runSqrtPL` before anything is compiled; with two poles or more
  it costs one compilation of the integrand, one closure and one null space, with or without
  success. (The first version tested the number of poles inside the solver and ran the odd and
  the even front end in turn: two compilations with a squarefree test each, which took
  `sqrt(exp(7*x)-x*exp(3*x)+(x-1)*exp(x)+x^2)/(x*(exp(x)-1))`, one pole, from 5.0 s to 12.4 s
  in `--ref`. Hence the gate before the compilation and the front end without parity; the
  vector is back at 5.0 s.) An input that a certificate reading one pole decides is now answered by
  `uDecideSPPL` in `--ref` (the same answer: a single `e_q` in the span is one of the
  combinations).

### Checked independently (sympy, `agents/a72/check.py`, `check2.py`, `check3.py` on a66's `dc.py`)

The span `R` of the derivable rows at the poles and `0` by prolongation, then the combinations
of the poles in `R`, then `W` from the residues of `e₁/t` (`n_q β_q ∝ ρ_q A(c_q)`: no choice of
sign). The prediction "some combination has `W ≠ 0`" agrees with `rtb` on every input tried:

| curve, poles | rank | combinations `ν` | integrand | `W` | `rtb` |
|---|---|---|---|---|---|
| `t⁴ − t² + x²`; `1, −1` | 2 of 5 | `(1, −1)` | `tθ/(x(t²−1))` | `x` | N (new) |
| | | | `θ/(x(t²−1))` (the relation) | `0` | no answer, correctly |
| | | | `(t+3)θ/(x(t²−1))` | `x` | N (new) |
| `t⁵ − t³ + x²`; `1, −1` | 4 of 5 | `(1, −1)` | `tθ/(x(t²−1))`, `(t+3)…`, `(2t+1)…` | `x`, `x`, `2x` | N (new) |
| | | | `θ/(x(t²−1))` (the relation) | `0` | N by `uDecideRelK` (session 12) |
| `t³ − t + x²`; `1, −1` | 3 of 4 | `(1, −1)` | `tθ/(x(t²−1))` | `x` | N (main: 6 s default, now 0.14 s) |
| `t⁶ − t⁴ + x²`, `t⁷ − t⁵ + x²`; `1, −1` | 5 of 6 | `(1, −1)` | `tθ/(x(t²−1))` | `x` | N (new) |
| `t⁶ − t² + x²`, `t⁷ − t³ + x²`; `1, −1` | 6 of 6 | all | | | N (already: one pole is read) |
| `(t²+1)² − x(t²−1)`; `1, −1` (`Δ₁ + Δ₋₁ + 2δ∞ ~ 0`) | 2 of 5 | `(1, −1)` | `tθ/(t²−1)` | `4` | N (new) |
| | | | `θ/(t²−1)` (`= D log(U/Ū)`, a69) | `0` | elementary (session 12) |
| `t⁴ − t² + 4x²`, `x t⁴ − x t² + 1`; `1, −1` | 2 of 5 | `(1, −1)` | `tθ/…` | `4x`, `1` | N (new) |
| `t²(t²−1)(t²−4) + x²`; `±1, ±2` | 7 of 8 | 3 (none a single pole) | `tθ/(x(t²−1)(t²−4))` | `21x/16, 0, −5x/16` | N (new) |
| `t³(t²−1)(t²−4) + x²`; `±1, ±2` | 7 of 8 | the same 3 | `tθ/(x(t²−1)(t²−4))` | the same | N (new; main: time limit) |
| `T³ − 5T² + 4T + x²`; `1, 4` (`Δ₁ + Δ₄ + δ₀ ~ 0`) | 3 of 4 | `(4, 1)` | `θ/(x(T−1)(T−4))` | `5x/68` | N (main: 2 to 8 s) |

The times of the new vectors: 0.1 to 2 s default, 0.5 to 5.8 s `--total`, 0.13 to 3.8 s `--ref`
and `--nocert` (the slowest: degree 7, four poles, 8 coordinates).

### Left

1. Levels above 0 (a logarithm or a second exponential below `eˣ`): `pellLFind` proposes
   nothing there (the fast arithmetic covers `ℚ(x)` only; session 10, "Left" 4).
2. The certificate proves non-principality only through one relation (R) per derivable
   combination. When the residue divisor satisfies every derivable (R) and is still not
   principal (the rows of (L) do not see all of the Mordell–Weil lattice of relations, or the
   divisor is a true relation), the route gives no answer: `√(e⁴ˣ − e²ˣ + x²)/(x(e²ˣ − 1))`
   (`Δ₁ + Δ₋₁`, a multiple of the relation with `2δ₀`) stays undecided, as on main: its
   remainder after `½ U′/U` is a pole-free integrand in even degree (session 12, a69, "Left" 1).
3. No kernel-checked example file was written (as `KXPellEExample.lean`): the checks of the new
   vectors are run by the compiled tool.
4. An unexpanded radicand such as `exp(2*x)*(exp(2*x)-1)*(exp(2*x)-4)+x^2` with the poles
   `e²ˣ = 1, 4` gives no output in `--ref` and `--nocert` within 100 s, on main as here (default
   and `--total` answer *not elementary* in 0.15 s through `poleRoute`, here only); the expanded
   form `exp(6*x)-5*exp(4*x)+4*exp(2*x)+x^2` is answered in 1.5 s in the four modes. The time is
   spent before `powP` reaches any Pell route; not investigated.
5. Unchanged: completeness (the theorem of the kernel), `kxZ = none` for the routes that use it.

### Benchmarks (clone `rtb-a72`, 1619 vectors of main plus 17 new, two modes at a time)

`--ref`: ok 1636, wrong 0, timeout 0, outside 0 (523.4 s, slowest 10.91 s, `root(2x^6+1, 6)`).
`60 --nocert`: ok 1636, wrong 0, timeout 0, outside 0 (483.3 s, slowest 10.82 s, the same).
`bench.py 20`: ok 1636, wrong 0, timeout 0 (1298.4 s, slowest 12.40 s, the same).
`--total`: ok 1636, wrong 0, timeout 0, outside 0 (1428.2 s, slowest 13.51 s, the same).
Slowest new vector: 4.0 s `--ref` and `--nocert`, 5.8 s `--total`, 2.0 s default.

## Session 13 (a71, pole-free, even degree; 2026-12-01, clone `rtb-a71` at 74462ab)

### Result

* **`1/sqrt(exp(2*x)-exp(x)+x^2)` and `sqrt(exp(2*x)-exp(x)+x^2)/(x*(exp(x)-1))` are decided
  *not elementary* in the four modes** (0.25 to 0.55 s; main: outside / no answer). Genus 0 is
  now decided in both directions when each of the leading and the constant coefficient of the
  radicand is a square in the tower or not a constant times a square
  (`1/√(e²ˣ + eˣ + x)`, `1/√(x e²ˣ + eˣ + 1)`, `1/√(x e²ˣ + eˣ + x + 1)`: not elementary).
* **Pole-free integrands in even degree `≥ 4`** are decided in both directions when the two
  Manin certificates pass: `1/√(e⁴ˣ − eˣ + x²)` (0.2 to 0.45 s), `e⁶ˣ` (0.6 to 0.85 s), `e⁸ˣ`
  (2 s), `θ`, `θ/x`, `x/θ`, `e²ˣ/θ`: not elementary; `(θ e⁻ˣ)′`, `(xθ)′`: elementary.
* **The remainders of the even-degree relation cases are decided** (session 12/a69 "Left" 1):
  `D(½ log(U/Ū)) + 1/θ` and `+ x/θ` on `θ² = (e²ˣ+1)² − x(eˣ−1)²` are *not elementary*
  (2.2 s, four modes; main: no answer).
* No new certificate format. New mathematics formalised: the Liouville theorem for a pole-free
  `G/θ` in any degree with an abstract family of logarithms; the classification of the Pell
  data `p² − A q² = κ t^{2n}` on a conic; "no Pell unit" from the Manin certificate of the
  reversed polynomial.

### The statement

`θ² = A(t)`, `t = exp(b)`, `A ∈ Fₘ[t]` squarefree, `A(0) ≠ 0`, `G/θ` with `G ∈ Fₘ[t, 1/t]/Aˡ`
(no pole at a finite `t ≠ 0`). In a Liouville form `G/θ = v′ + ∑ cᵢ uᵢ′/uᵢ` with `ℚ`-independent
constants the `uᵢ` have no zero and no pole at a finite place with `t ≠ 0` (`ke_prep`, which
never used the parity). Let `Γ` be the group of such functions of `Fₘ(t, θ)`. Hypothesis
`LogsIn W`: every `z ∈ Γ` has `z′/z ∈ Fₘ + ∑ⱼ ℚ · Wⱼ′/Wⱼ`. Then (`ke_liouville_logs`)

    G/θ = (aθ)′ + ∑ⱼ eⱼ Bⱼ θ,   a ∈ Fₘ(t),  eⱼ constants,  Bⱼ θ the odd part of Wⱼ′/Wⱼ,

i.e. `a′ + ½ (A′/A) a = G/A − ∑ eⱼ Bⱼ`: a parametric Risch equation over the tower, decided by
the verified solver (`prdeC`, sound and complete with constant parameters: `RdeSpecK`). The
"bounded degree of `B`" of the plan is not a separate statement: `a = B` is found, or excluded,
by the Risch solver. Conversely each column `Bⱼ θ = Wⱼ′/Wⱼ − ½ N′/N` is elementary
(`hei_colIn`), so the answer is an equivalence.

`Γ` modulo constants has rank at most 3 (`t`, a function with divisor `P₊ − P₋ + …`, a Pell
unit). Two cases are proved:

1. **No logarithm** (`logsIn_of_certs`, any degree): `z ∈ Γ` with orders `r`, `s` at `P±`.
   (i) `z² t^{−(r+s)}` has the finite divisor `(r − s)(P₊ − P₋)`, excluded for `r ≠ s` by
   `CertD A g [0] 0` (`no_div_multi_gen`: the orders at infinity free). (ii) then `z t^{−s}` has
   no finite zero or pole, so it is `p + qθ` with `p² − A q² = κ` (`pell_of_div_eq`: session
   11's `pell_of_div` with the function in the conclusion). Reversing (`p̃ = X^{deg p} p(1/X)`,
   …): `p̃² − Ã q̃² = κ X^{2 deg p}`, Pell data on the reversed curve with multiplicity
   `deg p` at `0`, `q̃(0) = lc q ≠ 0`; `CertD Ã g [0] 0` gives `deg p = 0`
   (`pell_multi_none_gen`, which asks nothing of `β` but `p̃(0) + q̃(0)β = 0`, `β ≠ 0`:
   `β = −lc p/lc q`), so `q = 0` (`no_unit_of_certR`). Hence `z = γ tˢ`. The second certificate
   is the "second certificate" of session 12 (a68, "Left" 4): the same checker on the reversed
   coefficient list. Nothing about the derivation `η` enters either certificate.
2. **Genus 0** (`logsIn_conic_gen`): `A = a t² + b t + c`, `b² ≠ 4ac`. With `a = s²`,
   `c = β²`: `V∞ = θ + s t + b/(2s)` (norm `−κ∞`, `κ∞ = b²/(4a) − c`),
   `V₀ = θ − β − (b/(2β)) t` (norm `−κ₀ t²`, `κ₀ = b²/(4c) − a`). For `z ∈ Γ`,
   `w = (z t^{−s})²` (or `(z t^{−r})²`) has the finite divisor `2n (P±)`, so `w = p + qθ` with
   `p² − A q² = κ t^{2n}`, and `PellConic.good_of_pell_gen`: such Pell data are
   `γ tⁱ V₀ʲ V∞ᵏ`. Proof, on polynomials only: if `t | q` then `t | p`, divide; else
   `p(0) = ∓β q(0) ≠ 0`, and with `ℓ = ±(β + (b/(2β)) t)`: `t² | (p − qℓ)(p + qℓ)` and
   `t ∤ p − qℓ`, so `(p + qθ)(θ + ℓ) = t² (p₁ + q₁θ)` with norm `κκ₀ t^{2n−2}`; for `n = 0`
   (a Pell unit, `good_of_unit`) `lc p = ±s lc q` and `(p + qθ)(s t + b/(2s) ∓ θ)` has a
   smaller `deg p` (the product of the two candidates `p p₀ ∓ qA` has degree `≤ 2 deg p` and
   one of them has degree `deg p + 1`). The exponents are those of the *square*, hence the
   rational coefficients `j/2`, `k/2` in `LogsIn`: the group of `t, V₀, V∞` has index 2 in `Γ`
   (`θ − s t + β` has divisor `P₋ − ∞₋` and norm `−(2sβ + b) t`), which costs nothing for
   logarithmic derivatives.
   When `a` is not a square in `Fₘ`: no Pell unit (`unit_trivial`: `lc p² = a lc q²`), no
   `V∞`. When `c` is not a square in `Fₘ`: `n = 0` (`pell_of_div_eq` gives
   `β = −p(0)/q(0) ∈ Fₘ` for `n > 0`), no `V₀`. (`SideI`, `Side0`; the missing logarithm is
   replaced by `W = 1`, whose column is `0`.)

Constants: the theorem is applied in the lifted realization of `ke_lift`, whose constants may
be larger. "Not a square in every realization" is proved as in `ke_forward_N`: the equation
`z′ + ½ (a′/a) z = 0` has no non-zero solution in the tower (`conSide_spec`, by
`halfKer_complete`). When it has one, `z² a = κ ∈ ℚ` and `s = √κ / z` is in the tower iff `κ` is
a rational square; otherwise (`a = 2`) the tool gives no answer (see "Left" 1).

### Proved (standard axioms; 5 new files, 2304 lines; nothing upstream edited)

* `Mixed/KEEvenCore.lean` (371): **`pell_of_div_eq`**; `LogsIn`; **`ke_liouville_logs`** (any
  degree, any finite family of witnesses `W₀ⱼ + W₁ⱼ y` with non-zero norms).
* `Mixed/PellConic.lean` (467, Mathlib only): `Good x V0 Vi` (the elements `γ xⁱ V₀ʲ V∞ᵏ`),
  `polA`, `polP`, `polL`, `polP_sq`, `polL_sq`; **`good_of_unit`** (Pell units, any `V₀ ≠ 0`),
  **`good_of_pell_gen`** (norm `κ X^{2n}`, any `V∞ ≠ 0` whose group contains the units),
  `good_of_pell`, **`unit_trivial`**.
* `Mixed/KEEvenLogs.lean` (537): **`no_unit_of_certR`**, **`logsIn_of_certs`**; `conic_core`,
  `logsIn_conic` (both square roots in `C`, stated directly); `SideI`, `Side0`, `conic_unit`,
  `conic_data`, **`logsIn_conic_gen`**.
* `Mixed/KEEven.lean` (755): `MTower.ke_core_logs` (the tower version, columns
  `logCol A W₀ W₁ 1`), `hcolPlain`; `kePellChkG`, `keDecideEv0`, **`ke_forward_ev0`**,
  **`keDecideEv0_correct`**; `ratSqrt`, `conSide`, **`conSide_spec`**, `conP0`, `conPi`,
  `conOK`, `keConic`, `ke_backward_two`, `ke_forward_two`, **`ke_forward_conic`**,
  **`keConic_correct`**; `keDecideEven` (the conic when `deg A = 2`, else the certificates),
  **`keDecideEven_correct`**: whenever it answers `some b`,
  `HasElementaryIntegral (B/(tᵏ Aˡ) · θ) ↔ b = true`, with no hypothesis on the parity.
* `Mixed/UnifiedSqrtEven.lean` (174): `keEvenSolve`, `frontSqrtKE` (session 11's
  `frontSqrtPEvenWith` with no pole), **`frontSqrtKE_sound`**, `runSqrtKE`, `uDecideKE`,
  **`uDecideKE_spec`** (the shape of `uDecideS_spec`), `uDecideKE_ok`; `relDK`, `uDecideRelXE`
  (`uDecideRelX` with `uDecideKE` first on the remainders), **`uDecideRelXE_spec`**.
* CLI (`CLI/Parse.lean`, 3 places): the import; `relPE` calls `uDecideRelXE`; `uDecideKE` in
  `powP` after `uDecideKP`. `Main.lean` unchanged. `--nocert` uses the same code: the
  certificates are proposed by `pellDFind` and enter through `pellDChk`, the square roots by
  `conSide` and enter through the check `s² = a`.

### Refusals (no answer from the new route)

| input | why | `rtb` |
|---|---|---|
| `1/√(2e²ˣ − 2eˣ + x²)` | `a = 2`: `√2` is not in the tower, but is a constant | no answer / outside (as on main), 0.1 to 0.4 s |
| `1/√((e²ˣ+1)² + x)`, `…(e²ˣ+eˣ+1)² + x` | a Pell unit: the reversed certificate does not exist | as on main (the E examples by `uDecideRelXE`) |
| odd degree, a pole, `A(0) = 0` | the parity test of `frontSqrtPEvenWith`, the list of poles, `β₀ = 0` | the earlier routes |

### Checked independently (`agents/a71/check.py`, `gen.py`, sympy; session 11's `dc.py`)

1. The conic logarithms recomputed: on `t² − t + x²`, `G∞ = ((4x+1−4x²)t − 2x)/(1−4x²)`,
   `G₀ = (2t − 4x³ + 4x² + x − 2)/(1 − 4x²)` (also by hand).
2. `G = D(B) A + B D(A)/2 + c₁G∞ + c₂G₀` solved by an ansatz over `ℚ` (`B` with `t`-degrees
   around those of `G`, coefficients with bounded numerators over the squared denominators):
   no solution for `G = 1, x, A, t, A/x, 1/x, 1/t`, for a69's remainder
   `((2x²−x−1)t − 2x³ + 3x²)/(2x²−x)` and for `G∞ + 1`; solvable with the expected constants
   for `G∞` (`[1, 0]`), `G₀` (`[0, 1]`), `(xθ)′ + G₀`, `3G∞ − 2G₀ + (θ/t)′` (`[3, −2]`). The
   same for `t² + xt + 1`, `x²t² + t + 1`, `4t² − t + x²`, `t² − t + x²` over `e^{x²}` and over
   `e²ˣ` (all N), the constant conic `t² + t + 1` (E, `c₂ = 1`), and the one-sided cases
   `t² + t + x`, `t² + 2t + x` (only `G∞`), `x t² + t + 1` (only `G₀`), `x t² + t + x + 1`
   (none): N, control `G∞ + (xθ)′` E. By hand for `1/θ` on `t² − t + x²`: the top and the
   bottom coefficient of `B` satisfy `b′ + (i+1) b = 0`, `x² b′ + (i x² + x) b = 0`, without
   rational solution, so `B = 0`, and `c₁G∞ + c₂G₀ = 1` forces `c₁(4x + 1 − 4x²) + 2c₂ = 0`.
3. Degree `≥ 4` without logarithms: `G = D(B)A + B D(A)/2` has no solution for `G = 1` on
   `t⁴ − t + x²` (also `x, A, A/x, t²`; control `(xθ)′` solvable), `t⁶ − t + x²`,
   `t⁸ − t + x²`, `t⁴ + t³ − 2t + x²`, `(t²+1)² − x(t−1)²` (`G = 1, x`).
4. The two certificates by the sympy prolongation of session 11 (`dc.run(A, [0])`, the point
   `0` in the span of the derivable rows): `t⁴ − t + x²` and its reverse (ranks 1, 2, 3 of 3),
   `t⁶ − t + x²` (4 of 4), `t⁸ − t + x²` (5 of 5), `t⁴ + t³ − 2t + x²`, `(t²+1)² − x(t−1)²`,
   each with its reverse. For `t⁴ − t + x²` the independence of `P₊ − P₋` and `∞₊ − ∞₋` is also
   session 11's Mordell–Weil check by reduction (rank 3 at `x₀ = 2, 3`).
5. The E vectors are printed from the antiderivative and compared numerically (30 digits,
   three points) with its sympy derivative.

### Measured (four modes: default, `--total`, `--ref`, `--nocert`)

| input | times | route |
|---|---|---|
| `1/√(e²ˣ − eˣ + x²)` | 0.53, 0.50, 0.25, 0.26 s | `uDecideKE` (conic, two logarithms) |
| `√(e²ˣ − eˣ + x²)/(x(eˣ − 1))` | 0.47, 0.50, 0.48, 0.47 s | `uDecideRelXE` (a69's proposal, remainder by `uDecideKE`) |
| `1/√(e²ˣ + eˣ + x)`, `1/√(x e²ˣ + eˣ + 1)` | 0.35, 0.35, 0.11, 0.12 s | `uDecideKE` (one logarithm) |
| `1/√(e⁴ˣ − eˣ + x²)` | 0.41, 0.47, 0.19, 0.17 s | `uDecideKE` (two certificates) |
| `1/√(e⁶ˣ − eˣ + x²)`, `1/√(e⁸ˣ − eˣ + x²)` | 0.84, 0.85, 0.57, 0.56 s; 2.2, 2.2, 1.9, 1.9 s | the same |
| `D(½ log(U/Ū)) + 1/θ` on `(e²ˣ+1)² − x(eˣ−1)²` | 2.2, 2.2, 2.3, 2.2 s | `uDecideRelXE` |
| `D(3/2 log(V∞/V̄∞) − log(V₀/V̄₀) + θ/t)` on `t² − t + x²` | 3.5, 3.6, 2.7, 2.7 s | `uDecideKE`, elementary |

New vectors (42: 31 N, 11 E), four modes: all correct; slowest 3.7 s (default and `--total`),
2.9 s (`--ref`, `--nocert`).

### Benchmarks (clone `rtb-a71`, 1619 vectors of main plus 42 new; two modes at a time)

`bench.py 20`: ok 1661, wrong 0, timeout 0 (1274.7 s, slowest 10.98 s, `root(2x^6+1, 6)`, a
vector of main). `--total`: ok 1661, wrong 0, timeout 0, outside 0 (1385.7 s, slowest 11.11 s,
the same). `--ref`: ok 1661, wrong 0, timeout 0, outside 0 (518.2 s, slowest 10.82 s, the same).
`60 --nocert`: ok 1661, wrong 0, timeout 0, outside 0 (479.5 s, slowest 10.53 s, the same).

### Left

1. **A square root that is a constant outside `ℚ` times an element of the tower**
   (`1/√(2e²ˣ − 2eˣ + x²)`: `z² a = κ` with `κ` not a rational square). In the lifted
   realization `√κ` exists and so does the logarithm; its column is `√κ` times a column over
   the tower (`logCol` with `Â = A/κ`, as `keDecide` normalizes), so the decision is the same
   parametric equation. Needed: `ke_lift` with two square roots (one for `a`, one for `c`) and
   `SideI`/`Side0` with the scaled witness. `conSide` returns `none` there.
2. **Degree `≥ 4` with a relation between `P₊ − P₋` and `∞₊ − ∞₋`** (a Pell unit, or
   `μδ₀ + λδ∞ ~ 0`): a certificate fails and `keDecideEv0` gives no answer; only the elementary
   side answers (a69's proposals). `ke_liouville_logs` takes the witness as it is; what is
   missing is `LogsIn` for one witness, i.e. that `Γ` has rank 1 over it: e.g. when
   `CertD A g [0] 0` passes (so `r = s`) and a Pell unit `U` is given, every unit `V` has
   `V^{deg U} = γ U^{± deg V}` (the signed degree at `∞₊`, read on the leading coefficients
   `lc p = ±s lc q`). Not written. No N example at hand that needs it.
3. **`A(0) = 0`** (item 4 of the task): not done. `t ↦ 1/t`, `θ = φ t^{g}` turns it into the
   reversed radicand, of the other parity with a non-zero constant term (even degree with
   `A(0) = 0` becomes a68's odd case, odd degree with `A(0) = 0` becomes the even case of this
   session), over `exp(−b)`; it needs that change of generator in the reading of the
   expression (a different root node), which no existing piece provides.
4. A rational part beside `e₁θ` (`e₀ ≠ 0`), as for `uDecideKP` (session 12, a68, "Left" 1).
5. Levels above 0: the theorems hold at every level; the certificate search is fast only at
   level 0 (`pellDFind`), `conSide` works at every level (`prdeC`).
6. The order of the routes: `D(x²θ + θ/t)` on `t⁴ − t + x²` is answered *elementary* by
   `uDecideKE` only after 143 s in `--ref` (the routes before it; an earlier clone gives no
   answer within 200 s), and `D(xθ)` on `x t² + t + x + 1` after 12.7 s by `rtDecide`. Neither
   is a vector. Running `uDecideKE` earlier would answer both at once.
7. `KEEvenLogs.conic_core`, `logsIn_conic` (both square roots in `C`) are superseded by
   `logsIn_conic_gen` and are not used by the decider.

## Session 14 (a74, the reading in front of the square-root routes; 2026-12-01, clone `rtb-a74` at a980a2a)

### 1. The hang of session 13, "Left" 4

Input: `sqrt(exp(2*x)*(exp(2*x)-1)*(exp(2*x)-4)+x^2)/(x*(exp(2*x)-1)*(exp(2*x)-4))` (without a
factor `exp(x)`: with it, the input has two exponentials, `direct` fails at once and `powP`
answers). Sampled (`sample PID`): `refTextE → uDecideS → uSearch → frontSqrtAutoP → frontSqrtSumP
→ frontSqrtPE → kxDecide → kxDecideC → torsOracleC → torsDecideR → prinTestK → colsNF →
branchCN`. With one exponential node the parsed expression is in the class of `uDecideS`; the
tool's search proposes `sqrtTowerP aU poles primes 30 2 N`, `N = 3, 6`, and its check runs the
torsion oracle of the curve, which has no limit. The expanded radicand has `exp(6x)`, `exp(4x)`,
`exp(2x)`: `direct` is outside its class and `powP` (certificates first) answers.

Fix: `Uni.uDecideSPPF` (new, `UnifiedSqrtPoleFast.lean`) before that call of `uDecideS` in
`direct`: on the first candidate of `sqrtPACands`, `runSqrtPL`, `runSqrtPD`, `runSqrtPEv`, and
nothing else (no `uDecideSPP`, no oracle). 0.18 s in `--ref`/`--nocert` (was: no answer in
100 s); the one-pole form `…/(x*(exp(x)-1))` 0.09 s (was 4.5 s). The order is the tool's; every
function has its theorem. Nothing else was found to hang among unexpanded radicands of `sqrt`
and `root(…, 3)` over `exp` and `log` (15 more inputs probed). One slow input of another kind
remains, see "Left" 4.

### 2. Negative multiples, `t ↦ 1/t`, `A(0) = 0`

State on main: `exp(-k b)` is read `inv(exp(b)^k)` (`PE.toUP`), the base being the first
exponential argument divided by the lcm of the ratios. Pure negative multiples worked (base
`-x`); mixed signs gave a radicand that is not syntactically a polynomial, which the front ends
refuse (they do not normalise the radicand: `(t + 1/t + x) t t` is refused too), and a radicand
divisible by `t` is refused by every solver (`A(0) ≠ 0` is needed at an exponential).

`UnifiedSqrtLaurent.lean`: `lauT T a` reads `a` as a list of terms `(cᵢ, kᵢ)`, `kᵢ ∈ ℤ` (sums,
negations, products, inverses of monomials; `lauT_val`: `a = ∑ cᵢ τᵏⁱ` for `τ = ρ(T) ≠ 0`).
`lauData b z a e`: `m = min kᵢ`, `a′ = [0·z +] ∑ cᵢ T^(kᵢ − m)` (`lauSum_val`: `τᵐ a′ = a`),
`e′ = e[√a ↦ √a′ · T^(m/2)]`, with `m` even, `a′ ≠ a` syntactically, and checks on the nodes
(the new root is new, the nodes of `e′` are those of `e` and the new root, and conversely).
**`lau_core`**: a realization `ρ′` of the nodes of `e′` (`ρ′(√a′) = ρ(√a) τ^(−m/2)`), generating
the same field, with `⟦e′⟧ρ′ = ⟦e⟧ρ`. So every decider with a theorem in the shape of
`uDecideS_spec` applies to `e′`: `uDecideLauF b e` uses `uDecideSPA` (the chain of `powP` as one
function: `uDecideSPPL`, `uDecideSPPD`, `uDecideSPPE`, `uDecideKP`).

The change of generator `t ↦ 1/t` needs no theorem of its own: the tool reads with the base `−b`
(`toUP` gives `exp(k b) = inv(exp(−b)^k)`), and `lauData` turns `s^(−d) N*(s)` into the reversed
polynomial `N*`. Route `powL` (after `powP`): for the bases `b`, `−b`: with `−b`, `uDecideSPA`
as it is; then `uDecideLauF`. With `a = tᵐ N(t)`, `N(0) ≠ 0`, `d = deg N`: read in `t` when `m`
is even, in `1/t` when `m + d` is even; when both are odd, `t = 0` and infinity are both branch
points and nothing reads it (`√(eˣ + e⁻ˣ + x)`, `√(e³ˣ + x eˣ)`).
`A(0) = 0` (a71's remark): `√(e⁴ˣ + x eˣ)/(eˣ − 2)` is read in `s = e⁻ˣ` as
`√(1 + x s³) s⁻²/(1/s − 2)` and decided; `√(e⁶ˣ + x eˣ + x e³ˣ)` (no pole) by `uDecideKP` on
`1 + x s⁵ + x s³`. The pole-free genus 1 case (`√(e⁴ˣ + x eˣ)`) has no decider here (`uDecideKP`
needs genus ≥ 2), and a71's `uDecideKE` is not in this clone: add it to `uDecideSPA` at the merge.

### 3. Levels above `ℚ(x)`

Assessment. The checkers and the theorems are generic in the level (`kxPellDOK`, `kxPellLOK` at
any `m`); three things stopped the routes above `ℚ(x)`:
(a) `sqrtPACands` exists for one exponential or logarithm only (`[T]`), so no pole was proposed;
(b) the front ends build the tower from the nodes of `spE a e₁ cs` in the order of their first
occurrence (radicand first) and solve at the last node: `√(e³ˣ − eˣ + log² x)` puts `log x` on
top, `√(log² x + e³ˣ − eˣ)` puts `eˣ` on top; (c) `pellLFind` proposed nothing at `m + 1`
(`pellDFind` already ran the bounded `pellDSearch` there).
Done: (b) by `lauData` with the prefix `z` = the sum of the other nodes (`a′ = 0·z + …`, the
same `lau_core`); (a) by `sqrtPMCands` (untrusted): the other nodes replaced by the polynomials
`x^(i+2) + i + 3`, `TW.polesOf` over `ℚ(x)`, the constant poles kept; every decider checks the
poles it is given (`divLins`); (c) `pellLFind` at `m + 1` (and at level 0 when a code involves
the generator of the curve): `pellLSearchC` on the codes with `normC`, no scaling, codes of size
at most 150 — the only edit of an existing library file (`KXPellLDecide.lean`, an untrusted
function; its theorems are unchanged and were rebuilt). `uDecideLauM b z e` =
`lauData`, then `runSqrtPM` on the candidates, else `uDecideKP`; **`uDecideLauM_spec`**.
`runSqrtPM heavy aU cs e`: with ≥ 2 poles and another node in the radicand, `runSqrtPL` alone;
otherwise `runSqrtPD`, `runSqrtPEv`, then `runSqrtPL` (≥ 2 poles) or `runSqrtPP` at the bounds
1, 2 (one pole).

Costs (the arithmetic on codes over `ℚ(x, log x)` is slow; `normC` reduces fractions through
the generic field of constants): one pole, `log² x` in a quintic radicand, 5.6 s; two poles on
`t⁴ − t² + log² x`, 4.8 s by the combination; a **failed** search with two poles, 12 s (L
alone; with `runSqrtPD`/`runSqrtPEv` as well it was 31 to 45 s, hence the gate `heavy`; the cap
on the code size does not help below 150, where the successes are lost too: at 60 the easy
cases fail). With the other nodes only in the coefficient of the root, 0.3 to 0.5 s.
The cheapest further gain is a scaling function for the codes (`scl`, the lcm of the
denominators, as `Fast.sclFR` over `ℚ(x)`), then `pellDSearchC` at `m + 1` in `pellDFind`.

Algebraic constants (`√2` in `A`): not cheap. The unified routes take `Fc` = the line; an
expression with `√2` has two root nodes, and `sqrtPACands`/`tower_core` want exactly one. It
needs a front end over the curve of the constants (`UnifiedConst`), not a proposal.

### Checked independently

* 16 of the 20 vectors are, as functions, equal to a form that a route existing before decides
  (the expanded radicand; pure multiples of `−x`), up to the constant sign of the root:
  `agents/a74/equiv_check.py` (ratio 1 at four points), the other form decided by `uDecideSPPD`,
  `uDecideSPPL`, `uDecideSPPE`, `uDecideKP`, `uDecideS` (`equiv.txt`).
* The six vectors over `log x`: the span of the derivable rows by prolongation in sympy with the
  derivation `∂/∂x + (1/x) ∂/∂L` (`dcL.py`, `checkL.py` from a66's `dc.py`, a72's `check.py`):
  the pole is read by a single row, or a combination has `W ≠ 0`, in each case; the relation
  `θ/(L(t² − 1))` on `t³ − t + L²` has `W = 0`, and `rtb` gives no answer there.

### Left

1. Both `t = 0` and infinity branch points (`m` and `m + d` odd): no model with `A(0) ≠ 0` and
   odd/even degree as the solvers want; needs the solvers at a branch point above `t = 0`.
2. Over other nodes: the scaling of the codes; failed searches cost 12 s (two poles); relation
   cases (`uDecideRelK`) are not tried there; poles that are not rational constants are not
   proposed.
3. Algebraic constants in the radicand (above).
4. `sqrt(exp(x)*(exp(x)-1)*(exp(x)-4)+1)/((exp(x)-1)*(exp(x)-4))` (a **constant** elliptic
   curve, poles): 18.9 s in `--ref` (the same `sqrtTowerP` oracle, then `uDecideE0` answers;
   1.9 s in `--nocert`), and the default mode stops at its 16 s limit. The certificates do not
   exist on a constant curve (`δA = 0`), so `uDecideSPPF` does not help; a gate like
   `sqrtPConstCurve` (degree ≥ 5 there) for genus 1 in front of `uDecideS` would.
5. `root(…, 3)` over a logarithm with a pole: decided by the default mode, outside in `--ref`
   (`root(log(x)*(log(x)-1)+x,3)/(x*(log(x)-2))`); as on main.

## Session 15 (a77, constants on the conic, two branch points, Pell units; 2026-12-02, clone `rtb-a77` at 27faae1)

### Result

* **`1/sqrt(2*exp(2*x)-2*exp(x)+x^2)` is decided *not elementary* in the four modes** (0.25 to
  0.5 s; main: no answer / outside), and so is the relation case
  `sqrt(2*exp(2*x)-2*exp(x)+x^2)/(x*(exp(x)-1))`. On a conic `θ² = a t² + b t + c` each of `a`,
  `c` may now be a rational constant times a square of the tower (`a = 2`, `c = 2x²`, `a = −1`,
  different constants on the two sides); both answers, e.g.
  `((4x² − 4x − 2)eˣ + 2x)/((2x² − 1)√(2e²ˣ − 2eˣ + x²))` is elementary (its integral is
  `(√2/2) log(V∞/V̄∞)`, `V∞ = θ + √2 (t − ½)`). Session 13 (a71), "Left" 1.
* **Branch points above `t = 0` and at infinity** (`a = tᵐ N(t)`, `m` and `m + deg N` odd;
  session 14, "Left" 1): `sqrt(exp(x)+exp(-x)+x)`, `sqrt(exp(3*x)+x*exp(x))` are *not
  elementary* in the four modes (0.07 to 0.15 s), pole-free in any genus **with no certificate**:
  at a branch point above `t = 0` there is no logarithm at all. **With poles**, in the model of
  the input: *not elementary* when a squared residue is not constant, or by the Manin
  certificate for the points above the poles **alone** (`kxe_norel` at a branch point: no term
  above `t = 0` in the relation): `sqrt(exp(3*x)+x*exp(2*x)-2*x*exp(x))/(exp(x)-2)` (0.25 to
  0.9 s). The relation cases are decided in both directions (the remainders by the pole-free
  decider). Fallback: the reading with the half base.
* **A Pell unit in even degree `≥ 4`** (session 13, "Left" 2):
  `1/sqrt(exp(4*x)+2*exp(3*x)+3*exp(2*x)+2*exp(x)+1+x)` (`A = (t² + t + 1)² + x`, the unit
  `θ + t² + t + 1` of norm `−x`) is *not elementary* (0.7 to 1 s); both answers; the units have
  rank one over a given unit, by polynomial arithmetic (no place at infinity).
* **Certificates replaced by a test on one coefficient**: the orders at the two points above
  `t = 0` are equal when `A(0)` is not a square in the tower, and there is no Pell unit when the
  leading coefficient is not a square, in every realization and with no certificate. So the
  radicands even in `t` are decided, where the certificate at `0` cannot exist:
  `exp(x)/sqrt((exp(2*x)+1)^2+x)` is *not elementary* (0.25 to 0.5 s; no answer before), and
  `1/sqrt(x*exp(4*x)+exp(x)+x+1)` needs no certificate at all (0.17 s).
* **Algebraic constants in the radicand** (`√2` in `A`): assessed, not done; the obstruction is
  in the tower itself, see below.
* New mathematics formalised: the conic with a logarithm that exists only over an extension of
  the constants (the decision is unchanged, by a case distinction in the lifted realization);
  `LogsIn` with no logarithm at a branch point above `0` in odd degree; the additivity of the
  signed degree of Pell units and `Vⁿ = c Uᵏ`; `LogsIn` for one unit with one certificate.

### 1. A rational non-square constant on the conic

`A = a t² + b t + c`, `a = κ s²` with `κ ∈ ℚ` not a square and `s ∈ Fₘ` (found as before:
`z′ + ½ (a′/a) z = 0`, `κ = z² a` rational, `s = 1/z`; `conSideK` returns `(κ, s)`, `κ = 1` when
`κ` is a rational square, and checks `κ s² = a`, `κ ≠ 0`, `s ≠ 0`). a71's design asked `ke_lift`
with two square roots. It is not needed: the forward direction is proved in the lifted
realization `TE` **by cases on whether `κ` is a square in `TE.F m`**.

* If `ρ² = κ` with `ρ ∈ TE.F m` (then `ρ′ = 0`): `a = (ρ s)²`, the side is `SideI.inl` with the
  logarithm `V∞ = θ + ρ (s t + b/(2 κ s))`, and the odd part of `V∞′/V∞` divided by `θ` is
  `(ρ/κ) · col`, `col = logCol(A/κ, s t + b/(2 κ s), 1)` a code over the tower: the column of
  `θ̂ + s t + b/(2κs)` on `θ̂² = A/κ` (`Differential.col_scale`).
* If not: `a` is not a square in `TE.F m` (`(cc/s)² = κ` otherwise), the side is `SideI.inr`,
  the witness is `1`, its column `0 = 0 · col`.

In both cases `ke_core_logsF` (a71's `ke_core_logs` with the witnesses elements of `Fₘ(t)` and
the columns given up to constants `γⱼ`) gives `a′ + ½(A′/A) a = G + e₀ col₀ + e₁ col₁` with
constants `eⱼ`, and the completeness of `prdeC` with constant parameters gives the answer of
the parametric equation (`ke_forward_cols`). The same on the side above `t = 0`
(`V₀ = θ − ρ (β + (b/(2κβ)) t)`, `c = κ β²`). So `logsIn_conic_gen` and `PellConic` are used as
they are. Backward: a71's `ke_backward_two` with `MTower.hcolIn` (session 8: the column of
`A/κ` times `θ` is elementary over `L(√κ)`, hence over `L`), `ke_backward_twoK`.

The answer does not depend on whether `√κ` is in the constants: when it is not, the columns are
still allowed in the parametric equation, and a solution using one gives an antiderivative with
`√κ` in it, which is elementary over `L`. (`-t² + t + x²`: `κ = −1`, an arctangent.)

### 2. Algebraic constants in the radicand: assessment

Not feasible as "a front end over the curve of constants", and not by any front end on the
present tower. `MTower Fc ks Cc L` contains a `CurveData Cc L` for the base curve `Fc`, with
`irr : ∀ G, deg G < deg F → G(x, y) = 0 → G = 0` **over the constants `Cc` of the
realization**. For `Fc = y² − 2` and a realization of an expression with the node `√2`, the
value of that node is a constant of `E`, hence in `Cc` (`hconst`), and `G = Y − √2` violates
`irr`: the curve of an algebraic constant is never geometrically irreducible, so no realization
of the tower over it exists (`exists_kumBase` asks `0 < deg p` for exactly this reason:
`irreducible_X_pow_sub_C_of_squarefree`). The same holds for any curve whose function field
contains `√2` (`y² = 2x²`). `UnifiedConst` avoids the problem for *rational* expressions by
computing over the number field `NF f = ℚ[k]/(f)` and relating it to the model by a ring
homomorphism (`decideExp_spec`). For the square-root routes this means the codes of
`Curves.MT` (`BPoly ℚ`, `LC m`, `mcst`, `ratValC`, `certC`, every solver and its theorem) over
`NF f` instead of `ℚ`: a refactor of the low-level stack (`KECodes`, `MTTower`, …), not new
files. The alternative without refactor is the norm trick (`f + f̄` lies in
`ℚ(x, t)(√N, √(Tr A + 2√N))`, `N = A Ā`), which needs deciders for a nested radical: none
exists with poles. Left as it is (session 14, "Left" 3).

### 3. Branch points above `t = 0` and at infinity

`a = tᵐ N(t)`, `m` odd, `deg N` even: `θ = t^((m−1)/2) φ`, `φ² = A := t N(t)`, squarefree of odd
degree with `A(0) = 0`. One place `P₀` above `t = 0` and one at infinity; `div t = 2P₀ − 2∞`.

**Without pole.** `ke_liouville_logs` (a71) has no hypothesis on `A(0)`, nor on the parity. For
`z` without zero or pole at a finite place with `t ≠ 0`, of order `r` at `P₀ = (0, 0)`:
`ord_{P₀} t = 2` (`ordAt_xE`), so `z² t⁻ʳ` has no finite zero or pole, `= p + qθ` with
`p² − A q² = κ` (`pell_of_div_eq` with no point), and `q = 0` because `deg A` is odd; so
`z² = γ tʳ` and `z′/z ∈ Fₘ`: **`logsIn_branch`**, `LogsIn` with the empty family, with no
certificate and in every genus (the class `P₀ − ∞` is of order 2, and nothing else is supported
there). Hence `keDecideBr`: `A(0) = 0` and `deg A` odd (checked), then
`rdeOKFr (y′ + ½(A′/A) y = B/(tᵏ Aˡ))`; **`keDecideBr_correct`** (both answers). The front end is
a72's `frontSqrtPAnyWith` (no parity gate). The reading: `lauDataO`, the `lauData` of session 14
with `m := μ − 1` for an odd least exponent `μ` (`lau_real` is stated for every even `m` below
the exponents, so **`lau_coreO`** is the same proof); `uDecideBr = uDecideKB` (the radicand
`t N(t)` as written) or `uDecideLauB`.

**With poles** (`KXBranch.lean`). The solvers with poles (`kxe_norel`, `hnorel_multi`, `kxOK`,
`kxZ`) are written for two points `P±` above `t = 0` (`β₀ ≠ 0`, the divisor `δ₀ = P₊ − P₋`, the
relations `N Δ + μ δ₀ ~ 0`). Their core is not: `KXMulti.kxm_core` (the residues of a Liouville
form at the poles, with the bad set `t = 0`) asks nothing of `A(0)`. It gives logarithms `w_j`
whose orders at the places with `t ≠ 0` are `∑ λ_k Δ_k`. At a branch point,
`g_j = w_j² t^{−ord_{P₀} w_j}` has that divisor (doubled) **everywhere**, so the product `z` of
`kxe_norel` has the divisor `N Δ_{k₀}` exactly: **`kxe_norel_br`**, the proof of `kxe_norel`
with `kxe_norm` replaced by this normalization and the hypothesis "no function has the divisor
`N Δ_{k₀}`, `N > 0`". **`hnorel_br`**: that hypothesis from `CertD A g cs c_{q₀}`, the
certificate for the abscissae of the poles **without `0`** (`no_div_multi`, odd degree).
At the level of the tower: `kxOKq` is `kxOK` without `A(0) ≠ 0`, and `kx_cinjQ`, `kxK_neQ`,
`kx_RneQ`, `kx_forward_constQ`, `kxm_poleQ`, `kxm_absQ` are the lemmas of `KXData.lean` with
`kxOKq` (their proofs use the facts at the poles only; the text is theirs, since their
hypothesis `kxOK` cannot hold when `A(0) = 0`). `kx_forward_pellB` is `kx_forward_pellD`
without `kx_zero_twist` (no `√A(0)`, no `kxZ`). `kxDecideBrD`: *not elementary* when
`kxOKq` holds and a squared residue is not constant (`kx_forward_constQ`), or when
`kxPellBOK` passes (`A(0) = 0`, `kxOKq`, constant squared residues, representatives, odd
degree, and for a pole of non-zero multiplicity the certificate `pellDFind`/`pellDChk` at the
poles); **`kxDecideBrD_correct`**. The front end is `frontSqrtPEWith` (odd degree; it never
tested `A(0)`), the poles by `sqrtPACands` as for `uDecideSPPD`: `uDecideBrP`, after
`lauDataO` `uDecideLauBP`, both `uDecideBrPA` (**`uDecideBrPA_spec`**).

**Relation cases.** `relDB`: the deciders of a remainder, the pole-free ones first
(`uDecideKP`, `uDecideKEK`, `uDecideKB`), then `relDE`; `uDecideRelG D` is `uDecideRelK` for
any decider of the remainder (`uDecideRelG_ok`); `uDecideRelB` = `uDecideRelG relDB`, then
`uDecideRelE` with `relDB` (twice). The tool runs it first when `brGate` holds:
`D(log((θ − xt)/(θ + xt))) + 1/θ` on `θ² = t³ + (x² − 5)t² + 4t` (poles at `t = 1, 4`) is *not
elementary* (2.4 s; no answer before), the logarithmic derivative alone elementary (0.6 s).

**The half base** (fallback of the route `powB`). The input read with the base `b/2`:
`S = exp(b/2)`, `a = S^(2m) N(S²)`, an even least exponent, and after `lauData` the radicand
`N(S²)` has even degree and a non-zero constant term; `uDecideSPAK` / `uDecideLauFK` decide.
The field of the reading is a quadratic extension of the field of the input, as for every
reading `exp(k b) = exp(b)ᵏ` of the tool. A pole `t = c` becomes `S = ±√c`, rational when `c`
is a rational square. It answered the eleven vectors with poles at `t = 1, 4` before
`uDecideBrPA` existed (same answers); now it is reached only when `uDecideBrPA` gives no
answer. On the model in `S` the pole-free case is *not* decided by main (`N(S²)` is even in
`S`: `ψ² = S⁴ + x` has the Pell unit `ψ + S²`).

### 4. A Pell unit in even degree

`A` of even degree `≥ 4`, `A(0) ≠ 0`, a unit `U = p₀ + q₀θ` (`p₀² − A q₀² = κ₀ ∈ Fₘ^×`,
`q₀ ≠ 0`). With the first certificate `CertD A g [0] 0`, `z ∈ Γ` has equal orders `s` at `P±`
(the first half of `logsIn_of_certs`), so `z t⁻ˢ` is a unit `V`.

**`PellRank.unit_rank_one`** (`PellRank1.lean`, Mathlib only): `Vⁿ = c Uᵏ`, `n = deg p₀ > 0`,
`c ∈ C^×`. On pairs `(p, q)` with the product of `C[X][√A]`: for a unit with `q ≠ 0`,
`2 deg p = deg A + 2 deg q` and `lc p² = lc A · lc q²` (`unit_deg`); fix `s₀ = lc p₀/lc q₀`;
the *signed degree* is `± deg p` according to `lc p = ± s₀ lc q` (`SD`; it is minus the order at
one of the places at infinity, but no place at infinity is used). Additivity (`sd_mul`): same
signs, the leading terms of `p₁p₂ + A q₁q₂` and of `p₁q₂ + p₂q₁` add (`same_sign`); opposite
signs, with `z = u v`: `z v̄ = κᵥ u` and `z̄ u = κᵤ v̄` are products of units of the same sign
whichever the sign of `z`, which gives `deg z = |deg u − deg v|` with the sign of the greater,
or `z` constant and equal degrees (`opp_sign`). A unit of signed degree `0` is a constant
(`sd_zero`). Then `V^{deg p₀} · Ū^{d}` (or `U^{−d}`), `d` the signed degree of `V`, has signed
degree `0`.

**`logsIn_unit`**: `z′/z = ℓ + (k/n) U′/U`, `ℓ ∈ Fₘ`. Decision `keDecideEvU` (unit given,
`unitOK`: the norm has degree `0` and is not zero, `q₀ ≠ 0`; the certificate `kePellChkG`): the
parametric equation with the column `logCol A p₀ q₀ 1` (a71's `ke_forward_two`,
`ke_backward_two`, second witness `1`); **`keDecideEvU_correct`**. The unit is proposed by
`pellUnitFind` (untrusted): the polynomial part `R` of `√A` (`sqrtPart`, the square root of
`lc A` by `conSide`), then at most 3 steps of the continued fraction (`pellCF`: a unit when a
complete quotient has a constant denominator); `A = P² + κ` is found at the first step,
`A = P² + κ L` with `L ∣ 2P` at the second. The bound is 3 because the coefficients of the
complete quotients grow fast over `ℚ(x)`: with `2 deg A + 8` steps a failing input
(`(t² + x)² + x t`) did not end within 60 s (18 minutes in the interpreter); with 3 it fails in
0.7 s.

**`keDecideEvG`, the general decision in even degree `≥ 4`** (`KEEvenG.lean`; it replaces
`keDecideEv0` and `keDecideEvUF` in the tool and answers wherever they do). The two steps are
separated and each has two proofs.

* `EqOrd`: every `z ∈ Γ` has equal orders at `P±`. `eqOrd_of_cert` (the certificate, as above),
  or **`eqOrd_of_nonsquare`**: when `A(0)` is not a square in `C = Fₘ`, the square of
  `z t^{−min}` has the finite divisor `2n P±`, and Pell data with `n > 0` give
  `√A(0) = −p(0)/q(0) ∈ C` (`pell_of_div_eq`; a71's argument for the side `Side0` of the conic,
  in any degree). The certificate is a statement over the algebraic closure and is stronger
  than needed: on `A = (t² + 1)² + x` the quotient `u = t²` is a conic and
  `θ − β − (b/(2β)) t²`, `β = √(1 + x)`, has the divisor `4(P₊ − P₋) + …`, so the certificate
  cannot exist, although no such function is defined over `Fₘ`. "Not a square in every
  realization" is `conSide … = some none` (`conSide_spec`).
* `unit_of_supp`: with `EqOrd`, `z t⁻ˢ = p + qθ`, `p² − A q² = κ ∈ C^×` (the norm pulled back
  from the algebraic closure).
* The units: `nounit_of_certR` (the certificate of the reversed polynomial), or
  **`nounit_of_lc`** (`lc A` not a square in `C`: `lc p² = lc A · lc q²`, `PellRank.unit_deg`),
  then `logsIn_none_core`; or a given unit, `logsIn_unit_core`.

`keDecideEvG`: `A(0) ≠ 0` and `eqOrdChk` (`conSide (A(0)) = some none`, else the certificate);
then `pellUnitFind`: a unit (checked by `unitOK`) and the parametric equation with its column,
or none and `noUnitChk` (`conSide (lc A) = some none`, else the certificate of the reversed
polynomial) and the Risch equation. The unit is tried first: it costs three polynomial
divisions, and when one exists the reversed certificate would be searched in vain.
**`keDecideEvG_correct`**.

### Proved (standard axioms; 9 new files, 3800 lines; nothing upstream edited)

* `Mixed/KEConicK.lean` (721): `Differential.col_scale`, `deriv_eq_zero_of_mul_self_rat`;
  `scA`, `conSideK`, `conW0K`, `conWiK`, `conP0K`, `conPiK`, `colK`, `keConicK`,
  `keDecideEvenK`; `MTower.keS_aeval_mem`, **`ke_core_logsF`**, `evP_scA`, `ke_backward_twoK`,
  **`ke_forward_cols`**, **`conSideK_spec`**, **`ke_forward_conicK`**, **`keConicK_correct`**,
  **`keDecideEvenK_correct`**.
* `Mixed/KEBranch.lean` (234): **`SuperData.logsIn_branch`**; `keDecideBr`, `ke_forward_br`,
  **`keDecideBr_correct`**.
* `Mixed/PellRank1.lean` (452, Mathlib only): `pmul`, `conj`, `nrm`, `IsU`, `unit_deg`,
  **`same_sign`**, **`opp_sign`**, `SD`, `sd_exists`, `sd_smul`, `sd_zero`, **`sd_mul`**,
  `sd_conj`, `ppow`, `sd_ppow`, `ev`, **`unit_rank_one`**.
* `Mixed/KEUnit.lean` (392): **`SuperData.logsIn_unit`**; `sqrtPart`, `pellCF`, `pellUnitFind`
  (untrusted); `unitOK`, `keDecideEvU`, `keDecideEvUF`, `unitOK_spec`,
  **`keDecideEvU_correct`**, **`keDecideEvUF_correct`**.
* `Mixed/KEEvenG.lean` (592): `SuperData.EqOrd`, **`eqOrd_of_cert`**,
  **`eqOrd_of_nonsquare`**, **`unit_of_supp`**, **`logsIn_none_core`**,
  **`logsIn_unit_core`**, **`nounit_of_lc`**, `nounit_of_certR`; `eqOrdChk`, `noUnitChk`,
  `keDecideEvG`, `keDecideEvenG` (the conic `keConicK` in degree 2, else `keDecideEvG`),
  **`keDecideEvG_correct`**, **`keDecideEvenG_correct`**.
* `Mixed/UnifiedSqrtEvenK.lean` (240): `keEvenSolveK` (`keDecideEvenG`),
  `frontSqrtKEK`, `frontSqrtKEK_sound`, `runSqrtKEK`, `uDecideKEK`, **`uDecideKEK_spec`**;
  `uDecideRelXEK`, **`uDecideRelXEK_spec`**; `uDecideSPAK` (the chain of `uDecideSPA` ending
  with `uDecideKEK`), **`uDecideSPAK_spec`**; `uDecideLauFK`, **`uDecideLauFK_spec`**.
  `uDecideKEK` answers wherever `uDecideKE` does, with the same answer.
* `Mixed/KXBranch.lean` (691): **`SuperData.kxe_norel_br`**, **`hnorel_br`**; `kxOKq`,
  `kxPellTsB`, `kxPellB1`, `kxPellBOK`, `kxDecideBrD`; `kxOKq_spec`, `kx_cinjQ`, `kxK_neQ`,
  `kx_RneQ`, `kx_forward_constQ`, `kxm_poleQ`, `kxm_absQ`; **`kx_forward_pellB`**,
  `kx_not_elementary_pellB`, `kxPellBOK_not_elementary`, **`kxDecideBrD_correct`**.
* `Mixed/UnifiedSqrtBranchP.lean` (229): `frontSqrtPellB`, `frontSqrtPellB_sound`,
  `runSqrtPB`, `uDecideBrP`, **`uDecideBrP_spec`**, `uDecideLauBP`, `uDecideBrPA`,
  **`uDecideBrPA_spec`**; `relDB`, `uDecideRelG`, `uDecideRelG_ok`, `uDecideRelB`,
  **`uDecideRelB_spec`**.
* `Mixed/UnifiedSqrtBranch.lean` (249): `keBrSolve`, `frontSqrtKB`, `frontSqrtKB_sound`,
  `runSqrtKB`, `uDecideKB`, **`uDecideKB_spec`**; `lauDataO`, **`lau_coreO`**, `uDecideLauB`,
  **`uDecideLauB_spec`**, `uDecideBr`, **`uDecideBr_spec`**; `lauMax`, `brGate` (untrusted
  gate).
* CLI (`CLI/Parse.lean`): three imports; `relPE`: `uDecideRelB` first when `brGate` holds,
  and `uDecideRelXEK` in place of `uDecideRelXE`; `powP` calls `uDecideKEK` (was
  `uDecideKE`); `powL` calls `uDecideSPAK`, `uDecideLauFK` (were `uDecideSPA`, `uDecideLauF`);
  new route `powB` after `powL`, gated by `brGate`: `uDecideBr`, `uDecideBrPA`, else the half
  base with `uDecideSPAK`, `uDecideLauFK`. `Main.lean` unchanged. `--nocert` runs the same
  code: the proposals (`conSideK`, `pellUnitFind`, `pellDFind`, `sqrtPACands`, `relProp`) enter
  through the checks `κ s² = a`, `unitOK`, `pellDChk`, `kxOKq`/`divLins`, `relCheck`;
  `conSide … = some none` is the verified solver (`halfKer_complete`).

### Checked independently (sympy; `agents/a77/check77.py`, `check77b.py`, `check77c.py`, `gen77.py`, `gen77b.py`, `gen77c.py`, `gen77d.py`)

1. Conic with constants (`check77.py conic`, on a71's ansatz solver): the columns recomputed
   from `(κ, s)` (a squarefree-part factorisation over `ℚ(x)`), and
   `G = D(B) A + B D(A)/2 + c₁G₁ + c₂G₂` over `ℚ`: no solution for `G = 1, x, A, t` on
   `2t² − 2t + x²`, `t² − t + 2x²`, `2t² − t + 3x²`, `3x²t² + t + 1`, `−t² + t + x²`,
   `2t² − 2t + x²` over `e^{x²}`, `x²s² − 2s + 2` over `e⁻ˣ`, `2t² + t + x`, `2xt² + t + 1`;
   each column solvable, column `+ 1` not, `(xθ)′ +` column solvable; and the column at
   infinity of `2t² − 2t + x²` is **not** solvable without itself (the logarithm with `√2` is
   needed).
2. Branch points (`check77.py branch`, `branch2`): `G = D(B) A + B D(A)/2` has no solution for
   `G = 1, x, A, A/t, A/t², t, A/x` on `t(t² + xt + 1)`, `t(t² + x)`, `t(t⁴ + x)`,
   `t(t² + t + x)`, `t(t² + x)` over `e^{x²}`, `t(xt² − t + 1)`, `t(t⁴ + xt² + 1)`; controls
   `θ′`, `(xθ/t)′` solvable. (The absence of a logarithm is the proved part; the ansatz checks
   the Risch equation.)
3. Poles at a branch point in the model of the input (`check77c.py`, a66's `dc.py` at the
   poles alone): the six vectors with constant squared residues (`1`, `2`, `1`, `(2, 3)`,
   `1/2`, `8`) have the point above the pole in the span of the derivable rows (full rank in
   each case); the others have a squared residue that is not constant (`3/x²`, `x/2 + 2`,
   `x/3 + 3`, `x/9 + 10/27`). The remainders of the relation cases (`check77.py branch4`):
   `1/θ`, `x/θ` on `t³ + (x² − 5)t² + 4t`, `… + 6t` have no solution.
   Poles in the half-base model (`check77b.py`, a72's `check.py` on a66's `dc.py`): the
   combination of the poles `S = ±√c` lies in the span of the derivable rows and its weighted
   sum `W` is not zero for ten of the eleven vectors with poles (`W = 1`, `1/x`, `19/4` for the
   five with constant residues, where the certificate is needed; `x + 1`, `x + 16`, … for the
   others, whose `ρ A(c)` is not constant either); the eleventh, `√(eˣ + e⁻ˣ + x)/(eˣ − 1)`,
   has no certificate and `ρ A(c) = x/2 + 1` not constant: it is decided by the residue.
4. Pell units (`check77.py unit`, `unit2`): with the column of `U` alone, no solution for
   `G = 1, x` (and `A`, `t`) on `(t² + t + 1)² + x`, `(t² + t)² + x`,
   `(t+1)²(t+2)² + x(t+1)` (`U = 2(t+2)P/x + 1 + (2(t+2)/x)θ`), `(t³ + t + 1)² + x`,
   `(t² + xt + 1)² + x`; column solvable with the constant 1, column `+ 1` not. By the
   prolongation `dc.run`: the first certificate exists and the reversed one does not, on each.
   On `(t² + 1)² + x`, `t⁴ + x`, `(t³ + 1)² + x` (even in `t`, or in `t³`) the first
   certificate does not exist either, and the tool gives no answer when `t` occurs outside
   (`exp(x)/sqrt((exp(2*x)+1)^2+x)`): the quotient conic gives a function with divisor
   `4(P₊ − P₋) + …`.
5. Without certificate (`check77.py ns`, `branch3`): with the column of `U` alone no solution
   for `G = t, x t` on `(t² + 1)² + x`, `t⁴ + x`, `(t³ + 1)² + x` (control: column
   `+ (tθ)′` solvable); with no column, no solution for `G = 1, x, A` on `x t⁴ + t + x + 1`,
   `G = t, xt` on `x t⁴ + t² + x + 1`, `G = 1` on `x t⁶ + t² + t + x + 1` (controls
   `(x t θ)′`). Degree 1: `√(x eˣ)`, `1/√(x eˣ)` (error functions), `√(eˣ)/x` (an exponential
   integral): no solution, as known.
6. The 24 E vectors are printed from the antiderivative and compared numerically (30 digits,
   three points) with its sympy derivative.

### Measured (four modes: default, `--total`, `--ref`, `--nocert`)

| input | times | route |
|---|---|---|
| `1/√(2e²ˣ − 2eˣ + x²)` | 0.49, 0.49, 0.25, 0.24 s | `uDecideKEK` (conic, `κ = 2` at infinity) |
| `√(2e²ˣ − 2eˣ + x²)/(x(eˣ − 1))` | 0.25 s | `uDecideRelXEK` |
| `1/√(2e²ˣ − eˣ + 3x²)` | 0.48, 0.49, 0.26, 0.24 s | `uDecideKEK` (`κ = 2`, `κ = 3`) |
| `D(3√2/2 log(V∞/V̄∞) − log(V₀/V̄₀) + θ/t)` on `2t² − 2t + x²` | 3.8, 3.7, 3.0, 2.9 s | `uDecideKEK`, elementary |
| `√(eˣ + e⁻ˣ + x)`, `√(e³ˣ + x eˣ)` | 0.14, 0.14, 0.08, 0.07 s | `uDecideBr` |
| `√(e³ˣ + x e²ˣ − 2x eˣ)/(eˣ − 2)` | 0.58, 0.70, 0.19, 0.20 s | `uDecideBrPA` (certificate at the pole) |
| `√(e³ˣ + x eˣ)/(eˣ − 2)` | 0.46, 0.59, 0.12, 0.13 s | `uDecideBrPA` (residue not constant) |
| `D(log((θ − xt)/(θ + xt))) + 1/θ` on `t³ + (x² − 5)t² + 4t` | 2.4, 2.7, 2.5, 2.4 s | `uDecideRelB` |
| `1/√((e²ˣ + eˣ + 1)² + x)` | 0.96, 0.95, 0.68, 0.69 s | `uDecideKEK` (unit `θ + t² + t + 1`) |
| `1/√((eˣ+1)²(eˣ+2)² + x(eˣ+1))` | 1.2, 1.2, 1.0, 1.0 s | `uDecideKEK` (unit at the second step) |
| `1/√((e³ˣ + eˣ + 1)² + x)` | 2.9, 2.9, 2.6, 2.6 s | the same, degree 6 |
| `eˣ/√((e²ˣ + 1)² + x)` | 0.49, 0.49, 0.24, 0.23 s | `uDecideKEK` (`A(0) = 1 + x` not a square, unit) |
| `1/√(x e⁴ˣ + eˣ + x + 1)` | 0.43, 0.44, 0.17, 0.16 s | `uDecideKEK` (no certificate) |
| `√(x eˣ)`, `√(eˣ)/x` | 0.12 to 0.27, 0.07 s | `uDecideBr` (degree 1) |

New vectors (93: 69 N, 24 E), four modes: all correct; slowest 3.9 s (default), 3.0 s (`--ref`).
Not vectors: `1/√((e⁴ˣ + eˣ + 1)² + x)` (degree 8) and `1/√((x e²ˣ + eˣ + 1)² + x² + 1)`, 10 s
each, both N by the unit route (the time is in the certificate and the parametric equation);
`D(x t θ)` on `x t⁴ + t + x + 1`, elementary by `uDecideKEK` after 11 s in `--ref` (0.7 s in the
default mode): the routes before `powP` take the time, as in session 13, "Left" 6.

### Benchmarks (clone `rtb-a77`, 1732 vectors of main plus 93 new; two modes at a time)

`bench.py 20`: ok 1825, wrong 0, timeout 0 (1479.0 s, slowest 13.76 s, `root(2x^6+1, 6)`, a
vector of main; the machine was shared with the benchmarks of two other agents, load 9 to 13).
`--total`: ok 1825, wrong 0, timeout 0, outside 0 (1608.1 s, slowest 13.16 s, the same).
`--ref`: ok 1825, wrong 0, timeout 0, outside 0 (614.4 s, slowest 10.78 s, the same).
`60 --nocert`: ok 1825, wrong 0, timeout 0, outside 0 (569.9 s, slowest 10.66 s, the same).
The slowest new vector takes 3.9 s. (An earlier run of `--total` under a load of 13 gave one
"no answer" at the 16 s limit of the mode on `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/… + ∛(…)`, a vector of
main that takes 10 s there; it passed in the final run, 11.0 s.)

### Left

1. **Poles at a branch point**: done for simple poles at constants of `ℚ` with a certificate
   reading one pole. Not done: a relation among several poles (the certificate of a
   combination, `kxPellLOK`, has the same adaptation: `no_div_multi_lin` without the point
   `0`); double poles (`…/(eˣ − 2)²`: no answer); the exponential above other nodes (`powM`);
   `D(log U + xθ)` with poles is answered *elementary* only after 17 s (the normal forms of
   `relRun`, not the remainder).
2. **A relation `μ(P₊ − P₋) ~ λ(∞₊ − ∞₋)` with `μ ≠ 0` defined over the tower** (`A(0)` a
   square and the certificate at `0` fails; a71's "Left" 2, second half): e.g. an even radicand
   `B(t²)` whose quotient conic has `B(0)` a square. `Γ` has then rank 2 over `t`; it needs
   `LogsIn` with the two witnesses. No answer (`exp(x)/sqrt(exp(4*x)+(2+x)*exp(2*x)+1)`).
3. **Units beyond three steps of the continued fraction**: a search by linear algebra with
   bounded degree, or the continued fraction with modular coefficients, proposal only (the
   check `unitOK` and the theorem take any unit).
4. **The relation case when the points above a pole need `√κ`**
   (`sqrt(exp(2*x)-exp(x)+2*x^2)/(x*(exp(x)-1))`: `A(1) = 2x²`): `relPropE` proposes nothing.
5. **Algebraic constants in the radicand**: the codes of `Curves.MT` over a number field
   (section 2).
6. Speed in degree 8: the unit route takes 10 s, and
   `1/√(e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1)` does not end (`uDecideKE` of main neither: more
   than 9 minutes in the interpreter). The certificates are not the cause:
   `1/√(x e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + x + 1)`, where `keDecideEvG` uses none, does not end
   within 150 s either; the time is in the Risch equation (or the squarefree test) at degree 8
   with these coefficients.
7. `keConicK` asks `z² a` rational (`ratValC`); a constant of the tower that is not rational
   cannot occur at level 0 over the line.

## Session 15 (a76, speed; 2026-12-02, clone `rtb-a76`, developed at 27faae1, benchmarked at b3721c2, rebased on a91dab4 in `rtb-a76b`)

### Result

The standing goal: every input completes in a reasonable time, with an answer or without one.
No new mathematics; the answers are those of functions with their theorems, reached sooner.

| input | main | now |
|---|---|---|
| `√(T(T−1)(T−4)+1)/((T−1)(T−4))`, `T = eˣ` (constant elliptic curve, poles) | `--ref` 18.9 s, default: no answer (16 s limit) | `--ref` 2.0 s, default N at 2.5 s |
| the same, expanded `√(e³ˣ−5e²ˣ+4eˣ+1)/…` | `--ref` 24.9 s (`depDecide`), default: no answer | 2.0 s (`uDecideE0`), default N at 2.5 s |
| `(x²θ + θ/t)′`, `θ² = t⁴ − t + x²`, one fraction | `--ref` 143 s | 0.4 s (`uDecideSQ`) |
| `(xθ)′`, `θ² = x t² + t + x + 1`, one fraction | `--ref` 12.7 s (`rtDecide`) | 0.1 s (`uDecideSQ`) |
| a failed search with two poles over `ℚ(x, log x)` (`√(e³ˣ−eˣ+log²x)/(log x (e²ˣ−1))`) | 12.0 s | 5.6 s |
| `∛(log²x − log x + x)/(x (log x − 2))` | `--ref`: outside (1.7 s) | N, 0.2 s (`uDecideRPL`) |
| `(2x eˣ − x − 2eˣ + 2)/((eˣ − 1) √(x² + 4e²ˣ − 2eˣ))` (a root in a denominator, a pole) | `--ref`: outside; default N (uncertified line) | N, 0.1 s, four modes |
| `rtb --total` on an input outside the total integrators whose reference decision is slow | 30 s and more (no limit) | stops at 16 s |
| default and `--total` on an input that only the reference decision answers, *not elementary* | 8.1 s (the wait for the full answer) | the time of `--ref` plus 0.3 s |

### Where the time went (found with `sample PID`)

1. **`TW.reduceT` / `TW.polesOf`** (the candidates `sqrtPACands` of every decider with poles):
   Euclid's algorithm in `ℚ(x)[T]` on the numerator and the denominator of the coefficient of
   the root, with rational functions normalised at each step. 45 s on the single fraction
   `(x²θ + θ/t)′` (degree 5 over degree 5), and `uDecideSPPL`, `uDecideSPPD`, `uDecideSPPE`
   each ran it: the 143 s of session 13 "Left" 6 were three reductions, not the routes before
   `uDecideKE`. On five vectors of main (a69's relation cases) the same reduction takes 13 to
   41 s; they were answered by `relPE` before any decider with poles.
2. **`sqrtTowerP`** of the tool's search (item 1): the torsion oracle over the tower, 17 s, on a
   curve with constant coefficients where `uDecideE0` decides on the curve over `ℚ`.
3. **`rexDecideN`** on the parsed expression with the exponentials `exp(kx)` as independent
   atoms: 10 s with three of them, more than 300 s with five
   (`…/((2x(eˣ−2)) √((e⁴ˣ+1)² − x(eˣ−1)²))`).
4. **The front ends refuse a coefficient that is not in lowest terms.** `SE.split` writes
   `G/((T−1)√a)` as `G(T−1)√a/((T−1)² a)`; `runSqrtPD`, `runSqrtPEv`, `runSqrtPL` hand this to
   the front ends, `kxOK` fails, and the reference function was outside its class on every
   input with a square root in a denominator and a pole, while the tool's own route (which
   reduces the coefficient, without a theorem about the reduction) answered.
5. **`GPoly.squarefreeCheck`** inside the front ends (verified code, a gcd on the codes): from
   0.1 s to more than a minute on radicands of degree 7 with three coefficients in `x`.
6. `Main.lean`: after the time limit, `rtb --total` ran `refText` once more, without a limit,
   when the total integrators answered "outside the class".

### What was built (standard axioms; 2 new files, 3 existing files changed)

* `Mixed/UnifiedSqrtQuick.lean` (new).
  - `TW.reduceFast T isExp A e` (untrusted): the coefficient in lowest terms and its poles
    without a gcd of numerator and denominator: constant roots of the denominator among
    `ptCands` by evaluation, a remaining factor (its squarefree part) of degree ≤ 2 solved, the
    common powers of `T`, of the radicand and of the linear factors divided out exactly, the
    numerator and the radicand tested coprime at a rational `x₀`; the old functions only when
    an unsplit factor or the radicand is not found coprime to the numerator. `sqrtRedQ e`: the
    node, the reduced coefficient, the poles (`none` when the radicand is not a polynomial in
    `T`). On the 454 vectors with a square root over `exp`/`log` the poles are those of
    `sqrtPACands` wherever the old function ends within 20 s (5 do not), except 7 Laurent
    radicands, where the old candidates were refused by the front ends anyway (`dcheck.out`).
  - **`runSqrtG F aU e₁ cs e`**, **`runSqrtG_spec`**: `e = e₁′√a` by `SE.split`, the given
    `e₁` checked equal to `e₁′` in the tower of `spE a e₁ cs` (`compsAgree`, a zero test on the
    codes; `compsAgree_spec`), then the front end `F a e₁ cs`. For every `F` with the two
    theorems of `frontSqrtPellD` (`FrontOK`: soundness and `√a ∉` tower): `frontSqrtPellD`,
    `frontSqrtPellE`, `frontSqrtPellL`, `frontSqrtPPell N`, `frontSqrtKP`, `frontSqrtKE`.
  - `uSPPLq`, `uSPPDq`, `uSPPPq`, `uSPPEq`, `uSPPFq`, `uKq` on a candidate
    `c : Option (UE × EE × List EE)`, each correct for every `c` (`…_spec`, the shape of
    `uDecideS_spec`); **`uDecideSQ`** = `uSPPFq`, then `uKq` (`uKPq`, `uKEq` on the reduced
    coefficient when there is one, else `uDecideKP`, `uDecideKE`; only the decider of the
    parity of the degree when `sqrtOdd` reads it, since each runs the squarefree test of the
    radicand before it looks at the degree), **`uDecideSQ_spec`**; **`uDecideSPAQ`**
    (`uDecideSPA` on the same data), **`uDecideLauFQ`**, with their theorems.
  - gates (nothing proved, no decision uses them): `sqrtPConstCurveD d` (`sqrtPConstCurve`
    with the degree as an argument, after the syntactic test `sqrtConstRad`: the front end
    behind the gate runs its squarefree test, seconds on some radicands), `sqrtHeavy` (the
    remainder sequence of the radicand and its derivative in `T` exceeds the sizes 2500:
    `uDecideSQ` and `uDecideSPAQ` give no answer, and the tool runs no front end),
    `sqrtLight` (the remainder sequence of the radicand and
    its derivative has small coefficients: the squarefree test of the front ends is fast).
* `Mixed/UnifiedRootPoleP.lean` (new): `frontRootAutoPG`, `frontRootAutoXG` (the components
  `es` checked against `SE.splitN` by `compsAgree`, then `frontRootSumP` / `frontRootSumX`),
  **`frontRootAutoPG_sound`**, **`frontRootAutoXG_sound`**; `runRootTowerG`,
  **`runRootTowerG_spec`**; `rootPCandsL` (one root of index 3, 4, 6 over one logarithm, the
  components reduced by `reduceT`, their poles); `uDecideRPL`, **`uDecideRPL_spec`**. The
  analogue over a logarithm of `uDecideRPF` (item 4: the certificate `rootTowerX` took the
  components as they are). The candidates exist only when a coefficient of the radicand
  depends on `x`, and with the first three residue data of the tool's list: on a radicand
  with constant coefficients (`1/(x(1 + ∛log x))`, decided by `uDecideL0` in 0.1 s) the
  front ends fail after 12 to 23 s (first benchmark of this session: one timeout).
* `Mixed/KXPellLDecide.lean` (changed, untrusted code only): `sclLC m v`, the scaling of a
  vector of codes of level `m + 1` (lcm of the denominators over the gcd of the numerators, as
  polynomials in the generator over the field of level `m`), passed to `pellLSearchC` at the
  levels above 0 in `pellLFind`. `kxDecidePellL_correct` rebuilt, unchanged.
* `CLI/Parse.lean` (`refTextE`):
  1. `powQ`, first after `relPE` and `nestQ`: one square root, no trigonometric function, the
     exponentials of the multiples of one polynomial, one exponential node in the reading,
     `sqrtLight`: the value of `uDecideSQ` on the reading.
  2. `direct`: `uSPPFq (sqrtRedQ ue)` for `uDecideSPPF`; `uDecideRPL` before `uDecideS`; no
     certificate search in `uDecideS` on a constant curve of degree 3 or 4 with a pole
     (`sqrtPConstCurveD 3`, not `5`); `rexDecideN` not run early on one radical over several
     multiples of one exponential argument (`depExpRad`; `rexDecideD`, the same proposals
     after `normDep`, comes before); no certificate search and no `uSPPFq` on a heavy
     radicand (`sqrtHeavy`).
  3. `powP`: the poles and the reduced coefficient computed once (`sqrtRedQ`), `uSPPLq`,
     `uSPPDq`, `uSPPEq`, `uKPq`/`uDecideKP`, `uKEq`/`uDecideKE`; after `powQ` on the same
     expression only `uSPPPq` (the deciders with a torsion oracle) and `uDecideRPF`.
  4. `powL`: `uDecideSPAQ`, `uDecideLauFQ`. `constP`, `dep`, `pow`: the gate with the fast
     poles; `powP`, `dep`, `pow` give no answer on a heavy radicand (`heavyRad`). `constE` (new, before `powP`): `uDecideE0` on the reading in powers of one
     exponential for a constant curve of degree 3 or 4 with a pole.
* `Main.lean`: the reference decision is not run again without a limit when it was consulted
  under the limit (`refTried`); an answer *not elementary* of the decision routes that run
  beside the full answer is taken as soon as it is ready (`isNotElem` in `withTwo`,
  `withThree`: there is no antiderivative to wait for), not after the 8 s given to the full
  answer.

`--nocert` uses the same code: `sqrtRedQ` is library code whose output enters through
`compsAgree` and the checks of the front ends on the poles.

### The four slowest vectors (coordinator's request, default mode near its 16 s limit under load)

Profiles in `--ref`; none is a matter of route order, and no gate was found.

| vector | time | where |
|---|---|---|
| `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1))` | 9 to 11 s | `uDecideRPF` → `kyDecideR3F` → `kyRelBranchF` → `kySolveRCF`: the relation branch itself, from the first second to the last |
| `∛(x²+1) eˣ` | 9 to 11 s | `runRadTower` → `frontIntegrate` → `curveRdeG` → `rdeColsG`, `scaledWs`, then `CPoly.nullBasis` of `Kron.genResCert`: the Risch equation on the curve |
| `∛(x³+x+1)` | 8 s | `uDecideS`, the first pass of `kumCertsT` (pass 0 answers after 7.7 s; passes 1 to 5 would take 0.5 s each and give nothing): a third in the search (`kumData`), two thirds in the certificate it runs (`supPtsFrontC` → `superLogDecide`) |
| `root(2x⁶+1, 6)` | 11 s | the same search; `KumCert.run`, `quotCheckT`, `supMobFrontA`, `nfZeta` |

What does help them in the default mode: nothing here (they are answered by the full
computation or by the reference decision, whichever ends first, both running the same
decider). Under load the default mode runs three computations side by side; these four are the
ones whose single decider takes most of the limit.

### Heavy radicands (a77's inputs)

`GPoly.squarefreeCheck` of the front ends (a gcd on the codes, verified code) is where
`1/√(e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1)` and `1/√(x e⁸ˣ + … + x² + 1 + x)` spend their
time; every front end starts with it, and the pole-free deciders of both parities, on the
reduced and on the unreduced coefficient, each ran it. The remainder sequence of the radicand
and its derivative in `ℚ(x)[T]` (untrusted, `TW.prsLight`, abandoned beyond a cap) has the
coefficient sizes `5, 8, 29, 63, 279, 2136, 5437` there, `5, 11, 12, 12, 53, 729, 2279` for
`e⁷ˣ − x e⁵ˣ + (x−1)eˣ + x²` (no answer in 30 s), `4, 11, 28, 187, 1204` for the vector
`e⁷ˣ − x e³ˣ + (x−1)eˣ + x²` (4 s), `5, 7, 59` for `e⁸ˣ − eˣ + x²` (2 s). `sqrtHeavy` (sum
beyond 2500) keeps every square-root route of `refTextE` off such an input:

| input | main | now |
|---|---|---|
| `1/√(e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1)` | no end (minutes) | outside, 23 s (`--ref`, `--nocert`) |
| `1/√(x e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1 + x)` | more than 150 s | outside, 17 s |
| `√(e⁷ˣ − x e⁵ˣ + (x−1)eˣ + x²)/(x(eˣ−1))` | no answer in 30 s | outside, 5 s |
| `1/√((e⁴ˣ + eˣ + 1)² + x)` | outside after 46 s | outside after 1.7 s |

The 17 to 23 s that remain are the gate itself, evaluated by several routes (the remainder
sequence up to the cap takes 1 to 2 s on these radicands) and the proposals before them.
The last input is light (`5, 6, 28, 16, 28, 28, 133`) but its test takes 10 s in the front
end, and four deciders ran it; `uKq` now runs one. It has a Pell unit, so nothing in this tree
answers it (a77's unit route does). Not done: `D(log U + xθ)` with poles at a branch point
(17 s in the normal forms of `relRun`): a77's code is not in this tree and no input was given.

### Item 3: the scaling of the codes

`sclLC` in `pellLSearchC` at level `m + 1`: the failed search with two poles over
`ℚ(x, log x)` goes from 12.0 s to 5.6 s; the successes are unchanged (0.4 to 0.7 s; the two
vectors at 5 and 6 s are decided by `runSqrtPD`, whose search `pellDFind` runs the
prolongation `pellDSearch`). Tried and withdrawn: `pellDSearchC` with `sclLC` at level `m + 1`
in `pellDFind` before `pellDSearch`: the search by the connection does not end within its
bound there and the prolongation runs after it (7.2 s became 15 s). Where the remaining 5.6 s
of the failed search go was not examined further (the profile is flat over `connD`, `loopL`,
`rankD`, `sclLC` and `normC`).

### The sweep

400 inputs made from the vectors of `tests/integrals.txt` (`gen.py 76 400`: coefficients,
exponents, multiples of the arguments, the index of a root, `exp ↔ log`, nesting, signs), four
modes, 30 s. The table (`sweep_table.out`) has a row for every input that takes over 10 s in a
mode or is answered in one mode and not in another, on main or on the final binary.

On the binary after the first fixes, of the 400: 253 answered alike by the four modes within
10 s (203 N, 50 E), 105 answered by no mode within 10 s (parse rejections, outside), 42
others. The 149 inputs that were not "four equal answers within 10 s" were run again on main
(27faae1) and on the final binary: 49 rows, all 49 a problem on main, 34 on the final binary.

* 11 inputs that main does not answer in at least one mode are answered *not elementary* in
  the four modes, in 0.1 to 7 s: square roots over an exponential with a pole and the root
  in a denominator (the reduced coefficient, `runSqrtG`), e.g.
  `(2x eˣ − x − 2eˣ + 2)/((eˣ − 1)√(x² + 4e²ˣ − 2eˣ))`,
  `((7x−1)e²ˣ − 5x + 2)/((e²ˣ−1)√(e⁷ˣ − e⁵ˣ + x⁵))`,
  `…/((2x(eˣ−2))√((e⁴ˣ+1)² − x(eˣ−1)²))` (no end on main: `rexDecideN`), and
  `root(e⁵ˣ − e³ˣ + x², 4)/(x(eˣ+1))` (26 s on main: `rexDecideN` before `uDecideRPF`).
* 4 are faster without a change of answer (outside in 0.1 to 6 s, from 15 to 30 s).
* `--total` ends at its 16 s where it ran to the 30 s limit of the sweep.
* Remaining, 34 rows: about fifteen where `--ref`/`--nocert` do not end in 30 s (the causes are under
  "Left": Euclid in the searches, the torsion oracles of `depDecide` and `rootXrun`, the
  Risch solver over two transcendentals, `covDecide` on `∛(x²(x²−1))`, sums of square roots,
  a75's trigonometric classes); about ten answered by the default mode alone (its routes without a
  unified counterpart: `atan` towers, uncertified pole lines); the rest are outside in every
  mode with the default mode at its limit.

### Benchmarks (clone `rtb-a76` at b3721c2 with the patch, 1762 vectors of main plus 21 new; two modes at a time)

Final binary, alone on the machine but for the other agents (load 3 to 6):

`bench.py 20`: ok 1783, wrong 0, timeout 0 (1024.6 s; the 1762 vectors of main 1010.2 s;
slowest 11.03 s, `root(2x^6+1, 6)`). `--total`: ok 1783, wrong 0, timeout 0, outside 0
(1153.8 s; 1125.7 s; slowest 11.46 s). `--ref`: ok 1783, wrong 0, timeout 0, outside 0
(542.0 s; 533.7 s; slowest 11.68 s). `60 --nocert`: ok 1783, wrong 0, timeout 0, outside 0
(502.4 s; 494.0 s; slowest 11.12 s).

Control, the binary before the last gates against main b3721c2 built in the same clone, the
eight runs four at a time under load 8 to 12 (`control/`), on the 1762 vectors of main:
default 1232.6 s against 1491.9 s, `--total` 1347.6 s against 1674.4 s, `--ref` 565.9 s
against 607.6 s, `--nocert` 527.6 s against 567.8 s. The gain of the default modes is the
*not elementary* taken at once (about 35 vectors went from 8.1 s to 0.4 s). The four slowest
vectors are unchanged (9 to 11 s).

### Rebase on a91dab4 (a77 and a78 merged; clone `rtb-a76b`)

The patch (`rebase/parse_patch.py`) meets a77's edits in three places of `refTextE`, resolved
as follows and built: in `powP`
`(if Uni.sqrtOdd ue == some true then none else (if ran then none else Uni.uKEq cq ue).orElse fun _ ↦ Uni.uDecideKEK ue)`
(after `uDecideSQ` the unit cases of `uDecideKEK` still run); in `powL`
`(Uni.uDecideSPAQ ue).orElse fun _ ↦ Uni.uDecideSPAK ue` and
`(Uni.uDecideLauFQ bU ue).orElse fun _ ↦ Uni.uDecideLauFK bU ue`, behind
`hv := Uni.sqrtHeavy ue || Uni.lauHeavy bU ue` (`lauHeavy`, new: `sqrtHeavy` of the expression
after `lauData`); `powB`: `if Uni.sqrtHeavy ue then none` at its head and
`sqrtHeavy ueH || lauHeavy bHU ueH` before its last step. Nothing of a78 is touched (the diff
removes 34 lines, all of them the calls replaced above). On a91dab4:
`1/√(e⁸ˣ + x e⁵ˣ + e³ˣ + x eˣ + x² + 1)` outside after 23 s and
`1/√(x e⁸ˣ + … + 1 + x)` after 17 s (main: no answer in 60 s);
`1/√((e⁴ˣ + eˣ + 1)² + x)` N in 9.4 s (main 10.1 s), `√(eˣ + e⁻ˣ + x)` N in 0.1 s,
`1/√(2e²ˣ − 2eˣ + x²)` N in 0.2 s, as on main.

Benchmarks in `rtb-a76b` (1882 vectors of main plus 21 new; two modes at a time; main's totals
on a91dab4 in brackets): `bench.py 20`: ok 1903, wrong 0, timeout 0, 1088.3 s, of which the
1882 of main 1074.1 s [1403 s]; `--total`: ok 1903, wrong 0, timeout 0, outside 0, 1213.0 s,
1185.0 s [1492 s]; `--ref`: ok 1903, wrong 0, timeout 0, outside 0, 563.9 s, 555.7 s [625 s];
`60 --nocert`: ok 1903, wrong 0, timeout 0, outside 0, 525.8 s, 516.8 s [577 s]. Slowest
`root(2x^6+1, 6)`, 10.4 to 11.2 s.

### Left

1. **`TW.tpGcd` in the searches**: `towerSearch` (the library's search of `uDecideS`, used by
   `--nocert`) and the tool's `reduceT`/`polesOf` in `uSearch` still reduce by Euclid's
   algorithm in `ℚ(x)[T]`: `(…)/((x²+1) √((e³ˣ+x)² + x² + 1))` does not end in 30 s in
   `depDecide` (as on main). `TW.reduceFast` could replace both.
2. **`GPoly.squarefreeCheck`** in the front ends: `√(e⁷ˣ − x e⁵ˣ + (x−1)eˣ + x²)/(x(eˣ−1))`
   has no answer (the gate `sqrtHeavy` only makes it fail in 5 s). A squarefree certificate
   (Bézout coefficients proposed, one identity checked) would remove the gcd from the
   verified code and decide these inputs. The gate is evaluated once per route; a single
   evaluation handed to the routes would bring the 17 to 23 s of the heaviest inputs down.
3. **Constant curves of degree 4 with poles** (`√(e⁴ˣ+eˣ+2)/(e²ˣ−4)`): `uDecideE0` gives no
   answer and `depDecide` runs the torsion oracle of the curve over `ℚ` (no answer in 40 s, as
   on main). `uDecideCH` from degree 3 does not answer it either (tried).
4. **Pole-free square roots over two transcendentals** (`1/√(eˣ + 2 log x + x)`), **cube roots
   over an exponential without pole** (`1/∛(x e²ˣ + eˣ + 1)`): the Risch solver at the higher
   level and the torsion oracle `torsWith` of `rootXrun` (no answer in 30 s in `--ref`, as on
   main).
5. `uDecideLauM` (`sqrtPMCands`, `runSqrtPM`) still hands the unreduced coefficient to the
   front ends; `runSqrtG` applies there as it is.
6. The default mode still takes an answer *elementary* of the reference decision only after
   8 s when its own computation is not finished (it waits for an antiderivative): `--total`
   answers `(x²θ + θ/t)′` at 8.1 s, `--ref` in 0.4 s.
7. Algebraic inputs found by the sweep, not touched: `(4x²+1)∛(x²(x²−1))/(x(x²+1))` (default
   N in 2 s, `--ref` no answer in 30 s: `covDecide`), `1/(√((x+1)³+1) + √(x³−2))` (no mode).

## Session 16 (a79, continued by a79o: a function with different orders above `t = 0`, poles at a branch point, multiple poles; 2026-12-02, clone `rtb-a79` at a91dab4)

### Result

* **A relation `μ(P₊ − P₋) ~ λ(∞₊ − ∞₋)` defined over the tower** (session 15, "Left" 2): when
  `A(0)` is a square of the tower and the certificate at `0` fails, a function
  `W₀ = p₁ + q₁θ` with `p₁² − A q₁² = κ tʲ`, `j > 0`, `q₁(0) ≠ 0` is proposed (the Pell unit of
  the reversed polynomial `t^{deg A} A(1/t)`, read back) and checked (`w0OK`). Its orders at
  `P±` differ (`w0_ord`, from the values `p₁(0) ± q₁(0)β₀`), and for any `z` of orders `(r, s)`
  there, `z^{a−b} W₀^{−(r−s)}` has equal orders, so it is a power of `t` times a Pell unit
  (`unit_of_eq`). With a Pell unit `U` (rank one, `PellRank.unit_rank_one`) the group of the
  functions supported above `0` and at infinity has rank 3 over the constants (`t`, `W₀`, `U`)
  and `LogsIn` has the two witnesses `W₀`, `U` (`logsIn_w0_unit`), **with no certificate at
  all**; with no unit (`nounit_of_lc` or the reversed certificate) the one witness `W₀`
  (`logsIn_w0_none`). The decision is the parametric Risch equation with the two columns
  (`keDecideEvW_correct`, both answers).
  `exp(x)/sqrt(exp(4*x)+(2+x)*exp(2*x)+1)` is *not elementary* in the four modes (0.4 to 0.7 s;
  main: no answer / outside), and so are 17 more (radicands `B(t²)`, `B(t³)`, `B(t⁴)` whose
  quotient conic has `B(0)` a square, `t = exp(x²)`, Laurent forms `exp(-x)/…`); 14 E vectors
  (`½ log(W₀/W̄₀)`, `½ log(U/Ū)`, with `tθ`, `xtθ`, `θ/t`) are elementary, nine of them through
  the relation case `uDecideRelXEW` (the remainder decided by `uDecideKEW`), four by
  `uDecideKEW`.
* **Poles at a branch point related among themselves** (session 15, "Left" 1, first item): the
  certificate of a combination `∑ν_q(1, c_q, c_q², …)` (a72's `PellLin`) with the poles alone as
  the points (`hnorel_br_lin`: no factor `c_q` in the weighted sum, since `P₀` is not among the
  points). `sqrt(exp(3*x)+(x^2-5)*exp(2*x)+6*exp(x))/(x*(exp(x)-2)*(exp(x)-3))`
  (`div((θ − xt)/(θ + xt)) = Δ₂ + Δ₃`, residue divisor `Δ₃ − Δ₂`, `W = x`; the half base needs
  `√2`, `√3`) is *not elementary* (0.5 s; main: outside), and six more.
* **Multiple poles** (session 15, "Left" 1, second item): a Hermite step checked in normal
  forms (`hermCheck`: `e = F′ + e'`, the symbolic derivative `dUE` and `zeroNF`), then the
  deciders with simple poles on the remainder. `sqrt(exp(3*x)+x*exp(2*x)-2*x*exp(x))/(exp(x)-2)^2`
  is *not elementary* (0.25 s; main: outside), and four more with double poles; `D(θ/(t−2))`,
  `D(xθ/(t−2) + θ)` on `t³ + xt² − 2xt` are elementary (the remainder `0`, or `θ′` decided by
  the branch decider).
* Not done: the relation case when the point above a pole needs `√κ`, constant curves of degree 4
  with poles, `1/√(eˣ + 2 log x + x)` (see "Left").

### 1. `W₀` (`KEEvenW.lean`, a79; `UnifiedSqrtEvenW.lean`, a79 and a79o)

`keDecideEvW`: `A(0) ≠ 0`; `w0Find` (untrusted: `pellUnitFind` of the reversed polynomial, at
most three steps of the continued fraction, the unit `p̃ + q̃θ̃` read back as
`t^{deg p̃}(p̃(1/t) + q̃(1/t)θ/t^{deg A/2})`); `w0OK` (`p² − A q² = c tʲ`, `c ≠ 0`, `j > 0`,
`q(0) ≠ 0`, on codes); then `pellUnitFind` of `A` (checked, `unitOK`) and the parametric equation
with the columns `logCol(W₀)`, `logCol(U)`, or `noUnitChk` and the columns `logCol(W₀)`, `0`.
The forward direction uses a79's `ke_forward_two` with two witnesses, the backward
`ke_backward_two`. a79o's changes: the front end runs `keDecideEvW` alone (not
`keDecideEvenW = keDecideEvenG, then keDecideEvW`), since the tool calls it after `uDecideKEK`
and the certificate search of `keDecideEvenG` would run twice; the remainder decider of the
relation case is `uDecideKEK`, then `uDecideKEW` (`relDKW`); the routes for negative multiples
(`powL`: `uDecideSPAW`, `uDecideLauFW`) and the relation case (`relPE`: `uDecideRelXEW`) use
it, so `exp(-x)/sqrt(exp(4*x)+x*exp(2*x)+1)` is decided.

Refusals: `exp(x)/sqrt(exp(4*x)+x*exp(2*x)+2)` and `exp(x)/sqrt(2*exp(4*x)+x*exp(2*x)+1)`
(`A(0) = 2`, resp. the leading coefficient of the reversed polynomial `2`): the function `W₀`
exists only over `ℚ(√2)`; no answer (as on main).

### 2. Poles at a branch point related among themselves (`KXBranchL.lean`, `UnifiedSqrtBranchL.lean`)

`SuperData.hnorel_br_lin`: the hypothesis of `kxe_norel_br` ("no function has the finite divisor
`N Δ_{k₀}`") from `CertL A g (poles) a`, `a_k = ∑_q ν_q c_qᵏ` and
`W = ∑_q ν_q m_q β_q ∏_{i≠q}(c_q − c_i) ≠ 0` (`no_div_multi_lin` with `n_q = N m_q`). No
parity. `kxLWB` is a72's `kxLW` without the factor `c_q`; `kx_forward_pellBL` is
`kx_forward_pellB` with `hnorel_br_lin`; `kxPellBLOK` (at least two poles, `A(0) = 0`, `kxOKq`,
`kxConst`, `kxRepOK`, the pairs `(mu, ν)` of `pellLFind` with the poles as points and as the
combined rows, `W ≠ 0` for some pole of non-zero multiplicity, `pellLChk`);
`kxDecideBrDL` = `kxDecideBrD`, then `kxPellBLOK`; `kxDecideBrDL_correct`. Front end and reading
as `UnifiedSqrtBranchP` (`uDecideBrPAL`, `uDecideBrPAL_spec`); the tool's `powB` calls it in
place of `uDecideBrPA` (it answers wherever that does, with the same answer).

### 3. Multiple poles (`UnifiedHermite.lean`)

`REL.hermCheck e F e'`: the nodes of `F` and `e'` among those of `e` and
`zeroNF e (e − (dUE F + e'))`; `hermCheck_iff` (`dUE_val`, `zeroNF_val`): `e` and `e'` have an
elementary integral together, and `e'` is realized. `hermRun D F e'` (`D` on `e'`, the nodes of
`e` among those of `e'`), `hermE F` (remainder `0`: *elementary*). The proposal `HM.hermProp`
(untrusted, `TW` arithmetic over `ℚ(x)[t]`): `e = e₁√a`, a pole of order `m ≥ 2` of `e₁` at a
constant `c ≠ 0` with `A(c) ≠ 0`, `L` its leading coefficient; `F = b√a/(t − c)^{m−1}`,
`b = −L/((m − 1)ηc)`, and `e₁ ← e₁ − F′/√a` (`F′/√a = ((2Ab′ + bD(A))(t − c) − 2(m − 1)bηtA)/(2A(t − c)^m)`),
with the common factors `t − c` and `A` divided out by exact divisions (no gcd: the common
factors of the original numerator and denominator at the constants where the denominator
vanishes, and `A`, are divided out first, so the new common factors divide `2A(t − c)^m`), until
the poles are simple; the denominator keeps the form `tᵏ∏(t − c)Aˡ` the front ends read (a
first version reduced by Euclid's algorithm in `ℚ(x)[t]` (`tpGcd`): a triple pole took more than
40 s in the proposal; another divided the factor `t` of `A` at a branch point and left `A/t`,
which the front ends do not read). The gate `dblGate`: a
double root of the denominator at a nonzero constant of `ptCands` at `x = 7/13` (no gcd). The
deciders of the remainder: `uDecideBrPAL`, `uDecideSPAW`, `uDecideBr` (`relDH`). Hooked in
`powP` after `uDecideKEW`.

### Proved (standard axioms; 5 new files; nothing upstream edited)

* `Mixed/KEEvenW.lean` (a79): **`SuperData.unit_of_eq`**, **`w0_ord`**, **`logsIn_w0_core`**,
  **`logsIn_w0_unit`**, **`logsIn_w0_none`**; `xPowG`, `nrmG`, `w0OK`, `w0Find`, `keDecideEvW`,
  `keDecideEvenW`; `w0OK_spec`, **`keDecideEvW_correct`**, `keDecideEvenW_correct`.
* `Mixed/UnifiedSqrtEvenW.lean`: `keEvenSolveW`, `frontSqrtKEW_sound`, **`uDecideKEW_spec`**,
  `relDKW`, **`uDecideRelXEW_spec`**, **`uDecideSPAW_spec`**, **`uDecideLauFW_spec`**.
* `Mixed/KXBranchL.lean`: **`SuperData.hnorel_br_lin`**; `kxLTB`, `kxLWB`, `kxPellBLOK`,
  `kxDecideBrDL`; `sem_kxLTB_pos/neg`, **`kx_forward_pellBL`**, `kx_not_elementary_pellBL`,
  `kxPellBLOK_not_elementary`, **`kxDecideBrDL_correct`**.
* `Mixed/UnifiedSqrtBranchL.lean`: `frontSqrtPellBL_sound`, `runSqrtPBL_spec`,
  `uDecideBrPL_spec`, `uDecideLauBPL_spec`, **`uDecideBrPAL_spec`**.
* `Mixed/UnifiedHermite.lean`: **`REL.hermCheck_iff`**, **`REL.hermRun_ok`**, `REL.hermE_ok`;
  `HM.hermProp` (untrusted); `relDH_ok`, **`uDecideH_ok`**, **`uDecideH_spec`**.
* CLI (`CLI/Parse.lean`): three imports; `relPE`: `uDecideRelXEW` (was `uDecideRelXEK`); `powP`:
  `uDecideKEW` then `uDecideH` after `uDecideKEK`; `powL`: `uDecideSPAW`, `uDecideLauFW` (were
  `uDecideSPAK`, `uDecideLauFK`); `powB`: `uDecideBrPAL` (was `uDecideBrPA`). `Main.lean`
  unchanged. `--nocert` runs the same code: the proposals (`w0Find`, `pellUnitFind`, `pellLFind`,
  `hermProp`) enter through `w0OK`, `unitOK`, `pellLChk`, `hermCheck`.

### Checked independently (sympy; `agents/a79/check79.py`, `agents/a79o/check79o.py`, `checkBL.py`, `checkRel.py`, `checkH.py`, `genH.py`, a79's `gen79.py`, `gen79b.py`)

1. `W₀` (`check79.py`, `check79o.py`, check71's ansatz for `G = D(B)A + B D(A)/2 + c₁G_{W₀} + c₂G_U`):
   no solution for every N vector (`t/θ`, `xt/θ`, `tθ`, `t³/θ`, `1/(tθ)`, `t²/θ` on
   `t⁴ + (2+x)t² + 1`, `t⁴ + xt² + 1`, `t⁴ + xt² + x²`, `4t⁴ + xt² + 1`, `t⁴ + xt² + 4`,
   `t⁴ + t² + x² + 1`, `t⁶ + xt³ + 1`, `t⁸ + (2+x)t⁴ + 1`, `x²t⁴ + t² + 1`, `xt⁴ + t² + 1`,
   `t⁴ + xt² + 1` over `exp(x²)`); each column solvable with its own constant, a column plus
   `t/θ` not, and each of the two columns needed (the column of `W₀` with the column of `U` alone:
   no solution). The E vectors printed from the antiderivative and compared numerically with
   its derivative.
2. Branch combination (`checkBL.py`, a66's prolongation at the poles alone): rank 2 of 3, no
   single `e_q` derivable, `ν ∝ (3, 2)` on `t³ + (x² − 5)t² + 6t`; `W = x`, `5x/2`, `−5x/2` for
   the N vectors, `W = 0` for `(2t − 5)θ/(x(t − 2)(t − 3))` (the relation), which the tool
   decides *not elementary* by `uDecideRelB`: `e = (log U)′ + r`, `rθ = t(x² + 2x + 2t − 5)/x`
   pole-free, no solution of the Risch equation (`checkRel.py`).
3. Multiple poles (`checkH.py`): the ansatz `F = θ∑ b_j/(t − c)ʲ` solved in sympy, the squared
   residue of the remainder not constant on the five N vectors (`x²/32 + x/8 + 1/8`, …).

### Left

1. **`W₀` over `ℚ(√κ)`**: `A(0) = 2` (`exp(x)/sqrt(exp(4*x)+x*exp(2*x)+2)`): the case
   distinction of a77's `keConicK` (is `√κ` in the constants of the lifted realization) with the
   column of `W₀` a constant times a column over the tower.
2. **The relation case when the point above a pole needs `√κ`**
   (`sqrt(exp(2*x)-exp(x)+2*x^2)/(x*(exp(x)-1))`): not attempted.
3. **Constant curves of degree 4 with poles** (`sqrt(exp(4*x)+exp(x)+2)/(exp(2*x)-4)`): not
   attempted. The torsion oracle by proposal (`torsDecideH`, `superFrontPts`) is stated for
   `gcd(n, deg f) = 1` (one place at infinity); degree 4 needs that machinery with two places at
   infinity, or a model of odd degree (a rational root of the quartic, absent here).
4. `1/√(eˣ + 2 log x + x)`: not attempted.
5. Multiple poles: a triple pole (`…/(exp(x)-2)^3`) has no answer within 40 s in `--ref` (the
   routes before `uDecideH`); the E vectors with an unreduced coefficient spend 30 s and more in
   `reduceT` of `uDecideSPPL` before the route is reached (on a91dab4; 74884b4's `sqrtRedQ` should
   remove it). Multiple poles at a branch point (`A(c) = 0`) and at non-rational constants are
   not proposed.

## Session 16 (a81, speed; 2026-12-02, clone `rtb-a81` at 74884b4)

### Result

No new decider; the same theorems, reached sooner. Three causes found with `sample PID` on the
Mac, removed in compiled code only (every change is a `csimp` lemma, a filter of an untrusted
search, or the time limits of `Main.lean`), and the time limits of the default modes.

| input | main | now (`--ref` unless noted) |
|---|---|---|
| `x cos x/(3(x+sin x)^{2/3}) + …` | 7.1 s | 0.3 s |
| `(-4x²e⁴ˣ + 20x²e³ˣ − …)/((2x(eˣ−2))√(…))` | 3.9 s | 0.18 s |
| `(2x e³ˣ − 12x e²ˣ − …)/(2x(eˣ−1)(eˣ+2)√(…))` | 3.6 s | 0.12 s |
| `(3x(x+sin x) − x cos x − 2x − sin x)eˣ/(3(x(x+sin x))^{4/3})` | 4.4 s | 0.35 s |
| `−x²eˣ/(3x(xeˣ+1)^{1/3}eˣ + …) …` | 4.8 s | 0.38 s |
| `(x²e^{√x/2} + 2x − 18)/(8x^{7/4}√(…))` | 3.6 s | 0.6 s |
| `(−24(1−x)^{3/4}e^{−2x−1}cos(2x−1)^{2/3} − …)` | 6.0 s | 1.1 s |
| `3x²eˣ/(x⁶ − …) + eˣ asin(sin(x+1)) + …` | 5.6 s | 1.0 s |
| `root(2x⁶+1, 6)` | 10.5 s (`--nocert` 11.0) | 6.7 s (`--nocert` 7.5) |
| `∛(x³+x+1)` | 7.6 s (`--nocert` 7.8) | 6.1 s (`--nocert` 6.7) |
| default mode, 24 vectors answered E by the reference decision while the full computation waited | 8.1 s | 4.0 s |

### Where the time went

The 31 vectors of the 50 costliest (summed over the four modes) that are slow in `--ref` were
profiled one by one (`sample`, 1 ms, call graph summed per function). Six clusters:

1. **The normal forms of `Uni.AX`** (`nf4`, `dnf`, `axCheckE`, `RTX.nzE`, `REL.zeroNFw`; the
   deciders of roots over towers with trigonometric or exponential atoms): 8 of the 31. Three
   costs, all repeated work:
   * `radsOf e` (the radicals of `e`, a normal form of each radicand) was recomputed at every
     product of a normal form: `clE e` and `smE e f` are passed as functions to `nf4`/`dnf`, and
     the compiler eta-expands a definition to the arity of its type, so the partial application
     `clE e` recomputed `radsOf e` and the relations at every call (`clE < mul4`,
     `smE < nf4` in the profiles); inside `radsOf`, `e.nodes` was recomputed for every index
     (`UE.nodes` 53% of one vector);
   * `LD.relA A f i = rootRel A f (A.getD i _)`: a normal form of the radicand of atom `i` at
     every look-up, that is for every monomial of every `clean` (`rootRel` 52 to 67% of three
     vectors);
   * `LD.clean`: `foldr ins []` gathers like terms by a linear search of the list for every
     term, quadratic in the size of the polynomial (`LD.ins` 84% of one vector once the first
     two were removed).
2. **`kumCertsT`** (`root(2x⁶+1, 6)`, `∛(x³+x+1)`): the check of a change of variables
   `quotCheckT` (six zero tests in the function field of the curve, `GPoly.redFrac`) is run by
   `KumCert.run` for every inner certificate proposed under the same change: 116 certificates for
   `root(2x⁶+1, 6)`, two thirds of them chains of three changes of variables ending in `fast`
   (0.1 s each, nearly all of it the checks). 67% of the time in `quotCheckT`.
3. The torsion oracle over finite fields (`torsDecideH`, `prinTestR`, `rankFull`, the arithmetic
   of `ZMod p` through the Mathlib instances): `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` and four others.
4. `CPoly.nullBasis` (re-solving the whole system from scratch for every new column, the
   specialisation made in `Kron.genResCert`): `∛(x²+1) eˣ` (`curveRdeG`), `log x log(x² +
   √(x⁴+4))` and `log x log(x + √(x² − 1))/√x` (`mchainStepW`).
5. `NFK.modInvK` in `kyColMG` (the inverse of the norm in `K_{m+1} ⊗ N`): the two
   `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/…` vectors.
6. `EllAlgo.modInv`/`sepCheck` (the elliptic-curve route of the trigonometric deciders):
   `eˣ/(e³ˣ + sin x)` and three others.

3 to 6 are in verified code low in the import graph (`Computable/NullSpace.lean`,
`Computable/NFK.lean`, `Algebraic/Sup*.lean`, `EllAlgo`): a `csimp` lemma only acts on the code
compiled after it, and the callers are compiled with those files. Not touched (see "Left").

### What was built (standard axioms; no new file, 5 existing files changed)

* `Mixed/UnifiedLogDeriv.lean` (72 modules depend on it under `CLI/Parse`; 7.5 min on the Mac):
  - `posM`, `insH`, `cleanH` and **`clean_eq_cleanH`** (`@[csimp]`, `@clean = @cleanH`): the like
    terms gathered through a `Std.HashMap` from the monomials to their positions in an array, in
    the order of `foldr ins` (lemmas `ins_of_posM_none`, `ins_of_posM_some`, `posM_modify`,
    `posM_append`, `foldr_insH`: the array is the list of `foldr ins` and the map gives the
    position of each monomial in it);
  - `relAT` (`@[macro_inline]`) and **`relA_eq_relAT`** (`@[csimp]`): the relations of the atoms
    in a list of `Thunk`s, built where `relA A f` is passed as an argument (the `csimp`
    replacement precedes `macroInline` in `LCNF.toDecl`, so every partial application `relA A f`
    compiled after this file becomes the table): each `rootRel` is computed at most once per
    table, and only when looked up.
* `Mixed/UnifiedAsinEx.lean` (20 dependants): `radsOfF` and **`radsOf_eq_radsOfF`** (`rfl`; the
  atoms computed once); `clEM`, `smEM` (`@[macro_inline]`, the same functions written with
  `relAT`, `radsOfF`) and **`clE_eq_clEM`**, **`smE_eq_smEM`** (`@[csimp]`): where `clE e`,
  `smE e f` are passed to the normal forms, the radicals and the table are computed once per
  normal form instead of once per product. No definition and no proof of the library changed.
* `Mixed/KumSearch.lean` (149 dependants, 14.5 min on the Mac): `KumCert.innerOK` (every inner
  certificate of a change of variables answers on its own curve), **`KumCert.innerOK_of_run`**
  (`(c.run n p e).isSome → c.innerOK`, for every `n`, `p`, `e`), `innermost`, `cheapInner`,
  `KumCert.propose` (a change of variables whose certificate at the bottom is `fast`, `genus0` or
  `conic` is proposed only if `innerOK`; a front end at the bottom is proposed as before, since
  it may cost more than the checks and would run twice when it answers). `kumSearchAns` (the
  library's search, run by `kumDecideTotalS`, hence `--nocert` and `uDecide`) proposes only the
  certificates that `propose` keeps: by `innerOK_of_run` the first certificate that answers is
  the same, so the value is the same certificate and the same answer.
  `kumDecideTotalS_eq`, `totalRN_eq_totalRNS` unchanged and rebuilt.
* `CLI/Parse.lean`: `kumCertsAux` (the tool's search) proposes `c` only when `c.propose` (one
  line; every continuation of the tool runs `KumCert.run` on the certificate, so nothing that
  answers is filtered out).
* `Main.lean`: the three times of the default and `--total` modes, as parameters of `withTwo`,
  `withThree` (environment variables `RTB_MSG`, `RTB_MSH`, `RTB_MSE` override them):
  - the decision routes and the antiderivative alone start at 0.1 s (0.3 s before): a
    "not elementary" of the reference decision arrives 0.2 s sooner on about 250 vectors;
  - the certified antiderivative alone (`towerText`) is taken from 1 s (2 s): the 51 vectors at
    2.0 s answer at 1.0 s with the same complete certified answer;
  - **a certified "elementary" of the decision routes (`isCertElem`: a line `elementary` and a
    tag `[certified …]`) is taken from 4 s** (8 s before: "Left" 6 of session 15). The wait was
    `ms1 = 8000` in `withTwo`/`withThree`: the reference decision answers in 0.0 to 0.6 s on the
    24 vectors that took 8.0 s, and the full computation, which was waiting for an
    antiderivative, never found one. The note printed is "abandoned after 4 s".

  Tuning (694 vectors between 0.3 and 8.5 s in the default mode, two settings side by side):
  taking the certified "elementary" from 2 s instead of 8 s changes no answer, saves 212 s of
  888 s, and drops the antiderivative of 22 vectors (those whose full answer came between 2 and
  8 s: the quartic square roots `2(35x² − 38x − 14)/((14x+13)√(x⁴ − 6x³ + …))` at 3.3 to 4.9 s,
  `x 2ˣ sin x` at 6.5 s); from 4 s, 7 of them (from 5 s, 2). 4 s was chosen. The antiderivative
  alone from 1 s instead of 2 s (159 vectors between 1 and 3 s): 39 s saved, no answer and no
  antiderivative lost, 155 identical outputs.

### Before and after (the same load, main's binary beside the final one, `--ref`)

Default mode, from the paired benchmark (same load): `root(2x^6+1, 6)` 11.4 → 6.9 s;
`∛(x³+x+1)` 8.9 → 7.2 s; `∛(x²+1) eˣ` 10.2 → 9.9 s (unchanged, `nullBasis`); the two
`∛(5e²ˣ+2eˣ+1)` vectors 10.0 / 9.2 → 9.9 / 9.3 s (unchanged, `NFK.modInvK`);
`√(e⁵ˣ−eˣ+2)/(eˣ−1)` 9.4 → 9.3 s (unchanged, torsion oracle); vectors at ≥ 7.9 s: 30 → 4.

### Benchmarks

Clone `rtb-a81`, final binary beside main's binary (74884b4, `~/a81tmp/ctl`), two at a time,
machine load 8 to 9 (other agents):

* `bench.py 20` (default): final **ok 1903, wrong 0, timeout 0, 886.5 s** (slowest 9.92 s);
  main 1147.6 s (slowest 11.43 s). Complete certified answers 1425 in both.
* `--total`, `--ref`, `60 --nocert`: **not finished when this report was due** (the `--total`
  pair was running; `~/a81tmp/bench_all.sh` runs them in turn and writes
  `~/a81tmp/b_{total,ref,nocert}.out` and `b_main_*.out` on the Mac).

### Left

1. **Low in the import graph, verified, not touched** (a `csimp` lemma after them does not reach
   their compiled callers; an edit costs the rebuild of most of the library):
   `CPoly.nullBasis` solves the system again from the start for every new vector
   (`linSolve (st.1.map Prod.fst) x.1` in `nsStep`): an incremental echelon form would be
   linear per column instead of quadratic (`∛(x²+1) eˣ`, 8 s, and the two `log x log(… + √…)`
   vectors, 5 s); the torsion oracle over `ZMod p` through the Mathlib instances (five vectors at
   4 to 9 s); `NFK.modInvK` (the two `∛(5e²ˣ+2eˣ+1)` vectors, 8 s); `EllAlgo.modInv` (four
   vectors at 4 to 5 s). Each wants a session with a full rebuild.
2. `root(2x⁶+1, 6)` still takes 6 to 7 s: the 44 certificates left are front ends on curves
   reached by chains of the binomial substitution `u = y/x` (`(6, deg 6) → (6, deg 6) → …`,
   three levels deep): the same front end `supMob80` fails on each in 0.15 s. Pruning those
   chains changes the search tree; not done.
3. `∛(x³+x+1)`: the answer is `supPts80` at the bottom of three changes of variables, 3.2 s in
   the front end itself (`superLogDecide`, torsion).
4. The squarefree certificate for heavy radicands (`GPoly.squarefreeCheck` in the front ends):
   not done; the front ends would need a variant without their own test.
5. Target 3a of the request, `(3x³e³ˣ + … + 1)/((x²+1)√(2x² + 2x e³ˣ + e⁶ˣ + 1))` (no end in
   `depDecide` in session 15), is already answered on main (74884b4) in the four modes, *not
   elementary* in 1.1 to 1.5 s (a77's `uKEq`/`uDecideKEK`), before `depDecide`.
6. `LD.clean` is now linear; the remaining time of the `Uni.AX` vectors (0.2 to 1.1 s) is spread
   over the normal forms.

## Session 17 (a83: constant quartics with poles, `W₀` over `ℚ(√κ)`, triple poles; 2026-12-02, clone `rtb-a83` at 7fdefd1)

### Result

* **Constant curves of degree 4 with poles** (session 16, "Left" 3): `sqrt(exp(4*x)+exp(x)+2)/(exp(2*x)-4)`
  is *not elementary* in the four modes (3.5 s in `--ref`; main: no answer within 40 s), and so
  are nine more (`…/(eˣ − 2)`, `…/(eˣ − 1)`, `…/(eˣ + 2)`, `√(e⁴ˣ + eˣ + 4)/(eˣ − 1)`,
  `√(2e⁴ˣ + eˣ − 3)/(eˣ − 2)` (a rational root), `√(2e⁴ˣ + eˣ + 2)/(eˣ − 1)` (a rational point,
  `q(2) = 36`), `1/((eˣ − 3)√(e⁴ˣ + eˣ + 2))`, …). Both answers: the decider answers
  *elementary* on `(log(θ − e²ˣ))′ − eˣ/(2(eˣ + 2))` (checked by evaluating the front end on its cubic model; the tool answers it earlier by `relPE`).
  Not by extending the torsion oracle to two places at infinity: **the curve is read on a cubic
  model by a birational change of model that is proposed and checked by zero tests**, after which
  the existing oracle (`superFrontPts`, one place at infinity, `torsOracleH` with Cantor's
  proposal) applies over the field of the poles.
* **`W₀` over `ℚ(√κ)`** (session 16, "Left" 1): `exp(x)/sqrt(exp(4*x)+x*exp(2*x)+2)` is *not
  elementary* (0.36 s; main: outside), and so are four more (`x eˣ`, `e⁻ˣ`, `e³ˣ` over the same
  root, `κ = 3`); E vectors `c (log((√κ p + θ)/(√κ p − θ)))′` (`c = √κ/(2κ)`) with and without
  an exact part. a77's case distinction in the lifted realization, for the witness `W₀`.
* **Triple poles** (session 16, "Left" 5): `sqrt(exp(3*x)-exp(x)+x^2)/(exp(x)-2)^3` is *not
  elementary* (0.8 s; main: no answer within 40 s), and four more (`e⁴ˣ`, a pole at `3`, a factor
  `x`, a second simple pole). The time was in `relDH`: its first decider `uDecideBrPAL` runs
  `sqrtPACands` (Euclid in `ℚ(x)[T]`) on the remainder, also when there is no branch point.
  a79o's E vectors with an unreduced coefficient take 0.1 to 0.4 s already on 7fdefd1.
* Not done: the relation case with `√κ` at a pole (`sqrt(exp(2*x)-exp(x)+2*x^2)/(x*(exp(x)-1))`),
  `1/√(eˣ + 2 log x + x)`, quadruple poles (see "Left").

### 1. The change of model (`UnifiedBirat.lean`)

`UE.sbs V Y r e`: `e` with `x ↦ V` and the node `r ↦ Y` (`none` at any other node);
**`sbs_val`**: the value of the substitution in a semantics where `V`, `Y` evaluate to `x`, `ρ r`.
`biratRun D r Xv Wv PU Vx Yx e`: `e` has the one node `r`; `Xv`, `Wv` are expressions in `v`
and `r` (the new variable and the new root), `PU` a polynomial (no node), `Vx`, `Yx` expressions in
`X` and `W̃ = √PU`. Checked by `REL.zeroNF` (the normal forms of the relation cases) in the
semantics of `e`: `Wv² = PU(Xv)`, `Vx(Xv, Wv) = v`, `Yx(Xv, Wv) = r`. Then `D` runs on
`ẽ = e(Vx, Yx) · (Vx)′` (`dUE` in the variable `X`). **`biratRun_spec`**, for every `D` correct in
the shape of `uDecideS_spec` and whatever the data: with `X = ⟦Xv⟧`, `W = ⟦Wv⟧`,

* `W² = P(X)` realizes the new root; `v = ⟦Vx⟧(X, W)` and `r = ⟦Yx⟧(X, W)`, so the field is
  generated by `X` and `W` (`val_memB`);
* `X′ ≠ 0`: otherwise `W′ = 0` (from `W² = P(X)`) and `v = ⟦Vx⟧(X, W)` would be a constant
  (`val_deriv_zero`), but `v′ = 1`. No transcendence argument;
* with the derivation rescaled by `1/X′`, `⟦ẽ⟧ = e/X′` (`dUE_val`: `⟦(Vx)′⟧ = v′/X′`), and
  `hasElementaryIntegral_rescale_iff`.

The proposal `Q4.quartProp` (untrusted): for `q` of degree 4 over `ℚ` with a square leading
coefficient, the model of `EllAlgo.sqData`/`POf` (`X = y − g(v)`, `W = h(v) X − c′`,
`W² = −8sX³ + …`); else at a rational root `x₀` (searched among `n/2`, `|n| ≤ 20`)
`X = 1/(v − x₀)`, `W = y X²` (a cubic); else at a rational point (`q(x₀)` a square for a small
`x₀`) `T = 1/(v − x₀)`, `Y = y T²` and then `sqModel`, composed by `sbs`. Nothing about the
formulas is proved: the zero tests check the three identities.

`uDecideQ4`: the gate `q4FieldOK` (untrusted: the non-branch poles are small rationals, found by
evaluation, with at most two classes of non-square values of `q`; without it a pole at `±√2`
built a field of degree 8 for minutes), `quartProp`, `biratRun uDecideSHF`. `uDecideSHF` is
`uDecideSH` (`UnifiedConstCurve`) over the field of the poles `poleField` (`Sup.extField` of the
denominator of the cubic model: its poles are at points over `ℚ(√2, √5)` for the target, where
`ordField` only takes rational abscissae) with the primes below 200 and reduced orders at most
120 (first 6 good primes), then below 300 and at most 250 (`certRNHF`, `rawSoundN_certHF`): the
test of principality modulo a prime costs with the order (orders up to 400 hung on
`√(e⁴ˣ + 3e²ˣ + eˣ + 2)/(eˣ − 2)`; with 40 primes the field `ℚ(√2, √5)` had only one split
prime). `uDecideCQ4 = uDecideE0G uDecideQ4`, **`uDecideCQ4_spec`**.

Hooked as the route `q4` right after `powQ` (before `direct`, whose certificate search and
`depDecide` do not end on these inputs), gated by `sqrtConstRad 4 ∧ ¬ sqrtConstRad 5`.

The research note of the coordinator (Cremona's `I`, `J` model, the covariant map `ψ`, a 2-adic
certificate) was read; not used: the change of model reduces the problem to the oracle of one
place at infinity that is already proved, and no new theory of two places was needed.

### 2. `W₀` over `ℚ(√κ)` (`KEEvenWK.lean`)

`keDecideEvWK`: `A(0) ≠ 0`; `conSideK (A(0)) = some (some (κ, β₁))` (`κ β₁² = A(0)` checked);
`w0Find` and `w0OK` on `Â = A/κ` (`scA`); a unit of `A` (`pellUnitFind`, `unitOK`) or
`noUnitChk`; the parametric Risch equation with the columns `colK A (κ, W.1, W.2)` and
`colK A (1, U.1, U.2)` (or `colK A (1, [1], [])`). **`keDecideEvWK_correct`** (both answers).
Forward, in the lifted realization (`ke_lift`), by cases:

* `ρ² = κ` in `TE.F m`: `p₁ = ρ p`, `q₁ = q` satisfy `p₁² − A q₁² = κ c tʲ` (`toPoly_scA`),
  so `logsIn_w0_unit`/`logsIn_w0_none` give `LogsIn` for `ρ p + q θ` and the unit; the column is
  `ρ/κ` times the code over the tower (**`col_scaleQ`**: a77's `col_scale` for `ρ P + Q y`);
* otherwise `A(0) = κ β₁²` is not a square in `TE.F m` (else `ρ = cc/β₁`),
  `eqOrd_of_nonsquare`, and `logsIn_unit_core` (the two witnesses exchanged, `logsIn_perm2`) or
  `logsIn_none_core` (`logsIn_of_nil`); the column of `W₀` enters with the constant `0`.

Then `ke_forward_cols`. Backward: `ke_backward_twoK`. Front end and wrappers as
`UnifiedSqrtEvenW`: `frontSqrtKEWK_sound`, **`uDecideKEWK_spec`**, `uDecideRelXEWK_spec`
(`relDKWK = relDKW`, then `uDecideKEWK`), `uDecideLauFWK_spec`. Hooked after `uDecideKEW` in
`powP`, in `powL`, and `relPE` calls `uDecideRelXEWK`.

### 3. Triple poles (`UnifiedHermiteQ.lean`)

`relDHQ b`: `uDecideSPAQ` (the deciders on the data of `sqrtRedQ`), `uDecideKEK`, `uDecideKEW`,
and `relDH b` only under `brGate` (a branch point above `T = 0`). `uDecideHQ` = `uDecideH` with
`relDHQ`; **`relDHQ_ok`**, **`uDecideHQ_spec`**. `powP` calls `uDecideHQ` in place of `uDecideH`.

### Proved (standard axioms; 3 new files; nothing upstream edited)

* `Mixed/UnifiedBirat.lean`: `UE.sbs`, **`UE.sbs_val`**, `UE.val_node`, `UE.val_memB`,
  **`UE.val_deriv_zero`**, `biratRun`, **`biratRun_spec`**; `Q4.sqModel`, `Q4.shiftQ`, `Q4.mobQ`,
  `Q4.ratPt`, `Q4.rootOf`, `Q4.quartProp` (untrusted); `poleField`, `q4FieldOK` (untrusted),
  `certRNHF`, **`rawSoundN_certHF`**; `uDecideSHF`, **`uDecideSHF_spec`**, `uDecideQ4`,
  **`uDecideQ4_spec`**, `uDecideCQ4`, **`uDecideCQ4_spec`**.
* `Mixed/KEEvenWK.lean`: **`Differential.col_scaleQ`**, `SuperData.logsIn_perm2`,
  `SuperData.logsIn_of_nil`; `keDecideEvWK`, `MTower.toPoly_scA`, `MTower.ev_colK`,
  **`MTower.keDecideEvWK_correct`**; `keEvenSolveWK`, `frontSqrtKEWK`, `frontSqrtKEWK_sound`,
  `frontSqrtKEWK_irr`, `runSqrtKEWK_spec`, **`uDecideKEWK_spec`**, `uDecideKEWK_ok`, `relDKWK_ok`,
  **`uDecideRelXEWK_spec`**, `uDecideLauFWK_spec`.
* `Mixed/UnifiedHermiteQ.lean`: `relDHQ`, **`relDHQ_ok`**, `uDecideHQ`, `uDecideHQ_ok`,
  **`uDecideHQ_spec`**.
* CLI (`CLI/Parse.lean`): three imports; the route `q4` after `powQ`; `powP`: `uDecideKEWK` after
  `uDecideKEW`, `uDecideHQ` for `uDecideH`; `powL`: `uDecideKEWK`, `uDecideLauFWK` last; `relPE`:
  `uDecideRelXEWK`. `Main.lean` unchanged. `--nocert` runs the same code; the proposals
  (`quartProp`, `poleField`, `Cantor.hint`, `w0Find` on `A/κ`, `hermProp`) enter through
  `zeroNF`, the irreducibility test of the field, `torsDecideH`, `w0OK`, `hermCheck`.

### Checked independently (`agents/a83/check83q.py`, `check83w.py`, `check83h.py`, `check83e.py`; plain Python and sympy)

1. Constant quartics (`check83q.py`, no Lean code): for each N vector the coordinate of the
   residue divisor on `√d` is `D = P − P̄` above a pole `v = x₀` with `q(x₀) = d s²`; `n D` is
   principal iff a `2n × 2n` determinant vanishes (`(a + b y)/(v − x₀)ⁿ` regular at infinity,
   vanishing to order `2n` at `P`, by the power series of `y`); computed modulo three primes where
   `d` is a square: the reduced orders differ or exceed 18 (the bound on torsion over a quadratic
   field) in every case (e.g. `> 40, 13, 31` modulo 103, 113, 127 for `√2` on `v⁴ + v + 2`), so
   `D` has infinite order.
2. `W₀` over `ℚ(√κ)` (`check83w.py`, check71's ansatz): `G = D(B) A + B D(A)/2 + c₁ G_Ŵ₀ + c₂ G_U`
   over `ℚ` (`G_Ŵ₀` the column of `p + θ̂` on `A/κ`): no solution for `G = t, x t, 1/t, t³` on
   `t⁴ + x t² + 2` and `G = t` on `t⁴ + x t² + 3`; each column solvable with its own constant; the
   column of `W₀` not without itself.
3. Triple poles (`check83h.py`, a79o's `checkH`): the squared residue of the remainder is not
   constant in the five N vectors.
4. E vectors (`check83e.py`): `(log(θ − e²ˣ))′` and `(√κ/(2κ)) (log((√κ p + θ)/(√κ p − θ)))′`
   (`+ (x eˣ θ)′`) compared with the vectors at three points to 30 digits.

### Benchmarks (clone `rtb-a83`, 1983 vectors of main plus 27 new; two modes at a time)

Final binary, the machine shared with two other agents (load 6 to 7). `bench.py 20`: ok 2010,
wrong 0, timeout 0 (927.9 s; slowest 9.03 s, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`, a vector of main).
`--total`: ok 2010, wrong 0, timeout 0, outside 0 (1026.2 s; slowest 9.60 s, the same).
`--ref`: ok 2010, wrong 0, timeout 0, outside 0 (523.5 s; slowest 8.75 s, `∛(x²+1) eˣ`).
`60 --nocert`: ok 2010, wrong 0, timeout 0, outside 0 (484.4 s; slowest 8.84 s, the same).
Main's totals on its 1983 vectors (another load): 875, 962, 494, 448 s. The slowest new vector:
4.1 s (default, `--total`: the E vectors of `W₀` with an exact part), 3.6 s (`--ref`,
`--nocert`: `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 4)`).

### Left

1. **The relation case when the points above a pole need `√κ`**
   (`sqrt(exp(2*x)-exp(x)+2*x^2)/(x*(exp(x)-1))`): not done. On `θ̂² = A/2` the points above
   `t = 1` are rational (`θ̂ = ±x`) and `relPropE` would find the logarithm there; the integrand is
   `√2 θ̂/(x(t − 1))`. A decider needs the lifted realization with the case split on `√2` for the
   relation (the solvers with poles, `kxDecide…`), not only for the pole-free remainder.
2. **A Pell unit over `ℚ(√κ)`**: `exp(x)/sqrt(2*exp(4*x)+x*exp(2*x)+1)` (the leading coefficient
   `2`): `keDecideEvW` finds `W₀`, but the unit needs `√2` and `noUnitChk` fails; the same case
   distinction applies to the unit (`pellUnitFind` on `A/κ`, `nounit_of_lc` without `ρ`).
3. **Quadruple poles**: `√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴` is outside: `hermProp` proposes the steps but
   `hermCheck` (the zero test of `e = F′ + e'`) fails; not investigated further (the normal forms
   of `(T − 2)⁴` against the nonzero tests `nzT`, probably).
4. **Constant quartics with irrational poles** (`√(e⁴ˣ − eˣ + 1)/(e²ˣ − 2)`,
   `…/(e³ˣ − 1)`): the new route refuses at its gate (the field of the poles would have degree 8);
   `depDecide` then runs as on main and does not end. Poles at irrational `v` in the cubic model
   with a proposed field of degree ≤ 4 (the quadratic factor's roots and their ordinates) would
   reach them.
5. `1/√(eˣ + 2 log x + x)`: not attempted. Note: in degree 1, `A(0) = 2 log x + x` is not a
   square in the tower, so `eqOrd_of_nonsquare` gives `LogsIn` with no witness in odd degree as
   well, and the decision is the Risch equation at level 2 (the time sink seen in session 15).
6. The constant-quartic route costs 1 to 3.5 s; most of it is the torsion test modulo the primes
   (`prinTestR`), whose cost grows with the reduced order.

## Session 18 (a88: a square root rescaled by `√κ`, Hermite steps one at a time, constant curves with irrational poles; 2026-12-02, clone `rtb-a88` at 3472cc1)

### Result

* **The relation case when the points above a pole need `√κ`** (session 17, "Left" 1):
  `sqrt(exp(2*x)-exp(x)+2*x^2)/(x*(exp(x)-1))` is *not elementary* in the four modes (0.24 s; main:
  outside / no answer), and so is `κ = 3`; `((2x−2)eˣ + 2 − x)/(√(e²ˣ − eˣ + κx²)(eˣ − 1))`
  (`= κ^{-1/2} (log((θ − √κ x)/(θ + √κ x)))′`) is *elementary* (0.08 s, `κ = 2, 3`), with an exact
  part `(xθ)′` too, and *not elementary* with `+ 1/θ`. Not by a case split inside the pole
  solvers: **the integrand is read on `θ̂² = a/κ`, where the points are over the tower, after a
  finite extension of the realization by `√κ`** (`kapRun`), and the existing relation decider
  `uDecideRelXEWK` decides `ê`.
* **A Pell unit over `ℚ(√κ)`** (session 17, "Left" 2): `exp(x)/sqrt(2*exp(4*x)+x*exp(2*x)+1)` is
  already *not elementary* on main (0.5 s): the tool reads it in `exp(−x)` (`powL`, `uDecideLauFW`
  → `uDecideKEWK`: the reversed radicand `t⁴ + x t² + 2` has `A(0) = 2`, a83's `W₀` over `ℚ(√2)`).
  The case both ways, `W₀` over `ℚ(√κ₀)` and the unit over `ℚ(√κ₁)`
  (`exp(x)/sqrt(2*exp(4*x)+x*exp(2*x)+3)`, `x eˣ/…`, `eˣ/√(3e⁴ˣ + xe²ˣ + 2)`), was outside on main
  and is now *not elementary* (0.4 s; default and `--total` 0.8 s) by the same rescaling with `κ`
  the non-square part of the leading coefficient (`uDecideKapKE`: `uDecideKEW`, `uDecideKEWK` on
  `ê`, whose `A(0) = 3/2` gives `W₀` over `ℚ(√6)`).
* **Quadruple poles** (session 17, "Left" 3): why `hermCheck` failed: the normal form of `F′ + e'`
  for `F = ∑ₖ bₖ√a/(T − 2)ᵏ` (three terms) exceeds the size bound of `nf4` (`big`, `bigN 40000`:
  711 × 29 + 711 × 21 + 29 × 384 + 384 × 21 = 54750 term products), so `nf4` returns `none` and
  `zeroNF` is `false`; the proposal itself was right. Fix: **the steps are checked one at a time**
  (`hermChain`: `e = F₁′ + e₁`, `e₁ = F₂′ + e₂`, …, each `Fᵢ` one term), and each remainder is
  written with **one inverse of a polynomial in `x`** (`numE`: `(L N)/L`, `L` the lcm of the
  denominators of the coefficients; written coefficient by coefficient the third check took 406 s
  in the interpreter, about 50 s compiled; 12 s, resp. about 1.5 s, this way). Clearing the
  denominators of numerator and denominator together made the checks fail (the denominator then
  has a leading coefficient in `x`). `√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴` is *not elementary* (3.7 s in
  `--ref`, 5.3 s default, 5.9 s `--total`; main: outside after 2.6 s), and so are `…/(eˣ − 3)⁴`,
  `x√…/(eˣ − 2)⁴`; `D(θ/(eˣ − 2)³)` is *elementary* (0.5 s; default 4.1 s, the antiderivative
  awaited). Triple poles: 0.9 s (unchanged). Quintuple poles and the radicand `e⁴ˣ − eˣ + x²` with
  a quadruple pole: *not elementary* but 11 to 12 s in `--ref`; not added.
* **Constant curves with irrational poles** (session 17, "Left" 4): no proved route is cheap (the
  poles of `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)` lie over `ℚ(√2, √(6 + √2), √(6 − √2))`, degree 8; the
  coefficients of the residue divisor on `√(6 ± √2)` live over fields of degree 4 each, but the
  oracle is stated over one field containing all the poles). They now **fail fast in the four
  modes**: *no answer* in 13 to 43 ms (main: `--ref` and `--nocert` no end within 30 s, default and
  `--total` "no answer within the time limit" at 16 s).
* Not done: `1/√(eˣ + 2 log x + x)` (see "Left").

### 1. The rescaling `√a = √κ · √(a/κ)` (`UnifiedKappa.lean`)

`UE.subR r R e`: `e` with the node `r` replaced by `R` where it stands in the field operations
(`add`, `mul`, `neg`, `inv`; the other nodes are kept whole). `kapRun2 D κ a e e₂`, with
`r = √a`, `sK = root 2 (cst κ)`, `rH = root 2 (mul (cst κ⁻¹) a)`:

* checks: `κ ≠ 0`; `r ∈ e.nodes`; `sK, rH ∉ e.nodes`; the nodes of `e₂` among those of `e`;
  `rH ∈ ê.nodes` and every node of `e` is `r` or a node of `ê = e₂[r ↦ rH]`;
  `zeroNF e (e − e₂)`; `zeroNF ẽ (ẽ − sK · ê)` with `ẽ = e₂[r ↦ sK · rH]`;
* then `D ê`.

`e₂` is proposed by `kapNum` (`e = e₁√a` by `SE.split`, written `e₁ · √a`): with a root in a
denominator (`1/(θ(t − 1))`) the second zero test failed (`nf4` inverts no product of two radicals
there); with `e₂` it passes. `kapRun D κ e = kapRun2 D κ a e (kapNum a e).getD e`.

**`kap_core`**, **`kapRun_ok`** (`UOK D → UOK (kapRun D κ)`, every `κ`): in a realization
(`F`, constants `K`, `Realizes`, `Gen`), `g` an irreducible factor of `X² − κ` over `F`,
`F' = AdjoinRoot g` (`differentialFiniteDimensional`), `γ` its root: `γ² = κ`, `γ ≠ 0`, `γ′ = 0`
(`deriv_eq_zero_of_isAlgebraic`). The new realization `ρ'` is `γ` at `sK`, `φ(ρ r)/γ` at `rH`, and
`φ ∘ ρ` elsewhere (`φ = algebraMap F F'`). Lemmas: `UE.val_hom` (values through a field
homomorphism), `UE.val_subR` (`val ρ' (e[r ↦ R]) = φ(val ρ e)` when `val ρ' R = φ(ρ r)`),
`UE.nodes_subR`, `UE.realizes_hom` (the five clauses of `Realizes` through a differential
homomorphism, the new roots checked: `γ² = κ`, `(φ(ρ r)/γ)² = κ⁻¹ φ(val a)`). So
`φ(val e) = φ(val e₂) = val ẽ = γ · val ê`. Constants of `F'`: the subfield `constants F'`
(zero derivation). `Gen`: the preimage of the adjoin under `φ` is an intermediate field over `K`
(constants map to constants) containing `x` and the nodes of `e` (`ρ r = γ ρ'(rH)`), so it is all
of `F`; then `AdjoinRoot.mk_surjective` and the powers of `γ`. Finally
`hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional` and
`const_mul` by `γ`, `γ⁻¹`. No case distinction on `√κ ∈ F`.

Proposals (untrusted): `kapCands` (at the constants `c` of `ptCands` where the denominator of
`e₁` vanishes and `a` does not, `a(c) = κ s²` with `s` in `ℚ(x)`: `kapOf`, `polySqrt`,
`sqfreeQ`), `kapCandsLC` (the leading coefficient, even degree). Deciders:
`uDecideKapRel = findSome (kapRun uDecideRelXEWK)`, **`uDecideKapRel_spec`**;
`uDecideKapKE = findSome (kapRun (uDecideKEW ∨ uDecideKEWK))`, **`uDecideKapKE_spec`**.

### 2. Hermite steps one at a time (`UnifiedHermiteS.lean`)

`hermChain D [(F₁, e₁), …, (Fₖ, eₖ)] e`: `REL.hermRun` at each step (`eᵢ₋₁ = Fᵢ′ + eᵢ` by
`hermCheck`, the nodes kept), `D` on `eₖ`, or `REL.hermE` when `eₖ = 0`; **`hermChain_ok`**
(induction on the list). `HM.stepsS` = `HM.steps` with the intermediate `(N, D)`; `HM.hermPropS`
(as `hermProp`, the list of the steps; `numE`). `uDecideHS b = hermChain (relDHQ b)`,
**`uDecideHS_spec`**; `powP` calls it in place of `uDecideHQ` (same proposal and remainder; for a
double pole the same single check).

### 3. The gate (`UnifiedQ4Gate.lean`, no theorem)

`Uni.constRefuse e`: `g(exp x)` (`uDecideE0G`'s reading applies) with one square root of a
polynomial with rational coefficients in `exp x`: of degree 4 and `q4FieldOK` false, or of degree
at least 5 and the poles outside the branch points not all small rationals (`ratPolesOK`). On the
benchmark it holds for no vector (scanned: the 13 constant quartics and 5 quintics of the file
all pass the gates of their routes). Hooked: `refTextE` (after `powQ`, before `q4`) and
`Main.lean` (default and strict modes, after `relText`), printing *no answer … refused at once*.

### Proved (standard axioms; 3 new files; nothing upstream edited)

* `Mixed/UnifiedKappa.lean`: `UE.subR`, `UE.nodes_subR`, **`UE.val_hom`**, **`UE.val_subR`**,
  **`UE.realizes_hom`**, `sqK`, `rtK`, `kapNum` (untrusted), `kapRun2`, `kapRun`, **`kap_core`**,
  **`kapRun_ok`**, `sqfreeN`, `sqfreeQ`, `kapOf`, `kapCands`, `kapCandsLC` (untrusted),
  `uDecideKapRel`, `uDecideKapRel_ok`, **`uDecideKapRel_spec`**, `uDecideKapKE`,
  `uDecideKapKE_ok`, **`uDecideKapKE_spec`**.
* `Mixed/UnifiedHermiteS.lean`: `hermChain`, **`hermChain_ok`**, `HM.stepsS`, `HM.lcmQ`,
  `HM.numE`, `HM.hermPropS` (untrusted), `uDecideHS`, `uDecideHS_ok`, **`uDecideHS_spec`**.
* `Mixed/UnifiedQ4Gate.lean`: `ratPolesOK`, `onConstCurve`, `constRefuse` (untrusted gates).
* CLI (`CLI/Parse.lean`): three imports; `relPE`: `uDecideRelXEWK`, then `uDecideKapRel`; new
  `PE.constRefuse?`, `constRefuseText`; `refTextE`: the refusal before `q4`; `powP`:
  `uDecideKapKE` after `uDecideKEWK`, `uDecideHS` for `uDecideHQ`. `Main.lean`: one line (the
  refusal after `relText`). `--nocert` runs the same code; the proposals (`kapCands`,
  `kapCandsLC`, `kapNum`, `hermPropS`) enter only through `zeroNF` and `hermCheck`.

### Checked independently (`agents/a88/chk/check88r.py`, `check88k.py`, `check88h.py`, `check88e.py`; sympy)

1. The relation case (`check88r.py`, a79o's `checkRel` with check71's ansatz): on
   `θ̂² = (t² − t)/κ + x²`, `e_hat = c (log(θ̂ − x))′·2 + r` with `c` from the residue at `t = 1`,
   then `G = D(B) Â + B D(Â)/2 + c' G₀` has no solution: `θ/(x(t − 1))` for `κ = 2, 3` (`c = 1`);
   `θ/(t − 1)`, `xθ/(t − 1)`: the residue `c = x`, `x²` is not constant (N at once); the E control
   (remainder 0) solvable, `+ 1/θ` not.
2. The leading coefficient (`check88k.py`): `Â = A/2`, `W₀` on `Â/(3/2)`
   (`p = 1 + (x/6)t²`, norm `t⁴(x² − 24)/36`), the unit `θ̂ + t² + x/4` (norm `(x² − 24)/16`):
   `G = t, xt, 1/t` not solvable; each column solvable (control); the same for `3t⁴ + xt² + 2`.
3. Quadruple poles (`check88h.py`, a79o's `checkH`): the squared residue of the remainder is not
   constant for the three N vectors.
4. E vectors (`check88e.py`): `κ^{-1/2} log((θ − √κx)/(θ + √κx))` (`+ xθ`) differentiated and
   compared at three points (difference `< 10⁻¹⁶⁰`).

### Benchmarks (clone `rtb-a88`, 2056 vectors of main plus 16 new; two modes at a time)

Final binary, the machine shared with a86 and a87 (load 8 to 9), default with `--total` and
`--ref` with `--nocert` side by side. `bench.py 20`: ok 2072, wrong 0, timeout 0 (1145.4 s; slowest
11.59 s, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`, a vector of main). `--total`: ok 2072, wrong 0, timeout 0,
outside 0 (1249.0 s; slowest 10.60 s, a `∛(5e²ˣ + 2eˣ + 1)` vector of main). `--ref`: ok 2072,
wrong 0, timeout 0, outside 0 (587.1 s; slowest 8.75 s). `60 --nocert`: ok 2072, wrong 0,
timeout 0, outside 0 (540.8 s; slowest 8.82 s). Main's totals on its 2056 vectors (another
load): 954, 1050, 551, 498 s; the vectors over 7 s are main's (`∛(x²+1)eˣ`, `root(2x⁶+1, 6)`, the
`∛(5e²ˣ+2eˣ+1)` pair, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`, …). The slowest new vector:
`x√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴`, 4.9 s default, 4.6 s `--total`, 3.6 s `--ref`, 3.7 s `--nocert`.

### Left

1. `1/√(eˣ + 2 log x + x)` (and `1/√(eˣ + x log x)`, `1/√(e³ˣ + 2 log x + x)`): not attempted.
   `--ref`/`--nocert` run without end in `uDecideS` (`sample`: `prdePrimC`, `rdeStep`,
   `GPoly.mul`, `COps.algExt`: the Risch equation at level 2); default and `--total` "no answer"
   at 16 s. No gate added (the family has decided neighbours in the benchmark, e.g.
   `sqrt(exp(3*x)-exp(x)+log(x)^2)/(log(x)*(exp(x)-2))`).
2. Constant curves with irrational poles: refused, not decided. A route: the residue divisor
   split by the `ℚ`-basis of the residues (`√(6 ± √2)`, `√2`, `1` for the target), each
   coefficient divisor over a field of degree ≤ 4, would need the oracle's theorem for a
   divisor whose points are not all over one field.
3. Quintuple poles and heavier quadruple poles (`√(e⁴ˣ − eˣ + x²)/(eˣ − 2)⁴`): decided, 11 to
   12 s; the cost is now in the last checks and `relDHQ`; a step check in the Hermite reduction
   of the coefficient over `ℚ(x)[T]` (no normal forms) would remove it but needs the link between
   `TW` arithmetic and the semantics.
4. `exp(-x)/sqrt(2*exp(4*x)+x*exp(2*x)+3)`: no answer (the reading in `exp(−x)` is not offered to
   `uDecideKapKE`; `powL` would need it after `uDecideLauFWK`).
5. `kapRun` is generic: other routes whose proposals need `√κ` (the pole solvers `kxDecide…` of
   odd degree with a point `(c, √κ s)`, the branch deciders) can be wrapped the same way.

## Session 19 (a89: the exponential on top of the tower, `√κ` after the Laurent reading, Hermite steps as polynomial identities; 2026-12-02, clone `rtb-a89` at 889cf5d)

### Result

* **A root over `x`, `log x`, `eˣ` in a denominator** (session 18, "Left" 1):
  `1/√(eˣ + 2 log x + x)`, `1/√(e³ˣ + 2 log x + x)` are *not elementary* in the four modes (7 s
  and 9 s in `--ref` on an idle machine, 12–13 s with four runs side by side; main: no answer at
  16 s, `--ref`/`--nocert` no end), `1/√(eˣ + x log x)` in 0.3 s (default 0.5 s). Not by a new
  Risch solver: **the radicand is rewritten with its exponentials last**, so that the tower of
  the nodes puts `eˣ` on top. The parsed order puts `log x` on top: the radicand is then of
  degree 1 in `t = log x` over `ℚ(x)(eˣ)` and `kpDecideK`'s Risch equation over the logarithmic
  level runs without end (`prdePrimC`, `peOutC`, the relations `mrel` over products of
  denominators). With `eˣ` on top, `A = T + a₀` (`a₀ = 2 log x + x` not a square in
  `ℚ(x)(log x)`) is pole-free of odd degree and `keDecide` answers (`nontors_of_nonsquare`, the
  Risch equation over the exponential level). The cost of that Risch equation still grows fast
  with `a₀` (`log x`: 0.3 s, `x³ log x`: 1.3 s, `log x + x`: 6 s, `log x + x²`: 12 s,
  `log² x + x`: 23 s, `log x/x`, two powers of `eˣ`, `1/∛(eˣ + log x)`: no end), so the family is
  gated: the light inputs are decided, the others **refused at once in the four modes** (no answer
  in 50–130 ms).
* **`W₀` and the unit over two quadratic fields after the Laurent reading** (session 18, "Left"
  4): `exp(-x)/sqrt(2*exp(4*x)+x*exp(2*x)+3)` is *not elementary* (0.7 s; default 1.1 s; main:
  outside), and so are `x e⁻ˣ/…` and `e⁻ˣ/√(3e⁴ˣ + xe²ˣ + 2)`: `powL` offers the normalized form
  (`lauData`: `√(3T⁴ + xT² + 2) T⁻²`, `T = e⁻ˣ`) to a88's `uDecideKapKE`.
* **Quintuple poles and heavier quadruple poles** (session 18, "Left" 3): each Hermite step is
  checked as **one identity of polynomials in `T` over `ℚ[x]`**, the derivatives computed on the
  polynomials, linked to the semantics by a proved bridge (`bev_der`, `step_val`). 10.9 s → 3.2 s
  (`√(e³ˣ − eˣ + x²)/(eˣ − 2)⁵`; 4.3 s under load), 10.6 s → 2.9 s (`√(e⁴ˣ − eˣ + x²)/(eˣ − 2)⁴`),
  3.5 s → 1.5 s (a88's quadruple pole); `--ref`, the same machine.
* The odd-degree pole solvers and the branch deciders were probed with points over `ℚ(√2)`
  (`√(e³ˣ − eˣ + 2x²)/(x(eˣ − 1))`, `√(e³ˣ − e²ˣ + 2x²eˣ)/(x(eˣ − 1))`, the E vector
  `((3x−2)e²ˣ + 2 − x)/(√(e³ˣ − eˣ + 2x²)(e²ˣ − 1))` = `(1/√2)(log((θ − √2x)/(θ + √2x)))′`, its
  analogue in `e⁻ˣ`, `+ 1/θ`): all already decided on main (a88's `uDecideKapRel` in `relPE`, the
  squared residues); no wrapping was needed there.
* The sweep (`agents/a89/sweep/final_sweep.txt`: 102 square and cube roots over `eˣ`, `e³ˣ`,
  `x eˣ`, `log x`, `log(x + 1)`, with the numerators `1, x, eˣ, log x`; 30 s): 54 decided
  (*not elementary*, at most 9.8 s in `--ref`, 10 s in the default mode, all the slow ones of the
  form `eᵏˣ + c log x ± x`), 47 refused at once (no answer in 40 ms, all modes), `√(eˣ + log² x)`
  outside / no answer at once (0.4 to 0.8 s). With the swap route but without the gate, 32 of
  them gave no answer within 15–30 s in `--ref` (and more without the swap: every `1/√` and
  `1/∛` with `eˣ` written first).
* Not done: constant curves with irrational poles (see "Left").

### 1. The radicand rewritten (`UnifiedSwapXL.lean`)

`swapRun D n a a' e`: checks `root n a ∈ e.nodes`, `root n a' ∉ e.nodes`, the nodes of `a'` among
those of `e`, `root n a'` a node of `ê = e[root n a ↦ root n a']` (`UE.subR`), every node of `e`
`root n a` or a node of `ê`, and `a = a'` by `REL.zeroNF e (a − a')`; then `D ê`.
**`swap_core`**, **`swapRun_ok`** (`UOK D → UOK (swapRun D n a a')`, every `a'`): the same field,
`ρ' = ρ` with `ρ (root n a)` at the new node; `Realizes` by `UE.realizes_hom` with `φ = id` (the new
root: `ρ(root n a)ⁿ = ⟦a⟧ = ⟦a'⟧`), the value by `UE.val_subR`, `Gen` by the node inclusions.
No extension, no transcendence argument. The proposal `expLast` (untrusted) swaps the operands
of sums and products so that those with an exponential come last. `swapE D` (one root node, a
radicand with an exponential and a logarithm, `expLast a ≠ a`), `uDecideXLS = swapE uDecideTw`
(the library's own search: the same in `--nocert`), **`uDecideXLS_spec`**.

The gate (untrusted): `xlFamily` (one root node, its radicand a polynomial in `x`, `log x`,
`exp(k x)` read by `xltOf` with both — a logarithm of another polynomial or an inverse of a
polynomial in `x` marks it never light; the root in a denominator; no other denominator than
expressions in `x` and the root; the other nodes `exp(k x)`, `log x`), `xlLight` (a square root, `c xⁱ Tᵈ + α log x + β`, `d` odd,
`α ≠ 0`, `α, β ∈ ℚ[x]`, `deg β ≤ deg α + 1`, or `deg β ≤ deg α` with an exponential outside the
root), `xlRefuse` (in the family and not light), `uDecideXLG` (`uDecideXLS` on the light inputs),
**`uDecideXLG_spec`**. A light input already in the order `… + eˣ` is left to the routes of the
parsed order (`swapE` gives none): the benchmark's `(1/x+exp(x))/(2*sqrt(log(x)+exp(x)))`.

Hooked in `refTextE` after `q4`, before `direct` (`PE.xlRefuse?` first, then `uDecideXLG`); in
`Main.lean` (default and strict modes) the refusal after `constRefuseText` (`xlRefuseText`).

### 2. `uDecideKapKE` after the Laurent reading (`UnifiedKapLau.lean`)

`uDecideLauFKap b e`: `lauData` (a88's normalization `√a = √a' T^(m/2)`, `lau_core`), then
`uDecideKapKE`; **`uDecideLauFKap_spec`** (as `uDecideLauFWK_spec`). `powL`: last after
`uDecideLauFWK`; the first branch of `powL` (base `−b`, no normalization) gets `uDecideKapKE` after
`uDecideKEWK`.

### 3. Hermite steps as polynomial identities (`UnifiedHermiteP.lean`)

The cost of `uDecideHS` was the nonzero test `nzT` inside `nf4`'s inverses: the symbolic
derivative of `F = b√a/(T − c)ᵏ` brings the inverse of `(T − c)²ᵏ` and of the products of the
denominators (5.8 s of 10.9 s; `hermPropS` 1.4 s, the earlier routes the rest).

* `BP` = polynomials in `T` with coefficients in `ℚ[x]` (`List (CPoly ℚ)`), `badd`, `bmul`, `bsc`,
  `bneg`, `bder η` (`x′ = 1`, `T′ = η T`), `bzero`; the value `bev x T` and **`bev_add`**,
  **`bev_mul`**, **`bev_zero`**, **`bev_der`** (`(bev p)′ = bev (bder η p)` when
  `T′ = (P x η) T`, from `deriv_aeval_rat`).
* `cUE`, `bUE t`, `mkE t r N D = (N/D)·r` as expressions; **`val_bUE`**, `nodes_mkE`; `bOf t`:
  the radicand read exactly (no inverse), **`val_bOf`**.
* Nonzero factors (`Fac`): a polynomial in `x` (`P_ne_zero`), `T − c` with `c ≠ 0` (`T = c` would
  give `0 = T′ = η c`, `η ≠ 0`), any other polynomial by `zeroNF e (f f⁻¹ − 1)`; **`fac_ne`**,
  `facsOK_ne` (the product of the factors equal to the denominator as polynomials).
* **`step_alg`**: from `θ² = a`, `2θθ′ = a′`, `w v = u`, `w′v + wv′ = u′`, `v, D, D' ≠ 0` and
  `2 a v² D' N = D D' (2a (u′v − uv′) + u v a′) + 2 a v² D N'`:
  `(N/D) θ = (w θ)′ + (N'/D') θ` (the case `θ = 0` apart: everything vanishes).
  **`step_val`**: the same from `idOK` (that identity in `BP`, checked by `bzero`).
* `chainP D e t r A η`: the steps, then `D` on the last `(N/D)·r` (its nodes those of `e`), or
  *elementary* when the last numerator is `0`; **`chainP_spec`** (induction on the steps).
  `hermP D t r N₀ D₀ fs L`: `t = exp g` with `g` a polynomial (`η = g′` computed, not proposed),
  `r = √a`, `a` read by `bOf`, the factors of `D₀`, the link `e = (N₀/D₀) r` by `zeroNF` (no
  derivative), then `chainP`; **`hermP_ok`** (`UOK D → UOK (hermP D …)`, every proposal).
* `hpProp` (untrusted): `HM.stepsS` as in `hermPropS`, the coefficients over `ℚ(x)` cleared of
  their denominators (`tpToB`, `ndToB`), the factors `T − c` of the denominators split off
  (`facOf`: synthetic division). `uDecideHP b = hermP (relDHQ b)`, **`uDecideHP_spec`**. `powP`:
  `uDecideHP`, else `uDecideHS` (the certificate line names the one that answered).

### Proved (standard axioms; 3 new files; nothing upstream edited)

* `Mixed/UnifiedSwapXL.lean`: `hasExpN`, `hasLogN`, `expLast` (untrusted), `swapRun`,
  **`swap_core`**, **`swapRun_ok`**, `swapE`, **`swapE_ok`**, `uDecideTw_ok`, `uDecideXLS`,
  `uDecideXLS_ok`, **`uDecideXLS_spec`**; the gate `XLT`, `xltOf`, `onlyRoot`, `noExpOut`,
  `invArgs`, `xlFamily`, `xlLight`, `xlRefuse` (untrusted); `uDecideXLG`, `uDecideXLG_ok`,
  **`uDecideXLG_spec`**.
* `Mixed/UnifiedKapLau.lean`: `uDecideLauFKap`, **`uDecideLauFKap_spec`**, `uDecideLauFKap_ok`.
* `Mixed/UnifiedHermiteP.lean`: `HP.BP` and its operations, `HP.bev`, `HP.bev_add`, `bev_neg`,
  `bev_sc`, `bev_mul`, `bev_zero`, `bev_eq_of_zero`, `P_deriv`, **`HP.bev_der`**; `cUE`, `bUE`,
  `mkE`, `val_cUE`, **`val_bUE`**, `nodes_mkE`, `bOf`, **`val_bOf`**; `Fac`, `Fac.ok`, `prodF`,
  `facsOK`, **`fac_ne`**, `prodF_ne`, `facsOK_ne`; `HSt`, `idOK`, **`step_alg`**, `val_mkE`,
  **`step_val`**, `chainP`, **`chainP_spec`**, `hermP`, **`hermP_ok`**; `bdivLin`, `btrim`,
  `stripLin`, `facOf`, `linPowB`, `tpToB`, `ndToB`, `hpProp` (untrusted); `uDecideHP`,
  `uDecideHP_ok`, **`uDecideHP_spec`**.
* CLI (`CLI/Parse.lean`): three imports; `PE.xlRefuse?`, `xlRefuseText`; `refTextE`: the route
  `xlS` (refusal, then `uDecideXLG`) after `q4`; `powP`: `uDecideHP` before `uDecideHS`; `powL`:
  `uDecideKapKE` (base `−b`), `uDecideLauFKap` (after the normalization). `Main.lean`: one line
  (`xlRefuseText` after `constRefuseText`). `--nocert` runs the same code; the proposals
  (`expLast`, `hpProp`, the factors) enter only through `zeroNF`, the identities `idOK`/`facsOK`
  (computed by the checker on the polynomials) and the a88 checks.

### Checked independently (`agents/a89/chk/check89.py`; sympy)

1. The light family: `2 A y′ + A′ y = 2B` (`D = ∂x + (1/x)∂L + t∂t`) has no solution with
   `y = Σ_{i=−2..2} Σ_{j≤2} N_ij(x) Lʲ tⁱ/x⁴` for the six N vectors and `1/√(eˣ + 2 log x + x)`;
   the control `B = A′/2` (`(√A)′`) is solvable. By hand (in the script's docstring): for
   `deg_t B < deg_t A` (odd) the top and bottom coefficients force `y = 0`, and `A(0) = α log x + β`
   is not a square in `ℚ(x)(log x)`, so there is no logarithmic part: N.
2. The Laurent reading (a88's `check88k` columns with `T = e⁻ˣ`, `η = −1`): `G = T³, xT³` on
   `3T⁴ + xT² + 2` and `G = T³` on `2T⁴ + xT² + 3` not solvable with the columns of `W₀` (over
   `ℚ(√6)` on `Â/κ`) and of the unit; each column solvable (control).
3. Quintuple and quadruple poles (a79o's `checkH`): the squared residue of the remainder is not
   constant for the five N vectors.

### Benchmarks (clone `rtb-a89`, 2098 vectors of main plus 14 new; two modes at a time)

Final binary, the machine shared with a90 and a91; default with `--total`, then `--ref` with
`--nocert`, side by side. `bench.py 20`: ok 2112, wrong 0, timeout 0 (1061.8 s; slowest 8.80 s,
`√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`, a vector of main). `--total`: ok 2112, wrong 0, timeout 0, outside 0
(1160.7 s; slowest 8.97 s, the same). `--ref`: ok 2112, wrong 0, timeout 0, outside 0 (625.2 s;
slowest 8.69 s). `60 --nocert`: ok 2112, wrong 0, timeout 0, outside 0 (570.6 s; slowest 8.95 s).
Main's totals on its 2098 vectors (another load): 1031, 1125, 607, 543 s; the vectors over 8 s are
main's (`√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`, `∛(x²+1)eˣ`, the `∛(5e²ˣ+2eˣ+1)` pair). The 14 new vectors
take 0.27–3.1 s in `--ref`, 0.40–3.9 s in the default mode (slowest: the quintuple pole at
`eˣ = 3`). a88's quadruple poles: `√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴` 3.7 → 1.35 s (`--ref`), 5.3 → 2.2 s
(default); its E vector 0.5 s (`--ref`). The 52 vectors of the benchmark with a root, an
exponential and a logarithm were rerun in the four modes after the last change of the gate: 52
of 52.

### Left

1. **The cost of the Risch equation over two transcendentals** (`1/√(eˣ + log x + x²)`: 12 s;
   `log x/x`, `eˣ + e³ˣ + log x`, `eˣ/√(eˣ + 2 log x + x)`, cube roots: refused). By hand, for
   `B/√A` with `deg_t B < deg_t A` odd and no pole the equation `2Ay′ + A′y = 2B` has no solution
   at all (the top and bottom coefficients); a proved shortcut for that case (a degree lemma in
   `MTower` for the exponential level) would decide the whole pole-free family at once, without
   `prdeExpC`. The cost itself is in `peOutC`/`mrel` (products of denominators), upstream.
2. **Constant curves with irrational poles** (task 4): not attempted; still refused at once
   (`constRefuse`). The route remains a88's: the residue divisor split along a `ℚ`-basis of the
   residues, each coefficient divisor over a field of degree ≤ 4, which needs the oracle's
   theorem for a divisor whose points do not lie over one field.
3. The quintuple E vector `(θ/(eˣ − 2)⁴)′` gets no proposal from `HM.stepsS` (neither does
   `uDecideHS`), and `powL` then runs `sqrtPACands` for more than 40 s (as on main); not added.
4. The link `e = (N₀/D₀)√a` and the factors other than `T − c` still use `zeroNF`; with several
   distinct poles the remainder's factor `R` goes through `nzT` (`√(e³ˣ − eˣ + x²)/((eˣ − 2)⁵(eˣ + 1))`:
   5.4 s).

## Session 20 (a92: the degree lemma for the pole-free odd family, the Hermite link read exactly; 2026-12-02, clone `rtb-a92` at b473d5e)

### Result

* **The degree lemma** (session 19, "Left" 1): for `θ² = A(t)`, `t` an exponential on top of the
  tower, `A` squarefree of odd degree, `A(0)` not a constant times a square, and `B ≠ 0` with
  `deg_t B < deg_t A` (or `deg_t B = deg_t A` and `B(0) = 0`), the Risch equation
  `y′ + ½ (A′/A) y = B/A` of `∫ B θ/A` has no solution in `Fₘ(t)`: proved
  (`Differential.halfRde_no_sol`, then `MTower.halfRde_none`, `rdeOKFr_half_false`), and used in
  `keNeg`, which answers *not elementary* where `keDecide` would solve that equation (`prdeExpC`,
  `peOutC`, the products of denominators: 7–23 s or no end). No solver is run; the kernel of
  `z′ + ½ (a₀′/a₀) z = 0` (`prdeC` at the level below, cheap) is still computed.
  `1/√(eˣ + 2 log x + x)`: 7.4 s → 47 ms (`--ref`, the same in the four modes);
  `1/√(e³ˣ + 2 log x + x)`: 9.8 s → 48 ms. The refusals of `xlRefuse` that are now decided (all
  *not elementary*, 38–75 ms): `1/√(eˣ + log x + x²)`, `1/√(eˣ + log² x + x)`, `x/√(eˣ + log² x + x)`,
  `1/√(eˣ + log x/x)`, `1/√(eˣ·log x + x)`, and with `deg B = deg A`, `B(0) = 0`:
  `eˣ/√(eˣ + 2 log x + x)`, `eˣ/√(e³ˣ + 2 log x + x)`, `eˣ/√(eˣ + log x + x²)`; with two multiples
  of `x` (read as powers of `eˣ`): `1/√(log x + eˣ + e³ˣ)`. a89's sweep (102 inputs, `--ref`, 20 s):
  72 decided (a89's run: 54), 29 refused at once (a89: 43), no timeout (a89: 4 at 30 s:
  `1/√(eˣ + log(x+1))`, `x/√(eˣ + log(x+1))`, `eˣ/√(e³ˣ + 2 log x + x)`, now *not elementary* in
  0.07–0.09 s, and `1/∛(eˣ + log(x+1))`, now refused at once), slowest 1.26 s (a89: 9.8 s);
  `agents/a92/sweep_ref.out`.
* **The quintuple E vector** (session 19, "Left" 3): `(θ/(eˣ − 2)⁴)′` is *elementary* (0.45 s
  `--ref`; default 4.1 s, the antiderivative awaited as for a88's E vector; main: no answer, more
  than 40 s). Two causes: `hpProp`'s size gate (12 coefficients) is applied before the
  cancellation, and `SE.split` writes `1/(2θ(T − 2)⁵)` as `θ/(4(T − 2)¹⁰ A)` (13 coefficients);
  and the link `e = (N₀/D₀)√a` of `hermP` by `zeroNF` fails with `√a` in a denominator.
* **Several poles** (session 19, "Left" 4): `√(e³ˣ − eˣ + x²)/((eˣ − 2)⁵(eˣ + 1))`: 4.8 s → 4.5 s
  (`--ref`). The diagnosis of session 19 was wrong: profiled (`sample`, compiled), the time is
  in the untrusted proposal `hpProp` (1.6 s: `HM.stepsS`, the divisions by `T − c` over `ℚ(x)` in
  `cancelLin`) and in the decision of the remainder `relDHQ` (2.0 s: `uDecideSPAQ`, `uSPPDq`,
  `uSPPPq`); the link and the factor checks take 30 ms. The link and the radicand factor are now
  polynomial checks anyway (below); the two real costs are upstream of this session's files.
* **Constant curves with irrational poles** (session 19, "Left" 2): not decided; still refused at
  once (`constRefuse`). Tried: the a83 route with its gate removed (`uDecideE0G` of
  `quartProp` + `biratRun uDecideSHF`) on `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)`: no answer within 400 s
  (interpreter). The split of the residue divisor along the `ℚ`-basis of the residues needs the
  theorem of `superFrontPts` (`supPtsFrontH_specI`) restated for a divisor whose points lie over
  different number fields (one `NF M` and one `ι0 : NF M →+* Kc` today); not attempted.

### 1. The degree lemma (`KEDeg.lean`)

`K = F(t)`, `t′ = η t`, `e′ ≠ r η e` for `r > 0`, `e ≠ 0` (no new constants), every monic
irreducible `p ≠ t` normal. **`halfRde_no_sol`**: no `y ∈ K` with `y′ + ½(A′/A) y = B/A` under the
hypotheses above (`2A(0) e′ + A(0)′ e ≠ 0` for `e ≠ 0` is "`A(0)` not a constant times a square"):

* `halfRde_regularAt`: `y` is regular at every normal prime `p` (`rde_pole_bound_res` with the
  residue `ρ = ½` when `p ∣ A`, `0` otherwise; never a positive integer);
* `y tᵏ` is regular at `t` for `k` the negative part of `ord_t y`, so `y = N/tᵏ`
  (`exists_polynomial_of_regularAt`), and `2A(N′ − kηN) + A′N = 2Btᵏ` in `F[t]`;
* top coefficient, `b = deg N ≥ k`, `deg B < deg A + b − k`: `w = lc(A) lc(N)²`,
  `w′ = −(2(b − k) + deg A) η w`, an odd multiple (`hη` on `w⁻¹`); so `b ≤ k`, and `b < k` unless
  `deg B = deg A`;
* bottom coefficient, `j = ord_t N < k`: `w = A(0) N_j²`, `w′ = 2(k − j) η w`; so `j ≥ k`;
* `j = b = k`: the coefficient `k` gives `2A(0) N_k′ + A(0)′ N_k = 2B(0) = 0`: excluded.

In the tower (`MTower.halfRde_none`): `K = Fₘ⟮t⟯` as in `MTRdeEK` (`isFractionRing_adjoin_simple`,
`normal_exp`, `MixHyp.homX` with `−r`); `rdeOKFr_half_false`: the plain branch of `keDecideC` is
`false` (the kernel condition from `halfKer_complete` and the empty `find?`). `keNeg` (`k = 0`,
`l = 1`, `B ≠ 0`, the degrees, the kernel empty): `some false`; **`keNeg_correct`**:
`keDecideC … = some false` by the lemma, then `keDecideC_correct`.

### 2. The front ends (`UnifiedXLDeg.lean`)

`frontSqrtENeg` (= `frontSqrtE` with `keNeg`, exponential case only), **`frontSqrtENeg_sound`**,
`frontSqrtENeg_data`; `frontSqrtSumNeg` (`some false` only; **`frontSqrtSumNeg_sound`**: an
elementary `e₀ + e₁θ` has an elementary `e₁θ`, `kl_componentsW`); `frontSqrtAutoNeg`,
**`frontSqrtAutoNeg_sound`** (`SE.split_spec`, `theta_notMem`); `runSqrtNeg` (the tower of
`runSqrtTower`, `tower_core`), **`runSqrtNeg_spec`**; `uDecideNegS` (one square root),
`uDecideXLD` (gated by `xlFamily`: `uDecideNegS`, else `swapE uDecideNegS`), **`uDecideXLD_spec`**.
CLI: `PE.xlDeg?` (the parsed expression, else the reading of `exp(k b)` as powers of `exp(b)` as in
`powP`), `xlDegText`; `refTextE`: in `xlS`, before the refusal; `Main.lean`: `xlDegText` before
`xlRefuseText` (default and strict modes).

### 3. The Hermite link read exactly (`UnifiedHermiteP2.lean`)

`hpProp2`: `hpProp` with the gate after the cancellation (≤ 12 coefficients; ≤ 24 before),
the candidates deduplicated and `cancelLin2`/`stepsS2` (stop at the first failed division;
untrusted). `rdE t r A`: `e` read as `N/(Aʲ ∏ Dᵢ) · θᵇ` (`θ⁻¹ = θ/A`; sums with equal
denominators, or with `Aʲ = 1` and the denominators put on the list `ob` of polynomials that
must not vanish); **`rdE_val`**. `Fac.ok3`: a `gen` factor equal to `A` passes at once (nonzero
when `θ ≠ 0`); `chainP3`, **`chainP3_spec`** (the denominators nonzero only when `θ ≠ 0`; when
`θ = 0` every `(N/D)θ` is `0`). `hermP3`: the link is the identity `N D₀ = N₀ Aʲ ∏ Dᵢ` in `ℚ[x][T]`
(`ob` by `facsOK`, the `Dᵢ` and `D₀` by `facsOK3`); **`hermP3_ok`**. `uDecideHP2 b`: `hermP3`, else
`hermP`, on `hpProp2`; **`uDecideHP2_spec`**. `powP`: `uDecideHP2` in place of `uDecideHP` (its
proposals contain those of `hpProp`), then `uDecideHS`.

### Proved (standard axioms; 3 new files; nothing upstream edited)

* `Mixed/KEDeg.lean`: `Differential.phi_C_half`, **`halfRde_regularAt`**, **`halfRde_no_sol`**;
  **`MTower.halfRde_none`**, **`MTower.rdeOKFr_half_false`**, `keNeg`, **`MTower.keNeg_correct`**.
* `Mixed/UnifiedXLDeg.lean`: `frontSqrtENeg`, `frontSqrtENeg_data`, **`frontSqrtENeg_sound`**,
  `frontSqrtSumNeg`, `frontSqrtSumNeg_e1`, **`frontSqrtSumNeg_sound`**, `frontSqrtAutoNeg_split`,
  **`frontSqrtAutoNeg_sound`**; `Uni.runSqrtNeg`, **`runSqrtNeg_spec`**, `uDecideNegS`,
  `uDecideNegS_ok`, `uDecideXLD`, `uDecideXLD_ok`, **`uDecideXLD_spec`**.
* `Mixed/UnifiedHermiteP2.lean`: `HP.cancelLinGo`, `cancelLin2`, `stepsS2`, `hpProp2` (untrusted);
  `bprod`, `bpow`, `Rd`, `rdE`, `bev_one`, `bev_bprod`, `bev_bpow`, `prod_ne_zero_of`,
  **`rdE_val`**; `Fac.ok3`, `facsOK3`, `fac_ne3`, `prodF_ne3`, `facsOK3_ne`, `chainP3`,
  **`chainP3_spec`**, `hermP3`, **`hermP3_ok`**; `uDecideHP2`, `uDecideHP2_ok`,
  **`uDecideHP2_spec`**.
* CLI (`CLI/Parse.lean`): two imports; `PE.xlDeg?`, `xlDegText` (new hunk); `refTextE`: one line in
  `xlS`; `powP`: `uDecideHP2` for `uDecideHP` (and the certificate text). `Main.lean`: one line.
  `--nocert` runs the same code; the proposals (`expLast`, `hpProp2`, the candidates `cs`) enter
  only through `swapRun`'s `zeroNF`, `facsOK`/`facsOK3`, `idOK` and the identity of the link.

### Checked independently (`agents/a92/chk/check92.py`; sympy)

1. The degree lemma: the hypotheses (odd degree, squarefree over `ℚ(x, L)`, `A(0)` with a factor
   of odd multiplicity, the degree of `B`) and the ansatz `y = Σ_{i=-2..2} Σ_{j≤2} N_ij(x) Lʲ tⁱ/x⁴`:
   no solution for the 8 N vectors; the controls `B = A′/2` solvable.
2. The quintuple E vector: `f − (√a/(eˣ − 2)⁴)′ = 0` (sympy `simplify`).
3. Two poles (a79o's `checkH`): the squared residue of the remainder at `T = 2` is not constant.

### Benchmarks (clone `rtb-a92`, 2138 vectors of main plus 10 new; two modes at a time)

Final binary, the machine shared with a93 and a94 (load 7 to 9). `bench.py 20`: ok 2148, wrong 0,
timeout 0 (1180.8 s; slowest 10.13 s, a `∛(5e²ˣ + 2eˣ + 1)` vector of main). `--total`: ok 2148,
wrong 0, timeout 0, outside 0 (1292.0 s; slowest 9.51 s, the same family). `--ref` and
`60 --nocert`: running at hand-off (`/tmp/a92/b_ref.out`, `/tmp/a92/b_nocert.out` on the Mac).
Main's totals (another load): 1095, 1189, 661, 593 s. The new vectors: 0.07–0.11 s (the degree
lemma), 4.1 s (the quintuple E vector, default and `--total`; 0.45 s `--ref`), 6.7–6.9 s (two poles,
default/`--total` under load; 4.5 s `--ref`). a89's family vectors: 7–10 s → 0.08 s.

### Left

1. `1/√(eˣ + log² x)` (`A(0)` a square: the torsion branch, still refused), the cube roots
   `1/∛(eˣ + 2 log x + x)` (13 of the 29 refusals of the sweep: the same lemma for `θ³ = A`, with
   the residues `⅓, ⅔`, would decide them), even degree in `eˣ` (`e²ˣ + eˣ + log x`), and
   `eˣ/√(eˣ + 2 log x + x)`-like inputs with `B(0) ≠ 0` and `deg B = deg A` (a Risch equation in
   `Fₘ` for `N_k`, `n′ + (a_d′/(2a_d) + dη/2) n = b_d/a_d`, then the rest; not done).
2. Constant curves with irrational poles: see "Result".
3. Several poles: the proposal over `ℚ(x)` (a Laurent expansion at `T = c` would give the `bₖ`
   without the full fractions) and `relDHQ` on the remainder (upstream).
4. `keNeg` takes `k = 0` only (`B/(tᵏ A)` with `k > 0` needs the bottom coefficient as a Risch
   equation in `Fₘ`).

## Session 20 (a94, speed; 2026-12-02, clone `rtb-a94` at b473d5e)

### Result

No new decider; the same decisions, reached sooner. Four new files (standard axioms), two existing
files changed (`CLI/Parse.lean`, `RischTragerBronstein.lean`: imports). On the 2138 vectors,
`--ref` with full outputs saved for main and for the final binary: **no answer changes**; the
only differences of text are the names of the new functions in the certificates (67 vectors:
`tDecideXBCK → tDecideXBCKM` 20, `tDecideXLCK → tDecideXLCKM` 16, `tDecideXPCK → tDecideXPCKM`
10, `subTX → subTXG` 8, `trigDepK` with the new inner names 6, the five `TL.trigLinK` answers
now through `tDecideXBMKZ` 5, `tDecideXBMK → tDecideXBMKZ` 2); `--ref` total 658.8 s → 587.2 s
in that run.

| input | main | now |
|---|---|---|
| `exp(x*exp(x))*((1+x)*exp(x)*cos(x)-sin(x))` (a91's input) | `--ref` more than 100 s, `--nocert` more than 180 s (stopped) | E in 0.08 s (`trxH`, four modes; default 0.54 → 0.14 s) |
| `2*sin(x+exp(x))*sin(exp(x))+2*cos(x+2*exp(x))+cos(x+2*exp(x)+1)` and the 3 others of `TL.trigLinK` over `ℚ(i)(x)(eˣ)` | 6.0 to 6.3 s, every mode | 1.2 s |
| `x*cos(exp(x))*cos(x)+cos(exp(x)+1)*cos(x)+cos(exp(x)+2)*cos(x)` | 5.6 s | 2.5 s |
| `x*cos(exp(x))*cos(x)+x*cos(exp(x)+1)*cos(x)+x*cos(exp(x)+2)*cos(x)` | 7.4 s | 3.6 s |
| `x*exp(x)*cos(exp(x))+x*cos(exp(x)+1)+cos(exp(x)+2)/x` (and the `sin` one) | 2.9 s | 1.8 s |
| the `TL.trigLin` answers with merged arguments (`(2 sin(eˣ+x) cos(eˣ−x) − sin 2x − sin 2eˣ)/x + …`, …) | 1.5 to 3.7 s | 0.07 to 0.5 s |
| arcsines and arctangents through the tool's tower proposal (`3*exp(asin(3*x))/sqrt(1-9*x^2)`, `x*exp(asin(x^2))/sqrt(1-x^4)`, …, about 100 vectors) | `--ref` 0.3 to 1.9 s | 0.1 s to 1.2 s less each |

### Where the time went (target 1: the top 100 by the sum over the four modes)

The top 100 sum to 1350 s of the 3529 s of the four baselines. By cause:

1. **Low in the import graph (not touched, see "Left")**: the torsion oracles of `uDecideCH`
   (`√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` and four others: 5 vectors, 26.5 s of `--ref`), `NFK.modInvK` in
   `uDecideRPF` (the two `∛(5e²ˣ + 2eˣ + 1)` vectors), `CPoly.nullBasis` (`∛(x² + 1) eˣ`,
   `ibpDecide`), the certificate search `kumCertsT` (`root(2x⁶+1, 6)`, `∛(x³+x+1)`; inside the
   answering route also for `∛(x (x−1)²)/(x+1)` (`uDecideInv`: 5 s, the inner search of the
   reversed curve), `1/(1+∛(tan x))` (`tDecTanX`), `root(x²+x+2, 4)/x` (`uSwapDecide`)),
   `EllAlgo` in `uRun0` (`eˣ/(e³ˣ + sin x)` and five others), the front end of `uDecideLauM`.
   Each of these is the answering route itself, not a route failing before it.
2. **The class deciders of the sines and cosines** (`tDecideXBCK`, `tDecideXBMK`, the pair and
   multi routes, `trigLK`): `Tower.chZero` on the code of a character, compiled from its tree,
   asked again for the same pairs by `pairGate`, `pairU`, `pairK`, `clsCands2`, `multiRule`
   (profile of `x cos(eˣ) cos x + cos(eˣ + 1) cos x + cos(eˣ + 2) cos x`: 4 s of 5.6 s); and on
   inputs whose arguments satisfy an integer relation, these deciders on the expression as given
   (pairs, multi: 3 to 5 s) before `trigL`/`trigLK`, which answer after the linearization.
3. **The tool's tower proposal `towerPropU`** (arcsines, arccosines, arctangents with radicals:
   most of the `--ref` − `--nocert` difference of 66 s on 108 vectors): the basis of up to 600
   products evaluated at 470+ points by `evDM` on each product tree (every factor, and the
   modular inverse of every denominator, again for every product), and the proposal computed
   twice (`rtDecidePR` in `direct` and in `twr`).
4. **The default and `--total` modes' wait for an antiderivative**: 41 vectors are answered
   *elementary* by the reference decision in 0.03 to 1.2 s and wait 4 s (`msE`) for the full
   computation (145 s of the default total, 121 s of `--total`). Run alone (`--no-limit`), the
   full computation takes 3.5 to 13 s on 13 of them and more than 30 s on 22. The profiles are
   the work that produces the antiderivative, not routes failing before it: `kumAuto`/`kumCertsT`
   on the binomials `x⁻¹(3 − x²)^{8/5}`, `hypMobFront` (`superLogDecide`, torsion) on the real
   quartics and sextics `(−5x² − 6x − 3)/((2x + 1)√(−x⁴ − …))`, `GenAnti.gCheck` of
   `towerAnti` on `x 2ˣ sin x` (6.5 s), `GPoly.hermiteLoop` on `log(cos x)/cos² x`,
   `supPtsFrontC` on the Möbius radicals, `lam2Decide` on the `2ˣ, 3ˣ` quotients. Only the
   policy (`msE`) would shorten them; not changed (a81: from 2 s, 15 more vectors lose their
   antiderivative).
5. 77 vectors answered at 1.0 s by the certified antiderivative alone (`msH`): with
   `RTB_MSH=300` they save 18 s in the default mode, with one output changed
   (`log(log(log x))/(x log x)`: the antiderivative of `towerText` instead of the full one, both
   certified). Not changed.
6. The `--ref` input of a91 (target 3): `tsub` (`subTX`, `u = tan(x/2)` after the change of
   variable `u = x`) ran `exDecide`, whose linear system (`EXS.sysRows`, untrusted) multiplies
   every column by the product of the nine distinct denominators of the columns (2 to 15 terms
   each, `(1 + u²)ᵏ` written out): tens of millions of products.

### What was built

* `Mixed/UnifiedExGate.lean` (new; target 3): `EXS.sysCost` (the products of terms that
  `sysRows` would form, capped), `EXS.candsG` (`cands` with no proposal when that number exceeds
  `exBound = 400000`), `exDecideG`, **`exDecideG_spec`** (the proof of `exDecide_spec`: every
  proposal is checked by `exCheck`), `chainUG`, **`chainUG_ok`**, `subDTG`, **`subDTG_ok`**,
  `subTXG`, **`subTXG_spec`** (the statement of `subTX_spec`). `tsub` runs `subTXG`: on a91's
  input it gives no answer at once and `trx` (`trxH`) answers *elementary* in 0.08 s. The eight
  vectors answered by `subTX` are answered alike (their systems are tiny).
* `Mixed/UnifiedTrigMerge.lean` (new, a gate, no theorem): `TL.linMerges bs e`: the plan of
  `TL.linPlan` (after `normDep` as `trigLin` does) uses a relation between the arguments (two
  terms of vectors other than `±β` on one argument, a vector other than `±eⱼ` on the old argument
  `j`, a nonzero vector with the zero form). `refTextE`: `trigME` (`trigL`, then `trigLK`, on
  such inputs) after `trigXLn`, before `trigPU` (the class deciders on the expression as given).
  Placed before `trigN` in a first version, it took 7 vectors answered by `tDecideXPP`/
  `tDecideXBC2` (`sin x sin x² sin(x² + x)`) into the function semantics: moved after `trigXLn`,
  where no answer or certificate changes.
* `Mixed/UnifiedMultiExpZ.lean` (new; target 2): `zeroSyn` (`0`, a product with a factor zero, a
  sum of zeros, the opposite of a zero), **`zeroSyn_val`**, `nzT`, **`sum_filter_nzT`** (the sum
  of the terms is that of the terms kept); `xbMultiForKZ`: `xbMultiForK` with the groups of
  coefficient syntactically zero dropped before the class rule (the bridge: the list keeps its
  invariant, its distinct monomials and its sum — three `have`s replace `grpXB_spec` in the proof,
  the rest is the proof of `xbMultiForK_spec`) and the tests of the characters read from tables
  (`memoGet1_fun`, `memoGet2_fun` turn them back into the tests); **`xbMultiForKZ_spec`**,
  `xbMultiKZ_ok`, **`tDecideXBMKZ_spec`**, **`tDecideXBMKZ_tok`**. Used by `trigLK` (the
  padding `0 · cos bⱼ` of the unused old arguments gives two groups of coefficient zero each:
  on the four vectors, 4 of the 8 groups, each decided by `Tower.decide3` and paired with every
  other) and by the multi routes (`multiKT`, `depMultiKT`).
* `Mixed/UnifiedClassMemo.lean` (new): `memoTab1`, `memoTab2`, `memoGet1`, `memoGet2` (a table
  of suspended tests for the characters of the terms, built where the finder is called),
  **`memoGet1_eq`**, **`memoGet2_eq`**, `memoGet1_fun`, `memoGet2_fun`; `memoF F` (the finder with
  the three tests read from the tables), **`memoF_ok`** (`FindOK F → FindOK (memoF F)`);
  `xpClassM`, `xlClassM`, `xbClassM` (`memoF classFind`), **`xpClassM_ok`**, **`xlClassM_ok`**,
  **`xbClassM_ok`**, `tDecideXPCKM`, `tDecideXLCKM`, `tDecideXBCKM`, **`tDecideXPCKM_tok`**,
  **`tDecideXLCKM_tok`**, **`tDecideXBCKM_tok`**. Used by `pairT`, `depPairT` and `trigLK`.
* `CLI/Parse.lean`:
  - `basisDM`, `mulDM` (a94): the values of `evDM` on the basis of `towerProp` and `towerAnti` at
    a point, each factor evaluated once and the products folded as the basis is (the same
    arithmetic, the same failures within the first 600 elements: the same rows, the same
    proposal); `twP` (a `Thunk`): `towerPropU p 470` computed at most once in `refTextE`;
  - `tsub`: `subTXG`; `trigME` in the chain; `pairT`, `depPairT`, `multiKT`, `depMultiKT`,
    `trigLK`: the deciders above, the certificates naming them.

`--nocert` uses no proposal of the tool here: `twP` is under `cert` as before; the gate of
`exDecideG` and `linMerges` choose routes, they propose nothing.

### Target 4 (the slowest vectors): not touched

The costs found by a81 are in verified code low in the import graph. Dependants in the closure
of `CLI/Parse.lean` (1751 modules): `Computable/NullSpace.lean` (`CPoly.nullBasis`) 1154,
`Algebraic/NullSearch.lean` 920, `Algebraic/SupRedOrder.lean` 756, `Computable/NFK.lean`
(`NFK.modInvK`) 455, `Mixed/KumSearch.lean` (`kumCertsT`) 182. With at most three `lean`
processes on a shared Mac the first four are hours of rebuild each, and the statements must
stay: an incremental echelon form for `nullBasis` needs a proof that it equals the current one
(a `csimp` lemma in the same file), not a local change; the torsion oracle over `ZMod p` is used
through Mathlib's instances in generic code. No gain was clear enough for that cost in this
session. They remain the slowest vectors (8.4 to 8.7 s).

### Benchmarks (clone `rtb-a94`, final binary beside main's b473d5e binary, the same mode side by side, one mode at a time, machine load 5 to 8 from the other agents)

| mode | final | main (same load) | main (brief, no load) |
|---|---|---|---|
| `bench.py 20` | ok 2138, wrong 0, timeout 0, **1015.6 s**, slowest 10.41 s; complete certified answers 1620 | 1172.9 s, slowest 9.26 s; 1618 | 1095 s |
| `--total` | ok 2138, wrong 0, timeout 0, outside 0, **1124.6 s**, slowest 10.59 s; 1670 | 1277.4 s, slowest 9.98 s; 1668 | 1189 s |
| `--ref` | ok 2138, wrong 0, timeout 0, outside 0, **597.0 s**, slowest 8.53 s | 668.7 s, slowest 8.72 s | 661 s |
| `60 --nocert` | ok 2138, wrong 0, timeout 0, outside 0, **555.3 s**, slowest 9.63 s | 604.8 s, slowest 9.39 s | 593 s |

The slowest vectors are those of target 4, unchanged (the differences are the load: run one after
the other after the benchmarks, `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/…` takes 8.4 to 8.7 s with both
binaries, three times each, default and `--total`). The default modes gain two complete certified
answers: the antiderivative search `towerAnti` uses `basisDM` too, and two full answers now come
within the limits. Some vectors answered at 1.0 s by `towerText` (`msH`) are now answered by the
full computation before 1 s (`sin x/√(1 + cos² x)` 1.23 → 0.58 s, `√3/(4e x² + e)` 2.2 → 0.25 s):
the same decision, the full answer's text.

### Left

1. Target 4, as above.
2. The default modes' 4 s wait on 41 vectors (policy `msE`) and the 1 s wait on 77 (`msH`).
3. `pairU` and the term decisions `decTB2` still take about 1 s on the three-term classes
   (`x cos(eˣ) cos x + …`); `classFind` computes `l.map fun s ↦ (s, dT s)` four times (the
   compiler may share it; not checked).
4. `uDecideInv`'s inner search on `∛(x (x−1)²)/(x+1)` (5 s of 6.7): tried first on radicands
   with factors of different multiplicities; no gain (the time is in the answering route), withdrawn.

## Session 21 (a95, pseudo-elliptic; 2026-12-03, clone `rtb-a95` at b890947)

### Result

The slowest elementary vector of the suite,
`(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1))` (8.1 s in the four modes, decided by the
relation branch `uDecideRPF` → `kyDecideRC3F`, no antiderivative: the default mode gave up
looking after 8 s), is now answered *elementary* **with a certified antiderivative** in 20 ms
(default, `--total`) and 33 ms (`--ref`, `--nocert`):

    sum over the roots a of -1 + a^3 of (3/2)/(3*a^2) * log(((1)/(1 + u))*y - a)
    in real form: (1/2)*log(y - (1 + u)) + (-1/4)*log(y^2 + y*(1 + u) + (1 + u)^2)
                  + (1/2)*sqrt(3)*atan(sqrt(3)*(1 + u)/(2*y + (1 + u)))
    (u = exp(x), y^3 = 1 + 2u + 5u^2; y - p is a unit, p = 1 + u, y^3 - p^3 = -u (u - 1)^2)

the antiderivative Mathematica finds by its pseudo-elliptic pattern. One new file (standard
axioms), four existing files changed (`CLI/Parse.lean`, `Main.lean`, `RischTragerBronstein.lean`,
`tests/integrals.txt`); 27 new vectors (20 E with their antiderivatives, 7 N controls).

### The pattern

On `yⁿ = B(x)` take `p ∈ ℚ[x]` with `N = B − pⁿ` vanishing only at the poles of the integrand
(and at `t = 0` over `t = eˣ`, from `dx = dt/t`). Then `∏_{aⁿ=1}(y − a p) = N`: the conjugates of
`y − p` are units supported on the poles. With `W = p N′ − n N p′` and `m_k = ∑_a c(a) a^k`,

  `∑_{aⁿ=1} c(a) (y − a p)′/(y − a p) = m₀ N′/(n N) + ∑_{j=1}^{n−1} m_{n−j} p^{n−1−j} W/(n B N) yʲ`.

So an integrand `∑ⱼ Rⱼ yʲ` whose components `j ≥ 1` are constant multiples of
`Gⱼ = p^{n−1−j} W/(n B N)` is elementary; with `m₀ = 0`, `c(a) = (1/n)∑_k m_k a^{−k}`, `U = y/p`:

  `∫ = ∫ R₀ + ∑_{aⁿ=1} R(a)/(n a^{n−1}) log(U − a)`, `R(a) = ∑_{k≥1} m_k a^{n−1−k}`

(`log p` drops out because `∑_a c(a) = m₀ = 0`): exactly the "sum over the roots" term that
`antiCheckR` checks (`P = aⁿ − 1` squarefree, `deg R < n`).

**Finding `p`** (`PS.findP`, untrusted): the rational poles `α` of the components `j ≥ 1` where
`B(α)` is a nonzero rational `n`-th power `βⁿ` (both signs for an even `n`); for each degree
`d ≤ ⌈deg B/n⌉ + 1` and each vector of orders `k_α ≥ 1` with `∑ k_α = max(deg B, n d) − k_∞`
(`k_∞ > 0` only when `n d = deg B` and the leading coefficient is an `n`-th power), the Hermite
conditions `p ≡ B^{1/n} mod (x − α)^{k_α}` (the branch series by Miller's recurrence,
`PS.rootSeries`) and at infinity are solved over `ℚ` (`KX.solveLin`); the first `p` whose ratios
`Rⱼ/Gⱼ` are constants (`PS.moments`) is taken. `R₀` is integrated as a rational function
(`KX.ratCandL`). At most four poles, `∑ k_α ≤ 12`, `deg B ≤ 8`, `n ≤ 6`.

The real form printed beside the checked candidate combines the conjugate logarithms: the real
roots `±1` give `log(y ∓ p)`; a pair `ζ, ζ̄ = e^{±iθ}` gives
`Re c · log(y² − 2 cos θ y p + p²) + 2 Im c · atan(sin θ p/(y − cos θ p))` (with `√3` for
`n = 3, 6`, `i`-free for `n = 4`). It is a display: equal to the checked candidate up to a constant
on the branches where the logarithms are real; it was checked independently (sympy, below).

### What was built

* `Mixed/UnifiedPseudoEll.lean` (new):
  - `PS.taylorAt`, `PS.rootSeries`, `PS.branches`, `PS.comps`, `PS.rowsAt`, `PS.rowsInf`,
    `PS.gComp`, `PS.moments`, `PS.polePts`, `PS.findP`, **`PS.pseudoCand n B t : Option KAntiR`**,
    `PS.pseudoData` (the data `(p, [m₁, …, m_{n−1}])` for the display). Untrusted.
  - `antiCN cand n p t := (cand n p t).bind fun A ↦ certRN (.antiR A) n p t`;
    **`rawSoundN_antiCN cand : RawSoundN (antiCN cand)`** (any generator; `rawSoundN_cert`).
  - `Uni.uDecidePC cand e` (one radical of a polynomial, `Prep.rad`), **`Uni.uDecidePC_spec`**
    (the shape of `uDecideS_spec`; answers *elementary* only);
  - `Uni.uDecidePCE cand e := uDecideE0G (uDecidePC cand) e` (`g(eˣ)` as `g(v)/v`),
    **`Uni.uDecidePCE_spec`** (from `uDecideE0G_spec`).
* `CLI/Parse.lean`: one block of route definitions before `refTextE` (`eeToPEr`, `pseudoGen` =
  `PS.pseudoCand`, then `conicCand` for `n ≥ 3`; `cosQ`, `sinQ`, `cTerm`, `pseudoRealStr`;
  **`pseudoAnti`**: over `x` the candidate checked by `checkCand` (`antiCheckR_elementary`), over
  `T = eˣ` (`exp(kx)` read `exp(x)^k`, the guards of `radTAnti`) the candidate for `q(u)/u`
  checked by `gCheck` in `ℚ(x)(T)(y)` (`rad1_elementary`); `pseudoText`; **`pseudoRef`**:
  `Uni.uDecidePC pseudoGen` on `p.toUE`, or over `exp(kx)` the reading of `powP` with base `x`
  then `Uni.uDecidePCE PS.pseudoCand`, the antiderivative of `pseudoAnti` (or `paramAnti`) printed
  beside the decision), and a separate 5-line hook in `refTextE` right after `asnTXText`.
* `Main.lean`: `pseudoText` before `relText` in the default and strict modes.
* `--nocert`: the candidate is computed by the library and checked by the proved checker
  (`certRN (.antiR A)`; the displayed antiderivative by `gCheck`/`antiCheckR`): no unverified
  datum is trusted.

### Timings (Mac mini, final binary)

| input | before (b890947) | now |
|---|---|---|
| `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1))` | E, 8.1 s in all modes, no antiderivative | E with antiderivative, 0.02 s (default, `--total`), 0.03 s (`--ref`, `--nocert`) |
| its twin `… + ∛(5e²ˣ+2eˣ+1)` (N) | 8.1 s | unchanged (8.1 s; `∛(5e²ˣ+2eˣ+1)` alone takes more than 60 s in `--ref`, so the split `f + g` does not help) |
| 13 of the 20 new E vectors (`∛`, `root(·,4)`, `root(·,6)` over `x` and `eˣ`) | no answer within 16 s (default), more than 25 s (`--ref`) | 0.01 to 0.2 s, four modes |
| `(x+1)(2−x)/(3x∛(x³+4x²+3x+1)²)`, `(2−x)/(3x∛(…))` | 4.0 s (default, the decision without antiderivative), 0.6 to 0.9 s (`--ref`) | 0.015 s / 0.03 s, with antiderivative |
| `(1−3x²)/(2x√(x⁴+2x²+x+1))` and the `(x−1)` one | 1.2 / 2.9 s (default) | 0.015 / 0.02 s |
| `∛(x (x−1)²)/(x+1)` | 0.23 s default, 6.7 s `--ref` | unchanged (see Left) |
| `∛(x²+1) eˣ` (N) | 8.0 s default, 8.2 s `--ref`/`--nocert` | unchanged (not touched: the gate stops at once, `bareX`) |
| `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` (N) | 8.4 to 8.6 s | unchanged (no pole with a rational square root of `B`) |

### Benchmarks (final binary, clone `rtb-a95`, 2201 vectors = 2174 + 27 new; two modes at a time)

| mode | result | total | the 2174 old vectors | main (brief) | a94's run of main |
|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2201, wrong 0, timeout 0 | 985.5 s (slowest 8.90 s, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`) | 979.9 s | 974 s | 1015.6 s |
| `--total` | ok 2201, wrong 0, timeout 0, outside 0 | 1077.7 s (slowest 9.17 s, the same) | 1072.2 s | 1056 s | 1124.6 s |
| `--ref` | ok 2201, wrong 0, timeout 0, outside 0 | 597.7 s (slowest 8.55 s, the same) | 592.1 s | 601 s | 597.0 s |
| `--nocert` (`bench.py 60`) | ok 2201, wrong 0, timeout 0, outside 0 | 554.3 s (slowest 8.57 s, the same) | 548.7 s | 555 s | 555.3 s |

The 27 new vectors take 5.5 s per mode in all (the slowest: the N control
`(1−3e²ˣ)/(2√(e⁴ˣ+2e²ˣ+eˣ+2))`, 0.9 s). Per vector against a94's outputs of main, no vector is
slower by more than 0.25 s in any mode, no answer changed; the differences of the totals of the
old vectors (default +6 s, `--total` +16 s against the brief's figures, −36 s and −52 s against
a94's run) are the load of the shared Mac. `--ref`/`--nocert` count 1161 complete certified
answers (1095 before): the pseudo-elliptic route prints its checked antiderivative there too.

Existing vectors now answered by the new route (answers unchanged, the antiderivative printed as
the checked sum over `aⁿ = 1` with its real form instead of the earlier form, in the default and
`--total` modes; `--ref`/`--nocert` name `uDecidePC`/`uDecidePCE`): `1/(x√(x+1))`,
`1/(x√(x²+1))`, `1/√(eˣ+1)`, `1/(x√(x⁴+1))`, `1/(x√(x³+1))` (twice), `1/(x∛(x²+1))`,
`1/(x root(x³+1, 4))`, `1/(x√(x⁶+1))`, two rationalised forms of `1/(x√(x³+1))`,
`1/(x√(x⁴+1))`, and the target (`p = 1`, `N = xᵏ`: the classical cases).

The near-limit vectors (not touched; the gate of the new route stops at once on them):

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| `∛(x²+1) eˣ` (N) | 8.49 s | 8.54 s | 8.37 s | 8.32 s |
| `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` (N) | 8.90 s | 9.17 s | 8.55 s | 8.57 s |
| the twin `… + ∛(5e²ˣ+2eˣ+1)` (N) | 8.87 s | 8.56 s | 8.23 s | 8.29 s |

### Checks

* `#print axioms` of `Uni.uDecidePC_spec`, `Uni.uDecidePCE_spec`,
  `Curves.MT.Front.rawSoundN_antiCN`: `[propext, Classical.choice, Quot.sound]`.
* sympy (workstation, 60 digits, six rational points): the derivative of every printed real form
  minus the integrand is 0 for the 20 new E vectors and the old one; the certified root-sum forms
  (summed numerically over the complex roots of `P`) agree to 1e-65.

### Left

* `∛(x (x−1)²)/(x+1)` in `--ref` (6.7 s, `uDecideInv`): its default antiderivative
  (`conicCand` on the curve `y³ = x (x−1)²` with `u = y/(x−1)`, `antiCheckR`) cannot be reused
  through `certRN`, which needs a squarefree radicand (the realization `kumC`); `uAuto` reads
  `x (x−1)²` as `.rad` (two factors of different multiplicities, not `c qᵏ`). A route would need a
  `Prep` for `p = ∏ qᵢ^{eᵢ}` (the cover `u = y/(x−1)` as in `twoParam`) with its soundness
  proof, or `uDecideInv` with a generic decider.
* The N controls over `eˣ` with a cube root stay slow (8 to 9 s: the relation branch decides
  them), so none was added; the N controls added are over `x` and the square root over `eˣ`
  (0.3 to 0.9 s).
* `p` only from rational poles with rational branches; poles at the roots of an irreducible
  quadratic, and an exact part `fⱼ yʲ` added to the components (`Rⱼ = mⱼ Gⱼ + (fⱼ yʲ)′`), are not
  searched (the candidate would need `solveDEk` with a rational `G`).

## Session 22 (a96: constant curves with irrational poles, one residue component at a time; 2026-12-03, clone `rtb-a96` at 4dab200)

### Result

* **Constant curves with irrational poles** (session 17 "Left" 4, session 18 "Left" 2, session 20
  "Result"): `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)`, `…/(e³ˣ − 1)`, `√(e⁴ˣ − eˣ + 1)/(e²ˣ − 2)` and the quintic
  `√(e⁵ˣ + eˣ + 1)/(e²ˣ − 2)` are *not elementary* in the four modes (0.45 to 2.7 s; main: *no
  answer … refused at once* by `constRefuse`), and so are 15 more of the family (19 new N
  vectors, all at most 3.0 s, below). Not by restating the oracle for points over several fields:
  **the statement stays over one field (the field of all the poles, degree ≤ 8, built fast and
  checked), and each residue component is tested over the subfield of its own points** (degree ≤
  4 in the examples), through a new torsion oracle that is sound by descent; and **a negative
  answer needs one non-torsion component only** (`superLogN`), so the components are tried in
  turn and the first one of infinite order ends the run.
* Still *no answer* (fail fast, 0.1 to 0.9 s; main: refused in 25 ms): `…/(e²ˣ + 1)`,
  `…/(e²ˣ − 3)`, `…/(e²ˣ + 2)`, `…/(e²ˣ − 5)` (the field of all the poles has degree 16: the
  points above `v = 0` need `√2`, those above `v² = −1` need `ℚ(i, √(3 ± i))`), `…/(e⁴ˣ − 2)`
  (degree ≥ 32). Measured with the cap raised to 16 on `…/(e²ˣ + 1)`: field 6.0 s, then 6.1 s in
  `supPtsN` (`irredQ` of the octic-squared 1.7 s, `compData` 1.4 s twice, `subField` 2.3 s): a
  correct *not elementary*, 12 s in all; left at cap 8.

### 1. One component suffices (`ConstPiece.lean`, section `LogN`/`FrontN`)

`superLogDecide` answers `some false` only after `torsJ` is `some _` for **every** component
(`any isNone → none` first), and `torsJ` is evaluated twice per component. The negative branch of
`superLogDecide_spec` uses one component: `abel_component` gives `N Γⱼ` principal over `F` for
each `j` when the integral is elementary. So:

* `TorsNegSpec f n tors` (the second half of `TorsSpecN`);
* `superLogN n ζ tors a b G js := js.any (torsJ … j = some none)`; **`superLogN_sound`** (the
  first branch of `superLogDecide_spec`: `super_lift`, `abel_component`, the oracle);
* `superFrontN` (`superFront` with `superLogN`), **`superFrontN_sound`** (the proof of
  `superFront_spec`: the Hermite decomposition `hdecomp`, `hasElementaryIntegralIn_ratKc`, then
  `sub_in`); `superFrontNF` (the data of `compData` computed once, as `superFrontF`;
  `superFrontNF_eq`: without it the first run took 220 s, `frontDat` recomputing the Hermite
  system at every residue); `superFrontPtsN`, **`superFrontPtsN_sound`**.

### 2. The oracle over a subfield (`torsSubN`, **`torsSubN_spec`**)

For the list `l` of a component over `K = ℚ[θ]/(M)`: the points of positive multiplicity `lf`;
`PF.subField` (untrusted) proposes `M₁` (integral, primitive), `δ ∈ K` and the coordinates of the
points in the powers of `δ`; checked: `irredQ M₁`, `M₁(δ) = 0` (`evalQK`), `lf` equal to the images
of the proposed points `l₁` (in order), the pairs of `l₁` distinct, `liftK f` squarefree over
`ℚ[δ]/(M₁)` and `gcd(n, deg) = 1`; then `torsOracleH` over `ℚ[δ]/(M₁)` with the primes of
`PF.hintT`; only its `some none` is passed on. Proof: `N Γ` principal over `K` (in the list form
`PLm`: `plm_of_principal`) ⇒ the points of multiplicity 0 dropped (`plm_filter`,
`sum_filter_mult`) ⇒ the list is the image of `l₁` under `e = emb M₁ M δ` (`emb_apply`,
`emb_liftK`) ⇒ principal over `ℚ[δ]/(M₁)` (`plm_descend`: `principalMulN_descend` through the
indexed form `plm_iff_get`) ⇒ contradiction with `torsOracleH_spec` (`gammaL_get`: the list is its
own `gammaL`; injectivity from `Nodup`).

`PF.hintT` (untrusted): Cantor's orders at the first 12 good primes below 400 of `M₁` with order
≤ 400 (the primes walked one at a time: `Cantor.hint` filtered all 78 primes below 400 for
`goodPrime` first, 2.4 s on a rational component), the pair minimizing
`m_p² + m_q² + 16 t²`, `t = gcd(m_p p^(m_p+m_q), m_q q^(m_p+m_q))` (the smallest `t` alone chose
`(26, 271)` at `(7, 73)` on `√(e⁵ˣ − eˣ + 2)/(e²ˣ − 2)`: 12 s in the test of `271 Γ̄` modulo 73;
now 2.0 s).

### 3. Over the field of the poles (`supPtsN`, **`supPtsN_sound`**; the wrappers)

`supPtsN M f A D rts ods B np maxOrd`: `irredQ M`; the basis adapted to the residues
(`PF.residuesR` with the proposed roots, `adaptBasis`, `coordsOf`); `superFrontPtsN` with
`ζ = −1`, `torsSubN`, the proposed roots and ordinates (`PF.nthL`: a proposed `b` with
`b² = f(α)` — `superFrontPts` applies `nthF` to the value `f(α)`, not to `α`), all components in
index order. Soundness as `supPtsFrontH_specI`. Then `kumSupPtsN` (**`kumSupPtsN_spec`** by
`kum_transfer`), `certRNP` (odd degree only; **`rawSoundN_certP`**), `Uni.uDecideSHN`
(**`uDecideSHN_spec`**, `Prep.run_spec`), `Uni.uDecideQ4N` (a83's cubic model without the gate
`q4FieldOK`; **`uDecideQ4N_spec`** by `biratRun_spec`), `Uni.uDecideCN = uDecideE0G (uDecideQ4N
orElse uDecideSHN)`, **`uDecideCN_spec`**. Every answer is `some false`.

`PF.buildField cap f D` (untrusted): the part `S` of `D` prime to `f` factored over `ℚ`
(Zassenhaus); a factor of degree more than `cap/2` refuses at once (`…/(e⁴ˣ − 2)`: 11 s → 0.1 s);
for each factor, its roots over the current field `ℚ[θ]/(M)` from the factors of its norm
(Trager; linear factors give roots, else a root of the least factor is adjoined: `M′` the factor
of the norm, `θ` recovered in `ℚ[γ]/(M′)` as the root of `gcd(M(y), h(γ − s y, y))`, every tracked
element mapped); then a square root of `f` at each root, the same way. The irreducibility proof
of the current field is carried in the state (`St.hM`): with `irredQ` called at every recursion
(as `withNF` did first) the field of degree 8 took 2.5 s and the one of degree 16 43 s; now
0.5 s and 6 s. Compared with the library's `extField`/`poleField` (14 s for the field of degree
8, the norms of the whole denominator, degree 48, factored at each step) and `nfRoots` (14 s).

Where the time goes on `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)` (1.6 s in `rtb`): field 0.5 s, `irredQ` of the
octic 84 ms, `compData` 0.34 s (twice: once untrusted for the basis), the first component (over
`ℚ(√2, √(6 + √2))`, degree 4) 1.1 s of which the hint 0.8 s.

### Proved (standard axioms; 2 new files; nothing upstream edited)

* `Mixed/ConstPiece.lean`: `Sup.TorsNegSpec`, `superLogN`, **`superLogN_sound`**, `superFrontN`,
  `superFrontNF`, `superFrontNF_eq`, `superFrontPtsN`, **`superFrontN_sound`**,
  **`superFrontPtsN_sound`**; `PLm`, `plm_of_principal`, `sum_filter_mult`, `plm_filter`,
  `plm_iff_get`, `gammaL_get`, `plm_descend`; `torsSubN`, **`torsSubN_spec`**; `supPtsN`,
  **`supPtsN_sound`**; `Curves.MT.Front.kumSupPtsN`, **`kumSupPtsN_spec`**, `certRNP`,
  **`rawSoundN_certP`**; `Uni.uDecideSHN`, **`uDecideSHN_spec`**, `uDecideQ4N`,
  **`uDecideQ4N_spec`**, `uDecideCN0`, `uDecideCN`, **`uDecideCN_spec`**.
* `Mixed/ConstPieceProp.lean` (untrusted, no theorem): `Sup.PF.hPolyC`, `St`, `goodS`, `rootsAll`,
  `buildField`, `solveComb`, `vecOf`, `subField`, `coordsOfL`, `residuesR`, `nthL`, `PF.hintT`.
* CLI (`CLI/Parse.lean`): one import; `PE.constPiece?` (new hunk); `refTextE`: the refusal of
  `constRefuse?` replaced by `constPiece?` when it answers; `constRefuseText` likewise (so the
  default and strict modes of `Main.lean`, unchanged, get it). Only inputs refused by
  `constRefuse` reach the new route. `--nocert` runs the same code; the proposals (`buildField`,
  `residuesR`/`adaptBasis`, `subField`, `hintT`) enter only through the checks of
  `superFrontPtsN` (roots, ordinates, `compData`), `torsSubN` (`irredQ`, `M₁(δ) = 0`, the images)
  and `torsOracleH` (`goodPrime`, the two tests modulo the primes and the test over `ℚ[δ]/(M₁)`).

### Checked independently (`agents/a96/check96.py`, plain Python, no Lean code)

For each of the 19 N vectors, `D = P − P̄` above one irrational pole (or the rational point above
`v = 0` for the quintics), on the **quartic or quintic itself** (not the cubic model): the order
of `D` modulo primes `p` (an unramified root of the minimal polynomial of the abscissa and a
square root of `q` there) by the rank of the linear system "`(a + b y)/(v − r)ⁿ` regular at
infinity, `a + b y` vanishing to order `2n` at `P`"; two primes with incompatible orders
(`N = m_p p^a = m_q q^b` impossible) for all 19 (e.g. `(7, 12)`, `(23, 10)` for
`√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)`; `(7, 26)`, `(17, 96)` for `√(e⁵ˣ − eˣ + 2)/(e²ˣ − 2)`, orders up to 300).
The Lean oracle's orders agree where they meet (`(11, 22)`, `(13, 47)` on the quintic).
`agents/a96/check96.out`.

### Benchmarks (clone `rtb-a96`, 2201 vectors of main plus 19 new; two modes at a time)

Final binary, the machine shared with a97 and a98 (six benchmark processes at times), default with
`--total`, then `--ref` with `60 --nocert`. `bench.py 20`: ok 2220, wrong 0, timeout 0 (1076.8 s;
slowest 9.78 s, a `∛(5e²ˣ + 2eˣ + 1)` vector of main). `--total`: ok 2220, wrong 0, timeout 0,
outside 0 (1179.2 s; slowest 9.74 s, `∛(x²+1) eˣ`). `--ref`: ok 2220, wrong 0, timeout 0, outside 0
(659.7 s; slowest 8.93 s, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`). `60 --nocert`: ok 2220, wrong 0, timeout 0,
outside 0 (609.7 s; slowest 9.05 s, the same). Main's totals (another load): 986, 1078, 598,
554 s; only inputs refused by `constRefuse` reach the new code (none of main's vectors), the 19
new vectors take 30 s per mode (0.48 to 3.8 s each; the slowest
`√(e⁵ˣ + e²ˣ + 1)/(e²ˣ − 2)`, 3.8 s default, 3.1 s `--total`, `--ref`, `--nocert`); the rest of the
difference is the load. `agents/a96/b_*.out`.

### Left

1. **Degree 16** (`√(e⁴ˣ + eˣ + 2)/(e²ˣ + 1)`, `/(e²ˣ − 3)`, `/(e²ˣ + 2)`, `/(e²ˣ − 5)`): correct at
   cap 16 but 12 s. The statement over one field is the cost (`irredQ` and `compData` over the
   field of degree 16 are trusted); the components themselves live over fields of degree ≤ 4.
   Next: a field per *orbit* of poles — the integrand split by the factors of `D` over `ℚ`
   (`∫ y A₁/D = ∑ₖ ∫ y Aₖ/Dₖ` by partial fractions over `ℚ`) does **not** split the decision
   (the exact parts couple), but the negative direction does if the residue spans of the pieces
   are independent: `abel_component` with a functional that vanishes on the other pieces'
   residues. That needs the spans' independence certified (they live in different fields).
2. `…/(e⁴ˣ − 2)` (degree ≥ 32), genus 2 of even degree (`√(e⁶ˣ + eˣ + 1)/(e²ˣ − 2)`: refused, the
   Möbius front end would be needed), and inputs that `constRefuse` lets through but no route
   ends on (`√(e⁵ˣ + eˣ + 1)/(e³ˣ − 1)`, `√(e⁴ˣ + e³ˣ + 1)/(e²ˣ − 2)`: no answer within 16 s
   (default) / no end within 40 s (`--ref`); the new route is not reached there, so as on main.
   `uDecideCN` alone decides the first, *not elementary*, in 1.5 s: hooking it before the routes
   that do not end, for the constant curves `constRefuse` lets through, is the next small step).
3. E answers: the route answers only *not elementary*; an elementary integrand of the family
   (all components torsion) still gets the refusal.

## Session 22 (a97: cube roots over `eˣ` read on their curve, `eˣ` as the variable, radicals of `c ∏ (x − αᵢ)^{eᵢ}` made Möbius; 2026-12-03, clone `rtb-a97` at 4dab200)

### Result

The three slow cube-root vectors over `eˣ` and the two `--ref`-only slow radicals of mixed
multiplicities are answered in 0.05 to 0.8 s in the four modes, no answer changed. Three new
files (standard axioms), three existing files changed (`CLI/Parse.lean`, `RischTragerBronstein.lean`,
`tests/integrals.txt`; `Main.lean` unchanged: the default and strict modes take the reference
decision through `refOr`); 15 new vectors (8 N, 7 E). Nothing upstream edited, nothing low in the
import graph rebuilt (the `rtb` build after the change: Parse 23 s + 16 s).

Times from the benchmark runs below (default / `--total` / `--ref` / `--nocert`, seconds; main's
binary and the final one side by side):

| input | main (4dab200) | now |
|---|---|---|
| the twin `(eˣ+1)(5eˣ−1)∛(5e²ˣ+2eˣ+1)/(2(eˣ−1)(5e²ˣ+2eˣ+1)) + ∛(5e²ˣ+2eˣ+1)` (N) | 8.80 / 8.55 / 8.66 / 9.80 | 0.79 / 0.77 / 0.60 / 0.79 |
| `∛(x² + 1) eˣ` (N) | 9.66 / 8.70 / 8.46 / 9.56 | 0.19 / 0.19 / 0.06 / 0.06 |
| `∛(e²ˣ + 8eˣ − 1)/(eˣ − 1)` (N) | 1.50 / 1.46 / 1.34 / 1.55 | 0.63 / 0.60 / 0.45 / 0.57 |
| `∛(x (x−1)²)/(x+1)` (E) | 0.31 / 0.25 / 6.86 / 8.63 | 0.25 / 0.26 / 0.05 / 0.09 (`--ref`/`--nocert` with the checked antiderivative) |
| `∛((x−1)(x+2)²)/x` (E) | 0.28 / 0.26 / 5.30 / 6.06 | 0.29 / 0.28 / 0.05 / 0.06 (the same) |
| `∛(5e²ˣ + 2eˣ + 1)` (N, new) | 0.60 / outside (16 s) / timeout 20 / timeout 60 | 0.67 / 0.90 / 0.62 / 0.65 |
| `x ∛(x² + 1) eˣ` (N, new) | 10.67 / 10.88 / 11.31 / 11.00 | 0.20 / 0.18 / 0.07 / 0.08 |
| `eˣ/∛(x² + 1)` (N, new) | no answer (16 s) / no answer / 19.65 / 19.09 | 0.21 / 0.21 / 0.07 / 0.08 |
| `∛(e²ˣ + 1)` (E, new) | 0.09 / 0.09 / timeout 20 / 31.71 | 0.09 / 0.09 / 0.04 / 0.04 |
| `∛(e⁴ˣ + 2)` (E, new) | 4.73 / outside (16 s) / timeout 20 / 31.69 | 4.03 / 0.09 / 0.04 / 0.04 |
| `∛((x+1)²(x−2))/(x²+1)` (E, new) | 6.85 / 6.90 / timeout 20 / timeout 60 | 4.05 / 4.05 / 0.05 / 0.06 (the antiderivative with the decision) |
| `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` (N, target 3) | 8.95 / 8.93 / 9.13 / 10.62 | not touched: 8.88 / 8.94 / 8.88 / 9.73 |

### 1. A root over `eˣ` with constant coefficients (`UnifiedConstRoot.lean`)

Why `--ref` was slow: `∛(5e²ˣ + 2eˣ + 1)` has the two exponentials `e²ˣ`, `eˣ`, so `direct`'s
`uDecideE0` (which wants `exp x` itself) does not apply, and `dep` (`depDecide`, `normDep`) runs
`uDecideS` on the tower `x, eˣ, θ` first: `runRootTowerX` → `frontRootSumX` → `krDecide` →
`torsOracleC` → `prinTestK` (`sample`, compiled: all of the time), more than 60 s. Read as
`g(v)/v` on the curve `y³ = 5v² + 2v + 1` over `ℚ` (the default mode's change of variable), the
same question is a torsion question over a number field, which the library's certificate search
answers in 0.5 s. The twin is the a95 pseudo-elliptic integrand plus `θ`; its components have
poles at the roots of `5v² + 2v + 1`, where the search on the whole curve gives no answer within
30 s (the algebraic analogue `((x+1)(5x−1)∛(…)/(2(x−1)(5x²+2x+1)) + ∛(…))/x`: no answer in
`--ref`).

* `searchRN n p t`: the certificates of the library's search `KS.searchKS` (the search of the
  tool's `uSearch` and of `kumDecideTotalS`, filtered by `KumCert.propose`), the first answer with
  its witness (`kumSearchAns`), run on the curve by `certRN`; no total decision after it.
  **`rawSoundN_searchRN`**.
* `splitRN prop R n p t`: `prop` proposes `(A, s)`; `A` is checked as the certificate `antiR` on
  `t − s` (`certRN (.antiR A) n p (t + (−s))`), then `R` decides `s`. **`rawSoundN_splitRN`**
  (any `prop`, any sound `R`): `∫ (t − s)` elementary, so `∫ t` is iff `∫ s` is
  (`HasElementaryIntegral.add`, `.sub`).
* `KF.splitCand n B t` (untrusted): the components `Rⱼ` of `t` on `yⁿ = B`, `p` searched as in
  `PS.findP` (Hermite interpolation of the branches of `B^{1/n}` at the rational poles where `B`
  is an `n`-th power, the orders of `N = B − pⁿ` enumerated), and for each `j ≥ 1` the constant
  `mⱼ` with `Rⱼ − mⱼ Gⱼ` free of poles other than `v = 0` (`KF.splitM`: the numerators of `Rⱼ` and
  `Gⱼ` over the lcm of the denominators, taken modulo its part prime to `v`, must be proportional;
  `Gⱼ = p^{n−1−j}(pN′ − nNp′)/(nBN)`); the candidate is a95's sum over `aⁿ = 1` with the moments
  `mⱼ`, the rest `s = R₀ + ∑ⱼ (Rⱼ − mⱼGⱼ) yʲ`. On the twin (read as `g(v)/v`): `p = 1 + v` (as a95), the rest `s = y/v`.
* `kfRN`: `splitRN KF.splitCand searchRN` when a split is proposed, else `searchRN`;
  **`rawSoundN_kfRN`**.
* `Uni.uDecideKF` (one radical of a polynomial, `Prep.rad`), **`uDecideKF_spec`**;
  `Uni.uDecideKFE = uDecideE0G uDecideKF`, **`uDecideKFE_spec`**; `Uni.uDecideKFM search cert`:
  `uDecideMob` first when `mobAlgEarly` (a radical of a Möbius transformation of `v`:
  `∛(eˣ − 1)/(eˣ + 1)` 1 ms, where the search takes 5 s), then `uDecideKF`
  (**`uDecideKFM_spec`**, at `Type`, as `uDecideMob_spec`); `Uni.uDecideKFME = uDecideE0G
  (uDecideKFM …)`, **`uDecideKFME_spec`**.

### 2. `eˣ` as the variable when `x` occurs outside it (`UnifiedExpVar.lean`)

`∛(x² + 1) eˣ` was decided in the tower `x, y = ∛(x² + 1), eˣ` (`runRadTower` → `curveRdeG`, the
Risch equation `z′ + z = y` on the curve, `CPoly.nullBasis`: 8.4 s). Read in `v = eˣ` it is
`∛(log² v + 1)`: a root over one logarithm whose component has no pole, decided by `uDecideS` in
30 ms (`--ref`: `cbrt(log(x)^2+1)` was already 30 ms). `uDecideE0G` refuses this reading because
`sigE e` has the node `log v` (`x` outside `exp x`): there the subfield argument (`subG_spec`) is
not needed at all, the reading's field is the whole field and only the derivation changes.

* `Uni.uDecideXE D e`: the checks of `uDecideE0G` with `log x ∈ (sigE e).nodes` instead of `∉`,
  then `D (expSubE e)`. **`uDecideXE_spec`** (any `D` in the shape of `uDecideS_spec`): the proof
  of `uDecideE0G_spec` without `subG_spec`; the `Realizes` clause of the node `log v` (value `x`)
  is `(1/v)·x′ = (1/v)·v′/v` with `v′ = v`; `Gen` for the reading from `Gen` of `e` (`x` is the
  value of the node `log v`); then `hasElementaryIntegral_rescale_iff`.
* `Uni.uDecideXES search = uDecideXE (fun e₀ ↦ uDecideS (search e₀) e₀)`, **`uDecideXES_spec`**.

### 3. A radical of `c ∏ (x − αᵢ)^{eᵢ}` with a Möbius normal form (`UnifiedRadMobQ.lean`)

`∛(x (x−1)²)` is `(x − 1) ∛(x/(x − 1))`, a radical of a Möbius transformation: `uDecideMob`
(`w = ∛(x/(x−1))` as the variable, `x = w³/(w³ − 1)`) decides `∛(x/(x−1))(x−1)/(x+1)` in 1 ms.
`uDecideRN` (a95's normalization) needs a polynomial radicand; here it is rational.

* `Uni.uDecideRQ D n r₀ r₁ sn sd a e`: `a = N/D`, the identity `N r₁ sdⁿ = D r₀ snⁿ` checked in
  `ℚ[x]`, the radical replaced by `root(r₀/r₁, n)·sn/sd` (`rnSig`), then `D`.
  **`uDecideRQ_spec`** (any `D`; the proof of `uDecideRN_spec` with `wⁿ = r₀/r₁`).
* `RQ.mobNorm n N D` (untrusted): the rational roots of `N` and `D` with their multiplicities
  (`N`, `D` must split over `ℚ`), each exponent `e` replaced by `e′ ≡ e (mod n)`, `|e′| ≤ n/2`,
  `x − α` to the power `(e − e′)/n` put in `sn`/`sd`; only when `|e′| ≤ 1`, `r₀/r₁` of degree at
  most 1 over 1, and something changes. `Uni.uDecideRQA D` (the data of `mobNorm`),
  **`uDecideRQA_spec`**; `Uni.uDecideRQM search cert = uDecideRQA (uDecideMob search cert)`,
  **`uDecideRQM_spec`** (at `Type`).

### CLI (`CLI/Parse.lean`)

Route definitions (one block before `refTextE`): `expXRead` (the reading of `exp(k x)` as powers
of `exp(x)`, `k` an integer, as `pseudoRef`), `constRootRef p search radC` (one root of index at
least 3, no sine, logarithm or arctangent: `Uni.uDecideKFME (uSearchU search) radC` on the
reading), `expVarRef p search` (one root whose radicand has no exponential:
`Uni.uDecideXES (uSearchU search)` on the reading), `paramAntiLines` (the antiderivative of
`paramAnti`, checked by `antiCheckR`, printed beside a decision). Chain edits: in `refTextE`,
`constRootRef` then `expVarRef` right after `pseudoRef`; in `direct`, `Uni.uDecideRQM` after the
`mobAlgEarly` route (not on an input that route takes), before the covers (`covDecide`) and
`uDecideInv`, with `paramAntiLines` on *elementary*. Imports: the three files (also in
`RischTragerBronstein.lean`).

`--nocert`: `uSearchU false` is the library's `towerSearch`; `radC` is `radCertL`; `KF.splitCand`,
`kumSearchAns`, `RQ.mobNorm` are library code whose output enters only through `certRN`
(`antiCheckR`, the certificates' runs) and the identity of `uDecideRQ`.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`)

* `Mixed/UnifiedConstRoot.lean`: `searchRN`, **`rawSoundN_searchRN`**; `splitRN`,
  **`rawSoundN_splitRN`**; `KF.rfE`, `KF.yPow`, `KF.stripX`, `KF.splitM`, `KF.momentsS`,
  `KF.findPS`, `KF.splitCand` (untrusted); `kfRN`, **`rawSoundN_kfRN`**; `Uni.uDecideKF`,
  **`uDecideKF_spec`**, `Uni.uDecideKFE`, **`uDecideKFE_spec`**, `Uni.uDecideKFM`,
  **`uDecideKFM_spec`**, `Uni.uDecideKFME`, **`uDecideKFME_spec`**.
* `Mixed/UnifiedExpVar.lean`: `Uni.uDecideXE`, **`uDecideXE_spec`**, `Uni.uDecideXES`,
  **`uDecideXES_spec`**.
* `Mixed/UnifiedRadMobQ.lean`: `rqRad`, `rqT`, `rqRad_nodes`, `Uni.uDecideRQ`,
  **`uDecideRQ_spec`**; `RQ.linPow`, `RQ.mult`, `RQ.splitQ`, `RQ.mobNorm` (untrusted);
  `Uni.uDecideRQA`, **`uDecideRQA_spec`**, `Uni.uDecideRQM`, **`uDecideRQM_spec`**.

### Benchmarks (clone `rtb-a97`, 2216 vectors = 2201 + 15 new; the final binary and main's 4dab200 binary side by side, one mode at a time)

| mode | final binary: 2216 vectors | the 2201 old vectors: final / main's binary in the same run | main (brief) |
|---|---|---|---|
| default (`bench.py 20`) | ok 2216, wrong 0, timeout 0; 1025.0 s, slowest 8.88 s (`√(e⁵ˣ − eˣ + 2)/(eˣ − 1)`); complete certified answers 1693 | 1012.3 s / 1025.9 s | 986 s |
| `--total` | ok 2216, wrong 0, timeout 0, outside 0; 1086.3 s, slowest 8.94 s (the same); 1744 | 1074.4 s / 1089.2 s | 1078 s |
| `--ref` | ok 2216, wrong 0, timeout 0, outside 0; 600.4 s, slowest 8.88 s (the same); 1182 | 598.2 s / 628.3 s | 598 s |
| `--nocert` (`bench.py 60`) | ok 2216, wrong 0, timeout 0, outside 0; 616.7 s, slowest 9.73 s (the same); 1182 | 614.3 s / 640.7 s | 554 s |

Main's binary on the 2216 vectors in the same runs: default ok 2215 (no answer: `eˣ/∛(x²+1)`),
1082.3 s; `--total` ok 2213 (outside: `∛(5e²ˣ+2eˣ+1)`, `∛(e⁴ˣ+2)`; no answer: `eˣ/∛(x²+1)`),
1143.3 s; `--ref` ok 2212 (4 timeouts at 20 s: `∛(5e²ˣ+2eˣ+1)`, `∛(e²ˣ+1)`, `∛(e⁴ˣ+2)`,
`∛((x+1)²(x−2))/(x²+1)`), 703.9 s; `--nocert` ok 2214 (2 timeouts at 60 s), 778.8 s. The machine
was shared with a96 and a98 (load 5 to 8): the brief's figures for main are below or above the
same-run ones by the load. Per vector against main's binary in the same run, no answer changed; no
old vector is slower by more than 0.5 s in the default and `--total` modes, by more than 0.44 s
in `--ref` (`√(e⁵ˣ − e³ˣ + log² x)/(log x (eˣ − 1))`, a route not touched: noise) and by more than
0.54 s in `--nocert` (`∛(x³ + x + 1)`, `1/(1 + ∛(tan x))`, …: routes not touched, noise). The
complete certified answers of `--ref`/`--nocert` go from 1168 to 1182 (the `paramAnti`
antiderivative printed beside `uDecideRQM`'s decision, and the new vectors).

The 15 new vectors take 2.3 s (`--ref`), 2.4 s (`--nocert`), 12.6 s (default), 11.9 s
(`--total`) in all (main's binary: 155.6 s, 258.2 s, 72.5 s, 102.2 s, with the timeouts at their
limits). `exp(x)*(cbrt(x^2+1)+2*x/(3*cbrt(x^2+1)^2))` (E, new) is 0.04 → 0.11 s in `--ref`
(`expVarRef` comes before the route that answered it).

### Left

1. Target 3, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` (8.9 s): `uDecideCH` → `supPtsFrontH` →
   `torsOracleH` → `torsDecideH` → `prinTestR` (`nullSearchF`, `rankFull`, `linSolve`): the
   principality tests modulo the primes that verify the proposed orders of the reduced class
   (`sample`, compiled: all of the time). A cheaper non-torsion certificate exists in principle
   (two good primes `p`, `q` with `m_p D ≡ 0 (mod p)` and `m_p D ≢ 0 (mod q)`: one principality
   and one non-principality test instead of the full orders), but it lives in `Algebraic/Sup*`
   and `TorsHint.lean`; not attempted.
2. The split takes only rests with poles at `v = 0`: `(pseudo-elliptic part) + ∛(5e²ˣ+2eˣ+1)/(eˣ+2)`
   (a rest with a pole at `v = −2`, `B(−2) = 17` not a cube) gives no answer within 16 s with
   both binaries; a rest with other poles would need the search over `ℚ(ζ₃, ∛17)`.
3. `root(x⁴ + 1, 4) eˣ`, `root(e³ˣ + eˣ + 2, 4)`: no answer within 16 s with both binaries (the
   reading `root(log⁴ v + 1, 4)` and the curve `y⁴ = v³ + v + 2` give none).
4. `expVarRef` takes one radical whose radicand has no exponential; with an exponential in the
   radicand the reading has `log v` inside the radicand (not tried).

## Session 23 (a99: the principality tests on a checked relation; constant curves with poles over two fields, in a tower; 2026-12-03, clone `rtb-a99` at 6a4b29b)

### Result

1. **The last slow vector**, `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` (N): 8.7 s → about 1.1 to 1.3 s in the four modes,
   no answer changed. The cost was not the kind of certificate (two primes, orders 13 modulo 7 and
   96 modulo 17, incompatible) but its check: `prinTestR` ("`m Γ̄` principal modulo `p`") is the
   success of `nullSearch` on the 383 columns of the system of `96 Γ̄` over `𝔽₁₇`, whose compiled
   code makes one list elimination for the rank (`rankFull`, 1.5 s) and one per tried column
   (`linSolve`, 1.5 s), and `superLogDecide` asked the oracle of that component twice (once in each
   of its tests): 2 × 3.5 s. Now a kernel vector is proposed by one elimination on a flat array
   (untrusted, 60 ms) and checked by one linear combination (`kerTest`: `∑ cᵢ colᵢ = 0`, some
   `cᵢ ≠ 0`), and the oracle of a component is evaluated once. Both are proved *equal* to the
   originals (`prinTestRF_eq`, `torsOracleF_eq`, `superLogDecideF_eq`, `supPtsFrontHF_eq`), so the
   specifications are the old ones. Applied to every use of `torsOracleH` (`uDecideCH`,
   `uDecideCQ4`, `uDecideCN`): the other constant-curve vectors gain 0.3 to 5.9 s
   (`√(e⁵ˣ − e²ˣ + 1)/(eˣ − 1)` 7.0 → 1.2 s, `√(e⁵ˣ − eˣ + 1)/(eˣ − 1)` 5.4 → 1.0 s,
   `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 4)` 3.8 → 1.8 s). One chain edit: `constP` (the route of `uDecideCH`)
   before `powL`, whose reading in `exp(−x)` spent 1 s failing on these inputs (`constP`'s gate
   `sqrtPConstCurveD 5` is false on every other input).
2. **Degree 16 without a field of degree 16**: `√(e⁴ˣ + eˣ + 2)/(e²ˣ + 1)`, `…/(e²ˣ − 3)`,
   `…/(e²ˣ + 2)`, `…/(e²ˣ − 5)` (refused on main) are *not elementary* in 1.4 to 2.1 s in the four
   modes, and so are 11 more of the family (15 new N vectors). The field is the tower
   `QK M₂ d = (ℚ[θ]/(M₂))(√d)` (Mathlib's `QuadraticAlgebra`), `M₂` the field of the orbits of poles
   outside `ℚ(√d)` (degree ≤ 8, `PF.buildField`), `d` the square class of the other orbits (on the
   cubic model of the quartics: `X = 0`, `X = ±√2`, ordinates `±1`); it is a field as soon as `d` is
   not a square in `ℚ[θ]/(M₂)`, certified at one prime (`nsqCert_sound`). The component of the
   residues along `√d` (the constant coordinate of the imaginary part) lives on the points over
   `ℚ(√d)` and is tested there (`torsSubG`, a96's descent in any field). No primitive element, no
   irreducibility test of degree 16, no basis adapted to the residues.
3. **The inputs `constRefuse` lets through**: `√(e⁵ˣ + eˣ + 1)/(e³ˣ − 1)` (no answer in 16 s on main;
   the poles at the roots of `v² + v + 1` are branch points, so neither `constP` nor the gate takes
   it) is *not elementary* in 1.7 s (`constN`: `PE.constPiece?` before `dep`, `pow`, for one square
   root of degree ≥ 4 with constant coefficients that the routes before do not answer).
4. The refusal text of `constRefuse?` updated (it said "a number field of degree more than 4").

### 1. The tests on a checked relation (`TorsFast.lean`)

* `KerP.kerModP p cols` (untrusted): the columns reduced into a flat `Array ℕ`, forward elimination
  up to the first non-pivot column, back substitution with that coordinate `1`.
* `lcombL`, `toPoly_lcombL`; **`nullSearch_ne_none_of_rel`** (a relation with a nonzero coefficient
  and `isZero (∑ cᵢ colᵢ)` makes `nullSearch` succeed: `nullSearch_complete` with `φ = id`);
  `kerTest`, `nullSearch_ne_none_of_kerTest`.
* `prinTestRF := kerTest p cols || (nullSearch cols).isSome` (the search only when the proposal
  fails), **`prinTestRF_eq`**: `prinTestRF = prinTestR`.
* `torsDecideF`, `torsWithF`, `torsOracleF` (the bodies of the `H` versions with `prinTestRF`),
  `torsDecideF_eq`, `torsWithF_eq`, **`torsOracleF_eq`**, `torsOracleF_spec`.
* `logJT` (`logJ` with the oracle's answer given), **`superLogDecideF`** (the answers of the oracle
  computed once into a list, read by the three tests), **`superLogDecideF_eq`**; `superFrontFF`,
  `superFrontPtsF`, `supPtsFrontHF` and their equalities, **`supPtsFrontHF_eq`**.

`ConstCurveFast.lean`: the three routes restated over them, each definition the original one with
the oracle replaced and proved equal to it: `kumSupPtsHFast`, `certRNHFast`, `certRNHFFast`,
`uDecideSHFast`, **`uDecideCHFast_eq`/`_spec`**, `uDecideSHFFast`, `uDecideQ4Fast`,
**`uDecideCQ4Fast_eq`/`_spec`**, `torsSubNFast`, `supPtsNFast`, `kumSupPtsNFast`, `certRNPFast`,
`uDecideSHNFast`, `uDecideQ4NFast`, **`uDecideCNFast_eq`/`_spec`**.

Profile of the target before (Mac, compiled): `colsN` 0.5 s, `rankFull` 1.5 s, `linSolve` 1.5 s
for the test at 96 (383 columns, 384 rows over `𝔽₁₇`), the test at 13 0.15 s, twice; after:
`supPtsFrontHF` 0.6 s (`colsN` 0.5 s, `kerModP` 60 ms, `kerTest` 7 ms), the rest of the 1.2 s in the
routes before `constP`. The 2-adic duplication criterion of `agy/r1/answer.md` was not used: it is
for genus 1 (the target is a quintic), and the certificate was not the cost.

### 2. The tower (`TowerField.lean`, `TowerFieldProp.lean`)

* `QK M₂ d := QuadraticAlgebra (NF M₂) (d : NF M₂) 0`; `Field` from `Fact (¬ IsSquare (d : NF M₂))`
  (Mathlib), `DecidableEq`, `CharZero` derived.
* `nsqCert M₂ d p`: `p` an odd prime not dividing `num(d) den(d)`, `num(d) den(d)` not a square
  modulo `p` (all residues tried), `nfRedAt M₂ p` some (a simple root of `M₂` modulo `p`).
  **`nsqCert_sound`**: `r² = d` in `ℚ[θ]/(M₂)` maps by the embedding `φ` into `ℚ_p`
  (`nfRedAt_valid`) to `w² = num·den`, `w = den·φ(r)`, `‖w‖ = 1`, so `w ∈ ℤ_p` and its residue is a
  square root of `num·den` modulo `p`.
* `qkCoords`: the coordinates over `ℚ` (those of `re`, then those of `im`, power basis), with the
  proof of `repr` from `nfCoords`.
* `embG`, `embG_apply`, `embG_liftK`: `ℚ[δ]/(M₁) → K'` at a root `δ` in any field.
* `torsSubG prop f n B np maxOrd`, **`torsSubG_spec`** (`TorsNegSpec`): a96's `torsSubN` in any
  field of characteristic zero, the subfield proposed by `prop` (here `propQ`: `M₁ = X² − d`,
  `δ = ⟨0, 1⟩`, a point `⟨a, b⟩` read as `a + bδ`), with `torsOracleF`.
* `supPtsQ M₂ d pc f A D rts ods B np maxOrd` (`irredQ M₂`, `nsqCert`, then `superFrontPtsN` over
  `QK M₂ d` with the component `[degC M₂]` only), **`supPtsQ_sound`** (the ring hom `QK → Kc` is
  `QuadraticAlgebra.lift` of a square root of `d`).
* **`kum_transfer2`**: a decision correct over constants containing `ℚ[θ]/(M₂)` and `√d` is correct
  in every realization: `NFC.exists_nf` gives one number field `ℚ[γ]/(M)` containing a root of `M₂`
  and `√d` (in `ℚ̄`, noncomputable, only in the proof), then `kum_transfer` with `M` and
  `embG M₂` at the image of the root.
* `kumSupPtsQ`, **`kumSupPtsQ_spec`**, `certRNPQ`, **`rawSoundN_certPQ`**, `Uni.uDecideSHNQ`,
  **`uDecideSHNQ_spec`**, `Uni.uDecideQ4NQ` (a83's cubic model), **`uDecideQ4NQ_spec`**,
  `Uni.uDecideCNQ = uDecideE0G (uDecideQ4NQ orElse uDecideSHNQ)`, **`uDecideCNQ_spec`**. Every
  answer is `some false`.
* `PQ.build f D` (untrusted, `TowerFieldProp.lean`): the factors of degree ≤ 2 of the poles prime to
  `f`; `d` the square class of `f` at the first rational root with a non-square value, or of the
  discriminant of the first quadratic factor; the factors whose roots and ordinates lie in
  `ℚ(√d)` (square roots in `ℚ(√d)` by `sqrtD`), the others to `PF.buildField 8`; the first prime
  below 5000 for `nsqCert`.

CLI (`CLI/Parse.lean`): `PE.constPiece?` tries `uDecideCNFast`, then `uDecideCNQ` (route
definition); `constN` (route definition) and the chain edit `… powP, constP, powL, powB, powM,
constN, dep …` (was `… powP, powL, powB, powM, constP, dep …`); `uDecideCHFast`, `uDecideCQ4Fast`
in `constP`, `q4`; the refusal text. Imports in `CLI/Parse.lean` and `RischTragerBronstein.lean`.
`--nocert`: the same code; the proposals (`kerModP`, `PQ.build`, `PF.buildField`, the hints) enter
only through `kerTest`, `nsqCert`, `irredQ`, the checks of `superFrontPtsN` and `torsSubG`.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 4 new files; nothing upstream edited)

`Sup.prinTestRF_eq`, `Sup.torsOracleF_eq`, `Sup.torsOracleF_spec`, `Sup.superLogDecideF_eq`,
`Sup.supPtsFrontHF_eq`, `Uni.uDecideCHFast_spec`, `Uni.uDecideCQ4Fast_spec`,
`Uni.uDecideCNFast_spec`, `Sup.nsqCert_sound`, `Sup.torsSubG_spec`, `Sup.supPtsQ_sound`,
`Curves.MT.Front.kum_transfer2`, `Curves.MT.Front.kumSupPtsQ_spec`,
`Curves.MT.Front.rawSoundN_certPQ`, `Uni.uDecideSHNQ_spec`, `Uni.uDecideQ4NQ_spec`,
`Uni.uDecideCNQ_spec` (`#print axioms` after the last build). Rebuild: the 4 new modules and
`CLI/Parse.lean` (54 s for `lake build rtb` on the Mac).

### Checked independently (`agents/a99/py/check99.py`, plain Python, no Lean code)

For the 15 tower vectors: the residues at `P₀ = (0, √d)` (`d = f(0)`) are `±c√d`, `c ≠ 0` rational;
an independence prime (the other pole factor splits into simple roots modulo `p`, `f` a nonzero
square at each, `d` not a square modulo `p`: the field of the other poles embeds in `ℚ_p`, which does
not contain `√d`); `P₀ − P̄₀` of infinite order on the quartic or quintic itself (a96's ranks of the
Riemann–Roch systems, two primes with incompatible orders: `(7, 12)`, `(17, 21)` on
`y² = v⁴ + v + 2`). For `√(e⁵ˣ + eˣ + 1)/(e³ˣ − 1)`: `P₁ = (1, √3)` on `y² = v⁵ + v + 1`. For the target
(`target.py`, Cantor's algorithm): orders 13 modulo 7 and 96 modulo 17 of the class the oracle
tests. `√(e⁵ˣ + eˣ + 2)/(e²ˣ + 1)` (decided N) was not added: `√2` lies in the field of its other
poles (`(2 + 2i)(2 − 2i) = 8`), so the independence needs another argument.

### Benchmarks

Final binary, clone `rtb-a99`, 2276 vectors = 2260 of main + 16 new; two modes at a time (default
with `--total`, then `--ref` with `60 --nocert`), the machine shared with a100's benchmarks (load 5
to 8).

| mode | result | total | the 2260 old vectors | main (brief) | slowest |
|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2276, wrong 0, timeout 0 | 1049.9 s | 1020.7 s | 1030 s | 7.41 s `∛(x³+x+1)` |
| `--total` | ok 2276, wrong 0, timeout 0, outside 0 | 1138.9 s | 1110.1 s | 1113 s | 7.18 s `∛(x³+x+1)` |
| `--ref` | ok 2276, wrong 0, timeout 0, outside 0 | 609.1 s | 580.7 s | 625 s | 6.61 s `root(2x⁶+1, 6)` |
| `--nocert` (`bench.py 60`) | ok 2276, wrong 0, timeout 0, outside 0 | 559.0 s | 530.3 s | 572 s | 6.65 s `root(2x⁶+1, 6)` |

The 16 new vectors: 1.32 to 2.41 s each in the four modes (28 to 29 s per mode). Per vector against
a97's outputs of main (`cmp.py`, 2207 common vectors), no answer changed; slower by more than 0.5 s:
`--ref`, `--nocert` none; default only `1/(1+∛(tan x))` (+0.74 s), `--total` six trigonometric or
arcsine vectors (+0.5 to +1.0 s, routes not touched: load). The target and the constant curves:

| input | main (a97's runs) d / t / r / n | now d / t / r / n |
|---|---|---|
| `√(e⁵ˣ − eˣ + 2)/(eˣ − 1)` | 8.88 / 8.94 / 8.88 / 9.73 | 1.31 / 1.30 / 1.14 / 1.08 |
| `√(e⁵ˣ − e²ˣ + 1)/(eˣ − 1)` | 7.03 / 7.22 / 7.53 / 7.83 | 1.19 / 1.14 / 0.95 / 0.93 |
| `√(e⁵ˣ − eˣ + 1)/(eˣ − 1)` | 5.39 / 5.38 / 5.58 / 5.72 | 1.01 / 1.00 / 0.84 / 0.80 |
| `√(e⁵ˣ − eˣ + 1)/(eˣ + 1)` | 4.70 / 4.78 / 5.20 / 5.19 | 0.95 / 0.94 / 0.77 / 0.76 |
| `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 4)` | 3.78 / 3.78 / 3.60 / 3.71 | 1.78 / 1.84 / 1.61 / 1.64 |
| `√(e⁴ˣ + eˣ + 2)/(e²ˣ + 1)` and 14 more of the tower | refused (no answer) | N, 1.3 to 2.4 |
| `√(e⁵ˣ + eˣ + 1)/(e³ˣ − 1)` | no answer within 16 s / none in 40 s (`--ref`) | N, 1.65 to 1.87 |

The slowest vector of the suite is now `∛(x³ + x + 1)` (7.2 to 7.4 s, default and `--total`) and
`root(2x⁶ + 1, 6)` (6.6 s, `--ref`, `--nocert`). `agents/a99/b_*.out`.

### Left

1. Still refused: `√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)` (`f(±i) = 2`: `√2` is in the field of the poles
   `±i`, so there is no tower; over that field of degree 4 `uDecideCNFast` decides no component;
   3.5 s to the refusal), `√(e⁵ˣ + eˣ + 3)/(e²ˣ + 2)` (0.5 s), `…/(e⁴ˣ − 2)` (degree ≥ 32).
2. `√(e⁴ˣ + e³ˣ + 1)/(e²ˣ − 2)`: `PF.buildField` (a96, untrusted) does not end (`ZF.edf`, the
   equal-degree factorization of a norm, in `rootsAll`); in the default mode the refusal path runs
   outside the 16-s limit, so the tool does not answer (as on main).
3. The tower takes `√d` from orbits of degree ≤ 2 only; a general per-orbit statement (two fields of
   degree > 2 with independent residue spans) would need the Liouville part (`abel_component`) with
   a functional built on the sum of two subspaces.
4. Only *not elementary* (as a96).

## Session 24 (a101: the field builder bounded; a residue component moved by a checked principal divisor; the elementary side of the constant curves with irrational poles; 2026-12-03, clone `rtb-a101` at 2dd782e)

### Result

1. **The hang** (a99 "Left" 2): `√(e⁴ˣ + e³ˣ + 1)/(e²ˣ − 2)` did not end in any mode (the refusal path
   runs outside the 16-s limit). Cause: `ZF.edf` (`Algebraic/NFRootsZ.lean`, `partial`) splits the
   equal-degree part modulo `p` with the trial elements `a + b x + c x²` only; the norm of `y² − 1`
   over the field of degree 8 of the poles (on the cubic model) has, modulo 3, the two quartic
   factors `x⁴ + x³ − x + 1` and `x⁴ − x³ + x + 1`, which no such element separates (checked in
   Python: all 27 trial elements give the same quadratic character on both), so `edf` loops for
   ever. Fixed without touching `NFRootsZ.lean`: `ZFB.factorZB` (`Mixed/ZFBounded.lean`, untrusted)
   is the same algorithm with trial elements of degree up to `deg f − 1`, a fuel on the splitting, a
   budget of 20000 subsets on the recombination, and the prime chosen among the first four good ones
   (fewest factors); it returns `none` instead of not ending. `PF.rootsAll`, `PF.buildField`
   (`ConstPieceProp.lean`) and `PQ.build` (`TowerFieldProp.lean`) use it. The input is now *not
   elementary* in 1.5 s in the four modes (`uDecideCN`'s component over the subfield). Side effect:
   `√(e⁵ˣ + eˣ + 3)/(e²ˣ + 2)` (a99 "Left" 1, refused) is decided by the tower route (*not
   elementary*, 2.3 s): with the old factorization `PQ.build` failed on it.
2. **Sweep**: 69 perturbed constant curves (10 quartics and 7 quintics in `eˣ`, 4 denominators each
   among `e²ˣ − 2, e²ˣ + 1, e²ˣ + 2, e²ˣ − 3, e²ˣ ± eˣ ± 1, e²ˣ + eˣ + 2, e³ˣ ± 2, e⁴ˣ − 2,
   (eˣ − 1)(e²ˣ − 2)`), the four modes, 30-s limit, two at a time, final binary: **no timeout**, 51
   *not elementary* in every mode (slowest 3.55 s, `√(e⁵ˣ + e³ˣ + 1)/(e²ˣ − 3)`), 18 refused in at
   most 0.67 s (denominators `e³ˣ ± 2` and `e⁴ˣ − 2`: fields of degree > 8). Table in
   `agents/a101/sweep_table.md`. (A first sweep with the fix but too many processes at once showed
   timeouts that were load: rerun alone, all ended.)
3. **`√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)`** (a99 "Left" 1): *not elementary* in 2.0 s in the four modes
   (refused in 3.5 s before). All the residues lie in `√2 ℚ` (`±√2` at `(0, ±√2)`, `∓√2/2` at
   `(±i, ±√2)`), so the one component is `Γ = 4 (0, √2) + 2 (i, −√2) + 2 (−i, −√2)` (− 8∞), over
   `ℚ(i, √2)`, where the reduced orders are 192, 1482, 1626, … at 17, 41, 73 (genus 2: `~p²`): no
   two below 400. But `y + √2` vanishes at the five points `(a, −√2)`, `a⁵ = a`, so
   `Γ ~ Γ − 2 div(y + √2) + 2 div(v³ − v) = 6 (0, √2) + 2 (1, √2) + 2 (−1, √2)`, over `ℚ(√2)`, of
   orders 13 at 7 and 49 at 47.
4. **The elementary side**: the constant curves with irrational poles now get *elementary* where
   every component is torsion (`uDecideCE`, after `uDecideCM` and `uDecideCNQ`). 7 new E vectors,
   `d/dx [log(p + √A) − ½ log D]` with `A = p² − D` (a unit of `ℚ[v, √A]` away from the zeros of
   `D`), `D` with irrational roots: 0.5 to 0.85 s in the four modes (refused before).
5. `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)`: still refused (0.3 s), see Left.

### 1. The bounded factorization (`ZFBounded.lean`, untrusted)

`ZFB.mixC`, `trial` (`x + a` for the first `p` seeds as `ZF.edf`, then pseudo-random elements of
degree `< deg f`), `edfB` (fuel `64 + 8k`), `factorModPB`, `countModP`, `oddPrimes`,
`factorSqfreeB budget`, `factorZB` (`none` when a budget runs out). Uses `ZF`'s arithmetic, Hensel
lifting (`liftAll`) and `gcdQ` unchanged.

### 2. Moving a component (`ConstMove.lean`)

* **`PrincipalMulN.combine`**: on one injective list of points of `yⁿ = f`, `ma` and `mb`
  principal (`s = 1`) and `x ma + y mb = mc` (integers) give `mc` principal: the proof of
  `PrincipalMulN.lincomb` with three multiplicity functions (`divisor_of_vanish`, the orders of
  `G = Wₐˣ W_bʸ`, `elem_repr`). `principalMulN_one_iff`: `s m` at `1` is `m` at `s`.
* `torsMove prop tors f n l`: `prop` proposes extra points and multiplicity lists `h₁`, `h₂`, `g'`
  on `l`'s points followed by them; checked: `f` squarefree of degree `length − 1` prime to `n`, the
  extra points on the curve with nonzero ordinate, all points distinct, `g + h₂ = g' + h₁`
  pointwise (`g` the multiplicities of `l`, 0 on the extra points), `h₁` and `h₂` principal
  (`supPrincipalC`, `principalMulN_iff_test`); then `tors` on `g'`, only its `some none`.
  **`torsMove_spec`**: `TorsNegSpec tors → TorsNegSpec (torsMove prop tors)` (`N g` principal ⇒
  `N g + N h₂` ⇒ `N g'` principal, two `combine`s). `torsOrNeg`, `torsOrNeg_spec`.
* `PM.rootsB` (roots in `ℚ[θ]/(M)` by Trager's norm and `factorZB`), `PM.propose` (untrusted): for
  each ordinate `b` of a point of positive multiplicity with an irrational abscissa, the roots `Z` of
  `f − b²` (all in the field); when the irrational ones carry one multiplicity `k`, `h₁ += k` at
  `(a, b)`, `a ∈ Z` (`div(y − b)`), `h₂ += k` at `(a, ±b)` for the rational `a ∈ Z` (`div(v − a)`).
* `supPtsM` (a96's `supPtsNFast` with the oracle `torsOrNeg torsSubNFast (torsMove PM.propose
  torsSubNFast)`), **`supPtsM_sound`**; `kumSupPtsM`, **`kumSupPtsM_spec`**, `certRNPM`,
  **`rawSoundN_certPM`**, `Uni.uDecideSHM`, **`uDecideSHM_spec`**, `Uni.uDecideQ4M`,
  **`uDecideQ4M_spec`**, `Uni.uDecideCM`, **`uDecideCM_spec`**. Where `uDecideCNFast` answers,
  `uDecideCM` answers the same with the same work (the move is tried only on a component the first
  oracle leaves undecided); `PE.constPiece?` calls `uDecideCM` in its place.

### 3. Faster principality tests modulo `p` (`ColsFast.lean`, `TorsFast.lean`)

The moved divisor needs "`49 Γ'` principal modulo 47": 490 columns, jets to order `ℓ = 294` at
`(0, √2)`; 10 s at first. Two costs, both in code a99's `prinTestRF` calls:

* the columns: `colsNF` multiplies the truncated powers of `α + X` and of the branch `V` for each
  column (`O(ℓ²)`); `colsNG` builds, for each point and `i < n`, the jets of `Vⁱ (α + X)ᵃ`,
  `a = 0, 1, …`, by one multiplication by the linear `α + X` each (`O(ℓ)` per column);
* the branch jets: `branchCN` (Newton, the powers recomputed at each step) is `O(ℓ³)`, 2 s at
  `ℓ = 294`; `sqrtJet` computes the jet of a square root coefficient by coefficient (`O(ℓ²)`),
  `fastBranch` takes it when `n = 2`, `2β ≠ 0`, `β² = f(α)` and its square agrees with the Taylor
  expansion modulo `X^ℓ` (checked), else `branchCN`. **`agreeL_fastBranch`** (uniqueness of branch
  jets, `branchN_unique`).

**`colsNG_eq`**: `colsNG f n d Γ M = colsN f n d Γ M`. Edit of `TorsFast.lean` (a99): `prinTestRF`
runs `kerTest` on `colsNG` (the search fallback still on `colsN`), `prinTestRF_eq` re-proved by
`simp only [colsNG_eq]` (one line). Every route on `torsOracleF` gets it.

Third, the proposal of the primes (`PF.hintT`, `ConstPieceProp.lean`, untrusted): it ran
`goodPrime` (the certificate of good reduction, `certAt`/`findBase`: a search of the points of the
reduced curve, `O(p²)`) on every candidate prime; now `PF.hintWith` chooses first among the primes
that pass `PF.cheapGood` (a reduction exists, `f` keeps its degree and stays squarefree modulo `p`,
nonzero ordinates), checks the two chosen ones by `goodPrime`, and falls back to the old choice
(`goodPrime` on every candidate) when one fails. Without the squarefree filter Cantor's loop ran on
bad primes: `√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)` went to 12 s (caught, fixed).

`√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)`: 10.0 s → 6.4 s (columns) → 4.6 s (hint) → 2.0 s (jets).

### 4. The elementary side (`ConstPieceE.lean`)

* `supPtsE` (the library's full decision `superFrontPts` over the field of the poles built by
  `PF.buildField`, the basis adapted to the residues of a96, the oracle `torsOr (torsSearch … 2)
  (torsOracleF … PF.hintT …)`), **`supPtsE_spec`** (`superFrontPts_spec`, `torsOr_spec`,
  `torsSearch_spec`, `torsOracleF_spec`);
* `superLogDecideG` (the logarithm data of each component computed once: `logMT` reads `NW j` as a
  function, several times per component, so each witness, a linear system over the field, was
  recomputed: 26 s → 7 s on the cubic example below), **`superLogDecideG_eq`**, `superFrontFG`,
  `superFrontPtsG`, **`superFrontPtsG_eq`** (`= superFrontPts`);
* `kumSupPtsE`, **`kumSupPtsE_spec`**, `certRNPE`, **`rawSoundN_certPE`**, `Uni.uDecideSHE`,
  **`uDecideSHE_spec`**, `Uni.uDecideQ4E`, **`uDecideQ4E_spec`**, `Uni.uDecideCE`,
  **`uDecideCE_spec`**; both answers.

CLI (`CLI/Parse.lean`). Route definition: `PE.constPieceE?` (`uDecideCE` with its certificate
line). Chain edits, all inside `PE.constPiece?`: `uDecideCM` in place of `uDecideCNFast`, then
`uDecideCNQ`, then (new) `constPieceE?`; the refusal text of `constRefuse?` names the three.
Imports: `ConstPieceE`, `ConstMove` (Parse and `RischTragerBronstein.lean`, which also gets
`ZFBounded`, `ColsFast`). `--nocert` runs the same code; the proposals (`factorZB`, `PM.propose`,
`PF.hintT`/`cheapGood`, `sqrtJet`) enter only through `irredQ` and the checks of `buildField`'s
data, `torsMove`'s checks, `goodPrime`, `fastBranch`'s check.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 4 new files; 3 Mixed files edited: `ConstPieceProp.lean`, `TowerFieldProp.lean` (untrusted code only), `TorsFast.lean` (one definition, one proof line))

`Sup.colsNG_eq`, `Sup.agreeL_fastBranch`, `Sup.prinTestRF_eq` (re-proved),
`Sup.superLogDecideG_eq`, `Sup.superFrontPtsG_eq`, `Sup.supPtsE_spec`,
`Curves.MT.Front.kumSupPtsE_spec`, `Curves.MT.Front.rawSoundN_certPE`, `Uni.uDecideSHE_spec`,
`Uni.uDecideQ4E_spec`, `Uni.uDecideCE_spec`, `Sup.PrincipalMulN.combine`,
`Sup.principalMulN_one_iff`, `Sup.torsMove_spec`, `Sup.torsOrNeg_spec`, `Sup.supPtsM_sound`,
`Curves.MT.Front.kumSupPtsM_spec`, `Curves.MT.Front.rawSoundN_certPM`, `Uni.uDecideSHM_spec`,
`Uni.uDecideQ4M_spec`, `Uni.uDecideCM_spec`; and, after the edits, `Sup.torsOracleF_spec`,
`Uni.uDecideCNFast_spec`, `Uni.uDecideCNQ_spec`, `Uni.uDecideCHFast_spec`, `Uni.uDecideCQ4Fast_spec`
(`agents/a101/ax101.out`). Rebuild after the edits: `TorsFast` and its dependents plus Parse, under
a minute (`lake build rtb` 30 to 50 s).

### Checked independently (`agents/a101/py/`, plain Python; sympy only for the E vectors)

* The hang: `n12.py`, `n16.py`, `edf.py` (the norm, its factors modulo 3, the 27 trial elements).
* E vectors (`evec.py`): sympy differentiates `log(p + √A) − ½ log D` in `x` and subtracts the
  integrand: 0 symbolically and at three points, for all 8 (the 7 vectors and the cubic one).
* N vectors (`check101.py`, `check101.out`, reusing a96's `check96.py` and a Cantor implementation
  `cantor.py`): for the 6 with a pole at `v = 0` where `c = f(0)` is not a square, the component
  along `√c` is a multiple of `P₀ − P̄₀` — independence by a prime where the other poles embed in
  `ℚ_p` and `c` is not a square (13, 17, 37), or, when `√c` lies in the field of the other poles
  (`D = v² − e`), by the automorphism of that field over `ℚ(√e)` negating both ordinates
  (`N = αᾱ` and `Ne` not rational squares: 28, 27, 96) — and `P₀ − P̄₀` of infinite order on the
  quartic/quintic itself (two primes with incompatible orders, e.g. `(7, 9)`, `(17, 12)` on
  `y² = v⁴ + v³ + 2`); the hang input: `P − P̄` above `v² = 2` (`(7, 12)`, `(23, 5)`), independent
  since 17 is not a square in `ℚ(√2)`; `√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)`: `2P₀₊ + P_{i−} + P_{−i−}` of
  orders 192 at 17 and 1482 at 41 (incompatible), and the moved class `3P₀₊ + P₁₊ + P₋₁₊` of the
  same orders wherever both are defined (17, 41, 73, 89, 97: the move is right; `chk2a.py`).

### Benchmarks

Final binary, clone `rtb-a101`, 2309 vectors = 2294 of main + 15 new (8 N, 7 E); two modes at a
time (default with `--total`, then `--ref` with `60 --nocert`), the machine shared with a102.

| mode | result | total | main (brief) | slowest |
|---|---|---|---|---|
| default (`bench.py 20`) | ok 2309, wrong 0, timeout 0 | 1085.2 s | 1054 s | 7.02 s `root(2x⁶+1, 6)` |
| `--total` | ok 2309, wrong 0, timeout 0, outside 0 | 1178.4 s | 1140 s | 6.91 s (the same) |
| `--ref` | ok 2309, wrong 0, timeout 0, outside 0 | 629.3 s | 626 s | 6.85 s (the same) |
| `--nocert` (`bench.py 60`) | ok 2309, wrong 0, timeout 0, outside 0 | 583.0 s | 577 s | 6.65 s (the same) |

Per vector against a99's outputs (`cmp.py`, 2267 common vectors): no answer changed, none slower by
more than 0.5 s in any mode; the common vectors take 1043.9 → 1029.2 s (default), 1129.6 → 1114.9
(`--total`), 608.7 → 601.4 (`--ref`), 558.6 → 556.2 (`--nocert`); the constant curves gain up to
1.35 s (`√(e⁵ˣ + eˣ + 1)/(e³ˣ − 1)`, `√(e⁵ˣ − eˣ + 2)/(e²ˣ − 2)`, `√(e⁵ˣ + eˣ + 2)/(e²ˣ − 3)`). The
15 new vectors: N 0.9 to 2.6 s, E 0.4 to 0.73 s, in each of the four modes (`agents/a101/b_*.out`).

| input | main | now (d / t / r / n) |
|---|---|---|
| `√(e⁴ˣ + e³ˣ + 1)/(e²ˣ − 2)` | no end in any mode | N 1.71 / 1.74 / 1.73 / 1.68 |
| `√(e⁵ˣ − eˣ + 2)/(e²ˣ + 1)` | refused (3.5 s) | N 2.03 / 2.07 / 2.05 / 2.02 |
| `√(e⁵ˣ + eˣ + 3)/(e²ˣ + 2)` | refused (0.5 s) | N 0.91 / 0.93 / 0.94 / 0.92 |
| `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)` | refused | refused (0.3 s) |
| the 7 E vectors | refused (0.3 s) | E 0.40 to 0.73 |

### Left

1. `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)` and the sweep's 18 refusals (`e³ˣ ± 2`, `e⁴ˣ − 2`): the statement
   still needs one field containing every pole (degree ≥ 32 for `e⁴ˣ − 2`). The component along
   `√3` (at `v = 0`) is a multiple of `P₀ − P̄₀` once `√3` is independent of the other residues
   (certifiable by a prime where the other orbit's polynomial and ordinates split and 3 is not a
   square), but `abel_component` is stated with the residues in one computable field `F`; a
   per-orbit version (a functional on the span of all residues, vanishing on the other orbit's,
   over a noncomputable number field from `NFC.exists_nf`) would need `superFrontN_sound`'s front
   end (Hermite reduction, `compData`) restated for a field that is never built.
2. The move takes only `y − b` with `b` an ordinate and `v − a` with `a` rational: it covers
   residues in one quadratic direction whose bad points share an ordinate (2a); a general version
   (Cantor reduction over the subfield where the divisor is rational, with points over its
   extensions) would need the oracle on Mumford representations.
3. E side: `(e⁵ˣ − 3e³ˣ − 8e²ˣ)/((2e³ˣ − 4)√(e⁴ˣ − e³ˣ + 2e²ˣ + 3))` (`D = v³ − 2`, field of degree 6)
   is *elementary* but in 7.4 s (not added): `mqJ`/`zJ` recompute the residue coordinates at each
   point (`O(m² n³)` evaluations per component), and the witnesses over the field of degree 6
   (`witW`, `supPrincipalC`) are the rest; the E route also runs only after `uDecideCM` failed
   (1.9 s here). The tower route (`QK M₂ d`) has no E side.
4. The faster columns and jets are only in `prinTestRF` (modulo `p`); `prinTestK` (the test over
   `K` at `t`) and `witW` still use `colsN`/`branchCN`.

## Session 25 (a104: one pole at a time; the field of all the poles only in the proof; 2026-12-03, clone `rtb-a104` at faad0c2)

### Result

* **Constant curves of odd degree whose poles need a field of degree > 8** (a101 "Left" 1): the
  quintics `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)` (named in a101's Left; *not elementary* in 0.6 s in the four
  modes), 7 of the 8 quintics among the 18 refusals of a101's sweep (0.25 to 1.4 s), and 36 more
  quintics over the denominators `e³ˣ ± 2`, `e³ˣ + 3`, `e³ˣ − 5`, `e⁴ˣ ± 2` (a grid of 10 quintics ×
  6 denominators, `agents/a104/cands.txt`; 44 new N vectors, all
  0.25 to 1.6 s in each of the four modes; main: refused, 0.1 to 0.8 s). The field of all the poles
  (degree 24 to 64 there) is never built: **the statement is per pole**. The negative direction
  needs one functional `ℓ` on the residues with integer values (Abel's theorem, `super_abel`): `ℓ`
  is 1 on the residue `ρ₀ = c₀ b₀` at one pole `P₀ = (α, β)` and 0 on all the others. It exists as
  soon as `ρ₀` is outside the `ℚ`-span of the other residues, and that is certified at **one
  prime** (below). The divisor of `ℓ` is `P₀ − P̄₀`, defined over `ℚ(α, β)` (degree ≤ 8), and the
  oracle certifies it of infinite order there.
* Still refused: the 10 **quartics** of the sweep (`e³ˣ ± 2`, `e⁴ˣ − 2`): the theory runs on a
  model of odd degree, and a83's cubic model of a quartic without a rational branch point
  (`sqModel`, origin at a point at infinity) is not compatible with `y ↦ −y`: the residues come in
  pairs `±ρ` at two *different* abscissas of the model (the images of `P` and `P̄`), the
  ordinate of each pole lies in the field of its abscissa, and the certificate below never exists
  (the probe printed `cert none` for every orbit of the cubic models). Two of these quartics would
  fail on the original curve as well: `f(0)` is the norm of the other ordinates' squares
  (`√(e⁴ˣ + e³ˣ + eˣ + 3)/(e³ˣ + 2)`: `f(α) = 1 − α`, `N(1 − α) = 3 = f(0)`), so `√3` lies in the
  field of the other points and no prime certifies independence (`cert.py`: none below 20000).
  Among the quintics: `√(e⁵ˣ + e³ˣ + 1)/(e⁴ˣ − 2)` (reduced orders too large at the small primes of
  the field of degree 8) and 12 of the 60 candidates below (4 more were decided on main by
  `uDecideCM`) are still refused (no
  certificate prime below 5000, or no pair of primes for the oracle), in at most 0.8 s.

### 1. The certificate (`ConstPointCert.lean`)

On `y² = f(x)`, poles `a₁, …, a_m` (all the roots of `S`, the part of `D` prime to `f`), ordinates
`bᵢ`, the residue at `(aᵢ, ±bᵢ)` is `±cᵢ bᵢ` with `cᵢ = L(aᵢ)/S′(aᵢ) ∈ ℚ(a₁, …, a_m)`. If
`c₀ b₀ ∈ span_ℚ {cᵢ bᵢ : i ≠ 0}` then `b₀` lies in `K = ℚ(a₁, …, a_m)(bᵢ : i ≠ 0)`.

* `pCert p SZ STZ fZ rs r₀`: modulo the odd prime `p`, `S` has the `deg S` distinct simple roots
  `rs`; `r₀` is a simple root of the irreducible factor `S_T` of `a₀`; `f(r₀)` is a nonzero
  non-square and `f(r)` a nonzero square at every other root (Euler's criterion).
* **`pCert_sound`**: in `ℚ_p`: the Hensel lift `z₀` of `r₀` (a root of `S_T`), `f(z₀)` not a square,
  `f(w)` a square at every other root `w` of `S`, and `S` splits (the lifts of `rs` are all the
  roots: `root_mem_of_card`). Hensel for square roots (`sq_of_res`, Mathlib's `hensels_lemma` over
  `ℤ_p`), non-squares (`not_sq_of_res`).
* **`indep_of_padic`**: `c₀ b₀ ∉ span {cᵢ bᵢ : i ≠ 0}`: an embedding `ℚ(a₁, …, a_m) → ℚ_p` with
  `a₀ ↦ z₀` (`exists_algHom_adjoin_of_splits_of_aeval`: the minimal polynomials divide `S`, which
  splits; `minpoly.eq_of_irreducible` for `S_T(z₀) = 0`), extended to `K`
  (`exists_algHom_adjoin_of_splits'`: the minimal polynomial of `bᵢ` over `ℚ(a₁, …, a_m)` divides
  `X² − f(aᵢ)`, whose image `X² − f(w)`, `w ≠ z₀`, splits); `b₀ ∈ K` would map to a square root
  of `f(z₀)`.

The independent check in a101 (`check101.py`) was of this shape for the point `(0, √c)`; here any
pole, any field.

### 2. Abel for one functional (`ConstPointAbel.lean`)

`abel_componentL`: `abel_component` with `coord j` replaced by any `ℓ : F →ₗ[ℚ] ℚ` with integer
values `zᵢₖ` on the residues (`super_abel` with `D = 1`, `Jac.exists_extend_functional ℓ`,
`gammaAbel`, descent; `mqZ`, `negZ`, `negZ_cast`). `superLogP_sound`: the proof of `superLogN_sound`
with it: no principal multiple of the divisor of `ℓ` ⇒ not elementary.

### 3. The front end over a field never built (`ConstPoint.lean`, `ConstPointDef.lean`)

`supPtsPC` (all data given; computable): `f` squarefree of odd degree; the Hermite reduction **over
ℚ** (`hermQ`: `linSolve` on `colsS (1/2) f D S`, the system of `compData`, with rational inputs);
a proposed `L` with `S ∣ T − f L`, `deg L < deg S` (then `Q′ = (T − f L)/S = B f + B₁`); `S`
squarefree, `gcd(S, f) = 1`; `S_T` irreducible dividing `S`; `ℚ[θ]/(M₁)` with `α`, `β`:
`S_T(α) = 0`, `β² = f(α)`, `β ≠ 0`, `L(α) ≠ 0`; `pCert` with `S`, `S_T`, `f` scaled to integers
(checked: `SZ = κ_S S`, `STZ = κ_T S_T`, `fZ = d² f`); the oracle `torsOracleF` over `ℚ[θ]/(M₁)` on
`[(α, β, 2)]` answers `some none` (`pointNonTors`; hint `ptHint`, below).

**`supPtsPC_soundF`**: over any `F` (char 0, `QCoords`) containing the roots `aᵢ` of `S`
(`S = κ ∏ (x − aᵢ)`), square roots `bᵢ` of `f(aᵢ)` and a root `δ` of `M₁`, with `ι : F → Kc`:
not elementary. Nothing is evaluated over `F`: the Hermite identity is mapped (`LDS_map`); the
partial fractions `L = ∑ (L(aᵢ)/Sᵢ(aᵢ)) Sᵢ` come from Lagrange (`lagrange_split`,
`eq_of_degree_sub_lt_of_eval_finset_eq`); `component_identity` then gives the integrand as
`integrandE … [[], B] [[], B₁] a (fun i ↦ [[], [cᵢ]])` plus a derivative plus `A₀/D`; the point
`(eα, eβ)` (`e = embG M₁ δ`) is one of the `(aᵢ, ±bᵢ)` (`b` updated at `i₀`); `cᵢ ∈ ℚ(a₁, …, a_m)`
(`aeval` through `K₁.val`); `ℓ` from `Submodule.exists_dual_map_eq_bot_of_notMem`; the divisor
`2 (a_{i₀}, b_{i₀})` (the `mqZ` of `ℓ`) descends to `ℚ[θ]/(M₁)` (`principalMulN_descend`), where
`torsOracleF_spec` refutes every principal multiple.

### 4. The transfer and the route (`ConstPointRoute.lean`, `ConstPointProp.lean`)

**`kum_transferP`**: the roots of `S` in `ℚ̄`, a square root of `f` at each, a root of `M₁`, all in
one number field `ℚ[γ]/(M)` (`NFC.exists_nf`; `M` exists, it is never computed), the product form
of `S` there through `rho` (`Splits.eq_prod_roots`, `nodup_roots`), then `kum_transfer` with that
`M` and `supPtsPC_soundF` with `F = ℚ[γ]/(M)`. `kumSupPtsP`, **`kumSupPtsP_spec`** (`supPtsP_spec`:
a `true` of the route is a `true` of `supPtsPC` on some data), `certRNPP`, **`rawSoundN_certPP`**,
`Uni.uDecideSHP` (odd degree only), **`uDecideSHP_spec`**, `Uni.uDecideCP = uDecideE0G uDecideSHP`,
**`uDecideCP_spec`**. Every answer is `some false`.

Untrusted (`ConstPointProp.lean`): `PP.adjoinOne` (one root of a polynomial over the current
field: a linear factor of the norm, else a root of the least factor adjoined, as `PF.rootsAll`
without going on to the splitting field), `PP.orbitField` (`ℚ(α, β)`, cap 8), `PP.invL` (extended
Euclid), `PP.certP` (primes below 5000: `x^p mod S` for the splitting test, roots by trial on the
splitting primes, Euler's criterion), and `ptHint` (`PF.hintT`, refused over a field of degree > 4
when the multiple `t` tested over the field exceeds 8: `√(e⁵ˣ + eˣ + 1)/(e⁴ˣ + 2)` chose `t = 37` over
a field of degree 8 and ran past 40 s; with the cap it is refused in 0.6 s). The factors of `S`
are tried by increasing degree; `--nocert` runs the same code, the proposals enter only through
the checks of `supPtsPC`.

CLI (`CLI/Parse.lean`). Route definition: `PE.constPointP?` (new hunk). Chain edit, inside
`PE.constPiece?`: `constPieceE?` then (new) `constPointP?` where `uDecideCM` and `uDecideCNQ` gave
nothing. Imports: `ConstPointRoute` (Parse), the six new modules (`RischTragerBronstein.lean`).

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 6 new files; nothing existing edited but `CLI/Parse.lean` and `RischTragerBronstein.lean`)

`Sup.PC.pCert_sound`, `Sup.PC.indep_of_padic`, `Sup.abel_componentL`, `Sup.superLogP_sound`,
`Sup.lagrange_split`, `Sup.supPtsPC_soundF`, `Curves.MT.Front.kum_transferP`,
`Curves.MT.Front.kumSupPtsP_spec`, `Curves.MT.Front.rawSoundN_certPP`, `Uni.uDecideSHP_spec`,
`Uni.uDecideCP_spec` (`agents/a104/ax104.out`, after the last build). `supPtsPC_soundF` elaborates in
about 4 minutes (`maxHeartbeats 8000000`).

### Checked independently (`agents/a104/py/check104.py`, plain Python; sympy only to factor `S`)

For each of the 44 N vectors, on the quintic itself: a target factor `S_T` with a certificate prime
(`cert.py`: `S` splits modulo `p` into distinct roots, `f` a nonzero square at all of them but one
root of `S_T`) and the class of `2P − 2∞` (`P` over `S_T`) of infinite order by two primes with
incompatible orders (a101's `cantor.py`), e.g. `(11, 72)`, `(13, 21)` for `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)`
(target `(0, √3)`, certificate prime 593), `(7, 33)`, `(47, 2129)` for `√(e⁵ˣ + 2eˣ + 1)/(e⁴ˣ − 2)`
(target over `v⁴ = 2`, certificate prime 233). `agents/a104/py/check104.out`.

### Benchmarks

Final binary, clone `rtb-a104`, 2370 vectors = 2326 of main + 44 new N; two modes at a time
(default with `--total`, then `--ref` with `60 --nocert`), the Mac shared with a103 (load 5 to 7).

| mode | result | total | main (brief) | the 44 new | slowest |
|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2370, wrong 0, timeout 0 | 1134.4 s | 1089 s | 19.1 s (0.23 to 1.38) | 6.92 s `root(2x⁶+1, 6)` |
| `--total` | ok 2370, wrong 0, timeout 0, outside 0 | 1232.4 s | 1184 s | 18.6 s (0.23 to 1.35) | 6.94 s (the same) |
| `--ref` | ok 2370, wrong 0, timeout 0, outside 0 | 668.7 s | 650 s | 19.6 s (0.24 to 1.39) | 6.94 s (the same) |
| `--nocert` (`bench.py 60`) | ok 2370, wrong 0, timeout 0, outside 0 | 620.2 s | 599 s | 19.1 s (0.24 to 1.37) | 6.81 s (the same) |

Per vector against a101's outputs (`cmp.py`, 2300 common vectors): no answer changed; the common
vectors take 1079.1 → 1090.8 s (default), 1169.1 → 1180.0 (`--total`), 628.9 → 639.8 (`--ref`),
582.6 → 592.7 (`--nocert`), the load; slower by more than 0.5 s only
`exp(x)*acos(x)*acos(x+1)+exp(x)/sqrt(-x^2-2*x)` in `--total` (+2.2 s, an arcsine vector: a102's
routes, merged after a101's run; the new route is reached only where `constRefuse` refuses or in
`constN`, after `uDecideCM`, `uDecideCNQ` and `uDecideCE`). The rest of the difference to the brief's
totals is the 44 new vectors (19 s per mode) and the load. `agents/a104/b_*.out`.

| input | main | now (d / t / r / n) |
|---|---|---|
| `√(e⁵ˣ + eˣ + 3)/(e⁴ˣ − 2)` | refused (0.3 s) | N 0.58 / 0.57 / 0.59 / 0.58 |
| `√(e⁵ˣ + 2eˣ + 1)/(e⁴ˣ − 2)` (target over `v⁴ = 2`, degree 8) | refused (0.36 s) | N 1.38 / 1.35 / 1.39 / 1.37 |
| the other 6 decided quintics of the sweep (`e³ˣ ± 2`, `(eˣ − 1)(e²ˣ − 2)`) | refused (0.1 to 0.5 s) | N 0.25 to 0.7 |
| `√(e⁵ˣ + e³ˣ + 1)/(e⁴ˣ − 2)`, the 10 quartics of the sweep | refused | refused (0.2 to 0.8 s) |

### Left

1. Quartics: the per-pole statement needs a model of odd degree compatible with `y ↦ −y` (a rational
   branch point), or the cubic model's residue pairs `±ρ` at the images of `P` and `P̄` taken
   together (a target of two abscissas, `z = (1, −1, −1, 1)`, with the certificate stated through
   the birational map). `abel_componentL` and `supPtsPC_soundF` already take any `z`; the missing
   piece is the certificate in the model's coordinates.
2. Residues dependent through a norm (`f(0) = N(f(α))`): a certificate by an automorphism or a
   second prime, or a target spanning two orbits.
3. Larger orders: over fields of degree 8 the hint needs two primes with a root of `M₁` and
   reduced orders ≤ 400 (genus 2: `~p²`); `√(e⁵ˣ + e³ˣ + 1)/(e⁴ˣ − 2)` has orders 188 at 23 and > 400
   above. The test over the field at `t` is the cost (`t ≤ 8` enforced above degree 4).
4. The E side and a101's `torsMove` on general divisors (Mumford representations): not done.

## Session 26 (a105: quartics one pole at a time, the pair of images on the cubic model; 2026-12-03, clone `rtb-a105` at 8564a14)

### Result

* **Constant quartic curves whose poles need a field of degree > 8** (a104 "Left" 1). The 10 quartic
  refusals of a101's sweep and a grid of 10 quartics × 8 denominators (`e³ˣ ± 2`, `e³ˣ + 3`,
  `e³ˣ − 5`, `e³ˣ + eˣ + 1`, `e⁴ˣ ± 2`, `e⁴ˣ + 3`): 76 of the 80 are refused on main (the other 4 are
  decided N on main, one of them in 11 s). 58 of the 76 are now *not elementary* in 0.4 to 2.6 s in
  each of the four modes, including 8 of the 10 sweep refusals. They are the 58 new N vectors. The
  18 others are still refused in at most 1.1 s. None of them has a certificate prime below 5000 on
  the quartic (plain Python), see Left.
* **Why a104's certificate never existed on quartics.** a83's cubic model `W² = P(X)` (`sqModel`,
  `X = y − g(v)`) has its origin at the point `∞₊` of the quartic, so `y ↦ −y` is `Q ↦ ∞₋ − Q` on
  the model, not `W ↦ −W`. The two points `P = (α, β)`, `P̄ = (α, −β)` of the quartic go to two
  abscissas `X₁ = X(α, β)`, `X₂ = X(α, −β)`, and the residues of the model (the `W`-odd part)
  satisfy `c₁ W₁ + c₂ W₂ = 0`. So the residue at `X₁` always lies in the span of the others.
* **The fix: a target of two abscissas, certified on the quartic.** The functional `ℓ` is 1 on
  `ρ = c₁ W₁ = c₂ (−W₂)`, the residue at `(X₁, W₁)` and at `(X₂, −W₂)`, and 0 on every other
  residue of the model. In `abel_componentL`, `z` is `(1, −1)` on both abscissas, the divisor
  `mqZ` is `2 (X₁, W₁) + 2 (X₂, −W₂)` (the class of `2 (P − P̄)` on the quartic), and the oracle
  tests it over `ℚ(α, β)`. `ℓ` exists when `ρ` is outside the span of the model's other residues.
  The model's abscissas generate `α` and `β`, so no field argument works on the model. That is
  certified on the quartic: a104's prime certificate for the poles `S_q` of the quartic gives a
  field `L′ ∋ α₁, …, α_m′, βⱼ (j ≠ j₀)` without `β_{j₀}`. Identities checked over `ℚ` put every
  other residue of the model in `L′`, and `ρ = U(α) + V(α) β` with `V(α) ≠ 0` keeps `ρ` out of it.
* The remaining tasks were not started: the elementary side (task 2) and the residues tied by a
  norm (task 3). See Left.

### 1. The bridge (`QuartPointDef.lean`)

The maps are data (`QD`), proposed and never trusted. The forward map is
`X = (X₀ + X₁ y)/X_d`, `W = (W₀ + W₁ y)/W_d` (rational in `v`, linear in `y`). The backward map is
`v = V_n/V_d`, `y = Y_n/Y_d` (`V_n`, `Y_n` in `ℚ[X][W]/(W² − P)`). Arithmetic in
`ℚ[X][W]/(W² − P)` is done on pairs (`LY`, `lyAdd`, `lyMul`, `cpow`). The homogeneous Horner scheme
`lyHom` computes `p(num/den) denᵏ`. **`evLY_hom`** evaluates it at a point `(z, w)`, `w² = P(z)`.
`revOK P S L d` checks the following:

* the backward map lands on `y² = q(v)`: `q(V) Y_d² V_dᵏ` against `Y_n² V_dᵏ`, as `LY` identities;
* the forward map of the backward map is the identity: `X₀(V) Y_d + X₁(V) Y_n = X · X_d(V) Y_d`
  (homogenised), and the same for `W`;
* `S ∣ L · (U² − V² P)`, where `(U, V) = S_q(V_n/V_d) V_dᵏ`: the poles of the model with a nonzero
  residue go back to roots of `S_q`;
* `gcd(S, V_d) = gcd(S, Y_d) = gcd(S_q, X_d) = gcd(S_q, W_d) = 1` (`gcdOne`, **`gcdOne_root`**).

**`rev_point`** states what `revOK` gives at a pole `(z, w)` of the model with `L(z) ≠ 0`: one of
`s = ±w` and a point `(α, β)` of the quartic with `S_q(α) = 0`, `β² = q(α)`,
`z X_d(α) = X₀(α) + X₁(α) β` and `s W_d(α) = W₀(α) + W₁(α) β`.

`tgtOK` makes the checks over `ℚ[θ]/(M₁)`: `S_T(α) = 0`, `β² = q(α)`, `β ≠ 0`; `X₁, X₂, W₁, W₂`
are computed by the forward map at `(α, ±β)` (`qX`, `qW`); `S(Xᵢ) = 0`, `Wᵢ² = P(Xᵢ)` and
`X₁ ≠ X₂`; the pair relation `L(X₁) W₁ S′(X₂) + L(X₂) W₂ S′(X₁) = 0`; the decomposition
`L(X₁) W₁ = S′(X₁) (U(α) + V(α) β)`, `V(α) ≠ 0`. Then `pairNonTors` runs a99's `torsOracleF` (the
hint `ptHint`) on `[(X₁, W₁, 2), (X₂, −W₂, 2)]`. `supPtsQC f A D d t` is a104's model checks
(Hermite over `ℚ`, `L`, `S ∣ T − f L`, squarefree, odd degree, `gcd(S, f) = 1`), the quartic's
checks (`S_q` squarefree, `S_T` irreducible and dividing `S_q`, the scalings, `pCert`), `revOK`, and
`tgtOK`.

### 2. Soundness over a field that is never built (`QuartPoint.lean`)

* **`field_of_padic`**: the proof of a104's `indep_of_padic`, stopped at the field. From the facts
  of `pCert_sound`, there is `L′ : IntermediateField ℚ F` with every `aᵢ` in `L′`, every `bᵢ`
  (`i ≠ i₀`) in `L′`, and `b_{i₀}` not in `L′` (`(adjoin K₁ Sb).restrictScalars ℚ`).
* **`pair_mem`**: from `rev_point`, `L(aᵢ)/S′(aᵢ) · bᵢ ∈ L′` for every pole of the model outside the
  pair. If `L(aᵢ) = 0` the term is 0. Otherwise the point goes back to `(αⱼ, ±βⱼ)`. The case
  `j = j₀` would give `aᵢ ∈ {X₁, X₂}`. For `j ≠ j₀`, `aᵢ` and `±bᵢ` are rational expressions in
  `αⱼ, βⱼ ∈ L′`.
* **`supPtsQC_soundF`**: a104's `supPtsPC_soundF` with these changes. `cᵢ = L(aᵢ)/S′(aᵢ`) (the
  derivative of the product form). The ordinates are updated at both indices (`b′ = W₁` at `i₁`,
  `−W₂` at `i₂`) and at `j₀` on the quartic (`β′ = β₀`). `ρ ∉ span{cᵢ b′ᵢ : i ∉ pair}`, because the
  span is in `L′` and `ρ = U(α_{j₀}) + V(α_{j₀}) β₀` would put `β₀` in `L′`. `ℓ` comes from
  `Submodule.exists_dual_map_eq_bot_of_notMem`. `zz` is `(1, −1)` on `i₁, i₂`, and `mqZ` is 2 at
  `(i₁, 0)` and `(i₂, 0)`. Any principal multiple restricts to the two-point family `Fin 2`. It
  descends along `embG` (`principalMulN_descend`) to `ℚ[θ]/(M₁)`, where `torsOracleF_spec` refutes
  it (`gammaL` of `![X₁, X₂]`, `![W₁, −W₂]` is the list given to the oracle). The rest is
  `superLogP_sound` and the decomposition, unchanged. Elaboration takes about 4.5 minutes
  (`maxHeartbeats 16000000`). Two pitfalls: `subst` and `tauto` in the big context timed out
  (`rw` and `Or.elim` instead).

### 3. The transfer and the route (`QuartPointRoute.lean`, `QuartPointProp.lean`)

* **`kum_transferQP`**: a104's `kum_transferP` with a second set of roots. `NFC.exists_nf` gives
  one number field containing the roots of `S` (model) with square roots of `f`, the roots of `S_q`
  with square roots of `q`, and a root of `M₁`. The two product forms come through `rho`.
* `kumSupPtsQP`, **`kumSupPtsQP_spec`**, `certRNQP`, **`rawSoundN_certQP`**, `Uni.uDecideSHQP d`
  (the model's decider; **`uDecideSHQP_spec`** holds for every `d`), `Uni.uDecideQ4P`. The quartic
  `q` and its poles `S_q` come from its own `kumData`. Then `QPP.quartPropP` (a83's model) and
  `QPP.qdOf` (the bridge, from the model's `UE` data by `QPP.toW`, an evaluator into
  `EllAlgo.WEl`), then `biratRun (uDecideSHQP d)`; **`uDecideQ4P_spec`** follows from
  `biratRun_spec`. `Uni.uDecideCQP = uDecideE0G uDecideQ4P`, **`uDecideCQP_spec`**. Every answer is
  `some false`.
* Untrusted (`QuartPointProp.lean`): `QPP.quartPropP` is `Q4.quartProp` with the Möbius centre `x₀`
  taken off the poles. On `√(2e⁴ˣ + eˣ + 1)/(e³ˣ + 2)`, `x₀ = 0` is a pole and `gcd(S_q, X_d) ≠ 1`;
  `x₀ = 1` (`q(1) = 4`) works. `QPP.utvt` computes `U`, `V` in `(ℚ[v]/(S_T))[y]/(y² − q)`. The first
  version used `WEl` arithmetic with gcd reductions and took 2 s on `2e⁴ˣ` models; this one takes a
  few ms. `supPtsQP` takes the factors of `S_q` by increasing degree, a104's `PP.certP` (below
  5000), `PP.orbitField` (cap 8), `utvt`, then `supPtsQC`.

CLI (`CLI/Parse.lean`). Route definition: `PE.constQuartP?` (new hunk). Chain edit, inside
`PE.constPiece?`: `constPieceE?`, `constPointP?`, then (new) `constQuartP?`. Imports:
`QuartPointRoute` (Parse), the four new modules (`RischTragerBronstein.lean`). `--nocert` runs the
same code. The proposals (`quartPropP`, `qdOf`, `certP`, `orbitField`, `utvt`, the hints) enter only
through `biratRun`'s zero tests, `revOK`, `pCert`, `tgtOK` and the oracle's checks.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 4 new files; nothing existing edited but `CLI/Parse.lean` and `RischTragerBronstein.lean`)

`Sup.QP.evLY_hom`, `Sup.QP.gcdOne_root`, `Sup.rev_point`, `Sup.field_of_padic`, `Sup.pair_mem`,
`Sup.supPtsQC_soundF`, `Sup.supPtsQP_spec`, `Curves.MT.Front.kum_transferQP`,
`Curves.MT.Front.kumSupPtsQP_spec`, `Curves.MT.Front.rawSoundN_certQP`, `Uni.uDecideSHQP_spec`,
`Uni.uDecideQ4P_spec`, `Uni.uDecideCQP_spec` (`agents/a105/ax105.out`, after the last build).
`lake build rtb` after the change of `QuartPointProp.lean`: 57 s.

### Checked independently (`agents/a105/py/check105.py`, plain Python; sympy only to factor `S`)

The check is on the quartic itself, not the cubic model. For each of the 58 N vectors there is a
target factor `S_T` of `S_q` with a certificate prime (a104's `cert.py`, below 5000), and
`P − P̄` (`P` over `S_T`) has infinite order. The order uses a96's `check96.py`: the ranks of the
Riemann–Roch systems on `y² = q`, two primes with incompatible orders. Examples: `(17, 4)`,
`(23, 31)` for `√(2e⁴ˣ + eˣ + 1)/(e³ˣ + 2)` (certificate prime 43); `(11, 2)`, `(23, 25)` for
`√(e⁴ˣ + 2e³ˣ + eˣ + 1)/(e³ˣ + 2)` (31). All 58 pass (`agents/a105/check105.out`). The decided set
equals the Python-checked set among the 76 candidates refused on main.

### Benchmarks

Final binary, clone `rtb-a105`, 2444 vectors = 2386 of main + 58 new N. Modes run two at a time
(default with `--total`, then `--ref` with `60 --nocert`); the Mac was shared with a106.

| mode | result | total | the old vectors | main (brief) | the 58 new | slowest |
|---|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2444, wrong 0, timeout 0 | 1227.2 s | 1165.9 s | 1130 s | 55.3 s (0.41 to 2.60) | 6.86 s `root(2x⁶+1, 6)` |
| `--total` | ok 2444, wrong 0, timeout 0, outside 0 | 1323.1 s | 1260.0 s | 1223 s | 53.7 s (0.43 to 2.47) | 7.19 s (the same) |
| `--ref` | ok 2444, wrong 0, timeout 0, outside 0 | 742.0 s | 686.6 s | 677 s | 55.0 s (0.44 to 2.49) | 7.17 s (the same) |
| `--nocert` (`bench.py 60`) | ok 2444, wrong 0, timeout 0, outside 0 | 692.2 s | 637.0 s | 628 s | 54.7 s (0.43 to 2.47) | 6.73 s (the same) |

Per vector against a104's outputs (`cmp.py`, 2361 common vectors), no answer changed. The common
vectors take 1128.3 → 1139.7 s (default), 1223.0 → 1234.8 (`--total`), 668.3 → 672.7 (`--ref`),
619.7 → 623.4 (`--nocert`). Slower by more than 0.5 s: only
`sqrt(exp(5*x)-exp(3*x)+log(x)^2)/(log(x)*(exp(x)-1))` (+0.51, default) and
`log(x)*tan(x^2 + x)^3` (+0.56, `--total`). Both are load: the new route is reached only after
`uDecideCM`, `uDecideCNQ`, `constPieceE?` and `constPointP?` give nothing on a constant curve.
`agents/a105/b_*.out`.

| input | main | now (d / t / r / n) |
|---|---|---|
| `√(2e⁴ˣ + eˣ + 1)/(e³ˣ + 2)` (Möbius model, `x₀ = 1`) | refused (0.5 s) | N 1.13 / 1.11 / 1.09 / 1.11 |
| `√(e⁴ˣ + 2e³ˣ + eˣ + 1)/(e³ˣ + 2)` | refused (0.3 s) | N 0.61 / 0.58 / 0.60 / 0.59 |
| `√(e⁴ˣ + 3eˣ + 1)/(e³ˣ − 2)` | refused (0.25 s) | N 0.58 / 0.57 / 0.57 / 0.58 |
| `√(e⁴ˣ + e³ˣ + 1)/(e⁴ˣ − 2)`, `√(e⁴ˣ + e³ˣ + 2)/(e⁴ˣ − 2)`, `√(e⁴ˣ + e³ˣ + eˣ + 3)/(e⁴ˣ − 2)` (target over `v⁴ = 2`, field of degree 8) | refused (0.6 s) | N 1.12 to 1.40 in each mode |
| `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ + 2)` (target `(0, √3)`, degree 2) | refused (0.2 s) | N 0.43 / 0.45 / 0.45 / 0.43 |
| `√(e⁴ˣ − e³ˣ + 1)/(e³ˣ + 2)` | refused (0.3 s) | N 0.71 / 0.70 / 0.71 / 0.70 |
| `√(e⁴ˣ + e³ˣ + eˣ + 3)/(e³ˣ + 2)`, `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ − 2)` | refused | refused (0.4 to 0.6 s) |
| the slowest new: `√(2e⁴ˣ + eˣ + 1)/(e⁴ˣ − 2)` | refused (1.0 s) | N 2.60 / 2.47 / 2.49 / 2.47 |

### Left

1. **Residues tied by a norm** (a104 "Left" 2; task 3, not done). The 18 refusals: over the target
   orbit `S_T`, the norm `N = ∏ q(αⱼ)` is a rational square in 5 of them (`N = 1, 9, 9, 9, 841`). In
   8 of them it lies in the square class of `q(0) ∈ {2, 3}`
   (`N = 8, 968` with `q(0) = 2`; `N = 3, 27, 27, 27, 48, 48` with `q(0) = 3`). In the other 5
   it is in another class (`−1`, `−1`, `−81`, `75`, `8`, all with `q(0) = 1`). In the first two cases one
   ordinate lies in the field of the others (including `√q(0)`), so no one-pole functional exists
   for any target. In the last 5 no certificate prime was found below 5000 (a parity obstruction
   when the class is in the splitting field of `S_T`). The functional must span the orbit, with
   integer values on all of `ρⱼ = c(αⱼ) βⱼ` (for example a trace-like form). That needs
   `abel_componentL` with a divisor over a field of degree up to `2·deg S_T`, plus an independence
   certificate for the orbit against the other poles.
2. **The elementary side** (task 2, not done). An *elementary* answer needs every component torsion
   and the logarithms built: a101's `superFrontPts`, which runs over the field of all the poles. The
   per-pole routes never build that field, so there is no cheap E side. A rational residue span
   (`log(p + √A) − ½ log D` with `D` of large splitting field) would need a principality test on a
   divisor defined over `ℚ` (Mumford pair `(D, p)`) instead of point by point.
3. a101's `torsMove` for general divisors: not done.
4. The quartic route takes the first factor of `S_q` with a certificate and a field of degree at most
   8. A quartic whose only certifiable orbit gives a field of degree above 8 is refused.

## Session 27 (a108: a rational pole separated by a trace; the elementary side by a Mumford pair over ℚ; 2026-12-03, clone `rtb-a108` at 0656cb4)

### Result

* **The 18 quartics a105 refused, and the 12 quintics a104 refused** (a105 "Left" 1, a104 "Left" 2,
  3). 28 of the 30 are now *not elementary* in 0.21 to 1.6 s in each of the four modes (main:
  refused in 0.2 to 1.1 s). They are the 28 new N vectors. The other two are still refused (see
  Left).
* **Why the one-pole certificate could not exist, and what replaces it.** In all 30 the poles are
  `v = 0` (from `dx = dv/v`) and one irrational orbit `S_T` (`e³ˣ ± 2`, `e³ˣ − 5`, `e³ˣ + eˣ + 1`,
  `e⁴ˣ ± 2`, `e⁴ˣ + 3`). a104/a105 certify `β₀ ∉ ℚ(all poles, the other ordinates)`; when the norm
  `∏ q(αⱼ)` over the orbit is in the square class of `q(0)` (including `q(0) = 1`, `N` a square)
  that fails, for every target. But the residues are still independent: the target is now the
  **rational** pole `(0, β₀)`, `β₀ = √q(0)`, and the functional is the **trace**
  `ℓ(x) = Tr(x/β₀)` over a finite subfield containing everything. Every other residue is
  `c(α) β` with `c ∈ ℚ(α)`, `β² = q(α)`; when `q(α)/q(0)` is not a square in `ℚ(α)`, `β/β₀` has
  trace `0` over `ℚ(α)` and `ℓ(c(α) β) = 0`; `ℓ(r₀ β₀) = [K : ℚ] r₀ ≠ 0`. That holds whatever the
  multiplicative relations between the ordinates of the orbit, so the norm obstruction is gone.
  "`q(α)/q(0)` not a square in `ℚ(α)`" is certified at one small prime per factor (a simple root
  `r` of `S_k` modulo `p` where `q(0) q(r)` is a non-residue: 3 to 31 here). The divisor of `ℓ` is
  `(0, β₀) − (0, −β₀)`, over `ℚ(β₀)` (degree ≤ 2), and the oracle certifies it non-torsion
  (genus 2: orders `(3, 5)`, `(7, 19)` on `y² = v⁵ + v³ + 1`; genus 1 on the model).
* On the cubic model of a quartic, the residues of the model are not given as `c(α) β`: they are
  shown **odd in `y`** by an identity of the forward map checked modulo each factor `S_k` (`oddOK`:
  `L(X(v, y)) W(v, y) = S′(X(v, y)) V_k(v) y` in `(ℚ[v]/(S_k))[y]/(y² − q)`, homogenised), so a
  model residue above `(α, β)` is `± V_k(α) β` (`oddOK_eval` with `rev_point`).
* **The elementary side** (task 2): *elementary* answers where the field of the poles is too big
  to build, when the residue divisor is a **Mumford pair over `ℚ`** (`(S_T, Y₀)`, `A ≡ Y₀²`
  modulo `S_T`): `U = p + q √A` vanishing on it is found by linear algebra over `ℚ` (modulo
  `S_T`, no root of `S_T` computed), and `e = c (U′/U − Ū′/Ū)/2 + e′` is checked by the library's
  relation check (`REL.relCheck`, normal forms). 37 new E vectors
  `d/dx [log(p + √A) − ½ log D]`, `A = p² − D` (degree 3 or 4), `D ∈ {e⁴ˣ + eˣ + 1, e⁴ˣ − eˣ + 2,
  e⁴ˣ + 2eˣ + 2}` (splitting field of degree 24) or `{e⁴ˣ ± 2, e⁴ˣ + 3}` (degree 8): *elementary*
  in about 0.1 s in the four modes (main, default mode: 7 refused, 27 "no answer within the time
  limit" at 16 s, 3 not ended in 20 s). They are the 37 of a grid of 74 (10 denominators × 9
  numerators `p`, `A` squarefree of degree 3 to 5) that main did not answer; the other 37 were
  already *elementary* on main.
* Task 3 (a101's `torsMove` for general divisors): not started.

### 1. The trace (`TraceCert.lean`)

* **`trace_odd`**: in a finite extension `K/ℚ`, `t` integral, `u² = Q(t)`, `Q(t)` not a square in
  `ℚ(t)` (stated as `∀ r, r(t)² ≠ Q(t)`, which is the same since `ℚ⟮t⟯ = ℚ[t]`): `Tr(c u) = 0` for
  `c = P₁(t)/P₂(t)`. Proof: `minpoly_{ℚ(t)} u = X² − Q(t)` (`X_pow_sub_C_irreducible_of_prime`),
  `trace_eq_finrank_mul_minpoly_nextCoeff`, `Algebra.trace_trace` through `ℚ⟮t⟯`.
* **`indep_of_trace`** (and **`indep_of_trace'`**, zeros allowed): in any field `F` of
  characteristic 0, `γ² = q₀ ∈ ℚ*`, `r₀ ∈ ℚ*`, a finite family `yᵢ = P₁ᵢ(tᵢ)/P₂ᵢ(tᵢ) wᵢ`,
  `wᵢ² = Qᵢ(tᵢ)`, `Qᵢ(tᵢ)/q₀` not a square in `ℚ(tᵢ)`: `r₀ γ ∉ span_ℚ {yᵢ}`. The relation is
  carried into `K₂ = ℚ⟮γ, tᵢ, wᵢ⟯` (`finiteDimensional_adjoin`), divided by `γ`, and the trace of
  `K₂/ℚ` is taken (`trace_algebraMap`: `[K₂ : ℚ] r₀ ≠ 0`).
* `nsCert p S_kZ gZ r` (Hensel: `Jac.hensel_root_red`; Euler: `ZMod.euler_criterion`;
  `PC.not_sq_of_res`), **`nsCert_sound`**: for a root `t` of the irreducible `S_k`,
  `s(t)² q₀ ≠ Q(t)` (the minimal polynomial divides `s² q₀ − Q`, so the Hensel lift `z` is a root,
  and `g(z) = κ_g Q(z) = (q₀ t₀ s(z))²` with `κ_g = q₀ t₀²` would be a square). `FC`, `facsOK`,
  `prodL`, `facs_root`, `facsOK_mem`, **`facs_ns`**.

### 2. Odd degree (`ConstTrace.lean`, `ConstTraceRoute.lean`)

* `TD`, `othersOK` (`(x − a₀) ∏ S_k = κ S`, the certificates), **`othersOK_ns`**; `supPtsTC`: a104's
  checks of the Hermite reduction over `ℚ` and of `L`, `S(a₀) = 0`, `L(a₀) ≠ 0`, `othersOK`,
  `ℚ[θ]/(M₁)` with `β² = f(a₀)`, `β ≠ 0`, `pointNonTors` on `2 (a₀, β)`.
* **`supPtsTC_soundF`**: a104's `supPtsPC_soundF` with the independence from
  `indep_of_trace` (`c_{i₀} = r₀ = L(a₀)/S′(a₀) ∈ ℚ*`, `cᵢ = L(aᵢ)/S′(aᵢ)`, `S′(aᵢ) = Sᵢ(aᵢ)` from
  the product form). Elaboration about 4 minutes.
* `supPtsT` (untrusted proposals: the linear factors of `S` as targets, `ZFB.factorZB`,
  `TP.certNS` below 2000, `PP.orbitField` for `ℚ(√f(a₀))`), `supPtsTC_facts`, `supPtsT_spec`,
  **`kum_transferT`**, `kumSupPtsT`, **`kumSupPtsT_spec`**, `certRNPT`, **`rawSoundN_certPT`**,
  `Uni.uDecideSHT` (the oracle's hint with the first 4 good primes, then 12: with 12 the hint
  costs 3 s on `y² = v⁵ + v³ + 1` (Cantor orders to 400 at 12 primes in genus 2), with 4 it costs
  0.1 s), **`uDecideSHT_spec`**, `Uni.uDecideCT`, **`uDecideCT_spec`**.

### 3. Quartics (`QuartTrace.lean`, `QuartTraceRoute.lean`)

* `QTD` (a `TD` for the quartic's poles `S_q`, the odd parts `V_k`, `v₀`), `oddOK`,
  **`oddOK_eval`** (`evLY_hom` at `(α, β)`), `tgtTOK` (a105's `tgtOK` with `α = a₀` rational and
  `c₁ W₁ = v₀ β`, `v₀ ∈ ℚ*`), `supPtsQTC`.
* **`supPtsQTC_soundF`**: a105's `supPtsQC_soundF` without the poles of the quartic: each model
  pole `i` outside the pair with `L(aᵢ) ≠ 0` goes back (`rev_point`) to `(α′, β′)`, `S_q(α′) = 0`;
  `α′ = a₀` would put `aᵢ` at `X₁` or `X₂`; otherwise `α′` is a root of a factor `S_k`, whose
  certificate and `oddOK_eval` give `cᵢ bᵢ = ±V_k(α′) β′` with `q(α′)/q₀` not a square in
  `ℚ(α′)`; `indep_of_trace'`. Elaboration about 5 minutes.
* `supPtsQT` (proposals: a105's `QPP.utvt` for the `V_k` and `v₀`), `supPtsQTC_facts`,
  `supPtsQT_spec`, **`kum_transferQT`** (a104's transfer: only the model's poles),
  `kumSupPtsQT`, **`kumSupPtsQT_spec`**, `certRNQT`, **`rawSoundN_certQT`**, `Uni.uDecideSHQT`,
  **`uDecideSHQT_spec`**, `Uni.uDecideQ4T` (`biratRun`), **`uDecideQ4T_spec`**, `Uni.uDecideCQT`,
  **`uDecideCQT_spec`**.

### 4. The elementary side by a Mumford pair (`RelMum.lean`)

Untrusted: `RelPM.sqrtMod` (a root of `X² − A(θ)` in `ℚ[θ]/(S_T)`, `PP.adjoinOne` with cap 0),
`rowsOrb` (`p + q Y₀ ≡ 0` modulo `S_T`), `searchM` (the degrees as in `RelPE.searchU`, with
`rowsInf` at infinity in even degree), `tryUM`/`propUM` (`RelPE.tryU`/`propU` with the norm
allowed to contain `S_T`: `tryU` required `p² − A q² = κ tᵐ ∏ (t − cⱼ)^{nⱼ}` with rational `cⱼ`),
`relPropM`. Proved: `uDecideRelM`, **`uDecideRelM_ok`** (as `uDecideRelE_ok`: `relE_spec`,
`relRun_ok`), `uDecideRelMX`, **`uDecideRelMX_spec`**.

### CLI (`CLI/Parse.lean`)

Route definitions (new hunks): `PE.constRelM?` (before `relPE`), `PE.constTrace?` (`uDecideCT`,
then `uDecideCQT`). Chain edits: in `relPE`, `constRelM?` when `uDecideRelXEWK` and
`uDecideKapRel` give nothing (so it runs early, as the other relation routes: it fails in
milliseconds when no orbit has a square root of `A`); in `PE.constPiece?`, `constTrace?` after
`constQuartP?`. Imports: `QuartTraceRoute`, `RelMum` (Parse), the seven new modules
(`RischTragerBronstein.lean`). `--nocert` runs the same code; the proposals (`factorZB`, `certNS`,
`orbitField`, `utvt`, the hints, `relPropM`) enter only through `irredQ`, `nsCert`, `othersOK`,
`oddOK`, `revOK`, `tgtTOK`, the oracle's checks and `relCheck`.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 7 new files; nothing existing edited but `CLI/Parse.lean` and `RischTragerBronstein.lean`)

`Sup.TC.trace_odd`, `Sup.TC.indep_of_trace`, `Sup.TC.indep_of_trace'`, `Sup.TC.nsCert_sound`,
`Sup.TC.facs_ns`, `Sup.TC.facsOK_mem`, `Sup.othersOK_ns`, `Sup.supPtsTC_soundF`,
`Curves.MT.Front.kum_transferT`, `Curves.MT.Front.kumSupPtsT_spec`,
`Curves.MT.Front.rawSoundN_certPT`, `Uni.uDecideSHT_spec`, `Uni.uDecideCT_spec`,
`Sup.oddOK_eval`, `Sup.supPtsQTC_soundF`, `Curves.MT.Front.kum_transferQT`,
`Curves.MT.Front.kumSupPtsQT_spec`, `Curves.MT.Front.rawSoundN_certQT`, `Uni.uDecideSHQT_spec`,
`Uni.uDecideQ4T_spec`, `Uni.uDecideCQT_spec`, `Uni.uDecideRelM_ok`, `Uni.uDecideRelMX_spec`
(`agents/a108/ax108.out`, after the last build).

### Checked independently (`agents/a108/py/`, plain Python; sympy only to factor `S` and for the E vectors)

* N (`check108.py`, `check108.out`), on the curve itself (the quartic, not the model): the
  certificate of each other factor (`tcert.py`: a simple root of `S_k` mod `p` with `q(0) q(r)` a
  non-residue, e.g. `v³ + v + 1` at `(3, 1)`, `v⁴ − 2` at `(31, 15)`), and `P₀ − P̄₀` of infinite
  order: quartics by a96's `check96.py` (ranks; e.g. `(3, 4)`, `(5, 5)` on
  `y² = v⁴ + 2v³ + v + 1`), quintics by a104's `cantor.py` (e.g. `(7, 14)`, `(17, 251)` on
  `y² = v⁵ + v² + 2`). All 28 pass.
* E (`echeck108.py`, `echeck108.out`): sympy differentiates `log(p + √A) − ½ log D` in `x` and
  subtracts the integrand: 0 symbolically and at three points, for all 37.

### Benchmarks

Final binary, clone `rtb-a108`, 2527 vectors = 2462 of main + 65 new (28 N, 37 E); two modes at
a time (default with `--total`, then `--ref` with `60 --nocert`), the Mac shared with a107.

| mode | result | total | the 2462 of main | main (brief) | the 65 new | slowest |
|---|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2527, wrong 0, timeout 0 | 1241.3 s | 1213.9 s | 1202 s | 27.4 s (N 0.21 to 1.56, E 0.07 to 0.14) | 6.96 s `root(2x⁶+1, 6)` |
| `--total` | ok 2527, wrong 0, timeout 0, outside 0 | 1341.3 s | 1313.5 s | 1296 s | 27.7 s (N 0.22 to 1.58, E 0.07 to 0.14) | 6.89 s (the same) |
| `--ref` | ok 2527, wrong 0, timeout 0, outside 0 | 759.7 s | 731.7 s | 746 s | 28.0 s (N 0.24 to 1.60, E 0.07 to 0.13) | 6.67 s (the same) |
| `--nocert` (`bench.py 60`) | ok 2527, wrong 0, timeout 0, outside 0 | 711.2 s | 683.7 s | 695 s | 27.5 s (N 0.23 to 1.57, E 0.07 to 0.13) | 6.59 s (the same) |

Per vector against a106's outputs (`cmp.py`, 2395 common vectors) and a105's (2435): no answer
changed. Against a106: 1163.1 → 1153.7 s (default), 1259.8 → 1249.8 (`--total`), 700.1 → 676.7
(`--ref`), 650.4 → 629.1 (`--nocert`); slower by more than 0.5 s only
`sqrt(exp(5*x)-exp(3*x)+log(x)^2)/(log(x)*(exp(x)-1))` in `--total` (+0.58; 0.71 s *faster* in
the default mode: load). Against a105, `--total` shows two arcsine vectors slower (+2.1, +1.05):
a106's routes, merged after a105, not in a106's comparison. Faster: a101's E vectors
`d/dx [log(p + √A) − ½ log D]` (0.35 to 0.6 s each): `relPE` now answers them by the Mumford pair
before `uDecideCE` builds the field of the poles. `agents/a108/b_*.out`.

| input | main | now (d / t / r / n) |
|---|---|---|
| `√(e⁴ˣ + e³ˣ + 1)/(e³ˣ + eˣ + 1)` (q(0) = 1, `N = 9`) | refused (0.6 s) | N 0.82 / 0.82 / 0.81 / 0.83 |
| `√(e⁴ˣ + e³ˣ + eˣ + 3)/(e⁴ˣ + 3)` (`N = 48 ∈ 3 ℚ*²`) | refused (1.1 s) | N 1.56 / 1.58 / 1.60 / 1.57 |
| `√(e⁵ˣ + e³ˣ + 1)/(e⁴ˣ − 2)` (a104 "Left" 3: orders too large over the field of degree 8) | refused (0.6 s) | N 0.60 / 0.60 / 0.61 / 0.60 (target `(0, 1)` over `ℚ`) |
| the 28 N vectors | refused (0.2 to 1.1 s) | N 0.21 to 1.60 s |
| `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ − 2)`, `√(e⁵ˣ − eˣ + 2)/(e³ˣ + 2)` | refused | refused (0.2 to 0.6 s) |
| the 37 E vectors (`D = e⁴ˣ + eˣ + 1`, …) | 7 refused, 30 no answer in 16 s | E 0.07 to 0.14 s |

### Left

1. **All residues on one line.** `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ − 2)` (`q ≡ 3` modulo `v³ − 2`: every
   residue is a rational multiple of `√3`) and `√(e⁵ˣ − eˣ + 2)/(e³ˣ + 2)` (`f(α)/2` a square in
   `ℚ(α)`): the functional is forced to be nonzero on the whole orbit, its divisor is
   `−3 (0, √3) + ∑ (αⱼ, √3) − conj.`, defined over `ℚ(√3)` but with points over the splitting
   field (degree 6, 12 with `√3`). The oracle would need Mumford representations (Cantor over
   `ℚ(√3)` with the reduction modulo `p` of a Mumford pair). Still refused.
2. **Targets of degree > 1.** The trace route needs a rational pole. With all poles irrational and
   the norm obstruction, a target orbit with `q(α) = s p(α)²` gives the orbit sum, again a Mumford
   pair; same oracle as 1.
3. **E side**: one orbit, the divisor once (`N = 1`; multiples need the Hensel lift of `Y₀` modulo
   `S_Tᴺ`), no rational pole mixed with the orbit; orbits without a square root of `A` modulo
   `S_T` (the divisor not over `ℚ`) still go to `uDecideCE` (field of degree ≤ 8) or fail.
4. a101's `torsMove` for general divisors: not done.

## Session 28 (a109: divisors given by Mumford pairs over ℚ, the trace functional on whole orbits; 2026-12-03 to 12-09, clone `rtb-a109` at 22dcc19)

### Result

* **a108's two remaining refusals are decided.** `√(e⁵ˣ − eˣ + 2)/(e³ˣ + 2)` and
  `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ − 2)` are *not elementary* in all four modes (2.6 s and 1.2 s; main:
  refused in 0.2 to 0.7 s).
* **28 more quintics are decided** from a grid of 216 (`agents/a109/ncands109.txt`). They are
  `√f(eˣ)/S(eˣ)` with `f = q₀ w² + S h`, `h(0) = 0`, `S ∈ {e³ˣ ± 2, e³ˣ + 3, e³ˣ + eˣ + 1}`, and all of
  them were refused on main. Together with the two targets these are the **30 new N vectors**,
  0.7 to 3.4 s.
* **The elementary side for sums of orbits** (task 2). `U = p + q√A` now vanishes on
  `∑ nₖ (Sₖ, ±Yₖ)`: several orbits, rational poles among them, multiplicities up to 4. It is found
  over `ℚ` by Hensel lifts, the Chinese remainder theorem and a108's `searchM`, then checked by
  `relCheck`. There are **21 new E vectors** `d/dx [log(p + √A) − ½ log((eˣ − r) D)]`
  (`D` a quartic with splitting field of degree 24, a rational pole `eˣ = r` and the orbit of `D`
  each once), 0.17 to 1.4 s, from a grid of 101 (`py/evec109.py`). Main refused all 21. Of the
  rest, 36 of the 67 mixed vectors were already *elementary* on main and 10 are still refused; the
  34 vectors with `Nm = D²` (one orbit twice) were all already *elementary* on main through other
  routes.
* Task 3 (a101's `torsMove` for general divisors) was not started.

### 1. The Mumford oracle (`MumRed`, `MumTest`, `MumTors`, `MumSound`, `MumProp`)

The setting is `y² = f`, `f ∈ ℚ[x]` squarefree of odd degree, and a divisor
`Γ = ∑ₖ mₖ ∑_{uₖ(α)=0} (α, wₖ(α))` given by components `(uₖ ∈ ℤ[x], wₖ ∈ ℚ[x], mₖ)` with
`uₖ ∣ wₖ² − f`. Its points lie in the splitting field of the `uₖ`, which is never built.

* `MR.principal_reduce`: a principal multiple over `ℚ_p` reduces to a principal multiple
  modulo `p` (integral normalisation of the function `W(x, y)`).
* `MR.PrincipalMulN.twist` (`y ↦ c y`), `restrict` (points of multiplicity 0 are dropped),
  `unscale`; `vanish_of_mum`, `principal_of_mum` (the Mumford form of the principality test).
* `MO.posTest` / **`principal_of_posTest`**: `m Γ̄` is principal modulo `p` when
  `U = ∏ (x − r)^{m mₖ}`, `U ∣ V² − f` and `U ∣ A + B V` hold, with the degree bounds. Both
  divisibilities are checked **by proposed quotients** (`V² − f = Q₁ U`, `A + B V = Q₂ U`, one
  product each). The first version used `CPoly.divMod`, which is cubic, because its step
  multiplies by a monomial list: a pair of orders around 200 cost 40 s; with the quotients it
  costs 0.25 s.
* `MO.negTest` / **`negTest_sound`**, `not_principal_of_negTest`: `t Γ̄` is not principal (a rank
  test on the columns `xⁱ mod Uₜ`, `xⁱ V mod Uₜ`).
* `MO.pOKF` (one prime: every `uₖ` splits into distinct simple roots, the ordinates are nonzero,
  base points and non-speciality as in `supCheckR`), **`pOKF_facts`**, `pOKF_split` (Hensel,
  `comp_lifts`: the field of the points embeds in `ℚ_p`), `negOK`, `mumCheck` (two primes,
  `t = gcd(m_p p^{m_p+m_q}, m_q q^{m_p+m_q})`).
* **`MO.mumCheck_sound`**: over any field of characteristic 0 that contains the points (a family
  `α` with the components `κ`, all the roots of each `uₖ` once), no multiple of `Γ` is principal.
* `MP.propose` (untrusted): roots modulo `p` by trial, Cantor orders up to `maxOrd`, the branch
  `V` by Newton's iteration, `(A, B)` by the extended Euclidean algorithm, and the quotients.

### 2. The trace functional on whole orbits (`ConstMumAux`, `MumTrace`, `ConstMum`)

a108's "residues on one line" turned out to be too narrow. For `√(e⁵ˣ − eˣ + 2)/(e³ˣ + 2)` the
residues `√2 w(αⱼ)/(−6)` span a space of dimension 3, not a line. The general shape is this: the
ordinates at the roots of each factor `Uₖ` of the poles are `γ wₖ(α)`, with `γ² = q₀ ∈ ℚ` and
`f ≡ q₀ wₖ²` modulo `Uₖ`, so every residue is `γ gₖ(α)` with `gₖ ≡ L wₖ / S′` modulo `Uₖ`. The
functional `ℓ(z) = N₀ Tr_{K/ℚ}(z/γ)/[K:ℚ]` takes the value `N₀ Tr(gₖ(α))/deg Uₖ` on every residue
of the orbit `k`, the same value for all conjugates. So its divisor is a sum of Mumford pairs,
the twist by `γ` of `∑ eₖ (Uₖ, wₖ)` on `y² = f/q₀`. For the quintic target it is
`3 (0, 1) + ∑ (αⱼ, wⱼ)`.

* **`comp_partition`**: with pairwise coprime factors and `∏ Uₖ = κ S`, each pole is a root of
  exactly one `Uₖ`, and `Uₖ` has `deg Uₖ` of them. The proof counts:
  `∑ #fibre = m = ∑ deg Uₖ`, and each fibre is bounded by `deg Uₖ`.
* **`mum_nonprinc`**: restrict to one sign, unscale the 2 of `mqZ`, twist by `γ⁻¹`, then
  `mumCheck_sound`.
* **`trace_aeval_pb`**: in a power basis, `Tr(g(θ)) = ∑ⱼ [Xʲ](g Xʲ mod μ)`. This is a108's
  `trace_gen_pow` generalised.
* `trC` (computable), **`trC_eq`**: the same sum through `CPoly.divMod` by `U`, with remainders
  unique against the monic `U/lc U`.
* **`exists_trace_functional`**: the functional is built on `K = ℚ⟮γ, aᵢ⟯` (finite) and extended
  to `F`. Its value at `γ g(aᵢ)` is `Tr_{ℚ⟮aᵢ⟯/ℚ}(g(aᵢ))/deg Uᵢ`, through `Algebra.trace_trace`,
  `trace_algebraMap`, `adjoin.powerBasis`, `minpoly.eq_of_irreducible_of_monic` and
  `finrank_mul_finrank`.
* `supPtsMuC` (all data given): a104's Hermite checks over `ℚ`, `q₀`, `N₀ ≠ 0`, `∏ Uₖ = κ S`, and
  `mcompsOK` for each `k`: `Uₖ` irreducible (`irredQ`), `f ≡ q₀ wₖ²`, `S′ gₖ ≡ L wₖ`,
  `N₀ trC(Uₖ, gₖ) = eₖ deg Uₖ`, pairwise `gcdOne`; then `mumCheck` on `f/q₀`.
  **`mum_divisor`** (the ordinates `γ wₖ(aᵢ)`, the functional with the values `±eₖ`, no principal
  multiple), **`supPtsMuC_soundF`** (a104's proof around it; the integrand of the logarithmic
  part is moved into `integrandE_two_form`: inside the main proof the same steps ran out of 8M
  heartbeats).

### 3. The route (`ConstMumRoute`)

`supPtsMu` (untrusted proposals) works as follows:

1. Factor the poles (`factorZB`).
2. Take the candidates `q₀`: the norms `N(f(α))` over the factors of odd degree, `1`, and `±` the
   discriminants of the factors of even degree, each reduced to its squarefree representative
   (`sqClass`).
3. For each factor, find `wₖ` with `f ≡ q₀ wₖ²` (`RelPM.sqrtMod`) and `gₖ` (`PP.invL`); set
   `ρₖ = trC/deg`, `N₀ = lcm(den)/gcd(num)`, and put the signs in `wₖ` and `gₖ`.
4. Run `MP.propose` on `f/q₀`: primes below 400, the first 8 candidates, orders up to 400, and
   `t ∑ mₖ ≤ 60`.

The theorem chain is `kum_transferMu` (a104's transfer, with no field but the poles and their
ordinates), `kumSupPtsMu_spec`, `rawSoundN_certPMu`, `Uni.uDecideSHMu_spec`, then
`Uni.uDecideQ4Mu_spec` (a quartic on a83's cubic model via `biratRun`; the model's residues lie
in `√3 ℚ(X)`, `q₀ = 12 ~ 3` from the discriminant of `X² − 3`), `uDecideSQMu_spec`, and finally
`Uni.uDecideCMu_spec` (`uDecideE0G`). Every answer is *not elementary*.

### 4. The elementary side for sums of Mumford pairs (`RelMumN`)

`RelPMN.relPropMN` (untrusted) proceeds in four steps:

1. Take the orbits of the denominator with `A ≡ Yₖ²` modulo them: at most 4, including rational
   poles, with at least one of degree ≥ 2.
2. Take the multiplicity vectors `nₖ ∈ [−4, 4]` with `∑ |nₖ| deg Sₖ ≤ 12` and `∑ |nₖ| ≥ 2`, the
   first 40 by total degree.
3. Build `pairOf`: Newton's lift of `±Yₖ` modulo `Sₖ^{|nₖ|}` (`henselSqrt`), then `crt`.
4. Run a108's `searchM` on `(∏ Sₖ^{|nₖ|}, Y)`.

`uDecideRelMN` (`relE`/`relRun`), **`uDecideRelMN_ok`**, `uDecideRelMNX`,
**`uDecideRelMNX_spec`**.

### CLI (`CLI/Parse.lean`)

* Route definitions (new hunks): `PE.constRelMN?` (before `relPE`) and `PE.constMum?` (before
  `PE.constPiece?`).
* Chain edits: in `relPE`, `constRelM?` falls back to `constRelMN?`; in `PE.constPiece?`,
  `constMum?` is tried after `constTrace?`.
* Imports: `ConstMumRoute`, `RelMumN` (Parse), and the ten new modules (`RischTragerBronstein.lean`).
* `--nocert` runs the same code. The proposals enter only through `mumCheck`, `mcompsOK`, the
  product check and `relCheck`.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 10 new files; nothing existing edited but `CLI/Parse.lean` and `RischTragerBronstein.lean`)

`Sup.MR.principal_reduce`, `Sup.MO.negTest_sound`, `Sup.MO.principal_of_posTest`,
`Sup.MO.not_principal_of_negTest`, `Sup.MO.pOKF_facts`, `Sup.MO.mumCheck_sound`,
`Sup.comp_partition`, `Sup.mum_nonprinc`, `Sup.trace_aeval_pb`, `Sup.trC_eq`,
`Sup.exists_trace_functional`, `Sup.mum_divisor`, `Sup.supPtsMuC_soundF`,
`Curves.MT.Front.kum_transferMu`, `Curves.MT.Front.kumSupPtsMu_spec`,
`Curves.MT.Front.rawSoundN_certPMu`, `Uni.uDecideSHMu_spec`, `Uni.uDecideQ4Mu_spec`,
`Uni.uDecideCMu_spec`, `Uni.uDecideRelMN_ok`, `Uni.uDecideRelMNX_spec`
(`agents/a109/ax109.out`, after the last build).

### Checked independently (`agents/a109/py/`, plain Python; sympy only for factoring, numeric traces and the E vectors)

* N (`check109.py`, `check109.out`): the trace values `Tr(g)/deg U` (numerically, rounded), the
  multiplicities, and Cantor orders on `y² = f/q₀` at the first primes where every factor splits.
  All 29 quintics have an incompatible pair, for example the target `e = (3, 1)` with orders
  `(31, 278), (43, 261)`. The quartic target (`checkq109.py`): the class is `−4 [(0, √3) − conj]`
  (the function `(y − √3)/(y + √3)` has the other points as zeros), and a96's `check96.py` (ranks
  on the quartic itself) gives orders `(11, 15), (13, 7)`: incompatible.
* E (`echeck109.py`, `echeck109.out`): sympy finds `v F′(v) − g/√A` symbolically zero, and the
  difference is zero at three points, for all 21.

### Benchmarks

These ran on the final binary in clone `rtb-a109`, over 2594 vectors (main's 2543 plus 51 new:
30 N, 21 E), two modes at a time. Agent a110 was running its own four benchmarks on the Mac at
the same time, so absolute totals are inflated.

| mode | result | total | the 2543 of main | main (brief) | the 51 new | slowest |
|---|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2594, wrong 0, timeout 0 | 1326.2 s | 1257.8 s | 1228 s | 62.2 s (0.14 to 3.26) | 7.58 s `root(2x⁶+1, 6)` |
| `--total` | ok 2594, wrong 0, timeout 0, outside 0 | 1419.9 s | 1348.3 s | 1324 s | 62.2 s (0.14 to 3.30) | 7.24 s (the same) |
| `--ref` | ok 2594, wrong 0, timeout 0, outside 0 | 822.6 s | 759.4 s | 773 s | 62.8 s (0.13 to 3.39) | 6.61 s (the same) |
| `--nocert` (`bench.py 60`) | ok 2594, wrong 0, timeout 0, outside 0 | 778.0 s | 714.0 s | 725 s | 63.6 s (0.13 to 3.44) | 6.65 s (the same) |

Per vector against a108's outputs (2518 common vectors, `agents/a108/b_*.out`), no answer
changed:

| mode | a108 | now |
|---|---|---|
| default | 1235.3 s | 1249.9 s |
| `--total` | 1331.9 s | 1340.2 s |
| `--ref` | 759.3 s | 754.3 s |
| `--nocert` | 710.8 s | 709.0 s |

Vectors slower by more than 0.5 s: 4 in default mode (`log(x)·log(x²+√(x⁴+4))` +0.92 s, then
`root(2x⁶+1, 6)`, `1/(1+∛tan x)`, `root(x²+x+2, 4)/x`, between +0.57 and +0.62 s; trig and log
inputs that never reach the new routes, so this is load), 1 in `--total`, 0 in `--ref` and
`--nocert`. Files: `agents/a109/b_*.out`.

| input | main | now (d / t / r / n) |
|---|---|---|
| `√(e⁵ˣ − eˣ + 2)/(e³ˣ + 2)` | refused (0.2 s) | N 2.64 / 2.67 / 2.68 / 2.67 |
| `√(e⁴ˣ − 2eˣ + 3)/(e³ˣ − 2)` | refused | N 1.18 / 1.17 / 1.17 / 1.18 |
| the 28 grid quintics | refused (0.3 to 1.1 s) | N 0.7 to 3.4 s |
| the 21 mixed E vectors | refused | E 0.17 to 1.4 s |

### Left

1. **Cost on refusals.** The route adds about 0.5 to 1 s to constant-curve inputs that are
   refused anyway (it runs to the end of `constPiece?`). It mostly goes to `MP.propose` scanning
   the primes below 400 and to `sqrtMod` for each candidate `q₀`.
2. **Orders above 400.** 175 of the 216 grid quintics are still refused (13 were already *not
   elementary* on main). For most, the twisted
   class has no two primes with orders ≤ 400 below 400 where every factor splits (`check109.out`:
   `cert=None`). Larger orders need Cantor beyond 400 and a cheaper `posTest` (the product is
   `O(m² deg Γ²)`).
3. **Even degree.** Quartics go through the cubic model. Curves of even degree > 4 are not
   covered.
4. **E side.** The 34 `Nm = D²` vectors were already answered on main by other routes, so N > 1
   on a single orbit is implemented but has no new vector. Multiplicity vectors are capped at
   `|nₖ| ≤ 4`, total degree 12, and 40 vectors. 10 of the mixed grid are still refused.
5. a101's `torsMove` for general divisors (task 3): not done. `mumCheck` now gives the oracle
   for any divisor whose components are Mumford pairs over `ℚ`, which is the piece it needs.

## Session 29 (a111: Cantor chains for the Mumford oracle; orders of any size; sextics with a rational root; 2026-12-09, clone `rtb-a111` at 22dcc19 + a109 + a110)

### Result

* **Orders of any size.** a109's oracle certified `m Γ̄` principal modulo `p` by one function of
  degree `m deg Γ` and `t Γ̄` non-principal by a rank test of size `t deg Γ`; it was limited to
  orders ≤ 400 at primes < 400. Both are now **Cantor chains**: `O(log m)` steps, each a function
  `A + B y` of degree at most `deg Γ + 2g + …`, checked by a handful of polynomial divisibilities
  over `𝔽_p`. Orders of `10⁵` (the largest seen: 365 734 at `p = 593`) cost a few
  milliseconds. The proposer computes the **exact** order (baby-step giant-step in the
  Hasse–Weil interval, then the prime factors stripped).
* **The grid.** Of a109's 216 grid quintics `√f(eˣ)/S(eˣ)`, **215 are decided** *not elementary*
  (a109: 41); the last one has order 8 at every prime (torsion, presumably elementary). The 11
  quartic-pole inputs `…/(e⁴ˣ ± 2)` that are now decided take 10–18 s, all of it in the routes
  tried before (main itself spends 11–12 s refusing them): they are not test vectors.
* **Sextics** `y² = q(v)`, `deg q = 6`, with a rational root `x₀`: read on the quintic model
  `X = 1/(v − x₀)`, `W = y X³` (`biratRun`, `MumSextic.lean`). 67 sample vectors (from a grid of
  265, `sexcands111.txt`) are *not elementary* in 0.2–1.5 s.
* **Refusals** are cheaper than in a109 (no Cantor scan to order 400, no `posTest` of degree
  `m deg Γ`): the remaining grid refusal costs 0.37 s (a109: 1.1 s; main: 0.2–0.7 s).

### 1. Linear equivalence along a chain (`MumChain.lean`)

The setting is `S : SuperData C L`, `S.n = 2`, `deg S.p` odd, over a perfect field `C`, orders at
the points over an algebraically closed `K` (later `C = 𝔽_p`, `K = 𝔽̄_p`).

* `eD K u v`: the divisor of a Mumford pair, `mult_a u` at `(a, v(a))`. `Valid S u v`: `u ≠ 0`,
  `u ∣ v² − p`, `gcd(u, p) = 1` (no Weierstrass point).
* **`ordAt_mum`**: `U ∣ A + B V` with `(U, V)` valid and the pole bounds (`2 deg A ≤ deg U`,
  `2 deg B + deg p ≤ deg U`) gives `div(A + B y) = eD U V − (deg U)∞` (a109's `vanish_of_mum`,
  `le_ordAt_iff_vanish`, `exact_divisor`, the sum of the root multiplicities).
* `ordAt_polyX_valid`: `div u(x) = eD u v + eD u (−v)`.
* `Rep S gam c u v`: a function with divisor `c · gam − eD u v` at the finite points.
* **`rep_step`**: the general Cantor step. `d` the cancelling part of `D₁ + D₂` (`u₁ = d q₁`,
  `u₂ = d q₂`, `d ∣ v₁ + v₂`), `D₁₂ = (q₁ q₂, W)`, the reduced `D₃ = (u₃, v₃)`, `c` the common part
  of `D₁₂` and `D₃` (`q₁ q₂ = c q₁₂`, `u₃ = c q₃`, `W ≡ v₃` modulo `c`), and `A + B y` vanishing on
  `(D₁₂ − c) + ι (D₃ − c)` (branch `V` modulo `q₁₂ q₃`): the new function is
  `G₁ G₂ d(x) (A + B y) / q₃(x)`. `rep_cancel`: `D₂ = ι D₁`, the function `G₁ G₂ u₁(x)`.
  `rep_zero`, `rep_base` (the base pair is `Γ` itself).
* **`rep_final_pos`**: `Rep (eD U₀ V₀) m (const) _` gives `PrincipalMulN` of `m Γ` (the degree
  theorem `degree_eq` with `ζ = −1` for the pole order, `elem_repr`, the descent of vanishing).
* **`rep_final_neg`**: `Rep (eD U₀ V₀) t u v` with `0 < deg u < deg p` forbids a principal
  `t Γ`: the quotient `W_t/G` would be integral with divisor `eD u v`, so a polynomial in `x`
  (`elem_repr`, pole order `< deg p`), whose orders at `(a, ±v(a))` agree, while `eD u v` is
  `≥ 1` at one and `0` at the other.

No group law, no Jacobian: every step is a function of small degree.

### 2. The checker (`MumChainCheck.lean`, `MumChainSound.lean`)

* `stepOK` (all divisibilities by `divMod` remainders, the quotients `q₁, q₂, q₁₂, q₃` computed by
  the checker; `coprimeC` by `egcd`), `cancelOK`, `run`, `chainEnd`, `endPos`, `endNeg`;
  **`stepOK_sound`**, `cancelOK_sound`, **`run_sound`**, `chainEnd_good`, **`chain_pos`**,
  **`chain_neg`**.
* `pBase` (a109's `pOKF` without the multiple) and a109's proofs ported (`pBase_comp`,
  `pBase_nodup`, `pBase_base`, `pBase_split`, `pBase_facts`).
* `CStepN`, `CPrime` (a109's base data, `V₀`, the steps), `pOKC`, `mAt`, `mC`; `tC`:
  `gcd(m_p p^K, m_q q^K)` with `K = ⌊log₂(m_p + m_q)⌋` (**`gcd_dvd_gcd_log`**: enough, since
  `v_ℓ(m) ≤ log₂ m`; a109's exponent `m_p + m_q` would make `p^K` a number of millions of digits
  at orders of `10⁵`), `negC`, `mumCheckC`.
* `pos_at`, `neg_at`, `negC_at`, **`mumCheckC_sound`** (the statement of `mumCheck_sound`; the
  proof is a109's with the two tests replaced).
* `MCert` (a109's certificate or a chain), `mumAny`, **`mumAny_sound`**; `MumAnyAux.lean`:
  **`mum_nonprincA`** (a109's `mum_nonprinc` with `mumAny`).
* `ConstMum.lean` (edited): `MuD` carries an `MCert`; `supPtsMuC` checks `mumAny`;
  `mum_divisor` uses `mum_nonprincA`. The theorem chain above (`supPtsMuC_soundF` …
  `uDecideCMu_spec`) is unchanged.

### 3. The proposer (`MumChainProp.lean`, untrusted)

* `candAt`: a109's roots and base data; `U₀ = ∏ (x − r)^{mₖ}`, `V₀` by Newton (modulo
  `∏ (x − r)^{max(mₖ, 1)}`, so that `V₀(r) = wₖ(r)` also at points of multiplicity 0); the reduced
  class and its exact order (`orderOf`: baby-step giant-step with a hash map of reduced pairs, in
  `[(⌊√p⌋ − 1)^{2g}, (⌊√p⌋ + 2)^{2g}]`, then `exactOrder`).
* `mkStep`: `d = gcd(u₁, u₂, v₁ + v₂)`, Cantor's composition of the rest, the reduction, `c`,
  the composition of `D₁₂ − c` with `ι (D₃ − c)`, `(A, B)` by a109's `euclidAB` (`(1, 0)` when
  the product is `1`, e.g. when `D₁₂` is already reduced).
* `chainFor m`: `R₂ = red(2Γ)` first (`Γ` itself may reduce to a pair through a rational
  Weierstrass point, which cannot be doubled: `√(e⁵ˣ + e⁴ˣ + e²ˣ − 1)/(e³ˣ + 2)`, `f(−1) = 0`);
  `m = 2k`: double-and-add on `R₂` for `k` (odd) or `k − 1` and a last `+ R₂` (even `k`:
  `(k/2) R₂` has order 2, a sum of Weierstrass points); `m = 2k + 1`: `k R₂ + Γ` last, the
  cancellations of `ι R` against `Γ` taken by `d`.
* `propose`: the candidate primes below 1000 in order (a109: 400; the quartic `v⁴ + v + 1` splits
  completely at density 1/24 and needs `p` up to 593), at most 8; each new candidate paired with
  the earlier ones in both orders, the first pair with `m_p ∤ tC` whose chains pass `mumCheckC`.

### 4. Sextics (`MumSextic.lean`)

`mob6` (`X⁶ q(x₀ + 1/X)`), `ratRoot` (small fractions), `sexProp`; `uDecideS6Mu`,
**`uDecideS6Mu_spec`** (`biratRun_spec` with `uDecideSHMu`), `uDecideSQ6Mu` (odd degree, the
quartic's cubic model, the sextic's quintic model), **`uDecideSQ6Mu_spec`**, `uDecideCMu6`,
**`uDecideCMu6_spec`**. The residues at the two points at infinity are in `√q₀ ℚ` when
`lc(q) = q₀` (the candidates are built so); on the model these are the points above `X = 0`.

### CLI (`CLI/Parse.lean`)

* Import: `MumSextic` (its own hunk).
* Route definition: `PE.constMum?` calls `Uni.uDecideCMu6` (was `uDecideCMu`); the certificate
  line names the chain theorems. No chain edit.
* `--nocert` runs the same code; the proposals enter only through `mumAny` (`mumCheckC`), a109's
  `mcompsOK` and the product check.

### Proved (standard axioms only, `ax111.out`)

`Sup.MC.ordAt_mum`, `rep_step`, `rep_cancel`, `rep_final_pos`, `rep_final_neg`, `run_sound`,
`chain_pos`, `chain_neg`; `Sup.MO.pBase_facts`, `gcd_dvd_gcd_log`, `pos_at`, `neg_at`,
`mumCheckC_sound`, `mumAny_sound`; `Sup.mum_nonprincA`, `Sup.mum_divisor`,
`Sup.supPtsMuC_soundF`, `Curves.MT.Front.rawSoundN_certPMu`, `Uni.uDecideSHMu_spec`,
`Uni.uDecideQ4Mu_spec`, `Uni.uDecideCMu_spec`, `Uni.uDecideS6Mu_spec`, `Uni.uDecideSQ6Mu_spec`,
`Uni.uDecideCMu6_spec`.

### Checked independently (`agents/a111/py/`, plain Python; sympy for factoring, numeric traces, series)

* Quintics (`ord111.py`, `ord111.out`): the multiplicities from the numeric traces (a109's
  method), exact Cantor orders (baby-step giant-step, independent code) at the primes where every
  orbit splits, and the oracle's argument (`o_p ∤ gcd(o_p p^K, o_q q^K)`): 215 of 216 certified
  (the 216th has order 8 at every prime).
* Sextics (`checksex111.py`, `checksex111.out`): residues at `v = 0`, at the roots of `S` and at
  the two points at infinity (the coefficient of `1/v` at infinity, checked against a contour
  integral), multiplicities, the divisor moved to the quintic model, Cantor orders, the same
  argument: 67 of 67 (and 66 of 66 on a second sample).

### Benchmarks

Merged tree (a109 to a113 together, the Mac's main copy, two modes at a time, 2906 vectors): default ok 2906, wrong 0, timeout 0, 1364.4 s; `--total` ok 2906, outside 0, 1462.0 s; `--ref` ok 2906, 896.3 s; `--nocert` (60 s) ok 2906, 847.0 s; the slowest vector `root(2x^6+1, 6)` at about 7 s in every mode. The agent's own runs in its clone covered the default and `--total` modes on the 2611 earlier vectors only.

### Left

1. **Weierstrass points inside a chain.** A step whose reduced sum contains a Weierstrass point
   fails (`Valid`); the proposer then tries the next pair of primes. A step `2D` with `D`
   containing a Weierstrass point could be certified by `u(x)` itself (`2 (a, 0) = div(x − a)`):
   not done.
2. **Sextics without a rational root** have no odd model over `ℚ`; they need the oracle on the
   even model (two points at infinity), i.e. `SuperData` without `gcd(n, deg p) = 1`.
3. **Higher genus**: the chain lemmas are for any odd degree; the proposer's orders use the
   Hasse–Weil interval for genus `g` and become slow beyond `g = 2` at large `p` (the interval has
   width `~ 4g p^{g − 1/2}`).
4. a101's `torsMove` for general divisors (task 4): not started.
5. The quartic-pole inputs over `e⁴ˣ ± 2` take 10–18 s in the routes tried before `constMum?`.

## Session 30 (a116: the survey; genus 1 first; sextics with a rational root on every odd route; quartics twisted by their leading coefficient; 2026-12-09, clone `rtb-a116` at 22dcc19 + a109 … a113)

### Result

* **The survey** (`agents/a116/grid116.txt`, 320 inputs `√f(eˣ)/S(eˣ)` and `√f(eˣ)·P(eˣ)/S(eˣ)`,
  `deg f ∈ {3, 4, 5, 6}`, 20 denominators of degree 2 to 4, reducible and irreducible, rational
  poles among them; 150 random `f`, 170 with `f = q₀ w² + S h`; `rtb --ref`, 40 s, three at a
  time). Before: 152 N, 1 E, **111 refused, 56 without an answer in 40 s**. The 167 undecided,
  by cause (`survey_cls.txt`, `py/classify.py`):

  | class | before | after |
  |---|---|---|
  | genus 1, cubic radicand (any poles): every one ran without end (300 s on `√(−e³ˣ − e²ˣ + 1)/(e²ˣ + 1)`) | 35 TIMEOUT | **35 N** |
  | quartics, leading coefficient not a square (26 with no rational point found, so no cubic model over Q; the 6 timeouts have rational poles) | 31 R, 6 TIMEOUT | **31 N**, 6 R |
  | quartics, leading coefficient a square | 1 R, 1 TIMEOUT | unchanged |
  | quintics (a101's move `uDecideCM` runs without end on 3, before `constTrace?` would answer) | 1 R, 3 TIMEOUT | unchanged |
  | sextics with a rational root (a111's route needs residues on one line) | 14 R, 2 TIMEOUT | **16 N** |
  | sextics without a rational root: no odd model over `ℚ` | 64 R, 9 TIMEOUT | unchanged |

  After (`grid116_ref_after.out`): **234 N, 1 E, 72 R, 13 TIMEOUT** (+82 decided). No answer
  changed; no N slower by 0.5 s; refusals 0.08 s slower on average. Four quartic refusals with a
  non-square leading coefficient pay the failed twist: +0.6 to +1.8 s (below).
* The largest class left (73 of the 85) is **genus 2 without a rational Weierstrass point**: it
  needs Abel's theorem and the reduction argument with two places at infinity (`SuperData`,
  `superLogP_sound`, `PrincipalMulN` all assume `gcd(n, deg f) = 1`). a101's `torsMove` and the
  "several functionals" case (task 4 of a109/a111) did not appear as a class in the random grid
  (one quintic, a111's order-8 example, is the only trace-torsion input known).

### 1. Genus 1 first (`CLI/Parse.lean`: `PE.constCubic?`)

The cubic constant curves never reached the constant-curve routes: `Uni.constRefuse` gates only
degree 4 (poles failing `q4FieldOK`) and degree ≥ 5 (poles not small rationals), and the later
routes for degree 3 (`constE`: `uDecideE0` with the search over the splitting field, `dep`, `pow`)
run their torsion oracles without end. `PE.constCubic?` (one square root of a cubic with constant
coefficients in `exp(x)`: `sqrtConstRad 3 ∧ ¬ sqrtConstRad 4`) runs `PE.constPiece?` right after
`constRefuse?` in `refTextE`, and falls through on `none`. No new theorem: the answers are those
of `uDecideCM_spec`, `uDecideCNQ_spec`, `uDecideCE_spec`, `uDecideCP_spec`, `uDecideCT_spec`, …
All 35 grid cubics are *not elementary* in 0.3 to 1.8 s; the two cubic vectors of main
(`√(e³ˣ − 5e²ˣ + 4eˣ + 1)/((eˣ − 1)(eˣ − 4))` and its factored form) went from 2 s to 0.1/0.3 s.

### 2. Sextics with a rational root on every odd route (`ConstSextic.lean`)

a111's quintic model `X = 1/(v − x₀)`, `W = y X³` (`sexProp`, `biratRun`) for any decider:

* `sexRun D`, **`sexRun_spec`** (`biratRun_spec`, any `D` correct in the shape of `uDecideS_spec`);
* `sexInner = uDecideSHT ⟨|⟩ uDecideSHE` (a108's rational pole by a trace: the pole `v = 0` and
  the two points at infinity of the sextic, over the rational pole `X = 0` of the model, are
  rational poles there; then a101's full decision over the field of the poles), **`sexInner_spec`**;
  `uDecideS6X`, **`uDecideS6X_spec`**; `uDecideC6X = uDecideE0G uDecideS6X`,
  **`uDecideC6X_spec`**.

The trace decided all 16 grid sextics with a rational root (0.2 to 1.5 s). a101's move, a99's
two fields and a104's one pole also run on the model, but their failures cost 5 to 30 s each in
the interpreter, and the trace answered first on every sample: not included.

### 3. Quartics twisted by the leading coefficient (`ConstQuartKap.lean`)

A quartic `y² = q(v)` without a rational point has no cubic model over `ℚ`, and every quartic
route refused it at once. But `√q = √κ √(q/κ)` with `κ` the non-square part of `lc(q)`: the twist
`ŷ² = q/κ` has rational points at infinity, so a83's `sqModel` applies, and a88's `kapRun_ok`
(the realization extended by a root of `X² − κ`, a constant; `e = √κ ê` checked in normal forms)
carries any correct decision on `ê = e[√q ↦ √(q/κ)]` back. The poles do not move; the residues are
divided by `√κ`.

* `k4Inner = uDecideCQT ⟨|⟩ uDecideCMu6` (a108's trace on the cubic model, a109/a111's Mumford
  pairs), **`k4Inner_ok`** (`UOK`). On the 26 survey quartics each of the two answered alone on some
  inputs; a99's two fields and a105's one pole never answered where these did not, and failed in up
  to 20 s (interpreter): not included.
* `uDecideCK4 = (kapCandsLC e).findSome? (kapRun k4Inner · e)` (`kapCandsLC`: a88's proposal of
  `κ` from the leading coefficient, untrusted), **`uDecideCK4_ok`**, **`uDecideCK4_spec`**.

CLI: `PE.constKap4?` at the end of `PE.constPiece?` (after `constSex?`), and `PE.constQuartK?`
(a quartic constant curve, `uDecideCK4` before the quartic routes, which run without end on some
inputs with rational poles; falls through on `none`; `uDecideCK4` is `none` at once when the
leading coefficient is a square). The 11 quartic vectors of main with a non-square leading
coefficient are answered the same, in the same time or faster (`√(2e⁴ˣ + eˣ + 2)/(eˣ − 1)`:
2.7 s → 0.3 s).

### CLI (`CLI/Parse.lean`)

* Imports: `ConstSextic`, `ConstQuartKap` (one hunk).
* Route definitions (new hunks): `PE.constSex?`, `PE.constKap4?` (before `PE.constPiece?`);
  `PE.constCubic?`, `PE.constQuartK?` (after it).
* Chain edits: in `PE.constPiece?`, `constMum?` falls back to `constSex?`, then `constKap4?`; in
  `refTextE`, after `constRefuse?`: `constCubic?`, then `constQuartK?`.
* `--nocert` runs the same code; the proposals (`sexProp`, `kapCandsLC`, `kapNum`) enter only
  through `biratRun`'s and `kapRun2`'s zero tests and the checks of the inner deciders.

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`; 2 new files; nothing existing edited but `CLI/Parse.lean` and `RischTragerBronstein.lean`)

`Uni.sexRun_spec`, `Uni.sexInner_spec`, `Uni.uDecideS6X_spec`, `Uni.uDecideC6X_spec`,
`Uni.k4Inner_ok`, `Uni.uDecideCK4_ok`, `Uni.uDecideCK4_spec` (`agents/a116/ax116.out`).

### Checked independently (`agents/a116/py/check116.py`, plain Python; sympy only to parse and factor over `ℚ`)

For every new vector: a rational pole `a` (`f(a) ≠ 0`, nonzero residue `r₀ √f(a)`); at every other
pole `α` (each irreducible factor), `f(α)/f(a)` not a square in `ℚ(α)`, by a simple root of the
factor modulo a prime where `f/f(a)` is a non-residue; for even degree, `lc(f)/f(a)` not a square.
Then a functional is 1 on `r₀ √f(a)`, −1 on its conjugate, 0 elsewhere, and an elementary integral
would make `P = (a, f(a))` torsion on the twist `Y² = f(a) f(v)`. Non-torsion: orders `o_p, o_q`
at two good primes with `o_p ∤ gcd(o_p p⁶⁴, o_q q⁶⁴)`; odd models by a111's Cantor code
(`cantor.py`, `ord111.order`), sextics on the quintic model at a rational root, quartics (no odd
model over `ℚ`) by linear algebra modulo `p`: `n[(a, b) − (a, −b)]` is principal iff some `A + B Y`
with `deg A ≤ n`, `deg B ≤ n − 2` vanishes to order `2n` at `(a, b)` (Riemann–Roch on
`L(n∞₊ + n∞₋)`), `n` running over the divisors of `#C(𝔽_p)`. 53 of the 82 new grid answers (the checker was run on the 35 cubics, the 16 sextics and 27 of the 31 quartics) have
such a pole and pass (`check_tgt1.out`, `check_q4.out`, `check_q4to.out`); those are the vectors.

### Benchmarks

These ran on the final binary in clone `rtb-a116`, over 2959 vectors (the 2906 of the clone's
initial state plus the 53 new), two modes at a time (default with `--total`, then `--ref` with
`--nocert`; other agents' benchmarks ran on the Mac at the same time).

| mode | result | total | the 2906 | merged main (brief) | the 53 new | slowest |
|---|---|---|---|---|---|---|
| default (`bench.py 20`) | ok 2959, wrong 0, timeout 0 | 1393.3 s | 1365.2 s | 1364 s | 28.1 s (0.2 to 1.5) | 7.19 s `root(2x⁶+1, 6)` |
| `--total` | ok 2959, wrong 0, timeout 0, outside 0 | 1489.0 s | 1461.1 s | 1462 s | 27.9 s (0.2 to 1.6) | 7.05 s (the same) |
| `--ref` | ok 2959, wrong 0, timeout 0, outside 0 | 909.7 s | 887.3 s | 896 s | 22.4 s (0.1 to 1.4) | 6.91 s (the same) |
| `--nocert` (`bench.py 60`) | ok 2959, wrong 0, timeout 0, outside 0 | 862.7 s | 840.6 s | 847 s | 22.1 s (0.1 to 1.4) | 6.93 s (the same) |

Per vector against a115's outputs of the same day (2897 common vectors, `agents/a115/b_*.out`; a
reference run under comparable load): no answer changed, no vector slower by more than 0.5 s
except `√((eˣ − 5)²(1 − e³ˣ)) − (eˣ − 5)√(1 − e³ˣ)` in `--total` (+0.51 s; two radicals, it reaches
none of the new routes; 1.33 s in `tests/baseline-total.txt`, 1.40 to 1.47 s rerun under load).
The two cubic vectors of main: 2.0 s → 0.1 s (`--ref`). Files: `agents/a116/b_*.out`.

### Left

1. **Genus 2 without a rational Weierstrass point** (73 of the 85 grid inputs left): needs the
   even-degree theory (two places at infinity in `PrincipalMulN`, Abel's theorem, the reduction
   argument, a Cantor/balanced-divisor checker). No birational trick: a genus-2 curve has an odd
   model over `ℚ` iff it has a rational Weierstrass point; twisting only scales the radicand.
2. **The quartic twist pays on failure**: 4 grid refusals with a non-square leading coefficient
   are 0.6 to 1.8 s slower (`CQT` and `CMu6` both run on the twist).
3. a101's move `uDecideCM` runs without end on 3 grid quintics
   (`√(2e⁵ˣ − 4e⁴ˣ − 13e³ˣ − 31e²ˣ − 11eˣ − 5)/(e³ˣ + e²ˣ − 3eˣ − 3)`), where `uDecideCT` answers in 3 s
   (interpreter); `constPiece?` tries `uDecideCM` first. 36 further quintics with mixed rational
   and quadratic poles were all answered, so the hang is rare; not reordered.
4. 7 quartics (cubic model available or twisted) and one quintic are refused by every route; one
   quartic with rational poles and a square leading coefficient runs without end in
   `constPiece?` itself.
5. a101's `torsMove` / several functionals: no class in the random grid; a111's order-8 quintic
   `√(e⁵ˣ + 2e²ˣ − 1)/(e³ˣ + 2)` has all its residues on `iℚ` with `f + 1 = v²S`, the divisor
   `5[(0, i) − ∞]`; presumably elementary through a function of high degree (beyond `relPropMN`'s
   multiplicity 4).

## Session 31 (a118: sextics without a rational root on their quintic model at a root, inside the proofs only; 2026-12-10, clone `rtb-a118` at 22dcc19 + a109 … a116)

### Result

* **Genus 2 without a rational Weierstrass point is decided on the *not elementary* side.**
  These are `√f(eˣ)·P(eˣ)/S(eˣ)` with `deg f = 6` and `f` without a rational root (69 of the 73
  have `f` irreducible). Of the 73 such inputs of a116's grid, 64 are *not elementary* in 0.1 to
  1.6 s (`--ref`). The other 9 are refused in at most 0.15 s. Before, all 73 were refused or ran
  without end.
* **On the whole grid** (320 inputs, `--ref`, 40 s, `grid116_ref_a118.out`, compared by
  `py/cmpgrid.py`):

  | | N | E | R | TIMEOUT |
  |---|---|---|---|---|
  | a116 | 234 | 1 | 72 | 13 |
  | now | **298** | 1 | 17 | 4 |

  The 64 new answers are 55 refusals and 9 timeouts that are now *not elementary*; all are
  sextics. No answer changed. The 17 refusals that remain are 0.013 s slower on average (at most
  0.44 s). Two quintics were 0.7 and 0.9 s slower: they never reach the new route, which gives up
  on degree ≠ 6 first, so this is load from the benchmarks running at the same time.
* No computation over `ℚ(θ)`: the root `θ` of `f` and `√lc(f)` exist only in the proofs, in
  a104's number field of the poles.
* **60 new N vectors**, each checked independently in plain Python (`py/check118.py`,
  `check118.out`).
* The elementary side (task 4) was not started.

### 1. Design (written before coding; the choice and why)

The survey (`py/proto118b.py`, `proto118b.out`) showed two things:

* a109's class covers 13 of the 73 inputs. That class needs one `q₀` with `f ≡ q₀ w²` modulo
  every factor of the poles.
* **69 of 73** become reachable when the orbits where `f/q₀` is not a square are killed by the
  trace (a108's `trace_odd` with one certificate prime per factor). In that case the divisor on
  the support has orders at two primes that are incompatible on the model at a `p`-adic root.

The candidates were weighed as follows:

* **(b) The even-degree theory** needs orders at `∞±`, the degree theorem and `PrincipalMulN`
  with two poles. a91's `superFrontMob_spec` already avoids all of that by moving a branch point
  to infinity.
* **(a) Taken literally** (an odd model over `ℚ(θ)` at the expression level) would need deciders
  with coefficients in number fields.
* **(c) Alone** gives the oracle but not Abel's theorem.

The mix chosen: **the model at `θ` inside the proofs**. The Abel side runs on the odd model
through the rescaled derivation. The new theory is only the residue at the images of infinity,
and only structurally: it lies in `√lc · ℚ(θ)`, and its value is never computed. The oracle runs
on the same model over `K = ℚ(θ)(α)`. Each prime embeds `K` with its own `p`-adic root, and the
reductions are the models of `f̄` at roots `r` modulo `p`.

### 2. The Abel side on the model (`MobAbel`, `MobRes`, `MobLog`, `MobBase`, `MobTrans`)

* **`abel_componentR`**: a104's `abel_componentL` with the residues given as data (`ρ i k` at
  `(aᵢ, ζᵏbᵢ)`, zero at the other non-branch points) in place of `res_integrand`.
* `MobRes`, the residues read off the expansion:
  * **`res_struct0`**: at `(0, β)`, for `N(x)/H(x) · y` over a subfield `F₀` that defines `p`, the
    residue is `β μ(s)` with `s ∈ F₀`. The branch is `β Z`, where `Z² = p/p(0)` over `F₀` and
    `Z(0) = 1`, by uniqueness of square roots with a given constant term (`ps_sq_unique`). The
    denominator is `X^k H₁`, `H₁(0) ≠ 0`, with `PowerSeries.map` and the inverse (`ps_map_inv`).
  * **`res_frac_reg`**: no residue where every denominator is nonzero.
  * **`res_simple`**: residue `c β` at a simple pole (a104's `res_elemW_div`).
* **`superLogR_sound`**: on `w² = P(t)` (odd degree), the integrand is given in two ways:
  * globally, as fractions over `F₀` whose denominators divide `t^E P^E ∏ (t − aᵢ)`;
  * near each `aᵢ ≠ 0`, as `cᵢ w/(t − aᵢ) + regular`.

  If `ℓ` is integral on the `cᵢ (±bᵢ)` and vanishes on `b_{i₀} F₀` (with `a_{i₀} = 0`), and no
  multiple of the divisor is principal, then the integrand is not elementary. The proof goes
  through `super_lift`, `super_abel` and `abel_componentR`.
* `MobBase`:
  * `mobC f e = rev((trim f(x + e)).drop 1)` (a91's `mobData` curve);
  * **`mobC_coeff'`** (any characteristic): the coefficients are the Taylor coefficients backwards;
  * `mobC_length`.
* **`mobLog_sound`** (`MobTrans`): `t = 1/(x − θ)`, `w = y t³`, the derivation divided by `t′`
  (`hasElementaryIntegral_rescale_iff`).
  * The global form takes the three terms `B`, `B₁/f` and `L/S` as `F₀`-fractions (`revS`,
    `eval_revS`). The factor `t^{deg S} S(θ + 1/t)` over `F` is `r ∏ (t − aᵢ')` (`revS_fac`).
  * The form near the poles uses `pole_id` and `split_id`.
  * The points are `mobPtA`, `mobPtB` and `mobZ`, with the image of infinity last.

### 3. The oracle on the model (`MobOracle`)

* The checks:
  * `pBaseM` checks a109's base data on the model modulo `p`, a simple root `r` of `ḡ`, and the
    roots `x ≠ r` of the components;
  * `pOKCM`, `negCM` and `mobCheckC` are a111's chains on `fmP p f r = mobC f̄ r`, with the points
    `1/(x − r)`.
* The reduction of the model:
  * **`model_coeff_lift`**: the coefficients of the model over `K` are `p`-integral under `φ`,
    with reduction `mobC f̄ r` (`exists_fZ`: the integral model of `f`);
  * `model_map`: the model commutes with embeddings.
* **`embed_theta`**: `ℚ(θ)(α) → ℚ_p` with `θ ↦ θ_p` (`algHomAdjoinIntegralEquiv`, then
  `nonempty_algHom_adjoin_of_splits` over `ℚ(θ)`).
* **`pBaseM_facts`** gives `SupGoodData` for the model through `supCheckR_spec`. The model point
  `1/(z − θ_p)` is a unit inverse. `β'² = P(α')` comes from a91's `P_eval`.
* `posM_at` and `negM_at` apply `MC.chain_pos` and `MC.chain_neg` on `stdSuper (ZMod p) fm`
  (`famM`, `branchM_eval`).
* **`mobCheckC_sound`**: a111's argument over `K` with `fK` the model (odd degree), unchanged.
* Two models at different roots differ by a 2-torsion class, so the orders `m_p` and `m_q`
  belong to the same class over `K`, the one with its fixed `θ`.

### 4. The functional, the check and the route (`MobFun`, `ConstMob`, `MobProp`, `ConstMobRoute`)

* **`exists_trace_functional2`**: a109's trace functional on `ℚ(γ, aᵢ, zⱼ)`. It keeps a109's
  values and vanishes on every `c(t) u` with `u² = Q(t)` and `Q(t)/q₀` not a square
  (`trace_odd`).
* `MobD`, **`supPtsMobC`**. The check covers:
  * a104's Hermite checks;
  * the support (a109's `mcompsOK`);
  * the other factors (`TC.facsOK` for `f`);
  * all factors pairwise coprime, their product `κF S`;
  * `g` and `√(lc/q₀) ∉ ℚ(θ)` (`TC.facsOK` for the constant `lc`);
  * `mobCheckC` on `f/q₀`.
* **`mob_divisor`**: the partition of the poles (a109's `comp_partition` on the combined list),
  the ordinates `γ wₖ` on the support, and the values `±eₖ`, `0` and `0` at infinity. On the
  model, no principal multiple:
  * `restrict` to the support, first sheet;
  * `unscale 2`;
  * `twist γ⁻¹`, the model of `f/q₀` being `q₀⁻¹` times that of `f` (`model_smul`);
  * then `mobCheckC_sound`.
* **`supPtsMobC_soundF`**: a109's proof with `mobLog_sound` (`F₀ = ℚ⟮θ⟯`).
* `MobP.propose` (untrusted): a111's proposer on the model. It uses the root `r`, `findBase` and
  `solveLam` on `fm`, the exact order, and the chains.
* `MobR.proposeMob` (untrusted):
  * the support from a109's `compFor`;
  * `TP.certNS` for the other factors and for `lc`;
  * `g` the factor of `f` of smallest degree (at least 2);
  * the `q₀` candidates of a109.
* The rest is the usual chain:
  * **`kum_transferMob`** (`θ` and `√lc` added to `NFC.exists_nf`);
  * `kumSupPtsMob_spec`, `rawSoundN_certPMob`, `Uni.uDecideSHMob_spec`;
  * **`Uni.uDecideCMob_spec`** (`uDecideE0G`).

  Every answer is *not elementary*.

### CLI (`CLI/Parse.lean`)

* Import: `ConstMobRoute` (its own hunk).
* Route definition: `PE.constMob?` (`Uni.uDecideCMob`), placed before `PE.constPiece?`.
* Chain edit: in `PE.constPiece?`, `constKap4?` falls back to `constMob?`.
* `--nocert` runs the same code. The proposals enter only through `supPtsMobC`, which covers
  `mobCheckC`, `mcompsOK`, `facsOK`, the product and the Hermite checks.

### Proved (standard axioms only, `ax118.out`)

`Sup.abel_componentR`, `Differential.SuperData.res_struct0`, `res_frac_reg`, `res_simple`,
`Sup.superLogR_sound`, `Sup.mobC_coeff'`, `Sup.revS_fac`, **`Sup.mobLog_sound`**,
`Sup.MO.model_coeff_lift`, `Sup.MO.model_map`, `Sup.MO.embed_theta`, `Sup.MO.pBaseM_facts`,
`Sup.MO.posM_at`, `Sup.MO.negM_at`, **`Sup.MO.mobCheckC_sound`**,
`Sup.exists_trace_functional2`, `Sup.model_smul`, **`Sup.mob_divisor`**,
**`Sup.supPtsMobC_soundF`**, `Curves.MT.Front.kum_transferMob`, `kumSupPtsMob_spec`,
`rawSoundN_certPMob`, `Uni.uDecideSHMob_spec`, **`Uni.uDecideCMob_spec`**. 10 new files. Nothing
existing was edited except `CLI/Parse.lean` and `RischTragerBronstein.lean`.

### Checked independently (`agents/a118/py/check118.py`, plain Python; sympy for parsing, factoring over `ℚ` and numeric roots)

For each vector, for some `q₀`:

* the support orbits (`f/q₀` a square modulo `U`, `w` interpolated and checked exactly), with
  trace values `ρ_U` (numeric, rounded) and multiplicities `e_U = N₀ ρ_U`;
* a certificate prime for every other orbit;
* `lc/q₀` not a square in `ℚ(θ)` (a root of the factor `g` modulo `p`, with `lc/q₀` a
  non-residue);
* the orders of `∑ e_U (P − ιP)` at two primes. They are computed on the quintic model at a root
  modulo `p` with a111's Python Cantor code (baby-step giant-step). They are cross-checked on the
  model at a second root when there is one. They are taken for the doubled class, which does not
  depend on the root.

Result: `o_p ∤ gcd(o_p p⁶⁴, o_q q⁶⁴)` for 64 of 64.

### Benchmarks

The agent's own runs were not finished. Merged tree (a109 to a119 together, the Mac's main copy, 3123 vectors, two modes at a time, under heavy load from three other agents): default ok 3123, wrong 0, timeout 0, 2185.5 s; `--total` ok 3123, outside 0, 2254.8 s; `--ref` ok 3123, 1256.4 s; `--nocert` (60 s) ok 3123, 1200.1 s.

### Left

1. **The elementary side** for this class (a checked logarithm through `relCheck` on the
   sextic): not started.
2. **The 9 refusals.** The independent checker finds no `q₀` that passes all of these at once:
   * a non-zero divisor on the support;
   * certified other orbits;
   * `lc/q₀` not a rational square, certified in `ℚ(θ)`;
   * incompatible orders below 1200.

   The likely cause is the case `lc/q₀` a rational square. There the images of the points at
   infinity carry `±N₀ ρ δ` and must enter the divisor on the model as a component `(t, δ)`.
   That needs the value of the residue at `t = 0`: it is `β∞ s(θ)` with `s(θ)` rational, and it
   would be computed by the checker in `ℚ(θ)`. Not done.
3. The same machinery gives sextics with a rational root and quartics with a root of degree ≤ 3
   of the radicand *without* a cubic or quintic model over `ℚ`. Quartics would need the cubic
   model at `θ`: `mobC` with `deg f = 4` and the same proofs at degree 3. They are not wired.
4. Curves of higher even degree (`deg f = 2g + 2`): the proofs fix `deg f = 6` only in
   `mob_facts`, `mobLog_sound` and `mobCheckC`. Generalizing them is bookkeeping.

## Session 32 (a122: the constant-curve family without runaways; the elementary side by torsion relations read off the residues; 2026-12-10, clone `rtb-a122` at 22dcc19 + a109 … a119)

### Result

* **No runaway on the family.** On 720 inputs `√f(eˣ)·P(eˣ)/S(eˣ)` (a116's grid of 320 and a new
  grid of 400, `py/grid122.py`), `--ref`, 40 s, three at a time:

  | | N | E | R | no answer in 40 s | over 3 s | over 5 s | total |
  |---|---|---|---|---|---|---|---|
  | a116's grid, after a118 | 298 | 1 | 17 | 4 | 36 | 16 | 528 s |
  | a116's grid, now | **300** | 1 | 19 | **0** | 2 | 1 | 129 s |
  | grid of 400, before | 360 | 0 | 21 | 19 | 96 | 51 | 1620 s |
  | grid of 400, now | **375** | 0 | 25 | **0** | 10 | 1 | 218 s |

  No answer changed: 17 timeouts are now *not elementary*, 6 are refusals (in under 1 s), and
  the refusals that stayed refusals are 1.2 s faster on average. The slowest input takes 7.7 s
  (`√(−e⁴ˣ + 2e²ˣ + 6eˣ + 2)(eˣ + 1)/(e²ˣ + eˣ + 1)`, a101's route).
* **The elementary side** (`RelTors.lean`): the multiplicities of `U = p + q√A` read off the
  residues, the order of the class at two primes, `U` by linear algebra on the Mumford pair (up
  to 48 zeros), and a check that never inverts `U`. On a family of 144 elementary integrals built
  from torsion points of orders 3 to 8 (genus 1 and 2, sextics without a rational root,
  `py/efam.py`), before: 122 *elementary* (16 over 5 s), 20 refused, 2 without an answer; now
  143 *elementary* and 1 *not elementary* (a111's order-8 quintic, which turns out not to be
  elementary), all in at most 0.8 s.
* **40 new vectors** (34 E, 6 N), each checked independently.

### 1. Where the time went (`agents/a122/Prof.lean`, a `diag` executable; `prof.sh`, `profpy.py`)

Every route of the chain was timed alone (compiled, 6 s cap) on the 720 grid inputs (a116's grid
and a new grid of 400, `py/grid122.py`, seed 122: 100 random radicands with numerators of degree up
to 4, 80 reducible radicands, 80 repeated poles `S²` and `S² T`, 140 structured `f = q₀ w² + S h`,
28 denominators) and on the 564 constant-curve vectors of the benchmark that reach the curve
routes. Findings:

* **Order.** `PE.constPiece?` tried a101's `uDecideCM` and a99's `uDecideCNQ` first. They run for
  tens of seconds or without end on inputs that a108's trace (`uDecideCT`, 20 ms to fail, 0.1 s
  to answer) or a116's twist (`uDecideCK4`) answer at once. On the surveys every answer of
  `uDecideCM`/`uDecideCNQ` but 7 was also an answer of a cheaper route, and every answer of
  a101's `uDecideCE` was also one of `uDecideCM` or (elementary side) of the new `uDecideRelTX`.
* **Multiplicities.** a109's Mumford proposer (`MPR.proposeQ`) and a118's (`MobR.proposeMob`)
  turn the residue ratios into multiplicities; on two quartics they were 16, 64, 64, 21, 16 and
  16, 16, 291 (the base pair of degree in the hundreds): `uDecideCMu6` ran without end. Every
  answer seen had multiplicities at most 4.
* **Eager evaluation.** The quartics that `constPiece?` answers in 0.4 s reached it only through
  `constN` at the end of the chain, after `uDecideCQ4` (13 s on `√(e⁴ˣ + e³ˣ − 10e²ˣ − 6eˣ + 3)/
  (e²ˣ − eˣ − 2)`).
* **The tail.** For a constant curve with a pole off `eˣ = 0`, no route after `q4` and `constP`
  (`uDecideCH`) answered on the surveys, and some of them did not end
  (`√(−e³ˣ − e²ˣ − 3eˣ − 3) eˣ/(e⁴ˣ − 2)`: no answer in 60 s).
* **Quartics with a quartic pole and a non-square leading coefficient**: every quartic route
  spent 2 to 5 s before failing (19 s in all); only the twist ever answered in that class.

### 2. The fixes (CLI order and untrusted gates; two proposers bounded)

* **`PE.constPiece?` by cost** (chain edit): `uDecideCK4` (the twist; `none` at once unless a
  quartic with a non-square leading coefficient), `uDecideCMu6`, `uDecideCT`/`uDecideCQT`
  (`constTrace?`), `uDecideC6X`, `uDecideCMob`, `uDecideCP`, `uDecideCQP`, then
  `uDecideCMC 100 400 48` and `uDecideCNQ`. `uDecideCE` is no longer tried there (it never
  answered alone on the surveys; its one benchmark answer, elementary, is now `uDecideRelTX`'s).
  The two routes that were inline in `constPiece?` became `PE.constCM?` and `PE.constCNQ?` (route
  definitions, texts unchanged but for the theorem names).
* **`uDecideCMC B mo K0`** (`ConstMoveB.lean`): a101's `uDecideCM` with the candidate primes
  below `B` and the orders up to `mo` as parameters, and both oracles capped: `torsCap K0 t` gives
  no answer on a divisor whose multiplicities add up to more than `K0` (**`torsCap_spec`**), then
  `supPtsMC` (**`supPtsMC_sound`**, a101's proof), `kumSupPtsMC`, `certRNPMC`,
  **`rawSoundN_certPMC`**, **`uDecideCMC_spec`**. The runaways were the oracle on divisors of large
  degree: on the cubic model of `√(e⁴ˣ − 3e³ˣ + 3e²ˣ + eˣ − 2)(e²ˣ + 2eˣ)/(e²ˣ − eˣ − 2)` the
  residues `−1/3, 4/3, 4/3, −7/16, −1/3` give 16, 64, 64, 21, 16 at rational points. On the 236
  survey inputs that `uDecideCM` answered or ran on for more than 6 s: `uDecideCM` 211 answers
  within 10 s, `uDecideCMB 100 400` (primes below 100) 215, **`uDecideCMC 100 400 48` 223**, every
  one that no other route answers, and it runs past 12 s only on 5 that a cheaper route answers
  first. Bounding the orders instead (`mo = 100`, `60`) lost answers; the cap 96 or 160 left more
  runaways.
* **`Uni.quartKapOnly`** (`ConstTail.lean`, untrusted): a quartic whose leading coefficient is
  not a square and with a pole factor of degree ≥ 4: the twist alone (on the surveys only the
  twist answered in that class; the other quartic routes spent 2 to 5 s each).
* **`PE.constEarly?`** (route definition; chain edit after `constQuartK?`; gate
  `Uni.constTail`): on a constant curve of degree ≥ 4 with a pole off `eˣ = 0`, the routes of
  `constPiece?` before `uDecideCQ4` (13 s → 0.4 s on `√(e⁴ˣ + e³ˣ − 10e²ˣ − 6eˣ + 3)/(e²ˣ − eˣ −
  2)`), then *no answer* (`PE.constTailText`). Every answer of `uDecideCQ4` and of a93's
  `uDecideCH` on the benchmark and the grids is also one of these routes (but
  `eˣ/√(e⁴ˣ + 1)`, without a pole there, so not gated), and `uDecideCQ4` ran without end on
  `√(e⁴ˣ − 3e³ˣ + 3e²ˣ + eˣ − 2)(…)/(e²ˣ − eˣ − 2)`, `uDecideCH` on
  `√(2e⁵ˣ + 3e⁴ˣ − 13e³ˣ − 8e²ˣ + 12eˣ + 3)(e⁴ˣ + 1)/(e²ˣ + eˣ − 6)`.
* **`PE.constTail?`** (route definition; chain edit after `q4`): the same refusal for a constant
  cubic with a pole off `eˣ = 0` that `constCubic?` did not answer (the tower routes after it ran
  past 60 s on `√(−e³ˣ − e²ˣ − 3eˣ − 3) eˣ/(e⁴ˣ − 2)`). `constCubic?` and `constRefuse?` are
  unchanged.
* **Multiplicities** (two untrusted proposers, one line each): a109's `MPR.proposeQ` gives up on a
  `q₀` whose multiplicities exceed 16 (`ConstMumRoute.lean`), a118's `MobR.proposeMob` on those
  above 64 (`ConstMobRoute.lean`; 16 lost four sextic answers there). The checkers and theorems
  are untouched.
* **Eagerness** (a lesson): a route bound by a plain `let` in a `do` block is computed before the
  `orElse` that should guard it (an earlier draft of `constTail?` ran `uDecideCH` for 16 s before a
  route that answers in 50 ms); the routes of `constPiece?` are a list of thunks.

### 3. The elementary side: torsion relations read off the residues (`RelTors.lean`)

* **The family** (`py/efam.py`, `py/checkE.py`): `c d/dx log((p + q√f)/(p − q√f))`, `v = eˣ`,
  with `div(p + q y)` a torsion relation of order 3 to 8: Tate normal forms `E(b, c)` (orders 4
  to 8) moved to `v = a`, `curve3` (order 3); `n T`, the conjugate pair `Q` on a line through `T`
  (`Q ~ −T`, so `n Q`), `Q + (n − 1)(−T)`, the cubic orbit `C` on a conic through `T`
  (`n C`, `2n C`, `C + (n − 1)(−T)`); genus 2: `f = p₀² − c (v − r)⁵` (`T` of order 5), quartic
  orbits through `T` (`5 C`, `C + 4(−T)`); `f = p² − c ∏ Sₖ^{nₖ}` (quintics, sextics with and
  without a rational root, `p² − f = 2(v² + 1)³` etc.); a111's quintic. `U` by linear algebra in
  sympy. 144 inputs, written `A(eˣ)/(B(eˣ) √f(eˣ))`; the forms `√f A/(B f)` (radicand in the
  denominator) also all pass.
* **Before** (clone's initial state, `--ref`, 40 s): 122 *elementary* (16 over 5 s, up to 31 s,
  by `uDecideCE`, `uDecideRelK`, `uDecideRelXEWK`…), 20 refused (the genus-2 quartic orbits, two
  sextics, a111's quintic), 2 without an answer (cubic orbits of order 7).
* **The route.** `RelPT.relPropT` (untrusted): the orbits of the denominator (rational poles
  included) with `A ≡ Yₖ²` modulo them, the residue `cₖ` on the sheet `θ = Yₖ` by `resConst`
  (simple poles; all must be constants), the points above `t = 0` when `e₁(0)` is finite and
  `A(0)` a nonzero square, `n` the primitive vector (`primVec`, `∑ |nₖ| deg Sₖ ≤ 48`), the
  multiples `m` (`mults`: odd degree, the order of the Mumford pair of `n` at the first two good
  primes below 113 by a111's `orderOf`, kept only when equal; even degree `1 … 6` with
  `m ∑ ≤ 24`), `pairOf` (a109), `searchMC 48 52` (a108's `searchM` with larger bounds), and
  `propUT`: `N = p² − A q²` factored as `c₀ tʲ ∏ Sₖ^{eₖ}`, the constant and remainder of
  a108's `tryUM`, `F` when found.
* **The check** (`RLT`): `zeroNFK K` (a108's `zeroNF` with `K` levels of the nonzero test:
  the integrands' denominators have up to 10 terms in `eˣ`), `nzNF` (the numerator of a normal
  form known nonzero), `prodL`; **`relCheckT_iff`**: under `(e − e′) U Ū = c (U′ Ū − Ū′ U)`,
  `U Ū = c₀ ∏ fs`, `c₀ ≠ 0`, every factor `nzNF`, `HasElementaryIntegral e ↔
  HasElementaryIntegral e′`. a108's `relCheck` fails on all of these (its normal forms must
  invert `U`, and `nzT 8` does not reach norms of 9+ terms; with 24 levels it took 24 s and still
  failed on a cubic orbit `× 4`).
* **The deciders.** `uDecideRelT D` (*elementary* when `e′ = 0`, else `dF D` on `e′`),
  **`uDecideRelT_ok`**, `uDecideRelTX = uDecideRelT relDE` (**`uDecideRelTX_spec`**);
  `kapCandsT` (`κ` the squarefree part of a constant `A mod Sₖ`), `uDecideRelTK` (a88's
  `kapRun`), **`uDecideRelTK_ok`**, **`uDecideRelTK_spec`**.
* **CLI**: `PE.constRelT?`, `PE.constRelTK?` (route definitions); in `relPE`, before
  `constRelM?` (chain edit). Cost on the 720 grid inputs: at most 0.7 s (the even-degree
  multiples), 0.03 s typically.
* **After**: all 144 answered in at most 0.8 s (143 *elementary*, a111's quintic *not
  elementary*: the class `(S, −1) + 3(0, 1)` on `y² = 1 − 2v² − v⁵` has order 8, `U` has 48
  zeros, and the remainder `−(19v + 5) dv/(24 √g)` is holomorphic and nonzero).

### Proved (standard axioms: `propext`, `Classical.choice`, `Quot.sound`)

`Uni.RLT.zeroNFK_val`, `Uni.RLT.nzNF_ne`, `Uni.RLT.prodL_ne`, **`Uni.RLT.relCheckT_iff`**,
**`Uni.uDecideRelT_ok`**, `Uni.uDecideRelTX_ok`, **`Uni.uDecideRelTX_spec`**,
`Uni.uDecideRelTK_ok`, **`Uni.uDecideRelTK_spec`** (`RelTors.lean`); `Sup.torsCap_spec`,
**`Sup.supPtsMC_sound`**, `Curves.MT.Front.kumSupPtsMC_spec`, `rawSoundN_certPMC`,
`Uni.uDecideSHMC_spec`, `Uni.uDecideQ4MC_spec`, **`Uni.uDecideCMC_spec`**, and the uncapped
`uDecideSHMB_spec`, `uDecideQ4MB_spec`, `uDecideCMB_spec` (`ConstMoveB.lean`); `Uni.uDecideCMu6_spec`,
`Uni.uDecideCMob_spec` rechecked after the proposer edits (`agents/a122/ax122.out`). 3 new files
(`RelTors`, `ConstTail`, `ConstMoveB`); edited: `CLI/Parse.lean`, `RischTragerBronstein.lean`, and
one guard each in the untrusted proposers of `ConstMumRoute.lean` and `ConstMobRoute.lean`.

### Checked independently

* E (`py/checkE.py`, sympy): `expr(log v) √f − c v (2 p q′ f + p q f′ − 2 p′ q f)/(p² − q² f)`
  cancels to 0, and the derivative of `c log((p + q√f)/(p − q√f))` at `v = eˣ` matches the
  expression to 15 digits at three points with `f(eˣ) > 0` (mpmath): 146 of 146 (all forms), the
  34 new E vectors among them.
* a111's quintic (`py/checkA111.py`, sympy): residues `−y/6` at the roots of `v³ + 2` (`y² = 1`)
  and `y₀/2` above `v = 0`; `U` with divisor `8[(S, −1) + 3(0, 1)] − 48∞` by linear algebra
  (norm `v²⁴ (v³ + 2)⁸`); remainder `(−19v/24 − 5/24) dv/√g`, holomorphic and nonzero, so not
  exact: *not elementary*.
* The 5 N grid vectors: a116's `check116.py` (a rational pole `a`, certificate primes for the
  other orbits, Cantor orders at two primes or, for quartics, linear algebra modulo `p`).

### Benchmarks

Final binary in clone `rtb-a122`, 3163 vectors (the clone's 3123 and the 40 new), two modes at a
time, other agents' jobs running on the Mac (`agents/a122/b_*.out`):

| mode | result | total | slowest | the 40 new |
|---|---|---|---|---|
| default (`bench.py 20`) | ok 3163, wrong 0, timeout 0 | 1715.2 s | 8.68 s `exp(x)/(exp(2x)+sin(2x))` | at most 1.5 s |
| `--total` | ok 3163, wrong 0, timeout 0, outside 0 | 1851.4 s | 9.50 s `exp(3x)/(exp(2x)+cos(x))` | at most 1.4 s |
| `--ref` | ok 3163, wrong 0, timeout 0, outside 0 | 1000.1 s | 6.85 s `root(2x^6+1, 6)` | at most 1.5 s |
| `--nocert` (`bench.py 60`) | ok 3163, wrong 0, timeout 0, outside 0 | 951.5 s | 6.65 s | at most 1.0 s |

Against `tests/baseline*.txt` (2994 common vectors): no answer changed. `--ref` 1004 → 940 s and
`--nocert` 956 → 888 s on the common vectors; default and `--total` are 13 to 15 % slower on them,
spread over trigonometric and tower vectors that never reach the changed code (load: the
slowest moved are `exp(x)/(exp(2x)+sin(2x))`, `1/(1+cbrt(tan(x)))`, `cbrt(x^3+x+1)`). Among the
constant curves, `√(e⁴ˣ + e²ˣ + eˣ + 1)/(e⁴ˣ + 3)` went from 1.2 to 2.1 s (`uDecideCK4`,
`uDecideCMu6` fail before `uDecideCQT` answers).

### Left

1. **Three grid inputs still take 5 to 8 s** (`√(−e⁴ˣ + 2e²ˣ + 6eˣ + 2)(eˣ + 1)/(e²ˣ + eˣ + 1)`:
   `uDecideCMC` 6 s, `uDecideCNQ` would answer in 0.8 s but fails slowly elsewhere;
   `uDecideCMob` 6 to 9 s on a sextic with multiplicities between 17 and 64). The other routes
   that can fail slowly (2 to 5 s): `uDecideCQT`, `uDecideCK4`, `uDecideCMu6`, `uDecideCQP` on
   quartics with large pole fields.
2. `uDecideCMC` still runs past 12 s on 5 survey inputs; a cheaper route answers each first. The
   cap is on the degree of the divisor handed to the oracle, not on the oracle itself.
3. The 9 sextic refusals of a118 (`lc/q₀` a rational square; task 3): not started.
4. The elementary side on curves of even degree tries `m ≤ 6` (no `orderOf` for two points at
   infinity), and needs every residue rational after one twist; residues in a number field and
   double poles are not read (a108's `relPropM`/a109's `relPropMN` remain for those).

## a200 — non-torsion certificates in genus ≥ 2 over ℚ by Cantor chains, before the order search

Targets: survey194 cause 5 — w235, w236, w239, w245, w249 (`1/((x − a)√f)`,
`(x + 2)/((x − 2)√f)`, `deg f` = 9, 11, genus 4 and 5), no answer in 16 s by default and an
`--ref` budget refusal ("supPts over a number field of degree 1, with an order search of bound
80"); o015 and r1300–r1302 (see "Left"). Mac mini, load 14–25 during all measurements (five
other agents building and benchmarking).

### What already existed

a109/a111's `Uni.uDecideSHMu` (`Mixed/ConstMumRoute.lean`, `uDecideSHMu_spec`) decides all five
targets *not elementary* in 0.3–1.4 s (compiled): the residues lie on one line `γ ℚ(α)`, the
divisor of the trace functional is a sum of Mumford pairs over `ℚ`, and its infinite order is
certified by Cantor chains at two primes (`mumCheckC_sound`). It was proved but reached only
through `uDecideCMu6` (exponential inputs); for `x`-inputs nothing called it. Over all of
`tests/integrals.txt` (one square root of odd degree ≥ 3, 57 vectors) it answers `some false`
only on `N` vectors and `none` otherwise.

Its limit: one line of residues over `ℚ`. `1/(x(x − 1)√(x⁹ + 2x + 5))` (residues `−1/√5`,
`1/√8`, `ℚ`-independent; the front end works over a field of degree 4) still ran out of budget.

### The oracle (`Mixed/TorsCantor.lean`, proved)

* `chainAt R fK α β mu V0 steps`: the reduced points (distinct), `U₀ = ∏ (x − ᾱ)^μ`, `V₀`
  checked (`U₀ ∣ V₀² − f̄`, `V₀(ᾱ) = β̄`, `gcd(U₀, f̄) = 1`), then `MC.chainEnd`.
* `prinTestR_of_cantor`: `MC.chain_pos` on `stdSuper (ZMod p) f̄ 2` plus
  `principalMulN_iff_test` — `prinTestR` holds for `N`.
* `not_principal_of_cantor`: if `PrincipalMulN f 2 … mq t` over `K`, then (through
  `RedValid`, `NegRed.principal_reduce`, `principal_zmod_of_res`) it holds modulo `ℓ`, against
  `MC.chain_neg`.
* `decideMC` / `decideMC_spec`: two positive ends at `p ≠ q`, a negative end at `ℓ` for
  `t = tFast p q N_p N_q`; `torsDecideH_spec` then gives "no multiple is principal".
* `torsOracleMC` / `torsOracleMC_spec : TorsSpecN fK n (torsOracleMC …)`: the oracle never gives
  an order (`torsOracleMC_ne`); a `some none` answer is checked at three `goodPrime` primes.
  The front end passes `gammaL α β mq 1` with the conjugate points at multiplicity 0; they are
  dropped (`nzPts`, `prinL_filter`, `prinL_map_iff`), otherwise `U₀` would not be squarefree in
  `x` (two points over one `x`).
* `supPtsFrontMC`, `supPtsFrontMC_specI`, `kumSupPtsCC_spec`, `rawSoundN_certMC`,
  `Uni.uDecideMC_spec`, `Uni.uDecideMC_ok`: the cyclotomic front end over `ℚ[θ]/(M)`, the
  field from `KS.cycField 2 vals₀ f D [0, 1]` as `KS.frontStages` builds it.

All with `[propext, Classical.choice, Quot.sound]` (`axioms.txt`).

### The proposal (untrusted) and what made it work

* Orders by baby-step giant-step over the whole Hasse–Weil interval (a111's `MCP.orderOf`), the
  chains by `MCP.chainFor`. Widths grow as `p^g`: with genus 5 and a width cap of `1.1 · 10⁹`
  only primes below 49 qualify, and `goodPrime` needs `g` base points with distinct `x`, so
  `p ≥ 11` in practice: few candidates.
* **The checker takes only reduced divisors prime to `f̄`** (`validC`): a chain through a
  multiple of the class containing a Weierstrass point fails. With a root of `f̄` modulo `p` this
  happens on a good fraction of 30-step chains at `p ≈ 20` (first trace: w235, w239, w245 had
  `chainAt none` on the positive chains at 11, 13). Fixes: the primes modulo which `f̄` has no
  root come first, and every proposed triple is run through the checker (`withMC`) before it is
  returned; a failing pair moves on to the next candidate.
* The search stops at the first prime past the width cap (it went through all primes below 2000
  before, each with a `goodPrime` base-point search of cost `p²`: w235 ran past 200 s).
* `fieldMC` only when the poles outside the branch points are rational (`KS.ptCands`): with the
  poles at the roots of `x² − x + 2`, the field search of the front end did not end in 40 s.

### The route (`CLI/Parse.lean`)

`a200MuText`: one square root (`nodes = [root 2 a]`), `a` a polynomial of odd degree ≥ 5, no
trigonometric arguments; `uDecideSHMu` first, then `uDecideMC`; only *not elementary* is
printed. First in the early `dec` chain of `refText`, which every mode reaches.

### Measurements (`rtb`, seconds; before = main binary, after = clone `rtb-a200`)

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| w235 before | 16.1 no answer | 16.1 | 5.5 budget refusal | > 25 |
| w235 after | 2.5 N | 1.3 N | 1.4 N | 0.9 N |
| w236 before | 16.1 | 16.1 | 5.0 refusal | > 25 |
| w236 after | 1.0 N | 0.8 N | 0.6 N | 0.5 N |
| w239 before | 16.1 | 16.1 | 4.1 refusal | > 25 |
| w239 after | 0.9 N | 1.2 N | 1.0 N | 0.8 N |
| w245 before | 16.1 | 16.1 | 4.1 refusal | > 25 |
| w245 after | 0.8 N | 0.6 N | 0.7 N | 0.7 N |
| w249 before | 16.1 | 16.1 | 4.5 refusal | > 25 |
| w249 after | 1.0 N | 1.1 N | 1.0 N | 1.0 N |
| `1/(x(x−1)√(x⁹+2x+5))` before | 16 no answer | — | 8 refusal | — |
| `1/(x(x−1)√(x⁹+2x+5))` after | 0.9 N | 0.9 N | 0.8 N | 0.8 N |

Compiled `uDecideMC` alone (Diag): w235 1.4 s, w236 1.0, w239 0.5, w245 0.7, w249 0.7;
`1/(x(x − 1)√(x⁹ + 2x + 5))` 0.7, `1/((x − 1)(x − 2)√(x⁹ + x + 3))` 0.5,
`(x + 3)/(x(x + 2)√(x⁹ − x + 2))` 0.8. Over the gated vectors of `tests/integrals.txt` it adds at
most 1.6 s before the route that answers (on elementary inputs with a torsion divisor it gives
`none`).

### Benchmark (clone `rtb-a200`, `tests/integrals.txt` plus the 8 new vectors, `b_*.out`)

| mode | result | 5980 common vectors: after / baseline | slowest | the 8 new |
|---|---|---|---|---|
| default (`bench.py 20`) | ok 5997, wrong 0, timeout 0 | 3553.6 / 2485.8 s | 9.10 s | 0.51–1.23 s |
| `--total` | ok 5997, wrong 0, timeout 0, outside 0 | 2932.3 / 2635.4 s | 8.75 s | 0.44–0.98 s |
| `--ref` | ok 5997, wrong 0, timeout 0, outside 0 | 1877.9 / 1531.5 s | 8.58 s | 0.35–0.91 s |
| `--nocert` (`bench.py 60`) | ok 5997, wrong 0, timeout 0, outside 0 | 1441.4 / 1467.7 s | 6.98 s | 0.30–0.79 s |

No answer changed against `tests/baseline*.txt`. The default run went at Mac load 15–18, the
others at 8–12 (two at a time); the default slowdown is spread evenly (on the 269 plain
one-square-root vectors, most of which never pass the gate, it is the same 40 % as on tower and
trigonometric vectors that never reach the new code), and `--nocert` at low load is at baseline.

### Left

1. **o015** `x^(1/3)/(1 − 3x^(3/2))^(1/6)`: the tool already reads `root(x, 3) = root(x, 6)²`,
   `root(x, 2) = root(x, 6)³`, but then has `root(1 − 3 root(x, 6)⁹, 6)` over `root(x, 6)`, a
   tower of two radicals. With `x = t⁶` it is `6 t⁷ (1 − 3t⁹)^(−1/6) dt`, decided N in 8 ms by
   `uDecideSG`/`uDecideCG`. Missing: a reading "the variable `t = root(x, L)`, `x = t^L`" for any
   decider (the reverse of `chebDecide`'s `u = xⁿ`: same field, derivation scaled by
   `L t^(L−1)`, the node `root(x, L)` becoming the variable). Not cheap: a new `UE`
   transformation with its realization proof (`subG_spec`-like).
2. **r1300–r1302**: constant radicals (`3^(1/3)`, `2^(1/3)`, `√3`, `2^(2/3)`) beside
   `√(±3x³ − 2)`, `√(x³ + 1)`: genus-1 curves over `ℚ(2^(1/3), …)` with poles at constant cube
   roots. The parser counts the constants as radicals ("several different radicals");
   `cfDecideG` only takes constant *factors* out. Needed: the constant field `ℚ(c)` as the base
   of the reading (the curve over a number field and the elliptic deciders over it). Not cheap.
3. `uDecideMC` gives `none` on `x/((x + 1)(x − 2)√(x¹¹ + 3))` and
   `1/((x + 1)(x − 3)√(x¹¹ + x² + 2))` (genus 5: within the width cap only primes up to 47, and
   the chains at the few good ones pass through Weierstrass points); `1/((x² − 3)√(x⁹ + x + 1))`
   is excluded by the rational-pole gate (it is decided in 2 s without the gate, but irrational
   poles can make the field search run for minutes). A chain checker that takes divisors
   meeting the branch points (Cantor's composition with `gcd(u, f) ≠ 1`), or other addition
   chains (multiples `k N` for small `k`), would lift both.
4. Superelliptic `yⁿ = f`, `n ≥ 3`: not attempted (a111's checker is for `n = 2`).


## a206 — a root of `x` as the variable (o015); constant radicals (r1300–r1302) diagnosed, not done

Clone `rtb-a206` (Mac mini) at main 7ba5ea4. New: `Mixed/PowVar206.lean` (theorems),
`CLI/Read206.lean` (the pre-reading `a206Pre`), two lines in `Main.answer`. Standard axioms only
(`axioms.txt`), no Schanuel.

### The reading `t = x^{1/L}` (a200's "Left" 1)

*Theorem.* `Uni.PW.hei_powRead (hL : 0 < L) (ht : 0 < t) e hg₁ hg₂ :
HasElementaryIntegral (gR ((t:ℂ)^L) ov0 e) ↔ HasElementaryIntegral (gR t ov0 (powRead L e))`,
with `hg₁ : Good t ov0 (substX (mkNat .x L) e)`, `hg₂ : Good t ov0 (powRead L e)`, `ov0` the
principal branches. `powRead L e = (L · x^{L−1}) · powSub L e`, where `powSub` replaces `x` by
`x^L` and `root(x, n)` (`n ∣ L`) by `x^{L/n}`. Each side is over the differential field of the
germs of its own node functions (`RF`), so the statement is the same kind as a183/a196's readings
(`hei_germ_eq'`), and the CLI composes it textually.

Proof, in three steps.
1. `hei_powX`: the germ map `pwM : Mer w →+* Mer z` of `y ↦ y^L` (`w = z^L`, `z ≠ 0`), with
   `(pwM a)′ = L z^{L−1} · pwM a′` (`pwM_deriv`). The pulled-back field `pwR(RF w e)` is
   `RF z (substX x^L e)` with one root step adjoined: `ρ₀ = z (u/w)^{1/L}`, `ρ₀^L = x` near `w`
   (`rho0`, `rho0_pow`, `pwM_rho0`).
   - `hei_rootStep` (a root step `ρ^L ∈ DS S₁` changes nothing, following
     `hei_DS_of_expPolySteps`, with `ρ′ = (ρ^L)′/(L ρ^{L−1})`) removes `ρ₀`.
   - `hei_map_rescaled` (an isomorphism of differential fields up to a unit factor `κ` on the
     derivation: `HEI (κ · j f) ↔ HEI f`) carries the question across.
2. `fv_powSub_pt`: pointwise, `fv (powSub L e) y = fv e (y^L)` near a positive real `y`, because
   `(y^L)^{1/n} = y^{L/n}` for real `y > 0` (`ev_root_id`). Then `hei_germ_eq'` exchanges
   `substX x^L e` for `powSub L e`.
3. The gates of the CLI:
   - only roots as nodes;
   - at least one `root(x, n)`;
   - at least one other root whose radicand contains `x`;
   - `2 ≤ L ≤ 24`;
   - no `root(x, ·)` left after `powSub`;
   - `goodChk` at the first `t₀` of `[1/2, 1/3, 2/3, 1/5, 1, 3/2, 2, 3, 1/7, 5]` on both
     expressions;
   - the printed reading is parsed back and checked by `peGuard`;
   - `L t^{L−1} f(t^L) = g(t)` at positive sample points (`agree`).

   The reading then goes to every mode.

Before and after, on the main binary 7ba5ea4 and the clone. Seconds, Mac load 12–16.

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| o015 `x^(1/3)/(1 − 3x^(3/2))^(1/6)` | no answer 16.1 → N 0.20 | outside 16.1 → N 0.18 | timeout 25 → N 0.08 | timeout 25 → N 0.07 |
| `x^(2/3)(1 + x^(3/2))^(−1/6)` | no answer 16.1 → N 0.20 | outside 16.1 → N 0.20 | timeout → N 0.08 | timeout → N 0.06 |
| `x^(1/3)(1 + x^(7/2))^(−1/6)` | no answer 16.1 → N 0.22 | outside 16.1 → N 0.21 | timeout → N 0.09 | timeout → N 0.09 |
| `x^(1/3)(1 + x^(3/2))^(−17/9)` | E 0.75 → E 0.46 | E 0.23 → E 0.35 | E 0.18 → E 0.09 | E 0.19 → E 0.10 |
| `x^(1/2)(1 + x^(3/4))^(1/3)` | E 2.67 → E 0.09 | E 2.60 → E 0.09 | E 0.07 → E 0.07 | E 0.07 → E 0.07 |
| `x^(2/3)(3 + x^(5/4))^(−7/3)` | E 4.08 → E 4.09 | E 1.52 → E 4.08 | E 1.52 → E 0.10 | E 1.64 → E 0.11 |
| `x^(1/4)(1 − x^(5/6))^(−5/2)` | E 0.55 → E 0.28 | E 0.21 → E 0.28 | E 0.16 → E 0.08 | E 0.15 → E 0.08 |

`x^(2/3)(3 + x^(5/4))^(−7/3)` is slower in `--total`: 1.5 s → 4.1 s, with the same answer.
- Before, `uRun_spec` decided the form with `root(x, 12)`.
- Now `chebDecide` decides the read form, and the search for a certified antiderivative is
  abandoned after its 4 s clock.
- The decision alone takes 0.1 s (`--ref`).

In a sweep of 16 Chebyshev binomials `x^a (c + d x^b)^p` (a, b fractional with different
denominators), the three that timed out are decided in every mode. The others give the same answer as before.
- Most take the same time or less.
- The two with `b = 5/4` (`L = 12`) are slower in `--total`:
  `x^(2/3)(3 + x^(5/4))^(−1/3)` goes from 0.14 s to 3.1 s (the same cause as above).

Suite: the gate fires on 77 of the 332 suite vectors with a fractional power of `x` (52 E, 25 N),
and each answer matches the expected one in `--ref`.

### Constant radicals, r1300–r1302 (a200's "Left" 2): not done

- **r1302** `(3x + 2)/((x + 2^{2/3}) √(x³ + 1))`: one constant radical, so it reaches
  `uDecideCurveNF`.
  - `curveNFFast` gives `none`.
  - `buildPtsExtNF` gives the degree-6 field `[31, 36, 27, −4, 9, 0, 1]` (`ℚ(2^{1/3}, √−3)`) in
    30 ms.
  - `curveNFPtsAt` then does not return within 60 s, whatever the torsion oracle. A diagnostic
    executable (not in the diff) tried four oracles: `torsNF` as is, `torsSearch` with bound 6
    or 12 first, and a192's `torsNegNF`. None returned.
  - Profile (`sample`): `Rat.add`/`Rat.mul` inside `CPoly.integrateRational`/`hermite`
    (specialised in `PrimPolyExample`), and `EllAlgo.fracG`/`ellCert`. So the time goes to
    rational arithmetic over the degree-6 field, not to the torsion bound.
  - The pole is 3-torsion: on `y² = x³ + 1` the 3-division polynomial is `3x(x³ + 4)`, and
    `x = −2^{2/3}` is a root of `x³ + 4`. The answer then depends on the residue relation.
  - Needed: a lighter elliptic certificate over `NF M` for small torsion orders, or an
    integral basis over the cubic subfield `ℚ(2^{1/3})` first.
- **r1300, r1301** (three constant radicals: `3^{1/3}`, `2^{1/3}`, `√3`):
  - After `x = (2/3)^{1/3} u`, r1300 is `(1 − √3 − u)/((1 + √3 − u) √(u³ − 1))` up to a constant
    factor. The main binary decides that form (E, Rubi's answer) in 5 s through `acsDecideP`.
  - Missing:
    - a scaling reading `x = κ u` with `κ` an algebraic constant (the realization theorem
      would follow `hei_map_scaled` with a constant node);
    - a normalizer that cancels the constant factor and simplifies `κ³` to a rational.
  - Neither was started.

### Vectors

7 in `newvectors.txt` (3 N, 4 E). The E vectors are checked by sympy differentiation of an
explicit antiderivative (`checks/sympy_E_check.py`), the N vectors by Chebyshev's theorem on
binomial differentials.

## a207 — non-torsion on `yⁿ = f` by index calculus modulo primes: cube roots, Weierstrass chains, quadratic poles

Targets (TASK a207): (1) superelliptic `yⁿ = f`, `n ≥ 3`: `1/((x − 1)∛(x⁷ + x + 3))` (genus 6),
`x/((x + 2)∛(x⁸ + 2x + 1))` (genus 7); (2) irrational poles: `1/((x² − 3)√(x⁹ + x + 1))`; (3)
chains through Weierstrass points: `x/((x + 1)(x − 2)√(x¹¹ + 3))`,
`1/((x + 1)(x − 3)√(x¹¹ + x² + 2))`. All five: no answer in 16 s by default, a budget refusal in
`--ref` ("the front end supPts over a number field of degree 6 / 8 / 4 …"). Mac mini, load 14–18
(five other agents) during every measurement.

### Why the earlier oracles stop

* a200's `torsOracleMC` is Cantor arithmetic: square roots only, and its proposal (orders by
  baby-step giant-step in the Hasse–Weil interval) needs `Jac(𝔽_p)` small: on `∛(x⁷ + …)`
  (genus 6) `#Jac(𝔽_p) ≈ p⁶`.
* a191's directed chains (genus 2–5, `deg f ≤ 6`) and a192's group law (genus 1) do not reach
  genus 6–9.
* (3): the chains of a200 for the two poles meet Weierstrass points modulo the primes it tries;
  (2): the field of the poles and ordinates has degree 8 (`ℚ(√3, √f(√3), √f(−√3))`), so the
  reductions are at primes that split completely there, and the old order search gives up.

### The certificate and the proposal (`Mixed/TorsIndex.lean`)

The certificate is a192's (`torsDecideNT_spec`), unchanged: `ChainCert`s at `p ≠ q` — effective
divisors `R_k` on rational points `V` of the reduced curve, each principal by `chRel` (one
checked relation), integers `z_k` with `∑ z_k R_k = N Γ̄` — and at `ℓ` the negative certificate
for `t = gcd(N_p p^e, N_q q^e)`: `t Γ̄` (plus a principal part) not principal, by the exact
`supPrincipalC`. Proved here:

* `torsDecideNTF`, `torsDecideNTF_spec`: the same with `cn.N = tFast p q N_p N_q` (`tFast_eq`):
  the `N` found are up to `10²⁵`, and `p^(N_p + N_q)` is never formed;
* `torsOracleNTF`, `torsOracleNTF_spec : TorsSpecN fK n (torsOracleNTF redAt cp hint fK n)`
  (any `hint`);
* `torsIdxNF M fK n` (over `ℚ[θ]/(M)`, `M` integral; reductions `nfRedAt`), `torsIdxNF_spec`;
* `supPtsFrontI` (a180's `superFrontPtsK2` with this oracle only), `supPtsFrontI_specI`;
  `kumSupPtsCI`, `kumSupPtsCI_spec`; `fieldI` (the field by `KS.cycField`; irrational poles
  outside the branch points only for `n = 2` and `deg f ≥ 9`, at most one quadratic pair, field
  of degree ≤ 8 — see "Left" 1 for why `deg f ≥ 9`);
  `certRNI` (`2 ≤ n ≤ 4`, squarefree, `gcd(n, deg f) = 1`, genus `(n − 1)(d − 1)/2 ≥ 2`),
  `rawSoundN_certI` (through `raw_of_tree`); `Uni.uDecideIdx`, `Uni.uDecideIdx_spec`,
  `Uni.uDecideIdx_ok`.

All with `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

The proposal `IC.hintI` (untrusted, all of `namespace Sup.IC`):

* relations: functions `a(x) + b(x) y` (`deg a ≤ A`, `deg b ≤ B ≤ 2`) through `A + B + 1`
  random points of `V` (a kernel vector mod `p`, `KerP.kerModP`); the norm `aⁿ − (−b)ⁿ f`
  divided by the chosen abscissas must split into linear factors, each root giving a point of
  `V` with `y = −a/b`. The shapes `(A, B)` are those of least residual degree
  `max(nA, nB + d) − A − B − 1` and one more (`IC.fams`): `y³ = deg 7` → residual 4, `y² = deg 11`
  → residual 5. Fibres `x − a` with `n` rational points too. The first attempts go through the
  points of `Γ̄`, so `Γ̄` is in the span early.
* the multiple: fraction-free (Bareiss) elimination over `ℤ` of `∑ z_k R_k = γ` in rounds
  (`|V| + 5` relations, then 15 more per round; at most 6 rounds and 60 000 attempts); the
  solution's denominator is `N`. Run twice (relations in reverse order) and combined by Bézout,
  which usually removes a spurious factor of the index of the relation lattice.
* primes: `p ≡ 1 (mod n)` below 700, `quickGood` and the oracle's own `goodPrime` (good
  reduction, the points of `Γ` distinct and off `y = 0`), and `poolOK` (expected relations
  `∑ p^(A+B+1)/D! + p/n ≥ 1.5 p`, D the zero count of the shape: small primes give too few
  distinct relations — at `p = 37` the genus-7 curve has 3); positive certificates at the first
  6 good primes in turn, and after each, the pairs by increasing `t` (`tFast`); for the first
  `t` with `t · deg Γ ≤ 120`, a good prime where `t Γ̄` is not principal; if there is none the
  class is most likely torsion and the proposal stops (`none`).
* the Weierstrass points (`y = 0`) are not in `V`; a relation through one is dropped. This is
  all that (3) needed.

Costs (compiled, Diag): s1 1.1 s (`p = 67, 127`, `t = 2`), s2 3–5 s (`61, 67`, `t = 14`), w1
1.3 s (`23, 31`, `t = 23`), w2 2–6 s (`17, 79`, `t = 1`), the quadratic-pole inputs 1.5–2.7 s
in a field of degree 8; the checker (relations, `∑ z R = N Γ̄`, `supPrincipalC`) about 50 ms.
`1/(x ∜(x⁷ + 2x + 5))` (`n = 4`, genus 9) needs `p ≥ 250` (only 269 and 389 succeed): 23–27 s.

### Measurements (`rtb`, seconds; before = main binary `~/src/rtb`, after = clone `rtb-a207`)

| input | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|
| s1 `1/((x−1)∛(x⁷+x+3))` before | 16.1 no answer | 16.1 no answer | 0.6 budget refusal | > 40 |
| s1 after | 1.3 N | 1.3 N | 2.4 N | 1.4 N |
| s2 `x/((x+2)∛(x⁸+2x+1))` before | 16.1 | 16.2 | 1.3 refusal | > 40 |
| s2 after | 3.7 N | 3.5 N | 3.5 N | 3.7 N |
| s4 `1/(x∜(x⁷+2x+5))` before | 16.1 | 16.1 | 2.4 refusal | > 40 |
| s4 after | 16.1 no answer | 16.1 no answer | 23.4 N | 26.8 N |
| i1 `1/((x²−3)√(x⁹+x+1))` before | 16.1 | 16.1 | 3.2 refusal | > 40 |
| i1 after | 1.8 N | 3.3 N | 1.5 N | 1.8 N |
| i3 `x/((x²−2)√(x⁹+2x+5))` before | 16.1 | 16.1 | 2.6 refusal | > 40 |
| i3 after | 2.3 N | 3.6 N | 1.9 N | 1.9 N |
| i4 `1/((x²+3)√(x¹¹+x+1))` before | 16.1 | 16.1 | 3.3 refusal | > 40 |
| i4 after | 2.9 N | 4.2 N | 3.4 N | 2.5 N |
| i6 `(x²+1)/((x²−7)√(x⁹−2x+3))` before | 16.1 | 16.1 | 12.2 refusal | > 40 |
| i6 after | 1.8 N | 2.2 N | 1.9 N | 1.6 N |
| w1 `x/((x+1)(x−2)√(x¹¹+3))` before | 16.1 | 16.1 | 11.7 refusal | > 40 |
| w1 after | 3.9 N | 4.8 N | 3.8 N | 3.2 N |
| w2 `1/((x+1)(x−3)√(x¹¹+x²+2))` before | 16.1 | 16.1 | 8.9 refusal | > 40 |
| w2 after | 6.8 N | 8.5 N | 6.9 N | 6.2 N |
| i7 `1/((x²−5)√(x⁷−x+2))` before / after | 16.1 / 16.1 | 16.1 / 16.1 | > 40 / > 40 | > 40 / > 40 |
| i8 `1/(x(x²−2)√(x⁹+x+3))` before / after | 16.1 / 16.1 | 16.1 / 16.1 | 2.6 / 3.6 refusal | > 40 / > 40 |

Already decided before and still N: `1/((x−1)∛(x⁵+x+3))`, `1/((x−2)∛(x⁴+x+1))` (now by
`uDecideIdx` in `--ref`/`--nocert`, 0.8–1.5 s), `1/((x²+1)√(x⁷+x+3))` (deg 7: not gated in,
`uSearchAns` as before), `(x+1)/((x²+x+1)√(x⁷+2x+3))` (a200's route first, 0.3 s). The table
above was measured before the `deg f ≥ 9` gate; after it (`--ref`): s1 1.1, s2 3.4, s4 24.5,
i1 1.6, i3 1.7, i4 3.2, i6 1.6, w1 3.8, w2 6.8 s, i7 > 40, i8 3.5 refusal (unchanged).

### Benchmark (clone `rtb-a207`, `tests/integrals.txt` plus the 7 new vectors, `b_*.out`)

BENCH

### Independent checks (`checks/`, plain Python, nothing from rtb)

* `super_check.py` (`n ≥ 3`): `#Jac(𝔽_p)` as `∏_χ L_χ(1)` from character sums of `f` over
  `𝔽_{p^k}`, `k ≤ ⌈(deg f − 1)/2⌉`, with the functional equation (the top coefficient by the
  factorization of `p` in `ℤ[ζ₃]`/`ℤ[i]`, every candidate kept); cross-checked against
  brute-force point counts (`brute_jac.py`). Then `t = gcd(J_p p^e, J_q q^e)` and `t Γ̄` not
  principal modulo `ℓ` by linear algebra in `L(t deg Γ · ∞)` with local expansions of `y`
  (`sanity_principal.py`: `div(x − 1)` is found principal, `P₀ + P₁ − 2∞` not). s1: `J = 3108816`
  at 13, `107559726547` at 67, `t = 13`, `13 Γ̄` not principal mod 127; s2: `t = 9` (7, 37),
  not principal mod 61; s4: `t = 180` (101, 109), not principal mod 149.
* `cantor_check.py` (a200's) for w1, w2: the two residues are `ℚ`-independent (`f(a)f(b)` not a
  square), each component a multiple of `2[(a, b) − ∞]`, orders incompatible at two primes.
* `irr_check.py` for the quadratic poles: `(r/r')²` is not `±1`, so the two residue lines are
  independent; orders of `[(α, b) − ∞]` at primes of degree one of `ℚ(α, b)` incompatible.

### Left

1. **Root finding over some fields of degree 8 does not end.** `1/((x² − 5)√(x⁷ − x + 2))` (i7):
   in the field `ℚ(√5, √f(√5), √f(−√5))` (coefficients near `10¹¹`) the front end's untrusted
   residues (`ptsResidues`: `nfRoots`/`nfNth`, Trager norms factored by Zassenhaus) do not end
   within 40 s, before any torsion question — in the main binary's `--ref` too. The first
   benchmark run found the same on `x√(−x⁵ − 2x⁴ − 2x³ + 4x² + 5)/(x² − x + 2)` (genus 2,
   decided N in 1.6 s by `uDecideORX` before; with the first version of the gate this route ran
   first and hung: default no answer at 16 s). Hence the gate `deg f ≥ 9` for irrational poles
   (no vector of `tests/integrals.txt` has quadratic poles under a root of degree ≥ 9; below
   degree 9 the older routes decide). Not touched: a root finder for these fields that uses the
   known generators (`α`, `√f(α)`, `√f(ᾱ)` are how `KS.extFieldP` builds the field), or a
   different primitive element, would remove the hang and the gate.
2. **Fields of degree 16** (`1/(x(x² − 2)√(x⁹ + x + 3))`: a rational and a quadratic pole):
   `fieldI` keeps degree ≤ 8. In Diag at irr 2 with no degree cap it took 22 s (primes ≈ 170–310
   split completely). Same refusal as before.
3. **`n = 4`, genus 9** (`1/(x∜(x⁷ + 2x + 5))`): decided only without the 16 s limit (23–27 s);
   the relation pool needs `p ≳ 250`. A better shape family (functions in `y²` as well) or a
   sieve for the residual splitting would be the next step.
4. **w2 at 6–8 s** (positive certificates at 17 and 79; at the good prime between them the
   relations found do not reach `Γ̄` within 6 rounds, and the pair (17, 79) needs a third prime
   for `t = 1`): not added to `tests/integrals.txt` (over ~5 s); a target nonetheless.

<!-- continues notes/torsion-plan.md (new section at the end) -->

## a234 — T7: Mordell–Weil leftovers (pole-free square roots with a part `e₀`; cube roots at an irrational ordinate; the isotrivial sentence)

Clone `rtb-a234` on the VM at faf1f18 + four new modules; nothing existing changed; library only.

### (a) The three "not yet" of the pole-free square-root decider

Two were already done and only the README sentence was stale: `A(0) = 0` (`KEBranch`,
`UnifiedSqrtBranch`; with poles `KXBranch`) and even degree (`KEEven`, `KEEvenG`, `KEEvenW`,
`KEEvenWK`, `UnifiedSqrtEvenK`). The third, a part `e₀` beside `e₁θ`, was done only for the
torsion-oracle decider (`KEFull.ke_full_decides`) and for `kxDecide` (`frontSqrtSumP`); every
`runSqrtK*` asked `(s.split ae).1 = EE.cst 0`.

`Mixed/UnifiedSqrtSumG.lean`:

* `sumWith` / `sumWith_sound`: generic in the solver. The proof is `kl_componentsW` (both
  components of an elementary integrand over a quadratic extension are elementary) and `elM`
  on `e₀`.
* `keAllSolve`: one solver for the three shapes. `keDecidePell` needs odd degree in its
  contract (`hcop`), so it is guarded by a parity test (`kePellSolveO`) and the chain meets
  `SqrtPoleExpSoundE`; `SqrtPoleExpSoundE.orElse` composes solvers.
* `runSqrtSumG` builds the tower of `pre + ae + e₁ + e₀` in this order: `pre` (any expression;
  `preOf` = the exponentials and logarithms of `e` that are not nodes of the radicand) puts
  the nodes of `e₀` below the exponential of the radicand when they do not depend on it.
  `uDecideKS` = no prefix, `uDecideKSP` = `preOf`. Correct for every `pre`
  (`uDecideKSW_spec`).

Measured (one process per example, 100 s, 6 GB; `checks_evs.out`; 11 s of each is imports):

| integrand | decider | answer | time |
|---|---|---|---|
| `1/√(e⁵ˣ−e³ˣ+x²)` | `uDecideKP` | not elementary | 12 s |
| `x + 1/√(e⁵ˣ−e³ˣ+x²)` | `uDecideKP` | none | 11 s |
| the same | `uDecideKS` | not elementary | 13 s |
| `eˣ/x + 1/√(e⁵ˣ−e³ˣ+x²)` | `uDecideKS` | not elementary | 12 s |
| `x + (√(e⁵ˣ−e³ˣ+x²))′` | `uDecideKS` | elementary | 13 s |
| `eˣ/x + (√(…))′` | `uDecideKS` | not elementary | 14 s |
| `x eˣ + 1/√(e²ˣ−eˣ+x²)` | `uDecideKS` | not elementary | 14 s |
| `x eˣ + (√(e²ˣ−eˣ+x²))′`, `eˣ/x + (…)′` | `uDecideKS` | elementary, not elementary | 14 s |
| `x + √(e³ˣ+x eˣ)` | `uDecideKS` | not elementary | 12 s |
| `x eˣ + (√(e³ˣ+x eˣ))′`, `eˣ/x + (…)′` | `uDecideKS` | elementary, not elementary | 12 s |
| `log x + 1/√(e⁵ˣ−e³ˣ+x²)`, `x log x + (…)′` | `uDecideKS` | none (at once) | 12 s |
| `log x + √(e³ˣ+x eˣ)` | `uDecideKSP` | not elementary | 13 s |
| `x log x + (√(e³ˣ+x eˣ))′`, `1/log x + (…)′` | `uDecideKSP` | elementary, not elementary | 64 s |
| `log x + 1/√(e²ˣ−eˣ+x²)`, `x log x + (…)′`, `1/log x + (…)′` | `uDecideKSP` | no answer in 100 s | — |
| `log x + 1/√(e⁵ˣ−e³ˣ+x²)` (first version, prefix on) | | no answer in 100 s; 7.6 GB after 8 min uncapped | — |

So with a logarithm below the exponential only the branch case (`A(0) = 0`) is practical: the
Manin search (odd degree) and the even-degree certificates are slow above level 0. This is the
reason for the two deciders: `uDecideKS` never hangs.

Left: `e₀` with a node above the radicand's exponential; an antiderivative for the `true`
answers; a CLI hook (none: pure library task).

### (b) `ky3OK` relaxed

* `deg A = 3` with `n = 3` is not a relaxation of `ky3OK`: `ky_decided_rel3` (and all of `ky`)
  has `Nat.Coprime n (deg A)`; `θ³ = cubic` has three places at infinity and belongs to the
  several-places framework. For `n = 3` genus 1 forces `deg A = 2`; `n = 4, 6` coprime shapes
  have genus 0 or ≥ 3.
* Data outside `ℚ`, `ℚ·ζʲ`. Two sub-cases.
  1. Coefficients or poles in a field `k` without `ζ` (the tower field): `cm_key` holds word
     for word (`Ell3CMSub.cm_key_sub`, for any `k ⊂ K` with `ζ ∉ k`; `iotaK`). What is missing
     is the certificate itself: heights on `W_B(k)` for `k = Kₘ` (the `recKF` machinery of the
     `kx` side on `Y² = X³ + B`), and ports of `Ell3Cert`, `Ell3PM`, `Ell3Rel`, `KYIndep3`,
     `KYIndep3Main` (~1600 lines). Not M-sized.
  2. The frequent case: rational `A`, rational pole `c`, `d = A(c)` not a cube. The points
     over `c` are `[ζ]ᵏ P₀`, `P₀ = (a₂δ, Y₀)`, `δ³ = d`, `Y₀ = a₂²c + a₂a₁/2`, and
     `P₀ = twHom(P′)`, `P′ = (a₂d, dY₀) ∈ W_{Bd²}(ℚ)`. `Ell3Twist.twist_indep`: with `σ`
     fixing `ζ` and `σδ = ζδ`, a relation `n(u + v[ζ])P₀ + (a + b[ζ])e = 0` with `e` rational
     gives, applying `σ − 1`, `3n(u² − uv + v²)P₀ = 0`, so `P′` is torsion. Hence: `P′` not
     torsion (one `recQ1` certificate over `ℚ` on the twist) ⇒ independence from the fibre
     over 0. `exists_sigma`: the field `ℚ(ζ)(δ)` and `σ` exist. `Ell3Abel.abel3_points`:
     `PrincipalMulN` ⇒ `∑ mᵢψᵢ = 0` in `W_B(F̄)` for points with any coordinates (the first
     half of `pm3_sound`, which was private to rational points).

     **What remains, exactly**: (i) the glue `PrincipalMulN` on points `(c, ζᵏδ)`, `(0, r₀ζʲ)`
     ⇒ the relation of `twist_indep` (embed `ℚ(ζ)(δ)` in `F̄` by two `AdjoinRoot.lift`, pull
     the sum back by the injective `Point.map`, `mulZ² = −1 − mulZ`); ~200 lines, no new idea.
     (ii) a check `ky3OKT` + `kyIndep3T` (cube test of `d`, `recQ1` on `Y² = X³ + Bd²`) and
     its completeness (the converse, `P′` torsion ⇒ a relation, is not
     written), then `ky_decided_rel3` with `ky3OK ∨ ky3OKT`; (iii) the
     reading of the points of `kyDecideRC` in `Kₘ ⊗ N`; (iv) several poles: cube classes
     `d₁, d₂` with `d₁/d₂` not a cube are handled by two automorphisms, equal classes need
     the rank-2 certificate on one twist; (v) a fibre over 0 with `a₀` not a cube (then the
     points over 0 are on a twist too, and the statement is about two twists).

### (c) Isotrivial non-constant curves

Closed in the sources for every `j`, not only quadratic twists: `EllIsoGram.hgap_exists`
(`A = aD²`, `B = bD³`), `EllIso0.hgap_exists_0`, `EllIso1728.hgap_exists_1728`,
`EllIsoGen.hgap_exists_gen`, `ExHFinal.certQ_exists_nc` (every curve that is not `ConstScale`),
descent on `ConstScale` curves (`stepI_complete`), and `KXAllLevels.kxDecideNC_decides` has no
hypothesis on `j`. The sentence "Open: isotrivial non-constant curves" in the README is the
opening of a paragraph that goes on to close it; corrected text in `README-paragraph.md`.

## a242 — R11-8: housekeeping with proofs (continues notes/torsion-plan.md, after the section a234)

Clone `rtb-a242` on the VM at 05ba615. Changed: `RischTragerBronstein.lean`, `CLI/Parse.lean`,
`Mixed/KXCertBridgeTRev.lean`, `Mixed/NKInf0ExpMRD.lean`. New: `Mixed/SqrtSumGate242.lean`,
`Mixed/PowReadT242.lean`, `Mixed/Ell3TwistGlue.lean`, `Mixed/KYIndep3T.lean`.

### The duplicates

Found by listing the fully qualified names of the declarations of every module and looking for
a name declared twice: `Differential.SuperData.rel_of_toShort` (`KXRepS`, `KXCertBridgeTRev`)
and `Curves.MT.MTower.nPlacesR_pos` (`NKInf0ExpMR`, `NKInf0ExpMRD`), as a226 reported; no other
pair. Direction of the import, chosen from the import graph: both `KXRepS` and
`KXCertBridgeTRev` are imported by the tool (about 190 modules of the tool depend on each), so
either direction rebuilds the same part of the tool; `KXCertBridgeTRev` keeps its second lemma
`zero_of_toShort`, which `KXRepS` does not have, and imports `KXRepS`. `NKInf0ExpMR(D)` are not
imported by the tool; `NKInf0ExpMRD` imports `NKInf0ExpMR`. The two copies of each pair had the
same statement (checked on the text), so nothing downstream changes.

Rebuilt after the change: the tool (`lake build rtb`) and the modules outside the tool that
import a changed module, one by one (list in final-report.md). Not rebuilt: the root module
`RischTragerBronstein` (the brief forbids it on the shared VM); a file importing the four
modules of the two pairs together compiles (`work/ax.lean`).

### The hook for `uDecideKS`

* The gate. `uDecideKS` with `e₀ = 0` repeats the solvers of the routes that precede it. The
  gate `Uni.ksGate` computes the split `SE.split` (cheap: a normal form of `e` as `e₀ + e₁θ`)
  and asks `e₀ ≠ 0` syntactically (`EE.cst 0`). `uDecideKSg N e = if ksGate e then uDecideKS N e
  else none`, so `UOK` and the specification are those of `uDecideKS`.
* The place. Tried first: after `powP` (early). Then the route answers before `powB`, `powL`
  and the others on inputs they decide; verdicts equal but answer lines change, and an
  `elementary` answer of `uDecideKS` has no antiderivative. Final: the last route of `refTextE`
  (after `a178TrigGenText`). The decision term by term (`termwiseRef`) runs after `refTextE`
  has failed on the whole expression, so it cannot be put before the hook without restructuring;
  the vectors it answered with one non-elementary part and a sum on a square root over an
  exponential are now answered by the hook (same verdicts). In the benchmark file the hook
  answers one old vector, `1/y where y^2 + 2*y*exp(x) = x + 1`, with the verdict it had; no
  `elementary` answer of the hook occurs there (final-report.md, section 3).
* What the hook adds over `termwiseRef`: two parts that are both not elementary. For a general
  sum that case is open (the sum of two non-elementary integrands can be elementary); here the
  two parts are the components over a quadratic extension, and `kl_componentsW` says each
  component of an elementary integrand is elementary.
* The fuel `N = 3` of `uDecideKS` is the value a234 measured with.

### The glue for `twist_indep`

a234 proved `twist_indep` over the field `K = ℚ(ζ, δ)` built by `exists_sigma` and
`abel3_points` over any algebraically closed field; the decider `kyDecideRC3` works over
`NFM Fc m M` (`Kₘ ⊗ N`). The glue (`twist_glue`) works over any field `F` of characteristic 0
with `ζ` and `δ`:

1. `exists_sigma_lift`: the field `K` of `exists_sigma`, with a ring homomorphism into any
   field that has a `ζ′` and a `δ′` (`K` is a simple extension of a simple extension; the map is
   `AdjoinRoot.lift` twice). So `K → F → F̄`.
2. `mapP`: the map on the points of `Y² = X³ + B` (`B` rational) along a `ℚ`-algebra map,
   injective, a group homomorphism (Mathlib's `Point.map`); the points `(c, ζᵏδ)`, `(0, r₀ζᵏ)`
   of the cubic go, through `quadF` and `mulZ`, to the images of `twHom P′` and of the rational
   point `p0`, each moved by `mulZᵏ`.
3. `abel3_points` in `F̄` turns the principal divisor into a relation among these points;
   pulled back to `K` by injectivity; `twist_indep` gives that the coefficients of `twHom P′`
   and `ζ·twHom P′` vanish, which are the two weighted sums.

The step "not torsion" is `nt_of_recQ1` on the rational twist `Y² = X³ + B d²` (the height
recursion of the existing certificate `kyIndep3`, at the rational point `P′`).

What made the Lean work: the selector `s : Fin R → Bool` (above the pole or above `0`) instead
of two index types, so the statement has the shape of `rel3_sound` and `ky_rel_neg` applies
unchanged; `some_eq_of` (two points with equal coordinates, the proof of non-singularity
transported) outside the section that fixes the fields, or its section variables leak into the
statement; `nt_of_recQ1` needs its implicit `p` given.

`ky3TOK` reads the data of `kyDecide`: `c` from `cs` (one pole, rational, `ky3Tc`), `δ` as
`kyRBe` at the first point above the pole (`ky3Td`), `r₀` from the first point above `0`
(`ky3Tr0`), and checks every point against `(c, ζ^(i mod 3) δ)` or `(0, r₀ζᵏ)`.

Example by `#eval` (`work/tw_ex2.lean`): `θ³ = t² + 8t − 1`, pole `t = 2`, `d = 19`, `B = 17`,
`M = X⁶ + 3X⁵ + 6X⁴ − 31X³ − 51X² + 60X + 400` (sympy `primitive_element` of `∛19` and `ζ`),
`γ = δ/2` (`κ = 19/8`: `ρ = 1/2`). `ky3OK` false, `ky3TOK` true, `kyIndep3T` true on the six
components, `kyIndepBranchT = some false`; `kyIndepBranch = none`.

Not done: the tool. Its cube-root route (`FrontRootSumXF`, `KYFastMain`) is written for the
fixed `M = [1, 1, 1]`; a route for this case needs `M` computed per input (a primitive element
of `ℚ(ζ, ∛d)`, its irreducibility by `Kron.irredQ` at run time, the instances
`Fact (Irreducible (liftQ …))` by `liftQ_irr_linear`), which is a port of those two files, not
glue.

### The tagged answers

`a228RadTag` fell back to the old tag when `PE.toUE` is `none` (sines, cosines). `PE.toUET`
keeps them and `UET.toUE` reads them through `exp(i a)`; `fv_toUE` says the complex function is
the same. So `feq` applies to the two readings (`feqT`). First attempt: `goodChk` on both
readings; passes for `cos x · asinh(x/2) + …`, fails for the two with a tangent, because
`goodChk` proves analyticity of the whole expression and wants an enclosure away from 0 under
every reciprocal, and the value of `(τ + 1/τ)/2` has no real enclosure in the checker (`τ`
complex). `Good` itself asks nothing of `inv`, and `hei_feq` needs `Good` only: `goodW`
descends through `+ · − ⁻¹` and calls `goodChk` at the nodes. The function may have a pole at
the point; the theorem is about the germ field generated by the nodes, where that is
harmless.

The five left: `RealBranch` plans for `(−x² + x − 2)^(2/3)`, `(−x² − 2x − 1)^(1/4)`. The
radicand is negative at every real point, `goodChk` wants the argument of a root in the slit
plane with a positive real enclosure, so no rational point passes. A proof needs a point off
the real axis and enclosures of complex values (real and imaginary parts), for `gk` and for
`brOK`: a new checker, not attempted.

### Lessons

* The answer of `refTextE` is not the last word in the default mode: `termwiseRef` and the
  late readings run after it. A route added "last in `refTextE`" still precedes them.
* `Uni.RM.goodChk` is stronger than `Uni.RM.Good` (it also gives analyticity and an
  enclosure). Where a theorem needs `Good` only, a weaker check may pass.
* Listing duplicate names needs sorted input under one locale (`LC_ALL=C sort -u`) before
  `comm`.
