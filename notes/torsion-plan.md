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
