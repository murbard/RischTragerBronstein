# a131: `acos` read exactly; acoth/asech/acsch; parser messages

## The bug (a130 survey, top finding)
`CLI/Parse.lean` read `acos(z)` as `atan(√(1−z²)/z)`. Same derivative as `acos z`, so every
*decision* was right, but the function is `acos z − π` for `z < 0` (and has a pole at `z = 0`), so
every printed antiderivative with `acos` was an antiderivative of the *read* integrand only: wrong
for `z < 0` while labelled "certified antiderivative". Checked with sympy/mpmath at real points
on both sides of 0 where the `acos` arguments are in `[−1, 1]` (`check/acheck.py`): of the 30 E
inputs of `check/acos_in.txt` with a parsed antiderivative, 27 mismatched before the fix
(`check/acos_before_check.txt`; the 3 that agreed, `x acos(x²)`, `acos(√x)`, `log(x) acos(x) + …`,
have the argument of `acos` ≥ 0 wherever they are real), 30/30 agree after it (`check/acos_after_check.txt`; the termwise one,
`x^2*acos(x/3)+acos(x)`, checked by hand: `check/manual1.py`).

## The fix
* `applyFn "acos"`: `acos z = 2·atan(√(1−z²)/(1+z))` (half-angle formula, exact on `(−1, 1]`).
  Same field `ℚ(x, y, t)`, `y² = 1 − z²` (the new arctangent is the old one halved up to a
  constant). Doc comment of the inverse-function readings now lists the real domain of each:
  `atan` everywhere; `acot z = atan(1/z)`, `z ≠ 0` (values in `(−π/2, π/2]`, sympy's
  convention); `asin z = atan(z/√(1−z²))` on `(−1, 1)`; `acos` on `(−1, 1]`; `asinh` everywhere;
  `acosh z = log(z + √(z²−1))` on `[1, ∞)`; `atanh` on `(−1, 1)`; new `acoth z = ½ log((z+1)/(z−1))`
  (`|z| > 1`), `asech z = acosh(1/z)` (`(0, 1]`), `acsch z = asinh(1/z)` (`z ≠ 0`); aliases
  `arcoth/arccoth/argcoth`, `arsech/arcsech/argsech`, `arcsch/arccsch/argcsch`, `coth^-1` etc.
  All checked by sympy on real points (`check/a131_other.jsonl`, `check/a131_nv_def.jsonl`).
* Deciders tuned to the former shape lost 12 N answers of the suite (`acos(x)acos(2x)` family:
  `asnTP3`; `acos(√x)acos(x)/x`: `asnMG`; `log(acos(x/4))/…`: `LG.lgBM`, two of them through a
  real branch of `√(1−x²/16)`; `(acos x+log(x+2))/(acos²x+acos²(x/2))`: `QR.qrB`), and the
  exact-derivative searches (`exDecide`, `rexDecide`, `rexDecideN`) became slow (0.3 s → 3 s) on
  `acos(x²)…` inputs. Rather than retune them, a proved change of reading gives them the former
  shape: `Mixed/UnifiedAcos.lean`.
  - `AC.acF` (untrusted): every `2·atan(√(1−z²)/(1+z))` written `atan(√(1−z²)/z)`.
  - `AC.acB`: the way back (structural; the old-shape arctangent ↦ `2·atan(…/(1+z))`).
  - `AC.acOK e' e`: `acB e' = e`, each node of `e'` sent to a node of `e` or an old-shape
    arctangent whose parts are fixed by `acB` and whose root and new arctangent are nodes of `e`,
    each node of `e` reached (as `n = acB n'` or `2·n = acB n'`).
  - `AC.ac_deriv`: `Y² = 1 − Z²` and `T′ = (Y/(1+Z))′/(1 + (Y/(1+Z))²)` give
    `(2T)′ = (Y/Z)′/(1 + (Y/Z)²)` and `1 + (Y/Z)² ≠ 0` (all degenerate cases `Z = 0`, `Z = −1`
    handled with Lean's `0⁻¹ = 0`).
  - `AC.acRead_core`: with `ρ' n = val ρ (acB n)`, `Realizes x ρ' e'`, `Gen Kc x ρ' e'`,
    `val ρ' e' = val ρ e`. `AC.acRd D` = `D (acF e)` when checked; `AC.acRd_ok : UOK D → UOK (acRd D)`.
  - `acBr_spec`: `acRd` around `brRun D` for the plan of `brFind` on the former reading, under
    `RealBranch` of that plan (its root and term fixed by `acB`, so the hypothesis is about the
    input's own nodes and values).
  - Wrapped: `asnTP3A_spec`, `asnMGA_spec`, `LG.lgBMA_spec`, `QR.qrBA_spec`, `exDecideA_spec`,
    `rexDecideA_spec`, `rexDecideNA_spec`. All `#print axioms`: propext, Classical.choice, Quot.sound.
* `CLI/Parse.lean`: route `acosAText` (MG, LG, QR, TP on the former reading, each gated on
  `acF ue`), early in `refTextE` after `asnMGText`; `exDecide`/`rexDecide`/`rexDecideN` call sites
  use the `A` versions when the input has an `acos` (`acF ue ≠ ue`), i.e. exactly the former
  behaviour. Antiderivative-printing routes see only the exact reading.

## Messages (no theorem)
* unknown identifier not followed by `(` (or of one letter): "unknown name 'a': symbolic constants
  (parameters) are not supported, x is the only variable; substitute a number for 'a' (e.g. 2)";
  `foo(x)`: "unknown function 'foo' (known: …)".
* `abs`, `sign`, `sgn`, `floor`, `ceil`, `max`, `min`, `heaviside`: not supported (piecewise).
* `|`: "absolute values |…| are not supported"; after `ln`/`log`: "absolute values are not
  supported; for ln|u| write log(u): it has the same derivative u'/u on each interval where u ≠ 0".
* "unsupported: trigonometric functions of these arguments: exp(x)" (the non-linear arguments).

## Not done / caveats
* `√(x² q)` read as `x √q` (a130's minor remark) is unchanged.
* `asec`, `acsc` are still unknown names (not asked; `acos(1/z)`, `asin(1/z)` work).
* The `A` wrappers reproduce the former behaviour only where the former shape was used; a new
  route keyed to `atan(y/z)` would need the same wrapper.

## Final check of every `acos` E vector of the suite (48 = 19 old + 29 new), final binary
`check/acosE_final_check.txt` (run on 49, with `acos(x)*asin(x)`, since removed): 39 + 1 printed
antiderivatives agree at real points (both sides of 0
where defined); 2 checked by hand with sympy (`x^2*acos(x/3)+acos(x)`, term by term:
`check/manual1.py`; `(-3x + √(4−x²) acos(x/2)) acos(x/2)²/√(4−x²)`, printed in `u = y/(x+2)`:
`check/manual3.py`); 7 print a decision only (no antiderivative).

## Removed vector
`E | acos(x)*asin(x)`: correct antiderivative in the default mode (0.35 s, checked), `--ref` 0.26 s
(rtDecidePR, a proposal), but `--nocert` finds no answer in 60 s, as with the former reading
(the binary of 861cdc9 also times out): outside `--nocert` by design, so it is not in
`newvectors.txt` (a candidate for `tests/proposal-only.txt`).
