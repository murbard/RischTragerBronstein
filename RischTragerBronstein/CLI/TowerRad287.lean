import RischTragerBronstein.Mixed.RadReal287
import RischTragerBronstein.CLI.TowerRad285

/-!
# (a287) Towers with radicals as a proved reading: more radicands, the part of the tool

`CLI/TowerRad285.lean` (a285) for the radical towers that its check `radsOK` refuses
(`Mixed/RadRoot287.lean`, `Mixed/RadTow287.lean`, `Mixed/RadReal287.lean`).

* `a287CertR`: the checkers of `GenAnti.R287.cert_real287` — `certPre287` (the tower and its
  integrand are translations of the tree; a rational point passes the interval check, the
  radicands positive there; at that point every radical has a prime degree and a radicand
  that the recursive check `nrC` shows to have no root of that degree in the formal tower,
  or the degree four and a radicand `a` with neither `a` nor `-a` a square there)
  and `gCheck` in the description `rdClev` of the theorem;
* `a287TagsR`: the tags of an answer for which `a287CertR` gave a point.

Nothing here decides: `towerAnti` calls `a287CertR` after its own `gCheck` has accepted the
candidate and after `a285CertR` has refused, and only the tags depend on it.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open GenAnti GenAnti.T285 GenAnti.R285 GenAnti.R287 CPoly Uni Uni.RM

/-- **The checkers of `cert_real287`**: the point, when all of them pass. -/
def a287CertR (ds : List (ℕ × EntR)) (p : PX) (e : ME) (A : GAnti) : Option ℚ :=
  match certPre287 ds p e A with
  | some t => if gCheck (rdClev (dOfR ds)).O (rdClev (dOfR ds)).atom A e then some t else none
  | none => none

/-- **What a value of `a287CertR` proves** (`GenAnti.R287.cert_real287`): near the rational
point `t` the function of the tree `p` (principal branches; every radical of the tower is
there the principal root of a radicand that is real and positive at `t`) is the function of
the element `e` of the tower; on a punctured neighbourhood of `t` it is the derivative of the
candidate; its germ at `t` has an elementary integral in the field of germs of meromorphic
functions at `t`. -/
theorem a287CertR_spec {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : a287CertR ds p e A = some t) :
    (∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (rdσ (dOfR ds))) z) ∧
      (∀ᶠ z in 𝓝[≠] (t : ℂ), p.fn z = deriv (fv ovN (A.v.toUE (rdσ (dOfR ds)))) z +
        (A.logs.map fun cu ↦ fv ovN (cu.1.toUE (rdσ (dOfR ds))) z *
          (deriv (fv ovN (cu.2.toUE (rdσ (dOfR ds)))) z /
            fv ovN (cu.2.toUE (rdσ (dOfR ds))) z)).sum +
        (A.rs.map fun u ↦ fv ovN (u.1.toUE (rdσ (dOfR ds))) z *
          (deriv (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds)))) z *
            (aeval (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds))) z) (toPoly u.2.1) /
              aeval (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds))) z) (toPoly u.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ovN (cu.1.toUE (rdσ (dOfR ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      (∀ u ∈ A.rs, deriv (fv ovN (u.1.toUE (rdσ (dOfR ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∃ hm : MeromorphicAt p.fn (t : ℂ), HasElementaryIntegral (mk p.fn hm) := by
  unfold a287CertR at h
  split at h
  · next t' ht =>
    split_ifs at h with hg
    simp only [Option.some.injEq] at h
    subst h
    exact cert_real287 ht hg
  · cases h

/-- **The tags of an answer of `towerAnti` in a tower with radicals whose reading is proved by
the recursive check** (`a287CertR` gave the point `t`). -/
def a287TagsR (t : ℚ) : List String :=
  ["[certified antiderivative: GenAnti.R287.cert_real287 (RTB.CLI.a287CertR_spec), for the " ++
      "functions near z0 = " ++ a285Q t ++ ": the integrand of the line above, as the function " ++
      "of its tree with the principal branches of log, atan and of the roots, is on a " ++
      "neighbourhood of z0 the element of the tower that was integrated (towerOKR, rd_spec: a " ++
      "structural check in exact arithmetic), and on a punctured neighbourhood of z0 it is the " ++
      "derivative F' of the antiderivative F above with every generator the function it is " ++
      "named after (the logarithms of F as u'/u, their coefficients constant); z0 is a " ++
      "rational point at which the generators are analytic, every radicand is real and " ++
      "positive (so each radical is, on the real axis near z0, the positive real root; " ++
      "nothing is claimed where a radicand is negative or zero) and no denominator of the " ++
      "integrand, of F or of an argument of a generator vanishes (ptChkR: rational intervals " ++
      "rounded outwards); every radical has a prime degree and a radicand without a root of " ++
      "that degree in the formal tower below it, or the degree four and a radicand a with " ++
      "neither a nor -a a square there, shown by the recursive check nrC (radC, radNZB; " ++
      "GenAnti.N287.inv_mono, inv_rad: a degree, a leading coefficient or a value over a " ++
      "transcendental generator, the norm over a radical, a rational number at the " ++
      "bottom), which makes the radical of full degree over the formal tower " ++
      "(HasFormalN.rad); the generators are not assumed independent as functions, and a " ++
      "constant L = log(c) is that number (the transcendence of L = log(c) is not used)]",
    "[certified decision: GenAnti.R287.cert_real287, for the functions near z0 = " ++ a285Q t ++
      ": the germ at z0 of that function has an elementary integral in the differential field " ++
      "of germs of meromorphic functions at z0 (HasFormal.spec in that field)]"]

/-- The theorem named by the marker of a proved reading. -/
def a287ThmR : String :=
  "GenAnti.R287.cert_real287 (the tower with its radicals and its element are the tree of " ++
    "the integrand as functions near z0)"

end RTB.CLI
