import RischTragerBronstein.Mixed.RadReal285
import RischTragerBronstein.CLI.Tower285

/-!
# (a285, second part) Towers with radicals as a proved reading: the part of the tool

`CLI/Tower285.lean` for the towers of `towerAnti` that contain radicals
(`Mixed/RadHom285.lean`, `Mixed/RadReal285.lean`).

* `a285EntsR`: the description of the tower with, for every generator, the piece of the input
  it stands for (`GenAnti.R285.EntR`; a radical generator stands for a subtree `root n a`);
* `a285CertR`: the checkers of `GenAnti.R285.cert_realR` — `certPreR` (the tower and its
  integrand are translations of the tree; every radical has a prime degree and a radicand that
  is a squarefree polynomial of positive degree in one atom added after the radical before it;
  a rational point passes the interval check, the radicands positive there) and `gCheck` in
  the description `rdClev` of the theorem;
* `a285TagsR`: the tags of an answer for which `a285CertR` gave a point.

Nothing here decides: `towerAnti` calls `a285CertR` after its own `gCheck` has accepted the
candidate, and only the tags depend on it.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open GenAnti GenAnti.T285 GenAnti.R285 CPoly Uni Uni.RM

/-- The description of the tower of `towerOf` for the theorem (as `a285Ents`), the generators
other than `L`, `T`, `u` given with their subtrees. -/
def a285EntsR (c : Option ℚ) (eArg : Option (ℕ × ME)) (iU : Option (ℕ × ME)) (tbase : PX)
    (gens : List (ℕ × EntR)) : Option (List (ℕ × EntR)) :=
  let l1 : List (ℕ × EntR) := match c with
    | some c => [(1, .cL c)]
    | none => []
  let l2 : List (ℕ × EntR) := match eArg with
    | some ka => [(ka.1, .eT ka.2)]
    | none => []
  let l3 : Option (List (ℕ × EntR)) := match iU with
    | some kq => (polyOf tbase).map fun (pb : CPoly ℚ) ↦ [(kq.1, EntR.uT tbase pb kq.2)]
    | none => some []
  l3.map fun (l3 : List (ℕ × EntR)) ↦ (l1 ++ l2 ++ l3 ++ gens).reverse

/-- **The checkers of `cert_realR`**: the point, when all of them pass. -/
def a285CertR (ds : List (ℕ × EntR)) (p : PX) (e : ME) (A : GAnti) : Option ℚ :=
  match certPreR ds p e A with
  | some t => if gCheck (rdClev (dOfR ds)).O (rdClev (dOfR ds)).atom A e then some t else none
  | none => none

/-- **What a value of `a285CertR` proves** (`GenAnti.R285.cert_realR`): near the rational point
`t` the function of the tree `p` (principal branches; every radical of the tower is there the
principal root of a radicand that is real and positive at `t`) is the function of the element
`e` of the tower; on a punctured neighbourhood of `t` it is the derivative of the candidate;
its germ at `t` has an elementary integral in the field of germs of meromorphic functions at
`t`. -/
theorem a285CertR_spec {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : a285CertR ds p e A = some t) :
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
  unfold a285CertR at h
  split at h
  · next t' ht =>
    split_ifs at h with hg
    simp only [Option.some.injEq] at h
    subst h
    exact cert_realR ht hg
  · cases h

/-- **The tags of an answer of `towerAnti` in a tower with radicals whose reading is proved**
(`a285CertR` gave the point `t`). -/
def a285TagsR (t : ℚ) : List String :=
  ["[certified antiderivative: GenAnti.R285.cert_realR (RTB.CLI.a285CertR_spec), for the " ++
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
      "rounded outwards); every radical has a prime degree and a radicand that is a " ++
      "squarefree polynomial of positive degree in one generator (radsOK), which makes the " ++
      "radical of full degree over the formal tower (HasFormalR.rad); the generators are not " ++
      "assumed independent as functions, and a constant L = log(c) is that number (the " ++
      "transcendence of L = log(c) is not used)]",
    "[certified decision: GenAnti.R285.cert_realR, for the functions near z0 = " ++ a285Q t ++
      ": the germ at z0 of that function has an elementary integral in the differential field " ++
      "of germs of meromorphic functions at z0 (HasFormalR.elementary in that field)]"]

/-- The theorem named by the marker of a proved reading. -/
def a285ThmR : String :=
  "GenAnti.R285.cert_realR (the tower with its radicals and its element are the tree of the " ++
    "integrand as functions near z0)"

end RTB.CLI
