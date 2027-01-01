import RischTragerBronstein.CLI.TowerRad287

/-!
# (a289) The antiderivatives of the radical routes as theorems about the typed function

The routes of the tool that answer an integrand with one radical by a candidate antiderivative
(`checkCand`: `antiCheck`, `antiCheckR` on a curve `yⁿ = s(x)`; `primRadAnti`: a tower
`ℚ(x)(y)(θ)`; `radTAnti`, `pseudoAnti`: a tower `ℚ(x)(T)(y)`) cite theorems about an element of
a curve or of an abstract tower; that the element is the function typed was the reading of the
tool (`simpRad`, `toEEy`, `meGuard` at sample points).

Here the same candidate is handed, with the tree typed, to the checkers of
`GenAnti.R287.cert_real287` (a287) and, when they refuse, of `GenAnti.R285.cert_realR` (a285):
the tower is `x` and the subtrees of the input that the route reads as generators — the radical
`root n a` as typed, with its radicand translated node for node — and the integrand is the
translation node for node of the tree. No new mathematics: `a289Cert` is the two checkers one
after the other, `a289Cert_spec` is the common statement of the two theorems.

* `a289Cert`: the point, and which of the two checkers gave it;
* `a289Cert_spec`: near the rational point the function of the tree is the element of the tower,
  on a punctured neighbourhood it is the derivative of the candidate, its germ has an
  elementary integral in the field of germs of meromorphic functions;
* `a289Tags`: the two tag lines; `a289For`: the words by which a tag names its expression.

Nothing here decides: the routes call `a289Cert` after their own check has accepted the
candidate, and only tag lines depend on it.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open GenAnti GenAnti.T285 GenAnti.R285 GenAnti.R287 CPoly Uni Uni.RM

/-- **The checkers of `cert_real287`, then those of `cert_realR`**: the point, with `true` when
the first gave it. -/
def a289Cert (ds : List (ℕ × EntR)) (p : PX) (e : ME) (A : GAnti) : Option (Bool × ℚ) :=
  match a287CertR ds p e A with
  | some t => some (true, t)
  | none =>
    match a285CertR ds p e A with
    | some t => some (false, t)
    | none => none

/-- **What a value of `a289Cert` proves** (`GenAnti.R287.cert_real287` or
`GenAnti.R285.cert_realR`, the same five conclusions): near the rational point `t` the function
of the tree `p` (principal branches; every radical of the tower is there the principal root of
a radicand that is real and positive at `t`) is the function of the element `e` of the tower;
on a punctured neighbourhood of `t` it is the derivative of the candidate; the coefficients of
the logarithms and of the sums over roots are constant; its germ at `t` has an elementary
integral in the field of germs of meromorphic functions at `t`. -/
theorem a289Cert_spec {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {b : Bool} {t : ℚ}
    (h : a289Cert ds p e A = some (b, t)) :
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
  unfold a289Cert at h
  split at h
  · next t' ht =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact a287CertR_spec ht
  · split at h
    · next t' ht =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact a285CertR_spec ht
    · cases h

/-- **The words by which a tag of this file names its expression** (`s`: the expression as the
tool prints it). The line that states the reading of the radicals is not added to an answer
that carries a tag with these words for the integrand (`radReadMark255`). -/
def a289For (s : String) : String := "the expression " ++ s ++ ", as the function of its tree"

/-- The name by which the grade recognizes the tags of this file (`a273Lines`). -/
def a289Name : String := "RTB.CLI.a289Cert_spec"

/-- **The tags of an answer for which `a289Cert` gave the point `t`.** `s`: the expression;
`gens`: the generators of the tower as the subtrees they are (`y = root(x + 1, 2)`);
`b`: the checker of a287 (otherwise of a285). -/
def a289Tags (s gens : String) (b : Bool) (t : ℚ) : List String :=
  let thm := if b then "GenAnti.R287.cert_real287" else "GenAnti.R285.cert_realR"
  ["[certified antiderivative: " ++ thm ++ " (" ++ a289Name ++ "), for the functions near " ++
      "z0 = " ++ a285Q t ++ ": " ++ a289For s ++ " with the principal branches of log, atan " ++
      "and of the roots, is on a punctured neighbourhood of z0 the derivative F' of the " ++
      "antiderivative F above, where " ++ gens ++ " (the logarithms of F as u'/u, their " ++
      "coefficients constant; a sum over the roots a of s as the sum of r(a)/s'(a) U'/(U - a), " ++
      "which is U' r(U)/s(U)); the tower is x and these subtrees of the expression, every " ++
      "argument and the expression itself translated node for node (towerOKR, rd_spec: a " ++
      "structural check in exact arithmetic), and the candidate F was checked again by " ++
      "gCheck in that tower; z0 is a rational point at which the generators are analytic, " ++
      "every radicand is real and positive (so each radical is, on the real axis near z0, " ++
      "the positive real root; nothing is claimed where a radicand is negative or zero) and " ++
      "no denominator of the expression, of F or of an argument of a generator vanishes " ++
      "(ptChkR: rational intervals rounded outwards); " ++
      (if b then "every radical has a prime degree and a radicand without a root of that " ++
        "degree in the formal tower below it, or the degree four and a radicand a with " ++
        "neither a nor -a a square there (the recursive check nrC: radC, radNZB), which " ++
        "makes the radical of full degree over the formal tower (HasFormalN.rad)"
       else "every radical has a prime degree and a radicand that is a squarefree " ++
        "polynomial of positive degree in one generator (radsOK), which makes the radical " ++
        "of full degree over the formal tower (HasFormalR.rad)") ++
      "; the generators are not assumed independent as functions]",
    "[certified decision: " ++ thm ++ " (" ++ a289Name ++ "), for the functions near z0 = " ++
      a285Q t ++ ": the germ at z0 of the function of that expression has an elementary " ++
      "integral in the differential field of germs of meromorphic functions at z0]"]

/-- The theorem named by the marker of a proved reading (`exponentials read: …`). -/
def a289Thm (b : Bool) : String :=
  (if b then "GenAnti.R287.cert_real287" else "GenAnti.R285.cert_realR") ++ " (" ++ a289Name ++
    ": the tree as typed, with exp(k x) as it stands, is the element of the tower near z0; " ++
    "rd_spec, expChk)"

/-! ### Which check refused -/

/-- The first radical, from the bottom of the tower, that `radC` refuses whatever the point:
its atom and its degree. -/
def a289RadRefused : List (ℕ × EntR) → Option (ℕ × ℕ)
  | [] => none
  | (k, .rad _ n a) :: ds =>
    match a289RadRefused ds with
    | some r => some r
    | none => if (GenAnti.N287.radC (shOf (dOfR ds)) n a).isNone then some (k, n) else none
  | (_, _) :: ds => a289RadRefused ds

/-- **Why `a287CertR` gave no point**: the first of its checks that fails, in the order in which
`certPre287` and `a287CertR` make them (`nm`: the names of the atoms). A diagnostic: it proves
nothing and is printed beside the statement that the reading is not proved. -/
def a289Why (nm : ℕ → String) (ds : List (ℕ × EntR)) (p : PX) (e : ME) (A : GAnti) : String :=
  if !towerOKR ds then
    "towerOKR refused (a generator of the tower is not the translation node for node of its " ++
      "subtree of the integrand, or the generators are not numbered in order)"
  else if !rd (ctxOfR ds) p e then
    "rd refused (the element of the tower is not the translation node for node of the tree " ++
      "of the integrand)"
  else
    match a289RadRefused ds with
    | some (k, n) =>
      if n ≠ 4 ∧ ¬ n.Prime then
        "radC refused the radical " ++ nm k ++ ": its degree " ++ toString n ++
          " is neither a prime nor four"
      else
        "radC refused the radical " ++ nm k ++ " of degree " ++ toString n ++ ": the " ++
          "recursive check nrC does not show that its radicand has no root of that degree " ++
          "in the formal tower below it" ++ (if n = 4 then " (nor that its opposite has none)"
            else "")
    | none =>
      if !(certPts287.any fun t ↦ (twIvR t ds).isSome) then
        "twIvR refused every rational point tried (at each of them a generator has no " ++
          "rational enclosure: a radicand is not shown to be positive, an argument of a " ++
          "logarithm is not shown to be positive, or a denominator may vanish)"
      else if !(certPts287.any fun t ↦ ptChkR ds e A t) then
        "ptChkR refused every rational point tried (a denominator of the integrand or of " ++
          "the antiderivative may vanish at each point where the generators are accepted)"
      else if !(certPts287.any fun t ↦ ptChkR ds e A t && radNZB t ds) then
        "radNZB refused every rational point tried (an expression that nrC needs to be " ++
          "non-zero is not shown to be non-zero there)"
      else
        "gCheck refused the candidate in the description rdClev of the theorem"

/-- The line that says which check refused. -/
def a289WhyLine (why : String) : String :=
  "[the reading is not proved for the functions (GenAnti.R287.cert_real287 does not apply): " ++
    why ++ "]"

end RTB.CLI
