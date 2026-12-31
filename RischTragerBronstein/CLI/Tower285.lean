import RischTragerBronstein.Mixed.TowerReal285

/-!
# (a285, round 15) The tower of `towerAnti` as a proved reading: the part of the tool

`towerAnti` (`CLI/Parse.lean`) writes the integrand in a tower found by unverified code
(`towerOf`), checked at sample points, and has its candidate checked by `GenAnti.gCheck`. Here:

* `a285Ents`: the description of that tower with, for every generator, the piece of the input
  it stands for (`GenAnti.T285.Ent`);
* `a285Cert`: the checkers of `GenAnti.T285.cert_real` run on it — `certPre` (the tower and its
  integrand are translations of the tree: `towerOK`, `rd`; a rational point passes the interval
  check `ptChk`) and `gCheck` in the description `tdClev` of the theorem. The value is the
  point;
* `a285Tags`: the tags of an answer for which `a285Cert` gave a point.

`a285Cert_spec` is the statement that the tags cite. Nothing here decides: `towerAnti` calls
`a285Cert` after its own `gCheck` has accepted the candidate, and only the tags depend on it.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

namespace RTB.CLI

open GenAnti GenAnti.T285 CPoly Uni Uni.RM

/-- The description of the tower of `towerOf` for the theorem: `c` the base of the constant
logarithm (if any), `eArg` the atom and the argument of `T`, `iU` the atom of `u = tan(tbase/2)`
with the translation of `tbase`, `gens` the other generators with their subtrees. -/
def a285Ents (c : Option ℚ) (eArg : Option (ℕ × ME)) (iU : Option (ℕ × ME)) (tbase : PX)
    (gens : List (ℕ × PX × TG)) : Option (List (ℕ × Ent)) :=
  let l1 : List (ℕ × Ent) := match c with
    | some c => [(1, .cL c)]
    | none => []
  let l2 : List (ℕ × Ent) := match eArg with
    | some ka => [(ka.1, .eT ka.2)]
    | none => []
  let l3 : Option (List (ℕ × Ent)) := match iU with
    | some kq => (polyOf tbase).map fun (pb : CPoly ℚ) ↦ [(kq.1, Ent.uT tbase pb kq.2)]
    | none => some []
  l3.map fun (l3 : List (ℕ × Ent)) ↦
    (l1 ++ l2 ++ l3 ++ gens.map fun (g : ℕ × PX × TG) ↦ (g.1, Ent.gen g.2.1 g.2.2)).reverse

/-- **The checkers of `cert_real`**: the point, when all of them pass. -/
def a285Cert (ds : List (ℕ × Ent)) (p : PX) (e : ME) (A : GAnti) : Option ℚ :=
  match certPre ds p e A with
  | some t => if gCheck (tdClev (dOf ds)).O (tdClev (dOf ds)).atom A e then some t else none
  | none => none

/-- **What a value of `a285Cert` proves** (`GenAnti.T285.cert_real`): near the rational point
`t` the function of the tree `p` (principal branches) is the function of the element `e` of the
tower; on a punctured neighbourhood of `t` it is the derivative of the candidate; its germ at
`t` has an elementary integral in the field of germs of meromorphic functions at `t`. -/
theorem a285Cert_spec {ds : List (ℕ × Ent)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : a285Cert ds p e A = some t) :
    (∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (tdσ (dOf ds))) z) ∧
      (∀ᶠ z in 𝓝[≠] (t : ℂ), p.fn z = deriv (fv ovN (A.v.toUE (tdσ (dOf ds)))) z +
        (A.logs.map fun cu ↦ fv ovN (cu.1.toUE (tdσ (dOf ds))) z *
          (deriv (fv ovN (cu.2.toUE (tdσ (dOf ds)))) z /
            fv ovN (cu.2.toUE (tdσ (dOf ds))) z)).sum +
        (A.rs.map fun u ↦ fv ovN (u.1.toUE (tdσ (dOf ds))) z *
          (deriv (fv ovN (u.2.2.2.toUE (tdσ (dOf ds)))) z *
            (aeval (fv ovN (u.2.2.2.toUE (tdσ (dOf ds))) z) (toPoly u.2.1) /
              aeval (fv ovN (u.2.2.2.toUE (tdσ (dOf ds))) z) (toPoly u.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ovN (cu.1.toUE (tdσ (dOf ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      (∀ u ∈ A.rs, deriv (fv ovN (u.1.toUE (tdσ (dOf ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∃ hm : MeromorphicAt p.fn (t : ℂ), HasElementaryIntegral (mk p.fn hm) := by
  unfold a285Cert at h
  split at h
  · next t' ht =>
    split_ifs at h with hg
    simp only [Option.some.injEq] at h
    subst h
    exact cert_real ht hg
  · cases h

/-- A rational number as text. -/
def a285Q (q : ℚ) : String :=
  if q.den = 1 then toString q.num else toString q.num ++ "/" ++ toString q.den

/-- **The tags of an answer of `towerAnti` whose reading is proved** (`a285Cert` gave the point
`t`); the last line is the marker of a proved reading of a273, added by the caller. -/
def a285Tags (t : ℚ) : List String :=
  ["[certified antiderivative: GenAnti.T285.cert_real (RTB.CLI.a285Cert_spec), for the " ++
      "functions near z0 = " ++ a285Q t ++ ": the integrand of the line above, as the function " ++
      "of its tree with the principal branches of log and atan, is on a neighbourhood of z0 " ++
      "the element of the tower that was integrated (towerOK, rd_spec: a structural check in " ++
      "exact arithmetic, the multiples of the arguments of exp, sin, cos by polynomial " ++
      "identities), and on a punctured neighbourhood of z0 it is the derivative F' of the " ++
      "antiderivative F above with every generator the function it is named after (the " ++
      "logarithms of F as u'/u, their coefficients constant); z0 is a rational point at which " ++
      "the generators are analytic and no denominator of the integrand, of F or of an argument " ++
      "of a generator vanishes (ptChk: rational intervals rounded outwards); the generators " ++
      "are not assumed independent, and a constant L = log(c) is that number (the " ++
      "transcendence of L = log(c) is not used)]",
    "[certified decision: GenAnti.T285.cert_real, for the functions near z0 = " ++ a285Q t ++
      ": the germ at z0 of that function has an elementary integral in the differential field " ++
      "of germs of meromorphic functions at z0 (gCheck_elementary_hom in that field)]"]

/-- The theorem named by the marker of a proved reading. -/
def a285Thm : String :=
  "GenAnti.T285.cert_real (the tower and its element are the tree of the integrand as " ++
    "functions near z0)"

end RTB.CLI
