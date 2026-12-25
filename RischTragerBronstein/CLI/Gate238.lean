import RischTragerBronstein.CLI.Parse

/-!
# (a238) A gate for the budget of `rtb --ref` / `--nocert`: one radical with many covers

`Uni.covCandsL n a` (the changes of variable `x = (α + β vᵏ)/(γ + δ vᵏ)` of `Uni.uDecideCovF`,
`Uni.uDecideCovS`, between the rational zeros and poles of the radicand, `2 ≤ k ≤ n`) computes
for every candidate the radicand in `v` and its factors by multiplicity (`KS.rootSplit`), before
any of them is tried. On `root(x⁴(x+1)⁶(x+2)³(x+3), 12)⁴ + root(…, 12)⁶` these are 110
polynomials of degree up to 168 with their powers, made three times (`uDecideSC`,
`uDecideCovS`, a212's route): `rtb --nocert` ended "outside the class" after 427 s, on a route
without clock.

* `a238CovSize`: `(number of maps) · (n − 1) · n · deg`, a measure of that work;
* `a238CovGate`: the measure is at least 6000. Not trusted: it only chooses the inputs that
  `Main.lean` (`a202Bud`) runs under the budget `RTB_MSR`.
-/

namespace RTB.CLI

/-- (a238) The size of the candidates of `Uni.covCandsL` on the one radical `root(a, n)` of the
input: the number of maps `r + r (r − 1)/2` (`r` rational zeros and poles of `a`) times
`(n − 1) n deg`; `0` when the input is not one radical of a rational function over `ℚ`. -/
def a238CovSize (s : String) : ℕ :=
  if (s.splitOn " where ").length != 1 then 0 else
  match parse s with
  | .error _ => 0
  | .ok p =>
    match p.toUE with
    | none => 0
    | some ue =>
      match ue.nodes.eraseDups with
      | [.root n a] =>
        match Uni.UE.ratOf a with
        | none => 0
        | some ND =>
          let F := CPoly.trim (CPoly.mul ND.1 ND.2)
          let r := (CPoly.ratRootsF F).length
          (r + r * (r - 1) / 2) * (n - 1) * n * (F.length - 1)
      | _ => 0

/-- (a238) **One radical whose covers are many and of high degree** (the inputs that
`rtb --ref`/`--nocert` run under the budget `RTB_MSR`). -/
def a238CovGate (s : String) : Bool := decide (6000 ≤ a238CovSize s)

end RTB.CLI
