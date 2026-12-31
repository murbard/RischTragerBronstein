import RischTragerBronstein.Mixed.FrontIntegrate
import RischTragerBronstein.Rational.LogPartRT
import RischTragerBronstein.Computable.LogPartPropose

/-!
# The base part with the logarithms grouped by residues

`ADW.render` prints the logarithmic part of the base level (a rational function `r/s` of `x`,
`s` squarefree) as a sum over all the roots of `s`. `ADW.renderL` prints it from a log-part
certificate (`CPoly.logPartPropose`, accepted by `CPoly.logPartCheck`):

  `∑_{(Q, S)} ∑_{Q(a) = 0} a · log S(a, x)`,

a rational residue `c` as `c*log(S(c, x))`, the others as a sum over the roots of `Q` only. The
upper levels are printed as by `ADW.render`. Without a certificate the old text is kept.

`MTower.baseRat_logPart`: in every realization of the tower in which the `Q` split, the base
integrand is the derivative of the printed expression (`baseRat_spec` and
`CPoly.logPartCheck_sound`). `CPoly.logPart_minimal`: the roots of the `Q` lie in every constant
field over which `r/s` has a Liouville form.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT

open CPoly Sup Curves.LT

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **The base part on a line with a log-part certificate**: if `baseRat` returns `I` and `Lg`
is an accepted certificate for `I.r / I.s`, then in every realization of the tower in which the
`Q` of `Lg` split, the level-`0` integrand is

  `(gn/gd + Q)′ + ∑_{(Q, S) ∈ Lg} ∑_{Q(α) = 0} α · (S(α, x))′ / S(α, x)`,

every `α` a constant and every `S(α, x)` non-zero. -/
theorem baseRat_logPart [DecidableEq L] (hl : isLine Fc = true) (c : LC 0)
    (I : RationalIntegral ℚ) (R : GFrac ℚ) (h : baseRat Fc c = some (I, R))
    (Lg : List (LogTerm ℚ)) (hc : logPartCheck I.r I.s Lg = true)
    (hsplit : ∀ U ∈ Lg, ((toPoly U.Q).map (algebraMap ℚ L)).Splits) :
    (∀ U ∈ Lg, ∀ α ∈ ((toPoly U.Q).map (algebraMap ℚ L)).roots.toFinset,
      α′ = 0 ∧ eval T.S.x (LP.ev2 α U.S) ≠ 0) ∧
    T.ev 0 c = (aeval T.S.x (toPoly I.gn) / aeval T.S.x (toPoly I.gd) +
        aeval T.S.x (toPoly I.Q))′ +
      (Lg.map fun U ↦ ∑ α ∈ ((toPoly U.Q).map (algebraMap ℚ L)).roots.toFinset,
        α * logDeriv (eval T.S.x (LP.ev2 α U.S))).sum := by
  obtain ⟨hev, hsq, hdeg, hs0⟩ := T.baseRat_spec hl c I R h
  obtain ⟨h1, h2⟩ := logPartCheck_sound I.r I.s Lg hc hsq hdeg
    (fun a ↦ by rw [eq_ratCast]; exact _root_.Curves.MT.deriv_ratCast_E a) T.S.x T.hx hsplit hs0
  exact ⟨h1, by rw [hev, h2]⟩

end MTower

namespace Front

open EE

variable (Fc : BPoly ℚ)

/-- The logand `S(a, x)`: a polynomial in `x` whose coefficients are polynomials in `a`. -/
def showLogand (S : List (CPoly ℚ)) : String :=
  joinSum ((List.range S.length).filterMap fun i ↦
    let c := CPoly.trim (S.getD i [])
    if c = [] then none
    else some (monoStr (if c.length ≤ 1 then showQ (c.getD 0 0) else "(" ++ showPQ c "a" ++ ")")
      "x" i))

/-- One term of the certificate: `c*log(S(c, x))` for a rational residue `c` (`Q` of degree 1),
otherwise a sum over the roots of `Q`. -/
def showLogTerm (U : LogTerm ℚ) : String :=
  match CPoly.trim U.Q with
  | [p, q] =>
    let c := -p / q
    let S := U.S.map fun a ↦ [(CPoly.divMod a U.Q).2.getD 0 0]
    (if c = 1 then "" else if c = -1 then "-" else showQ c ++ "*") ++ "log(" ++ showLogand S ++ ")"
  | Q => "sum over the roots a of " ++ showPQ Q "a" ++ " of a*log(" ++ showLogand U.S ++ ")"

/-- The tag of a base part printed from a log-part certificate (`allRat`: every residue is
rational, no sum over roots is printed). -/
def logPartTag (allRat : Bool) : String :=
  "[logarithmic part: residues grouped by a checked certificate (logPartCheck); " ++
    "MTower.baseRat_logPart, CPoly.logPartCheck_sound: the base line is an antiderivative of " ++
    "the base integrand" ++
    (if allRat then "; all residues are rational]"
      else " wherever the polynomials in a of its sums split; CPoly.logPart_minimal: their " ++
        "roots lie in every constant field over which the logarithmic part has a Liouville form]")

variable (ks : (m : ℕ) → KindC m)

/-- **The pieces of the antiderivative, top level first**, as `ADW.render`, but the logarithmic
part of the base level is printed from a log-part certificate when the proposer finds one
(`maxDeg`: the bound on `deg s` given to the proposer). -/
def ADW.renderL (N : ℕ) (maxDeg : ℕ := 12) : (m : ℕ) → ADW m → List String
  | 0, w =>
    match baseRat Fc w with
    | some (I, _) =>
      let rat := if CPoly.isZero I.gn then [] else
        ["(" ++ showPQ I.gn "x" ++ ")/(" ++ showPQ I.gd "x" ++ ")"]
      let pol := if CPoly.isZero I.Q then [] else ["(" ++ showPQ I.Q "x" ++ ")"]
      if CPoly.isZero I.r then ["base (rational in x): " ++ joinSum (rat ++ pol)]
      else
        let old := "sum over the roots a of " ++ showPQ I.s "x" ++ " of (" ++ showPQ I.r "a" ++
          ")/(" ++ showPQ (CPoly.deriv I.s) "a" ++ ") * log(x - a)"
        match CPoly.logPartPropose I.r I.s maxDeg with
        | some Lg =>
          let new := joinSum (Lg.map showLogTerm)
          -- one group whose `Q` has the degree of `s`: the residues generate the field of the
          -- roots of `s`, and the shorter of the two texts is printed
          if Lg.length = 1 ∧ (Lg.map fun U ↦ (CPoly.trim U.Q).length) = [(CPoly.trim I.s).length] ∧
              old.length ≤ new.length then
            ["base (rational in x): " ++ joinSum (rat ++ pol ++ [old])]
          else ["base (rational in x): " ++ joinSum (rat ++ pol ++ [new]),
            logPartTag (Lg.all fun U ↦ (CPoly.trim U.Q).length ≤ 2)]
        | none => ["base (rational in x): " ++ joinSum (rat ++ pol ++ [old])]
    | none => ADW.render Fc ks N 0 w
  | m + 1, w =>
    let lw : LevelW m := (w : LevelW m × ADW m).1
    let O := MO Fc ks m
    let t := "t" ++ toString m
    let logArg := match ks m with
      | .prim _ => "log(" ++ t ++ " - a)"
      | .exp _ => "log(1 - a/" ++ t ++ ")"
    let ratPart := if GPoly.isZero O lw.gn then [] else
      ["(" ++ showGP Fc ks m lw.gn ++ ")/(" ++ showGP Fc ks m lw.gd ++ ")"]
    let polyPart := if GPoly.isZero O lw.pc then [] else
      ["(" ++ showGP Fc ks m lw.pc ++ ")" ++
        (if lw.kk = 0 then "" else "/" ++ t ++ "^" ++ toString lw.kk)]
    let logPart := if GPoly.isZero O lw.b then []
      else ["sum over the roots a of " ++ showGP Fc ks m lw.s ++ " (as a polynomial in " ++ t ++
        ") of (" ++ showGP Fc ks m lw.r ++ ")[" ++ t ++ " := a] * " ++ logArg]
    ("level " ++ t ++ ": " ++ joinSum (ratPart ++ polyPart ++ logPart)) ::
      ADW.renderL N maxDeg m (w : LevelW m × ADW m).2

end Front

end Curves.MT
