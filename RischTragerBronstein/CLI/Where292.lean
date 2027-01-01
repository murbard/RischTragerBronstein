import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.WhereExp292

/-!
# (a292) The expansion of a `where` input checked against its proved mirror

`a292ChkC s cs nu de`, `a292ChkM s ps nu de`: the input `s` (`<integrand> where <lhs> = <rhs>`) is
parsed again, its three trees are mapped structurally to `Curves.MT.Front.EE` (`PE.a292E`: `y` the
curve variable), and the coefficient lists that a call site hands to a verified curve front end
are compared with the proved expansion (`Curves.MT.Front.W292.chkC`, `chkM`; `chkC_spec`,
`chkM_spec`). When the check passes the tag of the site states its theorem for the input as
parsed (`a292Ph`); when it does not, the tag keeps its old wording.
-/

namespace RTB.CLI

open Curves.MT.Front

/-- A parsed tree with the curve variable `y` as an expression over the curve (structural). -/
def PE.a292E : PE → Option EE
  | .x => some .x
  | .num q => some (.cst q)
  | .add a b => do pure (.add (← a.a292E) (← b.a292E))
  | .mul a b => do pure (.mul (← a.a292E) (← b.a292E))
  | .neg a => do pure (.neg (← a.a292E))
  | .inv a => do pure (.inv (← a.a292E))
  | .exp a => do pure (.exp (← a.a292E))
  | .log a => do pure (.log (← a.a292E))
  | .root 0 .x => some .y
  | _ => none

/-- The two sides of the typed equation and the typed integrand. -/
def a292Parts (s : String) : Option (EE × EE × EE) :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let l ← pl.a292E
        let r ← pr.a292E
        let i ← pe.a292E
        pure (l, r, i)
      | _, _, _ => none
    | _ => none
  | _ => none

/-- The lists `cs`, `nu`, `de` are the proved expansion of the typed input (curve as typed). -/
def a292ChkC (s : String) (cs nu de : List EE) : Bool :=
  match a292Parts s with
  | some (l, r, i) =>
    W292.chkC l r i cs nu de && W292.nodesIn (nkE cs (nu ++ de)).nodesOf [l, r, i]
  | none => false

/-- The lists `ps`, `nu`, `de` are the proved expansion of the typed input (monic curve). -/
def a292ChkM (s : String) (ps nu de : List EE) : Bool :=
  match a292Parts s with
  | some (l, r, i) =>
    W292.chkM l r i ps nu de && W292.nodesIn (nkE ps (nu ++ de)).nodesOf [l, r, i]
  | none => false

/-- What `a292ChkC` states (`Curves.MT.Front.W292.chkC_spec`). -/
theorem a292ChkC_spec (s : String) (cs nu de : List EE) (h : a292ChkC s cs nu de = true) :
    ∃ l r i, a292Parts s = some (l, r, i) ∧ W292.chkC l r i cs nu de = true := by
  unfold a292ChkC at h
  split at h
  · rename_i l r i hp
    rw [Bool.and_eq_true] at h
    exact ⟨l, r, i, hp, h.1⟩
  · cases h

/-- What `a292ChkM` states (`Curves.MT.Front.W292.chkM_spec`). -/
theorem a292ChkM_spec (s : String) (ps nu de : List EE) (h : a292ChkM s ps nu de = true) :
    ∃ l r i, a292Parts s = some (l, r, i) ∧ W292.chkM l r i ps nu de = true := by
  unfold a292ChkM at h
  split at h
  · rename_i l r i hp
    rw [Bool.and_eq_true] at h
    exact ⟨l, r, i, hp, h.1⟩
  · cases h

/-- The words of a tag about the coefficient lists of a `where` input: proved (`ok`, with the
theorem `thm` of the front end on the typed input) or not. -/
def a292Ph (ok : Bool) (thm : String) : String :=
  if ok then
    "which are those of the input as parsed, the expansion in powers of y proved and checked " ++
    "here (Curves.MT.Front.W292.chkC_spec, chkM_spec, RTB.CLI.a292ChkC_spec, a292ChkM_spec; " ++
    "the statement for the typed input is Curves.MT.Front.W292." ++ thm ++ ": for every root " ++
    "y of the typed equation at which no denominator of the typed integrand that contains y " ++
    "is zero, x the variable and every exponential and logarithm of the input a generator " ++
    "of the tower) "
  else
    "as the tool expands them from the typed input (the expansion in powers of y is not " ++
    "proved) "

end RTB.CLI
