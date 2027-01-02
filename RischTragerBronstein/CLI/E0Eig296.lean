import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.CLI.Rad253

/-!
# (a296) The tag of `Uni.uDecideE0Eig` (a253) for the function typed

`a253ExpRadText` (`CLI/Rad253.lean`) runs `Uni.uDecideE0Eig` on `a253UE p`: the parsed expression
or its reading with `exp(k x)` as the `k`-th power of `exp(x)`. That file is below `PE.toUET`
in the import order, so its tag could not call the checker of a290. `a296E0Eig` adds the end
`a290ReadS p.toUET ue "Uni.uDecideE0Eig_ok"` to the decision tag: `RTB.CLI.a290Point_spec` or
`RTB.CLI.a296Point_spec` with `Uni.uDecideE0Eig_ok : UOK uDecideE0Eig`, for the expression
`a253UE p` the decision was taken on.
-/

namespace RTB.CLI

/-- See the header: the lines of `a253ExpRadText s`, the decision tag completed when a point is
found. -/
def a296E0Eig (s : String) (ls : List String) : List String :=
  match parse s with
  | .error _ => ls
  | .ok p =>
    match a253UE p with
    | none => ls
    | some ue =>
      let r := a290ReadS p.toUET ue "Uni.uDecideE0Eig_ok"
      if r.isEmpty then ls else
      ls.map fun (l : String) ↦
        if l.startsWith "[certified decision: the value of Uni.uDecideE0Eig on the parsed " &&
            l.endsWith "]" then (l.dropRight 1) ++ r ++ "]"
        else l

/-- The theorem the tag names has the shape `a290Point_spec` and `a296Point_spec` ask for. -/
theorem a296_E0Eig_ok : Uni.UOK Uni.uDecideE0Eig := Uni.uDecideE0Eig_ok

end RTB.CLI
