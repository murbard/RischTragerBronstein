import RischTragerBronstein.CLI.Parse

/-!
# (a139) Long sums term by term first

A sum of many terms (`n320`: 17 elementary terms of different kinds) is answered by `rtb
--total` term by term in under a second, while the default mode spent its whole time limit on
the sum as one integrand before reaching its term-wise split (`termwise`, after
`integrateCore` of the whole). For a sum of at least `longSumMin` top-level terms, `rtb` (default
mode and `--total`) now tries the terms first, each alone, and stops at the first term without
an answer. When every term is elementary by a certified answer, so is the sum
(`HasElementaryIntegral.add`, the theorem of the existing splits `termwise` and of the sum block
of `totalPE`). When exactly one term is not elementary — certified by the reference function in
the field of its own nodes, as the parts of `termwiseRef` (a127) — and every other term is
elementary, the sum is not elementary (`termwise_not`: the field of the sum is a tower of steps
over the field of that term, `hei_iff_steps`). Otherwise (a term without answer, or two terms
not elementary, which could cancel) the chain runs as before, on the whole.
-/

namespace RTB.CLI

/-- (a139) The least number of top-level terms for the term-wise split to run first. -/
def longSumMin : ℕ := 6

/-- (a139) The parsed input as `integrateText` and `totalText` read it (radicals of one radicand
merged, constant bases merged), with the notes of these readings. -/
def readInput (s : String) : Option (PE × List String × List String) := do
  let p000 ← (parse s).toOption
  let mr := p000.mergedRoots
  let p00 := mr.1
  let mb := if (llDecide p00).isSome then none else p00.mergeBases
  let p0 := (mb.map (·.1)).getD p00
  pure (p0, mr.2, mr.2 ++ (mb.map fun (pn : PE × String) ↦ [pn.2]).getD [])

/-- (a139) A certified antiderivative among the answer lines. -/
def hasCertAnti (r : List String) : Bool :=
  !r.contains "not elementary" && r.any fun (l : String) ↦
    l.startsWith "[certified antiderivative" ||
      l.startsWith "[certified: decision and antiderivative"

/-- (a139) A certified "elementary" of `totalPE` among the answer lines. -/
def totalElem (r : List String) : Bool :=
  !r.any (fun (l : String) ↦ l.startsWith "outside the class") &&
  !r.contains "not elementary" &&
  r.any (fun (l : String) ↦ l.startsWith "[certified") &&
  r.any (fun (l : String) ↦ l.startsWith "elementary")

/-- (a139) The display of a sum every term of which is elementary by a certified answer: the
terms with their answers (`termwise`'s display when each has a certified antiderivative,
otherwise that of the sum block of `totalPE`). -/
def sumShow (p0 : PE) (rs : List (PE × List String)) : List String :=
  let body := rs.flatMap fun (tr : PE × List String) ↦
    ("term " ++ tr.1.str ++ ":") :: (tr.2.filter fun (l : String) ↦
      !l.startsWith "integrand" && !l.startsWith "[")
  if rs.all fun (tr : PE × List String) ↦ hasCertAnti tr.2 then
    ["integrand = " ++ p0.str,
      "elementary; antiderivative = the sum of the antiderivatives of the terms:"] ++ body ++
    ["[certified antiderivative: term by term, " ++ ", ".intercalate
      ((rs.flatMap fun (tr : PE × List String) ↦ (tr.2.filter fun (l : String) ↦
        l.startsWith "[certified antiderivative" ||
          l.startsWith "[certified: decision and antiderivative").map fun (l : String) ↦
        (((l.dropRight 1).replace "[certified antiderivative: " "").replace
          "[certified: decision and antiderivative, " "")).dedup) ++ "]",
      "[certified decision: a sum of elementary terms (HasElementaryIntegral.add)]"]
  else
    ["integrand = " ++ p0.str, "elementary: every term is"] ++ body ++
    ["[certified decision: a sum of elementary terms (HasElementaryIntegral.add), " ++
      "each by " ++ ", ".intercalate ((rs.flatMap fun (tr : PE × List String) ↦
        (tr.2.filter fun (l : String) ↦ l.startsWith "[certified").map
          fun (l : String) ↦ ((l.dropRight 1).splitOn ": ").getLastD "").dedup) ++ "]"]

/-- (a139) The reference decision of a term alone, when it is a certified "not elementary": the
answer lines without the integrand. -/
def refNot (t : PE) (search : Bool := true) (cert : Bool := true) : Option (List String) :=
  let r := refTextE (.ok t) search cert
  if r.any (fun (l : String) ↦ l.startsWith "not elementary") &&
      r.any (fun (l : String) ↦ l.startsWith "[certified")
  then some (r.filter fun (l : String) ↦ !l.startsWith "integrand") else none

/-- (a139) **The terms in turn**: each elementary by `elem` (its certified answer lines), except
at most one, certified "not elementary" by the reference function in the field of its own nodes
(`refNot`). `none` at the first term that is neither, or at a second term that is not
elementary. The result: the elementary terms with their answers, and the other term if any. -/
def termsPass (elem : PE → Option (List String)) (ts : List PE) (search : Bool := true)
    (cert : Bool := true) :
    Option (List (PE × List String) × Option (PE × List String)) :=
  ts.foldlM (fun (acc : List (PE × List String) × Option (PE × List String)) (t : PE) ↦
    match elem t with
    | some r => some (acc.1 ++ [(t, r)], acc.2)
    | none =>
      if acc.2.isSome then none
      else (refNot t search cert).map fun r ↦ (acc.1, some (t, r))) ([], none)

/-- (a139) The display of a sum with exactly one term not elementary (`termwise_not`). -/
def sumNotShow (p0 : PE) (rs : List (PE × List String)) (tn : PE × List String) :
    List String :=
  [s!"integrand = {p0.str}, a sum of {rs.length + 1} terms, each decided alone",
    s!"term {tn.1.str}: not elementary"] ++
  ((tn.2.filter fun (l : String) ↦ l != "not elementary").map fun (l : String) ↦ "  " ++ l) ++
  [s!"the {rs.length} other terms: elementary (" ++
      ", ".intercalate (rs.map fun (tr : PE × List String) ↦ tr.1.str) ++ ")",
    "not elementary",
    "[certified decision: the term " ++ tn.1.str ++ " decided not elementary by the reference " ++
      "function in the field generated by x and its own nodes (its certificate above); every " ++
      "other term elementary by a certified antiderivative or decision (" ++ ", ".intercalate
      ((rs.flatMap fun (tr : PE × List String) ↦ (tr.2.filter fun (l : String) ↦
        l.startsWith "[certified").map fun (l : String) ↦
          ((l.dropRight 1).splitOn ": ").getLastD "").dedup) ++ "); the field of the sum " ++
      "is generated over the field of that term by the nodes of the other terms, each an " ++
      "exponential, a logarithm, a root, an arctangent or a sine and cosine pair of an " ++
      "element of the field before it, so that term has an elementary integral over its " ++
      "field iff over the field of the sum (hei_iff_steps: over E(i) the steps are " ++
      "exponentials, logarithms and algebraic elements); exactly one term not elementary, " ++
      "the others elementary: the sum is not (termwise_not, HasElementaryIntegral.sub)]"]

/-- (a139) **Default mode**: every term of a long sum elementary, by a certified antiderivative
of `integrateCore`, else by a certified decision of `totalPE` (the strict mode's decision of a
term, which also gives its antiderivative when it has one); or exactly one term certified not
elementary by the reference function (`termwise_not`). -/
def longSumText (s : String) : Option (List String) := do
  let (p0, mr, notes) ← readInput s
  let ts := p0.terms
  if ts.length < longSumMin then none
  let (rs, tn) ← termsPass (fun (t : PE) ↦
      let r := integrateCore t
      if hasCertAnti r then some r else
        let r := totalPE t
        if totalElem r then some r else none) ts
  pure <| List.append notes <| afterMerge mr <| match tn with
    | none => sumShow p0 rs
    | some tn => sumNotShow p0 rs tn

/-- (a139) **`--total`**: every term of a long sum certified elementary by `totalPE`, or all
but one, that one certified not elementary by the reference function (`termwise_not`). -/
def longSumTotal (s : String) : Option (List String) := do
  let (p0, mr, notes) ← readInput s
  let ts := p0.terms
  if ts.length < longSumMin then none
  let (rs, tn) ← termsPass (fun (t : PE) ↦
      let r := totalPE t
      if totalElem r then some r else none) ts
  pure <| List.append notes <| afterMerge mr <| match tn with
    | none => sumShow p0 rs
    | some tn => sumNotShow p0 rs tn

/-- (a139) **`--ref`, `--nocert`**: every term of a long sum decided elementary by the reference
function in the field of its own nodes (`termwise_el`), or all but one, that one not elementary
(`termwise_not`) — the argument of `termwiseRef` (a127) with the terms as the parts. -/
def longSumRef (s : String) (search : Bool := true) (cert : Bool := true) :
    Option (List String) := do
  let p0 ← (parse s).toOption
  let ts := p0.terms
  if ts.length < longSumMin then none
  let (rs, tn) ← termsPass (fun (t : PE) ↦
      let r := refTextE (.ok t) search cert
      if !r.any (fun (l : String) ↦ l.startsWith "not elementary") &&
          r.any (fun (l : String) ↦ l.startsWith "elementary") &&
          r.any (fun (l : String) ↦ l.startsWith "[certified") then
        some (r.filter fun (l : String) ↦ !l.startsWith "integrand")
      else none) ts search cert
  match tn with
  | some tn => pure (sumNotShow p0 rs tn)
  | none =>
    pure ([s!"integrand = {p0.str}, a sum of {rs.length} terms, each decided alone"] ++
      (rs.flatMap fun (tr : PE × List String) ↦
        s!"term {tr.1.str}: elementary" :: ((tr.2.filter fun (l : String) ↦
          l != "elementary").map fun (l : String) ↦ "  " ++ l)) ++
      ["elementary",
        "[certified decision: each term decided elementary by the reference function in the " ++
          "field generated by x and its own nodes (the certificates above), hence over the " ++
          "field of the sum (termwise_el: HasElementaryIntegral.over_ext, " ++
          "HasElementaryIntegral.add)]"])

end RTB.CLI
