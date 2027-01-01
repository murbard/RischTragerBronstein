import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.Complete0K
import RischTragerBronstein.Mixed.CompleteRootG
import RischTragerBronstein.Mixed.CompleteX

/-!
# (a236) The tool says when the input lies in the class decided totally

On an answer that carries a verdict (`elementary`, `not elementary`) the tool appends one line
when the input **as parsed** (`RTB.CLI.parse`, no rewriting of the tool; the readings of
`ClassEval.lean`) lies in `Uni.ProblemX.cls` (`Mixed/CompleteX.lean`): the total decision
`ProblemX.decideClass` answers on it (`ProblemX.run_total`) and is the decision
(`ProblemX.decideClass_spec`).

* **Only when true**: the line is printed when `a236Find s` returns a problem, and
  `a236Find_cls` proves that this problem is in `ProblemX.cls` and that `ProblemX.run` answers
  on it. The test is the proved class evaluator itself, in a cheaper order for a unified
  expression (`a236QuickU`: `uClass`, then the normal form of dependent nodes followed by
  `clsU0`, then `clsUX`; equivalent to `clsUX`).
* **No verdict changes**: the test reads the input string alone and is consulted after the
  answer is complete.
* **Cost.** The class functions are not cheap on every input (`uClass` runs for minutes on
  `root(x^8+1, 8)`; tens of milliseconds on many square roots). So the test runs **beside** the
  answer, in its own thread started with it (`a236Start`), and is consulted when the answer is
  ready (`a236Finish`): if it has not finished then, it is given 5 ms more and then abandoned
  (the tool leaves without waiting for it, as for the other abandoned computations). The answer
  is delayed by at most 5 ms. A syntactic gate (`a236GateS`, `a236GateU`: no `where`, at most 300
  characters, at most 6 distinct nodes, no root of order above 4, at most 4 trigonometric
  arguments; a286: no exponent ratio over 10000, no multiple over 24 of the base of a trigonometric reading) keeps the abandoned work small.
* Consequently **no line does not mean outside the class**: the input may be outside the gate,
  or its class test slower than its answer.
-/

open Uni Uni.CX Curves.MT.Front

namespace RTB.CLI

/-- The base of the sines and cosines of the input (as `ClassEval.lean`). -/
def a236TrigBase (p : PE) : Option (PE × (PE → Option ℚ)) :=
  match p.trigArgs.mapM PE.polyArgC? with
  | some ts =>
    (polyBase ts).map fun (bT : CPoly ℚ) ↦
      (PE.ofPoly bT, fun (e : PE) ↦ (PE.polyArgC? e).bind (polyRatio bT))
  | none =>
    p.trigArgs.head?.bind fun (b0 : PE) ↦
      if p.trigArgs.all fun (a : PE) ↦ decide (a = b0) then
        some (b0, fun (e : PE) ↦ if e = b0 then some 1 else none)
      else none

/-- The largest order of a root among the nodes. -/
def a236MaxRoot (e : UE) : ℕ :=
  e.nodes.foldl (fun m n ↦ match n with | .root k _ => max m k | _ => m) 0

/-- **The gate on the formula**: no curve, at most 300 characters. -/
def a236GateS (s : String) : Bool :=
  (s.splitOn " where ").length == 1 && decide (s.length ≤ 300)

/-- **The gate on a unified expression**: at most 6 distinct nodes, no root of order above 4. -/
def a236GateU (e : UE) : Bool :=
  decide (e.nodes.eraseDups.length ≤ 6) && decide (a236MaxRoot e ≤ 4) &&
    -- (a282, built and tested by a286) no exponential written as a power over 10000 of another
    -- by `normDep` (`DepPlan.sub → depPowZU → depPowU` is a chain of `k` multiplications: with
    -- `k` of the order of 10^8 the thread overflows its stack and the tool aborts)
    (depPlan e).ex.all fun (r : CPoly ℚ × ℤ × CPoly ℚ) ↦ decide (r.2.1.natAbs ≤ 10000)

/-- **The class of a unified expression, cheapest checks first**: `uClass`; the normal form of
dependent nodes followed by `clsU0`; then `clsUX` itself. -/
def a236QuickU (e : UE) : Bool :=
  uClass e || (depOK e && clsU0 (normDep e)) || clsUX e

lemma a236QuickU_cls {e : UE} (h : a236QuickU e = true) : clsUX e = true := by
  unfold a236QuickU at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · unfold clsUX
    rw [clsU2_of_uClass h]
    rfl
  · unfold clsUX
    rw [h.1, clsU2_of_clsU0 _ h.2]
    simp
  · exact h

/-- A unified expression inside the gate and in the class, as a problem. -/
def a236Uni (e : UE) : Option ProblemX :=
  if a236GateU e && a236QuickU e then some (ProblemX.uni e) else none

lemma a236Uni_cls {e : UE} {q : ProblemX} (h : a236Uni e = some q) : q.cls = true := by
  unfold a236Uni at h
  split_ifs at h with h0
  cases h
  simp only [Bool.and_eq_true] at h0
  exact a236QuickU_cls h0.2

/-- The readings of an input with sines and cosines (as `ClassEval.lean`): `sin x`, `cos x`; the
multiples of one argument; several arguments. -/
def a236Trigs (p : PE) : List ProblemX :=
  -- (a286) each reading only when no sine or cosine is a multiple over `PE.trigMax286` of the
  -- base of that reading: the tests of the class are recursive on the multiple (`Uni.TE.sig`
  -- on the tree `csT k` of the first reading: `sin(50*x)` took gigabytes in this thread,
  -- `sin(10^8*x)` overflowed its stack). The multiple is counted in the base of the reading:
  -- `cos(1000*x)` alone is the multiple 1000 of `x` for the first and the third reading, and
  -- the multiple 1 of `1000*x` for the second
  let c1 : Option ProblemX :=
    if p.trigArgs.all fun (a : PE) ↦
        match a.xMult? with
        | some k => decide (k.natAbs ≤ PE.trigMax286)
        | none => true
    then p.toTE.map ProblemX.trig else none
  let c2 : Option ProblemX := (a236TrigBase p).bind fun bk ↦
    if p.trigArgs.all fun (a : PE) ↦
        match bk.2 a with
        | some k => decide (k.num.natAbs ≤ PE.trigMax286)
        | none => true
    then
      match bk.1.toUE, PE.toUTrig bk.2 p with
      | some bU, some ut => some (.trigB bU ut)
      | _, _ => none
    else none
  let bkN := trigBasesOf p.trigArgs
  let c3 : Option ProblemX :=
    if p.trigArgs.all fun (a : PE) ↦
        match bkN.2 a with
        | some jk => decide (jk.2.num.natAbs ≤ PE.trigMax286)
        | none => true
    then
      match bkN.1.mapM PE.toUE, p.toUTN bkN.2 with
      | some bs, some e => some (.trigN bs e)
      | _, _ => none
    else none
  [c1, c2, c3].filterMap id

/-- The first reading in the class (at most 4 trigonometric arguments). -/
def a236Trig (p : PE) : Option ProblemX :=
  if p.trigArgs.length ≤ 4 then (a236Trigs p).find? fun q ↦ q.cls else none

lemma a236Trig_cls {p : PE} {q : ProblemX} (h : a236Trig p = some q) : q.cls = true := by
  unfold a236Trig at h
  split_ifs at h with h0
  exact List.find?_some h

/-- The problem of a parsed input, when it is inside the gate and in the class. -/
def a236OfPE (p : PE) : Option ProblemX :=
  if p.trigArgs.isEmpty then p.toUE.bind a236Uni else a236Trig p

lemma a236OfPE_cls {p : PE} {q : ProblemX} (h : a236OfPE p = some q) : q.cls = true := by
  unfold a236OfPE at h
  split_ifs at h with h0
  · obtain ⟨e, -, he⟩ := Option.bind_eq_some_iff.mp h
    exact a236Uni_cls he
  · exact a236Trig_cls h

/-- **The test**: the problem read from the input string, when it is inside the gate and in the
class. -/
def a236Find (s : String) : Option ProblemX :=
  if a236GateS s then
    match parse s with
    | .ok p => a236OfPE p
    | .error _ => none
  else none

/-- **The test implies the class, and the total decision answers**: the problem `q` read from
the input is in `ProblemX.cls`, and `ProblemX.run q` answers (`ProblemX.decideClass_spec` then
says that its answer is the decision in every model of `q`). -/
theorem a236Find_cls {s : String} {q : ProblemX} (h : a236Find s = some q) :
    q.cls = true ∧ q.run.isSome = true := by
  have hc : q.cls = true := by
    unfold a236Find at h
    split_ifs at h with h0
    split at h
    · exact a236OfPE_cls h
    · cases h
  exact ⟨hc, ProblemX.run_total q hc⟩

/-- Does the answer carry a verdict? -/
def a236Verdict (lines : List String) : Bool :=
  lines.any fun l ↦ l.startsWith "elementary" || l.startsWith "not elementary"

/-- The line of the total class. -/
def a236Msg : String :=
  -- (a273, c01 M8) the line says what was tested: membership in the class. `ProblemX.run` is
  -- not evaluated, so the line does not say that the verdict above is its answer
  "[total class: the input as parsed is in Uni.ProblemX.cls (a236Find_cls; " ++
    "ProblemX.run_total: the total decision ProblemX.run answers on it without certificate " ++
    "search, ProblemX.decideClass_spec: the answer of ProblemX.run is the decision; " ++
    "ProblemX.run was not evaluated here, the verdict above is that of the route named in " ++
    "its own tag)]"

/-- **The test started beside the answer**, in its own thread; nothing outside the gate on the
formula. -/
def a236Start (s : String) : IO (Option (Task Bool)) := do
  if a236GateS s then
    pure (some (Task.spawn (prio := .dedicated) fun _ ↦ (a236Find s).isSome))
  else pure none

/-- **The line appended to the answer**, when the answer carries a verdict and the test has
finished with `true` (it is given at most 5 ms more); and whether the test is left running. -/
def a236Finish (t : Option (Task Bool)) (lines : List String) : IO (List String × Bool) := do
  match t with
  | none => pure (lines, false)
  | some task =>
    if a236Verdict lines then
      let t0 ← IO.monoMsNow
      let mut waiting := true
      while waiting do
        if ← IO.hasFinished task then waiting := false
        else if (← IO.monoMsNow) - t0 ≥ 5 then waiting := false
        else IO.sleep 1
    if ← IO.hasFinished task then
      pure (if a236Verdict lines && task.get then lines ++ [a236Msg] else lines, false)
    else pure (lines, true)

end RTB.CLI
