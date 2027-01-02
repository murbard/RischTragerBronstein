import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.CLI.RadSign
import RischTragerBronstein.CLI.LongSum
import RischTragerBronstein.CLI.NK189
import RischTragerBronstein.CLI.NK193
import RischTragerBronstein.CLI.Eig193
import RischTragerBronstein.CLI.Read196
import RischTragerBronstein.CLI.Read206
import RischTragerBronstein.CLI.Where202
import RischTragerBronstein.CLI.KRed212
import RischTragerBronstein.CLI.KRed221
import RischTragerBronstein.CLI.Anti239
import RischTragerBronstein.CLI.EC197
import RischTragerBronstein.CLI.EC215
import RischTragerBronstein.CLI.Where256
import RischTragerBronstein.CLI.Gate278
import RischTragerBronstein.CLI.EC223
import RischTragerBronstein.CLI.Trig198
import RischTragerBronstein.CLI.Mono216
import RischTragerBronstein.CLI.Multi229
import RischTragerBronstein.CLI.Exact211
import RischTragerBronstein.CLI.Exact222
import RischTragerBronstein.CLI.EC210
import RischTragerBronstein.CLI.Th233
import RischTragerBronstein.CLI.Th241
import RischTragerBronstein.CLI.Read231
import RischTragerBronstein.CLI.Trig231
import RischTragerBronstein.CLI.TrigMulti240
import RischTragerBronstein.CLI.EC218
import RischTragerBronstein.CLI.EC230
import RischTragerBronstein.CLI.E0Eig296
import RischTragerBronstein.CLI.Gate238
import RischTragerBronstein.CLI.Class236
import RischTragerBronstein.CLI.Deg260
import RischTragerBronstein.CLI.Gate272
import RischTragerBronstein.CLI.Verdict259
import RischTragerBronstein.CLI.Anti270
import RischTragerBronstein.CLI.Dep274
import RischTragerBronstein.CLI.Rad253
import RischTragerBronstein.CLI.EC253
import RischTragerBronstein.CLI.Grade273
import RischTragerBronstein.CLI.Grade291
import RischTragerBronstein.CLI.TowerK288
import RischTragerBronstein.CLI.Anti293
import RischTragerBronstein.CLI.Anti297
import RischTragerBronstein.CLI.Post298
import RischTragerBronstein.CLI.Post301
import RischTragerBronstein.CLI.Robust286

/-!
# `rtb`: integrate formulas from the command line

`rtb 'x*exp(x^2)' '1/(x^2+1)'` answers each argument; without arguments it reads one formula per
line from standard input. `--time` prints the time taken by each formula; `--total` uses only
the routes whose theorem speaks of the input tree (`totalPE`); `--witness`
runs the total integrator with its antiderivative witness on one radical, whatever the time.

**Time limit** (default mode): the full answer and the decision routes alone
(`integrateTextQuick`, no antiderivative search) are computed side by side (the second from
0.1 s on). The full answer is taken if it is ready within 8 s; otherwise the decision alone, as
soon as it is ready and within 16 s of the start; then `no answer within the time limit`. A
decision "not elementary" of the decision routes is taken as soon as it is ready (there is no
antiderivative to wait for), a certified "elementary" from 4 s on (the full computation is then
awaited only for an antiderivative). A third computation, a certified antiderivative alone
(`towerText`: `trigAnti`, `atanAnti`, `towerAnti`), runs beside them: when the full answer is not
ready after 1 s, its answer is taken as soon as there is one. `RTB_MSG`, `RTB_MSH`, `RTB_MSE`
(milliseconds) change these three times. `RTB_EARLYE=1` (a179): a certified "elementary" of the
decision routes is taken as soon as that third computation has ended without an antiderivative
(the 4 s wait is then skipped; an antiderivative that only the full answer finds is lost). `--no-limit` removes the limit. The
procedures are total functions; the limit is about patience, not termination.
-/

open RTB.CLI

/-- (a223) The input as typed, before any reading (set by `answer`; read by the route
`a223KumText` in `answerCore0`). -/
initialize a223Typed : IO.Ref String ← IO.mkRef ""

/-- (a282) Set while the sign branches of an input are answered (`answerLines`, the case `split`
of the gate `a278Gate`): read by `answerCore`. -/
initialize a282Branch : IO.Ref Bool ← IO.mkRef false

/-- (a273) Set when an answer printed is a parse error: the exit status of `rtb` is then `2`. -/
initialize a273ParseErr : IO.Ref Bool ← IO.mkRef false

/-- (a286) Set when the answer of an input was abandoned at the global time limit
(`answer`): its computation, which sets `a223Typed` and `a282Branch`, is still running in its
thread, so the inputs that follow in the same session are answered in a child process. -/
initialize a286Stale : IO.Ref Bool ← IO.mkRef false

/-- (a286) The bounds of the size gate `a286Gate` (`CLI/Robust286.lean`), with the environment
variables that override them. -/
def a286Lim : IO Lim286 := do
  let g (n : String) (d : Nat) : IO Nat := do
    pure (((← IO.getEnv n).bind String.toNat?).getD d)
  let d : Lim286 := {}
  return { d with
    ratio := ← g "RTB_RATIO286" d.ratio, lam := ← g "RTB_RATIO286" d.lam,
    trig := ← g "RTB_TRIG286" d.trig, root := ← g "RTB_ROOT286" d.root,
    nest := ← g "RTB_NEST286" d.nest, nodes := ← g "RTB_NODES286" d.nodes,
    len := ← g "RTB_LEN286" d.len }

/-- (a286) The rank of the grade that an answer would be printed with (`a273Grade` after the
gate of a259 and the rendering of the markers, as `answer` does): 4 for A, 3 for B, 2 for C,
1 for D, 0 without a verdict. Used only to choose between two answers of the same input that
are both ready (`raceRead`, `withTwo`, `withThree`). -/
def a286Rank (ls : List String) : Nat :=
  match a273Grade (a273Lines (a259Gate ls)) with
  | some g =>
    match g.grade with
    | .A => 4
    | .B => 3
    | .C => 2
    | .D => 1
  | none => 0

/-- (a286) Is `r` an answer with the verdict of `cur` and a strictly better grade? -/
def a286Beats (cur r : List String) : Bool :=
  a278Verdict (a259Gate r) == a278Verdict (a259Gate cur) && a286Rank r > a286Rank cur

/-- (a286) The grace period of the races (milliseconds, `RTB_MS286`, 150; 0 switches it off):
an answer of grade D that is ready while the other route of the race is still running is held
for at most this long, and the other answer is taken instead when it arrives in that time with
the same verdict and a better grade. -/
def a286Grace : IO Nat := do
  pure (((← IO.getEnv "RTB_MS286").bind String.toNat?).getD 150)

/-- (a286) `cur` is an answer about to be taken while the task `alt` is still running: when
`cur` has grade D, `alt` is awaited for at most `grace` milliseconds; its value when it ends in
that time with the verdict of `cur` and a better grade (`a286Beats`). -/
def a286Wait (grace : Nat) (cur : List String) (alt : Option (Task (List String))) :
    IO (Option (List String)) := do
  match alt with
  | none => return none
  | some t =>
    if grace == 0 || a286Rank cur != 1 then return none
    let t0 ← IO.monoMsNow
    repeat
      if ← IO.hasFinished t then
        return (if a286Beats cur t.get then some t.get else none)
      if (← IO.monoMsNow) - t0 ≥ grace then return none
      IO.sleep 2
    return none

/-- Evaluate `f ()` in a dedicated thread for at most `ms` milliseconds: `none` if it has not
finished (the thread is not interrupted; `rtb` exits after printing). -/
def withLimit (ms : Nat) (f : Unit → List String) : IO (Option (List String)) := do
  let task := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  repeat
    if ← IO.hasFinished task then return some task.get
    if (← IO.monoMsNow) - t0 > ms then return none
    IO.sleep step
    if step < 20 then step := step + 1
  return none

/-- (a196) `f ()` in a dedicated thread for at most `ms` milliseconds: `some` of its value if it
has finished, `none` otherwise (the thread is not interrupted). -/
def withLimitA {α : Type} (ms : Nat) (f : Unit → α) : IO (Option α) := do
  let task := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  repeat
    if ← IO.hasFinished task then return some task.get
    if (← IO.monoMsNow) - t0 > ms then return none
    IO.sleep step
    if step < 20 then step := step + 1
  return none

/-- (a216) `f ()` and `g ()` in two dedicated threads for at most `ms` milliseconds:
`some true` as soon as one of them has finished with `true`, `some false` when both have
finished with `false`, `none` otherwise (the threads are not interrupted); and whether a
thread is left running. -/
def eitherLimitA (ms : Nat) (f g : Unit → Bool) : IO (Option Bool × Bool) := do
  let tf := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let tg := Task.spawn (prio := .dedicated) fun _ ↦ g ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  repeat
    let df ← IO.hasFinished tf
    let dg ← IO.hasFinished tg
    if (df && tf.get) || (dg && tg.get) then return (some true, !(df && dg))
    if df && dg then return (some false, false)
    if (← IO.monoMsNow) - t0 > ms then return (none, true)
    IO.sleep step
    if step < 20 then step := step + 1
  return (none, true)

/-- (a213) `f ()` in its own thread for at most `ms` milliseconds, beside the task `T` (the
criteria of a190 and a213 on a deep tower, `a190KumText`: "not elementary" or nothing), which is
given `msD` milliseconds: the answer of `T` as soon as it has one (`inj`); the value of `f` when
it is a decision (`decided`), or when `T` has ended without an answer or has used its time;
`none` when neither has answered in time. Both are certified decisions of the same question, so
whichever comes first is the answer. `true` if a computation is left running. -/
def withLimitRace {α : Type} (ms msD : Nat) (T : Task (Option (List String)))
    (inj : List String → α) (decided : α → Bool) (f : Unit → α) : IO (Option α × Bool) := do
  let task := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  repeat
    let dT ← IO.hasFinished T
    let dF ← IO.hasFinished task
    if dT then
      if let some r := T.get then return (some (inj r), !dF)
    if dF then
      let r := task.get
      if decided r || dT || (← IO.monoMsNow) - t0 > msD then return (some r, !dT)
    else
      let el := (← IO.monoMsNow) - t0
      if el > ms && (dT || el > msD) then return (none, true)
    IO.sleep step
    if step < 20 then step := step + 1
  return (none, true)

/-- (a220) The value of a task, awaited for at most `ms` milliseconds; `true` if it is left
running. -/
def waitTask (T : Task (Option (List String))) (ms : Nat) :
    IO (Option (List String) × Bool) := do
  let t0 ← IO.monoMsNow
  repeat
    if ← IO.hasFinished T then return (T.get, false)
    if (← IO.monoMsNow) - t0 > ms then return (none, true)
    IO.sleep 5
  return (none, true)

/-- (a220) The first answer of two tasks: a task that ends with the answer of the one of `T1`,
`T2` that first ends with one; without an answer when both have ended without (`both`), or as
soon as `T1` has (`both = false`: `T2` is then not awaited). -/
def firstSome2 (T1 T2 : Task (Option (List String))) (both : Bool) :
    IO (Task (Option (List String))) := do
  let t ← IO.asTask (prio := .dedicated) do
    let mut r : Option (List String) := none
    repeat
      let d1 ← IO.hasFinished T1
      let d2 ← IO.hasFinished T2
      if d2 && T2.get.isSome then
        r := T2.get
        break
      if d1 && T1.get.isSome then
        r := T1.get
        break
      if d1 && (d2 || !both) then break
      IO.sleep 5
    return r
  return t.map fun (r : Except IO.Error (Option (List String))) ↦ r.toOption.join

/-- (a202) `f ()`; on one root over a tower of at least two exponentials and logarithms
(`a202TowerGate`) with `lim`, in its own thread for at most `ms` milliseconds: then the refusal
`no answer within the budget` (the thread is not interrupted). `true` if a computation is left
running. -/
def a202Bud (s : String) (ms : Nat) (lim : Bool) (f : Unit → List String) :
    IO (List String × Bool) := do
  -- (a213) a deep tower (`a213DeepText`): the criteria of `a190KumText` beside `f`
  -- (`withLimitRace`; `RTB_MSD` milliseconds, 6000)
  -- (a220) beside them in a third thread, and on every input under the gate `a220GateText`
  -- (`RTB_MSH` milliseconds, 3000), the Hermite shift of the components (`a220RaceText`,
  -- either answer)
  let deep := lim && a213DeepText s
  if deep || (lim && a220GateText s) then
    let msD0 := ((← IO.getEnv "RTB_MSD").bind String.toNat?).getD 6000
    let msH := ((← IO.getEnv "RTB_MSH").bind String.toNat?).getD 3000
    let msD := if deep then msD0 else msH
    let T220 := Task.spawn (prio := .dedicated) fun _ ↦ a220RaceText s true
    let T ← if deep then
        firstSome2 (Task.spawn (prio := .dedicated) fun _ ↦ a190KumText s) T220 true
      else pure T220
    match ← withLimitRace (if a202TowerGate s then ms else 1000000000) msD T id
        (fun (ls : List String) ↦ ls.any fun (l : String) ↦
          l.trimLeft.startsWith "not elementary" || l.trimLeft.startsWith "elementary") f with
    | (some r, l) => pure (r, l)
    | (none, _) => pure ([s!"no answer within the budget of the reference function for one root " ++
        s!"over a tower of several exponentials and logarithms ({ms / 1000} s, RTB_MSR; " ++
        "--no-limit removes it)"], true)
  else if lim && a202TowerGate s then
    match ← withLimitA ms f with
    | some r => pure (r, false)
    | none => pure ([s!"no answer within the budget of the reference function for one root " ++
        s!"over a tower of several exponentials and logarithms ({ms / 1000} s, RTB_MSR; " ++
        "--no-limit removes it)"], true)
  -- (a238) one radical over `ℚ(x)` whose changes of variable `x = (α + β v^k)/(γ + δ v^k)` are
  -- many and of high degree (`a238CovGate`): the candidates of `Uni.covCandsL` are all computed
  -- before one is tried, without clock (`root(x^4*(x+1)^6*(x+2)^3*(x+3),12)^4 + root(…,12)^6`
  -- ended "outside the class" after 427 s with `--nocert`)
  else if lim && a238CovGate s then
    match ← withLimitA ms f with
    | some r => pure (r, false)
    | none => pure ([s!"no answer within the budget of the reference function for one radical " ++
        s!"with many changes of variable of high degree ({ms / 1000} s, RTB_MSR; " ++
        "--no-limit removes it)"], true)
  else
    let r := f ()
    -- (a220) without the limits: after the reference function, when it has not decided
    if !lim && !(r.any fun (l : String) ↦
        l.trimLeft.startsWith "not elementary" || l.trimLeft.startsWith "elementary") then
      if let some r' := a220RaceText s true then return (r', false)
    pure (r, false)

/-- Is the answer "not elementary"? Such an answer of the decision routes is final: the full
computation has no antiderivative to add to it.
(a259) Only with a tag line (`a259HasTag`: the theorem behind the verdict, or the reading it is
applied after, stated): a bare "not elementary" of the unverified chain is not taken. -/
def isNotElem (ls : List String) : Bool :=
  (ls.any fun (l : String) ↦ l.trimLeft.startsWith "not elementary") && a259HasTag ls

/-- (a259) A tag line of a verdict that holds for a stated reading of the radicals of the input (on a
part of its domain): the line no longer says that the theorem is applied to the input
expression itself. Other lines are unchanged. -/
def a259ReadTag (l : String) : String :=
  if l.startsWith "[" then
    ((l.replace "on the input expression" "on the input expression read as stated below").replace
      "on the parsed expression" "on the parsed expression read as stated below").replace
      "on the input tree" "on the input tree read as stated below"
  else l

/-- (a295) **`a259Prefer`, the tool's own answer shown without its bracketed lines**: when the
certified answer `q` comes first and the answer `fr` of the tool follows it as a display, the
tags of `fr` are dropped (as `a289Hook` does): they speak of the reading of the tool, and a tag
`[certified antiderivative: …]` inside a display is not an antiderivative certified for the
input (a291, `anti-in-display-only`). In the two other cases (`fr` alone, `q` alone) nothing
changes. -/
def a295Prefer (fr q : List String) : List String :=
  if !(q.any a259IsVerdict && q.any fun (l : String) ↦ l.startsWith "[certified") then fr
  else if a259FirstIsN q || a259FirstIsN fr || !fr.any a259IsVerdict then q
  else a259Prefer (fr.filter fun (l : String) ↦ !(a273Body (a273Render l)).startsWith "[") q

/-- (a259) The budgets of `a259Hold` (milliseconds): `RTB_MS259` (3000; 0 switches the wait
off) for a full answer whose tag lines only state a change of variable or an unverified reading
of the tool, `RTB_MS259U` (5000) for a full answer whose verdict has no tag line at all. -/
def a259Budgets : IO (Nat × Nat) := do
  let ms259 := ((← IO.getEnv "RTB_MS259").bind String.toNat?).getD 3000
  let ms259U := ((← IO.getEnv "RTB_MS259U").bind String.toNat?).getD 5000
  return (ms259, ms259U)

/-- (a259) Must the full answer `fr`, ready `since` milliseconds ago, still wait for the decision
routes (the reference decision first: a theorem about the input as parsed)? Yes while its
verdict has no `[certified …]` line and the budget of `a259Budgets` is not spent (and the time
limit `ms2` of the caller not reached at `dt`). -/
def a259Hold (bud : Nat × Nat) (fr : List String) (since dt ms2 : Nat) : Bool :=
  bud.1 != 0 && dt + 100 < ms2 &&
    ((a259Untagged fr && since ≤ bud.2) || (a259Weak fr && since ≤ bud.1))

/-- Is the answer a certified "elementary" (a decision with its theorem, without an
antiderivative perhaps)? Such an answer of the decision routes is taken from `msE` on: after
that the full computation is only awaited for an antiderivative. -/
def isCertElem (ls : List String) : Bool :=
  ls.any (fun (l : String) ↦ l.trimLeft.startsWith "elementary") &&
    ls.any (fun (l : String) ↦ l.trimLeft.startsWith "[certified")

/-- (a189) Is the answer a certified "elementary" of the eigenfunction decisions with its
antiderivative (`a181EigText`, `a189EigSumText`)? Such an answer of the decision routes is
complete: it is taken at once, as "not elementary" is. -/
def isEigAnti (ls : List String) : Bool :=
  ls.any fun (l : String) ↦
    l.trimLeft.startsWith "[certified: decision and antiderivative, the eigenfunction decision" ||
    l.trimLeft.startsWith
      "[certified decision: the eigenfunction decision on the radical of lower order"

/-- The full answer `f` if it is ready within `ms1` milliseconds; otherwise the quick answer `g`
(started at the same time, in its own thread) if it is ready within `ms2` milliseconds of the
start — or the full one, if it finishes first after all. A certified "elementary" of `g` is
taken from `msE` milliseconds on. `(answer, was it the quick one)`, and whether a computation is
left running in its thread. -/
def withTwo (msG msE ms1 ms2 : Nat) (f g : Unit → List String)
    (tx : Option (Task (Option (List String))) := none) :
    IO (Option (List String × Bool) × Bool) := do
  let tf := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  let mut tg : Option (Task (List String)) := none
  -- (a259) the time at which the full answer was first seen ready, and the budgets
  let mut tfDone : Option Nat := none
  let bud259 ← a259Budgets
  let grace286 ← a286Grace
  repeat
    if ← IO.hasFinished tf then
      -- (a259) a full answer whose verdict has no `[certified …]` line (a bare verdict, or one
      -- under a change of variable or a reading of the tool alone) is not taken at once: the
      -- answer of the decision routes `g` (the reference decision first) is awaited for the
      -- budget of `a259Budgets` and preferred when it is certified (`a259Prefer`)
      let dtF := (← IO.monoMsNow) - t0
      if tfDone.isNone then tfDone := some dtF
      if a259Hold bud259 tf.get (dtF - tfDone.getD dtF) dtF ms2 then
        if tg.isNone then tg := some (Task.spawn (prio := .dedicated) fun _ ↦ g ())
        if let some t := tg then
          if ← IO.hasFinished t then return (some (a295Prefer tf.get t.get, false), false)
      else
        -- (a286) a full answer of grade D while the decision routes are still running: they
        -- are awaited for the grace period, and their answer comes first when its grade is
        -- better (`a286Wait`; as `a259Prefer` above)
        if let some q ← a286Wait grace286 tf.get tg then
          return (some (a295Prefer tf.get q, false), false)
        let left ← match tg with
          | some t => do pure !(← IO.hasFinished t)
          | none => pure false
        return (some (tf.get, false), left)
    let dt := (← IO.monoMsNow) - t0
    -- the quick computation starts only when the full one is not immediate (`msG`)
    if tg.isNone && dt > msG then tg := some (Task.spawn (prio := .dedicated) fun _ ↦ g ())
    -- "not elementary" from the quick computation: taken at once (not after `ms1`)
    if let some t := tg then
      if ← IO.hasFinished t then
        if isNotElem t.get || isEigAnti t.get then
          -- (a286) of grade D while the full answer is still running: the full answer is
          -- awaited for the grace period and taken when its grade is better
          if let some r ← a286Wait grace286 t.get (some tf) then return (some (r, false), true)
          return (some (t.get, false), true)
        -- a certified "elementary": taken from `msE` (only an antiderivative is awaited)
        if dt > msE && isCertElem t.get then return (some (t.get, true), true)
    -- (a220) the answer of the route run beside the chain (`tx`: the Hermite shift of the
    -- components of one root over a tower, `a220RaceText`), as that of the quick computation:
    -- "not elementary" at once, a certified "elementary" from `msE` on
    if let some t := tx then
      if ← IO.hasFinished t then
        if let some r := t.get then
          if isNotElem r then return (some (r, false), true)
          if dt > msE && isCertElem r then return (some (r, true), true)
    if dt > ms1 then
      match tg with
      | some t => if ← IO.hasFinished t then return (some (t.get, true), true)
      | none => pure ()
    if dt > ms2 then return (none, true)
    IO.sleep step
    if step < 20 then step := step + 1
  return (none, true)

/-- As `withTwo`, with a third computation `h` (a certified antiderivative alone, `towerText`)
started with the quick one: when the full answer is not ready, an answer of `h` is taken from
`ms0` milliseconds after the start, before the quick answer (`(answer, false)`: it is complete);
a certified "elementary" of the quick one from `msE` on, after `h`. -/
def withThree (msG ms0 msE ms1 ms2 : Nat) (f g : Unit → List String)
    (h : Unit → Option (List String)) (early : Bool := false)
    (tx : Option (Task (Option (List String))) := none) :
    IO (Option (List String × Bool) × Bool) := do
  let tf := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  let mut tg : Option (Task (List String)) := none
  let mut th : Option (Task (Option (List String))) := none
  -- (a259) the time at which the full answer was first seen ready, and the budgets
  let mut tfDone : Option Nat := none
  let bud259 ← a259Budgets
  let grace286 ← a286Grace
  repeat
    if ← IO.hasFinished tf then
      -- (a259) as in `withTwo`: a full answer without a `[certified …]` line waits for the
      -- answer of the decision routes `g` (budget of `a259Budgets`), preferred when certified
      let dtF := (← IO.monoMsNow) - t0
      if tfDone.isNone then tfDone := some dtF
      if a259Hold bud259 tf.get (dtF - tfDone.getD dtF) dtF ms2 then
        if tg.isNone then
          tg := some (Task.spawn (prio := .dedicated) fun _ ↦ g ())
          th := some (Task.spawn (prio := .dedicated) fun _ ↦ h ())
        if let some t := tg then
          if ← IO.hasFinished t then return (some (a295Prefer tf.get t.get, false), true)
      else
        -- (a286) as in `withTwo`: a full answer of grade D waits for the decision routes for
        -- the grace period
        if let some q ← a286Wait grace286 tf.get tg then
          return (some (a295Prefer tf.get q, false), true)
        let lg ← match tg with
          | some t => do pure !(← IO.hasFinished t)
          | none => pure false
        let lh ← match th with
          | some t => do pure !(← IO.hasFinished t)
          | none => pure false
        return (some (tf.get, false), lg || lh)
    let dt := (← IO.monoMsNow) - t0
    -- the other computations start only when the full one is not immediate (`msG`)
    if tg.isNone && dt > msG then
      tg := some (Task.spawn (prio := .dedicated) fun _ ↦ g ())
      th := some (Task.spawn (prio := .dedicated) fun _ ↦ h ())
    -- "not elementary" from the quick computation: taken at once (not after `ms1`)
    if let some t := tg then
      if ← IO.hasFinished t then
        if isNotElem t.get || isEigAnti t.get then
          -- (a286) as in `withTwo`: of grade D, the full answer is awaited for the grace period
          if let some r ← a286Wait grace286 t.get (some tf) then return (some (r, false), true)
          return (some (t.get, false), true)
    if dt > ms0 then
      if let some t := th then
        if ← IO.hasFinished t then
          if let some ls := t.get then
            -- (a286) the same for the certified antiderivative alone
            if let some r ← a286Wait grace286 ls (some tf) then return (some (r, false), true)
            return (some (ls, false), true)
    -- (a179) a certified "elementary" of the quick computation, taken as soon as the certified
    -- antiderivative alone (`h`) has ended without one: the wait until `msE` is for an
    -- antiderivative, and the search made for it has none
    if early then
      if let (some t, some t') := (tg, th) then
        if (← IO.hasFinished t) && (← IO.hasFinished t') then
          if t'.get.isNone && isCertElem t.get then return (some (t.get, true), true)
    -- a certified "elementary" of the quick computation: taken from `msE` (only an
    -- antiderivative is awaited), when `h` has none to give at this time
    if dt > msE then
      if let some t := tg then
        if ← IO.hasFinished t then
          if isCertElem t.get then return (some (t.get, true), true)
    -- (a220) the answer of the route run beside the chain (`tx`: the Hermite shift of the
    -- components of one root over a tower, `a220RaceText`), as that of the quick computation:
    -- "not elementary" at once, a certified "elementary" from `msE` on
    if let some t := tx then
      if ← IO.hasFinished t then
        if let some r := t.get then
          if isNotElem r then return (some (r, false), true)
          if dt > msE && isCertElem r then return (some (r, true), true)
    if dt > ms1 then
      if let some t := tg then
        if ← IO.hasFinished t then return (some (t.get, true), true)
    if dt > ms2 then return (none, true)
    IO.sleep step
    if step < 20 then step := step + 1
  return (none, true)

/-- The reference decision (a theorem about the input tree) when it answers, else `k`. -/
def refOr (s : String) (k : Unit → List String) : List String :=
  let r := refText s
  if r.any (fun (l : String) ↦ l.startsWith "outside the class" || l.startsWith "parse error")
  then k () else r

/-- Does a list of answer lines contain no decision (no answer, unsupported, outside)? -/
def undecided (ls : List String) : Bool :=
  !ls.any (fun (l : String) ↦ (l.trimLeft.startsWith "elementary" ||
      l.trimLeft.startsWith "not elementary"))

/-- When the full computation finished without a decision, the reference decision (`refOr`), if
it answers within the time left until `msMax` after `t0`; otherwise the full answer. `true` if
a computation is left running. -/
def orRefLate (s : String) (t0 msMax : Nat) (ls : List String) : IO (List String × Bool) := do
  if !undecided ls then return (ls, false)
  let t := Task.spawn (prio := .dedicated) fun _ ↦ refOr s fun _ ↦ ls
  let mut step : UInt32 := 1
  repeat
    if ← IO.hasFinished t then return (t.get, false)
    if (← IO.monoMsNow) - t0 > msMax then return (ls, true)
    IO.sleep step
    if step < 20 then step := step + 1
  return (ls, true)

/-- (a217) The readings of a `where` curve before every mode (a179, a197, a215): the read input,
the note, and whether the reading is one of `a215SqPre`, `a215XCurvePre` (then `answer` gives
the read input a budget beside the input as typed, `raceRead`). -/
def a217Read1 (s : String) : String × List String × Bool :=
  -- (a163) compositions with inverse functions read first (`a163Pre`: `atanh(tanh u) = u`,
  -- `cos(k atan L) = C_k(L)/√(1 + L²)ᵏ`, … identities of the real functions), in every mode
  -- (a179) a `where` curve with exponentials or logarithms read as a radical (`a256WherePre`),
  -- in every mode
  -- (a256) the reading `a256WherePre`: both roots of a quadratic are answered (`answer`,
  -- `a256Other`), `yⁿ = a`, `n > 2`, is read under the test `a256RadOK`
  match a256WherePre s with
    | some r => (r.pos, [r.note], false)
    | none =>
      -- (a197) a curve `P(y) = c eˣ` over `ℚ` read in the variable `u = y` (`a197ExpCurvePre`,
      -- `Uni.EC197.ecSpec`), in every mode
      match a197ExpCurvePre s with
      | some r => (r.1, [r.2], false)
      | none =>
        -- (a215) a curve `A(y) + eˣ B(y) = 0` read in `u = y`, the integrand with further
        -- nodes too (`a215ExpCurvePre`, `Uni.EC215.ecrSpec`, `ecrSpecN`); a quadratic curve
        -- with leading coefficient `q xʲ` read as a square root (`a256SqPre`,
        -- `Uni.EC215.whereSqNM_spec`); a curve `A(y) + x B(y) = 0` with an integrand that has
        -- logarithms or exponentials read in `u = y` (`a215XCurvePre`, `Uni.EC215.xrSpecN`),
        -- in every mode
        -- (a256) the two readings in `u = y` only on a simple integrand (`a256UGuard`: no radical
        -- of `x`, no `e^(x/m)` beside the curve)
        match (if a256UGuard s then a215ExpCurvePre s else none) with
        | some r => (r.1, [r.2], false)
        | none =>
          match a256SqPre s with
          | some r => (r.pos, [r.note], true)
          | none =>
            match (if a256UGuard s then a215XCurvePre s else none) with
            | some r => (r.1, [r.2], true)
            | none => (s, [], false)

/-- (a217) The readings of a163, a179, a196, a206 of the integrand, before every mode: the read
input and its notes, and the input and the notes before the readings of a196 and a206 (a214). -/
def a217Read2 (s : String) (pre0 : List String) : String × List String × String × List String :=
  let (s, pre) := match a163Pre s with
    | some r => (r.1, pre0 ++ [r.2])
    | none => (s, pre0)
  -- (a179) the logarithm of a root beside another radical read as `log(a)/n` (`a179Pre`)
  let (s, pre) := match a179Pre s with
    | some r => (r.1, pre ++ [r.2])
    | none => (s, pre)
  -- (a214) the input and the notes before the readings of a196 and a206: with `--ref`/`--nocert`
  -- the input before them is decided when the read one is outside the class (below)
  let sU := s
  let preU := pre
  -- (a196) `root(A^(n j), n) = A^j`, `root(exp u, n) = exp(u/n)`, two radicals of one order
  -- merged (`sinh(u)^a cosh(u)^b = tanh(u)^a cosh(u)^(a+b)`), in every mode (`a196Pre`)
  let (s, pre) := match a196Pre s with
    | some r => (r.1, pre ++ [r.2])
    | none => (s, pre)
  -- (a206) roots of `x` alone beside other roots containing `x` (o015
  -- `x^(1/3)/(1 - 3*x^(3/2))^(1/6)`): the variable `t = x^(1/L)`, `x = t^L`, in every mode
  -- (`a206Pre`, `Uni.PW.hei_powRead`)
  let (s, pre) := match a206Pre s with
    | some r => (r.1, pre ++ [r.2])
    | none => (s, pre)
  -- (a229) a constant factor made of radicals of rational numbers (`121*sqrt(11)`) beside at
  -- least two radicals, set aside (`a229ConstPre`, `Uni.CF.constFactor_real`), in every mode
  let (s, pre) := match a229ConstPre s with
    | some r => (r.1, pre ++ [r.2])
    | none => (s, pre)
  (s, pre, sU, preU)

/-- (a217) The answer lines of the read input `s` (notes `pre`; `sU`, `preU`: the input and the
notes before the readings of a196 and a206), and whether a computation is left running in its
thread. `late216`: a computation of the probe of a216 was left running; `early216`: the input is
the reading of a216 (a certified "elementary" of the decision routes is then taken as soon as
the search for a certified antiderivative has ended without one, as with `RTB_EARLYE=1`). -/
def answerCore0 (m212 : Nat) (s : String) (pre : List String) (sU : String)
    (preU : List String) (late216 early216 : Bool)
    (total anti limit quickOnly reference nocert : Bool) : IO (List String × Bool) := do
  let t0 ← IO.monoMsNow
  let mut late := late216
  -- (the reference decision was consulted within the time limit: it is not run again below)
  let mut refTried := false
  -- the curve front end: the certificate search as in the mode (`--nocert`: none; `--ref`: none
  -- with `RTB_NOSEARCH=1`), the certificate data unless `--nocert`
  let srch := !nocert && (!reference || (← IO.getEnv "RTB_NOSEARCH").isNone)
  -- the time limits of the default and `--total` modes (milliseconds; the environment variables
  -- override them): the decision routes and the certified antiderivative alone start at `msG`;
  -- an answer of the latter is taken from `msH`, a certified "elementary" of the decision routes
  -- from `msE` (before: 300, 2000 and 8000)
  let msG := ((← IO.getEnv "RTB_MSG").bind String.toNat?).getD 100
  let msH := ((← IO.getEnv "RTB_MSH").bind String.toNat?).getD 1000
  let msE := ((← IO.getEnv "RTB_MSE").bind String.toNat?).getD 4000
  -- (a217) the reading of a216 in the strict mode: 1000 (no antiderivative is to come)
  let msE := if early216 && total then min msE 1000 else msE
  -- (a196) the time given to the routes of a182 and a187 before the others (milliseconds)
  let msK := ((← IO.getEnv "RTB_MSK").bind String.toNat?).getD 3000
  -- (a213) the time given to the criteria of a190 and a213 on a deep tower, beside these
  -- routes (milliseconds)
  let msD := ((← IO.getEnv "RTB_MSD").bind String.toNat?).getD 6000
  -- (a202) the budget of `--ref` and `--nocert` for one root over a tower of at least two
  -- exponentials and logarithms (milliseconds; `a202Bud`)
  let msR := ((← IO.getEnv "RTB_MSR").bind String.toNat?).getD 15000
  -- (a179) `RTB_EARLYE=1`: a certified "elementary" of the decision routes is taken as soon as
  -- the certified antiderivative alone has ended without one (not the default: on the test
  -- suite 59 answers lose the antiderivative that the full answer brings between then and `msE`)
  let earlyE := early216 || (← IO.getEnv "RTB_EARLYE") == some "1"
  -- (a175) the search budget of `rtb --ref` for a radical curve `… where yⁿ = p(x)` too
  let noBC := (← IO.getEnv "RTB_NOBUDGET").isSome
  let bcC := ((← IO.getEnv "RTB_BCAP").bind String.toNat?).getD A161Bud.dflt.bcap
  let dcC := ((← IO.getEnv "RTB_DCAP").bind String.toNat?).getD A161Bud.dflt.dcap
  let mcC := ((← IO.getEnv "RTB_MCAP").bind String.toNat?).getD A161Bud.dflt.mcap
  let budC : Option A161Bud :=
    if reference && !nocert && !noBC then some ⟨bcC, dcC, mcC⟩ else none
  -- (a198) the route of `a198LogTrigText`, in its own thread for at most 4 s (`--no-limit`: no
  -- limit); when it has not ended then, the other routes follow
  let a198E ← if m212 == 1 then pure (some none)
    else if limit then withLimitA 4000 (fun _ ↦ a198LogTrigText s)
    else pure (some (a198LogTrigText s))
  if a198E.isNone then late := true
  -- (a253) a radical of a polynomial in `exp(x)` whose radicand is not squarefree
  -- (`root(exp(x)^2 + exp(x)^5, 3)`, the root form of `y where y^3 = exp(x)^2 + exp(x)^5`):
  -- `g(exp x)` as `g(v)/v`, an eigenfunction sum (`a253ExpRadText`, `Uni.uDecideE0Eig_ok`), in
  -- every mode, "not elementary" only; `none` at once outside this class (the Kummer routes
  -- over an exponential need a squarefree radicand: the default mode ran to its 16 s limit,
  -- `--ref` refused)
  let a198E := if m212 == 1 || anti then a198E else
    match a198E with
    | some none => some ((a253ExpRadText s).map (a296E0Eig s))
    | r => r
  -- (a202) the `where` routes and the curve front end (`whereF`, in the order of the chain
  -- below); in the default and strict modes, on a `where` input, in their own thread for at
  -- most 16 s: the general curve integrator `algText` has no clock (`y^3 where y^6 =
  -- x^2*(x+1)^3` ran for minutes); with `--ref`/`--nocert`, for at most `msR` on a radical curve
  -- `yⁿ = G(x)` with `G` not squarefree (`a202RadWhereGate`)
  -- (a241) `RTB_NK241=0`: a219's front end unchanged under the time limit as well
  let lim241 := limit && (← IO.getEnv "RTB_NK241") != some "0"
  let whereF : Unit → Option (List String) := fun _ ↦
    -- (a223) first, an exact derivative on the curve plus terms without `y` that have no
    -- elementary integral (`a223SplitText`, `frontExTrLine_sound`; "not elementary" only;
    -- `none` at once when the integrand has no term without `y`)
    match a223SplitText s with
    | some r => some r
    | none =>
    -- (a241) under the time limit, a219's front end without the exact part after a Hermite
    -- reduction (`frontNK241`, `frontNK241Line_sound`): that route has no clock;
    -- it is tried last (below, `RTB_MS241`)
    match a202NKText s srch (!nocert) budC lim241 with
    | some r =>
      -- (a210) when the non-Kummer front ends over a logarithm give no decision: a non-Kummer
      -- curve over an exponential (`a210NKExpText`, `frontNKExpLine_sound`), the derivative
      -- reading `f = R(y) y′` (`a210DrvText`, `frontDrvLine_sound`; "elementary" only), a curve
      -- `F(x, y) = 0` over `ℚ(x)` with the exponentials and logarithms of the integrand as a
      -- tower over it (`a210CurveTowerText`, `frontIntegrateZ_valid`/`_none`); with
      -- `--ref`/`--nocert` the three under the budget `msR`, `a210Gate`)
      -- (a217) the three after `whereF`, in their own thread for at most `RTB_MS210`
      -- milliseconds (below; the mark `a210?` asks for them)
      if undecided r then some (r ++ ["a210?"]) else some r
    | none =>
      -- (a223) the same trace test for a curve whose leading coefficient is a rational function
      -- of `x`, which the front ends above do not read (`none` at once without a node)
      match a223TraceText s with
      | some r => some r
      | none =>
      match a193EigRedText s with
      | some r => some r
      | none =>
        match a202RadEigText s with
        | some r => some r
        | none =>
          -- (a212) a `where` curve `yⁿ = G(x)` with `G` not squarefree: `a212WhereText` after
          -- the quick routes of `algTextR`, before the general curve integrator (`a212AlgTextR`)
          -- (a221) with `a221WhereText` (`Uni.KR221.uDecideKRN_correct`: the one-radical
          -- deciders over `ℚ` on the reading, several non-elementary classes) in place of
          -- `a212WhereText`
          a221AlgTextR s anti srch (!nocert) budC
  let whereMs : Option Nat :=
    if !limit || anti || (s.splitOn " where ").length != 2 then none
    else if !reference && !nocert then some 16000
    else if a202RadWhereGate s || a210Gate s then some msR else none
  -- (a215) a curve `c log x = F(y)`: the reading in `y` of a202 (`a202LogSwapText`) first, in
  -- its own thread for at most 3 s (survey208 cause 2: a193's front end, which `whereF` tries
  -- first, does not end on `(y + 1)^(-2) - 2/((y + 1)^3*(3*y^2 + 1)) where y^3 + y = log(x)`,
  -- which the reading decides at once); with `--no-limit` the order of `whereF` alone
  let swapR ← if m212 != 1 && limit && !anti && (s.splitOn " where ").length == 2 then
      withLimitA 3000 (fun _ ↦ a202LogSwapText s srch (!nocert) budC)
    else pure (some none)
  if swapR.isNone then late := true
  let whereR ← match swapR with
    | some (some r) => pure (some (some r))
    | _ =>
      if m212 == 1 then pure (some none) else
      match whereMs with
      | some ms => withLimitA ms whereF
      | none => pure (some (whereF ()))
  if whereR.isNone then late := true
  -- (a217) the routes of a210 (asked for by `whereF`: the mark `a210?`), in their own thread
  -- for at most `RTB_MS210` milliseconds (7000; `--no-limit`: no limit): the exact part over an
  -- exponential and the total integrator over a curve have no clock, and an input that they do
  -- not decide (`y where y^4 + exp(x)*y = exp(x) + exp(x)^3`, a tower over a curve of genus 1)
  -- took the whole 15–16 s of the `where` routes where it was refused at once
  let ms210 := ((← IO.getEnv "RTB_MS210").bind String.toNat?).getD 7000
  let whereR ← match whereR with
    | some (some r) =>
      if r.getLast? != some "a210?" then pure whereR
      else
        let r := r.dropLast
        let f210 : Unit → Option (List String) := fun _ ↦
          -- (a230) `a230NKExpText`: a218's text on reduced rows (`exactTGQ_correct`) with the
          -- candidates `candsE230`; (a253) `a253NKExpText`: the same front end with the bases
          -- and the shifts in another order (`frontNKExp253WLine_sound`, `_valid`)
          match a253NKExpText s with
          | some r2 => some r2
          | none =>
            match a218DrvText s with
            | some r2 => some r2
            | none =>
              match a210CurveTowerText s with
              | some r2 => some r2
              -- (a223) after them, the trace test over an exponential behind a cheap gate
              -- (`a223TraceText`, `frontTrLine_sound`; "not elementary" only)
              | none => a223TraceText s
        if !limit then pure (some (some ((f210 ()).getD r)))
        else match ← withLimitA ms210 f210 with
          | some r2 => pure (some (some (r2.getD r)))
          | none =>
            late := true
            pure (some (some r))
    | _ => pure whereR
  -- (a212) eigen-terms on `yⁿ = G` that a189/a193 refuse, some power of the radical on a
  -- radical of lower order (`a212RootGate`): `Uni.KR212.uDecideKRT` (`a212RootText`); without
  -- the limit before the other routes; (a217) with the limit beside them (`answerCore`,
  -- `m212 = 1`: this route alone; `m212 = 2`: the other routes alone), not before them for 4 s
  let a212E : Option (Option (List String)) :=
    if anti || whereR != some none || !a212RootGate s || m212 == 2 then some none
    -- (a221) `a221RootText` (`Uni.KR221.uDecideKRN_ok`) in place of `a212RootText`
    else some (a221RootText s (!nocert))
  if m212 == 1 then
    match a212E with
    | some (some r) => if undecided r then return (["no answer"], false)
    | _ => return (["no answer"], false)
  let lines ←
    -- (a183) a non-Kummer curve over a logarithm (`… where y^3 + y = x*log(x)`): the verified
    -- front end `frontNKLogW`, the same in every mode (`a183NKText`); (a189) `frontNKLogR`:
    -- denominators in `y`, the trace part decided on every input (`a189NKText`); (a193)
    -- `frontNKLogP`: logarithmic and polar parts at the rational poles, the trace test
    -- (`a193NKText`)
    -- (a202) when a193 refuses, the curve `log(x) = Q(y)` read in `y` (`a202NKText`)
    -- (a198) sines and cosines of polynomials in the one logarithm `log(c x^k)`, over `x`:
    -- the variable `u = log(c x^k)/k`, in every mode (`a198LogTrigText`, `tDecideLXt_spec`)
    if let some (some r) := a198E then pure r
    else if let some (some r) := whereR then pure r
    else if whereR.isNone then
      pure [s!"no answer within the time limit ({whereMs.getD 0 / 1000} s; --no-limit removes " ++
        "it): the curve front end"]
    else if let some (some r) := a212E then pure r
    -- (a193) a sum of eigen-terms on `yⁿ = G` that `Uni.uDecideEigSum` refuses, read on the
    -- radical of lower order (`a193EigRedText`, `Uni.uDecideEigRed_ok`)
    -- (a202) a radical `where` curve with such a sum: `a202RadEigText` (in `whereF`)
    -- an algebraic function given by its curve: `<integrand in x, y> where <F(x, y)> = 0`
    -- (in `whereF` above)
    -- (`RTB_NOSEARCH=1`: without the certificate search, the function `uDecide` alone)
    -- (`--nocert`: no certificate search and no data proposed by unverified code: the time of
    -- the total deciders alone)
    -- (a139) a long sum: its terms first, each by the reference function (`CLI/LongSum.lean`)
    -- (a202) one root over a tower of several exponentials and logarithms: under the budget
    -- `msR` (`a202Bud`)
    else if nocert then do
      let (r, l) ← a202Bud s msR limit fun _ ↦
        (longSumRef s false false).getD (refText s false false)
      if l then late := true
      pure r
    else if reference then
      let srch := (← IO.getEnv "RTB_NOSEARCH").isNone
      -- (a161) the search budget of the reference function (`RTB_BCAP`, `RTB_DCAP`;
      -- `RTB_NOBUDGET=1`: the full search, as in the default mode)
      let noB := (← IO.getEnv "RTB_NOBUDGET").isSome
      let bc := ((← IO.getEnv "RTB_BCAP").bind String.toNat?).getD A161Bud.dflt.bcap
      let dc := ((← IO.getEnv "RTB_DCAP").bind String.toNat?).getD A161Bud.dflt.dcap
      let mc := ((← IO.getEnv "RTB_MCAP").bind String.toNat?).getD A161Bud.dflt.mcap
      let bud : Option A161Bud := if noB then none else some ⟨bc, dc, mc⟩
      let (r, l) ← a202Bud s msR limit fun _ ↦ (longSumRef s srch).getD (refText s srch true bud)
      if l then late := true
      pure r
    -- (a95) a pseudo-elliptic integrand: a checked antiderivative (`pseudoText`), at once
    else if let (false, some r) := (anti, pseudoText s) then pure r
    -- the relation case (`relText`: the poles in a class of finite order on the curve of the
    -- radical; a checked proposal, then the decision of the remainder), before the full answer
    else if let (false, some r) := (anti, relText s) then pure r
    -- (a88) a constant curve with irrational poles (`constRefuseText`): no answer, at once
    else if let (false, some r) := (anti, constRefuseText s) then pure r
    -- (a92) a root over x, log x, exp(k x) in a denominator, by the degree lemma
    else if let (false, some r) := (anti, xlDegText s) then pure r
    -- (a179) such a root refused by the gate below, an exact derivative plus logarithms: the
    -- certified decision of `rtDecideE`, with the checked antiderivative of `towerText` in the
    -- default mode
    else if let (false, some r) := (anti, a179XlExactText s) then
      pure (if total || reference || nocert then r else (towerText s).getD r)
    else
      -- (a196) (a182) one root of any order in a denominator over a tower of exponentials and
      -- logarithms, not elementary by one component (`a182KumText`: the degree lemma, or `elM`);
      -- (a187) such a root, every component decided by its Risch equation from a certificate
      -- (`a187KumText`: "not elementary", or "elementary" where the gate below would refuse); an
      -- elementary answer with the antiderivative of `towerText` in the default mode; (a196) such
      -- a root with two factors of the denominators containing it, which the gate of these two
      -- routes refuses (n007): the candidate of `towerProp` checked (`a196TwStr`, elementary
      -- only). (a196) The three in their own thread, for at most `msK` milliseconds (`RTB_MSK`,
      -- 3000; `--no-limit`: no limit): when they have not ended then, the refusal below is
      -- skipped, the time spent is taken from the 16 s of the default and strict modes, and
      -- their computation is left running (`towerText` and the reference decision beside the
      -- full answer still run)
      -- (a213) a deep tower (`a213DeepText`): the criteria of `a190KumText` in their own
      -- thread beside the three, for at most `msD` milliseconds (`withLimitRace`), and not
      -- after them
      let deep := !anti && limit && a213DeepText s
      -- (a220) beside the three and beside the full answer below, in its own thread
      -- (`t220`, under the gate `a220GateText`): the Hermite shift of the components
      -- (`a220RaceText`). It never delays this step (the step ends when the three have ended,
      -- as before, or when it has an answer). "Not elementary": taken at once. "Elementary":
      -- where the gate below would refuse, taken at once (in the default mode with the
      -- antiderivative of `towerText` when it has one within `msK`: the step of a196 below);
      -- elsewhere it only ends this step, and below it is a decision beside the full answer
      -- (`tx` of `withTwo`, `withThree`: the full answer is awaited for its antiderivative
      -- until `msE`)
      let t220 : Option (Task (Option (List String))) :=
        if !anti && limit && a220GateText s then
          some (Task.spawn (prio := .dedicated) fun _ ↦ a220RaceText s true)
        else none
      let inj220 : List String → Option (List String) := fun (r : List String) ↦
        some (if r.getD 1 "" != "elementary" then r
          else if (xlRefuseText s).isSome then (if total then r else r ++ ["a196"])
          else r ++ ["a220E"])
      let kumF : Unit → Option (List String) := fun _ ↦
        match a182KumText s with
        | some r => some r
        | none =>
          match a187KumText s with
          | some r => some (if total || reference || nocert || r.getD 1 "" != "elementary" then r
              else (towerText s).getD r)
          | none =>
            -- (a190) such a root, one component refuted by the coefficient criterion along a
            -- rational branch (`a190KumText`: "not elementary" only), where the two above give
            -- none
            match (if deep then none else a190KumText s) with
            | some r => some r
            | none => (a196TwStr s).map fun (r : List String) ↦ r ++ ["a196"]
      let tK ← IO.monoMsNow
      let (kum, leftK) ← if anti then pure (some none, false)
        else if deep then
          let T190 := Task.spawn (prio := .dedicated) fun _ ↦ a190KumText s
          withLimitRace msK msD
            (← match t220 with
              | some T2 => firstSome2 T190 T2 false
              | none => pure T190)
            inj220 (fun (r : Option (List String)) ↦ r.isSome) kumF
        else if let some T2 := t220 then
          withLimitRace msK 0 T2 inj220 (fun (r : Option (List String)) ↦ r.isSome) kumF
        else if limit then do
          let r ← withLimitA msK kumF
          pure (r, false)
        else pure (some ((kumF ()).orElse fun _ ↦
            (a220RaceText s true).map fun (r : List String) ↦
              if !total && r.getD 1 "" == "elementary" then r ++ ["a196"] else r), false)
      -- (a220) an "elementary" of the Hermite shift that only ends the step
      let kum := match kum with
        | some (some r) => if r.getLast? == some "a220E" then some none else kum
        | _ => kum
      if leftK then late := true
      let tK2 ← IO.monoMsNow
      let spentK := if kum.isNone then tK2 - tK else 0
      if kum.isNone then late := true
      if let some (some r) := kum then
        if r.getLast? != some "a196" then pure r
        else
          -- (a196) the decision of `a196TwStr`; in the default mode the antiderivative of
          -- `towerText`, in its own thread for at most `msK` milliseconds
          let r := r.dropLast
          if total || !limit then pure (if total then r else (towerText s).getD r)
          else match ← withLimitA msK (fun _ ↦ towerText s) with
            | some (some r') => pure r'
            | some none => pure r
            | none =>
              late := true
              pure (r ++ [s!"(the search for a certified antiderivative was abandoned after " ++
                s!"{((← IO.monoMsNow) - t0) / 1000} s)"])
      -- (a89) a root over x, log x, exp(k x) in a denominator, not light (`xlRefuseText`)
      else if let (false, some r, true) := (anti, xlRefuseText s, kum.isSome) then
        -- (a220) before the refusal, the answer of the route beside when it is still running:
        -- awaited for at most `msK` milliseconds more
        match t220 with
        | none => pure r
        | some T2 =>
          let (r2, l2) ← waitTask T2 msK
          if l2 then late := true
          match r2 with
          | none => pure r
          | some r2 =>
            if total || r2.getD 1 "" != "elementary" then pure r2
            else match ← withLimitA msK (fun _ ↦ towerText s) with
              | some (some r') => pure r'
              | some none => pure r2
              | none =>
                late := true
                pure (r2 ++ [s!"(the search for a certified antiderivative was abandoned " ++
                  s!"after {((← IO.monoMsNow) - t0) / 1000} s)"])
      else if quickOnly then pure (if total then totalText s false true else integrateTextQuick s)
      else if anti || (total && !limit) then
        -- (a139) a long sum: its terms first (`CLI/LongSum.lean`)
        pure (if anti then totalText s anti else (longSumTotal s).getD (totalText s))
      else if total then
        -- strict mode: the full answer and the decision by certificates, side by side
        let (r, left) ← withTwo msG msE 8000 (16000 - spentK)
          (fun _ ↦ (longSumTotal s).getD (totalText s))
          (fun _ ↦ refOr s fun _ ↦ totalText s false true) t220
        late := left
        refTried := true
        match r with
        | some (ls, false) =>
          -- the full answer without a decision: the reference decision in the time left
          let (ls', l2) ← orRefLate s t0 16000 ls
          late := late || l2
          pure ls'
        | some (ls, true) =>
          pure (ls ++ [s!"(the search for a certified antiderivative was abandoned after " ++
            s!"{((← IO.monoMsNow) - t0) / 1000} s)"])
        | none => pure ["no answer within the time limit (16 s; --no-limit removes it)"]
      else if !limit then pure ((longSumText s).getD (integrateText s))
      else
        -- (a139) a long sum: its terms first (`CLI/LongSum.lean`), then the whole
        let (r, left) ← withThree msG msH msE 8000 (16000 - spentK)
          (fun _ ↦ (longSumText s).getD (integrateText s))
          (fun _ ↦ refOr s fun _ ↦ integrateTextQuick s) (fun _ ↦ towerText s) earlyE t220
        late := left
        refTried := true
        match r with
        | some (ls, false) =>
          -- the full answer without a decision: the reference decision in the time left
          let (ls', l2) ← orRefLate s t0 16000 ls
          late := late || l2
          pure ls'
        | some (ls, true) =>
          pure (ls ++ [s!"(the search for a certified antiderivative was abandoned after " ++
            s!"{((← IO.monoMsNow) - t0) / 1000} s)"])
        | none => pure ["no answer within the time limit (16 s; --no-limit removes it)"]
  -- (a214) `--ref`/`--nocert`: a reading of a196 or a206 (`root(exp u, n) = exp(u/n)`) that
  -- leaves the input outside the class of the reference function: the input before these
  -- readings, decided by the same reference function (n231, n234 of survey208:
  -- `√(exp(atan(log(x² + 1))))`, where `rtDecideE` decides the input as typed and `--nocert` has
  -- no route for the read `exp(atan(log(x² + 1))/2)`); its answer when it decides, in its own
  -- thread for at most `msR` milliseconds (`--no-limit`: no limit); else the answer above
  let unread : Option (List String) ←
    if (reference || nocert) && s != sU &&
        lines.any (fun (l : String) ↦ l.startsWith "outside the class") then
      let f : Unit → List String := fun _ ↦
        if nocert then (longSumRef sU false false).getD (refText sU false false)
        else (longSumRef sU srch).getD (refText sU srch true budC)
      match ← (if limit then withLimitA msR f else pure (some (f ()))) with
      | some r => pure (if undecided r then none else some r)
      | none =>
        late := true
        pure none
    else pure none
  let (s, pre, lines) := match unread with
    | some r => (sU, preU ++ ["(the readings root(A^(n j), n) = A^j, root(exp(u), n) = " ++
        "exp(u/n), x = t^L of the roots leave the input beyond the class of the reference " ++
        "function: the decision below is the decision for the input before these readings)"], r)
    | none => (s, pre, lines)
  -- an input that these routes do not answer: the value of the one function `uDecideS`
  -- (`uDecide0` with algebraic constants), as `--ref` prints it; not under the time limit,
  -- where the reference decision ran beside the answer or after it (`refOr`, `orRefLate`) and
  -- did not answer within the limit: running it here again, without a limit, made
  -- `rtb --total` exceed its 16 s on inputs outside the class of the total integrators
  -- (a259) a verdict that no theorem covers (`a259Untagged`: no tag line) is no decision:
  -- on the paths where the reference decision has not been consulted, it is, in its own
  -- thread for at most `RTB_MS259U` milliseconds under the time limit
  let lines ←
    if !reference && !nocert && !refTried && a259Untagged lines then
      let f : Unit → List String := fun _ ↦ a295Prefer lines (refText s)
      if !limit then pure (f ())
      else match ← withLimitA (← a259Budgets).2 f with
        | some r => pure r
        | none =>
          late := true
          pure lines
    else pure lines
  let failed : Bool := lines.any fun (l : String) ↦
    l.startsWith "unsupported" || l.startsWith "outside the class"
  let lines :=
    if !reference && !nocert && failed && !refTried then
      let r := refText s
      if r.any (fun (l : String) ↦ l.startsWith "outside the class" ||
          l.startsWith "parse error") then lines else r
    else lines
  -- (a198) an input left undecided: a188's residue criterion with a real exponential `T`
  -- (`exp(exp(exp x)) tan x`; `a198LauExp2RText`, `lx2DecideR_ok`), in every mode
  let lines :=
    if lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class" || l.startsWith "no answer") then
      (a198LauExp2RText s).getD lines
    else lines
  -- (a205) an input refused: an arctangent over one radical curve `yⁿ = p(x)` (`a205AtanText`,
  -- `Uni.atanKumA_ok`), in every mode, in its own thread for at most `RTB_MSA` milliseconds
  -- (12000; `--no-limit`: no limit)
  let msA := ((← IO.getEnv "RTB_MSA").bind String.toNat?).getD 12000
  let a205R ←
    if lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class") then
      if limit then withLimitA msA (fun _ ↦ a205AtanStr s) else pure (some (a205AtanStr s))
    else pure (some none)
  if a205R.isNone then late := true
  let lines := (a205R.getD none).getD lines
  -- (a211) an input left undecided: an exact derivative of a product of factors of the
  -- integrand, plus logarithmic terms, alone or beside one term that the reference function
  -- decides (`a222Text`: a211's route with the nonzero tests of `Uni.NZ222` and logarithms of
  -- sums, `Uni.NZ222.epDecideG_ok`; was `a211Text`, `Uni.EP211.epDecide_ok`), in every mode, in its own thread for at most
  -- `RTB_MSX` milliseconds (10000; `--no-limit`: no limit)
  -- (a217) with the limit this route runs beside the others from the start (`answerCore`,
  -- `raceRead`), not after them; here only without the limit
  let a211R : Option (List String) :=
    if !limit && lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class" || l.startsWith "no answer") then
      a222Text s srch (!nocert)
    else none
  let lines := a211R.getD lines
  -- (a223) a `where` curve read as a radical above (`a179WherePre`, `a215SqPre`) and left
  -- undecided: the verified function `Uni.uDecideKumX` on the read expression
  -- (`a223KumText`; a182's route has a gate that a radicand over one exponential and `x` does
  -- not pass), in every mode, in its own thread for at most `RTB_MS223` milliseconds
  let ms223 := ((← IO.getEnv "RTB_MS223").bind String.toNat?).getD 3000
  let s223 ← a223Typed.get
  let a223K ←
    if !anti && s223 != s && (s223.splitOn " where ").length == 2 &&
        (s.splitOn " where ").length == 1 &&
        lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
          l.startsWith "outside the class" || l.startsWith "no answer at") then
      if limit then withLimitA ms223 (fun _ ↦ a223KumText s) else pure (some (a223KumText s))
    else pure (some none)
  if a223K.isNone then late := true
  let lines := (a223K.getD none).getD lines
  -- (a229) an input left undecided whose nodes are two radicals, nested or not: read on one
  -- curve by a proposed and checked primitive element (`a229MultiPre`, `Uni.MC.mRead_real`) when
  -- a quick curve route reads the curve, and decided there (`a229Text`), in every mode, in its
  -- own thread for at most `RTB_MS229` milliseconds (3000; `--no-limit`: no limit)
  let ms229 := ((← IO.getEnv "RTB_MS229").bind String.toNat?).getD 3000
  let a229R ←
    if !anti && lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class" || l.startsWith "no answer") then
      if limit then withLimitA ms229 (fun _ ↦ a229Text s srch (!nocert) budC)
      else pure (some (a229Text s srch (!nocert) budC))
    else pure (some none)
  if a229R.isNone then late := true
  let lines := (a229R.getD none).getD lines
  -- (a233) a `where` input refused: a curve of degree one in its one exponential with the
  -- coefficient of the exponential free of `y` (`exp(a) = P(y)`), the integrand a polynomial in
  -- `y`: the decision in the variable `y` (`a233ThetaText`, `frontThGLine_sound`), in every
  -- mode, in its own thread for at most `RTB_MS233` milliseconds (5000; `--no-limit`: no
  -- limit); `none` at once for any other input
  let ms233 := ((← IO.getEnv "RTB_MS233").bind String.toNat?).getD 5000
  let a233R ←
    if (s.splitOn " where ").length == 2 &&
        lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
          l.startsWith "outside the class" || l.startsWith "no answer") then
      -- (a241) then the same decision when `P` splits over `ℚ(x)` (several places above the
      -- exponential; `a241ThetaText`, `frontThMLine_sound`; `none` at once otherwise)
      let f241 : Unit → Option (List String) := fun _ ↦
        match a233ThetaText s with
        | some r => some r
        | none => a241ThetaText s
      if limit then withLimitA ms233 f241 else pure (some (f241 ()))
    else pure (some none)
  if a233R.isNone then late := true
  let lines := (a233R.getD none).getD lines
  -- (a231b) an input left undecided: exponentials of `k log x + c`, `k` an integer (a rational
  -- function of `x`; `a231LogLinText`, `Uni.llDecide_spec`), or sines and cosines of integer
  -- multiples of one polynomial argument (`a231TrigMultText`, `Uni.subTXG_spec`), in every
  -- mode, in its own thread for at most `RTB_MS231` milliseconds (3000; `--no-limit`: no limit)
  let ms231 := ((← IO.getEnv "RTB_MS231").bind String.toNat?).getD 3000
  let a231R ←
    if lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class" || l.startsWith "no answer") then
      if limit then withLimitA ms231 (fun _ ↦ a231Text s srch (!nocert))
      else pure (some (a231Text s srch (!nocert)))
    else pure (some none)
  if a231R.isNone then late := true
  let lines := (a231R.getD none).getD lines
  -- (a240) an input left undecided: sines and cosines of the multiples of one, two or three
  -- arguments, each a polynomial in the last generator of a tower of exponentials and logarithms
  -- (`a240TrigMultiText`, `Uni.TM240.tDecideMulti_spec`: both answers), only behind the cheap gate
  -- `a240GateS`, in every mode, in its own threads for at most `RTB_MS240` milliseconds (2500;
  -- `--no-limit`: no limit), the two solvers of its equations side by side (`a240Race`); before
  -- the route of a231 for one argument, which it contains (the same criterion, a231's solver in
  -- one of the two threads): when this one runs out of time, a231's is not tried after it, so
  -- that a refusal is not 2.5 s later than before. `RTB_MS240=0` switches the route off
  let ms240 := ((← IO.getEnv "RTB_MS240").bind String.toNat?).getD 2500
  let (a240T, left240) ←
    if lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class" || l.startsWith "no answer") && ms240 != 0 &&
        a240GateS s then
      a240Race (if limit then ms240 else 1000000000) s
    else pure (some none, false)
  if left240 then late := true
  let lines := (a240T.getD none).getD lines
  -- (a231) an input left undecided: the sine and the cosine of one argument that is a polynomial
  -- in the last generator of a tower of exponentials and logarithms (`a231TrigTopText`,
  -- `Uni.TT231.trigTopU_ok`: both answers), only behind the cheap gate `a231GateS`, in every
  -- mode, in its own thread for at most `RTB_MS231T` milliseconds (2500; `--no-limit`: no limit)
  let ms231T := ((← IO.getEnv "RTB_MS231T").bind String.toNat?).getD 2500
  let a231T ←
    if lines.any (fun (l : String) ↦ l.startsWith "unsupported" ||
        l.startsWith "outside the class" || l.startsWith "no answer") && a240T.isSome &&
        a231GateS s then
      if limit then withLimitA ms231T (fun _ ↦ a231TrigTopText s)
      else pure (some (a231TrigTopText s))
    else pure (some none)
  if a231T.isNone then late := true
  let lines := (a231T.getD none).getD lines
  -- (a241) last, when a219's front end under the time limit left its exact part aside after a
  -- Hermite reduction (`frontNK241`; its refusal says `was left for last`) and nothing else
  -- answered: the whole front end (`a219NKText`, `frontNK219Line_sound`), in its own thread
  -- for at most `RTB_MS241` milliseconds (10000)
  let ms241 := ((← IO.getEnv "RTB_MS241").bind String.toNat?).getD 10000
  let a241L ←
    if lim241 && lines.any (fun (l : String) ↦ l.startsWith "unsupported" &&
        (l.splitOn "was left for last").length > 1) then
      withLimitA ms241 (fun _ ↦ a219NKText s)
    else pure (some none)
  if a241L.isNone then late := true
  let lines := (a241L.getD none).getD lines
  -- (a212) an elementary sum of eigen-terms with a rational part: the antiderivative of the
  -- rational part added (`a212RatAnti`)
  let lines := a212RatAnti lines
  -- (a139) the radicals of the input in the printed antiderivative (`CLI/RadSign.lean`): `y`
  -- defined from the radical of the input; a radical read up to a sign that disappears or is
  -- shared: the answer for the other sign too, each with its domain
  let lines := radSignLines s lines
  -- (a255) for every decision, positive or negative (a negative answer of the reading
  -- `√(a²) = a` says nothing of the branch `a < 0`); the signs by certificate, not by samples
  -- (a259: the gate of the final answers on the answer of the branch as well)
  -- (a272) the input of the branch through the gate of the inputs without a value
  -- (`a272ReadGate`: `exp(x^2)/(sqrt(x^2) - x)` on the branch `sqrt(x^2) = x`)
  let runM (t : String) : List String := radSignLines t <| a259Gate <|
    if let some ls := a272ReadGate t then ls else
    if nocert then refText t false false else if reference then refText t
    else if total then
      -- (as the `--total` mode itself: the reference decision when `totalText` has none)
      (let r := totalText t
       if undecided r then refOr t (fun _ ↦ r) else r)
    else integrateText t
  let mut lines := lines
  let mut br := if hasVerdictLines lines then radSignBranch s lines else none
  -- (a278) a verdict on one branch of a radical with another branch not answered is not the
  -- verdict of the input (`a278Demote`)
  let mut open278 : Option String := none
  -- (a278) the budget of a branch answered apart: `RTB_MS255` milliseconds (3000; it was a
  -- fixed 8000: an input whose other branch never answers ran 8 s longer)
  let ms255 := ((← IO.getEnv "RTB_MS255").bind String.toNat?).getD 3000
  -- (a255) no decision (a reading refused by the sampled guard `signGuard`, or by the exact
  -- gate of `a147SqText`, …) with one radical read on a branch only: the two branches are
  -- answered as inputs without that radical (`radSignBoth`)
  if !hasVerdictLines lines then
    if let some (sP, sN, cp, cn, rd) := radSignBoth s then
      let pos ← withLimit ms255 fun _ ↦ runM sP
      match pos with
      | some ls =>
        if hasVerdictLines ls then
          lines := s!"read as {sP} where {cp} ({rd} there; the other branch below)" :: ls
          br := some (sN, cp, cn, rd)
      | none => late := true
  if br.isSome && a278OddBranch s then
    -- (a278) the input with the other value `-R` of the radical is the opposite of the input
    -- with `R`: the branch is not run
    if let some (s', cp, cn, rd) := br then
      lines := lines ++ [s!"(display: {rd} where {cp}: the answer above holds there)",
        s!"branch where {cn}: there the radical has the opposite value, and the input with " ++
        s!"it, {s'}, is the opposite of the expression answered above (the radical occurs " ++
        "to an odd power in every term: a278Par, a test on the structure of the expression): " ++
        "the decision is the same, and the opposite of an antiderivative above is an " ++
        "antiderivative there"]
  else if let some (s', cp, cn, rd) := br then
    let alt ← withLimit ms255 fun _ ↦ runM s'
    lines := lines ++ [s!"(display: {rd} where {cp}: the answer above holds there)"]
    match alt with
    | some ls =>
      -- (the words of the branch's decision are not repeated: the answer lines are read by
      -- the benchmark scripts, which look for them)
      let lsB := (ls.filter fun (l : String) ↦ !l.startsWith "integrand" &&
          !l.startsWith "not elementary" &&
          !l.startsWith "(reading of the radicals").map fun (l : String) ↦
        "  " ++ (l.replace "not elementary" "without elementary antiderivative").replace
          "outside the class" "beyond the class"
      -- (a278) two branches with different decisions: no verdict for the input
      if (a278Verdict ls).isSome && a278Verdict ls != a278Verdict lines then
        open278 := some (s!"the answer holds where {cp} ({rd}), and the input has the " ++
          s!"other decision where {cn}")
      if ls.any (fun (l : String) ↦ l.startsWith "not elementary") then
        lines := lines ++ (s!"branch where {cn}: there the integrand has no elementary " ++
          s!"antiderivative (the input with the other value of the radical, {s'}):") :: lsB
      else if hasVerdictLines ls then
        lines := lines ++ (s!"branch where {cn}, the input with the other value of the " ++
          s!"radical, {s'}:") :: lsB
      else
        lines := lines ++ [s!"branch where {cn}: no decision for the input with the " ++
          s!"other value of the radical, {s'}"]
        open278 := some (s!"the answer holds where {cp} ({rd}), and the input is not " ++
          s!"decided where {cn}")
    | none =>
      late := true
      lines := lines ++ [s!"branch where {cn}: no answer within the time limit for the " ++
        s!"input with the other value of the radical, {s'}"]
      open278 := some (s!"the answer holds where {cp} ({rd}), and the input was not " ++
        s!"decided where {cn} within the time limit")
  else if hasVerdictLines lines then
    if let some n := radSignNote s lines then
      lines := lines ++ [n]
      open278 := some ("the answer holds on one branch of the radicals of the input, and " ++
        "the other branches are not answered")
  if let some why := open278 then lines := a278Demote why lines
  -- (a259's own display of the sign readings is replaced by a255's block above, which
  -- classifies every even radical of the reading by certificate and answers both branches)
  -- (a221) an elementary answer of a212's route `Uni.KR212.uDecideKRT` printed without its
  -- antiderivative: the antiderivatives of the readings on the radicals of lower order
  -- (`a221Anti`, `Uni.KR221.kredRead_real`), in its own thread for at most `RTB_MS221`
  -- milliseconds (3000; `--no-limit`: no limit); the answer is unchanged when it has not ended
  if a221Wants lines then
    let ms221 := ((← IO.getEnv "RTB_MS221").bind String.toNat?).getD 3000
    let r221 ← if limit then withLimitA ms221 (fun _ ↦ a221Anti s (!nocert) lines)
      else pure (some (a221Anti s (!nocert) lines))
    match r221 with
    | some (some ls) => lines := ls
    | some none => pure ()
    | none => late := true
  -- (a239) an elementary answer still without a certified antiderivative: the proposal of
  -- a222's route with the ratio of its check (`a239ExactPE`, `Uni.NZ222.epCert_anti`), also
  -- part by part in a sum; the candidate that the decision checked on the radical curve of
  -- the reading (`a239Rad`, `Uni.KA239.radCert_anti`); an exact derivative (`a239Nest`,
  -- `Uni.NE.nestQ_spec`); or, for an antiderivative shown as a display through a
  -- substitution, the binomial substitution (`a239RatSub`, `kum_ratSub_anti`) or the
  -- candidate of the conic (`a239Conic`); not with `--ref` or `--nocert`; in its own thread for at most
  -- `RTB_MS239` milliseconds (2000) when the answer is one of these routes (`a239Own`), else
  -- `RTB_MS239G` (600: the certificates of their own on the answers of other routes;
  -- `--no-limit`: no limit); the answer is unchanged when it has not ended
  if !nocert && !reference && a239Gate lines then
    let ms239o := ((← IO.getEnv "RTB_MS239").bind String.toNat?).getD 2000
    let ms239g := ((← IO.getEnv "RTB_MS239G").bind String.toNat?).getD 600
    let ms239 := if a239Own lines then ms239o else ms239g
    let r239 ← if limit then withLimitA ms239 (fun _ ↦ a239Anti s lines)
      else pure (some (a239Anti s lines))
    match r239 with
    | some (some ls) => lines := ls
    | some none => pure ()
    | none => late := true
  -- (a270) an elementary answer of the arcsine routes (`axS`, `axB`, `axDQ`, `axQ1`, …, the
  -- check `e − R − L − T = q F′`), or of `Uni.trigSinCosTan` by one reading in `u = sin θ`,
  -- `cos θ`, `tan θ`, still without a certified antiderivative: the identity of the check with
  -- its ratio and its terms read (`a270Ax`, `Uni.AN270.antiS_ok`, `antiQ_ok`, `antiAll_ok`),
  -- or the antiderivative in `u` carried to the typed integrand (`a270Trig`,
  -- `Uni.TS270.sinCos_anti`, `tan_anti`); not with `--ref` or `--nocert`; in its own thread
  -- for at most `RTB_MS270` milliseconds (280; `--no-limit`: no limit); the answer is
  -- unchanged when it has not ended
  if !nocert && !reference && a270Gate lines then
    let ms270 := ((← IO.getEnv "RTB_MS270").bind String.toNat?).getD 280
    let r270 ← if limit then withLimitA ms270 (fun _ ↦ a270Anti s lines)
      else pure (some (a270Anti s lines))
    match r270 with
    | some (some ls) => lines := ls
    | some none => pure ()
    | none => late := true
  return (pre ++ lines, late)

/-- (a217) **A reading beside the input as typed**: `A` (the answer for the read input) and `B`
(the answer for the input before the reading), each in its own thread. The first decision
(`elementary`/`not elementary`) is the answer; when `A` has ended without a decision, the answer
of `B`; when `B` has ended without a decision, `A` is awaited until `ms` milliseconds after the
start, then the answer of `B` is given (the refusal that the input had before the reading
existed). So a reading that the deciders do not end on costs at most `ms` milliseconds more than
the input as typed. Without the limit (`--no-limit`): `A`, then `B` if `A` has no decision.
Both answers are certified decisions of the same integrand (the note of the reading is part of
the answer of `A`). `ms0`: while `B` is running, a decision of `A` is taken only from `ms0`
milliseconds on, and a decision of `B` is preferred to one of `A` (`A` a decision without an
antiderivative, `B` the full answer). `aEnds`: when `A` has ended without a decision and `B`
is still running `ms` milliseconds after the start, the answer of `A` is given (a reading whose
refusal was the answer before, on an input that the deciders do not end on as typed:
`sqrt(x + 1)*(x - 1)^(1/3)/(x^2 + 1)` with `--ref`). `true` if a computation is left running. -/
def raceRead (ms : Nat) (limit : Bool) (A B : IO (List String × Bool)) (ms0 : Nat := 0)
    (aEnds : Bool := false) (aNow : List String → Bool := fun _ ↦ false) :
    IO (List String × Bool) := do
  if !limit then
    let a ← A
    if !undecided a.1 then return a
    B
  else
    let tA ← IO.asTask (prio := .dedicated) A
    let tB ← IO.asTask (prio := .dedicated) B
    let t0 ← IO.monoMsNow
    let val (t : Task (Except IO.Error (List String × Bool))) : List String × Bool :=
      match t.get with
      | .ok r => r
      | .error e => ([s!"no answer: {e}"], false)
    let mut step : UInt32 := 1
    -- (a286) the grace period of the races (`a286Grace`): a decision of grade D of one side,
    -- ready to be taken while the other side is still running, is held for at most `grace`
    -- milliseconds (`held`: since when, and whether it is the decision of `A`); when both
    -- sides have decided, with the same verdict, the better grade is the answer (`a286Beats`),
    -- and at equal grades the one that was taken before: the first to end when `ms0 = 0`
    -- (`A` when both ended at once), `B` otherwise. With `ms0 > 0` only a decision of `A` is
    -- held (at `ms0`: the clock of `A` here and the clock `msE` of the routes of `B` are the
    -- same 4 s, and which of the two fired first decided the answer)
    let grace ← a286Grace
    let mut held : Option (Nat × Bool) := none
    repeat
      let dA ← IO.hasFinished tA
      let dB ← IO.hasFinished tB
      let el := (← IO.monoMsNow) - t0
      if dB then
        let b := val tB
        if !undecided b.1 then
          if dA && !undecided (val tA).1 then
            let a := val tA
            if grace != 0 && a286Beats a.1 b.1 then return (b.1, a.2 || b.2)
            if grace != 0 && a286Beats b.1 a.1 then return (a.1, a.2 || b.2)
            if ms0 == 0 && !(grace != 0 && (held.map (·.2)) == some false) then
              return (a.1, a.2 || b.2)
            return (b.1, if ms0 == 0 then a.2 || b.2 else b.2)
          if grace != 0 && ms0 == 0 && !dA && a286Rank b.1 == 1 &&
              el - (held.map (·.1)).getD el < grace then
            if held.isNone then held := some (el, false)
            step := 1
          else return (b.1, b.2 || !dA)
        else
          if dA then
            let a := val tA
            return (if !undecided a.1 then (a.1, a.2 || b.2) else (b.1, b.2 || a.2))
          if el > ms then return (b.1, true)
      else if dA then
        let a := val tA
        -- (a282) `aNow`: a decision of `A` that nothing is awaited for (`answerCore`: it has
        -- its certified antiderivative) is taken before `ms0`
        if !undecided a.1 && (el ≥ ms0 || aNow a.1) then
          if grace != 0 && !aNow a.1 && a286Rank a.1 == 1 &&
              el - (held.map (·.1)).getD el < grace then
            if held.isNone then held := some (el, true)
            step := 1
          else return (a.1, true)
        if aEnds && undecided a.1 && el > ms then return (a.1, true)
      IO.sleep step
      if step < 20 then step := step + 1
    return (["no answer"], true)

/-- (a217) `answerCore0`, the route of a212 (`a212RootGate`, `a212RootText`) beside the other
routes when the limit is on (`raceRead`: the first decision; the route of a212 is awaited for
at most `RTB_MS212` milliseconds, 4000, once the others have ended without a decision — it was
tried before them for 4 s, which made every refusal of such an input 4 s later). -/
def answerCore1 (s : String) (pre : List String) (sU : String) (preU : List String)
    (late216 early216 : Bool) (total anti limit quickOnly reference nocert : Bool) :
    IO (List String × Bool) := do
  if limit && !anti && a212RootGate s then
    -- (a221) 8000, was 4000
    let ms212 := ((← IO.getEnv "RTB_MS212").bind String.toNat?).getD 8000
    raceRead ms212 limit
      (answerCore0 1 s pre sU preU false early216 total anti limit quickOnly reference nocert)
      (answerCore0 2 s pre sU preU late216 early216 total anti limit quickOnly reference nocert)
  else answerCore0 0 s pre sU preU late216 early216 total anti limit quickOnly reference nocert

/-- (a217) `answerCore1`, the route of a211 (`a211Text`: an exact derivative of a product of
factors of the integrand, checked; "elementary" only) beside it when the limit is on
(`raceRead`), started after 0.1 s: its decision is the answer when the other routes have ended
without one (they are then awaited for at most `RTB_MSX` milliseconds from the start, 5000), or
from `RTB_MSE` milliseconds on (4000; with `--ref` and `--nocert`, which print no
antiderivative, 1000) while they are still running — as a certified "elementary" of the
decision routes is. It ran after them, for at most 10 s: every refusal was
up to 10 s later, and an input that it decides in 20 ms waited for the 16 s of the others
(`(x + sqrt(x + log(x)))/(exp(x) + 1)` differentiated). -/
def answerCore (s : String) (pre : List String) (sU : String) (preU : List String)
    (late216 early216 : Bool) (total anti limit quickOnly reference nocert : Bool) :
    IO (List String × Bool) := do
  let core := answerCore1 s pre sU preU late216 early216 total anti limit quickOnly reference
    nocert
  if !limit || anti then core
  else
    let msX := ((← IO.getEnv "RTB_MSX").bind String.toNat?).getD 5000
    let msE := ((← IO.getEnv "RTB_MSE").bind String.toNat?).getD 4000
    let srch := !nocert && (!reference || (← IO.getEnv "RTB_NOSEARCH").isNone)
    let now282 := (← a282Branch.get) && (← IO.getEnv "RTB_NOW282") != some "0"
    raceRead msX limit
      (do
        IO.sleep 100
        match a222Text s srch (!nocert) with
        | some ls =>
          -- (a239) the antiderivative of the proposal that this route checked, with the
          -- ratio of the check (`a239Anti`, `Uni.NZ222.epCert_anti`), for at most `RTB_MS239`
          -- milliseconds (2000); not with `--ref` or `--nocert`
          let ms239 := ((← IO.getEnv "RTB_MS239").bind String.toNat?).getD 2000
          let r239 ← if nocert || reference || !a239Gate ls then pure (some none)
            else withLimitA ms239 (fun _ ↦ a239Anti s ls)
          match r239 with
          | some (some ls') => pure (pre ++ ls', false)
          | some none => pure (pre ++ ls, false)
          | none => pure (pre ++ ls, true)
        | none => pure (["no answer"], false))
      core (if reference || nocert then 1000 else max msE 1) false
      -- (a282) the wait until `msE` is for an antiderivative from the other routes: on a sign
      -- branch of the input (`a282Branch`), when the answer of this route already has its
      -- certified antiderivative (`a239Anti`, `Uni.NZ222.epCert_anti`), it is taken at once
      -- (`-acsch(log(x))/x^2 - …`, answered on two sign branches since a278, waited 4 s on
      -- each: 10.9 s; `RTB_NOW282=0` restores the wait). Not for an input as typed: there
      -- the other routes may answer with a theorem on the parsed input, which is preferred
      (fun (ls : List String) ↦ now282 &&
        ls.any fun (l : String) ↦ l.startsWith "[certified antiderivative")

/-- (a217) The answer lines after the readings of `a217Read1`: the readings of `a217Read2`, then
the reading of a216 beside the input before it. -/
def answerRest (s : String) (pre0 : List String)
    (total anti limit quickOnly reference nocert : Bool) : IO (List String × Bool) := do
  -- (a272) a reading of the input (a root of a quadratic `where` curve `a256Other`, a reading of
  -- `a217Read1`, `a217Read2`) goes through the gate of the inputs without a value again
  -- (`a272ReadGate`): a division by an expression that the reading has made identically zero
  -- is refused, not answered with `0⁻¹ = 0`
  let typed ← a223Typed.get
  if s != typed then
    if let some ls := a272ReadGate s then return (pre0 ++ ls, false)
  let s0 := s
  let (s, pre, sU, preU) := a217Read2 s pre0
  if s != s0 then
    if let some ls := a272ReadGate s then return (pre ++ ls, false)
  if sU != s0 && sU != s then
    if let some ls := a272ReadGate sU then return (preU ++ ls, false)
  -- (a216) a product of radicals of different radicands read as one radical (`a216MonoPre`,
  -- `Uni.monoRead_spec`), in every mode
  -- (a217) the reading beside the input before it (`raceRead`): the first decision; the reading
  -- for at most `RTB_MS216` milliseconds (6000) once the input as typed has ended without a
  -- decision (`sqrt(x)*(x + 1)^(1/3)*(x + 2)^(1/6)/(x*(x + 1))`: the refusal of the input as
  -- typed, which the reading alone turned into "no answer" at the 16 s limit), and the refusal
  -- of the reading when the input as typed has not ended then. The probe of a216 (the routes of
  -- two radicals `twoRadDecide` and the total deciders `refText s false false` on the input for
  -- at most 1 s, then the input alone if they decide) only without the limit, where the two are
  -- not run side by side: it cost up to 1 s before every reading, and the input alone did not
  -- always end where the probe had decided (`x^(3/5)*(x - 1)^(2/5)/(x + 1)`: no answer in 16 s,
  -- over 60 s with `--ref`)
  match (a216MonoPre s).filter fun r ↦ (a272ReadGate r.1).isNone with
  | some r => do
    let probe : IO (Option Bool × Bool) := eitherLimitA 1000
      (fun _ ↦ match parse s with
        | .ok p => (twoRadDecide p).isSome
        | .error _ => false)
      (fun _ ↦ a155Decided (refText s false false))
    let (quick, left) ← if limit then pure (none, false) else probe
    if quick == some true then
      answerCore s pre sU preU left false total anti limit quickOnly reference nocert
    else
      let ms216 := ((← IO.getEnv "RTB_MS216").bind String.toNat?).getD 6000
      let (ls, l) ← raceRead ms216 limit
        (answerCore r.1 (pre ++ [r.2]) sU preU false true total anti limit quickOnly reference
          nocert)
        (answerCore s pre sU preU false false total anti limit quickOnly reference nocert)
        0 true
      pure (ls, l || left)
  | none => answerCore s pre sU preU false false total anti limit quickOnly reference nocert

/-- (a278) The answer lines of an input, and whether a computation is left running in its
thread. `depth`: the number of readings of the gate `a278Gate` above this input. -/
partial def answerLines (depth : Nat) (s : String) (total anti limit quickOnly reference
    nocert : Bool) : IO (List String × Bool) := do
  -- (a286) the size gate (`a286Gate`, `CLI/Robust286.lean`): an input whose exponent ratios,
  -- multiples of an angle, indices of radicals, nesting or size would make a route write out a
  -- power or a multiple that the thread cannot hold (stack overflow, gigabytes within a
  -- second) is refused before every route and every reading, in every mode; refusing code
  -- only (`RTB_GATE286=0` switches it off, for tests)
  if (← IO.getEnv "RTB_GATE286") != some "0" then
    if let some ls := a286Gate (← a286Lim) s then return (ls, false)
  -- (a260) an input without a value (the logarithm of, or a division by, an expression that is
  -- identically zero; `0^x`): refused before every route, in every mode
  -- (a272) `a272DegText`: the proved tests `Uni.Deg.logZero_no_model` / `invZero_spec`, then
  -- the interval gate, which fails closed (every denominator and argument of a logarithm
  -- separated from zero at the sample points, for every determination of its radicals, at
  -- every root of the curve of a `where` input)
  if let some ls := a272DegText s then
    -- (a282) refused by the interval gate for one determination of a radical: when the input
    -- has a value on one sign branch of its one radical only (the other branch is refused by
    -- the proved zero test), the input is that branch (`a282DeadBranch`)
    if depth < 3 then
      if let some (s', note) := a282DeadBranch s then
        let (ls', late) ← answerLines (depth + 1) s' total anti limit quickOnly reference nocert
        return (note :: ls', late)
    return (ls, false)
  -- (a272) `log(1)` evaluated to `0` before deciding (`a272Log1`): the nodes `log(1)` are free
  -- constants for the theorems (`Uni.Realizes` asks nothing of them); a `where` input with
  -- `log(1)` is refused; the read input goes through the gate again and is answered as an input
  match a272Log1 s with
  | some (.inl ls) => return (ls, false)
  | some (.inr (s', note)) =>
    if let some ls := a272ReadGate s' then return (note :: ls, false)
    if s' != s then
      let (ls, late) ← answerLines depth s' total anti limit quickOnly reference nocert
      return (note :: ls, late)
  | none => pure ()
  -- (a278) the gate of the radicals of even index (`a278Gate`, `CLI/Gate278.lean`), before every
  -- route and in every mode: an input without a real interval, or whose radicals of a radicand
  -- that is not rational in `x` cannot be read with a known sign, is refused; a radical
  -- `root(f^n v, n)` is read `|f| root(v, n)` with the sign of `f` by a rule (`rewrite`), or on
  -- the two branches `f > 0`, `f < 0`, each answered as an input (`split`, `a278Combine`: the
  -- verdict of the input is theirs when they agree)
  -- (`RTB_FORMAL278` set: an input without a real interval is answered as a formal expression
  -- when its square roots are independent, `a278FormalOK`; the default is the refusal)
  let formal278 := (← IO.getEnv "RTB_FORMAL278").isSome
  -- (a282) `sqrt(1 - cos(v)^2)`, `sqrt(1 - sin(v)^2)` (also from `asin`, `acos` of a sine or
  -- cosine): the radicand written as the square `sin(v)^2`, `cos(v)^2` (`a282TrigSqPre`); the
  -- gate below then answers the read input on the two sign branches (it refused the input)
  if depth < 3 then
    if let some (s', note) := a282TrigSqPre s then
      let (ls, late) ← answerLines depth s' total anti limit quickOnly reference nocert
      return (note :: ls, late)
  match (if depth < 3 then a278Gate s formal278 else G278.pass) with
  | .refuse ls => return (ls, false)
  | .rewrite s' note =>
    -- (a note on the input itself: the gate is not run again)
    let (ls, late) ← answerLines (if s' == s then 3 else depth + 1) s' total anti limit
      quickOnly reference nocert
    return (note :: ls, late)
  | .split note brs =>
    let mut late := false
    let mut out : List (String × List String) := []
    let was282 ← a282Branch.get
    a282Branch.set true
    for (c, sb) in brs do
      let (ls, l) ← answerLines (depth + 1) sb total anti limit quickOnly reference nocert
      out := out ++ [(c, ls)]
      late := late || l
    a282Branch.set was282
    return (a278Combine note out, late)
  | .pass =>
  -- (a236) the test of the total class, started beside the answer (`a236Start`)
  let cls236 ← a236Start s
  -- (a223) a `where` curve of degree at most one in its one exponential or logarithm: an
  -- antiderivative proposed by unverified code and checked on the curve (`a223ExactText`,
  -- `frontExLine_valid`; "elementary" only), in every mode, on the input as typed, before the
  -- readings and the routes below, in its own thread for at most `RTB_MS223` milliseconds
  -- (3000; `--no-limit`: no limit); without a proposal it ends at once
  a223Typed.set s
  let ms223 := ((← IO.getEnv "RTB_MS223").bind String.toNat?).getD 3000
  let a223R ←
    if anti || (s.splitOn " where ").length != 2 then pure (some none)
    else if limit then withLimitA ms223 (fun _ ↦ a223ExactText s)
    else pure (some (a223ExactText s))
  if let some (some ls) := a223R then
    -- (a259) the gate below
    return (a259Gate ls, false)
  -- (a217) the readings `a215SqPre` (a quadratic curve as a square root over the tower) and
  -- `a215XCurvePre` (a curve linear in `x` read in `u = y`) beside the input as typed
  -- (`raceRead`): the read input for at most `RTB_MS215` milliseconds (5000 with `--ref` and
  -- `--nocert`, 8000 in the other modes) once the input as typed has ended without a decision
  -- (`… where x*y^2 + y = exp(x)` with a pole in `y`: the radical deciders over the exponential
  -- do not end in 16 s, 30–60 s with `--ref`; the input was refused at once before the reading);
  -- the other readings alone
  let (s1, pre0, budgeted) := a217Read1 s
  -- (a278) the input read from a `where` curve passes the gate of the radicals too (the
  -- expression of `y` put in the integrand can make `sqrt(a^2)`): a refusal of the gate is the
  -- answer; a reading with a sign by rule replaces the read input (`a278WhereGate`)
  let g1 : Except (List String) (String × List String) :=
    -- a radical of even index of an expression of `y`: only under a reading that puts an
    -- expression for `y` (the gate then reads it), or in `u = y` when it is read as itself
    if a278YRad s && (s1 == s || ((a256WherePre s).isNone && !a278UOk s1)) then
      .error ["unsupported: the integrand has a radical of even index of an expression of " ++
        "y; its sign depends on the root y of the curve (sqrt(y^2) is y or -y), and the " ++
        "tool reads such a radical only when the curve gives y as an explicit radical, or " ++
        "when the radical keeps its radicand whole (no factor taken out) in the variable " ++
        "u = y"]
    else if s1 != s then a278WhereGate s1 else .ok (s1, [])
  match g1 with
  | .error ls => return (pre0 ++ ls, false)
  | .ok (s1, n1) =>
  let pre0 := pre0 ++ n1
  let ms215 := ((← IO.getEnv "RTB_MS215").bind String.toNat?).getD
    (if reference || nocert then 5000 else 8000)
  -- (a256) a quadratic `where` curve read as a square root (`a256WherePre`, `a256SqPre`): the
  -- integrand with the other root of the curve, `y = −root(…) − b/2`, is answered too, in its
  -- own thread beside the first (`Uni.WR256.rad2_two`, `sq_two`, `sqNM_two`: every root of the
  -- curve is the value of one of the two expressions of `y`); a reading of `a256SqPre` for at
  -- most `RTB_MS215` milliseconds, as the first
  let other := a256Other s
  -- (a278) the same gate on the integrand with the other root
  let g2 : Except (List String) (Option (String × String)) :=
    match other.bind (·.neg) with
    | some o =>
      match a278WhereGate o.1 with
      | .ok (so, _) => .ok (some (so, o.2))
      | .error ls => .error ls
    | none => .ok none
  match g2 with
  | .error ls =>
    return (pre0 ++ [s!"unsupported: the integrand with the other root of the curve is " ++
      "refused, as follows"] ++ ls, false)
  | .ok otherNeg =>
  let t2 ← match otherNeg with
    | some o => do
      let act : IO (List String × Bool) :=
        if budgeted then
          raceRead ms215 limit (answerRest o.1 [] total anti limit quickOnly reference nocert)
            (pure (["unsupported"], false)) 0 true
        else answerRest o.1 [] total anti limit quickOnly reference nocert
      pure (some (o.2, ← IO.asTask (prio := .dedicated) act))
    | none => pure none
  let (lines, late) ←
    if budgeted then
      raceRead ms215 limit (answerRest s1 pre0 total anti limit quickOnly reference nocert)
        (answerRest s [] total anti limit quickOnly reference nocert) 0 true
    else answerRest s1 pre0 total anti limit quickOnly reference nocert
  -- (a256) the two answers combined (`a256Combine`): the common verdict, or "unsupported as one
  -- question" with the answer for each root; when the answer above is not that of the reading
  -- (the input as typed decided by another route, `raceRead`), it stands alone
  let (lines, late) ← match other, t2 with
    | some r, some (σm, t) => do
      if lines.head? != some r.note then pure (lines, true)
      else
        match ← IO.wait t with
        | .ok (l2, late2) => pure (a256Combine r.note lines σm l2, late || late2)
        | .error e => pure (a256Combine r.note lines σm [s!"no answer: {e}"], late)
    | _, _ => pure (lines, late)
  -- (a274) an input WITHOUT a decision whose tower has dependent nodes (the certificate of the
  -- tower fails: `exp(x + log(x)/2)`, `exp((x^2+1)/x)` beside `exp(x)`, `exp(1/x)`,
  -- `log(exp(2x) + 2 exp(x) + 1)` beside `log(exp(x) + 1)`): the dependent nodes rewritten
  -- through the nodes below them by the relation that the certificate computed (`a274Pre`,
  -- `Uni.DR.depRead`; an identity of the functions near a rational point, `Uni.DR.depRead_hei`)
  -- and the reading answered by the same routes; the search for the reading for at most
  -- `RTB_MS274` milliseconds (5000; `--no-limit`: no limit). Only after the routes above ended
  -- without a decision, so no decided input changes; when the reading is not decided either
  -- (or not in its budget), the first refusal stands, with one line naming the reading
  let (lines, late) ←
    if !undecided lines then pure (lines, late)
    else do
      let ms274 := ((← IO.getEnv "RTB_MS274").bind String.toNat?).getD 5000
      let r274 ← if limit then withLimitA ms274 (fun _ ↦ a274Pre s) else pure (some (a274Pre s))
      match r274 with
      | some (some r) =>
        -- the reading for at most `RTB_MS274R` milliseconds (6000) beside the refusal already
        -- obtained (`raceRead`): `1/(exp(atan(x)) + exp(2*atan(x)) + x)` with `--ref`, whose
        -- reading the reference deciders do not end on; the hypothesis on the logarithms of
        -- constants of the reading (`a260LogNote`), which the input need not show
        let ms274r := ((← IO.getEnv "RTB_MS274R").bind String.toNat?).getD 6000
        raceRead ms274r limit
          (do
            let (l2, late2) ← answerRest r.1 [r.2] total anti limit quickOnly reference nocert
            pure (if undecided l2 then l2 else a272LogNote r.1 l2, late || late2))
          (pure (lines ++ [a274Left r.1], late))
      | some none => pure (lines, late)
      | none => pure (lines, true)
  -- (a236) the line of the total class: appended to an answer with a verdict when the input as
  -- parsed is in `Uni.ProblemX.cls` (`a236Find_cls`); the test ran beside the answer and is
  -- given at most 5 ms more (`a236Finish`); it reads the input alone: no verdict changes
  -- (a259) no verdict without a theorem: an answer with a verdict line and no tag line
  -- (`[certified …]`, `[after the change of variable …]`, `[unverified reading: …]`) is printed
  -- as a refusal (`a259Gate`, `a259Gate_spec`), whatever route produced it, in every mode
  let lines := a259Gate lines
  let (lines, late236) ← a236Finish cls236 lines
  -- (a260) the hypothesis on the logarithms of constants of a certified answer, when no line
  -- names it (a272: `a272LogNote`, the lines that name it recognized by `a272LogNamed`)
  let lines := a272LogNote s lines
  return (lines, late || a223R.isNone || late236)


/-- (a286) The answer of `s` computed and printed by a child process of this executable (the
same mode flags; the environment variable `RTB_CHILD286=1` tells the child to answer in its
own process). Its standard output is printed as it is when it ends with return code 0, or 2
(an input that does not parse); otherwise the refusal `no answer` with the return code.
`none` when the child could not be started (the caller then answers in this process). -/
def a286Child (timing : Bool) (t0 : Nat) (s : String) (flags : Array String) :
    IO (Option Bool) := do
  try
    let app ← IO.appPath
    let out ← IO.Process.output
      { cmd := app.toString, args := flags.push s, env := #[("RTB_CHILD286", some "1")] }
    if out.exitCode == 0 || out.exitCode == 2 then
      IO.print out.stdout
      if !out.stderr.isEmpty then IO.eprint out.stderr
      if out.exitCode == 2 then a273ParseErr.set true
    else
      IO.println ("∫ " ++ s ++ " dx")
      IO.println ("  no answer: the computation was stopped by the system (return code " ++
        s!"{out.exitCode} of the child process that ran it: " ++
        (if out.exitCode == 134 then "abort, a stack overflow"
          else if out.exitCode == 137 then "killed, as for lack of memory"
          else "abnormal end") ++
        "); a refusal, not a decision (a286)")
    if timing then IO.println s!"  [{(← IO.monoMsNow) - t0} ms]"
    (← IO.getStdout).flush
    return some false
  catch _ => return none

/-- (a289) The reasons of a grade D that name a reading of radicals made by the tool, or a
candidate of a radical route checked in an abstract tower only. -/
def a289Reasons : List String :=
  ["unverified:simpRad", "reading:simpRad", "reading:a216MonoPre", "unverified:primRadAnti",
    "object:rad1_elementary", "object:rad1_elementary_rescale"]

/-- (a289) Does the hook run on this answer: it has a verdict, its grade is D, and one of its
reasons is in `a289Reasons` (`all`: any grade D). -/
def a289Wants (all : Bool) (lines : List String) : Bool :=
  match a273Grade (a273Lines (a259Gate lines)) with
  | some g => g.grade == .D && (all || g.reasons.any fun (r : String) ↦ a289Reasons.contains r)
  | none => false

/-- (a289) The note under a decision that replaced an answer with the same verdict. -/
def a289Note : String :=
  "(this is the decision on the input as parsed; the other routes of the tool gave the same " ++
    "verdict through a reading of the radicals that no theorem relates to the input)"

/-- (a289) **An answer that rests on a reading of radicals, and the decision of the reference
routes on the input as typed.** When the answer of the tool has grade D for one of the reasons
of `a289Reasons`, the answer that `rtb --ref` gives for the same input (`answerLines` with
`reference`: the verified deciders on the parsed expression, with the same gates and readings
as in that mode) is computed, for at most `RTB_MS289` milliseconds (2000) and no longer than
`left`, what remains of the limit of the whole answer. When it has the same
verdict and a better grade (`a286Beats`) it is the answer (`a259Prefer`: for `elementary` the
answer of the tool follows it as a display). Otherwise nothing changes: another verdict, no
verdict, or no better grade leave the answer as it is. `RTB_A289=0` switches the hook off,
`RTB_A289=all` runs it on every answer of grade D. The second value: a computation is left
running in its thread (then `a286Stale` is set, as at the global limit). The hook runs after
`answerLines` has returned: the computations that `answerLines` may have left running are pure
tasks, which do not touch the references `a223Typed`, `a282Branch` that the second call sets. -/
def a289Hook (s : String) (left : ℕ) (lines : List String) : IO (List String × Bool) := do
  let mode ← IO.getEnv "RTB_A289"
  if mode == some "0" || !a289Wants (mode == some "all") lines then return (lines, false)
  let ms := min left (((← IO.getEnv "RTB_MS289").bind String.toNat?).getD 2000)
  if ms == 0 then return (lines, false)
  let t ← IO.asTask (prio := .dedicated) (answerLines 0 s false false true false true false)
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  repeat
    if ← IO.hasFinished t then
      match t.get with
      | .ok (q, lateQ) =>
        if a286Beats lines q then
          -- the answer of the tool as a display, without its bracketed lines: its tags speak
          -- of the reading, and a tag `[certified antiderivative: …]` inside a display would
          -- be counted by the grade (`a273AntiOK` reads every line) as an antiderivative
          -- certified for the input, which it is not
          let old := lines.filter fun (l : String) ↦ !(a273Body (a273Render l)).startsWith "["
          return (a259Prefer old (q ++ [a289Note]), lateQ)
        else return (lines, lateQ)
      | .error _ => return (lines, false)
    if (← IO.monoMsNow) - t0 > ms then
      a286Stale.set true
      return (lines, true)
    IO.sleep step
    if step < 16 then step := step * 2
  return (lines, true)

/-- Print the answer; `true` if a computation is left running in its thread. -/
def answer (timing : Bool) (s : String) (total : Bool := false) (anti : Bool := false)
    (limit : Bool := true) (quickOnly : Bool := false) (reference : Bool := false)
    (nocert : Bool := false) : IO Bool := do
  let t0 ← IO.monoMsNow
  -- (a286) **the child process.** An input that the test `a286Risky` singles out (a number of
  -- four digits or more, a long input, a measure of the size gate above a tenth of its bound),
  -- and every input that follows one abandoned at the global limit below, is answered by a
  -- second process of this executable (`RTB_CHILD286=1` marks it) whose output is printed as
  -- it is. When that process ends abnormally (a stack overflow aborts it with return code
  -- 134; the system kills it for lack of memory with 137) the answer is the refusal
  -- `no answer`, and `rtb` goes on. `RTB_CHILD286=never` answers every input in this
  -- process, `RTB_CHILD286=always` every input in a child. Not with `--no-limit`, `--witness`
  let mode286 ← IO.getEnv "RTB_CHILD286"
  let gateOn := (← IO.getEnv "RTB_GATE286") != some "0"
  let refused := gateOn && (a286Gate (← a286Lim) s).isSome
  if limit && !anti && !refused && mode286 != some "1" && mode286 != some "never" &&
      (mode286 == some "always" || (← a286Stale.get) || a286Risky s) then
    let flags : Array String :=
      (if total then #["--total"] else #[]) ++ (if quickOnly then #["--quick"] else #[]) ++
      (if reference then #["--ref"] else #[]) ++ (if nocert then #["--nocert"] else #[])
    if let some late ← a286Child timing t0 s flags then return late
  IO.println ("∫ " ++ s ++ " dx")
  -- (a286) **the global time limit.** Under the limit the answer is computed in its own
  -- thread and awaited for at most `RTB_MSTOP` milliseconds (17000: the 16 s of the routes
  -- and one second for the steps after them); then `no answer within the time limit`. The
  -- clocks of the routes do not cover everything: `raceRead` has no clock when neither of its
  -- two sides ends, several steps of `answerCore0` and the readings and gates before it run
  -- without one, and the branches of a sign split are answered one after the other, each
  -- with its own 16 s
  let (lines, late) ←
    if !limit then answerLines 0 s total anti limit quickOnly reference nocert
    else do
      let msTop := ((← IO.getEnv "RTB_MSTOP").bind String.toNat?).getD 17000
      let t ← IO.asTask (prio := .dedicated)
        (answerLines 0 s total anti limit quickOnly reference nocert)
      let mut r : Option (List String × Bool) := none
      let mut step : UInt32 := 1
      repeat
        if ← IO.hasFinished t then
          r := some (match t.get with
            | .ok v => v
            | .error e => ([s!"no answer: {e}"], false))
          break
        if (← IO.monoMsNow) - t0 > msTop then break
        IO.sleep step
        if step < 10 then step := step + 1
      match r with
      | some v => pure v
      | none =>
        a286Stale.set true
        pure ([s!"no answer within the time limit ({msTop / 1000} s for the whole answer; " ++
          "--no-limit removes it)"], true)
  -- (a273) last: the hidden marker lines of the routes as their final lines
  -- (`[unverified reading <name>: …]`, `[reading proved: …]`), and, when the answer has a
  -- verdict line, one last top-level line `[grade: A]`, `[grade: B]`, `[grade: C <names>]` or
  -- `[grade: D <reasons>]` (`a273Close`, `a273Close_spec`; after the gate of a259 this is
  -- `a273Final`, `a273Final_spec`). No verdict changes: the grade reads the lines
  -- (a288) one constant `k = root(q, n)` in an expression in `x`, `exp`, `log`: the tower over
  -- the number field `Q(k)` (`MTK.Front.frontIntegrate`, `a288Core_none`, `a288Core_some`) —
  -- the pieces of the antiderivative appended to an elementary answer that has none, an answer
  -- of grade C or D or one refusal replaced when this route answers (`a288Hook`, `a288Merge`);
  -- not with `--ref`, `--nocert`; an answer of grade A is not touched and nothing is run
  let (lines, late288) ← if reference || nocert then pure (lines, false)
    else a288Hook limit s lines
  -- (a289) an answer of grade D by a reading of radicals: the decision of the reference routes
  -- on the input as typed instead, when it has the same verdict and a better grade
  -- (`a289Hook`); not with `--ref`, `--nocert`, `--no-limit`, `--witness`, `--quick`, `--total`
  let (lines, late289) ←
    if reference || nocert || !limit || anti || quickOnly || total then pure (lines, false)
    else do
      let msTop := ((← IO.getEnv "RTB_MSTOP").bind String.toNat?).getD 17000
      a289Hook s (msTop - ((← IO.monoMsNow) - t0)) lines
  -- (a293) an answer "elementary" still without a certified antiderivative, the parsed input an
  -- expression in `x` and one radical of a Moebius transformation of `x`, or a Chebyshev
  -- binomial with one radical in `u = x^n`: the rational function of the reading integrated
  -- by the library's rational integrator (`Uni.Mob293.mobRat_anti`,
  -- `Uni.Cheb293.chebRat_anti`; appended at grade B, the answer replaced at grade C or D); or
  -- in `x`, `exp`, `log` with a certified tower: the total integrator `integrateTF`
  -- (`a293Line`, for at most `RTB_MS293` milliseconds; with `--nocert` printed without the
  -- log-part proposal). In the four modes; not with `--witness`, `--quick`. Nothing is run on
  -- an answer "elementary" of grade A; on an answer "not elementary" only the two class
  -- tests, and a line says so if one applies (`a293Hook`, `CLI/Anti293.lean`)
  let (lines, late293) ← if anti || quickOnly then pure (lines, false)
    else a293Hook limit nocert s lines
  -- (a298) a sum decided part by part, a product of radicals read as one fresh radical, a
  -- curve read as a radical or in the variable `y`: the verified function of the rule
  -- (`Uni.ES.exactSplit`, `Uni.MF.mfRun`, `Uni.pfRun`, `Uni.radDecideD`, `Uni.swapDecideD`) of
  -- the deciders that the tags name, evaluated on the input as parsed; the line that only
  -- named the theorem is replaced when the value is the verdict printed (`a298Hook`,
  -- `CLI/Post298.lean`; at most `RTB_MS298` milliseconds). In the four modes; no verdict changes
  let (lines, late298) ← if anti || quickOnly then pure (lines, false)
    else a298Hook limit reference nocert s lines
  -- (a301) an answer of grade D without a curve: the same verdict reached again by a chain of
  -- theorems from the input as typed — a reading that the answer prints (or the input itself)
  -- parsed back, a decider carried with its proof (`A298D`) evaluated on it, and the reading
  -- checked against the input at a rational point by `Uni.E301.chk` (exact, no sampling:
  -- `Uni.E301.read_chk`, `a301Point_spec`); then that chain is the answer and the answer of
  -- the tool follows as a display when it is "elementary" (`a301Hook`, `CLI/Post301.lean`; at
  -- most `RTB_MS301` milliseconds and what is left of the limit). In the four modes; no
  -- verdict changes
  let (lines, late301) ← if anti || quickOnly then pure (lines, false)
    else do
      let msTop301 := ((← IO.getEnv "RTB_MSTOP").bind String.toNat?).getD 17000
      a301Hook limit reference nocert s (msTop301 - ((← IO.monoMsNow) - t0)) lines
  -- (a297) an answer "elementary" of grade B, or of grade D only because a tag of a293 says
  -- that its printing is not proved: when the parsed expression is `q (A/D)(w) w'` for an
  -- element `w` (by theorem for a rational function, a Moebius radical, a Chebyshev binomial;
  -- by the checked certificate `Uni.A297.genChk` for a change of variable proposed by the
  -- tool), the antiderivative of the rational integrator with its logarithms, when every
  -- residue is rational, the printed line read back by the parser into the trees of the
  -- theorem (`Uni.A297.ratAnti_ok`, `a297Hook`, `CLI/Anti297.lean`); in the four modes, for at
  -- most `RTB_MS297` milliseconds
  let (lines, late297) ← if anti || quickOnly then pure (lines, false)
    else a297Hook limit s lines
  -- (a297) the polynomial of a sum over the roots `a` of a base line written in `a`
  -- (`ADW.render` writes it in the variable of the line)
  let lines := lines.map a297FixRoots
  let lines := a291Close lines
  -- (a273) a parse error: the exit status of the process is 2
  if lines.any fun (l : String) ↦ l.startsWith "parse error" then a273ParseErr.set true
  for l in lines do
    IO.println ("  " ++ l)
  if timing then IO.println s!"  [{(← IO.monoMsNow) - t0} ms]"
  (← IO.getStdout).flush
  return late || late288 || late289 || late293 || late297 || late298 || late301

partial def repl (timing total anti limit quickOnly reference nocert : Bool)
    (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let t := l.trimAscii.toString
  if t = "quit" || t = "exit" then return
  if !t.isEmpty && !t.startsWith "#" then
    let _ ← answer timing t total anti limit quickOnly reference nocert
  repl timing total anti limit quickOnly reference nocert h

def main (args : List String) : IO UInt32 := do
  let timing := args.contains "--time"
  let total := args.contains "--total"
  let anti := args.contains "--witness"
  let limit := !args.contains "--no-limit"
  -- `--quick`: the decision pass alone (certificates first), without a time limit
  let quickOnly := args.contains "--quick"
  -- `--ref`: the value of the verified function `Uni.uDecide`, without certificates
  let reference := args.contains "--ref"
  -- `--nocert`: `refText` with no certificate search and no certificate data (the verified total
  -- deciders alone; `uDecideS` falls back on `uDecide`)
  let nocert := args.contains "--nocert"
  let args := args.filter fun a ↦
    a != "--time" && a != "--total" && a != "--witness" && a != "--no-limit" &&
      a != "--quick" && a != "--ref" && a != "--nocert"
  if args.isEmpty then
    repl timing total anti limit quickOnly reference nocert (← IO.getStdin)
  else
    for a in args do
      let _ ← answer timing a total anti limit quickOnly reference nocert
  -- (a286) always by `exit`, after the answers are printed and flushed, whether or not `answer`
  -- reported a computation left running. Returning from `main` runs the finalizer of the task
  -- manager, which waits for every dedicated thread: an abandoned route that `answer` did not
  -- report (the route `a220RaceText` beside the chain, seen on
  -- `(exp(3*x)+x)/(exp(2*x)+exp(x)+log(x))^(5/3)`: about one run in twenty, before this change
  -- as well) kept the process alive, with its answer printed, until that route ended.
  -- (a273) status 2 when an input did not parse (also at the end of the read–eval loop)
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit (if ← a273ParseErr.get then 2 else 0)
