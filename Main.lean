import RischTragerBronstein.CLI.Parse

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
(milliseconds) change these three times. `--no-limit` removes the limit. The
procedures are total functions; the limit is about patience, not termination.
-/

open RTB.CLI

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

/-- Is the answer "not elementary"? Such an answer of the decision routes is final: the full
computation has no antiderivative to add to it. -/
def isNotElem (ls : List String) : Bool :=
  ls.any fun (l : String) ↦ l.trimLeft.startsWith "not elementary"

/-- Is the answer a certified "elementary" (a decision with its theorem, without an
antiderivative perhaps)? Such an answer of the decision routes is taken from `msE` on: after
that the full computation is only awaited for an antiderivative. -/
def isCertElem (ls : List String) : Bool :=
  ls.any (fun (l : String) ↦ l.trimLeft.startsWith "elementary") &&
    ls.any (fun (l : String) ↦ l.trimLeft.startsWith "[certified")

/-- The full answer `f` if it is ready within `ms1` milliseconds; otherwise the quick answer `g`
(started at the same time, in its own thread) if it is ready within `ms2` milliseconds of the
start — or the full one, if it finishes first after all. A certified "elementary" of `g` is
taken from `msE` milliseconds on. `(answer, was it the quick one)`, and whether a computation is
left running in its thread. -/
def withTwo (msG msE ms1 ms2 : Nat) (f g : Unit → List String) :
    IO (Option (List String × Bool) × Bool) := do
  let tf := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  let mut tg : Option (Task (List String)) := none
  repeat
    if ← IO.hasFinished tf then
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
        if isNotElem t.get then return (some (t.get, false), true)
        -- a certified "elementary": taken from `msE` (only an antiderivative is awaited)
        if dt > msE && isCertElem t.get then return (some (t.get, true), true)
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
    (h : Unit → Option (List String)) :
    IO (Option (List String × Bool) × Bool) := do
  let tf := Task.spawn (prio := .dedicated) fun _ ↦ f ()
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  let mut tg : Option (Task (List String)) := none
  let mut th : Option (Task (Option (List String))) := none
  repeat
    if ← IO.hasFinished tf then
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
        if isNotElem t.get then return (some (t.get, false), true)
    if dt > ms0 then
      if let some t := th then
        if ← IO.hasFinished t then
          if let some ls := t.get then return (some (ls, false), true)
    -- a certified "elementary" of the quick computation: taken from `msE` (only an
    -- antiderivative is awaited), when `h` has none to give at this time
    if dt > msE then
      if let some t := tg then
        if ← IO.hasFinished t then
          if isCertElem t.get then return (some (t.get, true), true)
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

/-- Print the answer; `true` if a computation is left running in its thread. -/
def answer (timing : Bool) (s : String) (total : Bool := false) (anti : Bool := false)
    (limit : Bool := true) (quickOnly : Bool := false) (reference : Bool := false)
    (nocert : Bool := false) : IO Bool := do
  IO.println ("∫ " ++ s ++ " dx")
  let t0 ← IO.monoMsNow
  let mut late := false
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
  let lines ←
    -- an algebraic function given by its curve: `<integrand in x, y> where <F(x, y)> = 0`
    if let some r := algTextR s anti srch (!nocert) then pure r
    -- (`RTB_NOSEARCH=1`: without the certificate search, the function `uDecide` alone)
    -- (`--nocert`: no certificate search and no data proposed by unverified code: the time of
    -- the total deciders alone)
    else if nocert then pure (refText s false false)
    else if reference then pure (refText s (← IO.getEnv "RTB_NOSEARCH").isNone)
    -- (a95) a pseudo-elliptic integrand: a checked antiderivative (`pseudoText`), at once
    else if let (false, some r) := (anti, pseudoText s) then pure r
    -- the relation case (`relText`: the poles in a class of finite order on the curve of the
    -- radical; a checked proposal, then the decision of the remainder), before the full answer
    else if let (false, some r) := (anti, relText s) then pure r
    -- (a88) a constant curve with irrational poles (`constRefuseText`): no answer, at once
    else if let (false, some r) := (anti, constRefuseText s) then pure r
    -- (a92) a root over x, log x, exp(k x) in a denominator, by the degree lemma
    else if let (false, some r) := (anti, xlDegText s) then pure r
    -- (a89) a root over x, log x, exp(k x) in a denominator, not light (`xlRefuseText`)
    else if let (false, some r) := (anti, xlRefuseText s) then pure r
    else if quickOnly then pure (if total then totalText s false true else integrateTextQuick s)
    else if anti || (total && !limit) then pure (totalText s anti)
    else if total then
      -- strict mode: the full answer and the decision by certificates, side by side
      let (r, left) ← withTwo msG msE 8000 16000 (fun _ ↦ totalText s)
        (fun _ ↦ refOr s fun _ ↦ totalText s false true)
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
    else if !limit then pure (integrateText s)
    else
      let (r, left) ← withThree msG msH msE 8000 16000 (fun _ ↦ integrateText s)
        (fun _ ↦ refOr s fun _ ↦ integrateTextQuick s) (fun _ ↦ towerText s)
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
  -- an input that these routes do not answer: the value of the one function `uDecideS`
  -- (`uDecide0` with algebraic constants), as `--ref` prints it; not under the time limit,
  -- where the reference decision ran beside the answer or after it (`refOr`, `orRefLate`) and
  -- did not answer within the limit: running it here again, without a limit, made
  -- `rtb --total` exceed its 16 s on inputs outside the class of the total integrators
  let failed : Bool := lines.any fun (l : String) ↦
    l.startsWith "unsupported" || l.startsWith "outside the class"
  let lines :=
    if !reference && !nocert && failed && !refTried then
      let r := refText s
      if r.any (fun (l : String) ↦ l.startsWith "outside the class" ||
          l.startsWith "parse error") then lines else r
    else lines
  for l in lines do
    IO.println ("  " ++ l)
  if timing then IO.println s!"  [{(← IO.monoMsNow) - t0} ms]"
  (← IO.getStdout).flush
  return late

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
    let mut late := false
    for a in args do
      if ← answer timing a total anti limit quickOnly reference nocert then late := true
    -- abandoned computations still run in their threads: leave without waiting for them
    if late then
      (← IO.getStdout).flush
      IO.Process.exit 0
  return 0
