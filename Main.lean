import RischTragerBronstein.CLI.Parse

/-!
# `rtb`: integrate formulas from the command line

`rtb 'x*exp(x^2)' '1/(x^2+1)'` answers each argument; without arguments it reads one formula per
line from standard input. `--time` prints the time taken by each formula; `--total` uses only
the total integrators with a theorem (`totalPE`): no substitution, no search bound; `--witness`
runs the total integrator with its antiderivative witness on one radical, whatever the time.

**Time limit** (default mode): the full answer is computed for at most 8 s; then the decision
routes alone (`integrateTextQuick`, no antiderivative search) for at most 8 s more; then
`no answer within the time limit`. `--no-limit` removes the limit. The procedures are total
functions; the limit is about patience, not termination.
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

/-- Print the answer; `true` if a computation was abandoned at its time limit. -/
def answer (timing : Bool) (s : String) (total : Bool := false) (anti : Bool := false)
    (limit : Bool := true) : IO Bool := do
  IO.println ("∫ " ++ s ++ " dx")
  let t0 ← IO.monoMsNow
  let mut late := false
  let lines ←
    if total || anti then pure (totalText s anti)
    else if !limit then pure (integrateText s)
    else
      match ← withLimit 8000 fun _ ↦ integrateText s with
      | some ls => pure ls
      | none =>
        late := true
        match ← withLimit 8000 fun _ ↦ integrateTextQuick s with
        | some ls => pure (ls ++ ["(the search for a certified antiderivative was abandoned " ++
            "after 8 s)"])
        | none => pure ["no answer within the time limit (16 s; --no-limit removes it)"]
  for l in lines do
    IO.println ("  " ++ l)
  if timing then IO.println s!"  [{(← IO.monoMsNow) - t0} ms]"
  (← IO.getStdout).flush
  return late

partial def repl (timing total anti limit : Bool) (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let t := l.trimAscii.toString
  if t = "quit" || t = "exit" then return
  if !t.isEmpty && !t.startsWith "#" then
    let _ ← answer timing t total anti limit
  repl timing total anti limit h

def main (args : List String) : IO UInt32 := do
  let timing := args.contains "--time"
  let total := args.contains "--total"
  let anti := args.contains "--witness"
  let limit := !args.contains "--no-limit"
  let args := args.filter fun a ↦
    a != "--time" && a != "--total" && a != "--witness" && a != "--no-limit"
  if args.isEmpty then
    repl timing total anti limit (← IO.getStdin)
  else
    let mut late := false
    for a in args do
      if ← answer timing a total anti limit then late := true
    -- abandoned computations still run in their threads: leave without waiting for them
    if late then
      (← IO.getStdout).flush
      IO.Process.exit 0
  return 0
