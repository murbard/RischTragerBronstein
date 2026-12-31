/-
Derived from juniper-here/verified-risch, https://github.com/juniper-here/verified-risch,
files audit/RtbAxioms.lean, audit/RtbAxiomsTargeted.lean, scripts/PrintAxioms.lean and
scripts/DepCode.lean at commit 5094a236c4c65b759959521ecb2a87473c540e43.
Copyright 2026 the verified-risch authors (juniper-here).
Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE at the repository root).
Modified in this repository (RischTragerBronstein): merged into one audit of this library
(not of a downstream one); the axioms of EVERY theorem and definition in a
`RischTragerBronstein.*` module are computed in one memoized pass over the constant graph
(instead of one `collectAxioms` call per name); the one admitted axiom `RTB.Schanuel.schanuel`
is accepted only in the modules listed in `schanuelModules`, every other user is flagged; the
headline names are read from `scripts/audit/headline.txt` (written by `scripts/audit/audit.py`
from the README status table) and matched by name suffix; declarations that are `unsafe`,
`partial`, `opaque` (a `partial def` shows as `opaque`), axioms, or have
`@[implemented_by]`/`@[extern]` are listed for this library's own modules; cycles of mutual
`partial` definitions in the constant graph are cut (the reachability walk of DepCode.lean is not needed here).
-/
import RischTragerBronstein
import Lean

/-!
# Axiom audit of the whole library

Run from the repository root, on a built tree (never a plain `lake build`):
`python3 scripts/audit/audit.py` (which writes `headline.txt`, scans the sources and then runs
`lake env lean scripts/audit/Axioms.lean`).

Prints, then fails (with an error) on any finding:
* every axiom declared in a `RischTragerBronstein.*` module (expected: `RTB.Schanuel.schanuel`);
* the axioms of every headline theorem;
* every declaration of the library whose axioms go beyond `propext`, `Classical.choice`,
  `Quot.sound` (`sorryAx`, `Lean.ofReduceBool`/`Lean.trustCompiler` from `native_decide`, …),
  except `RTB.Schanuel.schanuel` in the modules of `schanuelModules`;
* the `unsafe`, `partial`, `opaque`, `@[implemented_by]` and `@[extern]` declarations of the
  library, by module.
-/

open Lean Elab Command

namespace RTBAudit

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The admitted axiom and the modules allowed to depend on it. -/
def schanuelAx : Name := `RTB.Schanuel.schanuel
def schanuelModules : List Name :=
  [`RischTragerBronstein.Transcendence, `RischTragerBronstein.Mixed.SchanuelReal,
    -- (a161) the real-model and Lindemann–Weierstrass modules (transcendence/real-model
    -- theorems, not deciders)
    `RischTragerBronstein.Mixed.RealModel, `RischTragerBronstein.Mixed.LWCheck,
    `RischTragerBronstein.Mixed.LWCheckG, `RischTragerBronstein.Mixed.RealModelTrig,
    `RischTragerBronstein.Mixed.LogConstRw, `RischTragerBronstein.Mixed.LamTower2,
    `RischTragerBronstein.Mixed.LWCheckDep,
    -- (a165) Hermite–Lindemann for the single constant of the `UOKS` readings
    `RischTragerBronstein.Mixed.MuTransc,
    -- (a162) uok_shiftX_real / uok_affR_real through uok_real
    `RischTragerBronstein.Mixed.AffineVar,
    -- (a168) uok_a158_real through uok_real
    `RischTragerBronstein.Mixed.ShiftRead,
    -- (a169) three constant logarithms: lam3Hyp_real / uokl3_real / lam3Read_real
    `RischTragerBronstein.Mixed.LamTowerN,
    -- (a172) tDecideSN_real / tDecideSA_real (cos h transcendental via mu_transc_of_algebraic)
    `RischTragerBronstein.Mixed.TrigShiftReal,
    -- (a257) uoks_expRat_input / uoks_sqrt_input / uoks2_sqrt_input through
    -- uoks_real_expRat / uoks_real_sqrt / uoks2_real_sqrt
    `RischTragerBronstein.Mixed.MuFreshReal257,
    -- (a228) the hypotheses RealBranch / ProdBranch / ExpInv / ExpHom / LogQ / LogLin proved in
    -- the field of the functions, and the deciders under them (through realizes_R, logQ_real)
    `RischTragerBronstein.Mixed.HypRealModel228,
    -- (a274) dep_real / depDecide_real: a decision on the rewritten dependent nodes transferred
    -- to the input function through uok_real
    `RischTragerBronstein.Mixed.DepRealModel274,
    -- (a277) fsRun_real / fsDecide_real / fsDecide_posAt / fsDecide_pt through realizes_R
    `RischTragerBronstein.Mixed.FunSemReal277]

def nameEndsWith (n : Name) (s : String) : Bool :=
  let t := n.toString
  t == s || t.endsWith ("." ++ s)

end RTBAudit

open RTBAudit in
run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let ours (n : Name) : Bool := (`RischTragerBronstein).isPrefixOf (modOf n)
  -- memoized axiom sets, as bit masks over the axioms met so far
  let mut axIdx : Std.HashMap Name Nat := {}
  let mut axList : Array Name := #[]
  let mut memo : Std.HashMap Name Nat := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if ours n then roots := roots.push n
  -- constants whose walk has started: a reference back to one of them is a cycle (mutual
  -- `partial`/`unsafe` definitions refer to each other through their `_unsafe_rec` copies) and
  -- contributes nothing further (the constants of the cycle are walked anyway)
  let mut started : NameSet := {}
  let mut visits := 0
  for r in roots do
    if memo.contains r then continue
    -- iterative post-order walk
    let mut stack : Array (Name × Bool) := #[(r, false)]
    while 0 < stack.size do
      let (n, expanded) := stack.back!
      stack := stack.pop
      if memo.contains n then continue
      if !expanded && started.contains n then continue
      let some ci := env.find? n | memo := memo.insert n 0; continue
      visits := visits + 1
      if visits % 200000 == 0 then
        IO.println s!"[audit] {visits} constants walked, {memo.size} done"
      let deps := (ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
        (match ci with | .inductInfo ii => ii.ctors.toArray | _ => #[]))
      if expanded then
        let mut m := 0
        if ci matches .axiomInfo _ then
          let k ← match axIdx[n]? with
            | some k => pure k
            | none => do
              let k := axList.size
              axIdx := axIdx.insert n k; axList := axList.push n
              pure k
          m := m ||| (1 <<< k)
        for d in deps do
          m := m ||| memo.getD d 0
        memo := memo.insert n m
      else
        started := started.insert n
        stack := stack.push (n, true)
        for d in deps do
          if !started.contains d && !memo.contains d then stack := stack.push (d, false)
  let axsOf (n : Name) : List Name := Id.run do
    let m := memo.getD n 0
    let mut out := []
    for h : k in [0:axList.size] do
      if (m >>> k) &&& 1 == 1 then out := axList[k] :: out
    return out.reverse
  let mut bad : Array String := #[]
  -- 1. axioms declared in the library
  let declared := roots.filter fun n => (env.find? n).any (· matches .axiomInfo _)
  logInfo m!"axioms declared in RischTragerBronstein.*: {declared.toList}"
  for a in declared do
    unless a == schanuelAx do bad := bad.push s!"unexpected axiom declaration {a} ({modOf a})"
  -- 2. headline theorems
  let hl ← (IO.FS.lines "scripts/audit/headline.txt" : IO _)
  let hl := hl.map (·.trimAscii.toString) |>.filter (fun s => s != "" && !s.startsWith "#")
  let mut missing : Array String := #[]
  let mut hlOut : Array String := #[]
  let mut hlSeen : NameSet := {}
  for s in hl do
    let hits := roots.filter fun n =>
      nameEndsWith n s && (env.find? n).any (· matches .thmInfo _)
    if hits.isEmpty then missing := missing.push s
    for n in hits do
      unless hlSeen.contains n do
        hlSeen := hlSeen.insert n
        hlOut := hlOut.push s!"{n} ({modOf n}): {axsOf n}"
  logInfo m!"headline theorems ({hl.size} names, {hlOut.size} distinct declarations):\n{"\n".intercalate hlOut.toList}"
  unless missing.isEmpty do
    logInfo m!"headline names not found as theorems: {missing.toList}"
  -- 3. every declaration of the library
  let mut nThm := 0
  let mut nDef := 0
  let mut schanuelUsers : Std.HashMap Name Nat := {}
  let mut schanuelOutside : Array String := #[]
  for n in roots do
    let some ci := env.find? n | continue
    match ci with
    | .thmInfo _ => nThm := nThm + 1
    | .defnInfo _ => nDef := nDef + 1
    | _ => pure ()
    let axs := axsOf n
    let extra := axs.filter (!standard.contains ·)
    if extra.isEmpty then continue
    let mod := modOf n
    let okSchanuel := schanuelModules.any (·.isPrefixOf mod)
    for a in extra do
      if a == schanuelAx then
        if ci matches .axiomInfo _ then continue
        schanuelUsers := schanuelUsers.insert mod (schanuelUsers.getD mod 0 + 1)
        unless okSchanuel do schanuelOutside := schanuelOutside.push s!"{n} ({mod})"
      else
        bad := bad.push s!"{n} ({mod}): uses {a}"
  logInfo m!"checked {nThm} theorems and {nDef} definitions of RischTragerBronstein.*; axioms met: {axList.toList}"
  logInfo m!"declarations depending on {schanuelAx}, by module: {schanuelUsers.toList}"
  unless schanuelOutside.isEmpty do
    bad := bad ++ schanuelOutside.map (s!"depends on {schanuelAx} outside the allowed modules: " ++ ·)
  -- 4. code that the axiom check cannot see
  let mut code : Std.HashMap Name (Array String) := {}
  for n in roots do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    let mut why : Array String := #[]
    if ci.isUnsafe then why := why.push "unsafe"
    if ci.isPartial then why := why.push "partial"
    if (Compiler.getImplementedBy? env n).isSome then why := why.push "implemented_by"
    if isExtern env n then why := why.push "extern"
    if ci matches .opaqueInfo _ then why := why.push "opaque"
    unless why.isEmpty do
      let mod := modOf n
      code := code.insert mod ((code.getD mod #[]).push s!"{n} {why.toList}")
  let codeL := code.toList.map fun (m, a) => s!"{m}: {a.toList}"
  logInfo m!"unsafe / partial / opaque / implemented_by / extern declarations ({code.size} modules):\n{"\n".intercalate codeL}"
  if bad.isEmpty then
    logInfo m!"AUDIT OK"
  else
    throwError m!"AUDIT FAILED ({bad.size}):\n{"\n".intercalate (bad.toList.take 200)}"
