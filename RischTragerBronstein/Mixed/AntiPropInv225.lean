import RischTragerBronstein.Mixed.AntiPropShare217

/-!
# (a225) The ansatz `AP.propOf` with the inverses of a point computed once (compiled code)

`AP.solveStageP` builds one row of its linear system per random point: the value of every term
`m xʲ/(Dₙ Dₖ)` of the stage (`AP.termD`). Each term inverts its two denominators, and every node
of negative exponent in its monomial, modulo the prime (`AP.dinv`: a modular power, 31 squarings),
although a stage has at most three polynomial denominators, three others, and eight nodes: with
three hundred terms and as many points that is some `10⁵` modular powers where a few thousand
are different — a third of the time of an ansatz that finds nothing.

Here the inverses of a point are tables (`AP.termDI`, `AP.solveStagePF`), and the proposals
of the stages are those of `apProps` (`apPropsF`, `apProps_eq_apPropsF`: `csimp`, the compiled
code of `apProps` in the modules that import this file). Equalities of functions: the proposals,
and so the answers, are the same.
-/

namespace Uni

namespace AP

/-- `AP.termD` with the inverses of the values of the nodes and of the denominators given. -/
def termDI (p : ℕ) (tb : Array (UE × D2)) (tbI : Array (Option D2)) (x0 : ℕ)
    (dnI : Array (Option D2)) (dfI : Array (Option D2)) (t : Term) : Option D2 := do
  let base ← (t.mono.zipIdx).foldlM (fun (acc : D2) (ei : ℤ × ℕ) ↦ do
    if ei.1 = 0 then pure acc
    else
      let v := (tb.getD ei.2 (.x, (1, 0))).2
      let v ← if ei.1 < 0 then tbI.getD ei.2 (dinv p (1, 0)) else pure v
      pure ((List.range ei.1.natAbs).foldl (fun (a : D2) _ ↦ dmul p a v) acc)) ((1, 0) : D2)
  let xj := (List.range t.j).foldl (fun (a : D2) _ ↦ dmul p a (x0 % p, 1)) ((1, 0) : D2)
  let dn ← dnI.getD t.dn (dinv p (1, 0))
  let df ← dfI.getD t.df (dinv p (1, 0))
  pure (dmul p (dmul p base xj) (dmul p dn df))

lemma getD_map {α β : Type} (f : α → β) (v : Array α) (i : ℕ) (d : α) :
    (v.map f).getD i (f d) = f (v.getD i d) := by
  by_cases h : i < v.size
  · simp [Array.getD, h]
  · simp [Array.getD, h]

theorem termDI_eq (p : ℕ) (tb : Array (UE × D2)) (x0 : ℕ) (dnv dfv : Array D2) (t : Term) :
    termDI p tb (tb.map fun q ↦ dinv p q.2) x0 (dnv.map (dinv p)) (dfv.map (dinv p)) t =
      termD p tb x0 dnv dfv t := by
  have h1 : ∀ i, (tb.map fun q ↦ dinv p q.2).getD i (dinv p (1, 0)) =
      dinv p (tb.getD i (.x, (1, 0))).2 := fun i ↦
    getD_map (fun q : UE × D2 ↦ dinv p q.2) tb i (.x, (1, 0))
  unfold termDI termD
  simp only [h1, getD_map]

/-- `AP.solveStageP` with the inverses of each point computed once. -/
def solveStagePF (p : ℕ) (e : UE) (S : Setup) (ts : List Term) :
    Option (Option (List ℚ × List ℚ)) := do
  let n := ts.length + S.logs.length
  if n = 0 then return none
  let rows : Array (Array ℕ) := (List.range (48 * (n + 8))).foldl
    (fun (acc : Array (Array ℕ)) (r : ℕ) ↦
      if acc.size ≥ n + 8 then acc else
      match (do
        let x0 := rnd p r 7
        let tb ← nodeTab p r x0 S.nodes
        let dnv : Array D2 := (S.dns.map fun q ↦ polyD p q x0).toArray
        let dfv ← (S.dfs.mapM fun d ↦ evD p x0 tb d).map List.toArray
        let tbI : Array (Option D2) := tb.map fun q ↦ dinv p q.2
        let dnI : Array (Option D2) := dnv.map (dinv p)
        let dfI : Array (Option D2) := dfv.map (dinv p)
        let tv ← ts.mapM fun t ↦ (termDI p tb tbI x0 dnI dfI t).map (·.2)
        let lv ← S.logs.mapM fun u ↦ do
          let v ← evD p x0 tb u
          if v.1 = 0 then none
          pure (v.2 * iv p v.1 % p)
        let ev ← evD p x0 tb e
        pure ((tv ++ lv ++ [ev.1]).toArray) : Option (Array ℕ)) with
      | some row => acc.push row
      | none => acc) #[]
  if rows.size < n + 4 then none
  pure do
    let sol ← gauss p rows n
    let qs ← sol.toList.mapM (ratRec p)
    pure (qs.take ts.length, qs.drop ts.length)

theorem solveStagePF_eq (p : ℕ) (e : UE) (S : Setup) (ts : List Term) :
    solveStagePF p e S ts = solveStageP p e S ts := by
  unfold solveStagePF solveStageP
  simp only [termDI_eq]
  rfl

/-- `AP.solveStage` on `solveStagePF`. -/
def solveStageF (e : UE) (S : Setup) (ts : List Term) : Option (List ℚ × List ℚ) :=
  match solveStagePF S.p e S ts with
  | some r => r
  | none => if S.p2 ≠ S.p then (solveStagePF S.p2 e S ts).join else none

theorem solveStageF_eq (e : UE) (S : Setup) (ts : List Term) :
    solveStageF e S ts = solveStage e S ts := by
  unfold solveStageF solveStage
  simp only [solveStagePF_eq]
  rfl

/-- `AP.propOf` on `solveStageF`. -/
def propOfF (e : UE) (S : Setup) (ts : List Term) : Option (UE × List (ℚ × UE)) := do
  let (qs, cs) ← solveStageF e S ts
  let F : UE := (ts.zip qs).foldl (fun (acc : UE) (tq : Term × ℚ) ↦
    if tq.2 = 0 then acc else .add acc (.mul (.cst tq.2) (termU S tq.1))) (.cst 0)
  let Ls := ((S.logs.zip cs).filter (·.2 ≠ 0)).map fun uc ↦ (uc.2, uc.1)
  pure (F, Ls)

theorem propOfF_eq (e : UE) (S : Setup) (ts : List Term) : propOfF e S ts = propOf e S ts := by
  unfold propOfF propOf
  simp only [solveStageF_eq]

end AP

/-- **`apProps` with the inverses of each point computed once** (compiled code,
`apProps_eq_apPropsF`). -/
def apPropsF (e : UE) : List (Thunk (Option (UE × List (ℚ × UE)))) :=
  let St := AP.stagesOf e
  St.2.map fun ts ↦ Thunk.mk fun _ ↦ AP.propOfF e St.1 ts

@[csimp] theorem apProps_eq_apPropsF : @apProps = @apPropsF := by
  funext e
  unfold apProps apPropsF
  simp only [AP.propOfF_eq]

end Uni
