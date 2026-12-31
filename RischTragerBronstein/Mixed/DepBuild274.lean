import RischTragerBronstein.Mixed.MTRadC
import RischTragerBronstein.Mixed.DepGerm274
import RischTragerBronstein.Mixed.Unified

/-!
# The plan of the dependent nodes, read off the failing certificate (a274, Q2)

`Curves.MT.Front.frontIntegrateF` answers `none` when the certificate `certC` of the tower of the
expression fails: a node depends on the nodes below it. Here the dependence found by the
certificate is used:

* `nextStep e`: the tower of `e` over the line (nodes ordered by size, so that a node is
  expressed through simpler ones), the first level whose certificate fails, and the relation
  there: `Curves.MT.expRelC` for an exponential (`exp(a) ↦ ∏ exp(b)^n ∏ v^m ∏ root(d, w)^k`, the
  constant `exp(c)`, `c` rational, among the first factors; an exponential generator with a
  coefficient of denominator `D` is first rebased, `exp(b) ↦ exp(b/D)^D`), `Curves.MT.relQC` for a
  logarithm (`log(v) ↦ (∑ n b + ∑ m log(w) + log(C))/d`, the positive rational `C` computed in
  the tower). When the expression has arctangents or roots (no tower over the line), the
  exponents proportional to an earlier one are found syntactically (`propStep`).
* `build`: the steps repeated.
* `depRead e`: the plan checked (`Uni.DR.runPlan`) at the first rational point of `depPts` where
  the input is good and every step passes.

None of this is trusted: **`depRead_hei`** holds whatever plan is proposed, by
`Uni.DR.hei_runPlan` (the identities are proved for the functions, at the point).
No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Differential Filter Topology

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni.DR

open Uni.RM Uni.GE Uni.HR Uni.CR179 Curves.MT Curves.MT.Front CPoly Sup

/-- The line `y = x`. -/
def lineB : BPoly ℚ := lineC [0, -1]

/-- The size of a tree. -/
def eeSize : EE → ℕ
  | EE.x => 1
  | EE.y => 1
  | EE.cst _ => 1
  | EE.add a b => eeSize a + eeSize b + 1
  | EE.mul a b => eeSize a + eeSize b + 1
  | EE.neg a => eeSize a + 1
  | EE.inv a => eeSize a + 1
  | EE.exp a => eeSize a + 1
  | EE.log a => eeSize a + 1

/-- The size of an expression. -/
def ueSize : UE → ℕ
  | .x => 1
  | .cst _ => 1
  | .add a b => ueSize a + ueSize b + 1
  | .mul a b => ueSize a + ueSize b + 1
  | .neg a => ueSize a + 1
  | .inv a => ueSize a + 1
  | .root _ a => ueSize a + 1
  | .exp a => ueSize a + 1
  | .log a => ueSize a + 1
  | .atan a => ueSize a + 1

/-- A tree with the same value whose nodes come in the order of their sizes (a node after the
nodes of its argument, which are smaller). -/
def ordered (t : EE) : EE :=
  (t.nodesOf.mergeSort fun a b ↦ decide (eeSize a ≤ eeSize b)).foldr EE.add t

/-- The generators below a level: the exponent of an exponential node (`true`), the argument of
a logarithm node (`false`). -/
def gensOf (nodes : List EE) : List (UE × Bool) :=
  nodes.map fun n ↦ match n with
    | EE.exp a => (UE.ofEE a, true)
    | EE.log a => (UE.ofEE a, false)
    | _ => (.x, true)

/-- The step of a dependent exponential `exp(a)`, `a = ∑ qᵢ gᵢ + c`. -/
def expStep (a : UE) (gens : List (UE × Bool)) (qs : List ℚ) (c : ℚ) : Step :=
  let pairs := gens.zip qs
  match pairs.find? (fun p ↦ p.1.2 && decide (p.2.den ≠ 1)) with
  | some p => .expP p.1.1 [(.mul (.cst (1 / (p.2.den : ℚ))) p.1.1, (p.2.den : ℤ))] [] []
  | none =>
    .expP a
      (((pairs.filter fun p ↦ p.1.2 && decide (p.2 ≠ 0)).map fun p ↦ (p.1.1, p.2.num)) ++
        (if c = 0 then [] else [(.cst c, 1)]))
      ((pairs.filter fun p ↦ !p.1.2 && decide (p.2 ≠ 0) && decide (p.2.den = 1)).map
        fun p ↦ (p.1.1, p.2.num))
      ((pairs.filter fun p ↦ !p.1.2 && decide (p.2.den ≠ 1)).map
        fun p ↦ (p.1.1, p.2.den, p.2.num))

/-- **The next step from the tower**: the first level whose certificate fails, and its
relation. -/
def towerStep (t0 : EE) : Option Step :=
  let t := ordered t0
  let nodes := t.nodesOf
  let ks := ksOf lineB t
  let lv := lvOf lineB t
  (List.range nodes.length).find? (fun m ↦ !certLevel lineB ks lv m) |>.bind fun m ↦
    let gens := gensOf (nodes.take m)
    match nodes[m]?, ks m with
    | some (EE.exp a), .exp ac =>
      (expRelC lineB ks m ac).bind fun R ↦
        (ratValC lineB ks m R.κ).bind fun c ↦
          some (expStep (UE.ofEE a) gens (R.ns.map fun n ↦ (n : ℚ) / (R.d : ℚ)) (c / (R.d : ℚ)))
    | some (EE.log v), .prim η =>
      (relQC lineB ks m η).bind fun qs ↦
        let d := denLC qs
        let ns : List ℤ := qs.map fun (q : ℚ) ↦ (q * (d : ℚ)).num
        let O := MO lineB ks m
        let u := ((unitGC lineB ks lv m).zip ns).foldl
          (fun acc un ↦ O.mul acc (zpowCode O un.1 (-un.2))) (powCode O (lv m) d)
        (ratValC lineB ks m u).bind fun C ↦
          if C ≤ 0 then none else
          let pairs := gens.zip ns
          some (.logS (UE.ofEE v) d
            ((pairs.filter fun p ↦ p.1.2 && decide (p.2 ≠ 0)).map fun p ↦ (p.1.1, p.2))
            (((pairs.filter fun p ↦ !p.1.2 && decide (p.2 ≠ 0)).map fun p ↦ (p.1.1, p.2)) ++
              (if C = 1 then [] else [(.cst C, 1)])))
    | _, _ => none

/-- The exponents of the exponential nodes, by size. -/
def expArgs (e : UE) : List UE :=
  (e.nodes.filterMap fun n ↦ match n with
    | .exp a => some a
    | _ => none).eraseDups.mergeSort fun a b ↦ decide (ueSize a ≤ ueSize b)

/-- `a = q b` for a rational `q ≠ 0`, found on the first coefficients and checked by `peq`. -/
def propQ (a b : UE) : Option ℚ :=
  match pnf a, pnf b with
  | ma :: _, mb :: _ =>
    if mb.1 = 0 then none else
    let q := ma.1 / mb.1
    if q ≠ 0 && peq a (.mul (.cst q) b) then some q else none
  | _, _ => none

/-- A step for two exponentials with proportional exponents, the later one through the
earlier. -/
def propAux : List UE → List UE → Option Step
  | _, [] => none
  | seen, a :: r =>
    match seen.findSome? fun b ↦ (propQ a b).map fun q ↦ (b, q) with
    | some (b, q) =>
      if q.den = 1 then some (.expP a [(b, q.num)] [] [])
      else some (.expP b [(.mul (.cst (1 / (q.den : ℚ))) b, (q.den : ℤ))] [] [])
    | none => propAux (seen ++ [a]) r

/-- **The next step** from the tower over the line, or (arctangents, roots: no such tower) from
proportional exponents. -/
def nextStep (e : UE) : Option Step :=
  match UE.toEEt e with
  | some t0 => towerStep t0
  | none => propAux [] (expArgs e)

/-- **The plan**: the steps repeated, at most `k` times. -/
def build : ℕ → UE → List Step → List Step × UE
  | 0, e, acc => (acc.reverse, e)
  | k + 1, e, acc =>
    match nextStep e with
    | some s =>
      let e' := replU s.old s.new e
      if e' = e then (acc.reverse, e) else build k e' (s :: acc)
    | none => (acc.reverse, e)

/-- The rational points tried. -/
def depPts : List ℚ :=
  [1 / 2, 1 / 3, 2 / 3, 1 / 5, 1, 3 / 2, 2, 3, 1 / 7, 5, -1 / 2, -1 / 3, -1, -2, -3 / 2, 7 / 3]

/-- A checked reading: the point, the plan, the rewritten expression. -/
structure DepOut where
  t : ℚ
  steps : List Step
  out : UE
  deriving Repr

/-- The plan `pl` checked on `e` at the first point of `depPts` where it passes. -/
def checkPlan (pl : List Step) (e : UE) : Option DepOut :=
  depPts.findSome? fun t ↦
    if goodChk [] t e then (runPlan t pl e).map fun e' ↦ ⟨t, pl, e'⟩ else none

/-- **The dependent nodes of `e` rewritten**: the plan of `build`, checked. -/
def depRead (e : UE) : Option DepOut :=
  let pl := (build 8 e []).1
  if pl.isEmpty then none else checkPlan pl e

theorem checkPlan_hei {pl : List Step} {e : UE} {r : DepOut} (h : checkPlan pl e = some r) :
    Good (r.t : ℂ) ov0 e ∧ Good (r.t : ℂ) ov0 r.out ∧
      (HasElementaryIntegral (gR (r.t : ℂ) ov0 e) ↔
        HasElementaryIntegral (gR (r.t : ℂ) ov0 r.out)) := by
  unfold checkPlan at h
  obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at ht with hg
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp ht
  have hG : Good (t : ℂ) ov0 e := goodChk_spec (fun _ _ h ↦ by cases h) hg
  obtain ⟨h1, h2⟩ := hei_runPlan pl e e' he' hG
  exact ⟨hG, h1, h2⟩

/-- **The input and its reading have an elementary integral together**: at the rational point
`r.t` both are good, and the germ of the input has an elementary integral over the differential
field generated by the germs of `x` and of its node functions iff the germ of the reading has
one over its own field. -/
theorem depRead_hei {e : UE} {r : DepOut} (h : depRead e = some r) :
    Good (r.t : ℂ) ov0 e ∧ Good (r.t : ℂ) ov0 r.out ∧
      (HasElementaryIntegral (gR (r.t : ℂ) ov0 e) ↔
        HasElementaryIntegral (gR (r.t : ℂ) ov0 r.out)) := by
  unfold depRead at h
  simp only at h
  split_ifs at h
  exact checkPlan_hei h

/-- The function of the reading is the function of the input near the point. -/
theorem depRead_fv {e : UE} {r : DepOut} (h : depRead e = some r) :
    fv ov0 e =ᶠ[𝓝 (r.t : ℂ)] fv ov0 r.out := by
  unfold depRead at h
  simp only at h
  split_ifs at h
  unfold checkPlan at h
  obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at ht with hg
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp ht
  exact fv_runPlan _ e e' he'

/-- **The same for an expression `e₂` with the canonical form of the reading** (the printed
reading parsed back), good at the point. -/
theorem depRead_hei_as {e e₂ : UE} {r : DepOut} (h : depRead e = some r)
    (hc : canon e₂ = canon r.out) (hg₂ : goodChk [] r.t e₂ = true) :
    Good (r.t : ℂ) ov0 e ∧ Good (r.t : ℂ) ov0 e₂ ∧
      (HasElementaryIntegral (gR (r.t : ℂ) ov0 e) ↔
        HasElementaryIntegral (gR (r.t : ℂ) ov0 e₂)) := by
  obtain ⟨hg, hg', hiff⟩ := depRead_hei h
  have hG₂ : Good (r.t : ℂ) ov0 e₂ := goodChk_spec (fun _ _ h ↦ by cases h) hg₂
  exact ⟨hg, hG₂, hiff.trans (hei_canon hc hG₂ hg').symm⟩

end Uni.DR
