import RischTragerBronstein.Mixed.RadNormShare225
import RischTragerBronstein.Mixed.ExactProp211

/-!
# (a225) `rtCheckE`, `rtDecidePR`, `epDecideL` without recomputation (compiled code, speed only)

`RTX.rtCheckE e F R T Ls` (the check `e − L − R − T = q F′` in normal forms over the atoms of
`e − L`) computes, at every call:

* `fListD (e − L) 1`, three rounds of the atoms known nonzero, one test per *occurrence* of a
  node in the expression (`UE.nodes` lists the occurrences): the same test for every repetition
  of an atom;
* in every nonzero test (`AX.nzT`, `RTX.nzD`, `RTX.nzE`) the radicals `AX.radsOf` of the context
  and its reduction (`AX.clE`): a normal form of every radicand at every inversion.

`EP211.epDecideL` on a list of proposals, and the loop of `a211ExactText` over the proposals one
at a time, repeat all of it for each proposal, although the context `e − L` is the same
expression for all the proposals with the same logarithmic part `L` (most have none); and
`rtDecidePN` evaluates the plan of the normalization of a radical once for the replacement
(`RNG.stepD`) and once more for the checked step (`RNG.rnRun`), for every proposal.

Here the same functions take that data as arguments: one test per distinct atom in a round
(`AX.fRoundM`), the data of a context `RTX.ED` computed once (`RTX.edOf`) and kept in a table of
suspended values by `L` (`RTX.edTab`, `RTX.edGet`), the normalization once for all the proposals
(`RTX.SH`). Every function is proved equal to the original (`rtCheckET_eq`, `rtDecidePRS_eq`,
`epDecideLS_eq`); `rtDecidePR_eq_rtDecidePRF`, `rtDecideE_eq_rtDecideEF`,
`epDecideL_eq_epDecideLF`, `epFirst_eq_epFirstF` (`csimp`) make them the compiled code in the modules that import this file. Nothing is decided
differently: these are equalities of functions.
-/

set_option linter.unusedSectionVars false

namespace Uni

namespace AX

open LD

/-- The value of `g` at `u`, from a table of suspended values (the first entry of key `u`). -/
def tabGet (tab : List (UE × Thunk Bool)) (g : UE → Bool) (u : UE) : Bool :=
  match tab.find? (fun p ↦ decide (p.1 = u)) with
  | some p => p.2.get
  | none => g u

lemma tabGet_eq (g : UE → Bool) : ∀ (L : List UE) (u : UE),
    tabGet (L.map fun v ↦ (v, Thunk.mk fun _ ↦ g v)) g u = g u
  | [], _ => rfl
  | v :: L, u => by
    have ih := tabGet_eq g L u
    unfold tabGet at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    by_cases h : v = u
    · subst h
      simp only [decide_true]
      rfl
    · simp only [h, decide_false]
      exact ih

/-- `fRoundR` with one test per distinct atom. -/
def fRoundM (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (fl : List Bool) : List Bool :=
  let A := UE.x :: e.nodes
  let tab := A.map fun v ↦ (v, Thunk.mk fun _ ↦ atomNZR e cl rs (fun j ↦ fl.getD j false) v)
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || nzA A i ||
      tabGet tab (atomNZR e cl rs (fun j ↦ fl.getD j false)) (A.getD i (.cst 0))

lemma fRoundM_eq (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (fl : List Bool) :
    fRoundM e cl rs fl = fRoundR e cl rs fl := by
  unfold fRoundM fRoundR
  simp only [tabGet_eq]

/-- `fListR` with one test per distinct atom in each round. -/
def fListM (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) : ℕ → List Bool
  | 0 => []
  | k + 1 => fRoundM e cl rs (fListM e cl rs k)

theorem fListM_eq (e : UE) : ∀ k, fListM e (clE e) (radsOf e) k = fList e k
  | 0 => rfl
  | k + 1 => by
    rw [fListM, fRoundM_eq, fListM_eq e k, ← fListR_eq e k]
    exact fListR_eq e (k + 1)

end AX

namespace RTX

open UE LD AX

/-- `nzD` with the reduction, the radicals and the simplification given. -/
def nzDR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (sm : EX.NF → EX.NF)
    (f : ℕ → Bool) : ℕ → Pol → Bool
  | 0, P => nzTR e cl rs sm f 1 P
  | k + 1, P =>
    nzTR e cl rs sm f 1 P ||
      (decide ((cl P).length ≤ 12) &&
        match dUE (RN.polUE (UE.x :: e.nodes) (splitC f (cl P))) with
        | none => false
        | some d =>
          match nf4 (UE.x :: e.nodes) f cl (nzDR e cl rs sm f k) sm d with
          | some r => nzDR e cl rs sm f k r.1
          | none => false) ||
      (match sqrtP (cl P) with
        | some (α, G, κ) =>
          decide (κ ≠ 0) && decide (α ≠ 0) &&
            decide (cl (P ++ pneg (pscale α (pmul G G)) ++ [([], -κ)]) = []) &&
            match dUE (RN.polUE (UE.x :: e.nodes) G) with
            | none => false
            | some d =>
              match nf4 (UE.x :: e.nodes) f cl (nzDR e cl rs sm f k) sm d with
              | some r => nzDR e cl rs sm f k r.1
              | none => false
        | none => false)

theorem nzDR_eq (e : UE) (f : ℕ → Bool) :
    ∀ k, nzDR e (clE e) (radsOf e) (smE e f) f k = nzD e f k
  | 0 => by
    funext P
    simp only [nzDR, nzD, nzTR_eq]
  | k + 1 => by
    funext P
    simp only [nzDR, nzD, nzTR_eq, nzDR_eq e f k]
    rfl

lemma nzDR_eq' (e : UE) (f : ℕ → Bool) (k : ℕ) :
    nzDR e (clE e) (radsOf e) (smG (clE e) f (radsOf e)) f k = nzD e f k :=
  nzDR_eq e f k

/-- `atomNZD` with the reduction and the radicals given. -/
def atomNZDR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (f : ℕ → Bool) (u : UE) :
    Bool :=
  logCst u ||
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f cl (nzDR e cl rs (smG cl f rs) f 1) (smG cl f rs) a with
      | some r => nzDR e cl rs (smG cl f rs) f 1 r.1
      | none => false
  | .log _ | .atan _ =>
      match dUE u with
      | some d =>
        match nf4 (UE.x :: e.nodes) f cl (nzDR e cl rs (smG cl f rs) f 1) (smG cl f rs) d with
        | some r => nzDR e cl rs (smG cl f rs) f 1 r.1
        | none => false
      | none => false
  | _ => false

lemma atomNZDR_eq (e : UE) (f : ℕ → Bool) (u : UE) :
    atomNZDR e (clE e) (radsOf e) f u = atomNZD e f u := by
  have h := nzDR_eq e f 1
  have hs : smG (clE e) f (radsOf e) = smE e f := rfl
  unfold atomNZDR atomNZD
  rw [hs, h]
  rfl

/-- `fRoundD` with the reduction and the radicals given, one test per distinct atom. -/
def fRoundDM (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (fl : List Bool) : List Bool :=
  let A := UE.x :: e.nodes
  let tab := A.map fun v ↦ (v, Thunk.mk fun _ ↦ atomNZDR e cl rs (fun j ↦ fl.getD j false) v)
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || nzA A i ||
      tabGet tab (atomNZDR e cl rs (fun j ↦ fl.getD j false)) (A.getD i (.cst 0))

lemma fRoundDM_eq (e : UE) (fl : List Bool) :
    fRoundDM e (clE e) (radsOf e) fl = fRoundD e fl := by
  unfold fRoundDM fRoundD
  simp only [tabGet_eq]
  simp only [atomNZDR_eq]

/-- `fListD` with the reduction and the radicals given. -/
def fListDM (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) : ℕ → List Bool
  | 0 => fListM e cl rs 2
  | k + 1 => fRoundDM e cl rs (fListDM e cl rs k)

theorem fListDM_eq (e : UE) : ∀ k, fListDM e (clE e) (radsOf e) k = fListD e k
  | 0 => fListM_eq e 2
  | k + 1 => by
    rw [fListDM, fListDM_eq e k, fRoundDM_eq]
    rfl

/-- `nzRootW` with the reduction and the radicals given. -/
def nzRootWR (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (t : Pol → Bool) (P : Pol) : Bool :=
  decide (P.length ≤ 24) && rs.any fun r ↦
    decide (r.2.1 = 2) && P.any (fun u ↦ decide (u.1.getD r.1 0 ≠ 0)) &&
      match splitY r.1 P with
      | some (Ap, Bp) => t (cl (pmul Bp Bp ++ pneg (pmul (pmul Ap Ap) r.2.2)))
      | none => false

/-- `nzE` with the reduction and the radicals given. -/
def nzER (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (f : ℕ → Bool) (P : Pol) : Bool :=
  nzDR e cl rs (smG cl f rs) f 1 P || nzRootWR cl rs (nzDR e cl rs (smG cl f rs) f 2) (cl P)

lemma nzER_eq (e : UE) (f : ℕ → Bool) : nzER e (clE e) (radsOf e) f = nzE e f := by
  funext P
  unfold nzER nzE
  rw [nzDR_eq', nzDR_eq']
  rfl

/-- **The data of a context**, computed once: the expression, its reduction, its radicals, its
atoms known nonzero (`fListD … 1`). -/
structure ED where
  e : UE
  cl : Pol → Pol
  rs : List (ℕ × ℕ × Pol)
  fl : List Bool

/-- The data of the context `e`. -/
def edOf (e : UE) : ED :=
  let cl := clE e
  let rs := radsOf e
  ⟨e, cl, rs, fListDM e cl rs 1⟩

/-- The data of the context `e`, as the original functions compute it. -/
def edC (e : UE) : ED := ⟨e, clE e, radsOf e, fListD e 1⟩

lemma edOf_eq (e : UE) : edOf e = edC e := by
  simp only [edOf, edC, fListDM_eq]

/-- `axCheckE` with the data of the context given. -/
def axCheckED (d : ED) (F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ d.e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ d.e.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ d.e.nodes)) && LD.ldSum (UE.x :: d.e.nodes) R && atSum T &&
    match dnf (UE.x :: d.e.nodes) (fun j ↦ d.fl.getD j false) d.cl
        (nzER d.e d.cl d.rs (fun j ↦ d.fl.getD j false))
        (smG d.cl (fun j ↦ d.fl.getD j false) d.rs) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: d.e.nodes) (fun j ↦ d.fl.getD j false) d.cl
          (nzER d.e d.cl d.rs (fun j ↦ d.fl.getD j false))
          (smG d.cl (fun j ↦ d.fl.getD j false) d.rs)
          (sInv (.add d.e (.neg (.add R T)))) with
      | some r => propG d.cl r rs.2
      | none => false

lemma axCheckED_eq (e F R T : UE) :
    axCheckED (edC e) F R T = axCheckE (fListD e 1) e F R T := by
  unfold axCheckED axCheckE
  simp only [edC, nzER_eq]
  rfl

/-- The data of the context `e − L`, from a table of suspended values by `L`. -/
def edGet (tab : List (UE × Thunk ED)) (e L : UE) : ED :=
  match tab.find? (fun p ↦ decide (p.1 = L)) with
  | some p => p.2.get
  | none => edOf (.add e (.neg L))

/-- The table of the contexts `e − L` for the `L` of a list (nothing is computed before it is
looked up). -/
def edTab (e : UE) (Ks : List UE) : List (UE × Thunk ED) :=
  Ks.map fun L ↦ (L, Thunk.mk fun _ ↦ edOf (.add e (.neg L)))

lemma edGet_eq (e : UE) : ∀ (Ks : List UE) (L : UE),
    edGet (edTab e Ks) e L = edC (.add e (.neg L))
  | [], L => edOf_eq _
  | K :: Ks, L => by
    have ih := edGet_eq e Ks L
    unfold edGet edTab at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    by_cases h : K = L
    · subst h
      simp only [decide_true]
      exact edOf_eq _
    · simp only [h, decide_false]
      exact ih

/-- `rtCheckE` with the data of the context `e − L` from a table. -/
def rtCheckET (tab : List (UE × Thunk ED)) (e F R T : UE) (Ls : List (ℚ × UE)) : Bool :=
  Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    match lgUE Ls with
    | some L =>
      L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && axCheckED (edGet tab e L) F R T
    | none => false

theorem rtCheckET_eq (e : UE) (Ks : List UE) (F R T : UE) (Ls : List (ℚ × UE)) :
    rtCheckET (edTab e Ks) e F R T Ls = rtCheckE e F R T Ls := by
  unfold rtCheckET rtCheckE
  simp only [edGet_eq, axCheckED_eq]
  rfl

/-- `rtDecideP` with a table. -/
def rtDecidePT (tab : List (UE × Thunk ED)) (F : UE) (Ls : List (ℚ × UE)) (e : UE) :
    Option Bool :=
  if rtCheckET tab e F (.cst 0) (.cst 0) Ls then some true else none

lemma rtDecidePT_eq (e : UE) (Ks : List UE) (F : UE) (Ls : List (ℚ × UE)) :
    rtDecidePT (edTab e Ks) F Ls e = rtDecideP F Ls e := by
  unfold rtDecidePT rtDecideP
  rw [rtCheckET_eq]

/-- **What the proposals for `e` share**: the table of the contexts `e − L`, and (suspended)
the normalization of a radical of `e`: the node, its replacement, the normalized expression (the
checked step of `RNG.rnRun`, else `e`) and the table of its contexts. -/
structure SH where
  tab : List (UE × Thunk ED)
  pn : Thunk (Option (UE × UE × UE × List (UE × Thunk ED)))

/-- The shared data for `e`: the tables for the `L` of `K1`, and of `K2 y t` after the
normalization. -/
def shOf (e : UE) (K1 : List UE) (K2 : UE → UE → List UE) : SH :=
  ⟨edTab e K1, Thunk.mk fun _ ↦
    let d := RNG.cdOf e
    let pl := RNG.planD d e
    match RNG.stepDP pl e with
    | some (y, t, _) =>
      let e₂ := match RNG.stepP d pl e with
        | some e' => e'
        | none => e
      some (y, t, e₂, edTab e₂ (K2 y t))
    | none => none⟩

/-- `rtDecidePN` on the shared data. -/
def rtDecidePNS (sh : SH) (F : UE) (Ls : List (ℚ × UE)) : Option Bool :=
  match sh.pn.get with
  | some (y, t, e₂, tab2) =>
    rtDecidePT tab2 (UE.repl y t F) (Ls.map fun p ↦ (p.1, UE.repl y t p.2)) e₂
  | none => none

lemma rtDecidePNS_eq (e : UE) (K1 : List UE) (K2 : UE → UE → List UE) (F : UE)
    (Ls : List (ℚ × UE)) : rtDecidePNS (shOf e K1 K2) F Ls = rtDecidePN F Ls e := by
  have hpl : RNG.planD (RNG.cdOf e) e = RNG.plan e := by rw [RNG.cdOf_eq, RNG.planD_eq]
  have hsd : RNG.stepDP (RNG.plan e) e = RNG.stepD e := RNG.stepDP_eq e
  have hsp : RNG.stepP (RNG.cdOf e) (RNG.plan e) e = RNG.step e := by
    rw [RNG.cdOf_eq, RNG.stepP_eq]
  unfold rtDecidePNS rtDecidePN shOf
  show (match (match RNG.stepDP (RNG.planD (RNG.cdOf e) e) e with
      | some (y, t, _) =>
        some (y, t, (match RNG.stepP (RNG.cdOf e) (RNG.planD (RNG.cdOf e) e) e with
          | some e' => e'
          | none => e), edTab (match RNG.stepP (RNG.cdOf e) (RNG.planD (RNG.cdOf e) e) e with
          | some e' => e'
          | none => e) (K2 y t))
      | none => none) with
    | some (y, t, e₂, tab2) =>
      rtDecidePT tab2 (UE.repl y t F) (Ls.map fun (p : ℚ × UE) ↦ (p.1, UE.repl y t p.2)) e₂
    | none => none) = _
  rw [hpl, hsd, hsp]
  cases RNG.stepD e with
  | none => rfl
  | some q =>
    obtain ⟨y, t, e'⟩ := q
    simp only [RNG.rnRun]
    cases RNG.step e with
    | none => exact rtDecidePT_eq _ _ _ _
    | some e₂ => exact rtDecidePT_eq _ _ _ _

/-- `rtDecidePR` on the shared data. -/
def rtDecidePRS (sh : SH) (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  (rtDecidePT sh.tab F Ls e).orElse fun _ ↦ rtDecidePNS sh F Ls

theorem rtDecidePRS_eq (e : UE) (K1 : List UE) (K2 : UE → UE → List UE) (F : UE)
    (Ls : List (ℚ × UE)) : rtDecidePRS (shOf e K1 K2) F Ls e = rtDecidePR F Ls e := by
  unfold rtDecidePRS rtDecidePR
  rw [rtDecidePNS_eq]
  show (rtDecidePT (edTab e K1) F Ls e).orElse _ = _
  rw [rtDecidePT_eq]

/-- **`rtDecidePR` with the data of each context computed once** (compiled code,
`rtDecidePR_eq_rtDecidePRF`). -/
def rtDecidePRF (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  rtDecidePRS (shOf e [] fun _ _ ↦ []) F Ls e

@[csimp] theorem rtDecidePR_eq_rtDecidePRF : @rtDecidePR = @rtDecidePRF := by
  funext F Ls e
  exact (rtDecidePRS_eq e _ _ F Ls).symm

/-- **`rtDecideE` with the data of each context computed once** for all the proposals of
`RTS.cands` (compiled code, `rtDecideE_eq_rtDecideEF`). -/
def rtDecideEF (e : UE) : Option Bool :=
  let cs := RTS.cands e
  if cs.isEmpty then none
  else
    let tab := edTab e (cs.filterMap fun p ↦ lgUE p.2.2.2).eraseDups
    if cs.any (fun p ↦ rtCheckET tab e p.1 p.2.1 p.2.2.1 p.2.2.2) then some true else none

@[csimp] theorem rtDecideE_eq_rtDecideEF : @rtDecideE = @rtDecideEF := by
  funext e
  unfold rtDecideE rtDecideEF
  simp only [rtCheckET_eq]

end RTX

namespace EP211

open UE RTX

/-- `epDecideL` on the shared data. -/
def epDecideLS (sh : SH) (cs : List (UE × UE × List (ℚ × UE))) (e : UE) : Option Bool :=
  (cs.take 8).findSome? fun p ↦
    if p.2.1 = .cst 0 then rtDecidePRS sh p.1 p.2.2 e
    else if rtCheckET sh.tab e p.1 p.2.1 (.cst 0) p.2.2 then some true else none

theorem epDecideLS_eq (e : UE) (K1 : List UE) (K2 : UE → UE → List UE)
    (cs : List (UE × UE × List (ℚ × UE))) :
    epDecideLS (shOf e K1 K2) cs e = epDecideL cs e := by
  unfold epDecideLS epDecideL
  simp only [rtDecidePRS_eq]
  show ((cs.take 8).findSome? fun p ↦
    if p.2.1 = .cst 0 then rtDecidePR p.1 p.2.2 e
    else if rtCheckET (edTab e K1) e p.1 p.2.1 (.cst 0) p.2.2 then some true else none) = _
  simp only [rtCheckET_eq]

/-- The shared data for a list of proposals for `e`: the contexts `e − L` of their logarithmic
parts, and of the same parts after the normalization of a radical. -/
def shCs (cs : List (UE × UE × List (ℚ × UE))) (e : UE) : SH :=
  shOf e (cs.filterMap fun p ↦ lgUE p.2.2).eraseDups fun y t ↦
    (cs.filterMap fun p ↦ lgUE (p.2.2.map fun q ↦ (q.1, UE.repl y t q.2))).eraseDups

/-- **`epDecideL` with the data shared by its proposals computed once** (compiled code,
`epDecideL_eq_epDecideLF`). -/
def epDecideLF (cs : List (UE × UE × List (ℚ × UE))) (e : UE) : Option Bool :=
  epDecideLS (shCs (cs.take 8) e) cs e

@[csimp] theorem epDecideL_eq_epDecideLF : @epDecideL = @epDecideLF := by
  funext cs e
  exact (epDecideLS_eq e _ _ cs).symm

/-- **The first proposal accepted**, each tried alone (`epDecideL [c]`), with the decision: the
loop of `a211ExactText`. -/
def epFirst (cs : List (UE × UE × List (ℚ × UE))) (e : UE) :
    Option ((UE × UE × List (ℚ × UE)) × Bool) :=
  cs.findSome? fun c ↦ (epDecideL [c] e).map fun b ↦ (c, b)

/-- `epFirst` with the data shared by the proposals computed once (compiled code,
`epFirst_eq_epFirstF`). -/
def epFirstF (cs : List (UE × UE × List (ℚ × UE))) (e : UE) :
    Option ((UE × UE × List (ℚ × UE)) × Bool) :=
  let sh := shCs cs e
  cs.findSome? fun c ↦ (epDecideLS sh [c] e).map fun b ↦ (c, b)

@[csimp] theorem epFirst_eq_epFirstF : @epFirst = @epFirstF := by
  funext cs e
  unfold epFirst epFirstF
  simp only [shCs, epDecideLS_eq]

end EP211

end Uni
