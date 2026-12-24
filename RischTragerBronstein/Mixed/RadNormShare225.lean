import RischTragerBronstein.Mixed.UnifiedTrigRadEx

/-!
# (a225) `rxDecide` without recomputation (compiled code, speed only)

`TRX.rxDecide` (exact derivatives over radicals of rational expressions: the proposals of
`rxCands`, carried through up to three normalizations of radicals, checked by `ckC`) computed
the same data many times:

* `RNG.plan e` evaluates `AX.fList (ctx e) 2` (the atoms known nonzero: two rounds of normal
  forms with one level of elimination) once per root of `e`; `RNG.step e` evaluates the plan
  again and passes `fun j ↦ (AX.fList (ctx e) 2).getD j false`, a closure that computes the list
  at every look-up; `rnTr 3 e` runs the three plans, and each of the two `rnIter 3 (ckList cs) e`
  runs them again with their checks; `fl2 c` evaluates `fList c 2` for every atom;
* `AX.clE e`, `AX.smE e f`, `AX.nzRoot e f` compute `AX.radsOf e` (a normal form of every
  radicand) at every call of `AX.nzT`, that is at every inversion of every normal form.

Here the same functions take that data as arguments (`AX.nzTR`, `AX.fListR`, `RNG.CD`,
`RNG.planD`, `RNG.stepP`, `TRX.rnTE`, `TRX.ckCD`), each proved equal to the original, and
`TRX.rxDecideF = TRX.rxDecide` (`rxDecideF_eq`). `trxH_eq_trxHF`, `trxS_eq_trxSF`,
`trxU_eq_trxUF` (`csimp`) make them the compiled code of `trxH`, `trxS`, `trxU` in the modules
that import this file. Nothing is decided differently: these are equalities of functions.
-/

set_option linter.unusedSectionVars false

namespace Uni

namespace AX

open LD

/-- `nzRoot` with the reduction and the radicals given. -/
def nzRootR (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (f : ℕ → Bool) (P : Pol) : Bool :=
  decide (P.length ≤ 24) && rs.any fun t ↦
    decide (t.2.1 = 2) && P.any (fun u ↦ decide (u.1.getD t.1 0 ≠ 0)) &&
      match splitY t.1 P with
      | some (Ap, Bp) =>
        let W := cl (pmul Bp Bp ++ pneg (pmul (pmul Ap Ap) t.2.2))
        EX.pxNZ W || contentNZ f W
      | none => false

/-- `nzB` with the reduction and the radicals given. -/
def nzBR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (f : ℕ → Bool) (P : Pol) : Bool :=
  (match P with
    | [(m, c)] => decide (c ≠ 0) && nzM f m
    | _ => false) || contentNZ f P || exNZ e P || nzLin e P || nzRootR cl rs f P

lemma nzBR_eq (e : UE) (f : ℕ → Bool) (P : Pol) :
    nzBR e (clE e) (radsOf e) f P = nzB e f P := rfl

/-- `nzT` with the reduction, the radicals and the simplification given. -/
def nzTR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (sm : EX.NF → EX.NF)
    (f : ℕ → Bool) : ℕ → Pol → Bool
  | 0, P => nzBR e cl rs f (cl P)
  | k + 1, P =>
    nzBR e cl rs f (cl P) ||
      (match dUE (RN.polUE (UE.x :: e.nodes) (splitC f (cl P))) with
        | none => false
        | some d => (kls e (splitC f (cl P))).any fun KL ↦
            match nf4 (UE.x :: e.nodes) f cl (nzTR e cl rs sm f k) sm
                (.add (.mul KL.1 d)
                  (.mul KL.2 (RN.polUE (UE.x :: e.nodes) (splitC f (cl P))))) with
            | some r => nzTR e cl rs sm f k r.1
            | none => false)

theorem nzTR_eq (e : UE) (f : ℕ → Bool) :
    ∀ k, nzTR e (clE e) (radsOf e) (smE e f) f k = nzT e f k
  | 0 => by
    funext P
    simp only [nzTR, nzT, nzBR_eq]
  | k + 1 => by
    funext P
    simp only [nzTR, nzT, nzBR_eq, nzTR_eq e f k]
    rfl

/-- `nzT` for the atoms `fl`, the data of the context given. -/
abbrev nzK (c : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (fl : List Bool) (k : ℕ) :
    Pol → Bool :=
  nzTR c cl rs (smG cl (fun j ↦ fl.getD j false) rs) (fun j ↦ fl.getD j false) k

lemma nzK_eq (c : UE) (fl : List Bool) (k : ℕ) :
    nzK c (clE c) (radsOf c) fl k = nzT c (fun j ↦ fl.getD j false) k :=
  nzTR_eq c _ k

lemma nzTR_eq' (c : UE) (f : ℕ → Bool) (k : ℕ) :
    nzTR c (clE c) (radsOf c) (smG (clE c) f (radsOf c)) f k = nzT c f k :=
  nzTR_eq c f k

/-- `atomNZ` with the reduction and the radicals given. -/
def atomNZR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (f : ℕ → Bool) (u : UE) :
    Bool :=
  logCst u ||
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: e.nodes) f cl (nzTR e cl rs (smG cl f rs) f 1) (smG cl f rs) a with
      | some r => nzTR e cl rs (smG cl f rs) f 1 r.1
      | none => false
  | .log _ | .atan _ =>
      match dUE u with
      | some d =>
        match nf4 (UE.x :: e.nodes) f cl (nzTR e cl rs (smG cl f rs) f 1) (smG cl f rs) d with
        | some r => nzTR e cl rs (smG cl f rs) f 1 r.1
        | none => false
      | none => false
  | _ => false

lemma atomNZR_eq (e : UE) (f : ℕ → Bool) (u : UE) :
    atomNZR e (clE e) (radsOf e) f u = atomNZ e f u := by
  have h := nzTR_eq e f 1
  have hs : smG (clE e) f (radsOf e) = smE e f := rfl
  unfold atomNZR atomNZ
  rw [hs, h]
  rfl

/-- `fRound` with the reduction and the radicals given. -/
def fRoundR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) (fl : List Bool) : List Bool :=
  (List.range (e.nodes.length + 1)).map fun i ↦
    fl.getD i false || nzA (UE.x :: e.nodes) i ||
      atomNZR e cl rs (fun j ↦ fl.getD j false) ((UE.x :: e.nodes).getD i (.cst 0))

/-- `fList` with the reduction and the radicals given. -/
def fListR (e : UE) (cl : Pol → Pol) (rs : List (ℕ × ℕ × Pol)) : ℕ → List Bool
  | 0 => []
  | k + 1 => fRoundR e cl rs (fListR e cl rs k)

theorem fListR_eq (e : UE) : ∀ k, fListR e (clE e) (radsOf e) k = fList e k
  | 0 => rfl
  | k + 1 => by
    simp only [fListR, fList, fRoundR, fRound, fListR_eq e k, atomNZR_eq]

end AX

namespace RNG

open UE LD

/-- **The data of a context**, computed once: the context `c`, its reduction, its radicals, its
atoms known nonzero. -/
structure CD where
  c : UE
  cl : Pol → Pol
  rs : List (ℕ × ℕ × Pol)
  fl : List Bool

/-- The data of the context of `e`. -/
def cdOf (e : UE) : CD :=
  let c := ctx e
  let cl := AX.clE c
  let rs := AX.radsOf c
  ⟨c, cl, rs, AX.fListR c cl rs 2⟩

/-- The data of the context `c`, as the original functions compute it. -/
def cdC (c : UE) : CD := ⟨c, AX.clE c, AX.radsOf c, AX.fList c 2⟩

lemma cdOf_eq (e : UE) : cdOf e = cdC (ctx e) := by
  simp only [cdOf, cdC, AX.fListR_eq]

/-- `List.findSome?` with one evaluation per distinct element (`seen`: those that gave `none`). -/
def findSomeM {β : Type} (g : UE → Option β) : List UE → List UE → Option β
  | _, [] => none
  | seen, y :: l =>
    if y ∈ seen then findSomeM g seen l
    else
      match g y with
      | some b => some b
      | none => findSomeM g (y :: seen) l

lemma findSomeM_eq {β : Type} (g : UE → Option β) :
    ∀ (l seen : List UE), (∀ s ∈ seen, g s = none) → findSomeM g seen l = l.findSome? g
  | [], _, _ => rfl
  | y :: l, seen, hs => by
    unfold findSomeM
    rw [List.findSome?_cons]
    split_ifs with hy
    · rw [hs y hy]
      exact findSomeM_eq g l seen hs
    · cases hg : g y with
      | some b => rfl
      | none =>
        refine findSomeM_eq g l (y :: seen) fun s hs' ↦ ?_
        rcases List.mem_cons.mp hs' with rfl | h
        · exact hg
        · exact hs s h

/-- `plan` with the data of the context given, one normal form per distinct root (`UE.nodes`
lists the occurrences). -/
def planD (d : CD) (e : UE) : Option (ℕ × UE × Pol × List ℕ × Pol) :=
  findSomeM (fun y ↦
    match y with
    | .root n a =>
      if n < 2 then none else
      match AX.nf4 (UE.x :: d.c.nodes) (fun j ↦ d.fl.getD j false) d.cl
          (AX.nzK d.c d.cl d.rs d.fl 1) (AX.smG d.cl (fun j ↦ d.fl.getD j false) d.rs) a with
      | some (P, M, Q) => if M = [] ∧ Q = EX.pone then none else some (n, a, P, M, Q)
      | none => none
    | _ => none) [] e.nodes

lemma planD_eq (e : UE) : planD (cdC (ctx e)) e = plan e := by
  have h := AX.nzK_eq (ctx e) (AX.fList (ctx e) 2) 1
  unfold planD plan
  rw [findSomeM_eq _ _ _ (fun _ hs ↦ by cases hs)]
  simp only [cdC]
  rw [h]
  rfl

/-- `stepD` with the plan given. -/
def stepDP (pl : Option (ℕ × UE × Pol × List ℕ × Pol)) (e : UE) : Option (UE × UE × UE) :=
  match pl with
  | some (n, a, P, M, Q) =>
    let t : UE := .mul (newY e n P M Q) (.inv (denU e n M Q))
    some (.root n a, t, repl (.root n a) t (e₁ e (newY e n P M Q)))
  | none => none

lemma stepDP_eq (e : UE) : stepDP (plan e) e = stepD e := by
  unfold stepDP stepD
  rfl

/-- `step` with the plan and the data of the context given. -/
def stepP (d : CD) (pl : Option (ℕ × UE × Pol × List ℕ × Pol)) (e : UE) : Option UE :=
  match pl with
  | some (n, a, P, M, Q) =>
    let y' := newY e n P M Q
    let D := denU e n M Q
    let t : UE := .mul y' (.inv D)
    let f₁ := e₁ e y'
    let f₂ := repl (.root n a) t f₁
    if ctxOK e && idOK n M Q &&
        AX.nzK d.c d.cl d.rs d.fl 1 (ghOf n M Q).1 &&
        decide (y' ∉ e.nodes) &&
        (polUE (cA e) P).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        (polUE (cA e) (ghOf n M Q).2).nodes.all (fun s ↦ decide (s ∈ e.nodes)) &&
        D.nodes.all (fun s ↦ decide (s ∈ e.nodes)) && replOK (.root n a) t f₂ f₁ then
      some f₂
    else none
  | none => none

lemma stepP_eq (e : UE) : stepP (cdC (ctx e)) (plan e) e = step e := by
  unfold stepP step
  simp only [cdC, AX.nzK, AX.nzTR_eq']
  rfl

/-- A normalization that passes its checks is the one of `stepD`. -/
lemma step_stepD (e e' : UE) (h : step e = some e') :
    ∃ r t, stepD e = some (r, t, e') := by
  unfold step at h
  unfold stepD
  split at h
  · next n a P M Q hp =>
    dsimp only at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact ⟨_, _, rfl⟩
  · cases h

lemma stepD_none (e : UE) (h : stepD e = none) : step e = none := by
  unfold stepD at h
  unfold step
  split at h
  · cases h
  · rfl

/-- **The expression after up to `k` normalizations** (those whose checks pass). -/
def rnEnd : ℕ → UE → UE
  | 0, e => e
  | k + 1, e =>
    match step e with
    | some e' => rnEnd k e'
    | none => e

/-- `rnIter k D` is `D` on the normalized expression. -/
theorem rnIter_eq (D : UE → Option Bool) : ∀ (k : ℕ) (e : UE), rnIter k D e = D (rnEnd k e)
  | 0, _ => rfl
  | k + 1, e => by
    have stuck : ∀ (j : ℕ), step e = none → rnIter j D e = D e := by
      intro j hs
      induction j with
      | zero => rfl
      | succ j ih => simp only [rnIter, rnRun, hs, ih]
    simp only [rnIter, rnRun, rnEnd]
    cases hs : step e with
    | some e' => simp only [rnIter_eq D k e']
    | none => simp only [stuck k hs]

end RNG

namespace TRX

open UE LD AX RX

/-- `rootNZ2` with the data of the context given. -/
def rootNZ2R (d : RNG.CD) (u : UE) : Bool :=
  match u with
  | .root n a => decide (0 < n) &&
      match nf4 (UE.x :: d.c.nodes) (fun j ↦ d.fl.getD j false) d.cl
          (nzK d.c d.cl d.rs d.fl 1) (smG d.cl (fun j ↦ d.fl.getD j false) d.rs) a with
      | some r => nzK d.c d.cl d.rs d.fl 2 r.1
      | none => false
  | _ => false

lemma rootNZ2R_eq (c : UE) (u : UE) : rootNZ2R (RNG.cdC c) u = rootNZ2 c (fList c 2) u := by
  have h1 := nzK_eq c (fList c 2) 1
  have h2 := nzK_eq c (fList c 2) 2
  unfold rootNZ2R rootNZ2
  simp only [RNG.cdC]
  rw [h1, h2]
  rfl

/-- `fl2` with the data of the context given. -/
def fl2D (d : RNG.CD) : List Bool :=
  (List.range (d.c.nodes.length + 1)).map fun i ↦
    d.fl.getD i false || rootNZ2R d ((UE.x :: d.c.nodes).getD i (.cst 0))

lemma fl2D_eq (c : UE) : fl2D (RNG.cdC c) = fl2 c := by
  unfold fl2D fl2
  simp only [rootNZ2R_eq]
  rfl

/-- `ckC` with the data of the context given. -/
def ckCD (d : RNG.CD) (fl : List Bool) (g F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ d.c.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ d.c.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ d.c.nodes)) && LD.ldSum (UE.x :: d.c.nodes) R && atSum T &&
    match dnf (UE.x :: d.c.nodes) (fun j ↦ fl.getD j false) d.cl
        (nzK d.c d.cl d.rs fl 2) (smG d.cl (fun j ↦ fl.getD j false) d.rs) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: d.c.nodes) (fun j ↦ fl.getD j false) d.cl
          (nzK d.c d.cl d.rs fl 2) (smG d.cl (fun j ↦ fl.getD j false) d.rs)
          (sInv (.add g (.neg (.add R T)))) with
      | some r => propG d.cl r rs.2
      | none => false

lemma ckCD_eq (c : UE) (fl : List Bool) (g F R T : UE) :
    ckCD (RNG.cdC c) fl g F R T = ckC fl c g F R T := by
  have h2 := nzK_eq c fl 2
  unfold ckCD ckC
  simp only [RNG.cdC]
  rw [h2]
  rfl

/-- `ckList` with the data of the context of `g` and its atoms known nonzero suspended (computed
at most once, and only when there is a proposal). -/
def ckListD (t : Thunk (RNG.CD × List Bool)) (cs : List (UE × UE × UE)) (g : UE) : Option Bool :=
  if RNG.ctxOK g && !cs.isEmpty &&
      cs.any (fun p ↦ ckCD t.get.1 t.get.2 g p.1 p.2.1 p.2.2) then
    some true
  else none

lemma ckListD_eq (t : Thunk (RNG.CD × List Bool)) (g : UE)
    (ht : t.get = (RNG.cdC (RNG.ctx g), fl2 (RNG.ctx g))) (cs : List (UE × UE × UE)) :
    ckListD t cs g = ckList cs g := by
  unfold ckListD ckList
  rw [ht]
  simp only [ckCD_eq]
  cases cs with
  | nil => simp
  | cons p cs => simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true]

/-- `rnTr` with the data of each context computed once. -/
def rnTrS : ℕ → UE → List (UE × UE)
  | 0, _ => []
  | k + 1, e =>
    match RNG.stepDP (RNG.planD (RNG.cdOf e) e) e with
    | some (r, t, e') => (r, t) :: rnTrS k e'
    | none => []

lemma rnTrS_eq : ∀ (k : ℕ) (e : UE), rnTrS k e = rnTr k e
  | 0, _ => rfl
  | k + 1, e => by
    simp only [rnTrS, rnTr, RNG.cdOf_eq, RNG.planD_eq, RNG.stepDP_eq]
    cases RNG.stepD e with
    | none => rfl
    | some p => simp only [rnTrS_eq k]

/-- **The replacements of `rnTr k e`, the expression of `RNG.rnEnd k e`, and the data of its
context when it was computed on the way**: one plan and one list of the atoms known nonzero per
normalization, for both. -/
def rnTE : ℕ → UE → List (UE × UE) × UE × Option RNG.CD
  | 0, e => ([], e, none)
  | k + 1, e =>
    let d := RNG.cdOf e
    let pl := RNG.planD d e
    match RNG.stepDP pl e with
    | none => ([], e, some d)
    | some (r, t, e') =>
      match RNG.stepP d pl e with
      | some _ =>
        let p := rnTE k e'
        ((r, t) :: p.1, p.2)
      | none => ((r, t) :: rnTrS k e', e, some d)

theorem rnTE_spec : ∀ (k : ℕ) (e : UE),
    (rnTE k e).1 = rnTr k e ∧ (rnTE k e).2.1 = RNG.rnEnd k e ∧
      ∀ d, (rnTE k e).2.2 = some d → d = RNG.cdC (RNG.ctx (RNG.rnEnd k e))
  | 0, e => ⟨rfl, rfl, fun d h ↦ by cases h⟩
  | k + 1, e => by
    have hpl : RNG.planD (RNG.cdOf e) e = RNG.plan e := by rw [RNG.cdOf_eq, RNG.planD_eq]
    have hsd : RNG.stepDP (RNG.plan e) e = RNG.stepD e := RNG.stepDP_eq e
    have hsp : RNG.stepP (RNG.cdOf e) (RNG.plan e) e = RNG.step e := by
      rw [RNG.cdOf_eq, RNG.stepP_eq]
    have hcd : ∀ d, some (RNG.cdOf e) = some d → d = RNG.cdC (RNG.ctx e) := fun d h ↦ by
      rw [← Option.some.inj h, RNG.cdOf_eq]
    cases hD : RNG.stepD e with
    | none =>
      have hs := RNG.stepD_none e hD
      simp only [rnTE, rnTr, RNG.rnEnd, hpl, hsd, hsp, hD, hs]
      exact ⟨by trivial, by trivial, hcd⟩
    | some p =>
      obtain ⟨r, t, e'⟩ := p
      cases hs : RNG.step e with
      | none =>
        simp only [rnTE, rnTr, RNG.rnEnd, hpl, hsd, hsp, hD, hs, rnTrS_eq]
        exact ⟨by trivial, by trivial, hcd⟩
      | some e'' =>
        obtain ⟨r', t', hD'⟩ := RNG.step_stepD e e'' hs
        rw [hD] at hD'
        obtain ⟨-, -, rfl⟩ : r = r' ∧ t = t' ∧ e' = e'' := by
          simpa using hD'
        obtain ⟨h1, h2, h3⟩ := rnTE_spec k e'
        simp only [rnTE, rnTr, RNG.rnEnd, hpl, hsd, hsp, hD, hs]
        exact ⟨by rw [h1], h2, h3⟩

/-- **`rxDecide` with the plans, the atoms known nonzero and the radicals of each context
computed once** (`rxDecideF_eq`). -/
def rxDecideF (e : UE) : Option Bool :=
  if 5 < e.nodes.eraseDups.length || 80 < e.nodes.length then none else
  let p := rnTE 3 e
  let t : Thunk (RNG.CD × List Bool) := Thunk.mk fun _ ↦
    let d := match p.2.2 with
      | some d => d
      | none => RNG.cdOf p.2.1
    (d, fl2D d)
  let c₁ := (rxCands e).map fun q ↦ (mapTr p.1 q.1, mapTr p.1 q.2.1, mapTr p.1 q.2.2)
  (ckListD t c₁ p.2.1).orElse fun _ ↦
    let c₂ := (AXS.cands e).map fun q ↦ (mapTr p.1 q.1, mapTr p.1 q.2.1, mapTr p.1 q.2.2)
    ckListD t c₂ p.2.1

theorem rxDecideF_eq : rxDecideF = rxDecide := by
  funext e
  unfold rxDecideF rxDecide
  obtain ⟨h1, h2, h3⟩ := rnTE_spec 3 e
  split_ifs
  · rfl
  · have ht : (Thunk.mk fun _ ↦
          ((match (rnTE 3 e).2.2 with
            | some d => d
            | none => RNG.cdOf (rnTE 3 e).2.1),
            fl2D (match (rnTE 3 e).2.2 with
            | some d => d
            | none => RNG.cdOf (rnTE 3 e).2.1)) : Thunk (RNG.CD × List Bool)).get =
        (RNG.cdC (RNG.ctx (rnTE 3 e).2.1), fl2 (RNG.ctx (rnTE 3 e).2.1)) := by
      show ((match (rnTE 3 e).2.2 with
            | some d => d
            | none => RNG.cdOf (rnTE 3 e).2.1),
            fl2D (match (rnTE 3 e).2.2 with
            | some d => d
            | none => RNG.cdOf (rnTE 3 e).2.1)) = _
      have hd : (match (rnTE 3 e).2.2 with
            | some d => d
            | none => RNG.cdOf (rnTE 3 e).2.1) = RNG.cdC (RNG.ctx (rnTE 3 e).2.1) := by
        cases h : (rnTE 3 e).2.2 with
        | some d => rw [h2]; exact h3 d h
        | none => exact RNG.cdOf_eq _
      rw [hd, fl2D_eq]
    simp only [ckListD_eq _ _ ht]
    simp only [RNG.rnIter_eq, h1, h2]

/-- `trxH`, `trxS`, `trxU` on `rxDecideF`. -/
def trxHF (e : TE) : Option Bool := hDecideG rxDecideF e

def trxSF (k : SubK) (e : TE) : Option Bool := subT trxHF k e

def trxUF (b : UE) (e : UT) : Option Bool := runTrigG rxDecideF b e

@[csimp] theorem trxH_eq_trxHF : @trxH = @trxHF := by
  funext e
  rw [trxH, trxHF, rxDecideF_eq]

@[csimp] theorem trxS_eq_trxSF : @trxS = @trxSF := by
  funext k e
  rw [trxS, trxSF, trxH_eq_trxHF]

@[csimp] theorem trxU_eq_trxUF : @trxU = @trxUF := by
  funext b e
  rw [trxU, trxUF, rxDecideF_eq]

end TRX

end Uni
