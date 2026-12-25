import RischTragerBronstein.Mixed.NestAnti221
import RischTragerBronstein.Mixed.NestFlagsShare225

/-!
# (a243) The identity check of `nestXCert` without recomputation (compiled code, speed only)

`NE.idCheckA L f F` (the check `f = q F` of `findSX`: substitutions, rewritings and exact
derivatives with a remainder) passes the flags `NE.flagsA L` and the table `NE.flTm L` to the
normal forms as functions. Both are tables (`NE.memo`), but each is a definition that *returns*
a function: in the compiled code every look-up builds the tables again — for `flagsA` a nonzero
test of a derivative (`nzgBA`: a normal form) for every trigonometric atom, logarithm and
arctangent, and a normal form of the radicand of every root — and the normal forms look a flag
up for every factor of every monomial that they invert. (The same trap as in `NE.idCheck`,
removed by a225 in `NestFlagsShare225`; a225 left this one.)

Here the tables are values (`NE.idCheckAP`): built once per check; the atoms, the base flags
and the relations once for all the checks of one node of the search (`NE.findSXF`).
`findSXF_eq` proves the search equal to `NE.findSX`; `nestXCert_eq_nestXCertF` and
`nestXCertN_eq_nestXCertNF` (`csimp`) make it the compiled code of `nestXCert`, `nestXCertN` in
the modules that import this file. The same for the search of a221 (`NE.idCheckQ`, which
returns the ratio `q`; `NE.exFindQF`, `nestQCert_eq_nestQCertF`). Nothing is decided
differently: these are equalities of functions.
-/

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace NE

/-- `nzgBA` with the atoms, the base flags, the relations and the nonzero test given. -/
def nzgBAP (L : List NE) (A : List UE) (f0 : ℕ → Bool) (rl : LD.Rel) (nzp0 : LD.Pol → Bool)
    (g : NE) : Bool :=
  g.nodes.all (fun s ↦ decide (s ∈ cl L)) && ok g &&
    match dNE g with
    | some dg => ok dg &&
      match EX.nf3 A f0 rl nzp0 (enc dg) with
      | some r => nzPol f0 rl nzp0 r.1 || nzMX f0 r.1
      | none => false
    | none => false

lemma nzgBAP_eq (L : List NE) (g : NE) :
    nzgBAP L (atoms L) (fl0 L) (rlN L) (nzPf (atoms L) (fl0 L) (rlN L)) g = nzgBA L g := rfl

/-- `flT` with the data given. -/
def flTP (L : List NE) (A : List UE) (f0 : ℕ → Bool) (rl : LD.Rel) (nzp0 : LD.Pol → Bool) :
    UE → Bool
  | .root 0 (.add (.cst _) a) => nzgBAP L A f0 rl nzp0 (dec a)
  | .log a => nzgBAP L A f0 rl nzp0 (dec a)
  | .atan a => nzgBAP L A f0 rl nzp0 (dec a)
  | _ => false

lemma flTP_eq (L : List NE) :
    flTP L (atoms L) (fl0 L) (rlN L) (nzPf (atoms L) (fl0 L) (rlN L)) = flT L := by
  funext u
  unfold flTP flT
  simp only [nzgBAP_eq]
  rfl

/-- **`idCheckA` with the atoms, the base flags and the relations given**; the tables of the
flags are values. -/
def idCheckAP (L : List NE) (A : List UE) (f0 : ℕ → Bool) (rl : LD.Rel) (f F : NE) : Bool :=
  let nzp0 := nzPfT A f0 rl
  let tT := (List.range A.length).map fun j ↦ flTP L A f0 rl nzp0 (A.getD j (.cst 0))
  let tz : ℕ → Bool := fun i ↦ tT.getD i false
  let t1 := (List.range A.length).map fun i ↦ f0 i || flTP L A f0 rl nzp0 (A.getD i (.cst 0))
  let f1 : ℕ → Bool := fun i ↦ t1.getD i false
  let nzp1 := nzPfT A f1 rl
  let t2 := (List.range A.length).map fun i ↦ f1 i || flRP A f1 rl nzp1 (A.getD i (.cst 0))
  let fl : ℕ → Bool := fun i ↦ t2.getD i false
  let nzP := nzPA A fl rl tz (logN A fl rl) (EX.atanN A fl rl A)
  ok f && ok F &&
    match EX.nf3 A fl rl nzP (enc f), EX.nf3 A fl rl nzP (enc F) with
    | some r, some s => EX.prop3 rl r s ||
        (decide (r.1.length * (s.2.2.length + 1) + s.1.length * (r.2.2.length + 1) ≤ 120) &&
          propRA rl (radL A fl rl) r s)
    | _, _ => false

lemma idCheckAP_eq (L : List NE) (f F : NE) :
    idCheckAP L (atoms L) (fl0 L) (rlN L) f F = idCheckA L f F := by
  unfold idCheckAP idCheckA flagsA flagsA1 flTm memo
  simp only [nzPfT_eq, flRP_eq, flTP_eq]
  rfl

/-- `subOKA` with the data of `f.nodes.eraseDups` given. -/
def subOKAP (b : List UE × (ℕ → Bool) × LD.Rel) (f g H : NE) : Bool :=
  match dNE g with
  | some dg =>
    ((subst g H).nodes.all fun s ↦ decide (s ∈ cl f.nodes)) &&
      (g.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
      idCheckAP f.nodes.eraseDups b.1 b.2.1 b.2.2 f (.mul (subst g H) dg)
  | none => false

lemma subOKAP_eq (f g H : NE) : subOKAP (baseOf f.nodes.eraseDups) f g H = subOKA f g H := by
  unfold subOKAP subOKA
  simp only [baseOf_eq, idCheckAP_eq]
  rfl

/-- `eqOKA` with the data of `f.nodes.eraseDups` given. -/
def eqOKAP (b : List UE × (ℕ → Bool) × LD.Rel) (f f' : NE) : Bool :=
  (f'.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
    idCheckAP f.nodes.eraseDups b.1 b.2.1 b.2.2 f f'

lemma eqOKAP_eq (f f' : NE) : eqOKAP (baseOf f.nodes.eraseDups) f f' = eqOKA f f' := by
  unfold eqOKAP eqOKA
  simp only [baseOf_eq, idCheckAP_eq]

/-- `exROK` with the data of `f.nodes.eraseDups` given. -/
def exROKP (b : List UE × (ℕ → Bool) × LD.Rel) (f F R : NE) : Bool :=
  match dNE F with
  | some dF =>
    (F.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) &&
      (R.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
      idCheckAP f.nodes.eraseDups b.1 b.2.1 b.2.2 (.add f (.neg R)) dF
  | none => false

lemma exROKP_eq (f F R : NE) : exROKP (baseOf f.nodes.eraseDups) f F R = exROK f F R := by
  unfold exROKP exROK
  simp only [baseOf_eq, idCheckAP_eq]
  rfl

/-- `exStep` with the data of `f.nodes.eraseDups` suspended. -/
def exStepP (bs : Thunk (List UE × (ℕ → Bool) × LD.Rel)) (r : NE → Option SX) (f : NE) :
    Option SX :=
  (exCands f).findSome? fun FR ↦
    if exROKP bs.get f FR.1 FR.2 then
      if FR.2 = .cst 0 then some (.ex FR.1 FR.2 none) else (r FR.2).map fun c ↦ .ex FR.1 FR.2 (some c)
    else none

lemma exStepP_eq (r : NE → Option SX) (f : NE) :
    exStepP (Thunk.mk fun _ ↦ baseOf f.nodes.eraseDups) r f = exStep r f := by
  unfold exStepP exStep
  simp only [thunk_get, exROKP_eq]

variable (D DT : UE → Option Bool)

/-- **`findSX` with the tables of each node of the search computed once** (`findSXF_eq`). -/
def findSXF : ℕ → Bool → NE → Option SX
  | 0, _, _ => none
  | n + 1, top, f =>
    match (if !top && baseUOK D f then some SX.baseU else none) with
    | some c => some c
    | none =>
    match (if top then none else
        (trigArg f).bind fun b ↦ if baseTOK DT b f then some (SX.baseT b) else none) with
    | some c => some c
    | none =>
    let bs : Thunk (List UE × (ℕ → Bool) × LD.Rel) :=
      Thunk.mk fun _ ↦ baseOf f.nodes.eraseDups
    match exStepP bs (findSXF n false) f with
    | some c => some c
    | none =>
    match splitSX (findSXF n false) f with
    | some c => some c
    | none =>
    match (cands f).findSome? fun g ↦ (hCands f g).findSome? fun H ↦
        if numSub f g H && subOKAP bs.get f g H then (findSXF n false H).map (SX.sub g H)
        else none with
    | some c => some c
    | none => (if top then distrib f else []).findSome? fun f' ↦
        if !numBad f f' && eqOKAP bs.get f f' then (findSXF n false f').map (SX.eq f') else none

theorem findSXF_eq : ∀ (n : ℕ) (top : Bool) (f : NE), findSXF D DT n top f = findSX D DT n top f
  | 0, _, _ => rfl
  | n + 1, top, f => by
    have ih : findSXF D DT n false = findSX D DT n false := by
      funext f'
      exact findSXF_eq n false f'
    unfold findSXF findSX
    simp only [ih, thunk_get, subOKAP_eq, eqOKAP_eq, exStepP_eq]
    rfl

/-! ### The search of a221 (`nestQCert`: the exact derivatives without remainder, with `q`) -/

section Q

open LD

/-- **`idCheckQ` with the atoms, the base flags and the relations given**; the tables of the
flags are values. -/
def idCheckQP (L : List NE) (A : List UE) (f0 : ℕ → Bool) (rl : LD.Rel) (f F : NE) : Option ℚ :=
  let nzp0 := nzPfT A f0 rl
  let tT := (List.range A.length).map fun j ↦ flTP L A f0 rl nzp0 (A.getD j (.cst 0))
  let tz : ℕ → Bool := fun i ↦ tT.getD i false
  let t1 := (List.range A.length).map fun i ↦ f0 i || flTP L A f0 rl nzp0 (A.getD i (.cst 0))
  let f1 : ℕ → Bool := fun i ↦ t1.getD i false
  let nzp1 := nzPfT A f1 rl
  let t2 := (List.range A.length).map fun i ↦ f1 i || flRP A f1 rl nzp1 (A.getD i (.cst 0))
  let fl : ℕ → Bool := fun i ↦ t2.getD i false
  let nzP := nzPA A fl rl tz (logN A fl rl) (EX.atanN A fl rl A)
  if ok f && ok F then
    match EX.nf3 A fl rl nzP (enc f), EX.nf3 A fl rl nzP (enc F) with
    | some r, some s =>
      if EX.prop3 rl r s = true then
        some (ratio rl (pmul r.1 (pmul [(s.2.1, 1)] s.2.2))
          (pmul s.1 (pmul [(r.2.1, 1)] r.2.2)))
      else if (decide (r.1.length * (s.2.2.length + 1) + s.1.length * (r.2.2.length + 1) ≤ 120) &&
          propRA rl (radL A fl rl) r s) = true then
        some (ratio rl
          (radAll rl (radL A fl rl) (pmul r.1 (pmul [(s.2.1, 1)] s.2.2)))
          (radAll rl (radL A fl rl) (pmul s.1 (pmul [(r.2.1, 1)] r.2.2))))
      else none
    | _, _ => none
  else none

lemma idCheckQP_eq (L : List NE) (f F : NE) :
    idCheckQP L (atoms L) (fl0 L) (rlN L) f F = idCheckQ L f F := by
  unfold idCheckQP idCheckQ flagsA flagsA1 flTm memo
  simp only [nzPfT_eq, flRP_eq, flTP_eq]
  rfl

/-- `exROKQ` with the data of `f.nodes.eraseDups` given. -/
def exROKQP (b : List UE × (ℕ → Bool) × LD.Rel) (f F : NE) : Option ℚ :=
  match dNE F with
  | some dF =>
    if ((F.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok)) = true then
      idCheckQP f.nodes.eraseDups b.1 b.2.1 b.2.2 (.add f (.neg (.cst 0))) dF
    else none
  | none => none

lemma exROKQP_eq (f F : NE) : exROKQP (baseOf f.nodes.eraseDups) f F = exROKQ f F := by
  unfold exROKQP exROKQ
  simp only [baseOf_eq, idCheckQP_eq]
  rfl

/-- **`exFindQ` with the tables of `f` computed once.** -/
def exFindQF (f : NE) : Option (NE × ℚ) :=
  let bs : Thunk (List UE × (ℕ → Bool) × LD.Rel) := Thunk.mk fun _ ↦ baseOf f.nodes.eraseDups
  (exCands f).findSome? fun FR ↦
    if FR.2 = .cst 0 then (exROKQP bs.get f FR.1).map fun q ↦ (FR.1, q) else none

lemma exFindQF_eq (f : NE) : exFindQF f = exFindQ f := by
  unfold exFindQF exFindQ
  simp only [thunk_get, exROKQP_eq]

/-- `nestQCert` on `exFindQF` (compiled code, `nestQCert_eq_nestQCertF`). -/
def nestQCertF (f : NE) : Option (NE × ℚ) := exFindQF (push f)

@[csimp] theorem nestQCert_eq_nestQCertF : @nestQCert = @nestQCertF := by
  funext f
  exact (exFindQF_eq (push f)).symm

end Q

end NE

/-- **`nestXCertN` on `NE.findSXF`** (compiled code, `nestXCertN_eq_nestXCertNF`). -/
def nestXCertNF (n : ℕ) (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option NE.SX :=
  NE.findSXF (nestD search cert) nestDT n true (NE.push f)

@[csimp] theorem nestXCertN_eq_nestXCertNF : @nestXCertN = @nestXCertNF := by
  funext n search cert f
  exact (NE.findSXF_eq _ _ n true (NE.push f)).symm

/-- **`nestXCert` on `NE.findSXF`** (compiled code, `nestXCert_eq_nestXCertF`). -/
def nestXCertF (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option NE.SX :=
  nestXCertNF 5 search cert f

@[csimp] theorem nestXCert_eq_nestXCertF : @nestXCert = @nestXCertF := by
  funext search cert f
  exact (NE.findSXF_eq _ _ 5 true (NE.push f)).symm

end Uni
