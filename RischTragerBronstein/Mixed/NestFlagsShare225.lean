import RischTragerBronstein.Mixed.UnifiedNest

/-!
# (a225) The identity check of `nestCert` without recomputation (compiled code, speed only)

`NE.idCheck L g f F` (the check `f = q F` of a substitution or of a rewriting, in normal forms
over the atoms of `L`) passes the flags `NE.flags L g nz` to the normal forms as a function.
`flags`, `flags1`, `fl0` are tables (`NE.memo`), but each is a definition that *returns* a
function: in the compiled code every look-up `fl i` builds the three tables again (a nonzero
test `nzW` and a normal form of a radicand for every atom), and the normal forms look a flag up
for every factor of every monomial they invert. `NE.nzPf` likewise computes the normal forms of
the arguments of all the logarithms and arctangents at every call.

Here the tables are values (`NE.baseOf`, `NE.idCheckP`): built once per check, the tables of the
atoms and of the relations once for all the checks of one node of the search (`NE.findSCF`).
`findSCF_eq` proves the search equal to `NE.findSC`; `nestCert_eq_nestCertF` (`csimp`) makes it
the compiled code of `nestCert` in the modules that import this file. Nothing is decided
differently: these are equalities of functions.
-/

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace NE

/-- `nzPf` with the numerators of the logarithms and the arctangents suspended (computed at most
once). -/
def nzPfTh (ln an : Thunk (List LD.Pol)) (rl : LD.Rel) (P : LD.Pol) : Bool :=
  EX.pxNZ P || ln.get.any (EX.propNZ rl P) || an.get.any (EX.propNZ rl P)

/-- `nzPf` as a value: the two lists are computed at most once for all its calls. -/
def nzPfT (A : List UE) (f : ℕ → Bool) (rl : LD.Rel) : LD.Pol → Bool :=
  nzPfTh (Thunk.mk fun _ ↦ logN A f rl) (Thunk.mk fun _ ↦ EX.atanN A f rl A) rl

lemma nzPfT_eq (A : List UE) (f : ℕ → Bool) (rl : LD.Rel) : nzPfT A f rl = nzPf A f rl := rfl

/-- `flR` with the nonzero test given. -/
def flRP (A : List UE) (fl : ℕ → Bool) (rl : LD.Rel) (nzp : LD.Pol → Bool) : UE → Bool
  | .root (_ + 1) a =>
    match EX.nf3 A fl rl nzp a with
    | some r => nzPol fl rl nzp r.1
    | none => false
  | _ => false

lemma flRP_eq (A : List UE) (fl : ℕ → Bool) (rl : LD.Rel) :
    flRP A fl rl (nzPf A fl rl) = flR A fl rl := by
  funext u
  unfold flRP flR
  rfl

/-- **`idCheck` with the atoms, the base flags and the relations given**; the tables of the
flags are values. -/
def idCheckP (L : List NE) (A : List UE) (f0 : ℕ → Bool) (rl : LD.Rel) (g f F : NE) : Bool :=
  let nzp0 := nzPfT A f0 rl
  let nz := g.nodes.all (fun s ↦ decide (s ∈ cl L)) && ok g &&
    match dNE g with
    | some dg => ok dg &&
      match EX.nf3 A f0 rl nzp0 (enc dg) with
      | some r => nzPol f0 rl nzp0 r.1
      | none => false
    | none => false
  let t1 := (List.range A.length).map fun i ↦ f0 i || (nz && flG g (A.getD i (.cst 0)))
  let f1 : ℕ → Bool := fun i ↦ t1.getD i false
  let nzp1 := nzPfT A f1 rl
  let t2 := (List.range A.length).map fun i ↦ f1 i || flRP A f1 rl nzp1 (A.getD i (.cst 0))
  let fl : ℕ → Bool := fun i ↦ t2.getD i false
  let nzp := nzPfT A fl rl
  ok f && ok F &&
    match EX.nf3 A fl rl nzp (enc f), EX.nf3 A fl rl nzp (enc F) with
    | some r, some s => EX.prop3 rl r s ||
        (decide (r.1.length * (s.2.2.length + 1) + s.1.length * (r.2.2.length + 1) ≤ 120) &&
          propRA rl (radL A fl rl) r s)
    | _, _ => false

lemma idCheckP_eq (L : List NE) (g f F : NE) :
    idCheckP L (atoms L) (fl0 L) (rlN L) g f F = idCheck L g f F := by
  unfold idCheckP idCheck flags flags1 nzgB memo
  simp only [nzPfT_eq, flRP_eq]
  rfl

/-- **The atoms, the base flags (a table) and the relations of `L`**, computed once. -/
def baseOf (L : List NE) : List UE × (ℕ → Bool) × LD.Rel :=
  let A := atoms L
  let t0 := (List.range A.length).map fun i ↦ nzW A (A.getD i (.cst 0))
  let f0 : ℕ → Bool := fun i ↦ t0.getD i false
  (A, f0, LD.relA A f0)

lemma baseOf_eq (L : List NE) : baseOf L = (atoms L, fl0 L, rlN L) := rfl

/-- `subOK` with the data of `f.nodes` given. -/
def subOKP (b : List UE × (ℕ → Bool) × LD.Rel) (f g H : NE) : Bool :=
  match dNE g with
  | some dg =>
    ((subst g H).nodes.all fun s ↦ decide (s ∈ cl f.nodes)) &&
      (g.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
      idCheckP f.nodes b.1 b.2.1 b.2.2 g f (.mul (subst g H) dg)
  | none => false

lemma subOKP_eq (f g H : NE) : subOKP (baseOf f.nodes) f g H = subOK f g H := by
  unfold subOKP subOK
  simp only [baseOf_eq, idCheckP_eq]
  rfl

/-- `eqOK` with the data of `f.nodes` given. -/
def eqOKP (b : List UE × (ℕ → Bool) × LD.Rel) (f f' : NE) : Bool :=
  (f'.nodes.all fun s ↦ decide (s ∈ cl f.nodes)) && (f.nodes.all ok) &&
    idCheckP f.nodes b.1 b.2.1 b.2.2 .x f f'

lemma eqOKP_eq (f f' : NE) : eqOKP (baseOf f.nodes) f f' = eqOK f f' := by
  unfold eqOKP eqOK
  simp only [baseOf_eq, idCheckP_eq]

lemma thunk_get {α : Type} (a : α) : (Thunk.mk fun _ ↦ a).get = a := rfl

variable (D DT : UE → Option Bool)

/-- **`findSC` with the tables of each node of the search computed once** (`findSCF_eq`). -/
def findSCF : ℕ → Bool → NE → Option SC
  | 0, _, _ => none
  | n + 1, top, f =>
    match (if !top && baseUOK D f then some SC.baseU else none) with
    | some c => some c
    | none =>
    match (if top then none else
        (trigArg f).bind fun b ↦ if baseTOK DT b f then some (SC.baseT b) else none) with
    | some c => some c
    | none =>
    match splitSC (findSCF n false) f with
    | some c => some c
    | none =>
    let bs : Thunk (List UE × (ℕ → Bool) × LD.Rel) := Thunk.mk fun _ ↦ baseOf f.nodes
    match (cands f).findSome? fun g ↦ (hCands f g).findSome? fun H ↦
        if numSub f g H && subOKP bs.get f g H then (findSCF n false H).map (SC.sub g H)
        else none with
    | some c => some c
    | none => (if top then distrib f else []).findSome? fun f' ↦
        if !numBad f f' && eqOKP bs.get f f' then (findSCF n false f').map (SC.eq f') else none

theorem findSCF_eq : ∀ (n : ℕ) (top : Bool) (f : NE), findSCF D DT n top f = findSC D DT n top f
  | 0, _, _ => rfl
  | n + 1, top, f => by
    have ih : findSCF D DT n false = findSC D DT n false := by
      funext f'
      exact findSCF_eq n false f'
    unfold findSCF findSC
    simp only [ih, thunk_get, subOKP_eq, eqOKP_eq]
    rfl

end NE

/-- **`nestCert` on `NE.findSCF`** (compiled code, `nestCert_eq_nestCertF`). -/
def nestCertF (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (f : NE) : Option NE.SC :=
  NE.findSCF (nestD search cert) nestDT 5 true f

@[csimp] theorem nestCert_eq_nestCertF : @nestCert = @nestCertF := by
  funext search cert f
  exact (NE.findSCF_eq _ _ 5 true f).symm

end Uni
