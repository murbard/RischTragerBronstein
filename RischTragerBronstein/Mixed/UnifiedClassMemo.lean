import RischTragerBronstein.Mixed.UnifiedClassDec

/-!
# The tests of the characters computed once per pair (speed; a94)

The class finder `classFind` receives the tests of the characters of the terms (`nz c`: the
character of `c` is not zero; `same c c'`, `diff c c'`: the characters of `c` and `c'` are equal,
different), which the deciders over `ℚ(i)(x)(eˣ)`, `ℚ(i)(x)(log u)`, `ℚ(i)` compute by
`Tower.chZero` on the code of `c` or `c − c'` (compiled from its tree each time). `pairU`,
`pairK`, the candidates of the pivots and the class rules ask the same pairs again and again: on
`x cos(eˣ) cos x + cos(eˣ + 1) cos x + cos(eˣ + 2) cos x` four seconds of `tDecideXBCK`.

* `memoTab1`, `memoTab2`, `memoGet1`, `memoGet2`: a table of suspended values for the characters
  of the terms (each test computed at most once, when asked), the function itself outside the
  table; **`memoGet1_eq`**, **`memoGet2_eq`**: the same values as the tests;
* `memoF F`: the finder `F` with the three tests read from the tables; **`memoF_ok`**:
  `FindOK F → FindOK (memoF F)`;
* `xpClassM`, `xlClassM`, `xbClassM` and `tDecideXPCKM`, `tDecideXLCKM`, `tDecideXBCKM`: the
  class deciders with `memoF classFind` (**`tDecideXPCKM_tok`**, **`tDecideXLCKM_tok`**,
  **`tDecideXBCKM_tok`**: `TOKN`, the proofs of `tDecideXPCK_tok`, … with `memoF_ok`).

The values are those of the deciders with `classFind`: only the order of evaluation changes.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

/-- The table of the tests of one character. -/
def memoTab1 (cs : List (List ℤ)) (f : List ℤ → Bool) : List (List ℤ × Thunk Bool) :=
  cs.map fun c ↦ (c, Thunk.mk fun _ ↦ f c)

/-- The table of the tests of two characters. -/
def memoTab2 (cs : List (List ℤ)) (f : List ℤ → List ℤ → Bool) :
    List (List ℤ × List (List ℤ × Thunk Bool)) :=
  cs.map fun c ↦ (c, cs.map fun c' ↦ (c', Thunk.mk fun _ ↦ f c c'))

/-- A test of one character, read from the table when it is there. -/
def memoGet1 (tb : List (List ℤ × Thunk Bool)) (f : List ℤ → Bool) (c : List ℤ) : Bool :=
  match tb.lookup c with
  | some t => t.get
  | none => f c

/-- A test of two characters, read from the table when it is there. -/
def memoGet2 (tb : List (List ℤ × List (List ℤ × Thunk Bool))) (f : List ℤ → List ℤ → Bool)
    (c c' : List ℤ) : Bool :=
  match tb.lookup c with
  | some row =>
    match row.lookup c' with
    | some t => t.get
    | none => f c c'
  | none => f c c'

lemma lookup_map_graph {β : Type} (g : List ℤ → β) :
    ∀ (l : List (List ℤ)) (a : List ℤ) (v : β),
      (l.map fun b ↦ (b, g b)).lookup a = some v → v = g a
  | [], a, v, h => by simp [List.lookup] at h
  | b :: l, a, v, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    · rename_i hab
      have hab' : a = b := of_decide_eq_true (by simpa using hab)
      subst hab'
      exact (Option.some.inj h).symm
    · exact lookup_map_graph g l a v h

lemma memoGet1_eq (cs : List (List ℤ)) (f : List ℤ → Bool) (c : List ℤ) :
    memoGet1 (memoTab1 cs f) f c = f c := by
  unfold memoGet1 memoTab1
  split
  · rename_i t ht
    rw [lookup_map_graph (fun c ↦ Thunk.mk fun _ ↦ f c) cs c t ht]
    rfl
  · rfl

lemma memoGet2_eq (cs : List (List ℤ)) (f : List ℤ → List ℤ → Bool) (c c' : List ℤ) :
    memoGet2 (memoTab2 cs f) f c c' = f c c' := by
  unfold memoGet2 memoTab2
  split
  · rename_i row hrow
    rw [lookup_map_graph (fun c ↦ cs.map fun c' ↦ (c', Thunk.mk fun _ ↦ f c c')) cs c row hrow]
    split
    · rename_i t ht
      rw [lookup_map_graph (fun c' ↦ Thunk.mk fun _ ↦ f c c') cs c' t ht]
      rfl
    · rfl
  · rfl

lemma memoGet1_fun (cs : List (List ℤ)) (f : List ℤ → Bool) :
    memoGet1 (memoTab1 cs f) f = f := funext fun c ↦ memoGet1_eq cs f c

lemma memoGet2_fun (cs : List (List ℤ)) (f : List ℤ → List ℤ → Bool) :
    memoGet2 (memoTab2 cs f) f = f := funext fun c ↦ funext fun c' ↦ memoGet2_eq cs f c c'

/-- **A finder with the tests of the characters read from tables** built for the characters of
the terms. -/
def memoF (F : Finder) : Finder := fun nz same diff dT cand unc ns l ↦
  let cs := l.map Prod.fst
  let tn := memoTab1 cs nz
  let ts := memoTab2 cs same
  let td := memoTab2 cs diff
  F (memoGet1 tn nz) (memoGet2 ts same) (memoGet2 td diff) dT cand unc ns l

/-- **`memoF F` is correct when `F` is**: the tests read from the tables are the tests. -/
theorem memoF_ok (F : Finder) (hF : FindOK F) : FindOK (memoF F) := by
  intro E _ _ _ x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame hdiff dT hT
    cand unc hunc e hvale r h hw
  have e1 : memoGet1 (memoTab1 (l'.map Prod.fst) nz) nz = nz :=
    funext fun c ↦ memoGet1_eq _ nz c
  have e2 : memoGet2 (memoTab2 (l'.map Prod.fst) same) same = same :=
    funext fun c ↦ funext fun c' ↦ memoGet2_eq _ same c c'
  have e3 : memoGet2 (memoTab2 (l'.map Prod.fst) diff) diff = diff :=
    funext fun c ↦ funext fun c' ↦ memoGet2_eq _ diff c c'
  have h' : F nz same diff dT cand unc ns l' = some r := by
    have h0 := h
    simp only [memoF] at h0
    rw [e1, e2, e3] at h0
    exact h0
  exact hF E x ρ ns hnsv hκ' hgs2 l' g2 S hS hcoef split nz same diff hnz hsame hdiff dT hT
    cand unc hunc e hvale r h' hw

/-- `xpClass` with the tables. -/
def xpClassM (e : UE) : Option (Option UE) := xpPairG (memoF classFind) e

/-- `xlClass` with the tables. -/
def xlClassM (e : UE) : Option (Option UE) := xlPairG (memoF classFind) true e

/-- `xbClass` with the tables. -/
def xbClassM (e : UE) : Option (Option UE) := xbPairG (memoF classFind) true e

/-- `tDecideXPCK` with the tables. -/
def tDecideXPCKM (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xpClassM bs e else none

/-- `tDecideXLCK` with the tables. -/
def tDecideXLCKM (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xlClassM bs e else none

/-- `tDecideXBCK` with the tables. -/
def tDecideXBCKM (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK xbClassM bs e else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

theorem xpClassM_ok : UOKN xpClassM :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xpPairG_spec (memoF classFind) (memoF_ok _ classFind_ok) e₀ r h hC hconst x ρ hx hR hG hw

theorem xlClassM_ok : UOKN xlClassM :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xlPairG_spec (memoF classFind) (memoF_ok _ classFind_ok) true e₀ r h hC hconst x ρ hx hR
      hG hw

theorem xbClassM_ok : UOKN xbClassM :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xbPairG_spec (memoF classFind) (memoF_ok _ classFind_ok) true e₀ r h hC hconst x ρ hx hR
      hG hw

end Spec

/-- **`tDecideXPCKM` is correct** (the statement of `tDecideXPCK_spec`, as `TOKN`). -/
theorem tDecideXPCKM_tok : TOKN tDecideXPCKM := by
  intro bs e r h Kc E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw
  unfold tDecideXPCKM at h
  split_ifs at h
  exact runTrigNK_spec xpClassM xpClassM_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

/-- **`tDecideXLCKM` is correct.** -/
theorem tDecideXLCKM_tok : TOKN tDecideXLCKM := by
  intro bs e r h Kc E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw
  unfold tDecideXLCKM at h
  split_ifs at h
  exact runTrigNK_spec xlClassM xlClassM_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

/-- **`tDecideXBCKM` is correct.** -/
theorem tDecideXBCKM_tok : TOKN tDecideXBCKM := by
  intro bs e r h Kc E _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG hw
  unfold tDecideXBCKM at h
  split_ifs at h
  exact runTrigNK_spec xbClassM xbClassM_ok bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end Uni
